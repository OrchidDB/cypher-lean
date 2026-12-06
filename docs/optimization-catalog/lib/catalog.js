// Builds the merged catalog: taxonomy.md (canonical ids) + research/*.json (per-system facts)
// + _data/aliases.json (folds research-invented ids onto canonical ones).
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import systems from "../_data/systems.js";

const ROOT = fileURLToPath(new URL("../", import.meta.url));
const RANK = { full: 3, partial: 2, none: 1, "n/a": 0, unknown: -1 };

export function parseTaxonomy(text) {
  const categories = [];
  let cat = null;
  for (const line of text.split("\n")) {
    const h = line.match(/^## (\w+) — (.+)$/);
    if (h) { cat = { key: h[1], name: h[2].trim(), ids: [] }; categories.push(cat); continue; }
    const m = line.match(/^- `([\w.-]+)` — (.+?)(?: — (.+))?$/);
    if (m && cat) cat.ids.push({ id: m[1], name: m[2].trim(), scope: (m[3] || "").trim() });
  }
  return categories;
}

function loadResearch() {
  const dir = path.join(ROOT, "research");
  const out = {};
  for (const f of fs.readdirSync(dir).filter((f) => f.endsWith(".json"))) {
    try { const j = JSON.parse(fs.readFileSync(path.join(dir, f), "utf8")); out[j.system || f.replace(/\.json$/, "")] = j; }
    catch (e) { console.warn(`[catalog] skipping ${f}: ${e.message}`); }
  }
  return out;
}

function supportFor(entry, sys) {
  if (entry.verified === false) return "unknown";
  return reportedSupportFor(entry, sys);
}

function reportedSupportFor(entry, sys) {
  const s = entry.support;
  if (s && typeof s === "object") return (sys.version && s[sys.version]) || "unknown";
  return s || "unknown";
}

// "path/to/File.java:symbol" → { path, symbol, url }
export function splitWhere(where, sys) {
  const m = String(where).match(/^([^:\s]+)(?::(.*))?$/);
  if (!m) return { path: null, symbol: where, url: null };
  const file = m[1];
  const kind = file.endsWith("/") ? "tree" : "blob";
  const url = sys?.repo ? `${sys.repo}/${kind}/${sys.sha}/${file.replace(/\/$/, "")}` : null;
  return { path: file, symbol: m[2] || "", url };
}

export default function () {
  const categories = parseTaxonomy(fs.readFileSync(path.join(ROOT, "taxonomy.md"), "utf8"));
  const aliases = JSON.parse(fs.readFileSync(path.join(ROOT, "_data", "aliases.json"), "utf8"));
  const research = loadResearch();
  const byId = new Map();
  for (const c of categories) for (const o of c.ids) { o.category = c.key; o.isNew = false; byId.set(o.id, o); }
  const catByKey = new Map(categories.map((c) => [c.key, c]));

  // Fold research-invented ids into the taxonomy (after aliasing).
  const canon = (id) => (id in aliases ? aliases[id] : id); // alias to null = drop
  const ensure = (id, hint) => {
    if (byId.has(id)) return byId.get(id);
    const key = id.split(".")[0];
    const cat = catByKey.get(key) || catByKey.get("cost");
    const o = { id, name: hint?.name || id, scope: hint?.description || "", category: cat.key, isNew: true };
    cat.ids.push(o); byId.set(id, o);
    return o;
  };
  for (const r of Object.values(research)) {
    for (const n of r.new_ids || []) { const id = canon(n.id); if (id !== null) ensure(id, n); }
  }

  for (const o of byId.values()) o.systems = {};
  for (const sys of systems) {
    const r = research[sys.key];
    if (!r) continue;
    for (const e of r.entries || []) {
      const id = canon(e.id);
      if (id === null) continue;
      const o = ensure(id, { name: e.name, description: e.summary });
      const support = supportFor(e, sys);
      const where = (e.where || []).map((w) => splitWhere(w, sys));
      (o.systems[sys.col] ||= []).push({ ...e, support, whereLinks: where, originalId: e.id });
    }
  }

  // Best support per (id, column), plus stats.
  const stats = {};
  for (const sys of systems) stats[sys.col] = { full: 0, partial: 0, absent: 0, na: 0, unknown: 0 };
  const catStats = {};
  for (const c of categories) {
    catStats[c.key] = {};
    for (const sys of systems) catStats[c.key][sys.col] = { score: 0, n: 0 };
    for (const o of c.ids) {
      o.best = {};
      for (const sys of systems) {
        const list = o.systems[sys.col] || [];
        const best = list.reduce((b, e) => (RANK[e.support] ?? -1) > (RANK[b] ?? -1) ? e.support : b, "unknown");
        o.best[sys.col] = research[sys.key] ? best : "unknown";
        stats[sys.col][({ "n/a": "na", none: "absent" })[o.best[sys.col]] || o.best[sys.col]] += 1;
        if (o.best[sys.col] !== "n/a" && o.best[sys.col] !== "unknown") {
          catStats[c.key][sys.col].n += 1;
          catStats[c.key][sys.col].score += o.best[sys.col] === "full" ? 1 : o.best[sys.col] === "partial" ? 0.5 : 0;
        }
      }
      // One implementation block per system key (Postgres 15/16 share a research entry).
      o.impls = [];
      const seen = new Set();
      for (const sys of systems) {
        if (seen.has(sys.key)) continue;
        seen.add(sys.key);
        const cols = systems.filter((x) => x.key === sys.key);
        const r = research[sys.key];
        if (!r) continue;
        const raw = (r.entries || []).filter((e) => canon(e.id) === o.id);
        const entries = raw.map((e) => {
          const per = cols.map((c) => ({ label: c.version || c.label, support: reportedSupportFor(e, c) }));
          const best = per.reduce((b, x) => ((RANK[x.support] ?? -1) > (RANK[b] ?? -1) ? x.support : b), "unknown");
          const split = per.length > 1 && new Set(per.map((x) => x.support)).size > 1;
          const active = [...cols].reverse().find((c) => ["full", "partial"].includes(reportedSupportFor(e, c))) || sys;
          return { ...e, support: best, per: split ? per : null,
            whereLinks: (e.where || []).map((w) => splitWhere(w, active)),
            proofLinks: (e.proof || []).map((w) => splitWhere(w, active)) };
        }).filter((e) => e.support === "full" || e.support === "partial");
        if (entries.length) o.impls.push({ key: sys.key, label: cols.length > 1 ? r.display || sys.label : sys.label, ours: !!sys.ours, entries });
      }
      const others = systems.filter((s) => !s.ours).map((s) => o.best[s.col]);
      o.othersFull = others.filter((s) => s === "full").length;
      o.othersAny = others.filter((s) => s === "full" || s === "partial").length;
      o.oursBest = o.best["cypher-lean"];
    }
  }

  const meta = {};
  for (const [k, r] of Object.entries(research)) meta[k] = { display: r.display, revision: r.revision, architecture: r.architecture, kind: r.kind };
  const total = [...byId.values()].length;
  return { categories, stats, catStats, meta, total, hasResearch: Object.keys(research) };
}
