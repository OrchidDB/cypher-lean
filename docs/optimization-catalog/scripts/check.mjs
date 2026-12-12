import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import systems from "../_data/systems.js";
import build, { parseTaxonomy } from "../lib/catalog.js";

const root = fileURLToPath(new URL("../", import.meta.url));
const taxonomy = parseTaxonomy(fs.readFileSync(path.join(root, "taxonomy.md"), "utf8"));
const ids = taxonomy.flatMap((category) => category.ids.map(({ id }) => id));
const aliases = JSON.parse(fs.readFileSync(path.join(root, "_data/aliases.json"), "utf8"));
const supportLevels = new Set(["full", "partial", "none", "n/a", "unknown"]);
const systemKeys = new Set(systems.map(({ key }) => key));
let errors = 0;

function fail(message) {
  console.error(message);
  errors++;
}

if (new Set(ids).size !== ids.length) fail("Duplicate taxonomy ID");
const { categories, total } = build();
const catalogIds = new Set(categories.flatMap((category) => category.ids.map(({ id }) => id)));

for (const key of systemKeys) {
  const file = path.join(root, "research", key + ".json");
  let research;
  try {
    research = JSON.parse(fs.readFileSync(file, "utf8"));
  } catch (error) {
    fail(`${key}: ${error.message}`);
    continue;
  }
  if (research.system !== key || !research.architecture) fail(`${key}: invalid system metadata`);
  const versions = systems.filter((system) => system.key === key).map((system) => system.version);
  const acceptedIds = new Set([...catalogIds, ...research.new_ids.map(({ id }) => id)]);
  const seen = new Set();
  for (const entry of research.entries) {
    if (!acceptedIds.has(entry.id)) fail(`${key}: undeclared ID ${entry.id}`);
    if (seen.has(entry.id)) fail(`${key}: duplicate ID ${entry.id}`);
    seen.add(entry.id);
    const levels = versions.map((version) => version ? entry.support?.[version] : entry.support);
    if (levels.some((level) => !supportLevels.has(level))) {
      fail(`${key}: invalid support for ${entry.id}`);
    }
    if (entry.verified !== false && levels.some((level) => ["full", "partial"].includes(level)) && !entry.where?.length) {
      fail(`${key}: missing source for ${entry.id}`);
    }
  }
  const missing = [...acceptedIds].filter((id) => !seen.has(id));
  console.log(`${key}: ${seen.size} research entries${missing.length ? ` (${missing.length} unreviewed -> ?)` : ""}`);
}

let unreviewedCells = 0;
for (const category of categories) {
  for (const row of category.ids) {
    for (const { col } of systems) {
      if (row.best[col] === "unknown") unreviewedCells++;
    }
  }
}
if (unreviewedCells) console.log(`Note: ${unreviewedCells} unreviewed comparison cells rendered as '?'`);

for (const id of Object.values(aliases)) {
  if (id !== null && !catalogIds.has(id)) fail(`Alias points to unknown ID ${id}`);
}
const contentRoot = path.join(root, "content/catalog");
const files = new Map();
for (const dir of fs.readdirSync(contentRoot, { withFileTypes: true }).filter((entry) => entry.isDirectory())) {
  for (const name of fs.readdirSync(path.join(contentRoot, dir.name)).filter((name) => name.endsWith(".md"))) {
    const id = name.slice(0, -3);
    if (files.has(id)) fail(`Duplicate Markdown entry ${id}`);
    files.set(id, fs.readFileSync(path.join(contentRoot, dir.name, name), "utf8"));
  }
}
for (const id of [...catalogIds, ...categories.map(({ key }) => "_" + key)]) {
  const body = files.get(id);
  const idRe = new RegExp(`^id:\\s*"?${id.replace(/[.*+?^${}()|[\\]\\\\]/g, "\\$&")}"?\\s*$`, "m");
  if (!body || !idRe.test(body) || /^TODO:/m.test(body)) fail(`Missing or unfinished Markdown for ${id}`);
  if (!id.startsWith("_") && !body?.includes("\`\`\`")) fail(`Missing example for ${id}`);
}
console.log(`${total} optimizations across ${categories.length} categories and ${systems.length} columns`);
process.exitCode = errors ? 1 : 0;
