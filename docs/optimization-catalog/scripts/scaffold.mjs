// Create a markdown stub for every optimization id (taxonomy + research-added ids) and every
// category intro that does not exist yet. Never overwrites existing prose.
import fs from "node:fs";
import path from "node:path";
import build from "../lib/catalog.js";

const root = path.resolve(path.dirname(new URL(import.meta.url).pathname), "..");
const { categories } = build();
let made = 0;
const yamlStr = (s) => JSON.stringify(String(s));
for (const c of categories) {
  const dir = path.join(root, "content", "catalog", `${String(categories.indexOf(c) + 1).padStart(2, "0")}-${c.key}`);
  fs.mkdirSync(dir, { recursive: true });
  const intro = path.join(dir, `_${c.key}.md`);
  if (!fs.existsSync(intro)) {
    fs.writeFileSync(intro, `---\nid: ${yamlStr("_" + c.key)}\ntitle: ${yamlStr(c.name)}\n---\n\nTODO: category introduction.\n`);
    made++;
  }
  for (const o of c.ids) {
    const f = path.join(dir, `${o.id}.md`);
    if (fs.existsSync(f)) continue;
    fs.writeFileSync(f, `---\nid: ${yamlStr(o.id)}\ntitle: ${yamlStr(o.name)}\n---\n\nTODO: ${o.scope || o.name}\n`);
    made++;
  }
}
console.log(`scaffold: created ${made} stub(s)`);
