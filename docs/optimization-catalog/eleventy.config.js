import markdownIt from "markdown-it";
import Prism from "prismjs";
import loadLanguages from "prismjs/components/index.js";

loadLanguages(["sql", "cypher", "groovy", "java", "scala", "cpp", "rust", "json", "bash"]);
Prism.languages.lean = {
  comment: [/--.*/, { pattern: /\/-[\s\S]*?-\//, greedy: true }],
  string: { pattern: /"(?:\\.|[^"\\])*"/, greedy: true },
  keyword: /\b(?:def|theorem|lemma|structure|inductive|where|match|with|fun|let|in|if|then|else|by|have|show|namespace|end|open|import|instance|abbrev)\b/,
  number: /\b\d+\b/,
  operator: /[→←↔∀∃∧∨¬=<>:+\-*/|]+/,
};

const escapeHtml = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);

export function highlight(code, lang) {
  const l = (lang || "").toLowerCase();
  const grammar = Prism.languages[l];
  const body = grammar ? Prism.highlight(code, grammar, l) : escapeHtml(code);
  return `<pre class="language-${l || "text"}"><code class="language-${l || "text"}">${body}</code></pre>`;
}

const md = markdownIt({ html: true, linkify: true, typographer: false, highlight });

// Guess the language of an example snippet from its system and content.
function guessLang(code, systemKey) {
  if (systemKey === "sqlg") return "groovy";
  if (/^\s*(MATCH|OPTIONAL MATCH|CALL|UNWIND|RETURN)\b/im.test(code) && !/^\s*SELECT\b/im.test(code)) return "cypher";
  if (["neo4j", "falkordb", "ladybug", "age"].includes(systemKey)) return /\bSELECT\b/i.test(code) ? "sql" : "cypher";
  return "sql";
}

export default function (eleventyConfig) {
  eleventyConfig.setLibrary("md", md);
  eleventyConfig.addPassthroughCopy("assets");
  eleventyConfig.addPassthroughCopy("examples");
  for (const p of ["node_modules/**", "research/**", "taxonomy.md", "README.md", "scripts/**", "lib/**", "content/WRITING.md"]) eleventyConfig.ignores.add(p);

  eleventyConfig.addCollection("opt", (api) => api.getFilteredByGlob("content/catalog/**/*.md"));
  eleventyConfig.addCollection("section", (api) =>
    api.getFilteredByGlob("content/sections/*.md").sort((a, b) => a.fileSlug.localeCompare(b.fileSlug)));

  eleventyConfig.addFilter("md", (s) => (s ? md.render(String(s)) : ""));
  eleventyConfig.addFilter("mdInline", (s) => (s ? md.renderInline(String(s)) : ""));
  eleventyConfig.addFilter("code", (s, systemKey) => (s ? highlight(String(s).replace(/\s+$/, ""), guessLang(String(s), systemKey)) : ""));
  eleventyConfig.addFilter("byId", (items, id) => (items || []).find((i) => i.data.id === id));
  eleventyConfig.addFilter("placement", (items, where) => (items || []).filter((i) => (i.data.placement || "top") === where));
  eleventyConfig.addFilter("glyph", (s) => ({ full: "●", partial: "◐", none: "○", "n/a": "–" })[s] || "?");
  eleventyConfig.addFilter("pct", (x) => Math.round(x * 100));
  eleventyConfig.addFilter("json", (x) => JSON.stringify(x));
  eleventyConfig.addFilter("lower", (s) => String(s || "").toLowerCase());

  return {
    dir: { input: ".", includes: "_includes", data: "_data", output: "_site" },
    markdownTemplateEngine: false,
    htmlTemplateEngine: "njk",
  };
}
