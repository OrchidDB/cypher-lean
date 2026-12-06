// Client-side filtering of the single-page catalog (search + toggles), synced to the URL hash-free query string.
(() => {
  const q = document.getElementById("q");
  const fGaps = document.getElementById("f-gaps");
  const fOurs = document.getElementById("f-ours");
  const fNew = document.getElementById("f-new");
  const shown = document.getElementById("shown");
  const opts = [...document.querySelectorAll("article.opt")];
  const rows = new Map([...document.querySelectorAll(".m-row")].map((r) => [r.dataset.id, r]));
  const tocs = new Map([...document.querySelectorAll(".toc-opt")].map((a) => [a.dataset.id, a]));
  const text = new Map(opts.map((o) => {
    const content = o.querySelectorAll(".opt-title, .prose, .implementation-details, .gapnote");
    return [o, [...content].map((node) => node.textContent).join(" ").toLowerCase()];
  }));

  function apply({ revealLink = false } = {}) {
    const terms = q.value.toLowerCase().split(/\s+/).filter(Boolean);
    const linkedId = revealLink ? location.hash.slice(1) : null;
    let n = 0;
    for (const o of opts) {
      const t = text.get(o);
      const matches = terms.every((w) => t.includes(w))
        && (!fGaps.checked || o.dataset.gap === "true")
        && (!fOurs.checked || o.dataset.ours === "full" || o.dataset.ours === "partial")
        && (!fNew.checked || o.dataset.new === "true");
      const ok = matches || o.dataset.id === linkedId;
      o.classList.toggle("hidden", !ok);
      rows.get(o.dataset.id)?.classList.toggle("hidden", !ok);
      tocs.get(o.dataset.id)?.classList.toggle("hidden", !ok);
      if (ok) n++;
    }
    shown.textContent = n;
    for (const sec of document.querySelectorAll("section.category")) {
      sec.style.display = sec.querySelector("article.opt:not(.hidden)") ? "" : "none";
    }
    for (const section of document.querySelectorAll(".matrix tbody")) {
      section.hidden = !section.querySelector(".m-row:not(.hidden)");
    }
    const params = new URLSearchParams();
    if (q.value) params.set("q", q.value);
    if (fGaps.checked) params.set("gaps", "1");
    if (fOurs.checked) params.set("ours", "1");
    if (fNew.checked) params.set("new", "1");
    const s = params.toString();
    const search = s ? "?" + s : "";
    if (location.search !== search) {
      const url = new URL(location.href);
      url.search = search;
      history.replaceState(null, "", url);
    }
  }

  const p = new URLSearchParams(location.search);
  q.value = p.get("q") || "";
  fGaps.checked = p.has("gaps"); fOurs.checked = p.has("ours"); fNew.checked = p.has("new");
  for (const el of [q, fGaps, fOurs, fNew]) el.addEventListener("input", apply);
  document.querySelectorAll(".m-row").forEach((r) => r.addEventListener("click", (e) => {
    if (e.target.closest("a")) return;
    location.hash = r.dataset.id;
  }));
  // Opening a deep link should reveal the entry even when filters would hide it.
  function revealLink() {
    apply({ revealLink: true });
    const target = document.getElementById(location.hash.slice(1));
    if (target?.matches("article.opt")) target.scrollIntoView();
  }
  addEventListener("hashchange", revealLink);
  if (q.value || fGaps.checked || fOurs.checked || fNew.checked) revealLink();
})();
