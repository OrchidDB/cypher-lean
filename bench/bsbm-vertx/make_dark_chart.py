#!/usr/bin/env python3
"""Recreate Fluree's dark-mode BSBM Explore 100M chart (m7a.8xlarge, 32 vCPU)
with OrchidDB (cypher-lean + PostgreSQL 18) plotted alongside all 9 published engines.

Usage:
  python3 make_dark_chart.py <fluree_summary_tsv> <orchiddb_tsv> <out_svg> <out_png>
"""
import csv
import math
import subprocess
import sys

BG = "#191e26"
GRID = "#262d38"
TEXT_PRIMARY = "#f1f5f9"
TEXT_SECONDARY = "#cbd5e1"
TEXT_MUTED = "#8b96a6"
LINE_MUTED = "#8f9baa"
FLUREE_CYAN = "#38bdf8"
ORCHID_ACCENT = "#e879f9"  # vibrant orchid purple-magenta
FLINK_ACCENT = "#34d399"   # bright emerald green
FLINK_128_ACCENT = "#fbbf24"  # bright amber-gold for 128 vCPU
FONT = "font-family='-apple-system, BlinkMacSystemFont, \"Segoe UI\", Roboto, Helvetica, Arial, sans-serif'"

CLIENTS = [1, 4, 8, 16, 32, 64, 128, 192, 256]

# engine key -> (display label, model shape)
# model shapes match Fluree's dark homepage chart:
#   circle = RDF / SPARQL, square = graph / Cypher, triangle = relational / SQL, diamond = document / MQL
ENGINES = {
    "orchiddb_flink_128": ("OrchidDB (Cypher)", "square"),
    "orchiddb_flink": ("OrchidDB + Flink MV", "square"),
    "orchiddb": ("PostgreSQL 19.0 + OrchidDB", "square"),
    "fluree": ("Fluree v5.0.1", "circle"),
    "neo4j": ("Neo4j 5.26.33", "square"),
    "memgraph": ("Memgraph 3.11.0", "square"),
    "mongodb": ("MongoDB 8.0.38", "diamond"),
    "mysql": ("MySQL 8.0.46", "triangle"),
    "postgres": ("PostgreSQL 16.15", "triangle"),
    "falkordb": ("FalkorDB 6.0.4", "square"),
    "virtuoso": ("Virtuoso 7.2.17", "circle"),
    "oxigraph": ("Oxigraph 0.5.13", "circle"),
}


def fmt_peak(v: float) -> str:
    if v >= 1e6:
        return f"{v / 1e6:.2f}M"
    return f"{v / 1e3:.0f}k"


def fmt_tick(v: float) -> str:
    if v == 0:
        return "0"
    if v >= 1e6:
        s = f"{v / 1e6:.2f}".rstrip("0").rstrip(".")
        return f"{s}M"
    s = f"{v / 1e3:.1f}".rstrip("0").rstrip(".")
    return f"{s}k"


def nice_axis(top: float):
    target = top * 1.08
    for step in (0.5e6, 1.0e6, 2.0e6, 2.5e6, 5.0e6, 10.0e6, 20.0e6, 25.0e6, 30.0e6):
        n = math.ceil(target / step)
        if 4 <= n <= 7:
            hi = n * step
            return hi, [i * step for i in range(n + 1)]
    step = 5.0e6
    n = max(3, math.ceil(target / step))
    return n * step, [i * step for i in range(n + 1)]


def marker_svg(shape: str, cx: float, cy: float, color: str, filled: bool, r: float = 4.6) -> str:
    fill = color if filled else BG
    stroke = color
    sw = 1.8 if not filled else 0.0
    if shape == "square":
        return (
            f"<rect x='{cx - r:.1f}' y='{cy - r:.1f}' width='{2*r:.1f}' height='{2*r:.1f}' "
            f"rx='1.2' fill='{fill}' stroke='{stroke}' stroke-width='{sw}'/>"
        )
    if shape == "triangle":
        return (
            f"<path d='M{cx:.1f} {cy - r*1.2:.1f} L{cx + r*1.12:.1f} {cy + r*0.85:.1f} "
            f"L{cx - r*1.12:.1f} {cy + r*0.85:.1f} Z' fill='{fill}' stroke='{stroke}' "
            f"stroke-width='{sw}' stroke-linejoin='round'/>"
        )
    if shape == "diamond":
        d = r * 1.25
        return (
            f"<path d='M{cx:.1f} {cy - d:.1f} L{cx + d:.1f} {cy:.1f} L{cx:.1f} {cy + d:.1f} "
            f"L{cx - d:.1f} {cy:.1f} Z' fill='{fill}' stroke='{stroke}' "
            f"stroke-width='{sw}' stroke-linejoin='round'/>"
        )
    return (
        f"<circle cx='{cx:.1f}' cy='{cy:.1f}' r='{r:.1f}' fill='{fill}' "
        f"stroke='{stroke}' stroke-width='{sw}'/>"
    )


def spread_labels(ys, gap, lo, hi):
    order = sorted(range(len(ys)), key=lambda i: ys[i])
    blocks = []
    for k, i in enumerate(order):
        blocks.append([ys[i] - k * gap, 1])
        while len(blocks) > 1 and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]:
            s, n = blocks.pop()
            blocks[-1][0] += s
            blocks[-1][1] += n
    z = [b[0] / b[1] for b in blocks for _ in range(b[1])]
    top = hi - (len(ys) - 1) * gap
    placed = {i: min(max(z[k], lo), top) + k * gap for k, i in enumerate(order)}
    return [placed[i] for i in range(len(ys))]


def load_data(fluree_tsv: str, orchid_tsv: str | None, flink_tsv: str | None = None, flink_128_tsv: str | None = None):
    cells = {}
    with open(fluree_tsv) as f:
        for r in csv.DictReader(f, delimiter="\t"):
            if r["tier"] != "32v" or not r["qmph_median"]:
                continue
            cells[(r["engine"], int(r["clients"]))] = (float(r["qmph_median"]), r["accepted"] == "yes")
    if orchid_tsv and orchid_tsv != "-":
        with open(orchid_tsv) as f:
            for r in csv.DictReader(f, delimiter="\t"):
                q = float(r.get("qmph_median") or r["qmph"])
                ok = r.get("accepted", "yes") == "yes"
                cells[("orchiddb", int(r["clients"]))] = (q, ok)
    if flink_tsv and flink_tsv != "-":
        with open(flink_tsv) as f:
            for r in csv.DictReader(f, delimiter="\t"):
                q = float(r.get("qmph_median") or r["qmph"])
                ok = r.get("accepted", "yes") == "yes"
                cells[("orchiddb_flink", int(r["clients"]))] = (q, ok)
    if flink_128_tsv and flink_128_tsv != "-":
        with open(flink_128_tsv) as f:
            for r in csv.DictReader(f, delimiter="\t"):
                c = int(r["clients"])
                if c in CLIENTS:
                    q = float(r.get("qmph_median") or r["qmph"])
                    ok = r.get("accepted", "yes") == "yes"
                    cells[("orchiddb_flink_128", c)] = (q, ok)
    return cells


def render(cells, out_svg: str, out_png: str):
    W, H = 1230, 740
    ML, MR, MT, MB = 78, 405, 42, 138
    pw, ph = W - ML - MR, H - MT - MB

    hi, ticks = nice_axis(max(v[0] for v in cells.values()))
    x = lambda idx: ML + pw * idx / (len(CLIENTS) - 1)
    y = lambda val: MT + ph * (1.0 - val / hi)

    s = [
        f"<svg xmlns='http://www.w3.org/2000/svg' width='{W}' height='{H}' viewBox='0 0 {W} {H}' {FONT}>",
        f"<rect width='{W}' height='{H}' fill='{BG}'/>",
    ]

    # Gridlines and Y ticks
    for t in ticks:
        yt = y(t)
        s.append(f"<line x1='{ML}' y1='{yt:.1f}' x2='{ML + pw}' y2='{yt:.1f}' stroke='{GRID}' stroke-width='1.1'/>")
        s.append(
            f"<text x='{ML - 12}' y='{yt + 4.5:.1f}' font-size='13.5' fill='{TEXT_MUTED}' "
            f"text-anchor='end'>{fmt_tick(t)}</text>"
        )

    # X ticks
    for idx, c in enumerate(CLIENTS):
        s.append(
            f"<text x='{x(idx):.1f}' y='{MT + ph + 26:.1f}' font-size='13.5' fill='{TEXT_MUTED}' "
            f"text-anchor='middle'>{c}</text>"
        )

    # Draw muted engines first, then Fluree, then OrchidDB, then Flink MV (32v), then Flink MV (128v) on top
    draw_order = [e for e in ENGINES if e not in ("fluree", "orchiddb", "orchiddb_flink", "orchiddb_flink_128")] + [
        "fluree", "orchiddb", "orchiddb_flink", "orchiddb_flink_128"
    ]
    ends = []
    for e in draw_order:
        pts = [(i, cells[(e, c)]) for i, c in enumerate(CLIENTS) if (e, c) in cells]
        if not pts:
            continue
        if e == "orchiddb_flink_128":
            color, wd, r = ORCHID_ACCENT, 3.8, 5.8
        elif e == "orchiddb_flink":
            color, wd, r = FLINK_ACCENT, 3.6, 5.6
        elif e == "orchiddb":
            color, wd, r = ORCHID_ACCENT, 3.4, 5.4
        elif e == "fluree":
            color, wd, r = FLUREE_CYAN, 2.8, 5.0
        else:
            color, wd, r = LINE_MUTED, 1.8, 4.4
        shape = ENGINES[e][1]

        for (i, a), (j, b) in zip(pts, pts[1:]):
            dash = "" if (a[1] and b[1]) else " stroke-dasharray='6 4'"
            s.append(
                f"<line x1='{x(i):.1f}' y1='{y(a[0]):.1f}' x2='{x(j):.1f}' y2='{y(b[0]):.1f}' "
                f"stroke='{color}' stroke-width='{wd}' stroke-linecap='round'{dash}/>"
            )
        for i, (q, ok) in pts:
            s.append(marker_svg(shape, x(i), y(q), color, ok, r=r))

        peak = max(v[0] for _, v in pts)
        ends.append((e, y(pts[-1][1][0]), peak))

    # Right-side labels with collision avoidance
    ends_sorted = sorted(ends, key=lambda t: t[1])
    ys = spread_labels([t[1] for t in ends_sorted], 24, MT + 8, MT + ph + 2)
    lx = ML + pw + 22
    for (e, _, peak), ly in zip(ends_sorted, ys):
        label, shape = ENGINES[e]
        if e == "orchiddb_flink_128":
            color, lfill, vfill, fw, fs = ORCHID_ACCENT, TEXT_PRIMARY, ORCHID_ACCENT, "700", "16"
        elif e == "orchiddb_flink":
            color, lfill, vfill, fw, fs = FLINK_ACCENT, TEXT_PRIMARY, FLINK_ACCENT, "700", "15"
        elif e == "orchiddb":
            color, lfill, vfill, fw, fs = ORCHID_ACCENT, TEXT_PRIMARY, ORCHID_ACCENT, "700", "15"
        elif e == "fluree":
            color, lfill, vfill, fw, fs = FLUREE_CYAN, TEXT_PRIMARY, FLUREE_CYAN, "700", "14.5"
        else:
            color, lfill, vfill, fw, fs = LINE_MUTED, TEXT_SECONDARY, TEXT_MUTED, "500", "13.5"

        s.append(marker_svg(shape, lx, ly - 4.5, color, True, r=4.6))
        s.append(
            f"<text x='{lx + 13}' y='{ly:.1f}' font-size='{fs}' font-weight='{fw}' fill='{lfill}'>"
            f"{label} <tspan fill='{vfill}' font-weight='{fw}'>{fmt_peak(peak)}</tspan></text>"
        )

    # Bottom legend row (matching Fluree's dark chart)
    leg_y = MT + ph + 66
    leg_items = [
        ("circle", "RDF / SPARQL", True),
        ("square", "graph / Cypher", True),
        ("triangle", "relational / SQL", True),
        ("diamond", "document / MQL", True),
        ("missed", "missed a check", False),
    ]
    cur_x = ML + 36
    for shape, text, filled in leg_items:
        if shape == "missed":
            s.append(
                f"<line x1='{cur_x - 10}' y1='{leg_y - 4.5}' x2='{cur_x + 10}' y2='{leg_y - 4.5}' "
                f"stroke='{TEXT_MUTED}' stroke-width='1.8'/>"
            )
            s.append(marker_svg("circle", cur_x, leg_y - 4.5, TEXT_MUTED, False, r=4.6))
            s.append(f"<text x='{cur_x + 17}' y='{leg_y}' font-size='14.5' fill='{TEXT_MUTED}'>{text}</text>")
            cur_x += 17 + len(text) * 8.4 + 28
        else:
            s.append(marker_svg(shape, cur_x, leg_y - 4.5, TEXT_MUTED, True, r=5.0))
            s.append(f"<text x='{cur_x + 12}' y='{leg_y}' font-size='14.5' fill='{TEXT_MUTED}'>{text}</text>")
            cur_x += 12 + len(text) * 8.4 + 28

    # Bottom title & subtitle
    cx = W / 2
    s.append(
        f"<text x='{cx:.1f}' y='{MT + ph + 103:.1f}' font-size='18.5' font-weight='700' "
        f"fill='{TEXT_PRIMARY}' text-anchor='middle'>"
        f"BSBM Explore 100M · query mixes per hour by concurrent clients · higher is faster</text>"
    )
    has_128 = any(e == "orchiddb_flink_128" for (e, _) in cells)
    has_flink = any(e == "orchiddb_flink" for (e, _) in cells)
    if has_128:
        subtitle = "OrchidDB on c7a.metal-48xl (192 physical cores) · Fluree &amp; others on m7a.8xlarge (32 vCPU) · verbatim cypher-lean SQL"
    elif has_flink:
        subtitle = "m7a.8xlarge (32 vCPU) · separate driver host · same data &amp; queries · verbatim cypher-lean SQL"
    else:
        subtitle = "m7a.8xlarge (32 vCPU) · same data, queries and hardware · verbatim cypher-lean SQL · median of 3 repeats"
    s.append(
        f"<text x='{cx:.1f}' y='{MT + ph + 128:.1f}' font-size='15' fill='{TEXT_MUTED}' text-anchor='middle'>"
        f"{subtitle}</text>"
    )

    s.append("</svg>")
    with open(out_svg, "w") as f:
        f.write("\n".join(s) + "\n")
    subprocess.run(["rsvg-convert", "-z", "2", "-o", out_png, out_svg], check=True)
    print(f"Wrote {out_svg} and {out_png}")


if __name__ == "__main__":
    if len(sys.argv) not in (5, 6, 7):
        print("Usage: make_dark_chart.py <fluree_summary_tsv> <orchiddb_tsv> <out_svg> <out_png> [orchiddb_flink_tsv] [orchiddb_flink_128_tsv]")
        sys.exit(1)
    flink_tsv = sys.argv[5] if len(sys.argv) >= 6 else None
    flink_128_tsv = sys.argv[6] if len(sys.argv) >= 7 else None
    cells = load_data(sys.argv[1], sys.argv[2], flink_tsv, flink_128_tsv)
    render(cells, sys.argv[3], sys.argv[4])
