#!/usr/bin/env python3
"""
Pure-stdlib SVG + ImageMagick 300 DPI figure generator for:
  1. fig1_spread3_records.png (Spread-3 circuit codes d=8..18 & ceiling efficiency)
  2. fig2_cds_and_switching.png (Connected domination intervals & nonlinear coset switching)
Zero external Python packages, zero em/en dashes.
"""
import math
import subprocess
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def esc(s: str) -> str:
    return (s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
             .replace('"', "&quot;"))


def render_svg_to_png(svg_text: str, out_png: Path, width_px: int) -> None:
    svg_path = out_png.with_suffix(".svg")
    svg_path.write_text(svg_text, encoding="utf-8")
    subprocess.run([
        "qlmanage", "-t", "-s", str(width_px), "-o", str(OUT_DIR), str(svg_path)
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    ql_png = OUT_DIR / (svg_path.name + ".png")
    subprocess.run([
        "magick", str(ql_png), "-trim", "+repage",
        "-bordercolor", "white", "-border", "36x32",
        "-units", "PixelsPerInch", "-density", "300",
        str(out_png)
    ], check=True)
    ql_png.unlink(missing_ok=True)
    svg_path.unlink(missing_ok=True)
    print(f"Rendered {out_png}")


def make_fig1() -> None:
    W, H = 1560, 625
    dims = list(range(8, 19))
    prior = [36, 64, 102, 160, 288, 494, 812, 1380, 2240, 3910, 5212]
    new_dims = list(range(10, 19))
    new_rec = [128, 192, 312, 512, 960, 2048, 4008, 8160, 15824]
    ub = [2 * ((1 << (d - 1)) // (d - 2)) for d in dims]
    prior_eff = [100.0 * p / u for p, u in zip(prior, ub)]
    new_eff = [100.0 * n / u for n, u in zip(new_rec, ub[2:])]

    svg = []
    svg.append(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{W}" viewBox="0 0 {W} {W}">')
    svg.append('<rect width="100%" height="100%" fill="#ffffff"/>')
    svg.append("""<style>
      .suptitle { font-family: Helvetica, Arial, sans-serif; font-size: 22px; font-weight: bold; fill: #111827; }
      .ptitle   { font-family: Helvetica, Arial, sans-serif; font-size: 16px; font-weight: bold; fill: #111827; }
      .axlbl    { font-family: Helvetica, Arial, sans-serif; font-size: 14px; font-weight: bold; fill: #1f2937; }
      .tick     { font-family: Helvetica, Arial, sans-serif; font-size: 12.5px; fill: #374151; }
      .val_b    { font-family: Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: bold; fill: #0b559f; }
      .val_r    { font-family: Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: bold; fill: #b91c1c; }
      .val_g    { font-family: Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: bold; fill: #15803d; }
      .val_m    { font-family: Helvetica, Arial, sans-serif; font-size: 11px; fill: #52525b; }
      .leg      { font-family: Helvetica, Arial, sans-serif; font-size: 11.5px; fill: #1f2937; }
    </style>""")
    svg.append(f'<rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>')
    svg.append(f'<circle cx="1" cy="1" r="0.6" fill="#fefefe"/>')
    svg.append(f'<circle cx="{W-1}" cy="{H-1}" r="0.6" fill="#fefefe"/>')

    svg.append(f'<text x="{W/2}" y="34" text-anchor="middle" class="suptitle">'
               'Spread-3 Circuit Codes in Binary Hypercubes Q_d (d = 8 to 18)</text>')

    # ---------------- PANEL A (Log Scale) ----------------
    ax1_x0, ax1_y0, ax1_w, ax1_h = 92, 84, 650, 458
    svg.append(f'<rect x="{ax1_x0}" y="{ax1_y0}" width="{ax1_w}" height="{ax1_h}" '
               'fill="#fafbfc" stroke="#334155" stroke-width="1.3"/>')
    svg.append(f'<text x="{ax1_x0 + ax1_w/2}" y="{ax1_y0 - 16}" text-anchor="middle" class="ptitle">'
               'A. Spread-3 Circuit Code Lengths K(d, 3) (Log Scale)</text>')

    # Extended right margin on Panel A so +203.6% callout sits cleanly right of d=18
    d1_min, d1_max = 7.6, 19.75
    ly_min, ly_max = math.log10(25.0), math.log10(34000.0)

    def x1(d): return ax1_x0 + (d - d1_min) / (d1_max - d1_min) * ax1_w
    def y1(v): return ax1_y0 + ax1_h - (math.log10(v) - ly_min) / (ly_max - ly_min) * ax1_h

    for yv in [30, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000]:
        yy = y1(yv)
        svg.append(f'<line x1="{ax1_x0}" y1="{yy:.1f}" x2="{ax1_x0+ax1_w}" y2="{yy:.1f}" '
                   'stroke="#cbd5e1" stroke-width="0.8" stroke-dasharray="3,3"/>')
        svg.append(f'<text x="{ax1_x0 - 8}" y="{yy + 4:.1f}" text-anchor="end" class="tick">{yv:,}</text>')

    for d in dims:
        xx = x1(d)
        svg.append(f'<line x1="{xx:.1f}" y1="{ax1_y0}" x2="{xx:.1f}" y2="{ax1_y0+ax1_h}" '
                   'stroke="#e2e8f0" stroke-width="0.7" stroke-dasharray="2,3"/>')
        svg.append(f'<line x1="{xx:.1f}" y1="{ax1_y0+ax1_h}" x2="{xx:.1f}" y2="{ax1_y0+ax1_h+5}" '
                   'stroke="#334155" stroke-width="1.1"/>')
        svg.append(f'<text x="{xx:.1f}" y="{ax1_y0+ax1_h+21}" text-anchor="middle" class="tick">{d}</text>')

    svg.append(f'<text x="{ax1_x0 + ax1_w/2}" y="{ax1_y0+ax1_h+48}" text-anchor="middle" class="axlbl">'
               'Hypercube Dimension d</text>')
    svg.append(f'<text x="24" y="{ax1_y0 + ax1_h/2}" text-anchor="middle" class="axlbl" '
               f'transform="rotate(-90 24 {ax1_y0 + ax1_h/2})">Cycle Length K(d, 3)</text>')

    # Shaded gain region between prior[2:] and new_rec
    poly_pts = [(x1(d), y1(v)) for d, v in zip(new_dims, new_rec)] + \
               [(x1(d), y1(v)) for d, v in reversed(list(zip(new_dims, prior[2:])))]
    poly_str = " ".join(f"{px:.1f},{py:.1f}" for px, py in poly_pts)
    svg.append(f'<polygon points="{poly_str}" fill="#0b559f" fill-opacity="0.13"/>')

    # Curves
    ub_pts = " ".join(f"{x1(d):.1f},{y1(v):.1f}" for d, v in zip(dims, ub))
    pr_pts = " ".join(f"{x1(d):.1f},{y1(v):.1f}" for d, v in zip(dims, prior))
    nw_pts = " ".join(f"{x1(d):.1f},{y1(v):.1f}" for d, v in zip(new_dims, new_rec))
    svg.append(f'<polyline points="{ub_pts}" fill="none" stroke="#334155" stroke-width="2.0" stroke-dasharray="7,4"/>')
    svg.append(f'<polyline points="{pr_pts}" fill="none" stroke="#64748b" stroke-width="2.1"/>')
    svg.append(f'<polyline points="{nw_pts}" fill="none" stroke="#0b559f" stroke-width="2.8"/>')

    # Markers
    for d, v in zip(dims, ub):
        px, py = x1(d), y1(v)
        svg.append(f'<polygon points="{px:.1f},{py-5:.1f} {px-4.5:.1f},{py+3.5:.1f} {px+4.5:.1f},{py+3.5:.1f}" fill="#334155"/>')
    for d, v in zip(dims, prior):
        px, py = x1(d), y1(v)
        svg.append(f'<rect x="{px-3.8:.1f}" y="{py-3.8:.1f}" width="7.6" height="7.6" fill="#64748b"/>')
    for d, v in zip(new_dims, new_rec):
        px, py = x1(d), y1(v)
        fill = "#b91c1c" if d == 10 else "#0b559f"
        r = 6.2 if d == 10 else 4.8
        svg.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="{r}" fill="{fill}" stroke="#ffffff" stroke-width="1.3"/>')

    # Value labels (Panel A) clear of curves and ceiling markers
    ann_a = {
        10: (-10, -13, "128*", "val_r", "end"),
        11: (-10, -12, "192", "val_b", "end"),
        12: (-10, -12, "312", "val_b", "end"),
        13: (-17, -14, "512", "val_b", "end"),
        14: (-20, -14, "960", "val_b", "end"),
        15: (-12, -13, "2,048", "val_b", "end"),
        16: (-12, -13, "4,008", "val_b", "end"),
        17: (-13, -14, "8,160", "val_b", "end"),
        18: (-10, -16, "15,824", "val_b", "end"),
    }
    for d, v in zip(new_dims, new_rec):
        dx, dy, txt, cls, anc = ann_a[d]
        svg.append(f'<text x="{x1(d)+dx:.1f}" y="{y1(v)+dy:.1f}" text-anchor="{anc}" class="{cls}">{txt}</text>')

    # d=18 vertical comparison + clean right-side callout box with leader arrow (zero overlap with d=17!)
    x18 = x1(18)
    y18_lo = y1(5212)
    y18_hi = y1(15824)
    y18_mid = 0.5 * (y18_lo + y18_hi)
    svg.append(f'<line x1="{x18:.1f}" y1="{y18_lo - 6:.1f}" x2="{x18:.1f}" y2="{y18_hi + 7:.1f}" '
               'stroke="#0b559f" stroke-width="1.6" stroke-dasharray="3,2"/>')
    # Leader from d=18 vertical line to right-side box
    box_x = x18 + 16
    box_w = 72
    box_h = 32
    box_y = y18_mid - box_h / 2
    svg.append(f'<line x1="{x18 + 2:.1f}" y1="{y18_mid:.1f}" x2="{box_x:.1f}" y2="{y18_mid:.1f}" '
               'stroke="#0b559f" stroke-width="1.3"/>')
    svg.append(f'<polygon points="{x18+2:.1f},{y18_mid:.1f} {x18+8:.1f},{y18_mid-3.5:.1f} {x18+8:.1f},{y18_mid+3.5:.1f}" fill="#0b559f"/>')
    svg.append(f'<rect x="{box_x:.1f}" y="{box_y:.1f}" width="{box_w}" height="{box_h}" rx="4" '
               'fill="#eff6ff" stroke="#0b559f" stroke-width="1.1"/>')
    svg.append(f'<text x="{box_x + box_w/2:.1f}" y="{box_y + 13:.1f}" text-anchor="middle" class="val_b">+203.6%</text>')
    svg.append(f'<text x="{box_x + box_w/2:.1f}" y="{box_y + 26:.1f}" text-anchor="middle" class="val_m">vs. 5,212</text>')

    # Clarify 5,212 is Singleton generic extension baseline
    svg.append(f'<text x="{x18 + 4:.1f}" y="{y18_lo + 18:.1f}" text-anchor="middle" class="val_m">5,212</text>')
    svg.append(f'<text x="{x18 + 4:.1f}" y="{y18_lo + 31:.1f}" text-anchor="middle" class="val_m">(Singleton ext.)</text>')

    # Legend (Panel A, upper-left)
    lx, ly = ax1_x0 + 12, ax1_y0 + 12
    svg.append(f'<rect x="{lx}" y="{ly}" width="446" height="98" rx="5" fill="#ffffff" fill-opacity="0.96" stroke="#cbd5e1" stroke-width="1.0"/>')
    svg.append(f'<line x1="{lx+12}" y1="{ly+19}" x2="{lx+42}" y2="{ly+19}" stroke="#334155" stroke-width="2.0" stroke-dasharray="7,4"/>')
    svg.append(f'<polygon points="{lx+27},{ly+14} {lx+22.5},{ly+22.5} {lx+31.5},{ly+22.5}" fill="#334155"/>')
    svg.append(f'<text x="{lx+50}" y="{ly+23}" class="leg">Sphere-packing ceiling 2*floor(2^(d-1)/(d-2)) (Blass et al. 2001)</text>')

    svg.append(f'<line x1="{lx+12}" y1="{ly+42}" x2="{lx+42}" y2="{ly+42}" stroke="#64748b" stroke-width="2.1"/>')
    svg.append(f'<rect x="{lx+23.2}" y="{ly+38.2}" width="7.6" height="7.6" fill="#64748b"/>')
    svg.append(f'<text x="{lx+50}" y="{ly+46}" class="leg">Prior compiled baselines (Byrnes Table 3; d=18 Singleton ext.)</text>')

    svg.append(f'<line x1="{lx+12}" y1="{ly+65}" x2="{lx+42}" y2="{ly+65}" stroke="#0b559f" stroke-width="2.8"/>')
    svg.append(f'<circle cx="{lx+27}" cy="{ly+65}" r="4.8" fill="#0b559f" stroke="#ffffff" stroke-width="1.1"/>')
    svg.append(f'<text x="{lx+50}" y="{ly+69}" class="leg">New verified &amp; Lean-certified witnesses (d = 11..18)</text>')

    svg.append(f'<circle cx="{lx+27}" cy="{ly+86}" r="5.8" fill="#b91c1c" stroke="#ffffff" stroke-width="1.1"/>')
    svg.append(f'<text x="{lx+50}" y="{ly+90}" class="leg">* Exact K(10, 3) = 128 (C_128 witness from Lyle 2026; Lean here)</text>')

    # ---------------- PANEL B (Efficiency %) ----------------
    ax2_x0, ax2_y0, ax2_w, ax2_h = 856, 84, 650, 458
    svg.append(f'<rect x="{ax2_x0}" y="{ax2_y0}" width="{ax2_w}" height="{ax2_h}" '
               'fill="#fafbfc" stroke="#334155" stroke-width="1.3"/>')
    svg.append(f'<text x="{ax2_x0 + ax2_w/2}" y="{ax2_y0 - 16}" text-anchor="middle" class="ptitle">'
               'B. Sphere-Packing Ceiling Ratio (Witness Length / UB(d))</text>')

    d2_min, d2_max = 7.6, 18.6
    e_min, e_max = 20.0, 111.0
    def x2(d): return ax2_x0 + (d - d2_min) / (d2_max - d2_min) * ax2_w
    def y2(e): return ax2_y0 + ax2_h - (e - e_min) / (e_max - e_min) * ax2_h

    for ev in [30, 40, 50, 60, 70, 80, 90, 100]:
        yy = y2(ev)
        dash = "6,4" if ev == 100 else "3,3"
        col = "#334155" if ev == 100 else "#cbd5e1"
        sw = "1.3" if ev == 100 else "0.8"
        svg.append(f'<line x1="{ax2_x0}" y1="{yy:.1f}" x2="{ax2_x0+ax2_w}" y2="{yy:.1f}" '
                   f'stroke="{col}" stroke-width="{sw}" stroke-dasharray="{dash}"/>')
        svg.append(f'<text x="{ax2_x0 - 8}" y="{yy + 4:.1f}" text-anchor="end" class="tick">{ev}%</text>')

    for d in dims:
        xx = x2(d)
        svg.append(f'<line x1="{xx:.1f}" y1="{ax2_y0}" x2="{xx:.1f}" y2="{ax2_y0+ax2_h}" '
                   'stroke="#e2e8f0" stroke-width="0.7" stroke-dasharray="2,3"/>')
        svg.append(f'<line x1="{xx:.1f}" y1="{ax2_y0+ax2_h}" x2="{xx:.1f}" y2="{ax2_y0+ax2_h+5}" '
                   'stroke="#334155" stroke-width="1.1"/>')
        svg.append(f'<text x="{xx:.1f}" y="{ax2_y0+ax2_h+21}" text-anchor="middle" class="tick">{d}</text>')

    svg.append(f'<text x="{ax2_x0 + ax2_w/2}" y="{ax2_y0+ax2_h+48}" text-anchor="middle" class="axlbl">'
               'Hypercube Dimension d</text>')
    svg.append(f'<text x="790" y="{ax2_y0 + ax2_h/2}" text-anchor="middle" class="axlbl" '
               f'transform="rotate(-90 790 {ax2_y0 + ax2_h/2})">Fraction of Sphere-Packing Ceiling (%)</text>')

    poly2 = [(x2(d), y2(e)) for d, e in zip(new_dims, new_eff)] + \
            [(x2(d), y2(e)) for d, e in reversed(list(zip(new_dims, prior_eff[2:])))]
    svg.append(f'<polygon points="{" ".join(f"{px:.1f},{py:.1f}" for px, py in poly2)}" fill="#15803d" fill-opacity="0.13"/>')

    pr2_pts = " ".join(f"{x2(d):.1f},{y2(e):.1f}" for d, e in zip(dims, prior_eff))
    nw2_pts = " ".join(f"{x2(d):.1f},{y2(e):.1f}" for d, e in zip(new_dims, new_eff))
    svg.append(f'<polyline points="{pr2_pts}" fill="none" stroke="#64748b" stroke-width="2.1"/>')
    svg.append(f'<polyline points="{nw2_pts}" fill="none" stroke="#15803d" stroke-width="2.8"/>')

    for d, e in zip(dims, prior_eff):
        px, py = x2(d), y2(e)
        svg.append(f'<rect x="{px-3.8:.1f}" y="{py-3.8:.1f}" width="7.6" height="7.6" fill="#64748b"/>')
    for d, e in zip(new_dims, new_eff):
        px, py = x2(d), y2(e)
        fill = "#b91c1c" if d == 10 else "#15803d"
        r = 6.2 if d == 10 else 4.8
        svg.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="{r}" fill="{fill}" stroke="#ffffff" stroke-width="1.3"/>')

    ann_b = {
        10: (0, -12, "100.0%*", "val_r", "middle"),
        11: (10, -6, "85.0%", "val_g", "start"),
        12: (10, -6, "76.5%", "val_g", "start"),
        13: (6, -12, "68.8%", "val_g", "middle"),
        14: (-8, -12, "70.4%", "val_g", "middle"),
        15: (-10, -12, "81.3%", "val_g", "middle"),
        16: (-10, -12, "85.6%", "val_g", "middle"),
        17: (-10, -12, "93.4%", "val_g", "middle"),
        18: (-4, 20, "96.6%", "val_g", "end"),
    }
    for d, e in zip(new_dims, new_eff):
        dx, dy, txt, cls, anc = ann_b[d]
        svg.append(f'<text x="{x2(d)+dx:.1f}" y="{y2(e)+dy:.1f}" text-anchor="{anc}" class="{cls}">{txt}</text>')

    svg.append(f'<text x="{x2(18)-6:.1f}" y="{y2(prior_eff[-1])+17:.1f}" text-anchor="end" class="val_m">31.8% (ext.)</text>')
    svg.append(f'<text x="{x2(8):.1f}" y="{y2(prior_eff[0])-10:.1f}" text-anchor="middle" class="val_m">85.7%</text>')
    svg.append(f'<text x="{x2(9):.1f}" y="{y2(prior_eff[1])-10:.1f}" text-anchor="middle" class="val_m">88.9%</text>')

    # Legend (Panel B, lower-left)
    lx2, ly2 = ax2_x0 + 14, ax2_y0 + ax2_h - 90
    svg.append(f'<rect x="{lx2}" y="{ly2}" width="398" height="76" rx="5" fill="#ffffff" fill-opacity="0.96" stroke="#cbd5e1" stroke-width="1.0"/>')
    svg.append(f'<line x1="{lx2+12}" y1="{ly2+20}" x2="{lx2+42}" y2="{ly2+20}" stroke="#15803d" stroke-width="2.8"/>')
    svg.append(f'<circle cx="{lx2+27}" cy="{ly2+20}" r="4.8" fill="#15803d" stroke="#ffffff" stroke-width="1.1"/>')
    svg.append(f'<text x="{lx2+50}" y="{ly2+24}" class="leg">New witnesses / UB (d=11..18); *d=10 (Lyle 2026)</text>')

    svg.append(f'<line x1="{lx2+12}" y1="{ly2+42}" x2="{lx2+42}" y2="{ly2+42}" stroke="#64748b" stroke-width="2.1"/>')
    svg.append(f'<rect x="{lx2+23.2}" y="{ly2+38.2}" width="7.6" height="7.6" fill="#64748b"/>')
    svg.append(f'<text x="{lx2+50}" y="{ly2+46}" class="leg">Prior compiled efficiency (Byrnes Table 3)</text>')

    svg.append(f'<line x1="{lx2+12}" y1="{ly2+62}" x2="{lx2+42}" y2="{ly2+62}" stroke="#334155" stroke-width="1.3" stroke-dasharray="6,4"/>')
    svg.append(f'<text x="{lx2+50}" y="{ly2+66}" class="leg">100% sphere-packing ceiling UB(d)</text>')

    svg.append("</svg>")
    render_svg_to_png("\n".join(svg), OUT_DIR / "fig1_spread3_records.png", 3600)


def make_fig2() -> None:
    W, H = 1580, 718
    svg = []
    svg.append(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{W}" viewBox="0 0 {W} {W}">')
    svg.append('<rect width="100%" height="100%" fill="#ffffff"/>')
    svg.append("""<style>
      .suptitle { font-family: Helvetica, Arial, sans-serif; font-size: 22px; font-weight: bold; fill: #111827; }
      .ptitle   { font-family: Helvetica, Arial, sans-serif; font-size: 16px; font-weight: bold; fill: #111827; }
      .axlbl    { font-family: Helvetica, Arial, sans-serif; font-size: 14px; font-weight: bold; fill: #1f2937; }
      .tick     { font-family: Helvetica, Arial, sans-serif; font-size: 12.5px; fill: #374151; }
      .glbl     { font-family: Helvetica, Arial, sans-serif; font-size: 14px; font-weight: bold; fill: #111827; }
      .note     { font-family: Helvetica, Arial, sans-serif; font-size: 11.5px; fill: #1f2937; }
      .note_r   { font-family: Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: bold; fill: #b91c1c; }
      .note_g   { font-family: Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: bold; fill: #15803d; }
      .note_b   { font-family: Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: bold; fill: #0b559f; }
      .bar_o    { font-family: Helvetica, Arial, sans-serif; font-size: 11px; font-weight: bold; fill: #9a3412; }
      .bar_m    { font-family: Helvetica, Arial, sans-serif; font-size: 11px; fill: #475569; }
      .leg      { font-family: Helvetica, Arial, sans-serif; font-size: 11.3px; fill: #1f2937; }
    </style>""")
    svg.append(f'<rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>')
    svg.append(f'<circle cx="1" cy="1" r="0.6" fill="#fefefe"/>')
    svg.append(f'<circle cx="{W-1}" cy="{H-1}" r="0.6" fill="#fefefe"/>')

    svg.append(f'<text x="{W/2}" y="34" text-anchor="middle" class="suptitle">'
               'Connected Domination Bounds and Nonlinear Coset Switching in High Dimensions</text>')

    # ---------------- PANEL A: Connected Domination Intervals ----------------
    ax1_x0, ax1_y0, ax1_w, ax1_h = 84, 84, 675, 474
    svg.append(f'<rect x="{ax1_x0}" y="{ax1_y0}" width="{ax1_w}" height="{ax1_h}" '
               'fill="#fafbfc" stroke="#334155" stroke-width="1.3"/>')
    svg.append(f'<text x="{ax1_x0 + ax1_w/2}" y="{ax1_y0 - 16}" text-anchor="middle" class="ptitle">'
               'A. Connected Domination Intervals gamma_c(G)</text>')

    # Distinguish previously published Lyle (2026) UBs / exact Q_10 from NEW results (Q_8 LB 43, FQ_10 dominating C_64 exclusion)
    rows = [
        ("FQ_9",  37, 37, 40,  56,  "[37, 40]  (LB 37 Weisstein; UB Lyle 2026)", "note"),
        ("Q_8",   42, 43, 46,  56,  "[43, 46]  (NEW LRAT/Lean LB 43; UB Lyle 2026)", "note_g"),
        ("FQ_10", 64, 64, 72,  94,  "[64, 72]  (NEW: dominating C_64 excluded; UB Lyle 2026)", "note_b"),
        ("Q_9",   73, 73, 79,  94,  "[73, 79]  (Lyle 2026 UB; prior <= 94)", "note"),
        ("Q_10", 128,128,128, 158,  "Exact 128  (Lyle 2026; prior <= 158)", "note_r"),
        ("Q_11", 228,228,256, 286,  "[228, 256]  (Lyle 2026 derived; prior <= 286)", "note"),
    ]
    lx_min, lx_max = math.log10(30.0), math.log10(380.0)
    def xa(v): return ax1_x0 + (math.log10(v) - lx_min) / (lx_max - lx_min) * ax1_w
    def ya(idx): return ax1_y0 + ax1_h - 46 - idx * 74

    for xv in [35, 50, 75, 100, 150, 200, 300]:
        xx = xa(xv)
        svg.append(f'<line x1="{xx:.1f}" y1="{ax1_y0}" x2="{xx:.1f}" y2="{ax1_y0+ax1_h}" '
                   'stroke="#cbd5e1" stroke-width="0.8" stroke-dasharray="3,3"/>')
        svg.append(f'<line x1="{xx:.1f}" y1="{ax1_y0+ax1_h}" x2="{xx:.1f}" y2="{ax1_y0+ax1_h+5}" '
                   'stroke="#334155" stroke-width="1.1"/>')
        svg.append(f'<text x="{xx:.1f}" y="{ax1_y0+ax1_h+21}" text-anchor="middle" class="tick">{xv}</text>')

    svg.append(f'<text x="{ax1_x0 + ax1_w/2}" y="{ax1_y0+ax1_h+48}" text-anchor="middle" class="axlbl">'
               'Connected Domination Number gamma_c(G) (Log Scale)</text>')

    for idx, (gname, plb, nlb, nub, pub, note, ncls) in enumerate(rows):
        yy = ya(idx)
        svg.append(f'<text x="{ax1_x0 - 12}" y="{yy + 5:.1f}" text-anchor="end" class="glbl">{esc(gname)}</text>')
        svg.append(f'<line x1="{xa(plb):.1f}" y1="{yy:.1f}" x2="{xa(pub):.1f}" y2="{yy:.1f}" '
                   'stroke="#cbd5e1" stroke-width="9" stroke-linecap="round"/>')
        if nlb < nub:
            svg.append(f'<line x1="{xa(nlb):.1f}" y1="{yy:.1f}" x2="{xa(nub):.1f}" y2="{yy:.1f}" '
                       'stroke="#0b559f" stroke-width="9" stroke-linecap="round"/>')
        px = xa(pub)
        svg.append(f'<polygon points="{px:.1f},{yy-6.5:.1f} {px+6.5:.1f},{yy:.1f} {px:.1f},{yy+6.5:.1f} {px-6.5:.1f},{yy:.1f}" fill="#64748b"/>')
        lx_pt = xa(nlb)
        svg.append(f'<rect x="{lx_pt-5.5:.1f}" y="{yy-5.5:.1f}" width="11" height="11" fill="#15803d" stroke="#ffffff" stroke-width="1.0"/>')
        ux = xa(nub)
        if gname == "Q_10":
            pts = []
            for k in range(10):
                ang = -math.pi / 2 + k * math.pi / 5
                rad = 10.5 if k % 2 == 0 else 4.5
                pts.append(f"{ux + rad*math.cos(ang):.1f},{yy + rad*math.sin(ang):.1f}")
            svg.append(f'<polygon points="{" ".join(pts)}" fill="#b91c1c" stroke="#ffffff" stroke-width="1.0"/>')
        else:
            svg.append(f'<circle cx="{ux:.1f}" cy="{yy:.1f}" r="6.2" fill="#0b559f" stroke="#ffffff" stroke-width="1.2"/>')

        if gname == "Q_11":
            svg.append(f'<text x="{xa(plb) - 12:.1f}" y="{yy + 4:.1f}" text-anchor="end" class="{ncls}">{esc(note)}</text>')
        else:
            svg.append(f'<text x="{xa(pub) + 12:.1f}" y="{yy + 4:.1f}" text-anchor="start" class="{ncls}">{esc(note)}</text>')

    # Legend Panel A placed cleanly in open upper-left space (y around Q_10..Q_9, x = 30..100)
    # Wait: Q_11 text ends left of xa(228) ~ 616, starting around 360. Upper-left x=96..346 at y=ax1_y0+72..166 is 100% open!
    la_x, la_y = ax1_x0 + 14, ax1_y0 + 76
    svg.append(f'<rect x="{la_x}" y="{la_y}" width="346" height="92" rx="5" fill="#ffffff" fill-opacity="0.96" stroke="#cbd5e1" stroke-width="1.0"/>')
    svg.append(f'<rect x="{la_x+12}" y="{la_y+12}" width="10" height="10" fill="#15803d"/>')
    svg.append(f'<text x="{la_x+30}" y="{la_y+21}" class="leg">Proven LB (NEW LRAT/Lean Q_8 &gt;= 43)</text>')

    svg.append(f'<circle cx="{la_x+17}" cy="{la_y+39}" r="5.5" fill="#0b559f"/>')
    svg.append(f'<text x="{la_x+30}" y="{la_y+43}" class="leg">UB from Lyle (2026) (Lean here except Q_11)</text>')

    svg.append(f'<polygon points="{la_x+17},{la_y+54} {la_x+22.5},{la_y+59.5} {la_x+17},{la_y+65} {la_x+11.5},{la_y+59.5}" fill="#64748b"/>')
    svg.append(f'<text x="{la_x+30}" y="{la_y+63}" class="leg">Prior comparator UB (lit. or derived)</text>')

    pts_l = []
    for k in range(10):
        ang = -math.pi / 2 + k * math.pi / 5
        rad = 7.0 if k % 2 == 0 else 3.0
        pts_l.append(f"{la_x+17 + rad*math.cos(ang):.1f},{la_y+80 + rad*math.sin(ang):.1f}")
    svg.append(f'<polygon points="{" ".join(pts_l)}" fill="#b91c1c"/>')
    svg.append(f'<text x="{la_x+30}" y="{la_y+84}" class="leg">Exact Q_10 = 128 (Lyle 2026; Lean here)</text>')

    # ---------------- PANEL B: Breaking Affine-Layer Parity Obstruction ----------------
    ax2_x0, ax2_y0, ax2_w, ax2_h = 868, 84, 658, 474
    svg.append(f'<rect x="{ax2_x0}" y="{ax2_y0}" width="{ax2_w}" height="{ax2_h}" '
               'fill="#fafbfc" stroke="#334155" stroke-width="1.3"/>')
    svg.append(f'<text x="{ax2_x0 + ax2_w/2}" y="{ax2_y0 - 16}" text-anchor="middle" class="ptitle">'
               'B. Breaking the Affine-Layer Parity Obstruction (d = 14 to 18)</text>')

    sw_data = [
        (14, 1024,  960,   960,  "120/128",   "(affine)"),
        (15, 2048,  1776,  2048, "256/256",   "(100.0%)"),
        (16, 4096,  3392,  4008, "501/512",   "(97.9%)"),
        (17, 8192,  3488,  8160, "1020/1024", "(99.6%)"),
        (18, 16384, 15296, 15824,"1978/2048", "(96.6%)"),
    ]
    p_min, p_max = 0.0, 126.0
    def yb(pct): return ax2_y0 + ax2_h - (pct - p_min) / (p_max - p_min) * ax2_h

    for pv in [0, 20, 40, 60, 80, 100]:
        yy = yb(pv)
        dash = "7,4" if pv == 100 else "3,3"
        col = "#1e293b" if pv == 100 else "#cbd5e1"
        sw = "1.4" if pv == 100 else "0.8"
        svg.append(f'<line x1="{ax2_x0}" y1="{yy:.1f}" x2="{ax2_x0+ax2_w}" y2="{yy:.1f}" '
                   f'stroke="{col}" stroke-width="{sw}" stroke-dasharray="{dash}"/>')
        svg.append(f'<text x="{ax2_x0 - 8}" y="{yy + 4:.1f}" text-anchor="end" class="tick">{pv}%</text>')

    svg.append(f'<text x="808" y="{ax2_y0 + ax2_h/2}" text-anchor="middle" class="axlbl" '
               f'transform="rotate(-90 808 {ax2_y0 + ax2_h/2})">Orbit Utilization (% of 4-Phase Capacity)</text>')
    svg.append(f'<text x="{ax2_x0 + ax2_w/2}" y="{ax2_y0+ax2_h+54}" text-anchor="middle" class="axlbl">'
               'Dimension d and 4-Phase Layer Capacity</text>')

    group_w = ax2_w / len(sw_data)
    bar_w = 42
    gap = 6
    for i, (d, cap, aff, swv, orb1, orb2) in enumerate(sw_data):
        cx = ax2_x0 + (i + 0.5) * group_w
        apct = 100.0 * aff / cap
        spct = 100.0 * swv / cap
        x_aff = cx - bar_w - gap / 2
        x_sw = cx + gap / 2
        y_aff = yb(apct)
        y_sw = yb(spct)
        y0 = yb(0.0)

        svg.append(f'<rect x="{x_aff:.1f}" y="{y_aff:.1f}" width="{bar_w}" height="{y0 - y_aff:.1f}" '
                   'fill="#94a3b8" stroke="#475569" stroke-width="1.0"/>')
        svg.append(f'<rect x="{x_sw:.1f}" y="{y_sw:.1f}" width="{bar_w}" height="{y0 - y_sw:.1f}" '
                   'fill="#ea580c" stroke="#9a3412" stroke-width="1.0"/>')

        svg.append(f'<text x="{x_aff + bar_w/2:.1f}" y="{y_aff - 6:.1f}" text-anchor="middle" class="bar_m">{apct:.1f}%</text>')
        y_top = min(y_sw, yb(100.0)) - 6
        svg.append(f'<rect x="{x_sw + bar_w/2 - 32:.1f}" y="{y_top - 26:.1f}" width="64" height="27" rx="3" fill="#fafbfc" fill-opacity="0.92"/>')
        svg.append(f'<text x="{x_sw + bar_w/2:.1f}" y="{y_top - 15:.1f}" text-anchor="middle" class="bar_o">{orb1}</text>')
        svg.append(f'<text x="{x_sw + bar_w/2:.1f}" y="{y_top - 2:.1f}" text-anchor="middle" class="bar_o">{orb2}</text>')

        svg.append(f'<text x="{cx:.1f}" y="{ax2_y0+ax2_h+19}" text-anchor="middle" class="glbl">d = {d}</text>')
        svg.append(f'<text x="{cx:.1f}" y="{ax2_y0+ax2_h+35}" text-anchor="middle" class="tick">(cap {cap:,})</text>')

        # Stabilizer cap callout for d = 17 centered cleanly in the gap between d=16 and d=17 orange bars
        if d == 17:
            ax_t = x_aff + bar_w / 2
            ay_t = y_aff - 22
            cb_w = 78
            cb_x = x_sw - 6 - cb_w
            cb_y = ay_t - 62
            svg.append(f'<line x1="{ax_t:.1f}" y1="{cb_y + 30:.1f}" x2="{ax_t:.1f}" y2="{ay_t - 2:.1f}" '
                       'stroke="#475569" stroke-width="1.2"/>')
            svg.append(f'<polygon points="{ax_t:.1f},{ay_t:.1f} {ax_t-4:.1f},{ay_t-7:.1f} {ax_t+4:.1f},{ay_t-7:.1f}" fill="#475569"/>')
            svg.append(f'<rect x="{cb_x:.1f}" y="{cb_y:.1f}" width="{cb_w}" height="30" rx="4" '
                       'fill="#ffffff" fill-opacity="0.96" stroke="#94a3b8" stroke-width="0.9"/>')
            svg.append(f'<text x="{cb_x + cb_w/2:.1f}" y="{cb_y + 12.5:.1f}" text-anchor="middle" '
                       'style="font-family: Helvetica, Arial, sans-serif; font-size: 9.8px; fill: #475569;">4-support affine</text>')
            svg.append(f'<text x="{cb_x + cb_w/2:.1f}" y="{cb_y + 24.5:.1f}" text-anchor="middle" '
                       'style="font-family: Helvetica, Arial, sans-serif; font-size: 9.8px; fill: #475569;">cap &lt;= 50%</text>')

    # Legend Panel B placed cleanly below x-axis label (zero overlap with bars!)
    lb_x, lb_y = ax2_x0, ax2_y0 + ax2_h + 64
    svg.append(f'<rect x="{lb_x}" y="{lb_y}" width="658" height="48" rx="5" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.0"/>')
    svg.append(f'<rect x="{lb_x+14}" y="{lb_y+10}" width="15" height="10" fill="#94a3b8" stroke="#475569" stroke-width="0.9"/>')
    svg.append(f'<text x="{lb_x+36}" y="{lb_y+19}" class="leg">Archived affine-layer orbit (comparator)</text>')
    svg.append(f'<rect x="{lb_x+306}" y="{lb_y+10}" width="15" height="10" fill="#ea580c" stroke="#9a3412" stroke-width="0.9"/>')
    svg.append(f'<text x="{lb_x+328}" y="{lb_y+19}" class="leg">Winning orbit (switched d=15..18; affine d=14)</text>')
    svg.append(f'<line x1="{lb_x+14}" y1="{lb_y+35}" x2="{lb_x+29}" y2="{lb_y+35}" stroke="#1e293b" stroke-width="1.4" stroke-dasharray="5,3"/>')
    svg.append(f'<text x="{lb_x+36}" y="{lb_y+39}" class="leg">100% 4-phase layer capacity (8 * 2^(d-7))</text>')

    svg.append("</svg>")
    render_svg_to_png("\n".join(svg), OUT_DIR / "fig2_cds_and_switching.png", 3600)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
