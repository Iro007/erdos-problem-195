"""Generate animated GIF, key PNG frames, and standalone interactive HTML5 Canvas
visualization of the Erdős Problem #195 partial results (Theorems 1-3).
"""

from __future__ import annotations

import os
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np
from PIL import Image

ROOT = Path(__file__).resolve().parent.parent
ANIM_DIR = ROOT / "animation"
FRAMES_DIR = ANIM_DIR / "frames"
ANIM_DIR.mkdir(parents=True, exist_ok=True)
FRAMES_DIR.mkdir(parents=True, exist_ok=True)

# Palette (chalkboard dark slate)
BG = "#161c1b"
PANEL = "#1f2725"
EDGE = "#374642"
CHALK = "#ece9df"
MUTED = "#9aa39a"
GOLD = "#f3d46c"
GREEN = "#9cd698"
RED = "#f08d9f"
BLUE = "#87c4eb"
PURPLE = "#c2a8f0"


def setup_fig():
    fig = plt.figure(figsize=(10, 5.625), dpi=120, facecolor=BG)
    ax = fig.add_axes([0, 0, 1, 1], facecolor=BG)
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 56.25)
    ax.axis("off")
    # subtle border frame
    rect = mpatches.FancyBboxPatch(
        (2, 2), 96, 52.25, boxstyle="round,pad=0.3,rounding_size=1.2",
        facecolor=BG, edgecolor=EDGE, linewidth=1.2
    )
    ax.add_patch(rect)
    return fig, ax


def draw_header(ax, tag: str, title: str, subtitle: str = ""):
    ax.text(5, 51.0, tag, fontsize=9, color=GOLD, fontweight="bold",
            family="monospace", va="center", parse_math=False)
    ax.text(5, 47.2, title, fontsize=18, color=CHALK, fontweight="bold",
            family="DejaVu Serif", va="center", parse_math=False)
    if subtitle:
        ax.text(5, 43.2, subtitle, fontsize=10.2, color=MUTED,
                family="DejaVu Sans", va="center", parse_math=False)
    ax.plot([5, 95], [40.8, 40.8], color=EDGE, linewidth=1.0)


def draw_footer(ax, scene_idx: int, total: int, note: str):
    ax.plot([5, 95], [5.8, 5.8], color=EDGE, linewidth=0.8)
    ax.text(5, 3.8, note, fontsize=8.5, color=MUTED, family="DejaVu Sans",
            va="center", parse_math=False)
    # progress dots
    for i in range(total):
        c = GOLD if i == scene_idx else EDGE
        ax.add_patch(mpatches.Circle((86 + i * 2.1, 3.8), 0.52, color=c))


def fig_to_pil(fig) -> Image.Image:
    fig.canvas.draw()
    buf = np.asarray(fig.canvas.buffer_rgba())
    img = Image.fromarray(buf[:, :, :3].copy(), mode="RGB")
    plt.close(fig)
    return img


# ---------------------------------------------------------------------------
# Scene 1: Title & Problem #195 Status
# ---------------------------------------------------------------------------
def render_scene1(t: float) -> Image.Image:
    fig, ax = setup_fig()
    draw_header(
        ax,
        "ERDŐS PROBLEM #195  •  PARTIAL RESULT (OBSTRUCTION THEOREMS)",
        "Why 2-Adic Completions Stall on Z",
        "Largest k such that every bijection f: N -> Z has a monotone k-term AP (known: k in {3, 4})"
    )

    items = [
        (8, 28, "1977", "Davis-Entringer-\nGraham-Simmons", "Every bijection\nhas a 3-AP  (k >= 3)", BLUE, 0.0),
        (30, 28, "2022", "Sarosh Adenwalla\narXiv:2211.04451", "5-AP-free bijection\nof Z exists  (k <= 4)", GREEN, 0.2),
        (52, 28, "Sep 2026", "Boon Suan Ho\n#196 SOLVED (N)", "4-AP-free bijection\nof N_0 via lhd_2", GOLD, 0.4),
        (74, 28, "Dec 2026", "Erdős #195\n(Z — STILL OPEN)", "Can Ho's Extend\nlift to Z? (Thms 1-3)", RED, 0.6),
    ]
    for x, y, yr, name, desc, col, t0 in items:
        alpha = max(0.0, min(1.0, (t - t0) / 0.25))
        if alpha <= 0:
            continue
        card = mpatches.FancyBboxPatch(
            (x, y - 9.5), 18.5, 19.0, boxstyle="round,pad=0.3,rounding_size=1.0",
            facecolor=PANEL, edgecolor=col, linewidth=1.6, alpha=alpha
        )
        ax.add_patch(card)
        ax.text(x + 9.25, y + 6.4, yr, fontsize=10, color=col, fontweight="bold",
                ha="center", va="center", alpha=alpha, family="monospace", parse_math=False)
        ax.text(x + 9.25, y + 1.0, name, fontsize=9.2, color=CHALK, fontweight="bold",
                ha="center", va="center", alpha=alpha, family="DejaVu Sans", parse_math=False)
        ax.text(x + 9.25, y - 5.2, desc, fontsize=8.3, color=MUTED,
                ha="center", va="center", alpha=alpha, family="DejaVu Sans", parse_math=False)
        if x < 70:
            ax.annotate("", xy=(x + 21.8, y), xytext=(x + 19.0, y),
                        arrowprops=dict(arrowstyle="->", color=MUTED, lw=1.4, alpha=alpha))

    a2 = max(0.0, min(1.0, (t - 0.72) / 0.25))
    if a2 > 0:
        banner = mpatches.FancyBboxPatch(
            (8, 9.2), 84.5, 6.2, boxstyle="round,pad=0.2,rounding_size=0.8",
            facecolor="#252f2d", edgecolor=GOLD, linewidth=1.0, alpha=a2
        )
        ax.add_patch(banner)
        ax.text(50.25, 12.3,
                "Ignacio Rosales  •  3 verified theorems (Z3 + exact arithmetic)  •  github.com/Iro007/erdos-problem-195",
                fontsize=9.2, color=CHALK, ha="center", va="center", alpha=a2,
                family="DejaVu Sans", parse_math=False)

    draw_footer(ax, 0, 5, "Partial result: does not settle k = 3 vs k = 4.")
    return fig_to_pil(fig)


# ---------------------------------------------------------------------------
# Scene 2: Ho's Extend(P, T) fails Z-safety at stage n=4
# ---------------------------------------------------------------------------
def render_scene2(t: float) -> Image.Image:
    fig, ax = setup_fig()
    draw_header(
        ax,
        "SCENE 2  •  HO'S ALGORITHM ON N_0 vs Z",
        "Ho's Stage-4 Prefix Leaks into Negative Integers",
        "Prefix P^(4) is lhd_2-safe on N_0 — but violates Lemma 0 on Z via (11, 5 | -1, -7)"
    )

    P = [0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4]
    n_show = max(1, min(len(P), int(1 + t * 14)))
    for i in range(n_show):
        x = 6 + i * 6.0
        v = P[i]
        is_hit = (v in (11, 5)) and (t > 0.45)
        fc = "#3d262b" if is_hit else PANEL
        ec = RED if is_hit else (GREEN if v % 2 == 0 else BLUE)
        box = mpatches.FancyBboxPatch(
            (x, 29.0), 4.9, 6.2, boxstyle="round,pad=0.15,rounding_size=0.6",
            facecolor=fc, edgecolor=ec, linewidth=1.6 if is_hit else 1.1
        )
        ax.add_patch(box)
        ax.text(x + 2.45, 32.1, str(v), fontsize=11.5, color=CHALK,
                fontweight="bold", ha="center", va="center", family="monospace", parse_math=False)
        ax.text(x + 2.45, 27.3, f"#{i}", fontsize=7.5, color=MUTED,
                ha="center", va="center", family="monospace", parse_math=False)

    # Tail box showing -1, -7 in Z \ P
    if t > 0.42:
        alpha = min(1.0, (t - 0.42) / 0.25)
        tail = mpatches.FancyBboxPatch(
            (73.5, 29.0), 21.0, 6.2, boxstyle="round,pad=0.15,rounding_size=0.6",
            facecolor="#2d2024", edgecolor=RED, linewidth=1.4, linestyle="--", alpha=alpha
        )
        ax.add_patch(tail)
        ax.text(84.0, 33.0, "Z \\ P  (lhd_2 order)", fontsize=8.0, color=RED,
                ha="center", va="center", alpha=alpha, family="monospace", parse_math=False)
        ax.text(84.0, 30.6, "-1  <_2  -7  ...", fontsize=10.5, color=GOLD,
                fontweight="bold", ha="center", va="center", alpha=alpha, family="monospace", parse_math=False)

        # Draw 4-AP arcs: 11 -> 5 -> -1 -> -7 (step -6)
        x11, x5 = 6 + 4 * 6.0 + 2.45, 6 + 8 * 6.0 + 2.45
        xm1, xm7 = 78.8, 88.2
        for xa, xb, h in [(x11, x5, 4.0), (x5, xm1, 6.8), (xm1, xm7, 3.6)]:
            xs = np.linspace(xa, xb, 40)
            mid = 0.5 * (xa + xb)
            half = 0.5 * (xb - xa)
            ys = 26.2 - h * (1 - ((xs - mid) / half) ** 2)
            ax.plot(xs, ys, color=RED, linewidth=1.8, alpha=alpha)
        ax.text(50.0, 14.3,
                "4-AP with step r = -6:   11  ->  5  ->  -1  ->  -7",
                fontsize=12.5, color=GOLD, fontweight="bold", ha="center", va="center",
                alpha=alpha, family="monospace", parse_math=False)
        ax.text(50.0, 10.6,
                "In N_0, -1 and -7 do not exist (safe!).   In Z, 11 lhd_2 5  ==>  -1 lhd_2 -7 (2-in-P violation!).",
                fontsize=9.2, color=CHALK, ha="center", va="center", alpha=alpha,
                family="DejaVu Sans", parse_math=False)

    draw_footer(ax, 1, 5, "Verified in scripts/verify_195.py Check 1 (reproduces Ho's first 15 terms exactly).")
    return fig_to_pil(fig)


# ---------------------------------------------------------------------------
# Scene 3: Theorem 1 — Extremum Trap Theorem
# ---------------------------------------------------------------------------
def render_scene3(t: float) -> Image.Image:
    fig, ax = setup_fig()
    draw_header(
        ax,
        "SCENE 3  •  THEOREM 1 (EXTREMUM TRAP THEOREM)",
        "The Minimum Element -1 Traps All lhd_2-Safe Extensions",
        "If a_* = min(Z, <) appears in P, every safe Q = P W is confined to [M^-, M^+] = [min(B u {a_*}), max(B u {a_*})]"
    )

    # Number line
    ax.plot([8, 92], [23.0, 23.0], color=MUTED, linewidth=1.5)
    # Trap interval [M^-, M^+]
    trap = mpatches.FancyBboxPatch(
        (36, 20.6), 24, 4.8, boxstyle="round,pad=0.1,rounding_size=0.6",
        facecolor="#24352f", edgecolor=GREEN, linewidth=1.8
    )
    ax.add_patch(trap)
    ax.text(48, 29.8, "Trapped zone [M^-, M^+]", fontsize=9.8, color=GREEN,
            fontweight="bold", ha="center", va="center", family="DejaVu Sans", parse_math=False)

    # Points 0 and -1
    for px, lbl, bits, col in [
        (43.5, "-1  (min!)", "...111111", RED),
        (53.0, "0   (max)",  "...000000", BLUE),
    ]:
        ax.add_patch(mpatches.Circle((px, 23.0), 1.15, color=col, zorder=5))
        ax.text(px, 18.2, lbl, fontsize=9.0, color=col, fontweight="bold",
                ha="center", va="center", family="monospace", parse_math=False)
        ax.text(px, 15.6, bits, fontsize=8.0, color=MUTED,
                ha="center", va="center", family="monospace", parse_math=False)

    # Animated escape attempt x* > M^+
    if t > 0.15:
        u = min(1.0, (t - 0.15) / 0.35)
        xstar = 66.5
        ax.add_patch(mpatches.Circle((xstar, 23.0), 1.05, color=GOLD, zorder=5, alpha=u))
        ax.text(xstar, 18.2, "x* = max S", fontsize=8.8, color=GOLD, fontweight="bold",
                ha="center", va="center", alpha=u, family="monospace", parse_math=False)
        ax.text(xstar, 15.6, "in S", fontsize=7.6, color=MUTED,
                ha="center", va="center", alpha=u, family="DejaVu Sans", parse_math=False)

        if t > 0.45:
            v = min(1.0, (t - 0.45) / 0.35)
            xc, xd = 77.5, 88.5
            for xx, lbl in [(xc, "c = 2x*+1"), (xd, "d = 3x*+2")]:
                ax.add_patch(mpatches.Circle((xx, 23.0), 0.95, facecolor=BG, edgecolor=RED, linewidth=2.0, zorder=5, alpha=v))
                ax.text(xx, 18.2, lbl, fontsize=8.1, color=RED, fontweight="bold",
                        ha="center", va="center", alpha=v, family="monospace", parse_math=False)
                ax.text(xx, 15.6, "not in Q!", fontsize=7.6, color=RED,
                        ha="center", va="center", alpha=v, family="DejaVu Sans", parse_math=False)
            # arc from -1 -> x* -> c -> d
            for xa, xb in [(43.5, xstar), (xstar, xc), (xc, xd)]:
                xs = np.linspace(xa, xb, 30)
                mid, half = 0.5 * (xa + xb), 0.5 * (xb - xa)
                ys = 23.8 + (4.2 if xa < 50 else 3.4) * (1 - ((xs - mid) / half) ** 2)
                ax.plot(xs, ys, color=RED, linewidth=1.7, alpha=v)

            ax.text(50, 9.8,
                    "Since -1 <_2 x*, identity (1) forces c <_2 d  ==>  (-1, x*, c, d) is a 4-AP in C(Q)!",
                    fontsize=9.6, color=CHALK, ha="center", va="center", alpha=v,
                    family="DejaVu Sans", parse_math=False)
            ax.text(50, 35.2,
                    "Corollary 1a:  (0, -1) has NO proper lhd_2-safe extension  (and (-1, 0) none under rhd_2).",
                    fontsize=10.0, color=GOLD, fontweight="bold", ha="center", va="center",
                    alpha=v, family="DejaVu Sans", parse_math=False)

    draw_footer(ax, 2, 5, "Also holds for any 2^m-adic order whose minimum digit is 0 or 2^m - 1 (Z3 UNSAT in [-12, 12]).")
    return fig_to_pil(fig)


# ---------------------------------------------------------------------------
# Scene 4: Theorem 2 — Alternating 2-adic Order lhd_0
# ---------------------------------------------------------------------------
def render_scene4(t: float) -> Image.Image:
    fig, ax = setup_fig()
    draw_header(
        ax,
        "SCENE 4  •  THEOREM 2 (ALTERNATING 2-ADIC ORDERS)",
        "Flipping Bit Preferences Removes the Extremum Trap",
        "sigma^(0) = (1, 0, 1, 0, ...)  gives 3-AP-free lhd_0 with inf = -1/3 and sup = -2/3 outside Z"
    )

    # Bit-preference strip
    for k in range(8):
        x = 12 + k * 9.5
        sig = 1 - (k % 2)
        col = BLUE if sig == 1 else PURPLE
        alpha = max(0.0, min(1.0, (t * 2.0 - k * 0.08)))
        if alpha <= 0:
            continue
        card = mpatches.FancyBboxPatch(
            (x, 30.8), 7.8, 6.4, boxstyle="round,pad=0.15,rounding_size=0.6",
            facecolor=PANEL, edgecolor=col, linewidth=1.4, alpha=alpha
        )
        ax.add_patch(card)
        ax.text(x + 3.9, 35.3, f"bit k={k}", fontsize=7.8, color=MUTED,
                ha="center", va="center", alpha=alpha, family="monospace", parse_math=False)
        ax.text(x + 3.9, 32.7, f"{sig} < {1-sig}", fontsize=10.0, color=col,
                fontweight="bold", ha="center", va="center", alpha=alpha, family="monospace", parse_math=False)

    # Ordered [-6..6] strip under lhd_0
    if t > 0.35:
        a = min(1.0, (t - 0.35) / 0.30)
        ordered = [5, -3, 1, -1, 3, -5, 4, -4, 0, 6, -2, 2, -6]
        ax.text(50, 26.8, "Z ordered by lhd_0  (no minimum, no maximum — odd precedes even):",
                fontsize=9.5, color=CHALK, ha="center", va="center", alpha=a,
                family="DejaVu Sans", parse_math=False)
        # ghost inf/sup boxes
        for gx, glbl, gbits in [
            (4.8, "-1/3\n(not in Z)", "...0101"),
            (89.2, "-2/3\n(not in Z)", "...1010"),
        ]:
            ax.add_patch(mpatches.FancyBboxPatch(
                (gx, 18.8), 6.2, 5.4, boxstyle="round,pad=0.1,rounding_size=0.5",
                facecolor="#2b2236", edgecolor=PURPLE, linewidth=1.2, linestyle="--", alpha=a
            ))
            ax.text(gx + 3.1, 22.0, glbl, fontsize=6.6, color=PURPLE,
                    ha="center", va="center", alpha=a, family="DejaVu Sans", parse_math=False)
            ax.text(gx + 3.1, 19.7, gbits, fontsize=6.2, color=MUTED,
                    ha="center", va="center", alpha=a, family="monospace", parse_math=False)
        for idx, v in enumerate(ordered):
            x = 12.2 + idx * 5.88
            col = BLUE if v % 2 == 1 else GREEN
            ax.add_patch(mpatches.FancyBboxPatch(
                (x, 19.4), 5.0, 4.2, boxstyle="round,pad=0.08,rounding_size=0.5",
                facecolor=PANEL, edgecolor=col, linewidth=1.1, alpha=a
            ))
            ax.text(x + 2.5, 21.5, str(v), fontsize=9.8, color=CHALK, fontweight="bold",
                    ha="center", va="center", alpha=a, family="monospace", parse_math=False)

    if t > 0.62:
        a2 = min(1.0, (t - 0.62) / 0.25)
        ax.text(50, 14.0,
                "All four Ho axioms still hold:  3-AP-free  •  a <_0 b <=> c <_0 d  •  Lemma 1  •  2x, 2x+1 swap lhd_0 <-> lhd_1",
                fontsize=8.8, color=GOLD, fontweight="bold", ha="center", va="center",
                alpha=a2, family="DejaVu Sans", parse_math=False)
        ax.text(50, 10.2,
                "Theorem 1 is defeated — yet parity-block extensions STILL collide with Theorem 3!",
                fontsize=9.5, color=RED, ha="center", va="center", alpha=a2,
                family="DejaVu Sans", parse_math=False)

    draw_footer(ax, 3, 5, "Verified: 2-adic partial sums, strict order, anti-self-similarity, Lemma 1 on 100 random sets.")
    return fig_to_pil(fig)


# ---------------------------------------------------------------------------
# Scene 5: Theorem 3 — Parity-Block Reflection Obstruction
# ---------------------------------------------------------------------------
def render_scene5(t: float) -> Image.Image:
    fig, ax = setup_fig()
    draw_header(
        ax,
        "SCENE 5  •  THEOREM 3 (PARITY-BLOCK REFLECTION OBSTRUCTION)",
        "Wide Even Blocks Force O = empty and Break Q = P O E",
        "Holds for EVERY 3-AP-free order putting odd before even (including lhd_2, lhd_0, and all sigma_0 = 1)"
    )

    # Number line showing P = [L, U] = [-5, 5], e1 = -6, e2 = 6
    ax.plot([7, 93], [24.0, 24.0], color=MUTED, linewidth=1.4, zorder=1)
    # P box (opaque, sits over the line cleanly)
    ax.add_patch(mpatches.FancyBboxPatch(
        (36.5, 21.4), 21.0, 5.2, boxstyle="round,pad=0.1,rounding_size=0.6",
        facecolor="#24352f", edgecolor=GREEN, linewidth=1.6, zorder=2
    ))
    ax.text(47.0, 24.0, "P  [-5 ... 5]", fontsize=9.8, color=GREEN,
            fontweight="bold", ha="center", va="center", family="monospace", parse_math=False, zorder=3)

    # e1, e2 markers
    for ex, elbl in [(27.0, "e1 = -6"), (71.5, "e2 = 6")]:
        ax.add_patch(mpatches.Circle((ex, 24.0), 1.15, color=GOLD, zorder=5))
        ax.text(ex, 27.6, "in E", fontsize=7.8, color=MUTED,
                ha="center", va="center", family="DejaVu Sans", parse_math=False)
        ax.text(ex, 20.6, elbl, fontsize=8.8, color=GOLD, fontweight="bold",
                ha="center", va="center", family="monospace", parse_math=False)

    # Phase 1: x_max > B1 forces reflection across e1
    if t > 0.12:
        u = min(1.0, (t - 0.12) / 0.25)
        ax.add_patch(mpatches.Circle((62.5, 24.0), 0.9, color=BLUE, zorder=6, alpha=u))
        ax.text(62.5, 27.6, "x_max", fontsize=8.5, color=BLUE, fontweight="bold",
                ha="center", va="center", alpha=u, family="monospace", parse_math=False)
        ax.add_patch(mpatches.Circle((12.5, 24.0), 0.9, color=BLUE, zorder=6, alpha=u))
        ax.text(12.5, 20.6, "2e1 - x_max", fontsize=7.9, color=BLUE, fontweight="bold",
                ha="center", va="center", alpha=u, family="monospace", parse_math=False)
        # arc over left
        xs = np.linspace(12.5, 62.5, 50)
        ys = 24.6 + 8.6 * (1 - ((xs - 37.5) / 25.0) ** 2)
        ax.plot(xs, ys, color=BLUE, linewidth=1.8, linestyle="--", alpha=u)
        ax.text(27.0, 36.2, "x_max > B1  ==>  x_max + x_min <= 2 e1", fontsize=8.2,
                color=BLUE, fontweight="bold", ha="center", va="center", alpha=u,
                family="monospace", parse_math=False)

    # Phase 2: x_min < B2 forces reflection across e2
    if t > 0.40:
        v = min(1.0, (t - 0.40) / 0.25)
        ax.add_patch(mpatches.Circle((87.5, 24.0), 0.9, color=RED, zorder=6, alpha=v))
        ax.text(87.5, 20.6, "2e2 - x_min", fontsize=7.9, color=RED, fontweight="bold",
                ha="center", va="center", alpha=v, family="monospace", parse_math=False)
        xs2 = np.linspace(12.5, 87.5, 60)
        ys2 = 23.0 - 7.8 * (1 - ((xs2 - 50.0) / 37.5) ** 2)
        ax.plot(xs2, ys2, color=RED, linewidth=1.8, linestyle="--", alpha=v)
        ax.text(72.5, 36.2, "x_min < B2  ==>  x_max + x_min >= 2 e2", fontsize=8.2,
                color=RED, fontweight="bold", ha="center", va="center", alpha=v,
                family="monospace", parse_math=False)

    if t > 0.65:
        w = min(1.0, (t - 0.65) / 0.25)
        banner = mpatches.FancyBboxPatch(
            (8, 7.6), 84, 5.8, boxstyle="round,pad=0.2,rounding_size=0.8",
            facecolor="#332024", edgecolor=RED, linewidth=1.4, alpha=w
        )
        ax.add_patch(banner)
        ax.text(50, 10.5,
                "B1 = max(e1, 2e1 - L) < min(e2, 2e2 - U) = B2   ==>   O = empty   ==>   Q = P E fails (2-in-P)!",
                fontsize=9.4, color=CHALK, fontweight="bold", ha="center", va="center",
                alpha=w, family="DejaVu Sans", parse_math=False)

    draw_footer(ax, 4, 5, "Erdős #195 remains OPEN (k = 3 vs k = 4). Adversarial audit: 0 FATAL, 0 MODERATE open.")
    return fig_to_pil(fig)


def build_html():
    html = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>Erdős Problem #195 — 2-Adic Completion Obstructions</title>
<style>
  body { margin: 0; background: #101514; color: #ece9df; font-family: system-ui, sans-serif; display: flex; flex-direction: column; align-items: center; padding: 20px; }
  h1 { font-size: 20px; margin: 0 0 6px; color: #f3d46c; }
  p { margin: 0 0 14px; color: #9aa39a; font-size: 13px; max-width: 900px; text-align: center; }
  canvas { border: 1px solid #374642; border-radius: 10px; background: #161c1b; max-width: 100%; height: auto; }
  .controls { margin-top: 12px; display: flex; gap: 10px; align-items: center; flex-wrap: wrap; justify-content: center; }
  button { background: #1f2725; color: #ece9df; border: 1px solid #374642; border-radius: 6px; padding: 6px 12px; cursor: pointer; font-size: 13px; }
  button.active { border-color: #f3d46c; color: #f3d46c; }
  .note { margin-top: 10px; font-size: 12px; color: #8b948b; }
</style>
</head>
<body>
<h1>Erdős Problem #195 — Obstructions to 2-Adic Completion Extensions</h1>
<p>Interactive summary of Theorems 1–3 (partial result; does not settle k = 3 vs k = 4). Use the buttons below or press Play/Pause.</p>
<canvas id="c" width="960" height="540"></canvas>
<div class="controls">
  <button id="playBtn">Pause</button>
  <button class="scBtn" data-s="0">1. Overview</button>
  <button class="scBtn" data-s="1">2. Ho Leaks</button>
  <button class="scBtn" data-s="2">3. Thm 1 Trap</button>
  <button class="scBtn" data-s="3">4. Thm 2 Alt Order</button>
  <button class="scBtn" data-s="4">5. Thm 3 Obstruction</button>
</div>
<div class="note">Ignacio Rosales • github.com/Iro007/erdos-problem-195 • Verified by scripts/verify_195.py</div>
<script>
const canvas = document.getElementById('c');
const ctx = canvas.getContext('2d');
const BG='#161c1b', PANEL='#1f2725', EDGE='#374642', CHALK='#ece9df', MUTED='#9aa39a', GOLD='#f3d46c', GREEN='#9cd698', RED='#f08d9f', BLUE='#87c4eb', PURPLE='#c2a8f0';
let scene = 0, t = 0, playing = true, last = performance.now();
const DUR = 4200;

function rr(x,y,w,h,r,fill,stroke,lw=1.5,dash=[]){
  ctx.save(); ctx.beginPath(); ctx.setLineDash(dash);
  ctx.roundRect(x,y,w,h,r);
  if(fill){ ctx.fillStyle=fill; ctx.fill(); }
  if(stroke){ ctx.strokeStyle=stroke; ctx.lineWidth=lw; ctx.stroke(); }
  ctx.restore();
}
function txt(s,x,y,col=CHALK,sz=14,align='left',wt='normal',fam='system-ui, sans-serif'){
  ctx.save(); ctx.fillStyle=col; ctx.font=`${wt} ${sz}px ${fam}`; ctx.textAlign=align; ctx.textBaseline='middle';
  ctx.fillText(s,x,y); ctx.restore();
}
function header(tag,title,sub){
  rr(18,18,924,504,12,BG,EDGE,1.2);
  txt(tag,48,52,GOLD,11,'left','bold','monospace');
  txt(title,48,86,CHALK,24,'left','bold','Georgia, serif');
  txt(sub,48,118,MUTED,13,'left');
  ctx.strokeStyle=EDGE; ctx.beginPath(); ctx.moveTo(48,136); ctx.lineTo(912,136); ctx.stroke();
}
function footer(note){
  ctx.strokeStyle=EDGE; ctx.beginPath(); ctx.moveTo(48,482); ctx.lineTo(912,482); ctx.stroke();
  txt(note,48,501,MUTED,11,'left');
  for(let i=0;i<5;i++){ ctx.fillStyle=(i===scene)?GOLD:EDGE; ctx.beginPath(); ctx.arc(826+i*20,501,5,0,Math.PI*2); ctx.fill(); }
}

function drawScene0(u){
  header('ERDŐS PROBLEM #195 • PARTIAL RESULT','Why 2-Adic Completions Stall on Z','Largest k such that every bijection f: N -> Z has a monotone k-AP (known: k in {3, 4})');
  const cards=[
    [72,'1977','DEGS 1977','Every bijection has 3-AP (k >= 3)',BLUE,0],
    [286,'2022','Adenwalla 2022','5-AP-free bijection of Z (k <= 4)',GREEN,0.2],
    [500,'Sep 2026','Boon Suan Ho','#196 SOLVED on N_0 via lhd_2',GOLD,0.4],
    [714,'Dec 2026','Erdős #195 (OPEN)','Can Extend lift to Z? Thms 1-3',RED,0.6],
  ];
  for(const [x,yr,nm,ds,col,t0] of cards){
    const a=Math.max(0,Math.min(1,(u-t0)/0.25)); if(a<=0) continue;
    ctx.globalAlpha=a;
    rr(x,185,176,175,10,PANEL,col,1.8);
    txt(yr,x+88,220,col,13,'center','bold','monospace');
    txt(nm,x+88,266,CHALK,14,'center','bold');
    txt(ds,x+88,318,MUTED,11,'center');
    ctx.globalAlpha=1;
  }
  rr(72,398,818,52,8,'#252f2d',GOLD,1.2);
  txt('Ignacio Rosales  •  3 verified theorems (Z3 + exact arithmetic)  •  github.com/Iro007/erdos-problem-195',481,424,CHALK,13,'center');
  footer('Partial result: does not settle k = 3 vs k = 4.');
}

function drawScene1(u){
  header('SCENE 2 • HO ON N_0 vs Z',"Ho's Stage-4 Prefix Leaks into Negative Integers",'P^(4) is lhd_2-safe on N_0, but fails on Z via (11, 5 | -1, -7)');
  const P=[0,1,3,2,11,7,15,9,5,6,4];
  const n=Math.max(1,Math.min(P.length,Math.floor(1+u*14)));
  for(let i=0;i<n;i++){
    const x=56+i*58, v=P[i], hit=(v===11||v===5)&&u>0.42;
    rr(x,196,48,58,6,hit?'#3d262b':PANEL,hit?RED:(v%2===0?GREEN:BLUE),hit?2:1.2);
    txt(String(v),x+24,225,CHALK,15,'center','bold','monospace');
    txt('#'+i,x+24,270,MUTED,10,'center','normal','monospace');
  }
  if(u>0.42){
    const a=Math.min(1,(u-0.42)/0.25); ctx.globalAlpha=a;
    rr(706,196,196,58,6,'#2d2024',RED,1.6,[6,4]);
    txt('Z \\ P (lhd_2 order)',804,213,RED,11,'center','normal','monospace');
    txt('-1  <_2  -7  ...',804,236,GOLD,14,'center','bold','monospace');
    const pts=[56+4*58+24,56+8*58+24,760,848];
    const hs=[46,72,42];
    ctx.strokeStyle=RED; ctx.lineWidth=2.2;
    for(let i=0;i<3;i++){
      ctx.beginPath(); ctx.moveTo(pts[i],282);
      ctx.quadraticCurveTo((pts[i]+pts[i+1])/2,282+hs[i]*2,pts[i+1],282); ctx.stroke();
    }
    txt('4-AP with step r = -6:   11 -> 5 -> -1 -> -7',480,396,GOLD,16,'center','bold','monospace');
    txt('In N_0, -1 and -7 do not exist (safe!). In Z, 11 <_2 5 forces -1 <_2 -7 (2-in-P violation).',480,432,CHALK,13,'center');
    ctx.globalAlpha=1;
  }
  footer('Verified in scripts/verify_195.py Check 1.');
}

function drawScene2(u){
  header('SCENE 3 • THEOREM 1 (EXTREMUM TRAP)','The Minimum Element -1 Traps All lhd_2-Safe Extensions','Every finite safe Q = P W stays inside [M^-, M^+] = [min(B u {a_*}), max(B u {a_*})]');
  ctx.strokeStyle=MUTED; ctx.lineWidth=2; ctx.beginPath(); ctx.moveTo(80,310); ctx.lineTo(880,310); ctx.stroke();
  rr(340,286,230,48,8,'#24352f',GREEN,2);
  txt('Trapped zone [M^-, M^+]',455,264,GREEN,13,'center','bold');
  [[410,'-1 (min!)','...111111',RED],[505,'0 (max)','...000000',BLUE]].forEach(([x,l,b,c])=>{
    ctx.fillStyle=c; ctx.beginPath(); ctx.arc(x,310,11,0,Math.PI*2); ctx.fill();
    txt(l,x,352,c,12,'center','bold','monospace'); txt(b,x,376,MUTED,11,'center','normal','monospace');
  });
  if(u>0.15){
    const a=Math.min(1,(u-0.15)/0.3); ctx.globalAlpha=a;
    ctx.fillStyle=GOLD; ctx.beginPath(); ctx.arc(640,310,10,0,Math.PI*2); ctx.fill();
    txt('x* = max S',640,352,GOLD,12,'center','bold','monospace');
    ctx.globalAlpha=1;
  }
  if(u>0.42){
    const b=Math.min(1,(u-0.42)/0.3); ctx.globalAlpha=b;
    [[745,'c = 2x*+1'],[850,'d = 3x*+2']].forEach(([x,l])=>{
      ctx.fillStyle=BG; ctx.beginPath(); ctx.arc(x,310,9,0,Math.PI*2); ctx.fill();
      ctx.strokeStyle=RED; ctx.lineWidth=2.5; ctx.stroke();
      txt(l,x,352,RED,11,'center','bold','monospace'); txt('not in Q!',x,376,RED,11,'center');
    });
    const arcs=[[410,640,70],[640,745,52],[745,850,52]];
    ctx.strokeStyle=RED; ctx.lineWidth=2;
    for(const [x1,x2,h] of arcs){ ctx.beginPath(); ctx.moveTo(x1,302); ctx.quadraticCurveTo((x1+x2)/2,302-h,x2,302); ctx.stroke(); }
    txt('Corollary 1a: (0, -1) has NO proper lhd_2-safe extension (and (-1, 0) none under rhd_2).',480,184,GOLD,14,'center','bold');
    txt('(-1, x*, c, d) is a forced 4-AP in C(Q) because -1 <_2 x* implies c <_2 d!',480,432,CHALK,13,'center');
    ctx.globalAlpha=1;
  }
  footer('Z3 UNSAT in [-12, 12] + unconditional proof in PROOF.md Theorem 1.');
}

function drawScene3(u){
  header('SCENE 4 • THEOREM 2 (ALTERNATING 2-ADIC ORDERS)','Flipping Bit Preferences Removes the Extremum Trap','sigma^(0) = (1, 0, 1, 0, ...) has inf = -1/3 and sup = -2/3 outside Z');
  for(let k=0;k<8;k++){
    const a=Math.max(0,Math.min(1,u*2.2-k*0.09)); if(a<=0) continue;
    const x=116+k*92, s=1-(k%2), col=s===1?BLUE:PURPLE;
    ctx.globalAlpha=a;
    rr(x,172,76,64,7,PANEL,col,1.6);
    txt('bit k='+k,x+38,191,MUTED,10,'center','normal','monospace');
    txt(`${s} < ${1-s}`,x+38,217,col,13,'center','bold','monospace');
    ctx.globalAlpha=1;
  }
  if(u>0.35){
    const a=Math.min(1,(u-0.35)/0.3); ctx.globalAlpha=a;
    txt('Z ordered by lhd_0 (no minimum, no maximum — odd precedes even):',480,276,CHALK,13,'center');
    rr(42,298,66,52,6,'#2b2236',PURPLE,1.4,[4,3]); txt('-1/3',75,316,PURPLE,11,'center','bold','monospace'); txt('...0101',75,335,MUTED,9,'center','normal','monospace');
    rr(852,298,66,52,6,'#2b2236',PURPLE,1.4,[4,3]); txt('-2/3',885,316,PURPLE,11,'center','bold','monospace'); txt('...1010',885,335,MUTED,9,'center','normal','monospace');
    const ord=[5,-3,1,-1,3,-5,4,-4,0,6,-2,2,-6];
    ord.forEach((v,i)=>{
      const x=118+i*56, col=(Math.abs(v)%2===1)?BLUE:GREEN;
      rr(x,302,48,44,6,PANEL,col,1.2);
      txt(String(v),x+24,324,CHALK,13,'center','bold','monospace');
    });
    ctx.globalAlpha=1;
  }
  if(u>0.6){
    const a=Math.min(1,(u-0.6)/0.25); ctx.globalAlpha=a;
    txt('All four Ho axioms hold: 3-AP-free • comparison identity • Lemma 1 • anti-self-similarity lhd_0 <-> lhd_1',480,398,GOLD,12.5,'center','bold');
    txt('Theorem 1 is defeated — yet parity-block extensions Q = P O E STILL hit Theorem 3!',480,434,RED,13,'center');
    ctx.globalAlpha=1;
  }
  footer('Verified in scripts/verify_195.py Check 3 (incl. 2-adic congruences & Lemma 1).');
}

function drawScene4(u){
  header('SCENE 5 • THEOREM 3 (PARITY-BLOCK OBSTRUCTION)','Wide Even Blocks Force O = empty and Break Q = P O E','Holds for every 3-AP-free order putting odd before even (including lhd_2 and lhd_0)');
  ctx.strokeStyle=MUTED; ctx.lineWidth=2; ctx.beginPath(); ctx.moveTo(68,302); ctx.lineTo(892,302); ctx.stroke();
  rr(354,276,204,52,8,'#24352f',GREEN,1.8);
  txt('P  [-5 ... 5]',456,302,GREEN,13,'center','bold','monospace');
  [[262,'e1 = -6'],[688,'e2 = 6']].forEach(([x,l])=>{
    ctx.fillStyle=GOLD; ctx.beginPath(); ctx.arc(x,302,11,0,Math.PI*2); ctx.fill();
    txt('in E',x,268,MUTED,10,'center');
    txt(l,x,334,GOLD,12,'center','bold','monospace');
  });
  if(u>0.12){
    const a=Math.min(1,(u-0.12)/0.25); ctx.globalAlpha=a;
    ctx.fillStyle=BLUE; ctx.beginPath(); ctx.arc(600,302,9,0,Math.PI*2); ctx.fill();
    ctx.beginPath(); ctx.arc(124,302,9,0,Math.PI*2); ctx.fill();
    txt('x_max',600,268,BLUE,12,'center','bold','monospace');
    txt('2e1 - x_max',124,334,BLUE,11,'center','bold','monospace');
    ctx.strokeStyle=BLUE; ctx.lineWidth=2.2; ctx.setLineDash([6,4]);
    ctx.beginPath(); ctx.moveTo(600,294); ctx.quadraticCurveTo(362,158,124,294); ctx.stroke(); ctx.setLineDash([]);
    txt('x_max > B1 => x_max+x_min <= 2e1',270,174,BLUE,11.5,'center','bold','monospace');
    ctx.globalAlpha=1;
  }
  if(u>0.4){
    const a=Math.min(1,(u-0.4)/0.25); ctx.globalAlpha=a;
    ctx.fillStyle=RED; ctx.beginPath(); ctx.arc(836,302,9,0,Math.PI*2); ctx.fill();
    txt('2e2 - x_min',836,334,RED,11,'center','bold','monospace');
    ctx.strokeStyle=RED; ctx.lineWidth=2.2; ctx.setLineDash([6,4]);
    ctx.beginPath(); ctx.moveTo(124,312); ctx.quadraticCurveTo(480,446,836,312); ctx.stroke(); ctx.setLineDash([]);
    txt('x_min < B2 => x_max+x_min >= 2e2',696,174,RED,11.5,'center','bold','monospace');
    ctx.globalAlpha=1;
  }
  if(u>0.65){
    const a=Math.min(1,(u-0.65)/0.25); ctx.globalAlpha=a;
    rr(72,402,816,52,8,'#332024',RED,1.5);
    txt('B1 = max(e1, 2e1 - L) < min(e2, 2e2 - U) = B2   ==>   O = empty   ==>   Q = P E fails (2-in-P)!',480,428,CHALK,12.5,'center','bold');
    ctx.globalAlpha=1;
  }
  footer('Erdős #195 remains OPEN (k = 3 vs k = 4). Audit: 0 FATAL, 0 MODERATE open.');
}

const fns=[drawScene0,drawScene1,drawScene2,drawScene3,drawScene4];
function frame(now){
  const dt=now-last; last=now;
  if(playing){ t+=dt/DUR; if(t>=1){ t=0; scene=(scene+1)%5; } }
  ctx.clearRect(0,0,960,540);
  fns[scene](Math.min(1,t));
  document.querySelectorAll('.scBtn').forEach(b=>b.classList.toggle('active',Number(b.dataset.s)===scene));
  requestAnimationFrame(frame);
}
document.getElementById('playBtn').onclick=(e)=>{ playing=!playing; e.target.textContent=playing?'Pause':'Play'; };
document.querySelectorAll('.scBtn').forEach(b=>b.onclick=()=>{ scene=Number(b.dataset.s); t=0.99; playing=false; document.getElementById('playBtn').textContent='Play'; });
requestAnimationFrame(frame);
</script>
</body>
</html>
"""
    (ANIM_DIR / "erdos195_animation.html").write_text(html, encoding="utf-8")


def main():
    scenes = [
        ("scene1_title", render_scene1, 34),
        ("scene2_ho_leak", render_scene2, 34),
        ("scene3_thm1_trap", render_scene3, 36),
        ("scene4_thm2_alt", render_scene4, 36),
        ("scene5_thm3_block", render_scene5, 36),
    ]
    all_frames = []
    for name, fn, count in scenes:
        for i in range(count):
            t = i / (count - 1)
            img = fn(t)
            all_frames.append(img)
            if i == count - 1:
                img.save(FRAMES_DIR / f"{name}.png")
    gif_path = ANIM_DIR / "erdos195_resolution.gif"
    all_frames[0].save(
        gif_path,
        save_all=True,
        append_images=all_frames[1:],
        duration=110,
        loop=0,
        optimize=True,
    )
    build_html()
    size_mb = gif_path.stat().st_size / (1024 * 1024)
    print(f"Generated {len(all_frames)} frames -> {gif_path} ({size_mb:.2f} MB)")
    print(f"Generated HTML5 -> {ANIM_DIR / 'erdos195_animation.html'}")


if __name__ == "__main__":
    main()
