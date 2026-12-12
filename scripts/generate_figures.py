#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate three publication-grade vector PDF figures for ARR-2026-15XPZCFB4T847870 v2."""

from __future__ import annotations

import pathlib
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
FIG_DIR = REPO_ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
    "pdf.fonttype": 42,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85))

    # Panel A: Theta(n) exposure-order asymmetry vs m
    ms = np.arange(2, 17)
    blk_ratio = ms.astype(float)
    lf_step0_ratio = np.array([
        float(Fraction(int(m) * (2 ** (2 * int(m) - 2)), ((2 ** int(m)) - 1) ** 2))
        for m in ms
    ])
    ax1.plot(ms, blk_ratio, "o-", color="#1b4965", lw=2.0, ms=4.5,
             label=r"Block-spin macro-first: exact ratio $= m$")
    ax1.plot(ms, lf_step0_ratio, "s-", color="#c1121f", lw=2.0, ms=4.5,
             label=r"Binary LF indicator ($\{0,1\}^{m+1}$): step-0 ratio $> m/4$")
    ax1.plot(ms, ms / 4.0, "--", color="#6c757d", lw=1.2,
             label=r"Asymptotic lower bound $m/4$")
    ax1.axhline(1.0, color="#2a9d8f", ls=":", lw=1.4, label=r"Leaves-first baseline ($= 1$, exact $\mathrm{Var}$)")
    ax1.set_xlabel(r"Number of microscopic leaves $m$")
    ax1.set_ylabel(r"Exposure-order ratio $\sum \widetilde{\mathrm{osc}}_k^2 / m$")
    ax1.set_title(r"(a) Sharp $\Theta(n)$ Exposure-Order Asymmetry")
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel B: Broadcast Star K_{1,6} (n = 7) vs persistence rho
    m = 6
    rhos = np.linspace(0.0, 1.0, 201)
    var_star = ((1.0 + m * rhos) ** 2 + m * (1.0 - rhos ** 2)) / 4.0
    gamma_bd = ((1.0 + m * rhos) ** 2 + m) / 4.0
    naive_bd = np.full_like(rhos, (m + 1) / 4.0)

    ax2.plot(rhos, gamma_bd, "-", color="#1b4965", lw=2.1,
             label=r"$\Gamma$-matrix bound $\frac{1}{4}((1+m\rho)^2 + m)$")
    ax2.plot(rhos, var_star, "--", color="#c1121f", lw=2.1,
             label=r"Exact $\mathrm{Var}(F) = \frac{1}{4}((1+m\rho)^2 + m(1-\rho^2))$")
    ax2.plot(rhos, naive_bd, ":", color="#2a9d8f", lw=2.0,
             label=r"Naive v1 product bound $(m+1)/4 = 7/4$")
    ax2.fill_between(rhos, naive_bd, var_star, where=(var_star > naive_bd),
                     color="#c1121f", alpha=0.10, label="v1 violation region")
    ax2.annotate(r"$\rho=1$: $\mathrm{Var}=49/4$" + "\n" + r"($7\times$ naive; $\Gamma$-gap $= 6/4$)",
                 xy=(1.0, 49.0 / 4.0), xytext=(0.45, 11.2),
                 arrowprops=dict(arrowstyle="->", color="#333333", lw=0.9),
                 fontsize=8.2, bbox=dict(boxstyle="round,pad=0.25", fc="#fff8f0", ec="#cccccc"))
    ax2.set_xlabel(r"Persistence parameter $\rho$")
    ax2.set_ylabel(r"Variance / Doob seminorm squared")
    ax2.set_title(r"(b) Broadcast Star $K_{1,6}$ ($n=7$, $\mathrm{osc}_k=1$)")
    ax2.grid(True, alpha=0.25, ls="--")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_exposure_order_asymmetry.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85))

    # Panel A: Per-site variance vs persistence rho on Markov polymer chain
    rhos = np.linspace(0.0, 0.85, 250)
    schur_site = 1.0 / (4.0 * (1.0 - rhos) ** 2)
    bulk_var = (1.0 + rhos) / (4.0 * (1.0 - rhos))
    n7_var = (7.0 * (1.0 + rhos) / (1.0 - rhos) - 2.0 * rhos * (1.0 - rhos ** 7) / (1.0 - rhos) ** 2) / 28.0
    naive_site = np.full_like(rhos, 0.25)

    ax1.semilogy(rhos, schur_site, "-", color="#1b4965", lw=2.1,
                 label=r"Volume-uniform Schur $\Gamma$-ceiling $\frac{1}{4(1-\rho)^2}$")
    ax1.semilogy(rhos, bulk_var, "--", color="#c1121f", lw=2.0,
                 label=r"Bulk exact $\lim_{n\to\infty}\mathrm{Var}(F)/n = \frac{1+\rho}{4(1-\rho)}$")
    ax1.semilogy(rhos, n7_var, "-.", color="#e07a5f", lw=1.8,
                 label=r"Finite chain $n=7$ exact $\mathrm{Var}(F)/7$")
    ax1.semilogy(rhos, naive_site, ":", color="#2a9d8f", lw=2.0,
                 label=r"Naive v1 bound $1/4$ (violated $\forall \rho > 0$)")
    ax1.set_xlabel(r"Markov persistence $\rho \in [0, 0.85]$")
    ax1.set_ylabel(r"Per-site variance $\mathrm{Var}(F)/n$ (log scale)")
    ax1.set_title(r"(a) Markov Polymer Chain: Schur $\Gamma$-Ceiling vs. Exact Law")
    ax1.grid(True, which="both", alpha=0.22, ls="--")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel B: Toeplitz upper-triangular Gamma^{(8)}(3/4) heatmap
    n = 8
    rho_val = 0.75
    G = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            G[i, j] = rho_val ** (j - i)
    im = ax2.imshow(G, cmap="YlGnBu", vmin=0.0, vmax=1.0, aspect="equal")
    for i in range(n):
        for j in range(n):
            if j >= i:
                txt = f"{G[i, j]:.2f}" if j > i else "1"
                color = "white" if G[i, j] > 0.55 else "#111111"
                ax2.text(j, i, txt, ha="center", va="center", fontsize=7.2, color=color)
            else:
                ax2.text(j, i, "0", ha="center", va="center", fontsize=7.0, color="#999999")
    cbar = fig.colorbar(im, ax=ax2, fraction=0.046, pad=0.04)
    cbar.set_label(r"$\Gamma_{ij} = \rho^{j-i}$")
    ax2.set_xticks(range(n))
    ax2.set_yticks(range(n))
    ax2.set_xticklabels([str(k + 1) for k in range(n)])
    ax2.set_yticklabels([str(k + 1) for k in range(n)])
    ax2.set_xlabel(r"Future coordinate index $j$")
    ax2.set_ylabel(r"Exposure step $i$")
    ax2.set_title(r"(b) Upper-Triangular Toeplitz Matrix $\Gamma^{(8)}(\rho=3/4)$")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_markov_gamma_schur_vs_naive.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85))

    # Panel A: 3-spin parity-switch bar comparison
    labels = [
        "Naive v1\n" + r"$\mathrm{osc}_1(F)$",
        "v1 Rem. 3.6\n" + r"$(\Gamma^{\mathrm{marg}}\mathrm{osc})_1$",
        "True cond.\n" + r"$\widetilde{\mathrm{osc}}_1(F)$",
        "Joint-suffix\n" + r"$(\Gamma^{\mathrm{joint}}\mathrm{osc})_1$",
        "True Doob\n" + r"$2\sqrt{\mathbb{E}[\Delta_1^2]}$",
    ]
    vals = [0.0, 0.0, 1.0, 1.0, 1.0]
    colors = ["#c1121f", "#e07a5f", "#2a9d8f", "#1b4965", "#457b9d"]
    bars = ax1.bar(range(len(labels)), vals, color=colors, width=0.58, edgecolor="#222222", lw=0.7)
    for bar, v in zip(bars, vals):
        ax1.text(bar.get_x() + bar.get_width() / 2.0, v + 0.04,
                 f"{v:.0f}" + (" (FAILS)" if v == 0.0 else " (EXACT)"),
                 ha="center", va="bottom", fontsize=7.6,
                 color="#a00000" if v == 0.0 else "#113344", fontweight="bold")
    ax1.set_xticks(range(len(labels)))
    ax1.set_xticklabels(labels, fontsize=7.8)
    ax1.set_ylim(0.0, 1.28)
    ax1.set_ylabel(r"Step-1 oscillation modulus")
    ax1.set_title(r"(a) 3-Spin Parity Switch ($F=\mathbf{1}\{X_2=X_3\}$): Marginal vs. Joint $\Gamma$")
    ax1.grid(True, axis="y", alpha=0.25, ls="--")

    # Panel B: (d, Delta=2) scaling dichotomy & decoupling-failure UV blow-up
    ks = np.arange(0, 7)
    ax2.semilogy(ks, 2.0 ** ((3 - 4) * ks), "v-", color="#2a9d8f", lw=1.9, ms=5.0,
                 label=r"$d=3, \Delta=2$ with (H-DEC-$\Gamma$): $2^{-k}$ (UV decay)")
    ax2.semilogy(ks, np.ones_like(ks, dtype=float), "o-", color="#1b4965", lw=2.2, ms=5.0,
                 label=r"$d=4, \Delta=2$ with (H-DEC-$\Gamma$): $1$ (exact cancellation)")
    ax2.semilogy(ks, 2.0 ** ((5 - 4) * ks), "^-", color="#e07a5f", lw=1.9, ms=5.0,
                 label=r"$d=5, \Delta=2$ with (H-DEC-$\Gamma$): $2^{k}$ (divergent)")
    ax2.semilogy(ks, 16.0 ** ks, "s--", color="#c1121f", lw=2.0, ms=4.8,
                 label=r"$d=4, \Delta=2$ without (H-DEC-$\Gamma$): $16^{k}$ (extensive blow-up)")
    ax2.set_xlabel(r"Renormalization group scale $k$")
    ax2.set_ylabel(r"Normalized Doob seminorm factor (log scale)")
    ax2.set_title(r"(b) $(d, \Delta=2)$ Scaling Dichotomy & (H-DEC-$\Gamma$) Necessity")
    ax2.grid(True, which="both", alpha=0.22, ls="--")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_parity_switch_and_4d_scaling.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> int:
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 vector PDF figures in", FIG_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
