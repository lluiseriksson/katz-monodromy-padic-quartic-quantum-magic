#!/usr/bin/env python3
"""
Generate publication-grade 300-DPI STIX figures for Cycle #20:
Katz-Deligne Monodromy, Exact p-Adic Multiplicative Quartic Magic,
Birch Cubic Fourth Moments, Parity-Reflection Symplectic Jumps,
and Stabilizer-Fidelity Density Barriers.
"""
from fractions import Fraction
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 9.0,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.linewidth": 0.9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})

OUT_DIR = Path(__file__).resolve().parent.parent.joinpath("paper")
OUT_DIR.mkdir(parents=True, exist_ok=True)


def primes_up_to(n: int) -> list[int]:
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i, ok in enumerate(sieve) if ok]


def xi_phase_fft(d: int, phases: np.ndarray) -> float:
    """Compute Xi_d(|psi>) = (1/d) sum_{a,b} |<psi|X^a Z^b|psi>|^4 via FFT in O(d^2 log d)."""
    psi = phases / np.sqrt(d)
    total = 0.0
    for a in range(d):
        shifted = np.roll(psi, -a)
        corr = psi * np.conj(shifted)
        spec = np.fft.fft(corr)
        total += float(np.sum(np.abs(spec) ** 4))
    return total / d


def xi_vec_fft(psi: np.ndarray) -> float:
    d = len(psi)
    total = 0.0
    for a in range(d):
        shifted = np.roll(psi, -a)
        corr = psi * np.conj(shifted)
        spec = np.fft.fft(corr)
        total += float(np.sum(np.abs(spec) ** 4))
    return total / d


def f_padic_exact(p: int, e: int) -> Fraction:
    num = ((e + 2) * (e + 1) // 2) * p * p - e * (e + 2) * p + ((e + 1) * e // 2)
    return Fraction(num, p ** (e + 2))


def xi_quartic_2adic_exact(e: int) -> Fraction:
    if e <= 2:
        return Fraction(1, 1)
    if e == 3:
        return Fraction(3, 4)
    return Fraction(e * e - 7 * e + 26, 2 ** e)


def xi_quartic_3adic_exact(e: int) -> Fraction:
    if e == 1:
        return Fraction(1, 1)
    return f_padic_exact(3, e - 1)


def make_fig1():
    ps = [p for p in primes_up_to(127) if p >= 19]
    curves = {k: [] for k in [3, 4, 5, 6, 7, 8]}
    kloost = []
    for p in ps:
        x = np.arange(p, dtype=np.int64)
        for k in [3, 4, 5, 6, 7, 8]:
            vals = np.array([pow(int(t), k, p) for t in x], dtype=np.float64)
            ph = np.exp(2j * np.pi * vals / p)
            curves[k].append(p * xi_phase_fft(p, ph))
        inv_vals = np.array([0 if t == 0 else pow(int(t), p - 2, p) for t in x], dtype=np.float64)
        ph_kl = np.exp(2j * np.pi * inv_vals / p)
        kloost.append(p * xi_phase_fft(p, ph_kl))

    fig, ax = plt.subplots(figsize=(7.8, 4.5))
    ax.axhline(2.0, color="#555555", ls=":", lw=1.0, zorder=1)
    ax.axhline(3.0, color="#555555", ls="--", lw=1.0, zorder=1)
    ax.axhline(4.0, color="#555555", ls="-.", lw=1.0, zorder=1)

    ax.plot(ps, curves[3], "o-", color="#1b9e77", lw=1.7, ms=4.2,
            label=r"$k=3$ Alltop ($2 - 1/p \to 2$)")
    ax.plot(ps, curves[4], "s-", color="#2b5c8f", lw=1.8, ms=4.2,
            label=r"$k=4$ exact quartic ($3 - 3/p + 1/p^2 \to 3$)")
    ax.plot(ps, curves[5], "^-", color="#7570b3", lw=1.3, ms=4.0, alpha=0.9,
            label=r"$k=5$ odd ($\mathrm{SU}(3) \to 3$)")
    ax.plot(ps, curves[7], "v-", color="#66a61e", lw=1.3, ms=4.0, alpha=0.85,
            label=r"$k=7$ odd ($\mathrm{SU}(5) \to 3$)")
    ax.plot(ps, kloost, "d--", color="#e6ab02", lw=1.3, ms=4.0, alpha=0.9,
            label=r"Kloosterman $x^{-1}$ ($\mathrm{SL}(4) \to 3$)")
    ax.plot(ps, curves[6], "D-", color="#d95f02", lw=1.7, ms=4.2,
            label=r"$k=6$ even ($\mathrm{Sp}(4) \to 4$)")
    ax.plot(ps, curves[8], "P-", color="#e7298a", lw=1.6, ms=4.5,
            label=r"$k=8$ even ($\mathrm{Sp}(6) \to 4$)")

    ax.text(126.0, 2.08, r"Alltop / SIC limit $= 2$", ha="right", va="bottom", fontsize=8.8, color="#333333")
    ax.text(126.0, 3.12, r"Unitary $\mathrm{SU}(k-2)$ & $\mathrm{SL}(4)$ limit $= 3$", ha="right", va="bottom", fontsize=8.8, color="#333333")
    ax.text(65.0, 4.35, r"Symplectic $\mathrm{Sp}(k-2)$ limit $= 4$", ha="center", va="bottom", fontsize=8.8, color="#333333")
    ax.annotate(r"$k=7$ at $p=43$ ($7\mid p-1$)", xy=(43.2, 4.72), xytext=(51, 4.59),
                arrowprops=dict(arrowstyle="->", color="#66a61e", lw=0.9),
                fontsize=8.0, color="#447310")

    ax.set_xlabel(r"Prime dimension $p$")
    ax.set_ylabel(r"Scaled stabilizer sum $p\,\Xi_p(|\psi_f\rangle)$")
    ax.set_title("Katz–Deligne Monodromy Staircase of Phase-State Stabilizer Magic")
    ax.set_xlim(16, 130)
    ax.set_ylim(1.72, 4.82)
    ax.grid(True, alpha=0.25, lw=0.6)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.17), ncol=2, frameon=True, framealpha=0.95)
    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig1_katz_monodromy_staircase.png"), bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 4.1))

    # Left panel: scaled p^e * Xi_{p^e} vs exponent e
    es = list(range(1, 9))
    for p, col, mk in [(5, "#2b5c8f", "s-"), (7, "#1b9e77", "o-"), (11, "#7570b3", "^-")]:
        vals = [float(f_padic_exact(p, e) * (p ** e)) for e in es]
        ax1.plot(es, vals, mk, color=col, lw=1.6, ms=4.5, label=rf"$p={p}$ (coprime to $6$)")
    vals3 = [float(xi_quartic_3adic_exact(e) * (3 ** e)) for e in es]
    ax1.plot(es, vals3, "D--", color="#d95f02", lw=1.5, ms=4.5, label=r"$p=3$ (shifted $f(3,e-1)$)")

    es2 = list(range(1, 9))
    vals2_exact = [float(xi_quartic_2adic_exact(e) * (2 ** e)) for e in es2]
    vals2_unsigned = [float((2 ** e) if e <= 3 else (e * e - e + 2)) for e in es2]
    ax1.plot(es2, vals2_exact, "P-", color="#e7298a", lw=1.9, ms=5.5,
             label=r"$p=2$ exact ($e^2-7e+26$, $e\geq 4$)")
    ax1.plot(es2[2:], vals2_unsigned[2:], "x:", color="#888888", lw=1.2, ms=5.0,
             label=r"$p=2$ unsigned ($e^2-e+2$)")

    ax1.annotate(r"$d=8$: $\Xi_8=3/4$", xy=(3, 6.0), xytext=(3.55, 2.2),
                 arrowprops=dict(arrowstyle="->", color="#e7298a", lw=0.9),
                 fontsize=8.3, color="#a81360")
    ax1.annotate(r"$d=32$: $\Xi_{32}=1/2$", xy=(5, 16.0), xytext=(5.35, 9.0),
                 arrowprops=dict(arrowstyle="->", color="#e7298a", lw=0.9),
                 fontsize=8.3, color="#a81360")

    ax1.set_xlabel(r"Prime-power exponent $e$ ($d = p^e$)")
    ax1.set_ylabel(r"Scaled quartic sum $d\,\Xi_d(|\psi_{x^4}\rangle)$")
    ax1.set_title(r"$p$-Adic Quadratic Growth & $2$-Adic Sign Anomaly")
    ax1.set_xlim(0.7, 8.3)
    ax1.set_ylim(0, 62)
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="upper left", fontsize=7.8, frameon=True, framealpha=0.95)

    # Right panel: M_2(|psi_{x^4}>) vs log_2(d)
    ps_right = [p for p in primes_up_to(997) if p >= 5]
    x_p = [np.log2(p) for p in ps_right]
    y_p = [-np.log2(float(f_padic_exact(p, 1))) for p in ps_right]
    ax2.plot(x_p, y_p, "-", color="#2b5c8f", lw=1.8, label=r"Prime $d=p$ ($\log_2 p - \log_2 3$)")

    # Square-free semiprimes d = p*q (coprime to 6)
    semi_x, semi_y = [], []
    small_p = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    for i in range(len(small_p)):
        for j in range(i + 1, len(small_p)):
            d = small_p[i] * small_p[j]
            if d <= 1024:
                xi = float(f_padic_exact(small_p[i], 1) * f_padic_exact(small_p[j], 1))
                semi_x.append(np.log2(d))
                semi_y.append(-np.log2(xi))
    ax2.scatter(semi_x, semi_y, s=22, color="#1b9e77", alpha=0.85, zorder=3,
                label=r"Semiprimes $p_1 p_2$ ($-2\log_2 3$ shift)")

    # Prime powers 5^e, 7^e, 2^e
    for p, col, mk, lbl in [(5, "#d95f02", "s--", r"Powers $5^e$"),
                            (2, "#e7298a", "P-", r"Powers $2^e$")]:
        xs, ys = [], []
        for e in range(2, 11):
            d = p ** e
            if d <= 1024:
                xi = float(xi_quartic_2adic_exact(e) if p == 2 else f_padic_exact(p, e))
                xs.append(np.log2(d))
                ys.append(-np.log2(xi))
        ax2.plot(xs, ys, mk, color=col, lw=1.5, ms=4.8, label=lbl)

    ax2.set_xlabel(r"Log-dimension $\log_2 d$")
    ax2.set_ylabel(r"Quartic stabilizer magic $M_2(|\psi_{x^4}\rangle)$ (bits)")
    ax2.set_title(r"Exact Arithmetic Magic Deficit on Composite Moduli")
    ax2.set_xlim(2.0, 10.3)
    ax2.set_ylim(-0.2, 8.8)
    ax2.grid(True, alpha=0.25, lw=0.6)
    ax2.legend(loc="upper left", fontsize=8.0, frameon=True, framealpha=0.95)

    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig2_padic_quartic_magic.png"), bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 4.1))

    # Left panel: Stabilizer-Fidelity Parabola upper bound on M_2 vs U^1 <= U^3
    F_u1 = np.linspace(0.09, 1.0, 400)
    ax1.plot(F_u1, -4.0 * np.log2(F_u1), "--", color="#444444", lw=1.6,
             label=r"Raw $U^1\leq U^3$: $4\log_2(1/F)$")

    for d, col in [(2, "#e7298a"), (3, "#d95f02"), (5, "#2b5c8f"), (11, "#1b9e77")]:
        Fs = np.linspace(1.0 / d, 1.0, 350)
        Pmin = Fs ** 2 + ((1.0 - Fs) ** 2) / (d - 1.0)
        xi_lb = np.where(
            Pmin <= 2.0 / (d + 1.0),
            2.0 / (d + 1.0),
            2.0 / (d + 1.0) + ((d + 1.0) / (d - 1.0)) * ((Pmin - 2.0 / (d + 1.0)) ** 2),
        )
        M2_ub = -np.log2(xi_lb)
        ax1.plot(Fs, M2_ub, "-", color=col, lw=1.7, label=rf"Parabola ($d={d}$)")

    ax1.set_xlabel(r"Stabilizer fidelity $F = F_{\mathrm{stab}}(|\psi\rangle)$")
    ax1.set_ylabel(r"Upper bound on $M_2(|\psi\rangle)$ (bits)")
    ax1.set_title(r"Stabilizer-Fidelity Parabola vs. $U^1 \leq U^3$")
    ax1.set_xlim(0.08, 1.02)
    ax1.set_ylim(-0.08, 4.6)
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="upper right", fontsize=8.3, frameon=True, framealpha=0.95)

    # Right panel: Paley Q_p magic trapped below 4-bit ceiling vs Legendre chi_p unbounded magic
    ps = [p for p in primes_up_to(79) if p >= 5]
    paley_m2 = []
    paley_ceil = []
    leg_m2 = []
    leg_asym = []
    for p in ps:
        qrs = set((x * x) % p for x in range(1, p))
        r = len(qrs)
        psi_q = np.zeros(p, dtype=np.complex128)
        for q in qrs:
            psi_q[q] = 1.0 / np.sqrt(r)
        xi_q = xi_vec_fft(psi_q)
        paley_m2.append(-np.log2(xi_q))
        paley_ceil.append(4.0 * np.log2(p / r))

        psi_chi = np.zeros(p, dtype=np.complex128)
        for x in range(1, p):
            psi_chi[x] = (1.0 if x in qrs else -1.0) / np.sqrt(p - 1)
        xi_c = xi_vec_fft(psi_chi)
        leg_m2.append(-np.log2(xi_c))
        leg_asym.append(np.log2(p / 3.0))

    ax2.plot(ps, paley_ceil, "--", color="#d95f02", lw=1.5,
             label=r"$U^1$ density ceiling $4\log_2\!\frac{2p}{p-1}$")
    ax2.axhline(4.0, color="#888888", ls=":", lw=1.0)
    ax2.plot(ps, paley_m2, "o-", color="#e7298a", lw=1.7, ms=4.2,
             label=r"Paley $\{0,1\}$ state $|\Phi_{Q_p}\rangle$")
    ax2.plot(ps, leg_m2, "s-", color="#2b5c8f", lw=1.7, ms=4.2,
             label=r"Legendre $\{\pm 1\}$ state $|\chi_p\rangle$")
    ax2.plot(ps, leg_asym, "-.", color="#1b9e77", lw=1.3,
             label="Sato–Tate " + r"$\log_2(p/3)$")

    ax2.text(78, 3.88, r"4-bit ceiling", ha="right", va="top", fontsize=8.3, color="#555555")
    ax2.set_xlabel(r"Prime dimension $p$")
    ax2.set_ylabel(r"Stabilizer Rényi magic $M_2$ (bits)")
    ax2.set_title("Paley 4-Bit Density Trap vs. Legendre Sato–Tate Growth")
    ax2.set_xlim(3, 82)
    ax2.set_ylim(0.5, 5.4)
    ax2.grid(True, alpha=0.25, lw=0.6)
    ax2.legend(loc="lower right", fontsize=7.9, frameon=True, framealpha=0.95)

    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig3_fidelity_parabola_paley.png"), bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("C20_FIGURES_GENERATED_OK")
