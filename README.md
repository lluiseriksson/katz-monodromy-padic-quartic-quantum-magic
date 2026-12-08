# Katz--Deligne Monodromy, Exact $p$-Adic Multiplicative Quartic Magic, Birch Cubic Fourth Moments, Parity-Reflection Symplectic Jumps, and Stabilizer-Fidelity Density Barriers

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete manuscript, standalone zero-import Lean 4.36.0 formalization, AST-pure zero-float exact rational / cyclotomic verifier, adversarial test suite, and publication figures accompanying the paper:

> **Lluis Eriksson**, *Katz--Deligne Monodromy, Exact $p$-Adic Multiplicative Quartic Magic, Birch Cubic Fourth Moments, Parity-Reflection Symplectic Jumps, and Stabilizer-Fidelity Density Barriers* (2026).

## Key Results

1. **Exact Prime & $p$-Adic Multiplicative Quartic Magic Law & 2-Line Birch Cubic Fourth Moment (Theorem 3.1):**
   - For every prime $p \ge 5$ and every quartic polynomial $f(x) = c_4 x^4 + c_3 x^3 + c_2 x^2 + c_1 x + c_0 \in \mathbb{F}_p[x]$ ($c_4 \neq 0$), the 2-stabilizer Rényi magic of the pure phase state $|\psi_f\rangle$ is exact and completely independent of $(c_4,c_3,c_2,c_1,c_0)$:
     $$\Xi_p(|\psi_f\rangle) = \frac{3p^2 - 3p + 1}{p^3}, \qquad M_2(|\psi_f\rangle) = \log_2\!\left(\frac{p^3}{3p^2 - 3p + 1}\right).$$
   - Evaluating the $h_1 = 1$ shift slice yields a **two-line elementary proof** of the exact cubic exponential-sum fourth-moment identity $\sum_{b \in \mathbb{F}_p} \bigl|\sum_{x \in \mathbb{F}_p} \omega_p^{a x^3 + b x}\bigr|^4 = p^2(2p - 1)$ for all primes $p \ge 5$ and $a \in \mathbb{F}_p^*$.
   - Over composite moduli $\mathbb{Z}_d$, quartic magic obeys an exact Chinese Remainder Theorem multiplicative law with prime-power factor
     $$\Xi_{p^e}(|\psi_{x^4}\rangle) = \frac{\binom{e+2}{2}p^2 - e(e+2)p + \binom{e+1}{2}}{p^{e+2}} \qquad (p \ge 5),$$
     satisfying $d\,\Xi_{p^e} = \frac{1}{2}(1-1/p)^2(\log_p d)^2(1 + O(1/e))$ (an asymptotic $2\log_2\log_p(d)$ bit magic deficit relative to prime dimensions), accompanied by shifted $3$-adic laws at $d = 3^e$ and a universal $2$-adic sign-cancellation law $\Xi_8 = 3/4$ and $\Xi_{2^e} = (e^2 - 7e + 26)/2^e$ for all $e \ge 4$ (yielding exact $\Xi_{32} = 1/2$, $M_2 = 1$ bit).

2. **Parity-Reflection Hyperplane Identity & Katz--Deligne Symplectic Jump (Theorem 4.1):**
   - For any odd $d$ and any even phase function $f(-u) = f(u)$ on $\mathbb{Z}_d$, the reflection hyperplane $2x + h_1 + h_2 + h_3 \equiv 0 \pmod d$ pairs opposite cube vertices $u \leftrightarrow -u$, forcing $\Delta_{h_1}\Delta_{h_2}\Delta_{h_3} f(x) = 0$ identically and contributing $(d-1)^3$ reflection cubes on top of the $d(3d^2-3d+1)$ trivial cubes ($0 \in \{h_1,h_2,h_3\}$).
   - Combined with Katz--Deligne equidistribution of exponential-sum monodromy groups and Schur's lemma on $V^{\otimes 2}$, this explains the exact parity jump in $p\,\Xi_p(|\psi_{x^k}\rangle)$: $2$ for $k=3$ (Alltop), $3$ for $k=4$, odd $k \ge 5$ (unitary $\mathrm{SU}(k-2)$), and Kloosterman $\omega_p^{x^{-1}}$ (rank-$4$ $\mathrm{SL}(4)$), and $4$ for even $k \ge 6$ (symplectic $\mathrm{Sp}(k-2)$).

3. **Exact Stabilizer-Fidelity Parabola & Dimension-Independent Density Barrier (Theorem 5.2):**
   - Proved directly in the joint eigenbasis of any maximal abelian stabilizer subgroup $\mathcal{L}$ (valid for all finite abelian groups $G$, without assuming Clifford transitivity), yielding $\Xi_G(|\psi\rangle) \ge F_{\mathrm{stab}}(|\psi\rangle)^4$ and the dimension-independent binary density ceiling $M_2(|\Phi_S\rangle) \le 4\log_2(1/\delta)$ for every subset $S \subseteq G$ of density $\delta = |S|/|G|$ (no density-$1/2$ binary state can ever exceed $4$ bits of magic in any dimension $d$).
   - Combining $P_{\mathcal{L}}(|\psi\rangle) \ge P_{\min}(d, F) = F^2 + (1-F)^2/(d-1)$ with the generalized Zauner Stability Parabola strictly sharpens $F^4$ for every $d \ge 2$ and every $F \in [1/d, 1)$.

4. **Paley Quadratic-Residue Ceiling & Exact Kloosterman--Bessel Scale Reduction (Theorem 6.1):**
   - Paley subsets $Q_p \subset \mathbb{F}_p$ ($|Q_p| = (p-1)/2$) are strictly trapped below $4\log_2(2p/(p-1)) \to 4$ bits ($Q_7 = \mathrm{PG}(2,2)$ gives $C_3 = 21$; $Q_{11}$ gives $C_3 = 125$ and exact $M_2 = \log_2 5$).
   - Multiplicative scaling $x \mapsto ax$ collapses the Legendre state $|\chi_p\rangle$ to $S_\chi(p) = (p-1)(p^2 - 3p + 3 + E_1(p))$, linking its magic directly to the fourth moment of Kloosterman--Bessel exponential sums and the Sato--Tate Catalan number $C_2 = 2$ ($p\,\Xi_p(|\chi_p\rangle) \to 3$).

## Repository Contents

- `lean/KatzPadicQuarticMagic.lean`: Standalone zero-import Lean 4.36.0 formalization (`32` theorems, `0` `sorry`, `0 Classical.choice`, `#print axioms` audited).
- `verify_katz_padic_magic.py`: AST-audited zero-float / zero-`/` exact $\mathbb{Q}$ and cyclotomic $\mathbb{Z}[\zeta_d]$ verifier (`16` checks `C01`--`C16` + SHA-256 `MANIFEST.json`).
- `tests/test_adversarial.py`: Adversarial `pytest` suite covering all theorems, edge cases, $2$-adic/$3$-adic anomalies, and AST purity.
- `scripts/generate_figures.py`: Generates all three 300-DPI STIX publication figures (`paper/fig1_katz_monodromy_staircase.png`, `paper/fig2_padic_quartic_magic.png`, `paper/fig3_fidelity_parabola_paley.png`).
- `paper/main.tex` & `paper/references.bib`: Self-contained LaTeX manuscript.

## Reproduction

```bash
lean -DwarningAsError=true lean/KatzPadicQuarticMagic.lean
python3 verify_katz_padic_magic.py
pytest -q tests/test_adversarial.py
python3 scripts/generate_figures.py
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```
