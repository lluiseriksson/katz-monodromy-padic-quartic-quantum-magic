"""Adversarial pytest suite for Cycle #20: Katz-Deligne Monodromy & p-Adic Quartic Magic."""
from fractions import Fraction
import ast
from pathlib import Path
import sys
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_katz_padic_magic as V


@pytest.mark.parametrize("p", [5, 7, 11, 13])
@pytest.mark.parametrize("coeffs", [(1, 0, 0, 0, 0), (2, 1, 3, 2, 1), (4, 3, 2, 1, 0)])
def test_prime_quartic_exact_coeff_independence(p, coeffs):
    c4, c3, c2, c1, c0 = [c % p for c in coeffs]
    if c4 == 0:
        c4 = 1
    fvals = [(c4 * pow(x, 4, p) + c3 * pow(x, 3, p) + c2 * x * x + c1 * x + c0) % p for x in range(p)]
    assert V.xi_phase_exact_cyclo_prime(p, fvals) == Fraction(3 * p * p - 3 * p + 1, p ** 3)


@pytest.mark.parametrize("p", [5, 7, 11, 13])
@pytest.mark.parametrize("a", [1, 2, 3])
def test_birch_cubic_fourth_moment_exact(p, a):
    assert V.birch_fourth_moment_exact(p, a % p) == p * p * (2 * p - 1)


@pytest.mark.parametrize("e,expected", [
    (1, Fraction(1, 1)),
    (2, Fraction(1, 1)),
    (3, Fraction(3, 4)),
    (4, Fraction(7, 8)),
    (5, Fraction(1, 2)),
    (6, Fraction(5, 16)),
])
def test_2adic_sign_cancellation_exact(e, expected):
    d = 2 ** e
    assert V.xi_quartic_xsum_exact(d) == expected
    assert V.xi_quartic_2adic_formula(e) == expected


@pytest.mark.parametrize("e,expected", [
    (1, Fraction(1, 1)),
    (2, Fraction(19, 27)),
    (3, Fraction(11, 27)),
    (4, Fraction(17, 81)),
])
def test_3adic_shifted_law_exact(e, expected):
    d = 3 ** e
    assert V.xi_quartic_xsum_exact(d) == expected
    assert V.xi_quartic_3adic_formula(e) == expected


@pytest.mark.parametrize("d1,d2", [(5, 7), (5, 11), (7, 11), (8, 5), (9, 5), (4, 3)])
def test_crt_multiplicativity_exact(d1, d2):
    assert V.gcd_int(d1, d2) == 1
    assert V.xi_quartic_xsum_exact(d1 * d2) == V.xi_quartic_xsum_exact(d1) * V.xi_quartic_xsum_exact(d2)


@pytest.mark.parametrize("d", [5, 7, 9, 11])
@pytest.mark.parametrize("k", [4, 6, 8])
def test_parity_reflection_hyperplane_vanishing(d, k):
    inv2 = (d + 1) // 2
    for h1 in range(d):
        for h2 in range(d):
            for h3 in range(d):
                x_ref = (-inv2 * (h1 + h2 + h3)) % d
                val = V.delta3_fn(lambda t: pow(t, k, d), x_ref, h1, h2, h3) % d
                assert val == 0


@pytest.mark.parametrize("d", [2, 3, 4, 5, 7, 11])
def test_stabilizer_fidelity_parabola_beats_u1(d):
    assert V.fidelity_parabola_lb(d, Fraction(1, 1)) == Fraction(1, 1)
    assert V.fidelity_parabola_lb(d, Fraction(1, d)) == Fraction(2, d + 1)
    for num in range(1, d):
        F = Fraction(num, d)
        assert V.fidelity_parabola_lb(d, F) > F ** 4
    F_mid = Fraction(1, 2)
    assert V.fidelity_parabola_lb(d, F_mid) > Fraction(1, 16)


@pytest.mark.parametrize("p,exp_c3", [(5, 8), (7, 21), (11, 125), (13, 264), (17, 704), (19, 945), (23, 1749)])
def test_paley_exact_cube_count_and_u1_barrier(p, exp_c3):
    qrs = set((x * x) % p for x in range(1, p))
    r = (p - 1) // 2
    c3 = V.subset_cube_count_exact(p, qrs)
    assert c3 == exp_c3
    assert Fraction(c3, r ** 4) > Fraction(r ** 4, p ** 4)


@pytest.mark.parametrize("p", [5, 7, 11, 13, 17, 19, 23])
def test_legendre_scale_invariance_exact(p):
    e1 = V.legendre_e1_exact(p)
    full_s = V.legendre_full_cube_sum_exact(p)
    assert full_s == (p - 1) * (p * p - 3 * p + 3 + e1)


def test_ast_zero_float_zero_div_purity():
    src = ROOT.joinpath("verify_katz_padic_magic.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, float)
