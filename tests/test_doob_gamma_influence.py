# SPDX-License-Identifier: MIT
"""Zero-float pytest suite for ARR-2026-15XPZCFB4T847870 v2.

Audited by AST zero-float guard in src/verify_zero_float.py: zero float literals,
zero float()/complex() calls, zero floating-point library imports.
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

import verify_zero_float as vzf


def test_ast_zero_float_guard() -> None:
    paths = [
        REPO_ROOT / "src" / "verify_zero_float.py",
        REPO_ROOT / "tests" / "test_doob_gamma_influence.py",
    ]
    res = vzf.audit_zero_float_ast(paths)
    assert res["passed"] is True
    assert res["violations"] == 0
    assert len(res["audited_files"]) == 2


def test_suite_1_v1_refutations_and_parity_switch() -> None:
    res = vzf.suite_1_refutations_and_parity_switch()
    assert res["two_spin_step0_var"] == "1"
    assert res["parity_marginal_tv_x2"] == "0"
    assert res["parity_marginal_tv_x3"] == "0"
    assert res["parity_joint_suffix_tv"] == "1"
    assert res["parity_step0_cond_osc"] == "1"
    assert res["parity_step0_var"] == "1/4"


def test_suite_2_theta_n_exposure_order_asymmetry() -> None:
    res = vzf.suite_2_exposure_order_asymmetry()
    assert res["block_spin_m8_exact_ratio"] == "8"
    assert Fraction(res["binary_lf_m8_step0_ratio"]) > Fraction(8, 4)
    assert Fraction(res["binary_lf_m8_full_ratio"]) >= Fraction(res["binary_lf_m8_step0_ratio"])


def test_suite_3_broadcast_star_gamma_amplification() -> None:
    res = vzf.suite_3_broadcast_star()
    assert res["symbolic_verified"] is True
    last = res["m6_samples"][-1]
    assert last["rho"] == "1"
    assert last["var_exact"] == "49/4"
    assert last["gamma_bound"] == "55/4"
    assert last["violation_ratio"] == "7"


def test_suite_4_markov_polymer_chain_toeplitz_gamma() -> None:
    res = vzf.suite_4_markov_polymer_chain()
    assert res["checked_n"] == "2..7"
    samples = {row["rho"]: row for row in res["n7_table"]}
    assert Fraction(samples["0"]["var_exact"]) == Fraction(7, 4)
    assert Fraction(samples["1/2"]["var_exact"]) > Fraction(7, 4)
    assert Fraction(samples["3/4"]["var_exact"]) <= Fraction(samples["3/4"]["gamma_bound"])
    assert Fraction(samples["3/4"]["gamma_bound"]) <= Fraction(samples["3/4"]["schur_bound"])


def test_suite_5_conditional_4d_polymer_and_rg_cauchy() -> None:
    res = vzf.suite_5_conditional_polymer_and_rg()
    assert res["four_dim_cancellation_verified"] is True
    assert res["rg_cauchy_tail_factor"] == "4/3"
    assert res["z2_rooted_bond_animal_counts"] == {"1": 1, "2": 6, "3": 33, "4": 176}


def test_full_suite_summary_generation() -> None:
    summary = vzf.run_all_suites(write_summary=True)
    assert summary["all_suites_passed"] is True
    summary_file = REPO_ROOT / "data" / "verification_summary.json"
    assert summary_file.exists()
