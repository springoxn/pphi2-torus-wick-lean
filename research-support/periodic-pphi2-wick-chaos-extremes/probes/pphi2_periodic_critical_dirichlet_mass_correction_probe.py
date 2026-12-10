"""Finite spectral checks for the local massive-to-massless Dirichlet correction."""
from __future__ import annotations

import math
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")


def run_all():
    mass = 1.3
    min_chord_slack = math.inf
    max_delta_ratio = 0.0
    max_cross_ratio = 0.0
    max_variance_ratio = 0.0
    modes = 0
    for n in (4, 8, 16, 32, 64):
        a = 1.0 / n
        for p in range(1, n):
            for q in range(1, n):
                lam = 4.0 / (a * a) * (
                    math.sin(math.pi * p / (2 * n)) ** 2
                    + math.sin(math.pi * q / (2 * n)) ** 2
                )
                min_chord_slack = min(min_chord_slack, lam / (p * p + q * q))
                delta = 1.0 / math.sqrt(lam + mass * mass) - 1.0 / math.sqrt(lam)
                delta_bound = mass * mass / (2.0 * lam ** 1.5)
                max_delta_ratio = max(max_delta_ratio, abs(delta) / delta_bound)
                max_cross_ratio = max(
                    max_cross_ratio,
                    (abs(delta) / math.sqrt(lam)) / (mass * mass / (2.0 * lam**2)),
                )
                max_variance_ratio = max(
                    max_variance_ratio,
                    delta * delta / (mass**4 / (4.0 * lam**3)),
                )
                modes += 1
    passed = (
        min_chord_slack >= 4.0 - 1e-12
        and max_delta_ratio <= 1.0 + 1e-12
        and max_cross_ratio <= 1.0 + 1e-12
        and max_variance_ratio <= 1.0 + 1e-12
    )
    yield (
        "Dirichlet eigenvalue chord lower bound and massive correction majorants",
        passed,
        f"modes={modes}; min lambda/(p^2+q^2)={min_chord_slack:.12g}; "
        f"max amplitude/cross/variance ratios="
        f"{max_delta_ratio:.12g}/{max_cross_ratio:.12g}/{max_variance_ratio:.12g}",
    )


def main():
    failed = False
    for name, passed, detail in run_all():
        print(f"[{'OK' if passed else 'FAIL'}] {name}: {detail}")
        failed |= not passed
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
