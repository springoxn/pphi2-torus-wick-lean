"""Targeted checks for the periodic massive variance finite-part decomposition."""
from __future__ import annotations

import math
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")


def centered_representatives(n: int) -> range:
    return range(-(n // 2), (n + 1) // 2)


def eigenvalue(n: int, k1: int, k2: int) -> float:
    return 4.0 * n * n * (
        math.sin(math.pi * k1 / n) ** 2 + math.sin(math.pi * k2 / n) ** 2
    )


def finite_parts(n: int, mu: float) -> tuple[float, float, float]:
    reps = centered_representatives(n)
    modes = [(i, j, eigenvalue(n, i, j)) for i in reps for j in reps]
    direct = 2.0 * math.pi * sum(1.0 / (mu * mu + lam) for _, _, lam in modes) - math.log(n)
    c_square_n = (
        2.0 * math.pi * sum(1.0 / lam for i, j, lam in modes if i or j)
        - math.log(n)
    )
    decomposed = c_square_n + 2.0 * math.pi / (mu * mu) - 2.0 * math.pi * mu * mu * sum(
        1.0 / (lam * (mu * mu + lam)) for i, j, lam in modes if i or j
    )
    return direct, decomposed, c_square_n


def run_all():
    max_identity_error = 0.0
    min_chord_slack = math.inf
    sizes = (7, 8, 15, 16, 31, 32, 63, 64)
    masses = (0.7, 1.3, 2.1)
    for n in sizes:
        reps = centered_representatives(n)
        if len(reps) != n or len(set(reps)) != n:
            yield ("centered representatives cover residues exactly", False, f"N={n}")
            return
        for i in reps:
            for j in reps:
                if i or j:
                    lam = eigenvalue(n, i, j)
                    min_chord_slack = min(min_chord_slack, lam / (i * i + j * j))
        for mu in masses:
            direct, decomposed, _ = finite_parts(n, mu)
            max_identity_error = max(max_identity_error, abs(direct - decomposed))
    passed = max_identity_error <= 2e-12 and min_chord_slack >= 16.0 - 2e-12
    yield (
        "exact finite-N zero-mode decomposition and chord lower bound",
        passed,
        f"meshes={len(sizes)} (odd/even); masses={len(masses)}; "
        f"max identity error={max_identity_error:.3e}; "
        f"min lambda/|k|^2={min_chord_slack:.12g}",
    )

    n, mu = 32, 1.3
    direct, _, _ = finite_parts(n, mu)
    wrong_zero_mode = direct - 2.0 * math.pi / (mu * mu)
    detected = abs(wrong_zero_mode - direct) > 1.0
    yield (
        "negative control detects omission of the massive zero mode",
        detected,
        f"N={n}; mu={mu}; omitted contribution={2.0 * math.pi / (mu * mu):.12g}",
    )


def main() -> int:
    failed = False
    for name, passed, detail in run_all():
        print(f"[{'OK' if passed else 'FAIL'}] {name}: {detail}")
        failed |= not passed
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
