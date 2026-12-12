#!/usr/bin/env python3
"""Replay finite witness, vertex and cone certificates with standard Python."""
import argparse
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

# Keep the release tree byte-for-byte unchanged on replay.
sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)
from cones import verify_cones
from vertices import verify_vertices


def check(condition, message):
    if not condition:
        raise ValueError(message)


def energy(loads):
    return sum(load * load for load in loads)


def three_machine_enumeration(jobs):
    """Fix the first labelled job on machine zero by machine-label symmetry."""
    cap = min_energy = sum(jobs) ** 2 + sum(jobs) + 1
    profiles = set()
    seen = 0
    for assignment in product(range(3), repeat=len(jobs) - 1):
        loads = [jobs[0], 0, 0]
        for weight, machine in zip(jobs[1:], assignment):
            loads[machine] += weight
        seen += 1
        cap = min(cap, max(loads))
        value = energy(loads)
        if value < min_energy:
            min_energy = value
            profiles.clear()
        if value == min_energy:
            profiles.add(tuple(sorted(loads)))
    return seen, cap, min_energy, profiles


# Each entry lists two packings of exactly the same jobs. Their common
# energy lower bound follows from the singleton/companion split below.
TIES = (
    (Fraction(13, 12), ((9,), (6, 6), (4, 4, 4)),
     ((9, 4), (6, 4), (6, 4))),
    (Fraction(10, 9), ((7,), (5, 4), (5, 4), (3, 3, 3)),
     ((7, 3), (5, 3), (5, 3), (4, 4))),
    (Fraction(9, 8), ((19,), (14, 10), (14, 10), (12, 12), (8, 8, 8)),
     ((19, 8), (14, 8), (14, 8), (12, 10), (12, 10))),
    (Fraction(17, 15), ((12,), (9, 6), (9, 6), (8, 7), (8, 7), (5, 5, 5)),
     ((12, 5), (9, 5), (9, 5), (8, 6), (8, 6), (7, 7))),
)


def verify_tie(ratio, capped, high):
    m = len(capped)
    jobs = sorted(job for row in capped for job in row)
    check(jobs == sorted(job for row in high for job in row), "different jobs")
    big = jobs[-1]
    total = sum(jobs)
    cap_loads = tuple(map(sum, capped))
    high_loads = tuple(map(sum, high))
    cap = max(cap_loads)
    peak = max(high_loads)
    q = energy(cap_loads)
    check(energy(high_loads) == q and Fraction(peak, cap) == ratio, "tie witness")
    # If big is alone the other loads average cap. If it shares, its load
    # T is at least big + min(jobs) = peak, so both classes have C >= cap.
    check(total - big == (m - 1) * cap and big + jobs[0] == peak >= cap,
          "singleton/shared makespan bound")
    # Q >= T²+(total-T)²/(m-1). This increases when m*T >= total.
    check(m * peak >= total, "shared lower-bound monotonicity")
    for t in (big, peak):
        check((m - 1) * t * t + (total - t) ** 2 == (m - 1) * q,
              "energy lower bound or equality")
    if m in (4, 5):
        threshold = {4: Fraction(7, 9), 5: Fraction(19, 24)}[m]
        check(Fraction(min(cap_loads), cap) == threshold, "balanced subclass")


def witnesses(self_test):
    for arguments in TIES:
        verify_tie(*arguments)
    perturbed = three_machine_enumeration((35, 24, 24, 16, 16, 16))
    check(perturbed == (243, 48, 5801, {(40, 40, 51)}), "perturbed instance")
    check(all(Fraction(max(p), perturbed[1]) == Fraction(17, 16)
              for p in perturbed[3]), "every quadratic minimizer")
    tie = three_machine_enumeration((9, 6, 6, 4, 4, 4))
    check(tie == (243, 12, 369, {(9, 12, 12), (10, 10, 13)}), "three-machine tie")
    control = three_machine_enumeration((5, 3, 3, 2, 2, 2))
    check(control == (243, 6, 97, {(5, 6, 6)}) and energy((5+2, 3+2, 3+2)) == 99,
          "historical local minimum")
    print("Witnesses passed: 13/12, 10/9, 9/8, 17/15 and the energy-99 versus 97 control.")
    print("All 243 representatives checked: C*=48, Q*=5801, unique sorted profile (40,40,51).")
    if self_test:
        # Crossing the sharp equality, asserting a common optimum, or accepting
        # the historical local schedule would each contradict an actual witness.
        check(any(12 * max(p) >= 13 * tie[1] for p in tie[3]), "strict-bound control")
        check(all(max(p) > perturbed[1] for p in perturbed[3]), "common-optimum control")
        check(99 > control[2], "local/global control")
        zero = three_machine_enumeration((0, 0))
        check(zero == (3, 0, 0, {(0, 0, 0)}), "zero-work control")
        # A scale of 1/12 gives individual denominators 4, 2 and 3.
        rational = three_machine_enumeration(tuple(Fraction(j, 12) for j in (9, 6, 6, 4, 4, 4)))
        check(rational[1] == 1 and rational[2] == Fraction(369, 144)
              and {max(p) for p in rational[3]} == {1, Fraction(13, 12)}, "rational control")
        y = tuple(map(Fraction, ("23/40", "23/40", "1", "1")))
        x = tuple(map(Fraction, ("23/20", "2/3", "2/3", "2/3")))
        check(sum(x) == sum(y) and energy(y) - energy(x) == Fraction(13, 2400)
              and max(x) > Fraction(8, 7), "four-machine load-vector control")
        y = (1, 1, 1, 1, Fraction(1, 2), Fraction(1, 2))
        x = (Fraction(4, 3),) + (Fraction(11, 15),) * 5
        check(sum(x) == sum(y) and energy(x) == Fraction(67, 15) < energy(y),
              "six-machine load-vector control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="include deliberate falsifications")
    parser.add_argument("--cone-source", type=Path,
                        default=Path(__file__).resolve().parents[1] / "lean",
                        help="directory of Lean L2CertM*.lean files (or a single .lean file)")
    args = parser.parse_args()
    witnesses(args.self_test)
    verify_vertices()
    verify_cones(args.cone_source, self_test=args.self_test)
    print("PASS" + (" including negative controls" if args.self_test else ""))


if __name__ == "__main__":
    main()
