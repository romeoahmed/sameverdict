"""Small checks independent of the round-count recurrence."""

from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product

from benchmarks.counting import ordered_draws, purchases_given_stop
from benchmarks.deadlines import fastest, guaranteed, peak_units, slowest
from sameverdict import Rule, Schedule


def test_joint_law_and_log_interval():
    # Every completion is possible for the policy, including words that
    # are impossible in the population used to weight the final counts.
    m = 7
    rule = Rule.sign_test(9, m, Fraction(1, 4))
    words = list(product((-1, 0, 1), repeat=m))
    verdicts = defaultdict(set)
    for word in words:
        approve = word.count(1) >= rule.cutoffs[m - word.count(0)]
        for i in range(m + 1):
            verdicts[word[:i]].add(approve)

    earliest = {}
    for prefix in sorted(verdicts, key=len, reverse=True):
        earliest[prefix] = (
            len(prefix)
            if len(verdicts[prefix]) == 1
            else min(earliest[*prefix, v] for v in (-1, 0, 1))
        )

    outcomes = {}
    support = defaultdict(set)
    priced = defaultdict(set)
    purchases = defaultdict(Counter)
    prices = (1, 2, 1, 3, 2, 1, 2)
    schedule = Schedule(prices, extra=2, capacity=4)
    widths = [0] * (m + 1)
    for word in words:
        t = r = 0
        while len(verdicts[word[:t]]) > 1:
            end = earliest[word[:t]]
            r += 1
            widths[r] = max(widths[r], end - t)
            t = end
        (approved,) = verdicts[word]
        outcomes[word] = t, r, t, approved
        support[t, approved].add(r)
        entry = t, approved, word[:t].count(0)

        # Buy the entire order even if the serial decision is inside it.
        paid = rounds = 0
        while paid < t:
            limit = sum(prices[: earliest[word[:paid]]]) + schedule.extra
            paid = max(
                j
                for j in range(paid + 1, min(m, paid + 4) + 1)
                if sum(prices[:j]) <= limit
            )
            rounds += 1
        purchases[entry][rounds, paid] += 1
        priced[t, approved].add(rounds)

    assert widths == [peak_units(m, rule.minimum, i) for i in range(m + 1)]
    fast = (0, *fastest(schedule, rule.minimum))
    for (t, approved), rounds in support.items():
        q = rule.cutoffs[m] if approved else m + 1 - rule.cutoffs[m]
        last = slowest(q, m + 1 - q, m + 1 - t)
        assert rounds == set(range(min(rounds), last + 1))

        first = bisect_left(fast, t)
        last = bisect_left((0, *guaranteed(schedule, q)), t)
        assert priced[t, approved] == set(range(first, last + 1))

    for entry, counts in purchases.items():
        assert purchases_given_stop(rule, *entry, schedule=schedule) == {
            cost: Fraction(n, counts.total()) for cost, n in counts.items()
        }

    for w, z, b in ((4, 2, 3), (5, 0, 4)):
        votes = (1,) * w + (0,) * z + (-1,) * b
        # Equal values still represent distinct IDs in permutations.
        expected = Counter(outcomes[draw] for draw in permutations(votes, m))
        assert ordered_draws(rule, (w, z, b)) == expected
