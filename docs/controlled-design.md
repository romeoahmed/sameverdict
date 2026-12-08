# Controlled finite-population study

This protocol specifies the controlled study before measuring its cells.
The unit of comparison is one frozen finite population and one label budget.
All mathematical calibration is conditional on that population. Selector and
architecture comparisons on geographic data belong to the separate field study.

## Populations and budgets

Use 24 shared multiclass disagreements and 24 exchanges. A shared unit costs
one label and an exchange costs two. Each policy accepts 48 IDs. The table
gives counts of positive, negative and zero unit gains, in that order.

| Population | Shared | Exchange | Total gain |
| --- | --- | --- | ---: |
| Opposing, shared positive | 24, 0, 0 | 0, 24, 0 | 0 |
| Opposing, exchange positive | 0, 24, 0 | 24, 0, 0 | 0 |
| Sparse, shared-led | 8, 0, 16 | 2, 1, 21 | 9 |
| Sparse, exchange-led | 2, 1, 21 | 8, 0, 16 | 9 |
| Strong | 21, 2, 1 | 21, 2, 1 | 38 |
| Moderate | 15, 9, 0 | 15, 9, 0 | 12 |

Use budgets 16, 36, 55 and 72 at level 1/20. The first budget cannot census
the shared stratum. The third leaves an odd balance after that census. The
fourth covers every difference. Within each layer assign the table's signs
in positive, negative, zero blocks to indices 0 through 23 ordered by the
SHA-256 digest of the ASCII text `controlled-v2/{layer}/{index}`, with layers
`S` and `P`. This assignment fixes one reproducible ordering for prefix
evaluation. No score or rule sees the assigned sign.

Generate 128 pseudorandom audit ranks with replacement from Python
`Random(20261208).randrange(48!)`. Reuse the same list for all cells and
methods. A rank supplies independent uniform relative orders and an
independent uniform interleaving. These repetitions measure audit-order
variation on the same constructed batch. They do not represent independent
populations. Archive rank, approval, cost and corrections per run locally.
Report the full cell counts, cost totals and correction totals, from which
all reported means can be recovered.

## Comparisons

1. **Test and schedule with a common acquisition design.** At budgets at
   least 24, take shared units first, then exchanges. At 16 use the uniform
   pooled order with the two-label balance rule. Compare old doubling,
   doubling plus the final affordable check, terminal-only, symmetric joint
   and directional joint. The anytime tests use these same offered draws
   and can stop earlier. At the census budget all whole-policy methods use
   the census. Report the fixed stratified design separately because it has
   its own acquisition rule.
2. **Allocation at a common test.** Use the directional joint test with
   shared-first, proportional, variance-reduction and evidence-directed
   allocation. Keep the rank and level identical. Reuse a row across
   comparisons when the design and method agree. No allocator is selected
   retrospectively for the field study.
3. **Deployment action.** Freeze the order S0, P0, S1, P1, ..., S23, P23.
   For a fixed prefix, precompute the greatest affordable length in that
   order. For the label-selected hybrid, inspect the same units and deploy
   the earliest best completed prefix including length zero. For a family
   certificate use the proportional directional audit transcript with
   predeclared lengths 12, 24 and 48, apply the symmetric prefix test at
   1/60 to each incomplete member, and choose the largest eligible length.
   Census-positive members are eligible exactly. Charge the source audit
   once to this standalone action. For historical and scientific comparison
   keep the baseline (zero cost, zero gain) and unconditional whole switch
   (zero audit cost, true whole gain). These actions are separate decisions.

Record adoption frequency, mean actual labels, mean net corrected accepted
errors and false deployments per design. A false deployment selects a
nonempty policy with true gain at most zero. For whole policies on positive
populations, adoption frequency is power. For hybrids, evaluate the gain
of the selected prefix; a beneficial prefix can exist under a whole-policy
null. Keep all zero-approval cells and ties. For stochastic comparisons
use paired ranks and describe Monte Carlo variability without generalizing
to other populations. With 128 ranks the worst-case marginal Monte Carlo
standard error for a proportion is 0.045.

## Calibration and checks

Compute exact whole-policy error on the opposing populations in addition to
rank frequencies. Within-stratum signs there are deterministic. For pooled
orders integrate the next layer's exact remaining proportion, tracking
counts, cost, and previous nonrejection at scheduled looks. Whole-policy
direct switches are descriptive controls outside the certified family.
Cross-check every distinct deterministic prefix result and a prespecified
rank (the first) in each stochastic cell against the independent replay.
The smaller tests separately enumerate alternative and null populations.
The constructed effects and protocol choices support mechanism comparisons,
not claims of frequency or effect size under field conditions.
