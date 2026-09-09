# New-dataset repair results

This report replays 90 fitted trials under
[paired-repair-v1](../../repair-protocol.md). Each setting uses ten fitted splits
and 100 audit repetitions per matching rule and coverage. The table retains the
three original certificates; later conditional KL and binomial comparisons are
reported in the [comparator review](../binomial/README.md).

Risk differences are replacement minus baseline; negative values indicate
improvement. Guarded risk includes the audit decision, whereas unguarded risk
always uses the proposed set. Audit labels include unsuccessful audits and
exclude Train, Reference, and Validation costs. See the shared
[table definitions](../README.md#reading-the-complete-tables) for certificate
names, denominators, averaging, and guarantee scope.

The [overview](../README.md) interprets the results. [Summary JSON](summary.json)
contains adoption rates, label budgets, and other fields beyond this table;
the [manifest](manifest.json) records the fitted protocol and provenance.

## Complete results

| Dataset / model    | Coverage | Matching | Certificate | Baseline risk | Unguarded delta | Guarded delta | Audit labels | Early cert. | False / null |
| ------------------ | -------: | -------- | ----------- | ------------: | --------------: | ------------: | -----------: | ----------: | -----------: |
| htru2 / histogram  |      80% | matched  | paired      |       0.00535 |        -0.00014 |      -0.00037 |        134.0 |        0.4% |      0 / 600 |
| htru2 / histogram  |      80% | matched  | separate    |       0.00535 |        -0.00014 |      -0.00037 |        132.9 |       18.0% |      0 / 600 |
| htru2 / histogram  |      80% | matched  | serfling    |       0.00535 |        -0.00014 |      -0.00037 |        134.0 |        0.0% |      0 / 600 |
| htru2 / histogram  |      80% | random   | paired      |       0.00535 |        -0.00014 |      -0.00037 |        134.0 |        0.2% |      0 / 600 |
| htru2 / histogram  |      80% | random   | separate    |       0.00535 |        -0.00014 |      -0.00037 |        132.9 |       18.1% |      0 / 600 |
| htru2 / histogram  |      80% | random   | serfling    |       0.00535 |        -0.00014 |      -0.00037 |        134.0 |        0.0% |      0 / 600 |
| htru2 / histogram  |      90% | matched  | paired      |       0.00737 |        +0.00012 |      -0.00037 |        116.0 |        0.3% |      0 / 600 |
| htru2 / histogram  |      90% | matched  | separate    |       0.00737 |        +0.00012 |      -0.00037 |        115.3 |       11.8% |      0 / 600 |
| htru2 / histogram  |      90% | matched  | serfling    |       0.00737 |        +0.00012 |      -0.00037 |        116.0 |        0.0% |      0 / 600 |
| htru2 / histogram  |      90% | random   | paired      |       0.00737 |        +0.00012 |      -0.00037 |        116.0 |        0.3% |      0 / 600 |
| htru2 / histogram  |      90% | random   | separate    |       0.00737 |        +0.00012 |      -0.00037 |        115.4 |       10.6% |      0 / 600 |
| htru2 / histogram  |      90% | random   | serfling    |       0.00737 |        +0.00012 |      -0.00037 |        116.0 |        0.0% |      0 / 600 |
| htru2 / logistic   |      80% | matched  | paired      |       0.00568 |        -0.00005 |      -0.00028 |        180.2 |        0.0% |      0 / 600 |
| htru2 / logistic   |      80% | matched  | separate    |       0.00568 |        -0.00005 |      -0.00028 |        179.6 |        9.9% |      1 / 600 |
| htru2 / logistic   |      80% | matched  | serfling    |       0.00568 |        -0.00005 |      -0.00028 |        180.2 |        0.0% |      0 / 600 |
| htru2 / logistic   |      80% | random   | paired      |       0.00568 |        -0.00005 |      -0.00028 |        180.2 |        0.0% |      0 / 600 |
| htru2 / logistic   |      80% | random   | separate    |       0.00568 |        -0.00005 |      -0.00028 |        179.7 |        9.0% |      0 / 600 |
| htru2 / logistic   |      80% | random   | serfling    |       0.00568 |        -0.00005 |      -0.00028 |        180.2 |        0.0% |      0 / 600 |
| htru2 / logistic   |      90% | matched  | paired      |       0.00737 |        -0.00021 |      -0.00041 |        102.0 |        9.7% |      0 / 500 |
| htru2 / logistic   |      90% | matched  | separate    |       0.00737 |        -0.00021 |      -0.00041 |        102.0 |        9.7% |      0 / 500 |
| htru2 / logistic   |      90% | matched  | serfling    |       0.00737 |        -0.00021 |      -0.00041 |        102.2 |        0.0% |      0 / 500 |
| htru2 / logistic   |      90% | random   | paired      |       0.00737 |        -0.00021 |      -0.00041 |        102.0 |        9.7% |      0 / 500 |
| htru2 / logistic   |      90% | random   | separate    |       0.00737 |        -0.00021 |      -0.00041 |        102.0 |        9.7% |      0 / 500 |
| htru2 / logistic   |      90% | random   | serfling    |       0.00737 |        -0.00021 |      -0.00041 |        102.2 |        0.0% |      0 / 500 |
| htru2 / mlp        |      80% | matched  | paired      |       0.00573 |        -0.00047 |      -0.00061 |        187.3 |        0.2% |      0 / 400 |
| htru2 / mlp        |      80% | matched  | separate    |       0.00573 |        -0.00047 |      -0.00061 |        185.0 |       12.0% |      0 / 400 |
| htru2 / mlp        |      80% | matched  | serfling    |       0.00573 |        -0.00047 |      -0.00061 |        187.4 |        0.0% |      0 / 400 |
| htru2 / mlp        |      80% | random   | paired      |       0.00573 |        -0.00047 |      -0.00061 |        187.2 |        0.1% |      0 / 400 |
| htru2 / mlp        |      80% | random   | separate    |       0.00573 |        -0.00047 |      -0.00061 |        184.6 |       12.5% |      0 / 400 |
| htru2 / mlp        |      80% | random   | serfling    |       0.00573 |        -0.00047 |      -0.00061 |        187.4 |        0.0% |      0 / 400 |
| htru2 / mlp        |      90% | matched  | paired      |       0.00720 |        -0.00021 |      -0.00037 |         82.8 |       10.7% |      0 / 700 |
| htru2 / mlp        |      90% | matched  | separate    |       0.00720 |        -0.00021 |      -0.00037 |         82.3 |       18.1% |      0 / 700 |
| htru2 / mlp        |      90% | matched  | serfling    |       0.00720 |        -0.00021 |      -0.00037 |         83.4 |        0.0% |      0 / 700 |
| htru2 / mlp        |      90% | random   | paired      |       0.00720 |        -0.00021 |      -0.00037 |         82.8 |       10.3% |      0 / 700 |
| htru2 / mlp        |      90% | random   | separate    |       0.00720 |        -0.00021 |      -0.00037 |         82.3 |       18.4% |      0 / 700 |
| htru2 / mlp        |      90% | random   | serfling    |       0.00720 |        -0.00021 |      -0.00037 |         83.4 |        0.0% |      0 / 700 |
| letter / histogram |      80% | matched  | paired      |       0.00237 |        +0.00031 |      +0.00000 |         42.0 |        0.0% |     0 / 1000 |
| letter / histogram |      80% | matched  | separate    |       0.00237 |        +0.00031 |      +0.00000 |         42.0 |        0.0% |     0 / 1000 |
| letter / histogram |      80% | matched  | serfling    |       0.00237 |        +0.00031 |      +0.00000 |         42.0 |        0.0% |     0 / 1000 |
| letter / histogram |      80% | random   | paired      |       0.00237 |        +0.00031 |      +0.00000 |         42.0 |        0.0% |     0 / 1000 |
| letter / histogram |      80% | random   | separate    |       0.00237 |        +0.00031 |      +0.00000 |         42.0 |        0.0% |     0 / 1000 |
| letter / histogram |      80% | random   | serfling    |       0.00237 |        +0.00031 |      +0.00000 |         42.0 |        0.0% |     0 / 1000 |
| letter / histogram |      90% | matched  | paired      |       0.01004 |        -0.00012 |      -0.00040 |         34.5 |        0.5% |      0 / 700 |
| letter / histogram |      90% | matched  | separate    |       0.01004 |        -0.00012 |      -0.00040 |         34.4 |        1.3% |      0 / 700 |
| letter / histogram |      90% | matched  | serfling    |       0.01004 |        -0.00012 |      -0.00040 |         34.6 |        0.0% |      0 / 700 |
| letter / histogram |      90% | random   | paired      |       0.01004 |        -0.00012 |      -0.00040 |         34.6 |        0.3% |      0 / 700 |
| letter / histogram |      90% | random   | separate    |       0.01004 |        -0.00012 |      -0.00040 |         34.4 |        1.3% |      0 / 700 |
| letter / histogram |      90% | random   | serfling    |       0.01004 |        -0.00012 |      -0.00040 |         34.6 |        0.0% |      0 / 700 |
| letter / logistic  |      80% | matched  | paired      |       0.15540 |        -0.03246 |      -0.03246 |        130.8 |      100.0% |        0 / 0 |
| letter / logistic  |      80% | matched  | separate    |       0.15540 |        -0.03246 |      -0.03246 |        207.9 |      100.0% |        0 / 0 |
| letter / logistic  |      80% | matched  | serfling    |       0.15540 |        -0.03246 |      -0.03246 |        244.5 |      100.0% |        0 / 0 |
| letter / logistic  |      80% | random   | paired      |       0.15540 |        -0.03246 |      -0.03246 |        134.6 |      100.0% |        0 / 0 |
| letter / logistic  |      80% | random   | separate    |       0.15540 |        -0.03246 |      -0.03246 |        212.5 |      100.0% |        0 / 0 |
| letter / logistic  |      80% | random   | serfling    |       0.15540 |        -0.03246 |      -0.03246 |        247.5 |      100.0% |        0 / 0 |
| letter / logistic  |      90% | matched  | paired      |       0.19746 |        -0.01484 |      -0.01484 |        126.3 |       99.1% |        0 / 0 |
| letter / logistic  |      90% | matched  | separate    |       0.19746 |        -0.01484 |      -0.01484 |        176.4 |       96.2% |        0 / 0 |
| letter / logistic  |      90% | matched  | serfling    |       0.19746 |        -0.01484 |      -0.01484 |        212.5 |       92.2% |        0 / 0 |
| letter / logistic  |      90% | random   | paired      |       0.19746 |        -0.01484 |      -0.01484 |        130.4 |       98.6% |        0 / 0 |
| letter / logistic  |      90% | random   | separate    |       0.19746 |        -0.01484 |      -0.01484 |        177.6 |       96.0% |        0 / 0 |
| letter / logistic  |      90% | random   | serfling    |       0.19746 |        -0.01484 |      -0.01484 |        208.2 |       93.6% |        0 / 0 |
| letter / mlp       |      80% | matched  | paired      |       0.01656 |        -0.00089 |      -0.00156 |        103.9 |       36.5% |      0 / 300 |
| letter / mlp       |      80% | matched  | separate    |       0.01656 |        -0.00089 |      -0.00156 |        104.4 |       37.1% |      0 / 300 |
| letter / mlp       |      80% | matched  | serfling    |       0.01656 |        -0.00089 |      -0.00156 |        105.9 |       15.5% |      0 / 300 |
| letter / mlp       |      80% | random   | paired      |       0.01656 |        -0.00089 |      -0.00156 |        104.2 |       36.3% |      0 / 300 |
| letter / mlp       |      80% | random   | separate    |       0.01656 |        -0.00089 |      -0.00156 |        104.2 |       38.6% |      0 / 300 |
| letter / mlp       |      80% | random   | serfling    |       0.01656 |        -0.00089 |      -0.00156 |        105.9 |       15.4% |      0 / 300 |
| letter / mlp       |      90% | matched  | paired      |       0.03778 |        -0.00052 |      -0.00091 |         53.7 |       11.6% |      0 / 600 |
| letter / mlp       |      90% | matched  | separate    |       0.03778 |        -0.00052 |      -0.00091 |         54.5 |        8.4% |      0 / 600 |
| letter / mlp       |      90% | matched  | serfling    |       0.03778 |        -0.00052 |      -0.00091 |         55.1 |        1.8% |      0 / 600 |
| letter / mlp       |      90% | random   | paired      |       0.03778 |        -0.00052 |      -0.00091 |         53.7 |       11.4% |      0 / 600 |
| letter / mlp       |      90% | random   | separate    |       0.03778 |        -0.00052 |      -0.00091 |         54.6 |        7.7% |      0 / 600 |
| letter / mlp       |      90% | random   | serfling    |       0.03778 |        -0.00052 |      -0.00091 |         55.2 |        1.3% |      0 / 600 |
| magic / histogram  |      80% | matched  | paired      |       0.06332 |        +0.00004 |      -0.00031 |         66.8 |        9.3% |      0 / 800 |
| magic / histogram  |      80% | matched  | separate    |       0.06332 |        +0.00004 |      -0.00031 |         66.8 |        9.2% |      0 / 800 |
| magic / histogram  |      80% | matched  | serfling    |       0.06332 |        +0.00004 |      -0.00031 |         67.2 |        0.0% |      0 / 800 |
| magic / histogram  |      80% | random   | paired      |       0.06332 |        +0.00004 |      -0.00031 |         66.8 |        9.0% |      0 / 800 |
| magic / histogram  |      80% | random   | separate    |       0.06332 |        +0.00004 |      -0.00031 |         66.8 |        9.0% |      0 / 800 |
| magic / histogram  |      80% | random   | serfling    |       0.06332 |        +0.00004 |      -0.00031 |         67.2 |        0.0% |      0 / 800 |
| magic / histogram  |      90% | matched  | paired      |       0.08558 |        +0.00035 |      -0.00031 |         56.4 |        1.0% |      1 / 700 |
| magic / histogram  |      90% | matched  | separate    |       0.08558 |        +0.00035 |      -0.00031 |         56.6 |        0.2% |      0 / 700 |
| magic / histogram  |      90% | matched  | serfling    |       0.08558 |        +0.00035 |      -0.00031 |         56.6 |        0.0% |      0 / 700 |
| magic / histogram  |      90% | random   | paired      |       0.08558 |        +0.00035 |      -0.00031 |         56.4 |        0.9% |      0 / 700 |
| magic / histogram  |      90% | random   | separate    |       0.08558 |        +0.00035 |      -0.00031 |         56.6 |        0.3% |      0 / 700 |
| magic / histogram  |      90% | random   | serfling    |       0.08558 |        +0.00035 |      -0.00031 |         56.6 |        0.1% |      0 / 700 |
| magic / logistic   |      80% | matched  | paired      |       0.14947 |        -0.01786 |      -0.01786 |        172.2 |       93.9% |        0 / 0 |
| magic / logistic   |      80% | matched  | separate    |       0.14947 |        -0.01786 |      -0.01786 |        234.7 |       90.0% |        0 / 0 |
| magic / logistic   |      80% | matched  | serfling    |       0.14947 |        -0.01786 |      -0.01786 |        256.6 |       86.1% |        0 / 0 |
| magic / logistic   |      80% | random   | paired      |       0.14947 |        -0.01786 |      -0.01786 |        169.4 |       94.9% |        0 / 0 |
| magic / logistic   |      80% | random   | separate    |       0.14947 |        -0.01786 |      -0.01786 |        227.3 |       89.9% |        0 / 0 |
| magic / logistic   |      80% | random   | serfling    |       0.14947 |        -0.01786 |      -0.01786 |        258.1 |       84.4% |        0 / 0 |
| magic / logistic   |      90% | matched  | paired      |       0.17594 |        -0.01172 |      -0.01172 |        182.3 |       91.3% |        0 / 0 |
| magic / logistic   |      90% | matched  | separate    |       0.17594 |        -0.01172 |      -0.01172 |        227.6 |       85.8% |        0 / 0 |
| magic / logistic   |      90% | matched  | serfling    |       0.17594 |        -0.01172 |      -0.01172 |        245.8 |       78.6% |        0 / 0 |
| magic / logistic   |      90% | random   | paired      |       0.17594 |        -0.01172 |      -0.01172 |        183.9 |       91.6% |        0 / 0 |
| magic / logistic   |      90% | random   | separate    |       0.17594 |        -0.01172 |      -0.01172 |        230.7 |       85.6% |        0 / 0 |
| magic / logistic   |      90% | random   | serfling    |       0.17594 |        -0.01172 |      -0.01172 |        244.8 |       79.2% |        0 / 0 |
| magic / mlp        |      80% | matched  | paired      |       0.07676 |        +0.00150 |      -0.00004 |        105.8 |        0.0% |      0 / 900 |
| magic / mlp        |      80% | matched  | separate    |       0.07676 |        +0.00150 |      -0.00004 |        105.8 |        0.0% |      0 / 900 |
| magic / mlp        |      80% | matched  | serfling    |       0.07676 |        +0.00150 |      -0.00004 |        105.8 |        0.0% |      0 / 900 |
| magic / mlp        |      80% | random   | paired      |       0.07676 |        +0.00150 |      -0.00004 |        105.7 |        0.1% |      1 / 900 |
| magic / mlp        |      80% | random   | separate    |       0.07676 |        +0.00150 |      -0.00004 |        105.8 |        0.0% |      0 / 900 |
| magic / mlp        |      80% | random   | serfling    |       0.07676 |        +0.00150 |      -0.00004 |        105.8 |        0.0% |      0 / 900 |
| magic / mlp        |      90% | matched  | paired      |       0.09902 |        -0.00020 |      -0.00051 |         45.9 |        1.5% |      0 / 700 |
| magic / mlp        |      90% | matched  | separate    |       0.09902 |        -0.00020 |      -0.00051 |         46.1 |        0.3% |      0 / 700 |
| magic / mlp        |      90% | matched  | serfling    |       0.09902 |        -0.00020 |      -0.00051 |         46.2 |        0.0% |      0 / 700 |
| magic / mlp        |      90% | random   | paired      |       0.09902 |        -0.00020 |      -0.00051 |         46.0 |        1.3% |      0 / 700 |
| magic / mlp        |      90% | random   | separate    |       0.09902 |        -0.00020 |      -0.00051 |         46.1 |        0.3% |      0 / 700 |
| magic / mlp        |      90% | random   | serfling    |       0.09902 |        -0.00020 |      -0.00051 |         46.2 |        0.2% |      0 / 700 |

![Audit cost and retained gain](repair.png)
