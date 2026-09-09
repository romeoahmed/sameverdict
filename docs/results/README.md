# Original ranking results

This table summarizes 100 fitted trials under the
[frozen protocol](../protocol.md). Each dataset/model setting has ten overlapping
splits; all methods within a trial share one fixed classifier.

AURC is the mean risk over nonempty ranked prefixes; lower is better. Paired
delta is the method's AURC minus maximum probability on the same trial. SD
describes split variation, not uncertainty from independent replications.
A win requires an unrounded paired difference below $-10^{-12}$; equal rounded
values can therefore have different win counts.

See [operating points and ablations](operating-points.md),
[per-trial evidence](trials.json), and [run provenance](manifest.json).
The [paper](../paper.md#6-original-results) interprets the complete comparison.

| Dataset       | Model    | Method              |    AURC |  Paired delta ± SD | Wins / trials |
| ------------- | -------- | ------------------- | ------: | -----------------: | ------------: |
| covertype     | logistic | maximum_probability | 0.16767 | +0.00000 ± 0.00000 |        0 / 10 |
| covertype     | logistic | entropy             | 0.17197 | +0.00430 ± 0.00147 |        0 / 10 |
| covertype     | logistic | probability_margin  | 0.16943 | +0.00176 ± 0.00070 |        0 / 10 |
| covertype     | logistic | logit_margin        | 0.17206 | +0.00438 ± 0.00139 |        0 / 10 |
| covertype     | logistic | temperature         | 0.16767 | -0.00001 ± 0.00008 |        4 / 10 |
| covertype     | logistic | random              | 0.27610 | +0.10843 ± 0.00610 |        0 / 10 |
| covertype     | logistic | trust               | 0.16797 | +0.00030 ± 0.00933 |        5 / 10 |
| covertype     | logistic | residual            | 0.14964 | -0.01803 ± 0.00284 |       10 / 10 |
| covertype     | logistic | local_error         | 0.18057 | +0.01289 ± 0.00500 |        0 / 10 |
| covertype     | logistic | blend               | 0.15042 | -0.01726 ± 0.00285 |       10 / 10 |
| covertype     | logistic | residual_50         | 0.15915 | -0.00853 ± 0.00287 |       10 / 10 |
| covertype     | logistic | local_error_50      | 0.20390 | +0.03622 ± 0.00874 |        0 / 10 |
| covertype     | logistic | residual_25         | 0.16518 | -0.00249 ± 0.00286 |        8 / 10 |
| covertype     | logistic | local_error_25      | 0.22140 | +0.05373 ± 0.00840 |        0 / 10 |
| covertype     | mlp      | maximum_probability | 0.12691 | +0.00000 ± 0.00000 |        0 / 10 |
| covertype     | mlp      | entropy             | 0.12973 | +0.00282 ± 0.00104 |        0 / 10 |
| covertype     | mlp      | probability_margin  | 0.12751 | +0.00060 ± 0.00045 |        1 / 10 |
| covertype     | mlp      | logit_margin        | 0.12856 | +0.00164 ± 0.00083 |        0 / 10 |
| covertype     | mlp      | temperature         | 0.12689 | -0.00002 ± 0.00012 |        5 / 10 |
| covertype     | mlp      | random              | 0.24187 | +0.11495 ± 0.00576 |        0 / 10 |
| covertype     | mlp      | trust               | 0.15006 | +0.02314 ± 0.00663 |        0 / 10 |
| covertype     | mlp      | residual            | 0.12137 | -0.00554 ± 0.00350 |        9 / 10 |
| covertype     | mlp      | local_error         | 0.16363 | +0.03672 ± 0.00615 |        0 / 10 |
| covertype     | mlp      | blend               | 0.11955 | -0.00737 ± 0.00279 |       10 / 10 |
| covertype     | mlp      | residual_50         | 0.12508 | -0.00183 ± 0.00294 |        5 / 10 |
| covertype     | mlp      | local_error_50      | 0.18309 | +0.05618 ± 0.00691 |        0 / 10 |
| covertype     | mlp      | residual_25         | 0.12635 | -0.00056 ± 0.00179 |        3 / 10 |
| covertype     | mlp      | local_error_25      | 0.19495 | +0.06804 ± 0.00599 |        0 / 10 |
| digits        | logistic | maximum_probability | 0.00291 | +0.00000 ± 0.00000 |        0 / 10 |
| digits        | logistic | entropy             | 0.00308 | +0.00017 ± 0.00028 |        4 / 10 |
| digits        | logistic | probability_margin  | 0.00288 | -0.00003 ± 0.00013 |        5 / 10 |
| digits        | logistic | logit_margin        | 0.00291 | -0.00000 ± 0.00013 |        6 / 10 |
| digits        | logistic | temperature         | 0.00287 | -0.00003 ± 0.00011 |        5 / 10 |
| digits        | logistic | random              | 0.03407 | +0.03117 ± 0.00809 |        0 / 10 |
| digits        | logistic | trust               | 0.00314 | +0.00023 ± 0.00215 |        3 / 10 |
| digits        | logistic | residual            | 0.00566 | +0.00275 ± 0.00535 |        1 / 10 |
| digits        | logistic | local_error         | 0.02565 | +0.02274 ± 0.01017 |        0 / 10 |
| digits        | logistic | blend               | 0.00381 | +0.00091 ± 0.00134 |        2 / 10 |
| digits        | logistic | residual_50         | 0.00323 | +0.00032 ± 0.00088 |        2 / 10 |
| digits        | logistic | local_error_50      | 0.03053 | +0.02762 ± 0.01221 |        0 / 10 |
| digits        | logistic | residual_25         | 0.00387 | +0.00097 ± 0.00169 |        3 / 10 |
| digits        | logistic | local_error_25      | 0.03163 | +0.02873 ± 0.01066 |        0 / 10 |
| digits        | mlp      | maximum_probability | 0.01104 | +0.00000 ± 0.00000 |        0 / 10 |
| digits        | mlp      | entropy             | 0.01229 | +0.00125 ± 0.00134 |        0 / 10 |
| digits        | mlp      | probability_margin  | 0.01050 | -0.00053 ± 0.00102 |        8 / 10 |
| digits        | mlp      | logit_margin        | 0.01013 | -0.00091 ± 0.00236 |        6 / 10 |
| digits        | mlp      | temperature         | 0.01033 | -0.00071 ± 0.00133 |        9 / 10 |
| digits        | mlp      | random              | 0.06037 | +0.04933 ± 0.01589 |        0 / 10 |
| digits        | mlp      | trust               | 0.00597 | -0.00506 ± 0.00857 |        7 / 10 |
| digits        | mlp      | residual            | 0.00855 | -0.00249 ± 0.00568 |        7 / 10 |
| digits        | mlp      | local_error         | 0.03484 | +0.02381 ± 0.01492 |        0 / 10 |
| digits        | mlp      | blend               | 0.00740 | -0.00364 ± 0.00747 |        6 / 10 |
| digits        | mlp      | residual_50         | 0.00868 | -0.00236 ± 0.00618 |        5 / 10 |
| digits        | mlp      | local_error_50      | 0.04240 | +0.03137 ± 0.01596 |        0 / 10 |
| digits        | mlp      | residual_25         | 0.00905 | -0.00199 ± 0.00645 |        4 / 10 |
| digits        | mlp      | local_error_25      | 0.05089 | +0.03986 ± 0.01544 |        0 / 10 |
| local_noise   | logistic | maximum_probability | 0.17557 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | logistic | entropy             | 0.17557 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | logistic | probability_margin  | 0.17557 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | logistic | logit_margin        | 0.17557 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | logistic | temperature         | 0.17557 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | logistic | random              | 0.17189 | -0.00368 ± 0.01506 |        6 / 10 |
| local_noise   | logistic | trust               | 0.06798 | -0.10759 ± 0.01580 |       10 / 10 |
| local_noise   | logistic | residual            | 0.05503 | -0.12054 ± 0.01598 |       10 / 10 |
| local_noise   | logistic | local_error         | 0.05318 | -0.12239 ± 0.01656 |       10 / 10 |
| local_noise   | logistic | blend               | 0.05503 | -0.12054 ± 0.01684 |       10 / 10 |
| local_noise   | logistic | residual_50         | 0.05662 | -0.11895 ± 0.01442 |       10 / 10 |
| local_noise   | logistic | local_error_50      | 0.05666 | -0.11891 ± 0.01667 |       10 / 10 |
| local_noise   | logistic | residual_25         | 0.05702 | -0.11855 ± 0.01577 |       10 / 10 |
| local_noise   | logistic | local_error_25      | 0.05733 | -0.11824 ± 0.01793 |       10 / 10 |
| local_noise   | mlp      | maximum_probability | 0.09750 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | mlp      | entropy             | 0.09750 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | mlp      | probability_margin  | 0.09750 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | mlp      | logit_margin        | 0.09750 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | mlp      | temperature         | 0.09750 | +0.00000 ± 0.00000 |        0 / 10 |
| local_noise   | mlp      | random              | 0.17378 | +0.07628 ± 0.01488 |        0 / 10 |
| local_noise   | mlp      | trust               | 0.06791 | -0.02959 ± 0.01504 |       10 / 10 |
| local_noise   | mlp      | residual            | 0.05482 | -0.04268 ± 0.01411 |       10 / 10 |
| local_noise   | mlp      | local_error         | 0.05482 | -0.04267 ± 0.01483 |       10 / 10 |
| local_noise   | mlp      | blend               | 0.05530 | -0.04220 ± 0.01431 |       10 / 10 |
| local_noise   | mlp      | residual_50         | 0.05722 | -0.04027 ± 0.01338 |       10 / 10 |
| local_noise   | mlp      | local_error_50      | 0.05954 | -0.03796 ± 0.01438 |       10 / 10 |
| local_noise   | mlp      | residual_25         | 0.05679 | -0.04071 ± 0.01441 |       10 / 10 |
| local_noise   | mlp      | local_error_25      | 0.05972 | -0.03778 ± 0.01478 |       10 / 10 |
| moons         | logistic | maximum_probability | 0.03859 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | logistic | entropy             | 0.03859 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | logistic | probability_margin  | 0.03859 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | logistic | logit_margin        | 0.03859 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | logistic | temperature         | 0.03859 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | logistic | random              | 0.14333 | +0.10474 ± 0.00523 |        0 / 10 |
| moons         | logistic | trust               | 0.02628 | -0.01231 ± 0.00608 |       10 / 10 |
| moons         | logistic | residual            | 0.02096 | -0.01763 ± 0.00154 |       10 / 10 |
| moons         | logistic | local_error         | 0.02085 | -0.01774 ± 0.00214 |       10 / 10 |
| moons         | logistic | blend               | 0.02101 | -0.01758 ± 0.00215 |       10 / 10 |
| moons         | logistic | residual_50         | 0.02482 | -0.01377 ± 0.00467 |       10 / 10 |
| moons         | logistic | local_error_50      | 0.02293 | -0.01566 ± 0.00227 |       10 / 10 |
| moons         | logistic | residual_25         | 0.02624 | -0.01235 ± 0.00351 |       10 / 10 |
| moons         | logistic | local_error_25      | 0.02565 | -0.01294 ± 0.00303 |       10 / 10 |
| moons         | mlp      | maximum_probability | 0.01045 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | mlp      | entropy             | 0.01045 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | mlp      | probability_margin  | 0.01045 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | mlp      | logit_margin        | 0.01045 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | mlp      | temperature         | 0.01045 | +0.00000 ± 0.00000 |        0 / 10 |
| moons         | mlp      | random              | 0.06522 | +0.05477 ± 0.00567 |        0 / 10 |
| moons         | mlp      | trust               | 0.02027 | +0.00982 ± 0.00570 |        1 / 10 |
| moons         | mlp      | residual            | 0.01177 | +0.00133 ± 0.00369 |        4 / 10 |
| moons         | mlp      | local_error         | 0.01267 | +0.00223 ± 0.00108 |        0 / 10 |
| moons         | mlp      | blend               | 0.00988 | -0.00057 ± 0.00085 |        7 / 10 |
| moons         | mlp      | residual_50         | 0.01147 | +0.00102 ± 0.00476 |        7 / 10 |
| moons         | mlp      | local_error_50      | 0.01550 | +0.00505 ± 0.00298 |        0 / 10 |
| moons         | mlp      | residual_25         | 0.01056 | +0.00011 ± 0.00160 |        5 / 10 |
| moons         | mlp      | local_error_25      | 0.01895 | +0.00851 ± 0.00440 |        0 / 10 |
| uniform_noise | logistic | maximum_probability | 0.16413 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | logistic | entropy             | 0.16413 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | logistic | probability_margin  | 0.16413 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | logistic | logit_margin        | 0.16413 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | logistic | temperature         | 0.16413 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | logistic | random              | 0.16078 | -0.00335 ± 0.00893 |        6 / 10 |
| uniform_noise | logistic | trust               | 0.16172 | -0.00241 ± 0.00757 |        5 / 10 |
| uniform_noise | logistic | residual            | 0.16084 | -0.00329 ± 0.00794 |        5 / 10 |
| uniform_noise | logistic | local_error         | 0.16090 | -0.00323 ± 0.01485 |        6 / 10 |
| uniform_noise | logistic | blend               | 0.15888 | -0.00525 ± 0.01105 |        6 / 10 |
| uniform_noise | logistic | residual_50         | 0.16203 | -0.00210 ± 0.01034 |        3 / 10 |
| uniform_noise | logistic | local_error_50      | 0.16068 | -0.00345 ± 0.01015 |        7 / 10 |
| uniform_noise | logistic | residual_25         | 0.16310 | -0.00102 ± 0.00754 |        6 / 10 |
| uniform_noise | logistic | local_error_25      | 0.16434 | +0.00021 ± 0.01204 |        6 / 10 |
| uniform_noise | mlp      | maximum_probability | 0.16061 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | mlp      | entropy             | 0.16061 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | mlp      | probability_margin  | 0.16061 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | mlp      | logit_margin        | 0.16061 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | mlp      | temperature         | 0.16061 | +0.00000 ± 0.00000 |        0 / 10 |
| uniform_noise | mlp      | random              | 0.16222 | +0.00161 ± 0.01131 |        4 / 10 |
| uniform_noise | mlp      | trust               | 0.16192 | +0.00131 ± 0.00811 |        6 / 10 |
| uniform_noise | mlp      | residual            | 0.16287 | +0.00227 ± 0.01417 |        5 / 10 |
| uniform_noise | mlp      | local_error         | 0.16392 | +0.00331 ± 0.01637 |        4 / 10 |
| uniform_noise | mlp      | blend               | 0.16175 | +0.00114 ± 0.01470 |        5 / 10 |
| uniform_noise | mlp      | residual_50         | 0.16170 | +0.00109 ± 0.01203 |        3 / 10 |
| uniform_noise | mlp      | local_error_50      | 0.16229 | +0.00168 ± 0.01139 |        5 / 10 |
| uniform_noise | mlp      | residual_25         | 0.16398 | +0.00337 ± 0.01037 |        2 / 10 |
| uniform_noise | mlp      | local_error_25      | 0.16428 | +0.00367 ± 0.01550 |        4 / 10 |

![Risk-coverage curves](risk-coverage.png)

## Recorded warnings

No fitting warnings were recorded.
