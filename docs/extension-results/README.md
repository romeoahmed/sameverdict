# Locality and shrinkage results

This table summarizes 140 fitted trials under the
[frozen protocol](../extension-protocol.md). Each dataset/model setting has ten overlapping
splits; all methods within a trial share one fixed classifier.

AURC is the mean risk over nonempty ranked prefixes; lower is better. Paired
delta is the method's AURC minus maximum probability on the same trial. SD
describes split variation, not uncertainty from independent replications.
A win requires an unrounded paired difference below $-10^{-12}$; equal rounded
values can therefore have different win counts.

See [operating points and ablations](operating-points.md),
[per-trial evidence](trials.json), and [run provenance](manifest.json).
The 140 combinations include the original 100. [Diagnostics](diagnostics.md)
compare locality controls, AUGRC, and sparse-error regimes.

| Dataset       | Model    | Method              |    AURC |  Paired delta ± SD | Wins / trials |
| ------------- | -------- | ------------------- | ------: | -----------------: | ------------: |
| banknote      | logistic | maximum_probability | 0.00011 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | logistic | entropy             | 0.00011 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | logistic | probability_margin  | 0.00011 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | logistic | logit_margin        | 0.00011 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | logistic | temperature         | 0.00011 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | logistic | random              | 0.00739 | +0.00728 ± 0.00472 |        0 / 10 |
| banknote      | logistic | trust               | 0.00057 | +0.00046 ± 0.00130 |        3 / 10 |
| banknote      | logistic | residual            | 0.00011 | -0.00000 ± 0.00001 |        1 / 10 |
| banknote      | logistic | local_error         | 0.00424 | +0.00413 ± 0.00534 |        0 / 10 |
| banknote      | logistic | blend               | 0.00011 | +0.00000 ± 0.00002 |        1 / 10 |
| banknote      | logistic | residual_50         | 0.00010 | -0.00001 ± 0.00002 |        2 / 10 |
| banknote      | logistic | local_error_50      | 0.00692 | +0.00681 ± 0.00596 |        0 / 10 |
| banknote      | logistic | residual_25         | 0.00011 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | logistic | local_error_25      | 0.00750 | +0.00740 ± 0.00467 |        0 / 10 |
| banknote      | logistic | shrinkage           | 0.00010 | -0.00000 ± 0.00001 |        2 / 10 |
| banknote      | logistic | confidence_residual | 0.00011 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | logistic | shuffled_residual   | 0.00011 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | mlp      | maximum_probability | 0.00423 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | mlp      | entropy             | 0.00423 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | mlp      | probability_margin  | 0.00423 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | mlp      | logit_margin        | 0.00423 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | mlp      | temperature         | 0.00423 | +0.00000 ± 0.00000 |        0 / 10 |
| banknote      | mlp      | random              | 0.03350 | +0.02926 ± 0.02563 |        0 / 10 |
| banknote      | mlp      | trust               | 0.00445 | +0.00021 ± 0.00219 |        5 / 10 |
| banknote      | mlp      | residual            | 0.00225 | -0.00198 ± 0.00410 |        7 / 10 |
| banknote      | mlp      | local_error         | 0.00970 | +0.00547 ± 0.00690 |        1 / 10 |
| banknote      | mlp      | blend               | 0.00257 | -0.00167 ± 0.00383 |        7 / 10 |
| banknote      | mlp      | residual_50         | 0.00229 | -0.00194 ± 0.00432 |        6 / 10 |
| banknote      | mlp      | local_error_50      | 0.01555 | +0.01132 ± 0.00918 |        1 / 10 |
| banknote      | mlp      | residual_25         | 0.00453 | +0.00030 ± 0.00157 |        5 / 10 |
| banknote      | mlp      | local_error_25      | 0.02672 | +0.02249 ± 0.01530 |        0 / 10 |
| banknote      | mlp      | shrinkage           | 0.00251 | -0.00172 ± 0.00329 |        8 / 10 |
| banknote      | mlp      | confidence_residual | 0.00504 | +0.00081 ± 0.00201 |        1 / 10 |
| banknote      | mlp      | shuffled_residual   | 0.00404 | -0.00019 ± 0.00071 |        4 / 10 |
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
| covertype     | logistic | shrinkage           | 0.15234 | -0.01534 ± 0.00187 |       10 / 10 |
| covertype     | logistic | confidence_residual | 0.16857 | +0.00089 ± 0.00202 |        0 / 10 |
| covertype     | logistic | shuffled_residual   | 0.16784 | +0.00017 ± 0.00096 |        1 / 10 |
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
| covertype     | mlp      | shrinkage           | 0.12247 | -0.00445 ± 0.00292 |        9 / 10 |
| covertype     | mlp      | confidence_residual | 0.12713 | +0.00022 ± 0.00073 |        1 / 10 |
| covertype     | mlp      | shuffled_residual   | 0.12703 | +0.00011 ± 0.00060 |        2 / 10 |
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
| digits        | logistic | shrinkage           | 0.00528 | +0.00237 ± 0.00646 |        2 / 10 |
| digits        | logistic | confidence_residual | 0.00283 | -0.00008 ± 0.00011 |        8 / 10 |
| digits        | logistic | shuffled_residual   | 0.00322 | +0.00031 ± 0.00096 |        1 / 10 |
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
| digits        | mlp      | shrinkage           | 0.00806 | -0.00297 ± 0.00585 |        8 / 10 |
| digits        | mlp      | confidence_residual | 0.01068 | -0.00036 ± 0.00090 |        6 / 10 |
| digits        | mlp      | shuffled_residual   | 0.01091 | -0.00013 ± 0.00474 |        2 / 10 |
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
| local_noise   | logistic | shrinkage           | 0.05469 | -0.12088 ± 0.01660 |       10 / 10 |
| local_noise   | logistic | confidence_residual | 0.17338 | -0.00219 ± 0.01283 |        6 / 10 |
| local_noise   | logistic | shuffled_residual   | 0.16938 | -0.00619 ± 0.01815 |        3 / 10 |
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
| local_noise   | mlp      | shrinkage           | 0.05385 | -0.04364 ± 0.01496 |       10 / 10 |
| local_noise   | mlp      | confidence_residual | 0.09743 | -0.00006 ± 0.00090 |        4 / 10 |
| local_noise   | mlp      | shuffled_residual   | 0.09536 | -0.00214 ± 0.00616 |        3 / 10 |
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
| moons         | logistic | shrinkage           | 0.02077 | -0.01782 ± 0.00200 |       10 / 10 |
| moons         | logistic | confidence_residual | 0.03862 | +0.00003 ± 0.00045 |        2 / 10 |
| moons         | logistic | shuffled_residual   | 0.03810 | -0.00049 ± 0.00150 |        3 / 10 |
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
| moons         | mlp      | shrinkage           | 0.01162 | +0.00117 ± 0.00264 |        4 / 10 |
| moons         | mlp      | confidence_residual | 0.01098 | +0.00053 ± 0.00155 |        3 / 10 |
| moons         | mlp      | shuffled_residual   | 0.01045 | -0.00000 ± 0.00044 |        2 / 10 |
| spambase      | logistic | maximum_probability | 0.02174 | +0.00000 ± 0.00000 |        0 / 10 |
| spambase      | logistic | entropy             | 0.02186 | +0.00012 ± 0.00039 |        0 / 10 |
| spambase      | logistic | probability_margin  | 0.02174 | +0.00000 ± 0.00000 |        0 / 10 |
| spambase      | logistic | logit_margin        | 0.02186 | +0.00012 ± 0.00039 |        0 / 10 |
| spambase      | logistic | temperature         | 0.02177 | +0.00003 ± 0.00010 |        0 / 10 |
| spambase      | logistic | random              | 0.07500 | +0.05326 ± 0.01084 |        0 / 10 |
| spambase      | logistic | trust               | 0.03111 | +0.00937 ± 0.00831 |        1 / 10 |
| spambase      | logistic | residual            | 0.02466 | +0.00292 ± 0.00615 |        2 / 10 |
| spambase      | logistic | local_error         | 0.04004 | +0.01830 ± 0.00607 |        0 / 10 |
| spambase      | logistic | blend               | 0.01940 | -0.00234 ± 0.00474 |        8 / 10 |
| spambase      | logistic | residual_50         | 0.02317 | +0.00143 ± 0.00382 |        4 / 10 |
| spambase      | logistic | local_error_50      | 0.04134 | +0.01960 ± 0.00994 |        0 / 10 |
| spambase      | logistic | residual_25         | 0.02401 | +0.00227 ± 0.00518 |        4 / 10 |
| spambase      | logistic | local_error_25      | 0.04699 | +0.02525 ± 0.00834 |        0 / 10 |
| spambase      | logistic | shrinkage           | 0.02442 | +0.00268 ± 0.00647 |        2 / 10 |
| spambase      | logistic | confidence_residual | 0.02198 | +0.00024 ± 0.00296 |        1 / 10 |
| spambase      | logistic | shuffled_residual   | 0.02351 | +0.00177 ± 0.00271 |        1 / 10 |
| spambase      | mlp      | maximum_probability | 0.01884 | +0.00000 ± 0.00000 |        0 / 10 |
| spambase      | mlp      | entropy             | 0.01884 | +0.00000 ± 0.00000 |        0 / 10 |
| spambase      | mlp      | probability_margin  | 0.01884 | +0.00000 ± 0.00000 |        0 / 10 |
| spambase      | mlp      | logit_margin        | 0.01884 | +0.00000 ± 0.00000 |        0 / 10 |
| spambase      | mlp      | temperature         | 0.01884 | +0.00000 ± 0.00000 |        0 / 10 |
| spambase      | mlp      | random              | 0.06915 | +0.05031 ± 0.00998 |        0 / 10 |
| spambase      | mlp      | trust               | 0.02977 | +0.01093 ± 0.00899 |        1 / 10 |
| spambase      | mlp      | residual            | 0.02030 | +0.00147 ± 0.00425 |        3 / 10 |
| spambase      | mlp      | local_error         | 0.04022 | +0.02138 ± 0.00778 |        0 / 10 |
| spambase      | mlp      | blend               | 0.01870 | -0.00013 ± 0.00168 |        4 / 10 |
| spambase      | mlp      | residual_50         | 0.01883 | -0.00001 ± 0.00229 |        3 / 10 |
| spambase      | mlp      | local_error_50      | 0.04568 | +0.02684 ± 0.00729 |        0 / 10 |
| spambase      | mlp      | residual_25         | 0.01976 | +0.00092 ± 0.00202 |        2 / 10 |
| spambase      | mlp      | local_error_25      | 0.04749 | +0.02865 ± 0.01004 |        0 / 10 |
| spambase      | mlp      | shrinkage           | 0.02039 | +0.00155 ± 0.00320 |        3 / 10 |
| spambase      | mlp      | confidence_residual | 0.02024 | +0.00140 ± 0.00337 |        3 / 10 |
| spambase      | mlp      | shuffled_residual   | 0.01904 | +0.00020 ± 0.00138 |        3 / 10 |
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
| uniform_noise | logistic | shrinkage           | 0.16129 | -0.00284 ± 0.00533 |        5 / 10 |
| uniform_noise | logistic | confidence_residual | 0.15244 | -0.01169 ± 0.01099 |        8 / 10 |
| uniform_noise | logistic | shuffled_residual   | 0.16518 | +0.00105 ± 0.00720 |        3 / 10 |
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
| uniform_noise | mlp      | shrinkage           | 0.16539 | +0.00478 ± 0.01057 |        4 / 10 |
| uniform_noise | mlp      | confidence_residual | 0.15033 | -0.01028 ± 0.01414 |        7 / 10 |
| uniform_noise | mlp      | shuffled_residual   | 0.16373 | +0.00312 ± 0.00805 |        2 / 10 |

![Risk-coverage curves](risk-coverage.png)

## Recorded warnings

- Could not find the number of physical cores for the following reason:
  invalid literal for int() with base 10: ''
  Returning the number of logical cores instead. You can silence this warning by setting LOKY_MAX_CPU_COUNT to the number of cores you want to use.
