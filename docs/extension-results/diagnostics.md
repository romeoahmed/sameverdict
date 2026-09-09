# Locality extension diagnostics

All parameters were selected by Validation AURC. AUGRC is a secondary measure
of accepted-error mass integrated over coverage. Delta and W/T/L
(wins/ties/losses) compare each method with residual correction on the same
trial; lower AURC is better. SD describes variation across overlapping splits.

The 80% budget refers to Validation; reported coverage and risk are measured on
Test. Parentheses after risk give defined trials / total trials. Zero-strength
counts show how often selection retained the uncorrected score; n/a marks methods
without a strength parameter. See the [extension report](README.md) and
[research interpretation](../research-direction.md#6-extension-outcomes).

| Dataset       | Model    | Method              |    AURC |   AUGRC | Delta vs residual ± SD | W/T/L vs residual | Test coverage at 80% budget |       Test risk | Zero-strength trials |
| ------------- | -------- | ------------------- | ------: | ------: | ---------------------: | ----------------- | --------------------------: | --------------: | -------------------: |
| banknote      | logistic | blend               | 0.00011 | 0.00009 |     +0.00000 ± 0.00002 | 0/9/1             |                     0.79606 | 0.00000 (10/10) |                    6 |
| banknote      | logistic | confidence_residual | 0.00011 | 0.00009 |     +0.00000 ± 0.00001 | 0/9/1             |                     0.79015 | 0.00000 (10/10) |                    6 |
| banknote      | logistic | maximum_probability | 0.00011 | 0.00009 |     +0.00000 ± 0.00001 | 0/9/1             |                     0.78818 | 0.00000 (10/10) |                  n/a |
| banknote      | logistic | residual            | 0.00011 | 0.00009 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.79163 | 0.00000 (10/10) |                    8 |
| banknote      | logistic | shrinkage           | 0.00010 | 0.00008 |     -0.00000 ± 0.00001 | 1/9/0             |                     0.79310 | 0.00000 (10/10) |                    7 |
| banknote      | logistic | shuffled_residual   | 0.00011 | 0.00009 |     +0.00000 ± 0.00001 | 0/9/1             |                     0.79458 | 0.00000 (10/10) |                    8 |
| banknote      | mlp      | blend               | 0.00257 | 0.00233 |     +0.00031 ± 0.00033 | 0/2/8             |                     0.79163 | 0.00125 (10/10) |                    1 |
| banknote      | mlp      | confidence_residual | 0.00504 | 0.00402 |     +0.00279 ± 0.00609 | 0/2/8             |                     0.79310 | 0.00750 (10/10) |                    3 |
| banknote      | mlp      | maximum_probability | 0.00423 | 0.00346 |     +0.00198 ± 0.00410 | 1/2/7             |                     0.78670 | 0.00573 (10/10) |                  n/a |
| banknote      | mlp      | residual            | 0.00225 | 0.00204 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.79655 | 0.00241 (10/10) |                    1 |
| banknote      | mlp      | shrinkage           | 0.00251 | 0.00224 |     +0.00026 ± 0.00086 | 4/3/3             |                     0.80049 | 0.00359 (10/10) |                    1 |
| banknote      | mlp      | shuffled_residual   | 0.00404 | 0.00330 |     +0.00179 ± 0.00406 | 1/2/7             |                     0.78719 | 0.00572 (10/10) |                    3 |
| covertype     | logistic | blend               | 0.15042 | 0.09468 |     +0.00078 ± 0.00211 | 4/0/6             |                     0.80523 | 0.22039 (10/10) |                    0 |
| covertype     | logistic | confidence_residual | 0.16857 | 0.10127 |     +0.01892 ± 0.00363 | 0/0/10            |                     0.79943 | 0.22659 (10/10) |                    8 |
| covertype     | logistic | maximum_probability | 0.16767 | 0.10092 |     +0.01803 ± 0.00284 | 0/0/10            |                     0.79923 | 0.22624 (10/10) |                  n/a |
| covertype     | logistic | residual            | 0.14964 | 0.09345 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.80270 | 0.21845 (10/10) |                    0 |
| covertype     | logistic | shrinkage           | 0.15234 | 0.09452 |     +0.00270 ± 0.00240 | 2/0/8             |                     0.80143 | 0.21818 (10/10) |                    0 |
| covertype     | logistic | shuffled_residual   | 0.16784 | 0.10105 |     +0.01820 ± 0.00362 | 0/0/10            |                     0.79900 | 0.22673 (10/10) |                    7 |
| covertype     | mlp      | blend               | 0.11955 | 0.07746 |     -0.00182 ± 0.00372 | 7/0/3             |                     0.80557 | 0.18654 (10/10) |                    0 |
| covertype     | mlp      | confidence_residual | 0.12713 | 0.08001 |     +0.00576 ± 0.00342 | 0/1/9             |                     0.80187 | 0.18998 (10/10) |                    7 |
| covertype     | mlp      | maximum_probability | 0.12691 | 0.07992 |     +0.00554 ± 0.00350 | 0/1/9             |                     0.80253 | 0.18969 (10/10) |                  n/a |
| covertype     | mlp      | residual            | 0.12137 | 0.07787 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.80433 | 0.18764 (10/10) |                    1 |
| covertype     | mlp      | shrinkage           | 0.12247 | 0.07849 |     +0.00110 ± 0.00243 | 2/1/7             |                     0.80537 | 0.18852 (10/10) |                    1 |
| covertype     | mlp      | shuffled_residual   | 0.12703 | 0.08001 |     +0.00566 ± 0.00361 | 0/1/9             |                     0.80160 | 0.18913 (10/10) |                    6 |
| digits        | logistic | blend               | 0.00381 | 0.00305 |     -0.00185 ± 0.00546 | 4/2/4             |                     0.79667 | 0.00376 (10/10) |                    2 |
| digits        | logistic | confidence_residual | 0.00283 | 0.00245 |     -0.00283 ± 0.00532 | 10/0/0            |                     0.79296 | 0.00328 (10/10) |                    1 |
| digits        | logistic | maximum_probability | 0.00291 | 0.00252 |     -0.00275 ± 0.00535 | 7/2/1             |                     0.79370 | 0.00326 (10/10) |                  n/a |
| digits        | logistic | residual            | 0.00566 | 0.00336 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.79481 | 0.00325 (10/10) |                    2 |
| digits        | logistic | shrinkage           | 0.00528 | 0.00310 |     -0.00038 ± 0.00179 | 5/3/2             |                     0.79926 | 0.00324 (10/10) |                    2 |
| digits        | logistic | shuffled_residual   | 0.00322 | 0.00265 |     -0.00244 ± 0.00549 | 6/1/3             |                     0.79926 | 0.00374 (10/10) |                    5 |
| digits        | mlp      | blend               | 0.00740 | 0.00617 |     -0.00115 ± 0.00216 | 4/0/6             |                     0.79741 | 0.00880 (10/10) |                    2 |
| digits        | mlp      | confidence_residual | 0.01068 | 0.00691 |     +0.00213 ± 0.00590 | 3/0/7             |                     0.79741 | 0.01097 (10/10) |                    0 |
| digits        | mlp      | maximum_probability | 0.01104 | 0.00704 |     +0.00249 ± 0.00568 | 3/0/7             |                     0.79519 | 0.01009 (10/10) |                  n/a |
| digits        | mlp      | residual            | 0.00855 | 0.00668 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.79444 | 0.01093 (10/10) |                    0 |
| digits        | mlp      | shrinkage           | 0.00806 | 0.00657 |     -0.00048 ± 0.00187 | 6/0/4             |                     0.79926 | 0.01092 (10/10) |                    0 |
| digits        | mlp      | shuffled_residual   | 0.01091 | 0.00711 |     +0.00236 ± 0.00453 | 2/0/8             |                     0.79444 | 0.01101 (10/10) |                    6 |
| local_noise   | logistic | blend               | 0.05503 | 0.03969 |     +0.00000 ± 0.00222 | 4/0/6             |                     0.79144 | 0.10582 (10/10) |                    0 |
| local_noise   | logistic | confidence_residual | 0.17338 | 0.08497 |     +0.11835 ± 0.01526 | 0/0/10            |                     0.81733 | 0.16711 (10/10) |                    1 |
| local_noise   | logistic | maximum_probability | 0.17557 | 0.08436 |     +0.12054 ± 0.01598 | 0/0/10            |                     0.80644 | 0.16660 (10/10) |                  n/a |
| local_noise   | logistic | residual            | 0.05503 | 0.03958 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.79678 | 0.10666 (10/10) |                    0 |
| local_noise   | logistic | shrinkage           | 0.05469 | 0.03954 |     -0.00034 ± 0.00206 | 4/0/6             |                     0.80256 | 0.11085 (10/10) |                    0 |
| local_noise   | logistic | shuffled_residual   | 0.16938 | 0.08262 |     +0.11435 ± 0.02674 | 0/0/10            |                     0.80444 | 0.16349 (10/10) |                    4 |
| local_noise   | mlp      | blend               | 0.05530 | 0.04031 |     +0.00048 ± 0.00216 | 4/0/6             |                     0.78911 | 0.10770 (10/10) |                    0 |
| local_noise   | mlp      | confidence_residual | 0.09743 | 0.06120 |     +0.04261 ± 0.01389 | 0/0/10            |                     0.80889 | 0.14664 (10/10) |                    3 |
| local_noise   | mlp      | maximum_probability | 0.09750 | 0.06099 |     +0.04268 ± 0.01411 | 0/0/10            |                     0.80000 | 0.14617 (10/10) |                  n/a |
| local_noise   | mlp      | residual            | 0.05482 | 0.04030 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.80256 | 0.11378 (10/10) |                    0 |
| local_noise   | mlp      | shrinkage           | 0.05385 | 0.04038 |     -0.00097 ± 0.00383 | 5/0/5             |                     0.80111 | 0.11223 (10/10) |                    0 |
| local_noise   | mlp      | shuffled_residual   | 0.09536 | 0.06008 |     +0.04054 ± 0.01707 | 0/0/10            |                     0.80300 | 0.14401 (10/10) |                    6 |
| moons         | logistic | blend               | 0.02101 | 0.01705 |     +0.00005 ± 0.00137 | 4/0/6             |                     0.79767 | 0.02995 (10/10) |                    0 |
| moons         | logistic | confidence_residual | 0.03862 | 0.03008 |     +0.01766 ± 0.00151 | 0/0/10            |                     0.79833 | 0.07765 (10/10) |                    6 |
| moons         | logistic | maximum_probability | 0.03859 | 0.03000 |     +0.01763 ± 0.00154 | 0/0/10            |                     0.79833 | 0.07765 (10/10) |                  n/a |
| moons         | logistic | residual            | 0.02096 | 0.01720 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.80056 | 0.03055 (10/10) |                    0 |
| moons         | logistic | shrinkage           | 0.02077 | 0.01730 |     -0.00019 ± 0.00098 | 4/0/6             |                     0.79656 | 0.03125 (10/10) |                    0 |
| moons         | logistic | shuffled_residual   | 0.03810 | 0.02969 |     +0.01714 ± 0.00213 | 0/0/10            |                     0.79822 | 0.07664 (10/10) |                    6 |
| moons         | mlp      | blend               | 0.00988 | 0.00821 |     -0.00189 ± 0.00374 | 6/0/4             |                     0.80656 | 0.01722 (10/10) |                    0 |
| moons         | mlp      | confidence_residual | 0.01098 | 0.00878 |     -0.00080 ± 0.00226 | 5/0/5             |                     0.80800 | 0.01922 (10/10) |                    3 |
| moons         | mlp      | maximum_probability | 0.01045 | 0.00865 |     -0.00133 ± 0.00369 | 6/0/4             |                     0.80700 | 0.01965 (10/10) |                  n/a |
| moons         | mlp      | residual            | 0.01177 | 0.00857 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.80600 | 0.01747 (10/10) |                    0 |
| moons         | mlp      | shrinkage           | 0.01162 | 0.00861 |     -0.00015 ± 0.00108 | 3/0/7             |                     0.80600 | 0.01760 (10/10) |                    0 |
| moons         | mlp      | shuffled_residual   | 0.01045 | 0.00866 |     -0.00133 ± 0.00375 | 5/0/5             |                     0.80767 | 0.01950 (10/10) |                    5 |
| spambase      | logistic | blend               | 0.01940 | 0.01439 |     -0.00526 ± 0.00431 | 10/0/0            |                     0.80032 | 0.03310 (10/10) |                    0 |
| spambase      | logistic | confidence_residual | 0.02198 | 0.01518 |     -0.00267 ± 0.00446 | 8/0/2             |                     0.79525 | 0.03416 (10/10) |                    4 |
| spambase      | logistic | maximum_probability | 0.02174 | 0.01473 |     -0.00292 ± 0.00615 | 7/1/2             |                     0.79636 | 0.03250 (10/10) |                  n/a |
| spambase      | logistic | residual            | 0.02466 | 0.01513 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.79968 | 0.03182 (10/10) |                    1 |
| spambase      | logistic | shrinkage           | 0.02442 | 0.01498 |     -0.00024 ± 0.00122 | 6/1/3             |                     0.79858 | 0.03168 (10/10) |                    1 |
| spambase      | logistic | shuffled_residual   | 0.02351 | 0.01508 |     -0.00114 ± 0.00652 | 4/1/5             |                     0.79668 | 0.03347 (10/10) |                    2 |
| spambase      | mlp      | blend               | 0.01870 | 0.01299 |     -0.00160 ± 0.00305 | 6/2/2             |                     0.79873 | 0.02858 (10/10) |                    2 |
| spambase      | mlp      | confidence_residual | 0.02024 | 0.01327 |     -0.00007 ± 0.00476 | 5/1/4             |                     0.79320 | 0.02855 (10/10) |                    3 |
| spambase      | mlp      | maximum_probability | 0.01884 | 0.01284 |     -0.00147 ± 0.00425 | 5/2/3             |                     0.79557 | 0.02754 (10/10) |                  n/a |
| spambase      | mlp      | residual            | 0.02030 | 0.01300 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.79763 | 0.02848 (10/10) |                    2 |
| spambase      | mlp      | shrinkage           | 0.02039 | 0.01300 |     +0.00009 ± 0.00293 | 4/1/5             |                     0.79731 | 0.02757 (10/10) |                    1 |
| spambase      | mlp      | shuffled_residual   | 0.01904 | 0.01303 |     -0.00127 ± 0.00382 | 5/2/3             |                     0.79415 | 0.02606 (10/10) |                    6 |
| uniform_noise | logistic | blend               | 0.15888 | 0.07971 |     -0.00196 ± 0.00529 | 6/2/2             |                     0.79622 | 0.15869 (10/10) |                    2 |
| uniform_noise | logistic | confidence_residual | 0.15244 | 0.07796 |     -0.00840 ± 0.01192 | 9/0/1             |                     0.81389 | 0.15727 (10/10) |                    0 |
| uniform_noise | logistic | maximum_probability | 0.16413 | 0.07980 |     +0.00329 ± 0.00794 | 2/3/5             |                     0.81211 | 0.15544 (10/10) |                  n/a |
| uniform_noise | logistic | residual            | 0.16084 | 0.07937 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.81067 | 0.15840 (10/10) |                    3 |
| uniform_noise | logistic | shrinkage           | 0.16129 | 0.07950 |     +0.00044 ± 0.00646 | 3/2/5             |                     0.81322 | 0.15777 (10/10) |                    2 |
| uniform_noise | logistic | shuffled_residual   | 0.16518 | 0.08053 |     +0.00434 ± 0.01318 | 3/2/5             |                     0.81111 | 0.15781 (10/10) |                    2 |
| uniform_noise | mlp      | blend               | 0.16175 | 0.08081 |     -0.00112 ± 0.00562 | 5/1/4             |                     0.77322 | 0.16164 (10/10) |                    1 |
| uniform_noise | mlp      | confidence_residual | 0.15033 | 0.07748 |     -0.01255 ± 0.01164 | 7/1/2             |                     0.80189 | 0.15782 (10/10) |                    1 |
| uniform_noise | mlp      | maximum_probability | 0.16061 | 0.07958 |     -0.00227 ± 0.01417 | 4/1/5             |                     0.81333 | 0.15641 (10/10) |                  n/a |
| uniform_noise | mlp      | residual            | 0.16287 | 0.08030 |     +0.00000 ± 0.00000 | 0/10/0            |                     0.80622 | 0.16051 (10/10) |                    1 |
| uniform_noise | mlp      | shrinkage           | 0.16539 | 0.08073 |     +0.00251 ± 0.00673 | 3/1/6             |                     0.81167 | 0.16030 (10/10) |                    1 |
| uniform_noise | mlp      | shuffled_residual   | 0.16373 | 0.08092 |     +0.00086 ± 0.01739 | 4/1/5             |                     0.81300 | 0.15937 (10/10) |                    2 |

## Observed error counts

Minimum and maximum error counts across the ten splits. Counts are shared
across selectors because each trial uses the same classifier and partitions.

| Dataset       | Model    | Reference | Validation | Test    |
| ------------- | -------- | --------- | ---------- | ------- |
| banknote      | logistic | 0-4       | 0-5        | 0-3     |
| banknote      | mlp      | 3-24      | 0-25       | 2-23    |
| covertype     | logistic | 1051-1120 | 798-849    | 815-842 |
| covertype     | mlp      | 903-979   | 691-796    | 700-750 |
| digits        | logistic | 7-17      | 7-15       | 5-12    |
| digits        | mlp      | 11-37     | 12-25      | 8-26    |
| local_noise   | logistic | 199-230   | 149-179    | 144-173 |
| local_noise   | mlp      | 200-233   | 153-182    | 144-172 |
| moons         | logistic | 154-188   | 118-141    | 121-140 |
| moons         | mlp      | 62-104    | 42-69      | 50-70   |
| spambase      | logistic | 55-72     | 38-57      | 36-61   |
| spambase      | mlp      | 45-70     | 37-52      | 31-61   |
| uniform_noise | logistic | 181-226   | 134-157    | 125-163 |
| uniform_noise | mlp      | 189-231   | 139-164    | 129-160 |

![Paired locality comparisons](locality.png)
