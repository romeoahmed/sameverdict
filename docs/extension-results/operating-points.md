# Operating points and reference-budget ablations

Values average trial-level rates across ten overlapping splits. Undefined
values are omitted; fixed-policy risk reports the number of defined trials.
This page separates retrospective ordering, frozen thresholds, and Reference
budget effects. See the [main result table](README.md) for AURC comparisons.

## Retrospective ranking

Risk is evaluated on the first 80% or 90% of ranked Test examples, rounded
down to an integer count, with expected ordering within exact ties. Error
capture is the fraction of all Test errors excluded by rejecting the remaining
approximately 20%. It is undefined on a trial with no Test errors.

| Dataset       | Model    | Method              | Risk at 80% | Risk at 90% | Error capture at 20% rejection |
| ------------- | -------- | ------------------- | ----------: | ----------: | -----------------------------: |
| banknote      | logistic | maximum_probability |     0.00000 |     0.00000 |                        1.00000 |
| banknote      | logistic | residual            |     0.00000 |     0.00000 |                        1.00000 |
| banknote      | logistic | blend               |     0.00000 |     0.00000 |                        1.00000 |
| banknote      | mlp      | maximum_probability |     0.00679 |     0.01154 |                        0.92314 |
| banknote      | mlp      | residual            |     0.00123 |     0.00659 |                        0.97065 |
| banknote      | mlp      | blend               |     0.00123 |     0.00769 |                        0.97065 |
| covertype     | logistic | maximum_probability |     0.22646 |     0.25152 |                        0.34388 |
| covertype     | logistic | residual            |     0.21779 |     0.24659 |                        0.36900 |
| covertype     | logistic | blend               |     0.21908 |     0.24770 |                        0.36529 |
| covertype     | mlp      | maximum_probability |     0.18854 |     0.21493 |                        0.37658 |
| covertype     | mlp      | residual            |     0.18633 |     0.21219 |                        0.38390 |
| covertype     | mlp      | blend               |     0.18471 |     0.21219 |                        0.38935 |
| digits        | logistic | maximum_probability |     0.00417 |     0.00905 |                        0.91692 |
| digits        | logistic | residual            |     0.00463 |     0.00905 |                        0.90692 |
| digits        | logistic | blend               |     0.00417 |     0.00905 |                        0.91343 |
| digits        | mlp      | maximum_probability |     0.00926 |     0.02305 |                        0.89282 |
| digits        | mlp      | residual            |     0.00972 |     0.02387 |                        0.88041 |
| digits        | mlp      | blend               |     0.00972 |     0.02387 |                        0.88226 |
| local_noise   | logistic | maximum_probability |     0.16597 |     0.16765 |                        0.22622 |
| local_noise   | logistic | residual            |     0.10875 |     0.14432 |                        0.49453 |
| local_noise   | logistic | blend               |     0.10994 |     0.14431 |                        0.48842 |
| local_noise   | mlp      | maximum_probability |     0.14528 |     0.15704 |                        0.33061 |
| local_noise   | mlp      | residual            |     0.11194 |     0.14617 |                        0.48496 |
| local_noise   | mlp      | blend               |     0.11235 |     0.14565 |                        0.48281 |
| moons         | logistic | maximum_probability |     0.07750 |     0.10654 |                        0.56764 |
| moons         | logistic | residual            |     0.03014 |     0.06519 |                        0.83213 |
| moons         | logistic | blend               |     0.03138 |     0.06577 |                        0.82551 |
| moons         | mlp      | maximum_probability |     0.01833 |     0.03296 |                        0.77562 |
| moons         | mlp      | residual            |     0.01708 |     0.03173 |                        0.78926 |
| moons         | mlp      | blend               |     0.01694 |     0.03086 |                        0.79147 |
| spambase      | logistic | maximum_probability |     0.03386 |     0.04472 |                        0.64429 |
| spambase      | logistic | residual            |     0.03267 |     0.04366 |                        0.65803 |
| spambase      | logistic | blend               |     0.03307 |     0.04454 |                        0.65458 |
| spambase      | mlp      | maximum_probability |     0.02752 |     0.03979 |                        0.68807 |
| spambase      | mlp      | residual            |     0.02733 |     0.03908 |                        0.68876 |
| spambase      | mlp      | blend               |     0.02733 |     0.03926 |                        0.68985 |
| uniform_noise | logistic | maximum_probability |     0.15667 |     0.15864 |                        0.22006 |
| uniform_noise | logistic | residual            |     0.15847 |     0.16099 |                        0.21170 |
| uniform_noise | logistic | blend               |     0.15835 |     0.16075 |                        0.21266 |
| uniform_noise | mlp      | maximum_probability |     0.15681 |     0.15741 |                        0.22666 |
| uniform_noise | mlp      | residual            |     0.16069 |     0.16111 |                        0.20701 |
| uniform_noise | mlp      | blend               |     0.16116 |     0.16138 |                        0.20534 |

## Frozen validation thresholds

Validation chooses a threshold that respects its coverage budget and accepts
whole score-tie blocks. The table reports actual Test coverage and conditional
risk after applying that frozen threshold. These policies can yield different
Test coverages, so their risks are not comparisons at exactly equal coverage.

| Dataset       | Model    | Method              | Validation budget | Test coverage | Test risk | Defined risks / trials |
| ------------- | -------- | ------------------- | ----------------: | ------------: | --------: | ---------------------: |
| banknote      | logistic | maximum_probability |               0.8 |       0.78818 |   0.00000 |                  10/10 |
| banknote      | logistic | maximum_probability |               0.9 |       0.89360 |   0.00000 |                  10/10 |
| banknote      | logistic | residual            |               0.8 |       0.79163 |   0.00000 |                  10/10 |
| banknote      | logistic | residual            |               0.9 |       0.89212 |   0.00000 |                  10/10 |
| banknote      | logistic | blend               |               0.8 |       0.79606 |   0.00000 |                  10/10 |
| banknote      | logistic | blend               |               0.9 |       0.89310 |   0.00000 |                  10/10 |
| banknote      | mlp      | maximum_probability |               0.8 |       0.78670 |   0.00573 |                  10/10 |
| banknote      | mlp      | maximum_probability |               0.9 |       0.89754 |   0.01205 |                  10/10 |
| banknote      | mlp      | residual            |               0.8 |       0.79655 |   0.00241 |                  10/10 |
| banknote      | mlp      | residual            |               0.9 |       0.90099 |   0.00696 |                  10/10 |
| banknote      | mlp      | blend               |               0.8 |       0.79163 |   0.00125 |                  10/10 |
| banknote      | mlp      | blend               |               0.9 |       0.89606 |   0.00650 |                  10/10 |
| covertype     | logistic | maximum_probability |               0.8 |       0.79923 |   0.22624 |                  10/10 |
| covertype     | logistic | maximum_probability |               0.9 |       0.90100 |   0.25182 |                  10/10 |
| covertype     | logistic | residual            |               0.8 |       0.80270 |   0.21845 |                  10/10 |
| covertype     | logistic | residual            |               0.9 |       0.90357 |   0.24782 |                  10/10 |
| covertype     | logistic | blend               |               0.8 |       0.80523 |   0.22039 |                  10/10 |
| covertype     | logistic | blend               |               0.9 |       0.90197 |   0.24811 |                  10/10 |
| covertype     | mlp      | maximum_probability |               0.8 |       0.80253 |   0.18969 |                  10/10 |
| covertype     | mlp      | maximum_probability |               0.9 |       0.89973 |   0.21464 |                  10/10 |
| covertype     | mlp      | residual            |               0.8 |       0.80433 |   0.18764 |                  10/10 |
| covertype     | mlp      | residual            |               0.9 |       0.90050 |   0.21242 |                  10/10 |
| covertype     | mlp      | blend               |               0.8 |       0.80557 |   0.18654 |                  10/10 |
| covertype     | mlp      | blend               |               0.9 |       0.90130 |   0.21241 |                  10/10 |
| digits        | logistic | maximum_probability |               0.8 |       0.79370 |   0.00326 |                  10/10 |
| digits        | logistic | maximum_probability |               0.9 |       0.90037 |   0.00855 |                  10/10 |
| digits        | logistic | residual            |               0.8 |       0.79481 |   0.00325 |                  10/10 |
| digits        | logistic | residual            |               0.9 |       0.90074 |   0.00776 |                  10/10 |
| digits        | logistic | blend               |               0.8 |       0.79667 |   0.00376 |                  10/10 |
| digits        | logistic | blend               |               0.9 |       0.90222 |   0.00861 |                  10/10 |
| digits        | mlp      | maximum_probability |               0.8 |       0.79519 |   0.01009 |                  10/10 |
| digits        | mlp      | maximum_probability |               0.9 |       0.90407 |   0.02493 |                  10/10 |
| digits        | mlp      | residual            |               0.8 |       0.79444 |   0.01093 |                  10/10 |
| digits        | mlp      | residual            |               0.9 |       0.90519 |   0.02451 |                  10/10 |
| digits        | mlp      | blend               |               0.8 |       0.79741 |   0.00880 |                  10/10 |
| digits        | mlp      | blend               |               0.9 |       0.90000 |   0.02308 |                  10/10 |
| local_noise   | logistic | maximum_probability |               0.8 |       0.80644 |   0.16660 |                  10/10 |
| local_noise   | logistic | maximum_probability |               0.9 |       0.90000 |   0.16733 |                  10/10 |
| local_noise   | logistic | residual            |               0.8 |       0.79678 |   0.10666 |                  10/10 |
| local_noise   | logistic | residual            |               0.9 |       0.89711 |   0.14206 |                  10/10 |
| local_noise   | logistic | blend               |               0.8 |       0.79144 |   0.10582 |                  10/10 |
| local_noise   | logistic | blend               |               0.9 |       0.88522 |   0.13829 |                  10/10 |
| local_noise   | mlp      | maximum_probability |               0.8 |       0.80000 |   0.14617 |                  10/10 |
| local_noise   | mlp      | maximum_probability |               0.9 |       0.90589 |   0.15792 |                  10/10 |
| local_noise   | mlp      | residual            |               0.8 |       0.80256 |   0.11378 |                  10/10 |
| local_noise   | mlp      | residual            |               0.9 |       0.89844 |   0.14495 |                  10/10 |
| local_noise   | mlp      | blend               |               0.8 |       0.78911 |   0.10770 |                  10/10 |
| local_noise   | mlp      | blend               |               0.9 |       0.88322 |   0.13910 |                  10/10 |
| moons         | logistic | maximum_probability |               0.8 |       0.79833 |   0.07765 |                  10/10 |
| moons         | logistic | maximum_probability |               0.9 |       0.89722 |   0.10635 |                  10/10 |
| moons         | logistic | residual            |               0.8 |       0.80056 |   0.03055 |                  10/10 |
| moons         | logistic | residual            |               0.9 |       0.89944 |   0.06551 |                  10/10 |
| moons         | logistic | blend               |               0.8 |       0.79767 |   0.02995 |                  10/10 |
| moons         | logistic | blend               |               0.9 |       0.89789 |   0.06416 |                  10/10 |
| moons         | mlp      | maximum_probability |               0.8 |       0.80700 |   0.01965 |                  10/10 |
| moons         | mlp      | maximum_probability |               0.9 |       0.90278 |   0.03420 |                  10/10 |
| moons         | mlp      | residual            |               0.8 |       0.80600 |   0.01747 |                  10/10 |
| moons         | mlp      | residual            |               0.9 |       0.90456 |   0.03267 |                  10/10 |
| moons         | mlp      | blend               |               0.8 |       0.80656 |   0.01722 |                  10/10 |
| moons         | mlp      | blend               |               0.9 |       0.90367 |   0.03208 |                  10/10 |
| spambase      | logistic | maximum_probability |               0.8 |       0.79636 |   0.03250 |                  10/10 |
| spambase      | logistic | maximum_probability |               0.9 |       0.89652 |   0.04478 |                  10/10 |
| spambase      | logistic | residual            |               0.8 |       0.79968 |   0.03182 |                  10/10 |
| spambase      | logistic | residual            |               0.9 |       0.89668 |   0.04429 |                  10/10 |
| spambase      | logistic | blend               |               0.8 |       0.80032 |   0.03310 |                  10/10 |
| spambase      | logistic | blend               |               0.9 |       0.89620 |   0.04447 |                  10/10 |
| spambase      | mlp      | maximum_probability |               0.8 |       0.79557 |   0.02754 |                  10/10 |
| spambase      | mlp      | maximum_probability |               0.9 |       0.90032 |   0.04020 |                  10/10 |
| spambase      | mlp      | residual            |               0.8 |       0.79763 |   0.02848 |                  10/10 |
| spambase      | mlp      | residual            |               0.9 |       0.90253 |   0.03957 |                  10/10 |
| spambase      | mlp      | blend               |               0.8 |       0.79873 |   0.02858 |                  10/10 |
| spambase      | mlp      | blend               |               0.9 |       0.90095 |   0.03948 |                  10/10 |
| uniform_noise | logistic | maximum_probability |               0.8 |       0.81211 |   0.15544 |                  10/10 |
| uniform_noise | logistic | maximum_probability |               0.9 |       0.90967 |   0.15811 |                  10/10 |
| uniform_noise | logistic | residual            |               0.8 |       0.81067 |   0.15840 |                  10/10 |
| uniform_noise | logistic | residual            |               0.9 |       0.90656 |   0.16076 |                  10/10 |
| uniform_noise | logistic | blend               |               0.8 |       0.79622 |   0.15869 |                  10/10 |
| uniform_noise | logistic | blend               |               0.9 |       0.89011 |   0.16073 |                  10/10 |
| uniform_noise | mlp      | maximum_probability |               0.8 |       0.81333 |   0.15641 |                  10/10 |
| uniform_noise | mlp      | maximum_probability |               0.9 |       0.90900 |   0.15823 |                  10/10 |
| uniform_noise | mlp      | residual            |               0.8 |       0.80622 |   0.16051 |                  10/10 |
| uniform_noise | mlp      | residual            |               0.9 |       0.90589 |   0.16169 |                  10/10 |
| uniform_noise | mlp      | blend               |               0.8 |       0.77322 |   0.16164 |                  10/10 |
| uniform_noise | mlp      | blend               |               0.9 |       0.86533 |   0.16128 |                  10/10 |

## Reference-budget ablation

Each method selects its parameters anew on the same Validation partition at
each nested Reference budget. Classifier, geometry, and Test data remain fixed;
only the amount of Reference evidence changes. Selection is separate across
budgets, not statistically independent.

| Dataset       | Model    | Method      | 25% Reference | 50% Reference | 100% Reference |
| ------------- | -------- | ----------- | ------------: | ------------: | -------------: |
| banknote      | logistic | residual    |       0.00011 |       0.00010 |        0.00011 |
| banknote      | logistic | local_error |       0.00750 |       0.00692 |        0.00424 |
| banknote      | mlp      | residual    |       0.00453 |       0.00229 |        0.00225 |
| banknote      | mlp      | local_error |       0.02672 |       0.01555 |        0.00970 |
| covertype     | logistic | residual    |       0.16518 |       0.15915 |        0.14964 |
| covertype     | logistic | local_error |       0.22140 |       0.20390 |        0.18057 |
| covertype     | mlp      | residual    |       0.12635 |       0.12508 |        0.12137 |
| covertype     | mlp      | local_error |       0.19495 |       0.18309 |        0.16363 |
| digits        | logistic | residual    |       0.00387 |       0.00323 |        0.00566 |
| digits        | logistic | local_error |       0.03163 |       0.03053 |        0.02565 |
| digits        | mlp      | residual    |       0.00905 |       0.00868 |        0.00855 |
| digits        | mlp      | local_error |       0.05089 |       0.04240 |        0.03484 |
| local_noise   | logistic | residual    |       0.05702 |       0.05662 |        0.05503 |
| local_noise   | logistic | local_error |       0.05733 |       0.05666 |        0.05318 |
| local_noise   | mlp      | residual    |       0.05679 |       0.05722 |        0.05482 |
| local_noise   | mlp      | local_error |       0.05972 |       0.05954 |        0.05482 |
| moons         | logistic | residual    |       0.02624 |       0.02482 |        0.02096 |
| moons         | logistic | local_error |       0.02565 |       0.02293 |        0.02085 |
| moons         | mlp      | residual    |       0.01056 |       0.01147 |        0.01177 |
| moons         | mlp      | local_error |       0.01895 |       0.01550 |        0.01267 |
| spambase      | logistic | residual    |       0.02401 |       0.02317 |        0.02466 |
| spambase      | logistic | local_error |       0.04699 |       0.04134 |        0.04004 |
| spambase      | mlp      | residual    |       0.01976 |       0.01883 |        0.02030 |
| spambase      | mlp      | local_error |       0.04749 |       0.04568 |        0.04022 |
| uniform_noise | logistic | residual    |       0.16310 |       0.16203 |        0.16084 |
| uniform_noise | logistic | local_error |       0.16434 |       0.16068 |        0.16090 |
| uniform_noise | mlp      | residual    |       0.16398 |       0.16170 |        0.16287 |
| uniform_noise | mlp      | local_error |       0.16428 |       0.16229 |        0.16392 |
