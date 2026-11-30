# Selection or retraining at the same accepted count

Each policy accepts 216/270 Digits or 2,268/2,836 MAGIC samples. The comparison charges each arm for the listed history labels and 32 Validation labels. Only the fixed selector can spend the remaining budget on Deployment labels. Baseline, Selected and both refit columns count accepted errors before audit. Final counts the fixed policy's accepted errors after audit.

| Dataset | Split | Budget | History | Selected rule       | Baseline | Selected | History refit | Full refit | Final | Audit labels |
| ------- | ----: | -----: | ------: | ------------------- | -------: | -------: | ------------: | ---------: | ----: | -----------: |
| digits  |  9100 |    128 |      24 | maximum_probability |        1 |        1 |             1 |          2 |     1 |            0 |
| digits  |  9100 |    128 |      48 | maximum_probability |        1 |        1 |             1 |          2 |     1 |            0 |
| digits  |  9100 |    128 |      72 | maximum_probability |        1 |        1 |             3 |          3 |     1 |            0 |
| digits  |  9100 |    256 |      56 | maximum_probability |        1 |        1 |             1 |          2 |     1 |            0 |
| digits  |  9100 |    256 |     112 | maximum_probability |        1 |        1 |             2 |          3 |     1 |            0 |
| digits  |  9100 |    256 |     168 | maximum_probability |        1 |        1 |             2 |          2 |     1 |            0 |
| digits  |  9200 |    256 |     112 | maximum_probability |        0 |        0 |             1 |          1 |     0 |            0 |
| digits  |  9210 |    256 |     112 | maximum_probability |        2 |        2 |             2 |          2 |     2 |            0 |
| digits  |  9220 |    256 |     112 | maximum_probability |        0 |        0 |             0 |          0 |     0 |            0 |
| digits  |  9230 |    256 |     112 | maximum_probability |        0 |        0 |             0 |          0 |     0 |            0 |
| digits  |  9240 |    256 |     112 | maximum_probability |        0 |        0 |             2 |          2 |     0 |            0 |
| magic   |  9100 |    128 |      24 | maximum_probability |      329 |      329 |           329 |        329 |   329 |            0 |
| magic   |  9100 |    128 |      48 | maximum_probability |      329 |      329 |           328 |        329 |   329 |            0 |
| magic   |  9100 |    128 |      72 | maximum_probability |      329 |      329 |           327 |        328 |   329 |            0 |
| magic   |  9100 |    256 |      56 | maximum_probability |      329 |      329 |           329 |        329 |   329 |            0 |
| magic   |  9100 |    256 |     112 | maximum_probability |      329 |      329 |           328 |        329 |   329 |            0 |
| magic   |  9100 |    256 |     168 | maximum_probability |      329 |      329 |           329 |        328 |   329 |            0 |
| magic   |  9200 |    256 |     112 | blend               |      347 |      341 |           349 |        349 |   347 |           64 |
| magic   |  9210 |    256 |     112 | maximum_probability |      376 |      376 |           376 |        376 |   376 |            0 |
| magic   |  9220 |    256 |     112 | maximum_probability |      309 |      309 |           308 |        308 |   309 |            0 |
| magic   |  9230 |    256 |     112 | maximum_probability |      355 |      355 |           354 |        354 |   355 |            0 |
| magic   |  9240 |    256 |     112 | maximum_probability |      332 |      332 |           332 |        332 |   332 |            0 |
