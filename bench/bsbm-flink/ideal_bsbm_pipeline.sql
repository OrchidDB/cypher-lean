-- Ideal Hand-Written Apache Flink 2.2.1 Streaming Pipeline for ALL 10 Joined BSBM Explore Queries
-- (Q1, Q2, Q3, Q4, Q5, Q7, Q8, Q9, Q10, Q12; Q11 is a direct PK lookup on `offer`).
--
-- Key architectural choices vs. naive per-query materialization:
--   1. Single-slot Kafka Debezium-JSON ingestion (1 Postgres replication slot, no ChangelogNormalize).
--   2. Shared intermediate views (`v_offer_vendor`, `v_prod_feat`) eliminate duplicate RocksDB joins.
--   3. `bsbm_mat_offer_vendor` & `bsbm_mat_review_person` are UNFILTERED (serve Q7+Q10 and Q7+Q8+Q9).
--   4. Q1/Q3/Q4 materialize `product_type` (1.42M rows) + per-product `ARRAY_AGG(productfeature)`
--      instead of a 27.6M-row `product x type x feature` cross-product!
--   5. Q2 aggregates feature labels into `ARRAY_AGG` per `product.nr` (285K rows instead of 5.5M rows
--      duplicating 2KB `product.comment` ~19x).
--   6. Q5 uses shared `v_prod_feat` + ref-counted `GROUP BY` dedup + partitioned `Top-5` per `src_nr`
--      (`285K x 5 = 1.42M` rows instead of tens of millions of un-deduplicated pairs).

SET 'pipeline.name' = 'bsbm-explore-ideal-10q';
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '500 ms';
SET 'table.exec.mini-batch.size' = '5000';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';

-- ==================== Sources (datagen for EXPLAIN validation; swap to kafka debezium-json in prod) ====================
CREATE TABLE `product` (
  `nr` BIGINT NOT NULL, `label` STRING, `comment` STRING, `producer` BIGINT,
  `propertynum1` BIGINT, `propertynum2` BIGINT, `propertynum3` BIGINT, `propertynum4` BIGINT,
  `propertytex1` STRING, `propertytex2` STRING, `propertytex3` STRING, `propertytex4` STRING, `propertytex5` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');

CREATE TABLE `producer` (
  `nr` BIGINT NOT NULL, `label` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');

CREATE TABLE `producttypeproduct` (
  `product` BIGINT NOT NULL, `producttype` BIGINT NOT NULL,
  PRIMARY KEY (`product`, `producttype`) NOT ENFORCED
) WITH ('connector' = 'datagen');

CREATE TABLE `productfeatureproduct` (
  `product` BIGINT NOT NULL, `productfeature` BIGINT NOT NULL,
  PRIMARY KEY (`product`, `productfeature`) NOT ENFORCED
) WITH ('connector' = 'datagen');

CREATE TABLE `productfeature` (
  `nr` BIGINT NOT NULL, `label` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');

CREATE TABLE `offer` (
  `nr` BIGINT NOT NULL, `product` BIGINT, `vendor` BIGINT,
  `price` DOUBLE, `validto` TIMESTAMP(6), `deliverydays` BIGINT, `offerwebpage` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');

CREATE TABLE `vendor` (
  `nr` BIGINT NOT NULL, `label` STRING, `homepage` STRING, `country` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');

CREATE TABLE `review` (
  `nr` BIGINT NOT NULL, `product` BIGINT, `person` BIGINT,
  `reviewdate` TIMESTAMP(6), `title` STRING, `text` STRING, `language` STRING,
  `rating1` BIGINT, `rating2` BIGINT, `rating3` BIGINT, `rating4` BIGINT,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');

CREATE TABLE `person` (
  `nr` BIGINT NOT NULL, `name` STRING, `mbox_sha1sum` STRING, `country` STRING,
  `publisher` BIGINT, `publishdate` DATE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'datagen');

-- ==================== Shared Intermediate Views (DAG CSE) ====================
-- Shared by Q7, Q10, and Q12 (1 join operator instead of 3!)
CREATE TEMPORARY VIEW `v_offer_vendor` AS
SELECT
  o.`nr`, o.`product`, o.`price`, o.`deliverydays`, o.`validto`, o.`offerwebpage`,
  v.`nr` AS `vendor_nr`, v.`label` AS `vendor_label`, v.`homepage` AS `vendor_homepage`, v.`country`
FROM `offer` AS o
JOIN `vendor` AS v ON o.`vendor` = v.`nr`;

-- Shared by Q1/Q3/Q4 and Q2 (aggregates features once per product!)
CREATE TEMPORARY VIEW `v_prod_features_agg` AS
SELECT
  pfp.`product` AS `product_nr`,
  ARRAY_AGG(pfp.`productfeature`) AS `feature_ids`,
  ARRAY_AGG(pf.`label`) AS `feature_labels`
FROM `productfeatureproduct` AS pfp
JOIN `productfeature` AS pf ON pfp.`productfeature` = pf.`nr`
GROUP BY pfp.`product`;

-- Narrow projection of product x productfeatureproduct for Q5 self-join
CREATE TEMPORARY VIEW `v_prod_feat_narrow` AS
SELECT p.`nr`, p.`label`, p.`propertynum1`, p.`propertynum2`, pfp.`productfeature`
FROM (SELECT `nr`, `label`, `propertynum1`, `propertynum2` FROM `product`) AS p
JOIN `productfeatureproduct` AS pfp ON p.`nr` = pfp.`product`;

-- ==================== 6 Materialized Sinks Covering ALL 10 Joined BSBM Queries ====================
-- Sink 1: Serves Q1, Q3, Q4 (1.42M rows instead of 27.6M-row type x feature cross-product!)
CREATE TABLE `bsbm_mat_product_search` (
  `nr` BIGINT NOT NULL, `producttype` BIGINT NOT NULL, `label` STRING,
  `propertynum1` BIGINT, `propertynum2` BIGINT, `propertynum3` BIGINT, `propertytex1` STRING,
  `feature_ids` ARRAY<BIGINT>,
  PRIMARY KEY (`nr`, `producttype`) NOT ENFORCED
) WITH ('connector' = 'blackhole');

-- Sink 2: Serves Q2 (24% of mix; 285K rows, no 19x duplication of 2KB comment!)
CREATE TABLE `bsbm_mat_product_detail` (
  `nr` BIGINT NOT NULL, `label` STRING, `comment` STRING, `producer_label` STRING,
  `feature_labels` ARRAY<STRING>,
  `propertytex1` STRING, `propertytex2` STRING, `propertytex3` STRING,
  `propertynum1` BIGINT, `propertynum2` BIGINT,
  `propertytex4` STRING, `propertytex5` STRING, `propertynum4` BIGINT,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'blackhole');

-- Sink 3: Serves Q5 (8% of mix; ref-counted DISTINCT + partitioned Top-5 = 1.42M rows!)
CREATE TABLE `bsbm_mat_similar_products` (
  `src_nr` BIGINT NOT NULL, `sim_nr` BIGINT NOT NULL, `sim_label` STRING, `__rn` BIGINT NOT NULL,
  PRIMARY KEY (`src_nr`, `__rn`) NOT ENFORCED
) WITH ('connector' = 'blackhole');

-- Sink 4: Serves Q7 (16%) & Q10 (8%) — unfiltered, minimal PK `nr`
CREATE TABLE `bsbm_mat_offer_vendor` (
  `nr` BIGINT NOT NULL, `product` BIGINT, `price` DOUBLE, `deliverydays` BIGINT,
  `validto` TIMESTAMP(6), `vendor_nr` BIGINT, `vendor_label` STRING, `country` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'blackhole');

-- Sink 5: Serves Q12 (4%) — reuses `v_offer_vendor`, minimal PK `nr`
CREATE TABLE `bsbm_mat_offer_product_vendor` (
  `nr` BIGINT NOT NULL, `product_nr` BIGINT, `product_label` STRING,
  `vendor_label` STRING, `vendor_homepage` STRING, `offerwebpage` STRING,
  `price` DOUBLE, `deliverydays` BIGINT, `validto` TIMESTAMP(6),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'blackhole');

-- Sink 6: Serves Q7 (16%), Q8 (8%), & Q9 (16%) — unfiltered, minimal PK `nr`
CREATE TABLE `bsbm_mat_review_person` (
  `nr` BIGINT NOT NULL, `product` BIGINT, `language` STRING, `title` STRING, `text` STRING,
  `reviewdate` TIMESTAMP(6), `person_nr` BIGINT, `person_name` STRING,
  `person_mbox` STRING, `person_country` STRING, `person_publisher` BIGINT, `person_publishdate` DATE,
  `rating1` BIGINT, `rating2` BIGINT, `rating3` BIGINT, `rating4` BIGINT,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH ('connector' = 'blackhole');

EXPLAIN STATEMENT SET
BEGIN
  -- 1. Q1, Q3, Q4: product x producttype + feature_ids ARRAY
  INSERT INTO `bsbm_mat_product_search`
  SELECT p.`nr`, ptp.`producttype`, p.`label`, p.`propertynum1`, p.`propertynum2`, p.`propertynum3`, p.`propertytex1`, f.`feature_ids`
  FROM (SELECT `nr`, `label`, `propertynum1`, `propertynum2`, `propertynum3`, `propertytex1` FROM `product`) AS p
  JOIN `producttypeproduct` AS ptp ON p.`nr` = ptp.`product`
  LEFT JOIN `v_prod_features_agg` AS f ON p.`nr` = f.`product_nr`;

  -- 2. Q2: product x producer + feature_labels ARRAY (1 row per product)
  INSERT INTO `bsbm_mat_product_detail`
  SELECT p.`nr`, p.`label`, p.`comment`, pr.`label`, f.`feature_labels`,
         p.`propertytex1`, p.`propertytex2`, p.`propertytex3`,
         p.`propertynum1`, p.`propertynum2`, p.`propertytex4`, p.`propertytex5`, p.`propertynum4`
  FROM `product` AS p
  JOIN `producer` AS pr ON p.`producer` = pr.`nr`
  LEFT JOIN `v_prod_features_agg` AS f ON p.`nr` = f.`product_nr`;

  -- 3. Q5: Ref-counted DISTINCT similar products + partitioned Top-5 per src_nr
  INSERT INTO `bsbm_mat_similar_products`
  SELECT `src_nr`, `sim_nr`, `sim_label`, `__rn`
  FROM (
    SELECT `src_nr`, `sim_nr`, `sim_label`,
           ROW_NUMBER() OVER (PARTITION BY `src_nr` ORDER BY `sim_label` ASC, `sim_nr` ASC) AS `__rn`
    FROM (
      SELECT a.`nr` AS `src_nr`, b.`nr` AS `sim_nr`, b.`label` AS `sim_label`
      FROM `v_prod_feat_narrow` AS a
      JOIN `v_prod_feat_narrow` AS b
        ON a.`productfeature` = b.`productfeature`
       AND a.`nr` <> b.`nr`
       AND b.`propertynum1` > a.`propertynum1` - 120 AND b.`propertynum1` < a.`propertynum1` + 120
       AND b.`propertynum2` > a.`propertynum2` - 170 AND b.`propertynum2` < a.`propertynum2` + 170
      GROUP BY a.`nr`, b.`nr`, b.`label`
    ) AS `sim_dedup`
  ) AS `sim_top5`
  WHERE `__rn` <= 5;

  -- 4. Q7 & Q10: unfiltered offer x vendor
  INSERT INTO `bsbm_mat_offer_vendor`
  SELECT `nr`, `product`, `price`, `deliverydays`, `validto`, `vendor_nr`, `vendor_label`, `country`
  FROM `v_offer_vendor`;

  -- 5. Q12: reuses v_offer_vendor x narrow product
  INSERT INTO `bsbm_mat_offer_product_vendor`
  SELECT ov.`nr`, p.`nr`, p.`label`, ov.`vendor_label`, ov.`vendor_homepage`, ov.`offerwebpage`,
         ov.`price`, ov.`deliverydays`, ov.`validto`
  FROM `v_offer_vendor` AS ov
  JOIN (SELECT `nr`, `label` FROM `product`) AS p ON ov.`product` = p.`nr`;

  -- 6. Q7, Q8, Q9: unfiltered review x person
  INSERT INTO `bsbm_mat_review_person`
  SELECT r.`nr`, r.`product`, r.`language`, r.`title`, r.`text`, r.`reviewdate`,
         p.`nr`, p.`name`, p.`mbox_sha1sum`, p.`country`, p.`publisher`, p.`publishdate`,
         r.`rating1`, r.`rating2`, r.`rating3`, r.`rating4`
  FROM `review` AS r
  JOIN `person` AS p ON r.`person` = p.`nr`;
END;
