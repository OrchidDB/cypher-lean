-- === Flink Config ===
SET 'state.backend.type' = 'rocksdb';
SET 'state.backend.incremental' = 'true';
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '1 s';
SET 'table.exec.mini-batch.size' = '5000';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';
-- WARNING: Some sinks contain stateful streamJoin or RetractableTopN operators. Do NOT apply a blanket state.ttl to slowly-changing dimension joins (it silently drops old dimension rows); prefer bounded temporalJoin, upsertAgg, or AppendOnlyTopN, or pass --state-ttl explicitly for ephemeral streams.

-- === Source DDLs ===
CREATE TABLE `product` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  `comment` STRING,
  `producer` BIGINT,
  `propertynum1` BIGINT,
  `propertynum2` BIGINT,
  `propertynum3` BIGINT,
  `propertynum4` BIGINT,
  `propertytex1` STRING,
  `propertytex2` STRING,
  `propertytex3` STRING,
  `propertytex4` STRING,
  `propertytex5` STRING,
  `op_ts_ltz` TIMESTAMP_LTZ(3) METADATA FROM 'op_ts' VIRTUAL,
  `op_ts` AS CAST(`op_ts_ltz` AS TIMESTAMP(3)),
  WATERMARK FOR `op_ts` AS `op_ts` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_100m',
  'schema-name' = 'public',
  'table-name' = 'product',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_product',
  'debezium.database.server.name' = 'bsbm_cdc_product',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled'
);

CREATE TABLE `productfeatureproduct` (
  `product` BIGINT NOT NULL,
  `productfeature` BIGINT NOT NULL,
  `op_ts_ltz` TIMESTAMP_LTZ(3) METADATA FROM 'op_ts' VIRTUAL,
  `op_ts` AS CAST(`op_ts_ltz` AS TIMESTAMP(3)),
  WATERMARK FOR `op_ts` AS `op_ts` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3),
  PRIMARY KEY (`product`, `productfeature`) NOT ENFORCED
) WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_100m',
  'schema-name' = 'public',
  'table-name' = 'productfeatureproduct',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_productfeatureproduct',
  'debezium.database.server.name' = 'bsbm_cdc_productfeatureproduct',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled'
);

CREATE TABLE `producttypeproduct` (
  `product` BIGINT NOT NULL,
  `producttype` BIGINT NOT NULL,
  `op_ts_ltz` TIMESTAMP_LTZ(3) METADATA FROM 'op_ts' VIRTUAL,
  `op_ts` AS CAST(`op_ts_ltz` AS TIMESTAMP(3)),
  WATERMARK FOR `op_ts` AS `op_ts` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3),
  PRIMARY KEY (`product`, `producttype`) NOT ENFORCED
) WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_100m',
  'schema-name' = 'public',
  'table-name' = 'producttypeproduct',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_producttypeproduct',
  'debezium.database.server.name' = 'bsbm_cdc_producttypeproduct',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled'
);

CREATE TABLE `review` (
  `nr` BIGINT NOT NULL,
  `product` BIGINT,
  `producer` BIGINT,
  `person` BIGINT,
  `reviewdate` TIMESTAMP(3),
  `title` STRING,
  `text` STRING,
  `language` STRING,
  `rating1` BIGINT,
  `rating2` BIGINT,
  `rating3` BIGINT,
  `rating4` BIGINT,
  WATERMARK FOR `reviewdate` AS `reviewdate` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_100m',
  'schema-name' = 'public',
  'table-name' = 'review',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_review',
  'debezium.database.server.name' = 'bsbm_cdc_review',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'debezium.skipped.operations' = 'u,d'
);

CREATE TABLE `person` (
  `nr` BIGINT NOT NULL,
  `name` STRING,
  `mbox_sha1sum` STRING,
  `country` STRING,
  `op_ts_ltz` TIMESTAMP_LTZ(3) METADATA FROM 'op_ts' VIRTUAL,
  `op_ts` AS CAST(`op_ts_ltz` AS TIMESTAMP(3)),
  WATERMARK FOR `op_ts` AS `op_ts` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_100m',
  'schema-name' = 'public',
  'table-name' = 'person',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_person',
  'debezium.database.server.name' = 'bsbm_cdc_person',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled'
);

CREATE TABLE `offer` (
  `nr` BIGINT NOT NULL,
  `product` BIGINT,
  `producer` BIGINT,
  `vendor` BIGINT,
  `price` DOUBLE,
  `validfrom` TIMESTAMP(3),
  `validto` TIMESTAMP(6),
  `deliverydays` BIGINT,
  `offerwebpage` STRING,
  WATERMARK FOR `validfrom` AS `validfrom` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_100m',
  'schema-name' = 'public',
  'table-name' = 'offer',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_offer',
  'debezium.database.server.name' = 'bsbm_cdc_offer',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'debezium.skipped.operations' = 'u,d'
);

CREATE TABLE `vendor` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  `comment` STRING,
  `homepage` STRING,
  `country` STRING,
  `op_ts_ltz` TIMESTAMP_LTZ(3) METADATA FROM 'op_ts' VIRTUAL,
  `op_ts` AS CAST(`op_ts_ltz` AS TIMESTAMP(3)),
  WATERMARK FOR `op_ts` AS `op_ts` - INTERVAL '0 00:00:05.000' DAY TO SECOND(3),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_100m',
  'schema-name' = 'public',
  'table-name' = 'vendor',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_vendor',
  'debezium.database.server.name' = 'bsbm_cdc_vendor',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled'
);

-- === Sink DDLs ===
CREATE TABLE `bsbm_mat_0` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  `propertynum1` BIGINT,
  `__arr_productfeatureproduct_productfeature` ARRAY<BIGINT>,
  `__arr_producttypeproduct_producttype` ARRAY<BIGINT>,
  `propertytex1` STRING,
  `propertynum2` BIGINT,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_0',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_1` (
  `nr` BIGINT NOT NULL,
  `__t1_product` BIGINT NOT NULL,
  `__t1_productfeature` BIGINT NOT NULL,
  `label` STRING,
  `comment` STRING,
  `producer` BIGINT,
  `propertytex1` STRING,
  `propertytex2` STRING,
  `propertytex3` STRING,
  `propertynum1` BIGINT,
  `propertynum2` BIGINT,
  `propertytex4` STRING,
  `propertytex5` STRING,
  `propertynum4` BIGINT,
  PRIMARY KEY (`nr`, `__t1_product`, `__t1_productfeature`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_1',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_2` (
  `nr` BIGINT NOT NULL,
  `__t1_product` BIGINT NOT NULL,
  `__t1_producttype` BIGINT NOT NULL,
  `label` STRING,
  `propertynum1` BIGINT,
  `propertynum3` BIGINT,
  `__arr_productfeatureproduct_productfeature` ARRAY<BIGINT>,
  PRIMARY KEY (`nr`, `__t1_product`, `__t1_producttype`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_2',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_3` (
  `__d_0` BIGINT NOT NULL,
  `__d_1` STRING NOT NULL,
  `__dp_0` BIGINT NOT NULL,
  `__rn` BIGINT NOT NULL,
  PRIMARY KEY (`__dp_0`, `__rn`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_3',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_4` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_4',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_5` (
  `nr` BIGINT NOT NULL,
  `reviewdate` TIMESTAMP(6),
  `title` STRING,
  `__t1_nr` BIGINT NOT NULL,
  `__t1_name` STRING,
  `rating1` BIGINT,
  `rating2` BIGINT,
  `product` BIGINT,
  `__t1_mbox_sha1sum` STRING,
  `__t1_country` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_5',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_6` (
  `nr` BIGINT NOT NULL,
  `validfrom` TIMESTAMP(6),
  `price` DOUBLE,
  `__t1_nr` BIGINT NOT NULL,
  `__t1_label` STRING,
  `product` BIGINT,
  `validto` TIMESTAMP(6),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_6',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_7` (
  `nr` BIGINT NOT NULL,
  `reviewdate` TIMESTAMP(6),
  `title` STRING,
  `text` STRING,
  `__t1_nr` BIGINT NOT NULL,
  `__t1_name` STRING,
  `rating1` BIGINT,
  `rating2` BIGINT,
  `rating3` BIGINT,
  `rating4` BIGINT,
  `product` BIGINT NOT NULL,
  `__rn` BIGINT NOT NULL,
  PRIMARY KEY (`product`, `__rn`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_7',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_8` (
  `nr` BIGINT NOT NULL,
  `price` DOUBLE,
  `product` BIGINT,
  `validto` TIMESTAMP(6),
  `__arr_vendor_country` ARRAY<STRING>,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_8',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_9` (
  `nr` BIGINT NOT NULL,
  `validfrom` TIMESTAMP(6),
  `__t1_nr` BIGINT NOT NULL,
  `__t1_label` STRING,
  `__t2_label` STRING,
  `__t2_homepage` STRING,
  `offerwebpage` STRING,
  `price` DOUBLE,
  `deliverydays` BIGINT,
  `validto` TIMESTAMP(6),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_100m',
  'table-name' = 'bsbm_mat_9',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

-- === Shared DAG Views ===
CREATE TEMPORARY VIEW `__v_0` AS
SELECT * FROM `product`;

CREATE TEMPORARY VIEW `__v_2` AS
SELECT * FROM `productfeatureproduct`;

CREATE TEMPORARY VIEW `__v_4` AS
SELECT `product` AS `product`, ARRAY_AGG(`productfeature`) AS `__arr_productfeatureproduct_productfeature` FROM (SELECT * FROM `__v_2` WHERE (`product` IS NOT NULL)) AS `u_in` GROUP BY `product`;

CREATE TEMPORARY VIEW `__v_6` AS
SELECT * FROM `producttypeproduct`;

CREATE TEMPORARY VIEW `__v_25` AS
SELECT * FROM `review`;

CREATE TEMPORARY VIEW `__v_28` AS
SELECT * FROM `offer`;

-- === Statement Set ===
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '1 s';
SET 'table.exec.mini-batch.size' = '5000';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';
SET 'table.exec.source.idle-timeout' = '10 s';
BEGIN STATEMENT SET;
  INSERT INTO `bsbm_mat_0`
  SELECT `nr` AS `nr`, `label` AS `label`, `propertynum1` AS `propertynum1`, `__arr_productfeatureproduct_productfeature` AS `__arr_productfeatureproduct_productfeature`, `__arr_producttypeproduct_producttype` AS `__arr_producttypeproduct_producttype`, `propertytex1` AS `propertytex1`, `propertynum2` AS `propertynum2` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`propertynum1` AS `propertynum1`, `l`.`propertynum2` AS `propertynum2`, `l`.`propertytex1` AS `propertytex1`, `l`.`__arr_productfeatureproduct_productfeature` AS `__arr_productfeatureproduct_productfeature`, `r`.`__arr_producttypeproduct_producttype` AS `__arr_producttypeproduct_producttype` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`propertynum1` AS `propertynum1`, `l`.`propertynum2` AS `propertynum2`, `l`.`propertytex1` AS `propertytex1`, `r`.`__arr_productfeatureproduct_productfeature` AS `__arr_productfeatureproduct_productfeature` FROM (SELECT `nr` AS `nr`, `label` AS `label`, `propertynum1` AS `propertynum1`, `propertynum2` AS `propertynum2`, `propertytex1` AS `propertytex1` FROM `__v_0`) AS `l` LEFT JOIN `__v_4` AS `r` ON (`l`.`nr` = `r`.`product`)) AS `l` LEFT JOIN (SELECT `product` AS `product`, ARRAY_AGG(`producttype`) AS `__arr_producttypeproduct_producttype` FROM (SELECT * FROM `__v_6` WHERE (`product` IS NOT NULL)) AS `u_in` GROUP BY `product`) AS `r` ON (`l`.`nr` = `r`.`product`)) AS `p_in`;
  INSERT INTO `bsbm_mat_1`
  SELECT `nr` AS `nr`, `__t1_product` AS `__t1_product`, `__t1_productfeature` AS `__t1_productfeature`, `label` AS `label`, `comment` AS `comment`, `producer` AS `producer`, `propertytex1` AS `propertytex1`, `propertytex2` AS `propertytex2`, `propertytex3` AS `propertytex3`, `propertynum1` AS `propertynum1`, `propertynum2` AS `propertynum2`, `propertytex4` AS `propertytex4`, `propertytex5` AS `propertytex5`, `propertynum4` AS `propertynum4` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`comment` AS `comment`, `l`.`producer` AS `producer`, `l`.`propertynum1` AS `propertynum1`, `l`.`propertynum2` AS `propertynum2`, `l`.`propertynum4` AS `propertynum4`, `l`.`propertytex1` AS `propertytex1`, `l`.`propertytex2` AS `propertytex2`, `l`.`propertytex3` AS `propertytex3`, `l`.`propertytex4` AS `propertytex4`, `l`.`propertytex5` AS `propertytex5`, `r`.`product` AS `__t1_product`, `r`.`productfeature` AS `__t1_productfeature` FROM (SELECT `nr` AS `nr`, `label` AS `label`, `comment` AS `comment`, `producer` AS `producer`, `propertynum1` AS `propertynum1`, `propertynum2` AS `propertynum2`, `propertynum4` AS `propertynum4`, `propertytex1` AS `propertytex1`, `propertytex2` AS `propertytex2`, `propertytex3` AS `propertytex3`, `propertytex4` AS `propertytex4`, `propertytex5` AS `propertytex5` FROM `__v_0`) AS `l` JOIN `__v_2` AS `r` ON (`l`.`nr` = `r`.`product`)) AS `p_in`;
  INSERT INTO `bsbm_mat_2`
  SELECT `l`.`nr` AS `nr`, `l`.`__t1_product` AS `__t1_product`, `l`.`__t1_producttype` AS `__t1_producttype`, `l`.`label` AS `label`, `l`.`propertynum1` AS `propertynum1`, `l`.`propertynum3` AS `propertynum3`, `r`.`__arr_productfeatureproduct_productfeature` AS `__arr_productfeatureproduct_productfeature` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`propertynum1` AS `propertynum1`, `l`.`propertynum3` AS `propertynum3`, `r`.`product` AS `__t1_product`, `r`.`producttype` AS `__t1_producttype` FROM (SELECT `nr` AS `nr`, `label` AS `label`, `propertynum1` AS `propertynum1`, `propertynum3` AS `propertynum3` FROM `__v_0`) AS `l` JOIN `__v_6` AS `r` ON (`l`.`nr` = `r`.`product`)) AS `l` LEFT JOIN `__v_4` AS `r` ON (`l`.`nr` = `r`.`product`);
  INSERT INTO `bsbm_mat_3`
  SELECT * FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY `__dp_0` ORDER BY `__d_1` ASC, `__d_0` ASC) AS `__rn` FROM (SELECT `nr` AS `__d_0`, `label` AS `__d_1`, `__t1_nr` AS `__dp_0` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`__t2_product` AS `__t2_product`, `l`.`__t2_productfeature` AS `__t2_productfeature`, `l`.`__t3_product` AS `__t3_product`, `l`.`__t3_productfeature` AS `__t3_productfeature`, `r`.`nr` AS `__t1_nr` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`propertynum1` AS `propertynum1`, `l`.`propertynum2` AS `propertynum2`, `l`.`__t2_product` AS `__t2_product`, `l`.`__t2_productfeature` AS `__t2_productfeature`, `r`.`product` AS `__t3_product`, `r`.`productfeature` AS `__t3_productfeature` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`propertynum1` AS `propertynum1`, `l`.`propertynum2` AS `propertynum2`, `r`.`product` AS `__t2_product`, `r`.`productfeature` AS `__t2_productfeature` FROM (SELECT `nr` AS `nr`, `label` AS `label`, `propertynum1` AS `propertynum1`, `propertynum2` AS `propertynum2` FROM `__v_0`) AS `l` JOIN `__v_2` AS `r` ON (`l`.`nr` = `r`.`product`)) AS `l` JOIN `__v_2` AS `r` ON (`r`.`productfeature` = `l`.`__t2_productfeature`)) AS `l` JOIN (SELECT `nr` AS `nr`, `propertynum1` AS `propertynum1`, `propertynum2` AS `propertynum2` FROM `__v_0`) AS `r` ON (`l`.`nr` <> `r`.`nr`) AND (`l`.`propertynum1` < (`r`.`propertynum1` + 120)) AND (`l`.`propertynum1` > (`r`.`propertynum1` - 120)) AND (`l`.`propertynum2` < (`r`.`propertynum2` + 170)) AND (`l`.`propertynum2` > (`r`.`propertynum2` - 170)) AND (`r`.`nr` = `l`.`__t3_product`)) AS `u_in` GROUP BY `nr`, `label`, `__t1_nr`) AS `t_in`) AS `t_rn` WHERE `__rn` <= 5;
  INSERT INTO `bsbm_mat_4`
  SELECT `nr` AS `nr`, `label` AS `label` FROM `__v_0`;
  INSERT INTO `bsbm_mat_5`
  SELECT `nr` AS `nr`, `reviewdate` AS `reviewdate`, `title` AS `title`, `__t1_nr` AS `__t1_nr`, `__t1_name` AS `__t1_name`, `rating1` AS `rating1`, `rating2` AS `rating2`, `product` AS `product`, `__t1_mbox_sha1sum` AS `__t1_mbox_sha1sum`, `__t1_country` AS `__t1_country` FROM (SELECT `p`.`nr` AS `nr`, `p`.`product` AS `product`, `p`.`reviewdate` AS `reviewdate`, `p`.`title` AS `title`, `p`.`rating1` AS `rating1`, `p`.`rating2` AS `rating2`, `b`.`nr` AS `__t1_nr`, `b`.`name` AS `__t1_name`, `b`.`mbox_sha1sum` AS `__t1_mbox_sha1sum`, `b`.`country` AS `__t1_country` FROM `__v_25` AS `p` JOIN `person` FOR SYSTEM_TIME AS OF `p`.`reviewdate` AS `b` ON `p`.`person` = `b`.`nr`) AS `p_in`;
  INSERT INTO `bsbm_mat_6`
  SELECT `nr` AS `nr`, `validfrom` AS `validfrom`, `price` AS `price`, `__t1_nr` AS `__t1_nr`, `__t1_label` AS `__t1_label`, `product` AS `product`, `validto` AS `validto` FROM (SELECT * FROM (SELECT `p`.`nr` AS `nr`, `p`.`product` AS `product`, `p`.`price` AS `price`, `p`.`validfrom` AS `validfrom`, `p`.`validto` AS `validto`, `b`.`nr` AS `__t1_nr`, `b`.`label` AS `__t1_label`, `b`.`country` AS `__t1_country` FROM `__v_28` AS `p` JOIN `vendor` FOR SYSTEM_TIME AS OF `p`.`validfrom` AS `b` ON `p`.`vendor` = `b`.`nr`) AS `f_in` WHERE (`__t1_country` = 'DE')) AS `p_in`;
  INSERT INTO `bsbm_mat_7`
  SELECT * FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY `product` ORDER BY `reviewdate` DESC, `nr` ASC) AS `__rn` FROM (SELECT * FROM (SELECT `nr` AS `nr`, `reviewdate` AS `reviewdate`, `title` AS `title`, `text` AS `text`, `__t1_nr` AS `__t1_nr`, `__t1_name` AS `__t1_name`, `rating1` AS `rating1`, `rating2` AS `rating2`, `rating3` AS `rating3`, `rating4` AS `rating4`, `product` AS `product` FROM (SELECT `p`.`nr` AS `nr`, `p`.`product` AS `product`, `p`.`reviewdate` AS `reviewdate`, `p`.`title` AS `title`, `p`.`text` AS `text`, `p`.`rating1` AS `rating1`, `p`.`rating2` AS `rating2`, `p`.`rating3` AS `rating3`, `p`.`rating4` AS `rating4`, `b`.`nr` AS `__t1_nr`, `b`.`name` AS `__t1_name` FROM (SELECT * FROM `__v_25` WHERE (`language` = 'en')) AS `p` JOIN `person` FOR SYSTEM_TIME AS OF `p`.`reviewdate` AS `b` ON `p`.`person` = `b`.`nr`) AS `p_in`) AS `f_in` WHERE (`product` IS NOT NULL)) AS `t_in`) AS `t_rn` WHERE `__rn` <= 20;
  INSERT INTO `bsbm_mat_8`
  SELECT `l`.`nr` AS `nr`, `l`.`price` AS `price`, `l`.`product` AS `product`, `l`.`validto` AS `validto`, `r`.`__arr_vendor_country` AS `__arr_vendor_country` FROM (SELECT `nr` AS `nr`, `price` AS `price`, `product` AS `product`, `validto` AS `validto`, `vendor` AS `vendor` FROM (SELECT * FROM `__v_28` WHERE (`deliverydays` <= 3)) AS `p_in`) AS `l` LEFT JOIN (SELECT `nr` AS `nr`, ARRAY_AGG(`country`) AS `__arr_vendor_country` FROM (SELECT * FROM (SELECT * FROM `vendor`) AS `f_in` WHERE (`nr` IS NOT NULL)) AS `u_in` GROUP BY `nr`) AS `r` ON (`l`.`vendor` = `r`.`nr`);
  INSERT INTO `bsbm_mat_9`
  SELECT `nr` AS `nr`, `validfrom` AS `validfrom`, `__t1_nr` AS `__t1_nr`, `__t1_label` AS `__t1_label`, `__t2_label` AS `__t2_label`, `__t2_homepage` AS `__t2_homepage`, `offerwebpage` AS `offerwebpage`, `price` AS `price`, `deliverydays` AS `deliverydays`, `validto` AS `validto` FROM (SELECT `p`.`nr` AS `nr`, `p`.`price` AS `price`, `p`.`validfrom` AS `validfrom`, `p`.`validto` AS `validto`, `p`.`deliverydays` AS `deliverydays`, `p`.`offerwebpage` AS `offerwebpage`, `p`.`__t1_nr` AS `__t1_nr`, `p`.`__t1_label` AS `__t1_label`, `b`.`label` AS `__t2_label`, `b`.`homepage` AS `__t2_homepage` FROM (SELECT `p`.`nr` AS `nr`, `p`.`vendor` AS `vendor`, `p`.`price` AS `price`, `p`.`validfrom` AS `validfrom`, `p`.`validto` AS `validto`, `p`.`deliverydays` AS `deliverydays`, `p`.`offerwebpage` AS `offerwebpage`, `b`.`nr` AS `__t1_nr`, `b`.`label` AS `__t1_label` FROM `__v_28` AS `p` JOIN `product` FOR SYSTEM_TIME AS OF `p`.`validfrom` AS `b` ON `p`.`product` = `b`.`nr`) AS `p` JOIN `vendor` FOR SYSTEM_TIME AS OF `p`.`validfrom` AS `b` ON `p`.`vendor` = `b`.`nr`) AS `p_in`;
END;
