SET 'state.backend.type' = 'rocksdb';

SET 'state.backend.incremental' = 'true';

SET 'table.exec.mini-batch.enabled' = 'true';

SET 'table.exec.mini-batch.allow-latency' = '1 s';

SET 'table.exec.mini-batch.size' = '5000';

SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';

-- WARNING: Some sinks contain stateful streamJoin or RetractableTopN operators. Do NOT apply a blanket state.ttl to slowly-changing dimension joins (it silently drops old dimension rows); prefer bounded temporalJoin, upsertAgg, or AppendOnlyTopN, or pass --state-ttl explicitly for ephemeral streams.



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
  'database-name' = 'bsbm_flink',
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
  'database-name' = 'bsbm_flink',
  'schema-name' = 'public',
  'table-name' = 'vendor',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_vendor',
  'debezium.database.server.name' = 'bsbm_cdc_vendor',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled'
);

CREATE TABLE `product` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  `comment` STRING,
  `producer` BIGINT,
  `propertynum1` BIGINT,
  `propertynum2` BIGINT,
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
  'database-name' = 'bsbm_flink',
  'schema-name' = 'public',
  'table-name' = 'product',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_product',
  'debezium.database.server.name' = 'bsbm_cdc_product',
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
  'database-name' = 'bsbm_flink',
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
  'database-name' = 'bsbm_flink',
  'schema-name' = 'public',
  'table-name' = 'person',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_person',
  'debezium.database.server.name' = 'bsbm_cdc_person',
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
  'database-name' = 'bsbm_flink',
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
  'database-name' = 'bsbm_flink',
  'schema-name' = 'public',
  'table-name' = 'producttypeproduct',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_producttypeproduct',
  'debezium.database.server.name' = 'bsbm_cdc_producttypeproduct',
  'changelog-mode' = 'all',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled'
);



CREATE TEMPORARY VIEW `__v_0` AS
SELECT * FROM `offer`;

CREATE TEMPORARY VIEW `__v_18` AS
SELECT * FROM `productfeatureproduct`;



CREATE TABLE `bsbm_mat_0` (
  `nr` BIGINT NOT NULL,
  `price` DOUBLE,
  `validto` TIMESTAMP(6),
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_0',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_1` (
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
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_1',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_2` (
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
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_2',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_3` (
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
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_3',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_4` (
  `nr` BIGINT NOT NULL,
  `validfrom` TIMESTAMP(6),
  `product` BIGINT,
  `__t1_country` STRING,
  `price` DOUBLE,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_4',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);

CREATE TABLE `bsbm_mat_5` (
  `__g_0` BIGINT NOT NULL,
  `__g_1` BIGINT NOT NULL,
  `__cnt_2` BIGINT NOT NULL,
  PRIMARY KEY (`__g_0`, `__g_1`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_5',
  'sink.buffer-flush.max-rows' = '5000',
  'sink.buffer-flush.interval' = '1s',
  'password' = 'postgres',
  'username' = 'postgres'
);



SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '1 s';
SET 'table.exec.mini-batch.size' = '5000';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';
SET 'table.exec.source.idle-timeout' = '10 s';
BEGIN STATEMENT SET;
  INSERT INTO `bsbm_mat_0`
  SELECT `l`.`nr` AS `nr`, `l`.`price` AS `price`, `l`.`validto` AS `validto` FROM (SELECT `nr` AS `nr`, `price` AS `price`, `validto` AS `validto`, `vendor` AS `vendor` FROM (SELECT * FROM `__v_0` WHERE ((`product` = 100) AND (`deliverydays` <= 3))) AS `p_in`) AS `l` JOIN (SELECT `nr` AS `nr`, COUNT(*) AS `__ex_cnt` FROM (SELECT * FROM (SELECT * FROM `vendor`) AS `f_in` WHERE ((`country` = 'US') AND (`nr` IS NOT NULL))) AS `u_in` GROUP BY `nr`) AS `r` ON (`l`.`vendor` = `r`.`nr`);
  INSERT INTO `bsbm_mat_1`
  SELECT `nr` AS `nr`, `validfrom` AS `validfrom`, `__t1_nr` AS `__t1_nr`, `__t1_label` AS `__t1_label`, `__t2_label` AS `__t2_label`, `__t2_homepage` AS `__t2_homepage`, `offerwebpage` AS `offerwebpage`, `price` AS `price`, `deliverydays` AS `deliverydays`, `validto` AS `validto` FROM (SELECT `p`.`nr` AS `nr`, `p`.`price` AS `price`, `p`.`validfrom` AS `validfrom`, `p`.`validto` AS `validto`, `p`.`deliverydays` AS `deliverydays`, `p`.`offerwebpage` AS `offerwebpage`, `p`.`__t1_nr` AS `__t1_nr`, `p`.`__t1_label` AS `__t1_label`, `b`.`label` AS `__t2_label`, `b`.`homepage` AS `__t2_homepage` FROM (SELECT `p`.`nr` AS `nr`, `p`.`vendor` AS `vendor`, `p`.`price` AS `price`, `p`.`validfrom` AS `validfrom`, `p`.`validto` AS `validto`, `p`.`deliverydays` AS `deliverydays`, `p`.`offerwebpage` AS `offerwebpage`, `b`.`nr` AS `__t1_nr`, `b`.`label` AS `__t1_label` FROM (SELECT * FROM `__v_0` WHERE (`nr` = 1000)) AS `p` JOIN `product` FOR SYSTEM_TIME AS OF `p`.`validfrom` AS `b` ON `p`.`product` = `b`.`nr`) AS `p` JOIN `vendor` FOR SYSTEM_TIME AS OF `p`.`validfrom` AS `b` ON `p`.`vendor` = `b`.`nr`) AS `p_in`;
  INSERT INTO `bsbm_mat_2`
  SELECT `nr` AS `nr`, `reviewdate` AS `reviewdate`, `title` AS `title`, `text` AS `text`, `__t1_nr` AS `__t1_nr`, `__t1_name` AS `__t1_name`, `rating1` AS `rating1`, `rating2` AS `rating2`, `rating3` AS `rating3`, `rating4` AS `rating4` FROM (SELECT `p`.`nr` AS `nr`, `p`.`reviewdate` AS `reviewdate`, `p`.`title` AS `title`, `p`.`text` AS `text`, `p`.`rating1` AS `rating1`, `p`.`rating2` AS `rating2`, `p`.`rating3` AS `rating3`, `p`.`rating4` AS `rating4`, `b`.`nr` AS `__t1_nr`, `b`.`name` AS `__t1_name` FROM (SELECT * FROM (SELECT * FROM `review`) AS `f_in` WHERE ((`product` = 100) AND (`language` = 'en'))) AS `p` JOIN `person` FOR SYSTEM_TIME AS OF `p`.`reviewdate` AS `b` ON `p`.`person` = `b`.`nr`) AS `p_in`;
  INSERT INTO `bsbm_mat_3`
  SELECT `nr` AS `nr`, `__t1_product` AS `__t1_product`, `__t1_productfeature` AS `__t1_productfeature`, `label` AS `label`, `comment` AS `comment`, `producer` AS `producer`, `propertytex1` AS `propertytex1`, `propertytex2` AS `propertytex2`, `propertytex3` AS `propertytex3`, `propertynum1` AS `propertynum1`, `propertynum2` AS `propertynum2`, `propertytex4` AS `propertytex4`, `propertytex5` AS `propertytex5`, `propertynum4` AS `propertynum4` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`comment` AS `comment`, `l`.`producer` AS `producer`, `l`.`propertynum1` AS `propertynum1`, `l`.`propertynum2` AS `propertynum2`, `l`.`propertynum4` AS `propertynum4`, `l`.`propertytex1` AS `propertytex1`, `l`.`propertytex2` AS `propertytex2`, `l`.`propertytex3` AS `propertytex3`, `l`.`propertytex4` AS `propertytex4`, `l`.`propertytex5` AS `propertytex5`, `r`.`product` AS `__t1_product`, `r`.`productfeature` AS `__t1_productfeature` FROM (SELECT `nr` AS `nr`, `label` AS `label`, `comment` AS `comment`, `producer` AS `producer`, `propertynum1` AS `propertynum1`, `propertynum2` AS `propertynum2`, `propertynum4` AS `propertynum4`, `propertytex1` AS `propertytex1`, `propertytex2` AS `propertytex2`, `propertytex3` AS `propertytex3`, `propertytex4` AS `propertytex4`, `propertytex5` AS `propertytex5` FROM (SELECT * FROM (SELECT * FROM `product`) AS `f_in` WHERE (`nr` = 100)) AS `p_in`) AS `l` JOIN (SELECT * FROM `__v_18` WHERE (`product` = 100)) AS `r` ON (`l`.`nr` = `r`.`product`)) AS `p_in`;
  INSERT INTO `bsbm_mat_4`
  SELECT `nr` AS `nr`, `validfrom` AS `validfrom`, `product` AS `product`, `__t1_country` AS `__t1_country`, `price` AS `price` FROM (SELECT `p`.`nr` AS `nr`, `p`.`product` AS `product`, `p`.`price` AS `price`, `p`.`validfrom` AS `validfrom`, `b`.`country` AS `__t1_country` FROM (SELECT * FROM `__v_0` WHERE (`deliverydays` <= 3)) AS `p` JOIN `vendor` FOR SYSTEM_TIME AS OF `p`.`validfrom` AS `b` ON `p`.`vendor` = `b`.`nr`) AS `p_in`;
  INSERT INTO `bsbm_mat_5`
  SELECT `producttype` AS `__g_0`, `__t1_productfeature` AS `__g_1`, COUNT(*) AS `__cnt_2` FROM (SELECT `l`.`product` AS `product`, `l`.`producttype` AS `producttype`, `r`.`product` AS `__t1_product`, `r`.`productfeature` AS `__t1_productfeature` FROM (SELECT * FROM `producttypeproduct`) AS `l` JOIN `__v_18` AS `r` ON (`l`.`product` = `r`.`product`)) AS `u_in` GROUP BY `producttype`, `__t1_productfeature`;
END;
