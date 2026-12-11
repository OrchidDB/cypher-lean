-- Auto-generated BSBM Explore Flink 2.2.1 -> PostgreSQL streaming pipeline
-- Queries compiled by `cypher-lean --unified cypher flink`
SET 'pipeline.name' = 'bsbm-explore-materialize';
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '500 ms';
SET 'table.exec.mini-batch.size' = '5000';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';
SET 'table.exec.source.idle-timeout' = '5 s';

CREATE TABLE `offer` (
  `nr` BIGINT NOT NULL,
  `product` BIGINT,
  `producer` BIGINT,
  `vendor` BIGINT,
  `price` DOUBLE,
  `validfrom` TIMESTAMP(6),
  `validto` TIMESTAMP(6),
  `deliverydays` BIGINT,
  `offerwebpage` STRING,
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
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'changelog-mode' = 'all'
);

CREATE TABLE `vendor` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  `homepage` STRING,
  `country` STRING,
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
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'changelog-mode' = 'all'
);

CREATE TABLE `product` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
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
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'changelog-mode' = 'all'
);

CREATE TABLE `review` (
  `nr` BIGINT NOT NULL,
  `product` BIGINT,
  `person` BIGINT,
  `reviewdate` TIMESTAMP(6),
  `title` STRING,
  `language` STRING,
  `rating1` BIGINT,
  `rating2` BIGINT,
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
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'changelog-mode' = 'all'
);

CREATE TABLE `person` (
  `nr` BIGINT NOT NULL,
  `name` STRING,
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
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'changelog-mode' = 'all'
);

CREATE TABLE `productfeatureproduct` (
  `product` BIGINT NOT NULL,
  `productfeature` BIGINT NOT NULL,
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
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'changelog-mode' = 'all'
);

CREATE TABLE `productfeature` (
  `nr` BIGINT NOT NULL,
  `label` STRING,
  PRIMARY KEY (`nr`) NOT ENFORCED
) WITH (
  'connector' = 'postgres-cdc',
  'hostname' = 'postgres',
  'port' = '5432',
  'username' = 'postgres',
  'password' = 'postgres',
  'database-name' = 'bsbm_flink',
  'schema-name' = 'public',
  'table-name' = 'productfeature',
  'decoding.plugin.name' = 'pgoutput',
  'slot.name' = 'bsbm_cdc_productfeature',
  'debezium.database.server.name' = 'bsbm_cdc_productfeature',
  'debezium.publication.name' = 'bsbm_pub',
  'debezium.publication.autocreate.mode' = 'disabled',
  'changelog-mode' = 'all'
);


CREATE TABLE `bsbm_mat_offer_vendor` (
  `nr` BIGINT NOT NULL,
  `__t1_nr` BIGINT NOT NULL,
  `product` BIGINT,
  `price` DOUBLE,
  `validto` TIMESTAMP(6),
  `__t1_label` STRING,
  PRIMARY KEY (`nr`, `__t1_nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_offer_vendor',
  'username' = 'postgres',
  'password' = 'postgres',
  'sink.buffer-flush.max-rows' = '500',
  'sink.buffer-flush.interval' = '1s'
);

CREATE TABLE `bsbm_mat_offer_product_vendor` (
  `nr` BIGINT NOT NULL,
  `__t0_nr` BIGINT NOT NULL,
  `__t2_nr` BIGINT NOT NULL,
  `__t0_label` STRING,
  `__t2_label` STRING,
  `__t2_homepage` STRING,
  `offerwebpage` STRING,
  `price` DOUBLE,
  `deliverydays` BIGINT,
  `validto` TIMESTAMP(6),
  PRIMARY KEY (`nr`, `__t0_nr`, `__t2_nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_offer_product_vendor',
  'username' = 'postgres',
  'password' = 'postgres',
  'sink.buffer-flush.max-rows' = '500',
  'sink.buffer-flush.interval' = '1s'
);

CREATE TABLE `bsbm_mat_review_person` (
  `nr` BIGINT NOT NULL,
  `__t1_nr` BIGINT NOT NULL,
  `product` BIGINT,
  `title` STRING,
  `reviewdate` TIMESTAMP(6),
  `__t1_name` STRING,
  `rating1` BIGINT,
  `rating2` BIGINT,
  PRIMARY KEY (`nr`, `__t1_nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_review_person',
  'username' = 'postgres',
  'password' = 'postgres',
  'sink.buffer-flush.max-rows' = '500',
  'sink.buffer-flush.interval' = '1s'
);

CREATE TABLE `bsbm_mat_product_feature` (
  `nr` BIGINT NOT NULL,
  `__t1_product` BIGINT NOT NULL,
  `__t1_productfeature` BIGINT NOT NULL,
  `__t2_nr` BIGINT NOT NULL,
  `label` STRING,
  `__t2_label` STRING,
  PRIMARY KEY (`nr`, `__t1_product`, `__t1_productfeature`, `__t2_nr`) NOT ENFORCED
) WITH (
  'connector' = 'jdbc',
  'url' = 'jdbc:postgresql://postgres:5432/bsbm_flink',
  'table-name' = 'bsbm_mat_product_feature',
  'username' = 'postgres',
  'password' = 'postgres',
  'sink.buffer-flush.max-rows' = '500',
  'sink.buffer-flush.interval' = '1s'
);


BEGIN STATEMENT SET;
  INSERT INTO `bsbm_mat_offer_vendor`
  SELECT `nr` AS `nr`, `__t1_nr` AS `__t1_nr`, `product` AS `product`, `price` AS `price`, `validto` AS `validto`, `__t1_label` AS `__t1_label` FROM (SELECT `l`.`nr` AS `nr`, `l`.`product` AS `product`, `l`.`price` AS `price`, `l`.`validto` AS `validto`, `r`.`nr` AS `__t1_nr`, `r`.`label` AS `__t1_label` FROM (SELECT * FROM (SELECT * FROM `offer`) AS `f_in` WHERE (`deliverydays` <= 3)) AS `l` JOIN (SELECT * FROM `vendor`) AS `r` ON (`r`.`country` = 'US') AND (`l`.`vendor` = `r`.`nr`)) AS `p_in`;

  INSERT INTO `bsbm_mat_offer_product_vendor`
  SELECT `nr` AS `nr`, `__t1_nr` AS `__t1_nr`, `__t2_nr` AS `__t2_nr`, `label` AS `label`, `__t2_label` AS `__t2_label`, `__t2_homepage` AS `__t2_homepage`, `__t1_offerwebpage` AS `__t1_offerwebpage`, `__t1_price` AS `__t1_price`, `__t1_deliverydays` AS `__t1_deliverydays`, `__t1_validto` AS `__t1_validto` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`__t1_nr` AS `__t1_nr`, `l`.`__t1_price` AS `__t1_price`, `l`.`__t1_validto` AS `__t1_validto`, `l`.`__t1_deliverydays` AS `__t1_deliverydays`, `l`.`__t1_offerwebpage` AS `__t1_offerwebpage`, `r`.`nr` AS `__t2_nr`, `r`.`label` AS `__t2_label`, `r`.`homepage` AS `__t2_homepage` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `r`.`nr` AS `__t1_nr`, `r`.`vendor` AS `__t1_vendor`, `r`.`price` AS `__t1_price`, `r`.`validto` AS `__t1_validto`, `r`.`deliverydays` AS `__t1_deliverydays`, `r`.`offerwebpage` AS `__t1_offerwebpage` FROM (SELECT * FROM `product`) AS `l` JOIN (SELECT * FROM `offer`) AS `r` ON (`l`.`nr` = `r`.`product`)) AS `l` JOIN (SELECT * FROM `vendor`) AS `r` ON (`l`.`__t1_vendor` = `r`.`nr`)) AS `p_in`;

  INSERT INTO `bsbm_mat_review_person`
  SELECT `nr` AS `nr`, `__t1_nr` AS `__t1_nr`, `product` AS `product`, `title` AS `title`, `reviewdate` AS `reviewdate`, `__t1_name` AS `__t1_name`, `rating1` AS `rating1`, `rating2` AS `rating2` FROM (SELECT `l`.`nr` AS `nr`, `l`.`product` AS `product`, `l`.`reviewdate` AS `reviewdate`, `l`.`title` AS `title`, `l`.`rating1` AS `rating1`, `l`.`rating2` AS `rating2`, `r`.`nr` AS `__t1_nr`, `r`.`name` AS `__t1_name` FROM (SELECT * FROM (SELECT * FROM `review`) AS `f_in` WHERE (`language` = 'en')) AS `l` JOIN (SELECT * FROM `person`) AS `r` ON (`l`.`person` = `r`.`nr`)) AS `p_in`;

  INSERT INTO `bsbm_mat_product_feature`
  SELECT `nr` AS `nr`, `__t1_product` AS `__t1_product`, `__t1_productfeature` AS `__t1_productfeature`, `__t2_nr` AS `__t2_nr`, `label` AS `label`, `__t2_label` AS `__t2_label` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `l`.`__t1_product` AS `__t1_product`, `l`.`__t1_productfeature` AS `__t1_productfeature`, `r`.`nr` AS `__t2_nr`, `r`.`label` AS `__t2_label` FROM (SELECT `l`.`nr` AS `nr`, `l`.`label` AS `label`, `r`.`product` AS `__t1_product`, `r`.`productfeature` AS `__t1_productfeature` FROM (SELECT * FROM `product`) AS `l` JOIN (SELECT * FROM `productfeatureproduct`) AS `r` ON (`l`.`nr` = `r`.`product`)) AS `l` JOIN (SELECT * FROM `productfeature`) AS `r` ON (`l`.`__t1_productfeature` = `r`.`nr`)) AS `p_in`;
END;
