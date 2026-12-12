CREATE TABLE "bsbm_mat_0" (
  "nr" BIGINT NOT NULL,
  "price" DOUBLE PRECISION,
  "validto" TIMESTAMP,
  PRIMARY KEY ("nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_0_validto" ON "bsbm_mat_0" ("validto");

CREATE TABLE "bsbm_mat_1" (
  "nr" BIGINT NOT NULL,
  "validfrom" TIMESTAMP,
  "__t1_nr" BIGINT NOT NULL,
  "__t1_label" TEXT COLLATE "C",
  "__t2_label" TEXT COLLATE "C",
  "__t2_homepage" TEXT COLLATE "C",
  "offerwebpage" TEXT COLLATE "C",
  "price" DOUBLE PRECISION,
  "deliverydays" BIGINT,
  "validto" TIMESTAMP,
  PRIMARY KEY ("nr")
);

CREATE TABLE "bsbm_mat_2" (
  "nr" BIGINT NOT NULL,
  "reviewdate" TIMESTAMP,
  "title" TEXT COLLATE "C",
  "text" TEXT COLLATE "C",
  "__t1_nr" BIGINT NOT NULL,
  "__t1_name" TEXT COLLATE "C",
  "rating1" BIGINT,
  "rating2" BIGINT,
  "rating3" BIGINT,
  "rating4" BIGINT,
  PRIMARY KEY ("nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_2_reviewdate" ON "bsbm_mat_2" ("reviewdate");

CREATE TABLE "bsbm_mat_3" (
  "nr" BIGINT NOT NULL,
  "__t1_product" BIGINT NOT NULL,
  "__t1_productfeature" BIGINT NOT NULL,
  "label" TEXT COLLATE "C",
  "comment" TEXT COLLATE "C",
  "producer" BIGINT,
  "propertytex1" TEXT COLLATE "C",
  "propertytex2" TEXT COLLATE "C",
  "propertytex3" TEXT COLLATE "C",
  "propertynum1" BIGINT,
  "propertynum2" BIGINT,
  "propertytex4" TEXT COLLATE "C",
  "propertytex5" TEXT COLLATE "C",
  "propertynum4" BIGINT,
  PRIMARY KEY ("nr", "__t1_product", "__t1_productfeature")
);

CREATE TABLE "bsbm_mat_4" (
  "nr" BIGINT NOT NULL,
  "validfrom" TIMESTAMP,
  "product" BIGINT,
  "__t1_country" TEXT COLLATE "C",
  "price" DOUBLE PRECISION,
  PRIMARY KEY ("nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_4_product___t1_country" ON "bsbm_mat_4" ("product", "__t1_country");

CREATE TABLE "bsbm_mat_5" (
  "__g_0" BIGINT NOT NULL,
  "__g_1" BIGINT NOT NULL,
  "__cnt_2" BIGINT NOT NULL,
  PRIMARY KEY ("__g_0", "__g_1")
);
