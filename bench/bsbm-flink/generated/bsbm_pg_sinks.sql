
CREATE TABLE IF NOT EXISTS "bsbm_mat_offer_vendor" (
  "nr" BIGINT NOT NULL,
  "__t1_nr" BIGINT NOT NULL,
  "product" BIGINT,
  "price" DOUBLE PRECISION,
  "validto" TIMESTAMP,
  "__t1_label" TEXT COLLATE "C",
  PRIMARY KEY ("nr", "__t1_nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_offer_vendor_product_price"
  ON "bsbm_mat_offer_vendor" ("product", "price");

CREATE TABLE IF NOT EXISTS "bsbm_mat_offer_product_vendor" (
  "nr" BIGINT NOT NULL,
  "__t0_nr" BIGINT NOT NULL,
  "__t2_nr" BIGINT NOT NULL,
  "__t0_label" TEXT COLLATE "C",
  "__t2_label" TEXT COLLATE "C",
  "__t2_homepage" TEXT COLLATE "C",
  "offerwebpage" TEXT COLLATE "C",
  "price" DOUBLE PRECISION,
  "deliverydays" BIGINT,
  "validto" TIMESTAMP,
  PRIMARY KEY ("nr", "__t0_nr", "__t2_nr")
);

CREATE TABLE IF NOT EXISTS "bsbm_mat_review_person" (
  "nr" BIGINT NOT NULL,
  "__t1_nr" BIGINT NOT NULL,
  "product" BIGINT,
  "title" TEXT COLLATE "C",
  "reviewdate" TIMESTAMP,
  "__t1_name" TEXT COLLATE "C",
  "rating1" BIGINT,
  "rating2" BIGINT,
  PRIMARY KEY ("nr", "__t1_nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_review_person_product_date"
  ON "bsbm_mat_review_person" ("product", "reviewdate" DESC);

CREATE TABLE IF NOT EXISTS "bsbm_mat_product_feature" (
  "nr" BIGINT NOT NULL,
  "__t1_product" BIGINT NOT NULL,
  "__t1_productfeature" BIGINT NOT NULL,
  "__t2_nr" BIGINT NOT NULL,
  "label" TEXT COLLATE "C",
  "__t2_label" TEXT COLLATE "C",
  PRIMARY KEY ("nr", "__t1_product", "__t1_productfeature", "__t2_nr")
);
CREATE INDEX IF NOT EXISTS "idx_bsbm_mat_product_feature_feat"
  ON "bsbm_mat_product_feature" ("__t1_productfeature", "nr");
