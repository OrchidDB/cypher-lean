
DROP PUBLICATION IF EXISTS bsbm_pub;
DROP TABLE IF EXISTS bsbm_mat_offer_vendor, bsbm_mat_offer_product_vendor, bsbm_mat_review_person, bsbm_mat_product_feature CASCADE;
DROP TABLE IF EXISTS review, offer, productfeatureproduct, producttypeproduct, product, productfeature, producttype, producer, vendor, person CASCADE;

CREATE TABLE producer (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  homepage VARCHAR(100),
  country CHAR(2),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE product (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  producer INTEGER,
  propertynum1 INTEGER,
  propertynum2 INTEGER,
  propertynum3 INTEGER,
  propertynum4 INTEGER,
  propertynum5 INTEGER,
  propertynum6 INTEGER,
  propertytex1 VARCHAR(250),
  propertytex2 VARCHAR(250),
  propertytex3 VARCHAR(250),
  propertytex4 VARCHAR(250),
  propertytex5 VARCHAR(250),
  propertytex6 VARCHAR(250),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE productfeature (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE producttype (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  parent INTEGER,
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE productfeatureproduct (
  product INTEGER NOT NULL,
  productfeature INTEGER NOT NULL,
  PRIMARY KEY (product, productfeature)
);

CREATE TABLE producttypeproduct (
  product INTEGER NOT NULL,
  producttype INTEGER NOT NULL,
  PRIMARY KEY (product, producttype)
);

CREATE TABLE vendor (
  nr INTEGER PRIMARY KEY,
  label VARCHAR(100),
  comment VARCHAR(2000),
  homepage VARCHAR(100),
  country CHAR(2),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE offer (
  nr INTEGER PRIMARY KEY,
  product INTEGER,
  producer INTEGER,
  vendor INTEGER,
  price DOUBLE PRECISION,
  validfrom TIMESTAMP,
  validto TIMESTAMP,
  deliverydays INTEGER,
  offerwebpage VARCHAR(100),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE person (
  nr INTEGER PRIMARY KEY,
  name VARCHAR(30),
  mbox_sha1sum CHAR(40),
  country CHAR(2),
  publisher INTEGER,
  publishdate DATE
);

CREATE TABLE review (
  nr INTEGER PRIMARY KEY,
  product INTEGER,
  producer INTEGER,
  person INTEGER,
  reviewdate TIMESTAMP,
  title VARCHAR(200),
  text TEXT,
  language CHAR(2),
  rating1 INTEGER,
  rating2 INTEGER,
  rating3 INTEGER,
  rating4 INTEGER,
  publisher INTEGER,
  publishdate DATE
);

ALTER TABLE producer REPLICA IDENTITY FULL;
ALTER TABLE product REPLICA IDENTITY FULL;
ALTER TABLE productfeature REPLICA IDENTITY FULL;
ALTER TABLE producttype REPLICA IDENTITY FULL;
ALTER TABLE productfeatureproduct REPLICA IDENTITY FULL;
ALTER TABLE producttypeproduct REPLICA IDENTITY FULL;
ALTER TABLE vendor REPLICA IDENTITY FULL;
ALTER TABLE offer REPLICA IDENTITY FULL;
ALTER TABLE person REPLICA IDENTITY FULL;
ALTER TABLE review REPLICA IDENTITY FULL;

CREATE PUBLICATION bsbm_pub FOR TABLE
  product, productfeature, productfeatureproduct, producttype, producttypeproduct,
  producer, vendor, offer, person, review;
