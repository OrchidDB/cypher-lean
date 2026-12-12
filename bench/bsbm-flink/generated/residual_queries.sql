-- q10_offer_vendor
SELECT DISTINCT t0_0.nr AS nr,
  t0_0.price AS price
FROM
  bsbm_mat_0 AS t0_0
WHERE (t0_0.validto > CAST('2008-06-20 00:00:00' AS timestamp))
ORDER BY 2 ASC
LIMIT 10;

-- q12_offer_product_vendor
SELECT t0_0.__t1_nr AS productnr,
  t0_0.__t1_label AS productlabel,
  t0_0.__t2_label AS vendorname,
  t0_0.__t2_homepage AS vendorhomepage,
  t0_0.offerwebpage AS offerurl,
  t0_0.price AS price,
  t0_0.deliverydays AS deliverydays,
  t0_0.validto AS validto
FROM
  bsbm_mat_1 AS t0_0;

-- q8_review_person
SELECT t0_0.title AS title,
  t0_0.text AS text,
  t0_0.reviewdate AS reviewdate,
  t0_0.__t1_nr AS nr,
  t0_0.__t1_name AS name,
  t0_0.rating1 AS rating1,
  t0_0.rating2 AS rating2,
  t0_0.rating3 AS rating3,
  t0_0.rating4 AS rating4
FROM
  bsbm_mat_2 AS t0_0
ORDER BY 3 DESC
LIMIT 20;

-- q2_product_producer_feature
SELECT t0_0.label AS label,
  t0_0.comment AS comment,
  t0_0.producer AS producer,
  t0_0.__t1_productfeature AS productfeature,
  t0_0.propertytex1 AS propertytex1,
  t0_0.propertytex2 AS propertytex2,
  t0_0.propertytex3 AS propertytex3,
  t0_0.propertynum1 AS propertynum1,
  t0_0.propertynum2 AS propertynum2,
  t0_0.propertytex4 AS propertytex4,
  t0_0.propertytex5 AS propertytex5,
  t0_0.propertynum4 AS propertynum4
FROM
  bsbm_mat_3 AS t0_0;

-- mv_offer_vendor_agg
SELECT t0_0.product AS product,
  t0_0.__t1_country AS country,
  count(*) AS offer_cnt,
  min(t0_0.price) AS min_price
FROM
  bsbm_mat_4 AS t0_0
GROUP BY t0_0.product, t0_0.__t1_country;

-- mv_review_person_agg
SELECT t0_0.product AS product,
  t0_0.language AS language,
  count(*) AS review_cnt,
  sum(t0_0.rating1) AS sum_rating1
FROM
  review AS t0_0
GROUP BY t0_0.product, t0_0.language;

-- mv_product_type_feature_count
SELECT t0_0.__g_0 AS producttype,
  t0_0.__g_1 AS productfeature,
  t0_0.__cnt_2 AS prod_cnt
FROM
  bsbm_mat_5 AS t0_0;
