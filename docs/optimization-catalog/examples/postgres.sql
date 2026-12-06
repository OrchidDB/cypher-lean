\set ON_ERROR_STOP on
BEGIN;

CREATE TEMP TABLE catalog_customer (id integer PRIMARY KEY, region text);
CREATE TEMP TABLE catalog_order (
  id integer PRIMARY KEY, customer_id integer NOT NULL REFERENCES catalog_customer, amount integer
);
INSERT INTO catalog_customer VALUES (1, 'east'), (2, 'east'), (3, 'west'), (4, NULL);
INSERT INTO catalog_order VALUES (1, 1, 11), (2, 1, 4), (3, 2, NULL), (4, 3, 7);
CREATE TEMP TABLE catalog_edges (src integer, dst integer, id integer PRIMARY KEY);
INSERT INTO catalog_edges VALUES (1,2,1),(1,2,2),(2,1,3),(2,3,4),(1,4,5),(4,4,6);

-- Test both directions as bags, including NULL grouping keys and parallel edges.
CREATE FUNCTION pg_temp.same_rows(text, text, text) RETURNS void LANGUAGE plpgsql AS $$
DECLARE different boolean;
BEGIN
  EXECUTE format('SELECT EXISTS (((%1$s) EXCEPT ALL (%2$s)) UNION ALL ((%2$s) EXCEPT ALL (%1$s)))', $2, $3)
    INTO different;
  IF different THEN RAISE EXCEPTION 'Different results for %', $1; END IF;
  RAISE NOTICE 'passed: %', $1;
END
$$;

SELECT pg_temp.same_rows('join.elim-fk',
  'SELECT o.id, c.id AS customer_id FROM catalog_order o JOIN catalog_customer c ON c.id=o.customer_id',
  'SELECT id, customer_id FROM catalog_order');

SELECT pg_temp.same_rows('join.elim-outer-unique',
  'SELECT c.id FROM catalog_customer c LEFT JOIN catalog_order o ON o.id=c.id',
  'SELECT id FROM catalog_customer');

SELECT pg_temp.same_rows('join.elim-self',
  'SELECT a.id,b.region FROM catalog_customer a JOIN catalog_customer b ON a.id=b.id',
  'SELECT id,region FROM catalog_customer');

SELECT pg_temp.same_rows('agg.eager',
  'SELECT c.region, sum(o.amount)::bigint FROM catalog_order o JOIN catalog_customer c ON c.id=o.customer_id GROUP BY c.region',
  'SELECT c.region, sum(a.total)::bigint FROM (SELECT customer_id,sum(amount) AS total FROM catalog_order GROUP BY customer_id) a JOIN catalog_customer c ON c.id=a.customer_id GROUP BY c.region');

SELECT pg_temp.same_rows('rec.reach',
  $$WITH RECURSIVE p(node, edges) AS (
    SELECT dst, ARRAY[id] FROM catalog_edges WHERE src=1
    UNION ALL
    SELECT e.dst, p.edges || e.id FROM p JOIN catalog_edges e ON e.src=p.node
    WHERE e.id <> ALL(p.edges)
  ) SELECT DISTINCT node FROM p$$,
  $$WITH RECURSIVE r(node) AS (
    SELECT dst FROM catalog_edges WHERE src=1
    UNION
    SELECT e.dst FROM r JOIN catalog_edges e ON e.src=r.node
  ) SELECT node FROM r$$);

SELECT pg_temp.same_rows('rec.direction',
  $$WITH RECURSIVE f(src, node) AS (
    SELECT src, dst FROM catalog_edges
    UNION SELECT f.src, e.dst FROM f JOIN catalog_edges e ON e.src=f.node
  ) SELECT src FROM f WHERE node=3$$,
  $$WITH RECURSIVE r(node) AS (
    SELECT src FROM catalog_edges WHERE dst=3
    UNION SELECT e.src FROM r JOIN catalog_edges e ON e.dst=r.node
  ) SELECT node FROM r$$);

DO $$
DECLARE plan json;
BEGIN
  EXECUTE 'EXPLAIN (FORMAT JSON) SELECT c.id FROM catalog_customer c LEFT JOIN catalog_order o ON o.id=c.id'
    INTO plan;
  IF plan::text LIKE '%catalog_order%' THEN
    RAISE EXCEPTION 'Expected unused unique LEFT JOIN removal';
  END IF;
  RAISE NOTICE 'passed: join.elim-outer-unique EXPLAIN';
END
$$;

ROLLBACK;
