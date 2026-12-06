.bail on
-- ASOF selects the nearest eligible quote and keeps unmatched trades on the left.
WITH trades(id, sym, ts) AS (VALUES (1, 'A', 10), (2, 'A', 20), (3, 'B', 30)),
quotes(sym, ts, price) AS (VALUES ('A', 5, 100), ('A', 15, 105), ('A', 25, 120)),
actual AS (
  SELECT t.id, q.price
  FROM trades t ASOF LEFT JOIN quotes q ON t.sym = q.sym AND t.ts >= q.ts
),
expected(id, price) AS (VALUES (1, 100), (2, 105), (3, NULL)),
difference AS ((SELECT * FROM actual EXCEPT ALL SELECT * FROM expected)
               UNION ALL
               (SELECT * FROM expected EXCEPT ALL SELECT * FROM actual))
SELECT CASE WHEN count(*) = 0 THEN 'passed: phys.asof-join' ELSE error('ASOF results differ') END AS result
FROM difference;
