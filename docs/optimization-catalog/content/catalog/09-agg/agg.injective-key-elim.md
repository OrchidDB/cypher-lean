---
id: "agg.injective-key-elim"
title: "Injective function removal in `GROUP BY` / `uniq` / `LIMIT BY`"
---

A function `f` is *injective* (one-to-one) if `f(x) = f(y)` implies `x = y`. Queries frequently group or deduplicate on injective wrappers around compact columns—for example, `GROUP BY toString(user_id)`, `GROUP BY hex(id)`, `COUNT(DISTINCT concat('u:', user_id))`, or `GROUP BY tuple(a, b)`. Hashing variable-length strings or tuples instead of raw fixed-width integers bloats aggregation hash tables, wastes CPU on string formatting per input row, and prevents exploiting existing sort order on `user_id`.

Using function injectivity metadata, the optimizer strips injective wrappers from `GROUP BY` keys, `uniq`/`COUNT(DISTINCT ...)` arguments, and `LIMIT BY` keys so grouping and deduplication run on the raw underlying column(s). For `GROUP BY`, the injective function is evaluated only once per surviving output group instead of once per input row.

#### Example

```sql
-- before: formats every input row to String and hashes String keys
SELECT toString(customer_id) AS cid, SUM(amount)
FROM orders
GROUP BY toString(customer_id);

-- after: groups on raw integer customer_id; formats only once per group
SELECT toString(customer_id) AS cid, SUM(amount)
FROM orders
GROUP BY customer_id;
```

#### When it is valid

- The stripped function `f` must be strictly injective over the input column's actual domain and type: e.g., `toString(Int64)` and `hex(UUID)` are injective, whereas `toInt32(Float64)`, `lower(String)`, `abs(Int64)`, and `toDate(DateTime)` are **not** injective because distinct inputs collapse into the same output.
- For multi-argument functions like `concat(a, b)`, injectivity holds only if one argument is constant (e.g., `concat('id:', a)`) or all arguments are fixed-width; `concat('a', 'bc') = concat('ab', 'c')`, so arbitrary multi-column `concat` is not injective.
- `NULL` handling must match: if `f` maps `NULL` to a non-null sentinel that collides with a valid output (e.g., `COALESCE(x, 0)`), it is not injective.
- For `GROUP BY`, `f` must also be deterministic so evaluating `f(x)` after aggregation produces the same value as evaluating it before aggregation.
