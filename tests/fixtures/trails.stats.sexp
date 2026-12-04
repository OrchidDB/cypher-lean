(map
  (tables (list
    (map (name "people") (rows 1000)
      (columns (list
        (map (name "tenant") (distinct 1) (nulls 0) (frequent (list (list 1 1000))))
        (map (name "id") (distinct 1000) (histogram (list 1 250 500 750 1000))))))
    (map (name "follows") (rows 50000)
      (columns (list
        (map (name "src") (distinct 50))
        (map (name "dst") (distinct 1000) (nulls 0)))))))
  (relationships (list
    (map (relationship "FOLLOWS") (edges 50000) (sources 50) (targets 1000)))))
