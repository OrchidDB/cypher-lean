(map
  (tables (list
    (map (name "people") (rows 1000))
    (map (name "follows") (rows 500)
      (columns (list
        (map (name "src") (distinct 1000) (nulls 0) (frequent (list (list 1 450)))))))))
  (relationships (list
    (map (relationship "FOLLOWS") (edges 500) (sources 1000) (targets 1000)))))
