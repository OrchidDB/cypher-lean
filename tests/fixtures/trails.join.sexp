(map
  (tables (list
    (map (name "people") (rows 1000000))
    (map (name "follows") (rows 20000000) (columns (list (map (name "src") (distinct 1000000)) (map (name "dst") (distinct 1000000)))))
    (map (name "jobs") (rows 1000000) (columns (list (map (name "person_id") (distinct 1000000)) (map (name "company_id") (distinct 1000)))))
    (map (name "companies") (rows 1000) (columns (list (map (name "name") (distinct 1000)) (map (name "id") (distinct 1000)))))))
  (relationships (list (map (relationship "FOLLOWS") (edges 20000000) (sources 1000000) (targets 1000000)))))
