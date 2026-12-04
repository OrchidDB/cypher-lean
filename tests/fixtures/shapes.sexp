(map
  (nodes (list
    (map
      (label "Person")
      (table "people")
      (key (list "tenant" "id"))
      (properties (list (list "tenant" "tenant") (list "id" "id") (list "name" "display_name")))
    )
    (map
      (label "Company")
      (table "companies")
      (key (list "id"))
      (properties (list (list "id" "id") (list "name" "name")))
    )
  ))
  (edges (list
    (map
      (relationship "FOLLOWS")
      (table "follows")
      (sourceLabel "Person")
      (targetLabel "Person")
      (sourceKey (list "tenant" "src"))
      (targetKey (list "tenant" "dst"))
      (id (list "id"))
      (properties (list))
      (acyclic true)
    )
    (map
      (relationship "MENTORS")
      (table "mentors")
      (sourceLabel "Person")
      (targetLabel "Person")
      (sourceKey (list "tenant" "mentor"))
      (targetKey (list "tenant" "mentee"))
      (id (list "id"))
      (properties (list))
      (unchained true)
    )
    (map
      (relationship "WORKS_AT")
      (table "jobs")
      (sourceLabel "Person")
      (targetLabel "Company")
      (sourceKey (list "tenant" "person_id"))
      (targetKey (list "company_id"))
      (id (list "id"))
      (properties (list))
    )
  ))
  (tables (list
    (map
      (name "people")
      (columns (list
        (map (name "tenant") (type "int64") (nullable false))
        (map (name "id") (type "int64") (nullable false))
        (map (name "display_name") (type "text") (nullable true))
      ))
    )
    (map
      (name "companies")
      (columns (list
        (map (name "id") (type "int64") (nullable false))
        (map (name "name") (type "text") (nullable false))
      ))
    )
    (map
      (name "follows")
      (columns (list
        (map (name "id") (type "int64") (nullable false))
        (map (name "tenant") (type "int64") (nullable false))
        (map (name "src") (type "int64") (nullable false))
        (map (name "dst") (type "int64") (nullable true))
      ))
    )
    (map
      (name "mentors")
      (columns (list
        (map (name "id") (type "int64") (nullable false))
        (map (name "tenant") (type "int64") (nullable false))
        (map (name "mentor") (type "int64") (nullable false))
        (map (name "mentee") (type "int64") (nullable false))
      ))
    )
    (map
      (name "jobs")
      (columns (list
        (map (name "id") (type "int64") (nullable false))
        (map (name "tenant") (type "int64") (nullable false))
        (map (name "person_id") (type "int64") (nullable false))
        (map (name "company_id") (type "int64") (nullable false))
      ))
    )
  ))
  (computed (list))
)
