(map
  (nodes (list
    (map
      (label "Person")
      (table "people")
      (key (list "tenant" "id"))
      (properties (list (list "name" "display_name") (list "id" "id") (list "tenant" "tenant")))
    )
    (map
      (label "Employee")
      (table "employees")
      (key (list "tenant" "id"))
      (properties (list (list "name" "display_name") (list "id" "id") (list "tenant" "tenant")))
    )
  ))
  (edges (list
    (map
      (relationship "KNOWS")
      (table "links")
      (sourceLabel "Person")
      (targetLabel "Employee")
      (sourceKey (list "tenant" "person_id"))
      (targetKey (list "tenant" "employee_id"))
      (id (list "tenant" "person_id" "employee_id"))
      (properties (list))
    )
  ))
  (tables (list
    (map
      (name "people")
      (columns (list
        (map (name "tenant") (type "int64") (nullable false))
        (map (name "id") (type "int64") (nullable false))
        (map (name "display_name") (type "text") (nullable false))
      ))
    )
    (map
      (name "employees")
      (columns (list
        (map (name "tenant") (type "int64") (nullable false))
        (map (name "id") (type "int64") (nullable false))
        (map (name "display_name") (type "text") (nullable false))
      ))
    )
    (map
      (name "links")
      (columns (list
        (map (name "tenant") (type "int64") (nullable false))
        (map (name "person_id") (type "int64") (nullable false))
        (map (name "employee_id") (type "int64") (nullable true))
      ))
    )
  ))
  (computed (list))
)
