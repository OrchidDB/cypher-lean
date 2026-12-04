(map
  (nodes (list
    (map
      (label "Event")
      (table "events")
      (key (list "id"))
      (properties (list (list "id" "id") (list "at" "at")))
    )
  ))
  (edges (list))
  (tables (list
    (map
      (name "events")
      (columns (list
        (map (name "id") (type "int64") (nullable false))
        (map (name "at") (type "timestamp") (nullable true))
      ))
    )
  ))
  (computed (list))
)
