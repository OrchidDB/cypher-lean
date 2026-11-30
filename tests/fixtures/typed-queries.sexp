(map
  (nodes (list
    (map
      (label "Entry")
      (table "entries")
      (key (list "id"))
      (properties (list
        (list "id" "id")
        (list "title" "title")
        (list "enabled" "enabled")
        (list "price" "price")
        (list "day" "day")
        (list "seenAt" "seen_at")
      ))
    )
    (map
      (label "Category")
      (table "categories")
      (key (list "id"))
      (properties (list (list "id" "id")))
    )
  ))
  (edges (list
    (map
      (relationship "PARENT")
      (table "categories")
      (sourceLabel "Category")
      (targetLabel "Category")
      (sourceKey (list "id"))
      (targetKey (list "parent_id"))
      (id (list "id"))
      (properties (list))
    )
    (map
      (relationship "CLASSIFIED_AS")
      (table "entries")
      (sourceLabel "Entry")
      (targetLabel "Category")
      (sourceKey (list "id"))
      (targetKey (list "category_id"))
      (id (list "id"))
      (properties (list))
    )
  ))
  (tables (list
    (map
      (name "entries")
      (columns (list
        (map (name "id") (type "int64") (nullable false))
        (map (name "category_id") (type "int64") (nullable true))
        (map (name "title") (type "text") (nullable true))
        (map (name "enabled") (type "boolean") (nullable true))
        (map (name "price") (type "decimal12_2") (nullable true))
        (map (name "day") (type "date") (nullable true))
        (map (name "seen_at") (type "timestamp") (nullable true))
      ))
    )
    (map
      (name "categories")
      (columns (list
        (map (name "id") (type "int64") (nullable false))
        (map (name "parent_id") (type "int64") (nullable true))
      ))
    )
  ))
  (computed (list))
)
