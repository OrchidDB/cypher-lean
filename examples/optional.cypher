MATCH (p:Person)
OPTIONAL MATCH (p)-[:KNOWS]->(e:Employee)
RETURN p.name AS person, e.name AS employee
