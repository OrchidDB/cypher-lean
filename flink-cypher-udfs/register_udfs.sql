-- Optional openCypher conformance UDFs for Apache Flink 2.x
-- Build separately with: `cd flink-cypher-udfs && mvn package`
-- Then load the JAR in Flink SQL Client or place it in `/opt/flink/lib/`:

-- ADD JAR '/opt/flink/usrlib/flink-cypher-udfs-0.1.0.jar';

CREATE TEMPORARY SYSTEM FUNCTION IF NOT EXISTS cypher_subscript
  AS 'com.orchiddb.flink.cypher.CypherSubscript';

CREATE TEMPORARY SYSTEM FUNCTION IF NOT EXISTS cypher_slice
  AS 'com.orchiddb.flink.cypher.CypherSlice';

CREATE TEMPORARY SYSTEM FUNCTION IF NOT EXISTS cypher_range
  AS 'com.orchiddb.flink.cypher.CypherRange';

CREATE TEMPORARY SYSTEM FUNCTION IF NOT EXISTS cypher_in
  AS 'com.orchiddb.flink.cypher.CypherIn';

CREATE TEMPORARY SYSTEM FUNCTION IF NOT EXISTS cypher_round
  AS 'com.orchiddb.flink.cypher.CypherRound';

CREATE TEMPORARY SYSTEM FUNCTION IF NOT EXISTS cypher_haversin
  AS 'com.orchiddb.flink.cypher.CypherHaversin';
