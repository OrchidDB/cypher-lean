# Flink 2.2.1 (matches production) + the connectors the generated plan uses:
#   postgres-cdc sources (Flink CDC 3.7.0), JDBC/PostgreSQL sinks
FROM flink:2.2.1-scala_2.12-java17
USER root
ARG MVN=https://repo1.maven.org/maven2
RUN set -eux; cd /opt/flink/lib; \
    wget -q $MVN/org/apache/flink/flink-sql-connector-postgres-cdc/3.7.0-2.2/flink-sql-connector-postgres-cdc-3.7.0-2.2.jar; \
    wget -q $MVN/org/apache/flink/flink-connector-jdbc-core/4.1.0-2.2/flink-connector-jdbc-core-4.1.0-2.2.jar; \
    wget -q $MVN/org/apache/flink/flink-connector-jdbc-postgres/4.1.0-2.2/flink-connector-jdbc-postgres-4.1.0-2.2.jar; \
    wget -q $MVN/org/postgresql/postgresql/42.7.4/postgresql-42.7.4.jar; \
    # flink-connector-jdbc 4.x resolves lineage via OpenLineage at plan time
    wget -q $MVN/io/openlineage/openlineage-java/1.32.0/openlineage-java-1.32.0.jar; \
    wget -q $MVN/io/openlineage/openlineage-sql-java/1.32.0/openlineage-sql-java-1.32.0.jar
RUN mkdir -p /tmp/flink-checkpoints && chown flink:flink /tmp/flink-checkpoints
USER flink
