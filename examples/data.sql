CREATE TABLE people (tenant BIGINT, id BIGINT, display_name VARCHAR, PRIMARY KEY(tenant, id));
CREATE TABLE employees (tenant BIGINT, id BIGINT, display_name VARCHAR, PRIMARY KEY(tenant, id));
CREATE TABLE links (tenant BIGINT, person_id BIGINT, employee_id BIGINT);

INSERT INTO people VALUES (1, 1, 'Ada'), (1, 2, 'Grace'), (2, 1, 'Edsger'), (2, 2, 'Barbara');
INSERT INTO employees VALUES (1, 1, 'Katherine'), (2, 1, 'Mary');
INSERT INTO links VALUES (1, 1, 1), (1, 1, 1), (1, 1, 999), (1, 2, NULL), (2, 1, 1), (2, 2, 999);
