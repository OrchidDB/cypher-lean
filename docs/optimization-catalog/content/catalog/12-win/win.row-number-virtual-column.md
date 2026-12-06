---
id: "win.row-number-virtual-column"
title: "ROW_NUMBER() OVER () -> virtual row_number column"
---

Replace an unpartitioned unordered ROW_NUMBER window by the scan's virtual row_number column.

#### Example

```text
ROW_NUMBER() OVER () without partition/order dependencies → read numbering from the virtual column where supported
```
