open Extracted

type polarity = CNF.polarity =
| Coq_pos
| Coq_neg

type 'v literal = 'v CNF.literal

type 'v clause = 'v CNF.clause

type 'v cnf = 'v CNF.cnf

type 'v assignment = 'v CNF.assignment

