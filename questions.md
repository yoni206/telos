# Questions

1. About the `Script` examples in `Telos/Frontend/Script.lean`: why is the
   `cast` field of `Assertion` needed? Why isn't the cast applied inline at
   each operator that needs it? In most cases `cast = node`, no?

2. Using `Preprocess.inputNode` in `Script.satisfiability`
   (`verification/TelosProofs/Solver/Correct.lean`) seems not very elegant.
   Can't it be called from `eo_satisfiability` itself? That would make the
   definition of satisfiability cleaner.

3. Why is it called `UserOp` (in Logos, `Cpc/LogosTerm.lean`) and not, say,
   `SmtLibOp`?
