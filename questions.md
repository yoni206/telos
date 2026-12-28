# Questions

1. About the `Script` examples that I created in
   [`Telos/Frontend/ScriptExamples.lean`](https://github.com/yoni206/telos/blob/00165d6/Telos/Frontend/ScriptExamples.lean#L12):
   why is the
   [`cast`](https://github.com/ajreynol/telos/blob/353d9e0f508301204a9ed15b5f1d796949940ef1/Telos/Frontend/Script.lean#L78)
   field of `Assertion` needed? Why isn't the cast applied inline at
   each operator that needs it? In most cases `cast = node`, no?

2. Using
   [`Preprocess.inputNode`](https://github.com/ajreynol/telos/blob/353d9e0f508301204a9ed15b5f1d796949940ef1/Telos/Preprocess/Pipeline.lean#L42)
   in
   [`Script.satisfiability`](https://github.com/ajreynol/telos/blob/353d9e0f508301204a9ed15b5f1d796949940ef1/verification/TelosProofs/Solver/Correct.lean#L35-L36)
   seems not very elegant. Can't it be called from
   [`eo_satisfiability`](https://github.com/cvc5/logos/blob/0f9411822731b9e258bee7462826597af6ec798d/Cpc/Spec.lean#L27-L28)
   itself? That would make the definition of satisfiability cleaner.

3. Why is the Logos type of built-in SMT-LIB symbols (`Int`, `and`, `plus`,
   ...) called
   [`UserOp`](https://github.com/cvc5/logos/blob/0f9411822731b9e258bee7462826597af6ec798d/Cpc/LogosTerm.lean#L25)
   and not, say, `SmtLibOp`?

4. Runtime proof checking is limited to a few components of cvc5, for the
   [correctness theorem](https://github.com/ajreynol/telos/blob/353d9e0f508301204a9ed15b5f1d796949940ef1/verification/TelosFull/Main.lean#L178-L180)
   to hold, right? Then, why does the correctness theorem itself go through
   eo/ethos/logos
   ([`toEo`](https://github.com/ajreynol/telos/blob/353d9e0f508301204a9ed15b5f1d796949940ef1/Telos/Core/Node/ToEo.lean#L467),
   [`eo_satisfiability`](https://github.com/cvc5/logos/blob/0f9411822731b9e258bee7462826597af6ec798d/Cpc/Spec.lean#L27-L28)),
   and is not formalized for the (simpler) `Node`/`Script` data structures,
   that nicely correspond to SMT-LIB? If we do that, we can translate to logos
   only where needed in the proof, and never see eunoia terms in the theorem.
   Right?
