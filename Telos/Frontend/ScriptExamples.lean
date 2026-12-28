import Telos.Frontend.PostAsserts
import Telos.Core.Node.ToEo

/-!
# Two concrete scripts, followed through the definition of `Script.satisfiability`

`Script.satisfiability sc b` is
`∃ as, inputAssertions sc = .ok as ∧ eo_satisfiability (Preprocess.inputNode as).toEo b`.
For each script below we spell out the three intermediate values:

1. `as`, the result of `inputAssertions`;
2. `Preprocess.inputNode as`;
3. `(Preprocess.inputNode as).toEo`.

Every `example … := by native_decide` is checked by Lean (by evaluation) when
this file is built.
-/

namespace Telos.Frontend.ScriptExamples

open Eo

deriving instance DecidableEq for Except

/-! ## An unsatisfiable script

`(declare-const x Int) (assert (= (+ x x) 1)) (check-sat)` -/

def unsatScript : Script :=
  { decls := ["(declare-const x Int)"]
    names := {}
    queries := []
    logic := some "QF_LIA"
    declared := [("x", .var "x" .integer)]
    assertions :=
      [{ source := "(= (+ x x) 1)"
         node := .ok (.app (.kind .EQUAL)
           #[.app (.kind .ADD) #[.var "x" .integer, .var "x" .integer], .const (.integer 1)])
         cast := .ok (.app (.kind .EQUAL)
           #[.app (.kind .ADD) #[.var "x" .integer, .var "x" .integer], .const (.integer 1)])
         lets := #[] }]
    commands := [.checkSat] }

/-- Step 1: the list `as` of assertions. -/
def unsatAs : List Node :=
  [.app (.kind .EQUAL)
    #[.app (.kind .ADD) #[.var "x" .integer, .var "x" .integer], .const (.integer 1)]]

example : inputAssertions unsatScript = .ok unsatAs := by native_decide

/-- Step 2: one node, `(and (= (+ x x) 1) true true)`. -/
def unsatInput : Node :=
  .app (.kind .AND)
    #[.app (.kind .EQUAL)
        #[.app (.kind .ADD) #[.var "x" .integer, .var "x" .integer], .const (.integer 1)],
      .const (.boolean true),
      .const (.boolean true)]

example : Preprocess.inputNode unsatAs = unsatInput := by native_decide

/-- The Logos term of the variable `x : Int`. -/
def xEo : Term := Term.UConst (constId "x") (Term.UOp UserOp.Int)

/-- Step 3: the Logos (Eunoia) term. Operators are curried and n-ary ones are
right-nested with their unit: `(+ x x)` becomes `(+ x (+ x 0))`. -/
def unsatEo : Term :=
  .Apply
    (.Apply (.UOp UserOp.and)
      (.Apply
        (.Apply (.UOp UserOp.eq)
          (.Apply (.Apply (.UOp UserOp.plus) xEo)
            (.Apply (.Apply (.UOp UserOp.plus) xEo) (.Numeral 0))))
        (.Numeral 1)))
    (.Apply (.Apply (.UOp UserOp.and) (.Boolean true))
      (.Apply (.Apply (.UOp UserOp.and) (.Boolean true)) (.Boolean true)))

example : unsatInput.toEo = unsatEo := by native_decide

/-! ## A satisfiable script

`(declare-const x Int) (declare-const y Int)`
`(assert (= (+ x y) 3)) (assert (> x y)) (check-sat)` -/

def satScript : Script :=
  { decls := ["(declare-const x Int)", "(declare-const y Int)"]
    names := {}
    queries := []
    logic := some "QF_LIA"
    declared := [("x", .var "x" .integer), ("y", .var "y" .integer)]
    assertions :=
      [{ source := "(= (+ x y) 3)"
         node := .ok (.app (.kind .EQUAL)
           #[.app (.kind .ADD) #[.var "x" .integer, .var "y" .integer], .const (.integer 3)])
         cast := .ok (.app (.kind .EQUAL)
           #[.app (.kind .ADD) #[.var "x" .integer, .var "y" .integer], .const (.integer 3)])
         lets := #[] },
       { source := "(> x y)"
         node := .ok (.app (.kind .GT) #[.var "x" .integer, .var "y" .integer])
         cast := .ok (.app (.kind .GT) #[.var "x" .integer, .var "y" .integer])
         lets := #[] }]
    commands := [.checkSat] }

/-- Step 1: the list `as` of assertions. -/
def satAs : List Node :=
  [.app (.kind .EQUAL)
     #[.app (.kind .ADD) #[.var "x" .integer, .var "y" .integer], .const (.integer 3)],
   .app (.kind .GT) #[.var "x" .integer, .var "y" .integer]]

example : inputAssertions satScript = .ok satAs := by native_decide

/-- Step 2: one node, `(and (= (+ x y) 3) (> x y) true true)`. -/
def satInput : Node :=
  .app (.kind .AND)
    #[.app (.kind .EQUAL)
        #[.app (.kind .ADD) #[.var "x" .integer, .var "y" .integer], .const (.integer 3)],
      .app (.kind .GT) #[.var "x" .integer, .var "y" .integer],
      .const (.boolean true),
      .const (.boolean true)]

example : Preprocess.inputNode satAs = satInput := by native_decide

/-- The Logos term of the variable `y : Int`. -/
def yEo : Term := Term.UConst (constId "y") (Term.UOp UserOp.Int)

/-- Step 3: the Logos (Eunoia) term. -/
def satEo : Term :=
  .Apply
    (.Apply (.UOp UserOp.and)
      (.Apply
        (.Apply (.UOp UserOp.eq)
          (.Apply (.Apply (.UOp UserOp.plus) xEo)
            (.Apply (.Apply (.UOp UserOp.plus) yEo) (.Numeral 0))))
        (.Numeral 3)))
    (.Apply
      (.Apply (.UOp UserOp.and)
        (.Apply (.Apply (.UOp UserOp.gt) xEo) yEo))
      (.Apply (.Apply (.UOp UserOp.and) (.Boolean true))
        (.Apply (.Apply (.UOp UserOp.and) (.Boolean true)) (.Boolean true))))

example : satInput.toEo = satEo := by native_decide

end Telos.Frontend.ScriptExamples
