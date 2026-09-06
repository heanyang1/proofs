/-
Formalization of the blog post
  "Data Flow Analysis with StaPL (Part 1)" (2026-07-19).
-/

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Lattice
import Mathlib.Data.Set.Lattice
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Data.Fintype.Pi

/-!
# Monotonicity of the sign analysis constraint function

This file formalizes the provable claims of "Data Flow Analysis with StaPL (Part 1)",
focusing on its main result: **the function `F` derived from equation (2) of the post is
monotone**.

## The lattice of signs

* The five-element lattice `Sign` of signs (`+`, `-`, `0`, `⊤`, `⊥` in the post), transcribed
  from the `Sign` datatype and its `Lattice` instance in StaPL's sign analysis
  (`app/Sign.hs` of https://github.com/heanyang1/stapl): `Sign.sup` and `Sign.inf` are the
  `join` and `meet` tables of the Haskell code, `≤` is the `leq` table, and they do form a
  lattice (every axiom is checked by `decide`, i.e. by brute force over the five elements).
  This is the Hasse diagram of the post with `⊥` below `+`, `-`, `0` below `⊤`.

## The other lattices of the post

* The `Lattice Bool` instance of the post is Mathlib's `Bool.instBooleanAlgebra`.
* The power set lattice (`PowerSet s a` in the post) is the lattice of `Set α`. (The
  reflection machinery of the Haskell code is only there to remember the base set; it is not
  needed for the mathematics.)
* The product lattice, left as an exercise by the post, is Mathlib's instance for `α × β`.
* The map lattice `MapLattice s k a` (the `𝒮^V` of the post, ordered pointwise with default
  `⊥`) is the function lattice `V → Sign`, again a Mathlib instance. The post leaves the
  proof that the pointwise operations are the join and meet of this lattice as an exercise;
  Mathlib's `Pi` instances provide it.

## The transfer function and its monotonicity

The abstract syntax of StaPL (`Op`, `UnOp`, `Expr`, `Stmt`), the sign evaluation tables
`evalBinOp`, `evalUnOp`, the evaluator `evalSign` and the transfer function `transferFn` are
transcribed from `app/Sign.hs` of StaPL. States are total functions `V → Sign` (the `MapLattice`
of the Haskell code, whose `leq` uses `findWithDefault bottom`, i.e. the pointwise order).

* The post verifies the monotonicity of `evalBinOp` and `evalUnOp` by brute force
  (`checkMonotone2`/`checkMonotone1`, run as `stapl-sign -- --check`, all `OK`); here the same
  brute-force check becomes a proof: `evalBinOp_monotone`, `evalUnOp_monotone`, by `decide`.
* `evalSign · e` is monotone for every expression `e` (`evalSign_monotone`), by the structural
  induction of the post.
* `transferFn s` is monotone for every statement `s` (`transferFn_monotone`), via Lemma 5.

## The main result

* The function `F` of equation (2), `dfaF pred stmt`, is monotone (`dfaF_monotone`): as in
  the post, it is decomposed as `F = T ∘ JOIN` (`dfaF_eq`) and `T` and `JOIN` are proved
  monotone separately (`monotone_T`, `monotone_JOIN`).
* As a corollary, equation (2) has a least solution (`exists_least_solution`): a hand-rolled
  Knaster–Tarski, the existence part of the fixed point theorem of the post. (The termination
  of the iteration algorithm, which needs the finite-height argument, is not formalized;
  Mathlib's general statement is `OrderHom.lfp` and `fixedPoints.completeLattice`.)

## Appendix: Lemmas 1–6 of the post

The appendix lemmas are placed in their own section below (before the sections that use
them): Lemma 1 (`monotone_comp`), Lemma 2 (`monotone_pi_iff`, with Mathlib's binary version
`monotone_prodMk_iff`), Lemma 3 (`monotone_fst_comp`), Lemma 4 (`monotone_sup`, and the
exercise `monotone_inf`; the iterated version is `monotone_finsetSup`), Lemma 5
(`monotone_update`), Lemma 6 (`ne_of_le_of_le_of_ne`, used in the post only for the proof of
the fixed point theorem, which is not formalized here).

## Not formalized

The fixed point theorem's termination argument (the finite-height Hasse-diagram walk) and the
naive/worklist algorithms; the soundness of the constraints (deferred by the post itself to a
later post).
-/

namespace Stapl

universe u₁ u₂ u₃

/-! ## The lattice of signs -/

/-- The set of signs `𝒮 = {+, -, 0, ⊤, ⊥}` of the post, transcribed from the `Sign` datatype
of StaPL's sign analysis. The order is the one of the post's Hasse diagram: `⊥ ≤ everything`,
`everything ≤ ⊤`, and otherwise two signs are comparable only when equal. This is also the
`leq` table of the Haskell `Lattice Sign` instance. -/
inductive Sign : Type where
  | bot | neg | zero | pos | top
  deriving DecidableEq

instance : Fintype Sign :=
  ⟨insert Sign.bot (insert Sign.neg (insert Sign.zero (insert Sign.pos (insert Sign.top ∅)))),
    by intro x; cases x <;> simp⟩

instance : LE Sign := ⟨fun x y => x = Sign.bot ∨ y = Sign.top ∨ x = y⟩

instance : DecidableRel ((· ≤ ·) : Sign → Sign → Prop) := fun x y =>
  decidable_of_iff (x = Sign.bot ∨ y = Sign.top ∨ x = y) Iff.rfl

/-- The `Sign` order is a partial order (reflexivity, transitivity, antisymmetry), checked by
brute force over the five elements. -/
instance : PartialOrder Sign where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- The `join` table of the Haskell `Lattice Sign` instance. -/
def Sign.sup : Sign → Sign → Sign
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | x, y => if x = y then x else .top

/-- The `meet` table of the Haskell `Lattice Sign` instance. -/
def Sign.inf : Sign → Sign → Sign
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, x => x
  | x, .top => x
  | x, y => if x = y then x else .bot

/-- The `join`/`meet` tables and the order make `Sign` a lattice, and `⊥`/`⊤` its least and
greatest elements: every lattice axiom is checked by brute force over the five elements. -/
instance : Lattice Sign where
  sup := Sign.sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := Sign.inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : BoundedOrder Sign where
  top := Sign.top
  le_top := by decide
  bot := Sign.bot
  bot_le := by decide

-- The lattice operations are definitionally the Haskell tables, and the Hasse diagram of the
-- post has height 2: `⊥` below `+`, `-`, `0` below `⊤`.
example : (⊤ : Sign) = Sign.top := rfl
example : (⊥ : Sign) = Sign.bot := rfl
example (x y : Sign) : (x ⊔ y) = Sign.sup x y := rfl
example (x y : Sign) : (x ⊓ y) = Sign.inf x y := rfl
example (x : Sign) : Sign.bot ≤ x := bot_le
example (x : Sign) : x ≤ Sign.top := le_top
example (x y : Sign) : x ≤ y ↔ (x = Sign.bot ∨ y = Sign.top ∨ x = y) := Iff.rfl

/-! ## The other lattices of the post

The `Lattice` type class of StaPL refers to complete lattices, and the post emphasizes that
finite lattices are always complete. All the constructions of the post (Bool, power set,
product, map lattice) are instances of Mathlib's order hierarchy, which we instantiate here
with the defining equations, as the post does with its Haskell code. -/

section Dictionary

variable {α β : Type*}

/-- The post's first `Lattice` instance: `Bool` with `join = (||)`, `meet = (&&)`,
`leq a b = not a || b`. Mathlib: `Bool.instBooleanAlgebra`. -/
example (a b : Bool) : (a ⊔ b) = (a || b) := Bool.sup_eq_bor ▸ rfl

example (a b : Bool) : (a ⊓ b) = (a && b) := Bool.inf_eq_band ▸ rfl

/-- The power set lattice of the post (`PowerSet s a`): joins are unions, meets are
intersections, `⊥` is `∅` (and `⊤` is the reflected base set). -/
example (s t : Set α) : (s ⊔ t) = (s ∪ t) := rfl

example (s t : Set α) : (s ⊓ t) = (s ∩ t) := rfl

example : (⊥ : Set α) = (∅ : Set α) := rfl

/-- The product lattice of the post ("Prove that this is indeed a lattice if you are
interested"): the order is componentwise. -/
example (p q : α × β) [LE α] [LE β] : p ≤ q ↔ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) := Iff.rfl

/-- The map lattice of the post (`MapLattice s k a`, the `𝒮^V` of the sign analysis problem):
the order is pointwise — for the Haskell encoding of states as `Map`s this is exactly the
`leq` definition `all (\ (k, v) -> v leq findWithDefault bottom k m2) (M.toList m1)`. -/
example (f g : α → β) [Preorder β] : f ≤ g ↔ ∀ a, f a ≤ g a := Iff.rfl

example (f g : α → β) [Lattice β] (a : α) : (f ⊔ g) a = (f a ⊔ g a) := rfl

example [Preorder β] [OrderBot β] : (⊥ : α → β) = fun _ => ⊥ := rfl

end Dictionary

/-! ## Appendix: lemmas on monotone functions

These are Lemmas 1–6 of the post's appendix. They are stated here, before the sections that
use them, since they are the tools for the main proof. Mathlib already contains Lemma 1 as
`Monotone.comp` and the binary form of Lemma 2 as `monotone_prodMk_iff`; they are restated in
the post's generality below. -/

section Lemmas

variable {X : Type u₁} {Y : Type u₂} {Z : Type u₃}

/-- **Lemma 1**: a composite of monotone functions between lattices is monotone.
(Mathlib: `Monotone.comp`.) -/
theorem monotone_comp [Preorder X] [Preorder Y] [Preorder Z] {f : X → Y} {g : Y → Z}
    (hf : Monotone f) (hg : Monotone g) : Monotone (g ∘ f) :=
  fun _ _ h => hg (hf h)

/-- **Lemma 2**: a function into a (product of) lattices is monotone iff all its components
are monotone. The post states this for `Yⁿ`; Mathlib has the binary case as
`monotone_prodMk_iff`. -/
theorem monotone_pi_iff [Preorder X] [Preorder Y] {ι : Type u₂} {f : X → ι → Y} :
    Monotone f ↔ ∀ i, Monotone (fun x => f x i) :=
  ⟨fun h i _ _ hx => h hx i, fun h _ _ hx i => h i hx⟩

/-- **Lemma 3**: forgetting an argument preserves monotonicity. -/
theorem monotone_fst_comp [Preorder X] [Preorder Y] [Preorder Z] {f : X → Z}
    (hf : Monotone f) : Monotone (fun p : X × Y => f p.1) :=
  fun _ _ h => hf h.1

/-- **Lemma 4**: `⊔` is monotone as a function on the product lattice `L × L`.
(Mathlib: `sup_le_sup`.) -/
theorem monotone_sup {L : Type u₃} [SemilatticeSup L] :
    Monotone (fun p : L × L => p.1 ⊔ p.2) :=
  fun _ _ h => sup_le_sup h.1 h.2

/-- The exercise of the post: "similarly, `⊓` is monotone". -/
theorem monotone_inf {L : Type u₃} [SemilatticeInf L] :
    Monotone (fun p : L × L => p.1 ⊓ p.2) :=
  fun _ _ h => inf_le_inf h.1 h.2

/-- The iterated Lemma 4, in the form used by `JOIN`: a finite join of a monotone family is
monotone (each coordinate projection is Lemma 3, the join is Lemma 4 applied recursively). -/
theorem monotone_finsetSup {L : Type u₃} [SemilatticeSup L] [OrderBot L] {ι : Type u₂}
    (s : Finset ι) [Preorder X] {f : X → ι → L} (hf : Monotone f) :
    Monotone (fun x => s.sup (f x)) :=
  fun _ _ h => Finset.sup_le fun i hi => (hf h i).trans (Finset.le_sup hi)

/-- **Lemma 6**: if `x₁ ⊑ x₂ ⊑ x₃` and `x₂ ≠ x₃`, then `x₁ ≠ x₃`. (Used by the post only in
the proof of the fixed point theorem, which is not formalized here.) -/
theorem ne_of_le_of_le_of_ne [PartialOrder X] {x₁ x₂ x₃ : X}
    (h₁ : x₁ ≤ x₂) (h₂ : x₂ ≤ x₃) (hne : x₂ ≠ x₃) : x₁ ≠ x₃ := by
  intro he
  subst he
  exact hne (le_antisymm h₂ h₁)

end Lemmas

/-! ## Lemma 5: updating a map lattice -/

section Update

variable {V : Type u₁} [DecidableEq V] {L : Type u₂} [Preorder L] {X : Type u₃} [Preorder X]

/-- Pointwise update of a (total) state: the `M.insert var v state` of the Haskell code, and
the `f [a₀ ↦ b]` of Lemma 5. -/
def update (σ : V → L) (a₀ : V) (b : L) : V → L :=
  fun v => if v = a₀ then b else σ v

/-- **Lemma 5**: if `f : X → (V → L)` and `g : X → L` are monotone, then so is
`h(x) = f(x) [a₀ ↦ g(x)]`.

The proof is the one of the post: for `x₁ ⊑ x₂` one checks the values at every `v ∈ V`; at
`v = a₀` the values are `g x₁ ⊑ g x₂` by monotonicity of `g`, and elsewhere they are the
values of `f x₁ ⊑ f x₂` by the definition of the map (function) lattice order. -/
theorem monotone_update {a₀ : V} {f : X → V → L} {g : X → L} (hf : Monotone f)
    (hg : Monotone g) : Monotone (fun x => update (f x) a₀ (g x)) := by
  intro x₁ x₂ h v
  simp only [update]
  split_ifs with hv
  · exact hg h
  · exact hf h v

end Update

/-! ## The StaPL language

The abstract syntax of StaPL (`src/Stapl/Types.hs` of the repository), specialized to what
the sign analysis needs. The CFG structure is abstracted away: a program is given by its
statements, indexed by `ι`, together with the predecessor map of the CFG (the `cfgPred` of
StaPL); the analysis only looks at the statement `cfgNodeStmt node` of a node. -/

inductive Op : Type where
  | add | sub | mul | div | mod
  | gt | lt | eq
  | and_ | or_
  deriving DecidableEq

instance : Fintype Op :=
  ⟨insert Op.add (insert Op.sub (insert Op.mul (insert Op.div (insert Op.mod
    (insert Op.gt (insert Op.lt (insert Op.eq (insert Op.and_ (insert Op.or_
      ∅))))))))),
    by intro x; cases x <;> simp⟩

inductive UnOp : Type where
  | not | neg
  deriving DecidableEq

instance : Fintype UnOp :=
  ⟨insert UnOp.not (insert UnOp.neg ∅), by intro x; cases x <;> simp⟩

/-- Expressions, as in `Stapl.Types.Expr`. -/
inductive Expr (V : Type u₁) : Type u₁ where
  | var (v : V)
  | int (n : ℤ)
  | binop (op : Op) (e₁ e₂ : Expr V)
  | unop (op : UnOp) (e : Expr V)

/-- Statements, as in `Stapl.Types.Stmt`. -/
inductive Stmt (V : Type u₁) : Type u₁ where
  | assign (var : V) (expr : Expr V)
  | if_goto (cond : Expr V) (label : String)
  | put (expr : Expr V)
  | put_char (expr : Expr V)
  | input (var : V)

/-! ## The transfer function of sign analysis

Everything in this section is transcribed from `app/Sign.hs` of StaPL. -/

section Transfer

variable {V : Type u₁}

/-- The sign tables for binary operators, transcribed from `evalBinOp`. Note that `gt`, `lt`
and `eq` return the sign of the truth value (positive for true, zero for false), as in the
Haskell table. -/
def evalBinOp : Op → Sign → Sign → Sign
  | .add, .bot, _ => .bot
  | .add, _, .bot => .bot
  | .add, .zero, s => s
  | .add, s, .zero => s
  | .add, .pos, .pos => .pos
  | .add, .neg, .neg => .neg
  | .add, _, _ => .top
  | .sub, .bot, _ => .bot
  | .sub, _, .bot => .bot
  | .sub, s, .zero => s
  | .sub, .zero, .pos => .neg
  | .sub, .zero, .neg => .pos
  | .sub, .pos, .neg => .pos
  | .sub, .neg, .pos => .neg
  | .sub, _, _ => .top
  | .mul, .bot, _ => .bot
  | .mul, _, .bot => .bot
  | .mul, .zero, _ => .zero
  | .mul, _, .zero => .zero
  | .mul, .pos, .pos => .pos
  | .mul, .neg, .neg => .pos
  | .mul, .pos, .neg => .neg
  | .mul, .neg, .pos => .neg
  | .mul, _, _ => .top
  | .div, .bot, _ => .bot
  | .div, _, .bot => .bot
  | .div, _, .zero => .bot
  | .div, .zero, _ => .zero
  -- In integer arithmetic `1 / 2 = 0` and `4 / 2 = 2`, so the sign of a division of
  -- nonzero same-sign operands is unknown; everything else is `⊤`.
  | .div, _, _ => .top
  | .mod, .bot, _ => .bot
  | .mod, _, .bot => .bot
  | .mod, _, .zero => .bot
  | .mod, .zero, _ => .zero
  | .mod, _, _ => .top
  | .gt, .bot, _ => .bot
  | .gt, _, .bot => .bot
  | .gt, .pos, .neg => .pos
  | .gt, .zero, .neg => .pos
  | .gt, .pos, .zero => .pos
  | .gt, .neg, .pos => .zero
  | .gt, .neg, .zero => .zero
  | .gt, .zero, .pos => .zero
  | .gt, .zero, .zero => .zero
  | .gt, _, _ => .top
  | .lt, .bot, _ => .bot
  | .lt, _, .bot => .bot
  | .lt, .neg, .pos => .pos
  | .lt, .zero, .pos => .pos
  | .lt, .neg, .zero => .pos
  | .lt, .pos, .neg => .zero
  | .lt, .pos, .zero => .zero
  | .lt, .zero, .neg => .zero
  | .lt, .zero, .zero => .zero
  | .lt, _, _ => .top
  | .eq, .bot, _ => .bot
  | .eq, _, .bot => .bot
  | .eq, .zero, .zero => .pos
  | .eq, .pos, .neg => .zero
  | .eq, .neg, .pos => .zero
  | .eq, .pos, .zero => .zero
  | .eq, .zero, .pos => .zero
  | .eq, .neg, .zero => .zero
  | .eq, .zero, .neg => .zero
  | .eq, _, _ => .top
  | .and_, .bot, _ => .bot
  | .and_, _, .bot => .bot
  | .and_, .zero, _ => .zero
  | .and_, _, .zero => .zero
  | .and_, .neg, .neg => .neg
  | .and_, _, _ => .top
  | .or_, .bot, _ => .bot
  | .or_, _, .bot => .bot
  | .or_, .zero, .zero => .zero
  | .or_, .pos, .pos => .pos
  | .or_, .neg, _ => .neg
  | .or_, _, .neg => .neg
  | .or_, _, _ => .top

/-- The sign tables for unary operators, transcribed from `evalUnOp`. -/
def evalUnOp : UnOp → Sign → Sign
  | .not, .top => .top
  | .not, .neg => .zero
  | .not, .pos => .zero
  | .not, .zero => .pos
  | .not, .bot => .bot
  | .neg, .bot => .bot
  | .neg, .pos => .neg
  | .neg, .neg => .pos
  | .neg, .zero => .zero
  | .neg, .top => .top

/-- The sign evaluator, transcribed from `evalSign`. States are total functions `V → Sign`
(the `MapLattice s Text Sign` of the Haskell code, whose missing keys default to `⊥`), so
`T.Var v` just reads `state v`. -/
def evalSign (state : V → Sign) : Expr V → Sign
  | .int n => if n < 0 then Sign.neg else if n = 0 then Sign.zero else Sign.pos
  | .var v => state v
  | .binop op e₁ e₂ => evalBinOp op (evalSign state e₁) (evalSign state e₂)
  | .unop op e => evalUnOp op (evalSign state e)

/-- The transfer function, transcribed from `transferFn`: an assignment evaluates the
expression and writes it to the variable, an input statement writes `⊤` ("we don't know what
user will input"), and every other statement leaves the state unchanged. This is the
`transfer(s)` of the post, satisfying `transfer(s)(f(begin(s))) = f(end(s))`. -/
def transferFn [DecidableEq V] : Stmt V → (V → Sign) → V → Sign
  | .assign var expr, σ => update σ var (evalSign σ expr)
  | .input var, σ => update σ var Sign.top
  | _, σ => σ

/-! ### The `--check` run: monotonicity of the operator tables

The post verifies that the tables above are "just lookup tables" satisfying monotonicity by
brute force, running `checkMonotone2`/`checkMonotone1` over the five elements for every
operator (`cabal run stapl-sign -- --check`, all `OK`). Here the same brute-force check is a
proof: `decide` evaluates exactly these finitely many cases. -/

/-- `checkMonotone2 (evalBinOp op)`: every binary operator table is monotone in both
arguments. As in the post, the check is by brute force — but performed by `decide`, over all
operators and all `5⁴ = 625` quadruples of signs — so it is a proof. -/
theorem evalBinOp_monotone :
    ∀ (op : Op) (x₁ x₂ y₁ y₂ : Sign), x₁ ≤ y₁ → x₂ ≤ y₂ →
      evalBinOp op x₁ x₂ ≤ evalBinOp op y₁ y₂ := by
  decide

/-- `checkMonotone1 (evalUnOp op)`: every unary operator table is monotone, again by
`decide`. -/
theorem evalUnOp_monotone :
    ∀ (op : UnOp) (x y : Sign), x ≤ y → evalUnOp op x ≤ evalUnOp op y := by
  decide

/-! ### Monotonicity of `evalSign` and `transferFn` -/

/-- The evaluator is monotone in the state, for every expression: the structural induction
of the post.

* `int n` is a constant (hence monotone);
* `var v` reads the state, monotone "by the definition of map lattice";
* `binop op e₁ e₂` composes the monotone table `evalBinOp op` (Lemma 1) with the pair of
  monotone evaluators (Lemma 2);
* `unop op e` composes the monotone table `evalUnOp op` with the monotone evaluator
  (Lemma 1). -/
theorem evalSign_monotone (e : Expr V) : Monotone (fun σ => evalSign σ e) := by
  induction e with
  | var v =>
      intro σ₁ σ₂ h
      exact h v
  | int n => exact monotone_const
  | binop op e₁ e₂ ih₁ ih₂ =>
      intro σ₁ σ₂ h
      exact evalBinOp_monotone op (evalSign σ₁ e₁) (evalSign σ₁ e₂)
        (evalSign σ₂ e₁) (evalSign σ₂ e₂) (ih₁ h) (ih₂ h)
  | unop op e ih =>
      intro σ₁ σ₂ h
      exact evalUnOp_monotone op (evalSign σ₁ e) (evalSign σ₂ e) (ih h)

/-- The transfer function is monotone, for every statement. As in the post, each case fits
Lemma 5:

* the function `f` is the identity;
* for `input var`, `g` is the constant `⊤`;
* for `assign var expr`, `g` is `evalSign · expr`, monotone by `evalSign_monotone`;
* every other statement is the identity. -/
theorem transferFn_monotone [DecidableEq V] (s : Stmt V) : Monotone (transferFn s) := by
  intro σ₁ σ₂ h
  match s with
  | .assign var expr =>
      exact monotone_update (f := fun σ : V → Sign => σ) (g := fun σ => evalSign σ expr)
        (a₀ := var) monotone_id (evalSign_monotone expr) h
  | .input var =>
      exact monotone_update (f := fun σ : V → Sign => σ) (g := fun _ => Sign.top)
        (a₀ := var) monotone_id monotone_const h
  | .if_goto .. | .put .. | .put_char .. => exact h

end Transfer

/-! ## Constraint equations and the monotonicity of `F`

The sign analysis problem is solved by the least solution of equation (2) of the post:

`x_i = transfer(s_i)(⨆_{j ∈ {k | s_k ∈ pred(s_i)}} x_j)   for i = 1, 2, …, |S|`.

Here a program is an `ι`-indexed family of statements `stmt` (the CFG nodes of StaPL, each
contributing its statement `cfgNodeStmt node`), and `pred : ι → Finset ι` is the predecessor
map of the CFG (`cfgPred`). Abstract states are `V → Sign` (the `𝒮^V` of the post), so the
unknown is the vector `X : ι → V → Sign` and the lattice is the product of map lattices. -/

section ConstraintEquations

variable {V : Type u₁} {ι : Type u₂} [DecidableEq V]

/-- The `JOIN` component of `F`, joining the abstract states of all predecessors. -/
def JOIN (pred : ι → Finset ι) : (ι → V → Sign) → ι → V → Sign :=
  fun X i => (pred i).sup X

/-- The `T` component of `F`, applying the transfer function of each statement. -/
def T (stmt : ι → Stmt V) : (ι → V → Sign) → ι → V → Sign :=
  fun X i => transferFn (stmt i) (X i)

/-- **Equation (2)**: the constraint function `F` of the post, whose least solution solves
the sign analysis problem. -/
def dfaF (pred : ι → Finset ι) (stmt : ι → Stmt V) : (ι → V → Sign) → ι → V → Sign :=
  fun X i => transferFn (stmt i) ((pred i).sup X)

/-- The decomposition `F = T ∘ JOIN` of the post. -/
theorem dfaF_eq (pred : ι → Finset ι) (stmt : ι → Stmt V) :
    dfaF pred stmt = T stmt ∘ JOIN pred :=
  rfl

omit [DecidableEq V] in
/-- By Lemmas 2, 3 and 4, `JOIN` is monotone: each component is a finite join of components
of the input, and joining is monotone (`monotone_finsetSup`). -/
theorem monotone_JOIN (pred : ι → Finset ι) : Monotone (JOIN (V := V) pred) := by
  intro X Y h i
  exact monotone_finsetSup (pred i) (f := id) monotone_id h

/-- By Lemmas 2 and 3, `T` is monotone iff every `transferFn (stmt i)` is, which holds by
`transferFn_monotone`. -/
theorem monotone_T (stmt : ι → Stmt V) : Monotone (T (V := V) stmt) := by
  intro X Y h i
  exact transferFn_monotone (stmt i) (h i)

/-- **The main result of the post**: the function `F` derived from equation (2) is monotone.

The proof is the post's proof: `F = T ∘ JOIN` (`dfaF_eq`), `T` and `JOIN` are monotone
(`monotone_T`, `monotone_JOIN`), and a composite of monotone functions is monotone
(Lemma 1). -/
theorem dfaF_monotone (pred : ι → Finset ι) (stmt : ι → Stmt V) :
    Monotone (dfaF pred stmt) := by
  rw [dfaF_eq]
  exact monotone_comp (monotone_JOIN pred) (monotone_T stmt)

end ConstraintEquations

/-! ## The least solution of equation (2)

The post: "By finding the least solution of the following equations, we can get `Σ` and
solve the sign analysis problem". Since `F` is monotone, the least solution exists — this is
the existence (and uniqueness) part of the fixed point theorem of the post, here proved for
a finite program and finitely many variables by a hand-rolled Knaster–Tarski: the least
solution is the meet (greatest lower bound) of all post-fixed points. Mathlib's general
statement for complete lattices is `OrderHom.lfp` (see `fixedPoints.completeLattice`). -/

section LeastSolution

variable {V : Type u₁} {ι : Type u₂} [DecidableEq V] [DecidableEq ι] [Fintype V] [Fintype ι]

/-- Equation (2) has a least solution: there is a `Σ₀` with `F Σ₀ = Σ₀` such that every
other solution `X` (i.e. every `X` with `F X = X`) satisfies `Σ₀ ≤ X`.

(For finite `V` and `ι` the lattice `ι → V → Sign` is finite, so the meet over the set
`{X | F X ≤ X}` of post-fixed points is a finite meet. The post instead runs the iteration
`⊥, F ⊥, F²(⊥), …` and proves its convergence via the finite height of the lattice; that
part of the fixed point theorem is not formalized here.) -/
theorem exists_least_solution (pred : ι → Finset ι) (stmt : ι → Stmt V) :
    ∃ X₀ : ι → V → Sign, dfaF pred stmt X₀ = X₀ ∧ ∀ X, dfaF pred stmt X = X → X₀ ≤ X := by
  classical
  -- the set of post-fixed points of `F`, as a finset of the finite state space
  set P : Finset (ι → V → Sign) := Finset.univ.filter (fun X => dfaF pred stmt X ≤ X)
  -- the meet of all post-fixed points
  refine ⟨P.inf id, ?_, ?_⟩
  · -- `F Σ₀ ≤ Σ₀`, since `Σ₀` is a lower bound of all post-fixed points and `F` is monotone
    have hF : dfaF pred stmt (P.inf id) ≤ P.inf id :=
      Finset.le_inf fun X hX => by
        obtain ⟨-, hXle⟩ := Finset.mem_filter.1 hX
        exact (dfaF_monotone pred stmt (Finset.inf_le hX)).trans hXle
    -- hence `F Σ₀` is itself a post-fixed point (`F (F Σ₀) ≤ F Σ₀` by monotonicity),
    -- so `Σ₀ ≤ F Σ₀` by the meet property
    have hFmem : dfaF pred stmt (P.inf id) ∈ P :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, dfaF_monotone pred stmt hF⟩
    exact le_antisymm hF (Finset.inf_le hFmem)
  · -- `Σ₀` is below every fixed point, since every fixed point is a post-fixed point
    intro X hX
    exact Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, hX.le⟩)

end LeastSolution

end Stapl
