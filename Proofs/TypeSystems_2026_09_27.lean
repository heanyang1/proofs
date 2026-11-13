/-
Formalization of the blog post
  "Understanding Type Systems with Category Theory" (2026-09-27).
-/

import Proofs.Adjunctions_2026_08_09
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Int.Basic

/-!
# Type systems, categorically

This file formalizes, in the order in which they appear in the blog post, the provable
claims of "Understanding Type Systems with Category Theory", together with formal
counterexamples to the claims of the post that are false as stated.

## Cartesian closed categories

The post's definition of a CCC (terminal object, binary products, and a right adjoint to
`- × Y` for every `Y`) corresponds to Mathlib's `CartesianMonoidalCategory` (which bundles
a terminal object and binary products into a monoidal structure whose tensor is the
product) together with `MonoidalClosed` (Mathlib's old `CartesianClosed` class was
deprecated in favour of this pair).

* **Example (`Set` is a CCC).** `Type u` is cartesian closed, proved by hand following the
  post: the counit is evaluation (`typesCounit`), its unique-factorization property is
  `typesProd_existsUnique` (existence is currying; uniqueness is function extensionality,
  the post's argument — which has a typo: it reads "there exists `x ∈ S`" where it should
  be `x ∈ X`), and naturality of the counit is the post's computation. The adjunction
  `- × Y ⊣ - ^ Y` is then assembled with `Adjunction.mkOfUniqueCounit` from the previous
  file (the post's Lemma 1, claim 1). Mathlib's own version is
  `Types.tensorProductAdjunction`.
* **Example (the type system is a CCC).** We formalize the appendix's reading of this:
  morphisms are lambdas *modulo the underlying function* (`LamDefinable`). The resulting
  category `Ty` has a terminal object (`Ty.unit`, `lamTerminal`), binary products
  (`Ty.prod`, `lamBinaryFanIsLimit`) and, for every type `a`, an adjunction
  `lamProdFunctor a ⊣ lamExpFunctor a` between `- × a` and `- ^ a`
  (`lamAdjunction`, the post's property 3, i.e. currying).

## Linear types

* The linear typing judgment `Lin` follows the post's rules. The post omits the
  `T-Lam-Linear` rule (the function-introduction rule), which we supply.
* **Example (no copying, `ex:linear-no-copy`).** `λ (x : int). (x, x)` does not typecheck
  (`linear_no_copy`).
* **Answer to `prop:linear-no-ccc` (primitive-free case): the linear type system is
  *not* a CCC, and this is now fully formalized.** `unit` is not a terminal object
  because there is no morphism `int → unit` at all (`no_closed_int_arrow_unit`): by
  soundness of a *phase semantics* (`lin_phase`) — the denotational model the post's
  opening quote alludes to, here the three facts `∅ ⊆ {0} ⊆ ℕ` of the phase space
  over the free commutative monoid on one generator — the type `int → unit` has phase
  `∅` while the empty context has phase `{0}`. The corrected general obstruction is
  `phase(τ) = ℕ` (`no_live_phase_arrow_unit`). Complementary elementary facts: the
  balance law (`lin_bal`) forces `#binops = #literals + 1` on any hypothetical witness
  (`lin_arrow_unit_balance`, so no binop-free one exists,
  `no_binop_free_int_arrow_unit`), and no first-order witness exists
  (`prop_linear_no_ccc_firstOrder`).
* **Lemma (`lem:linear-ord`) and Proposition (`prop:linear-no-ccc`).** The post defines
  the order of a type (`Ty.ord`: 0 for `unit`, 1 for `int`, `ord(τ_ret)` for
  `τ_arg → τ_ret`, the sum for products) and claims that a derivable judgment with
  `ord(τ) = 0` has `ord(Γ) = 0`, concluding that no `τ → unit` with `ord(τ) > 0` is
  constructible, so `unit` is not terminal. (Unlike the previous draft, the claim is now
  correctly relativized to the pure calculus — no `read`/`write` primitives, as in our
  `Lin`.) Both claims are nevertheless **false** as stated, and for the same reason: an
  `int` can be fed to a function *variable*. `lem_linear_ord_false` derives
  `g x : unit` in the context `g : int → unit, x : int` of order 1, and
  `prop_linear_no_ccc_false` builds the closed function
  `λ (p : (int → unit) × int). unpack p as (f, i) in f i : τ → unit` with `ord(τ) = 1`.
  The gap in the posted proof of the Lemma is the `(T-App-Linear)` case with
  `ord(τ_arg) > 0`, which invokes `(T-Lam)` on `e_lam`: that is only possible when
  `e_lam` is a lambda abstraction, but it can be a variable — exactly the first
  counterexample, where it is `g`.
  What survives: for *first-order* derivations (no `lam`, no `app`) the broken case
  cannot arise and the Lemma is true (`lemma_linear_ord_firstOrder`), whence no closed
  first-order `int → unit` exists (`prop_linear_no_ccc_firstOrder`). The terminality
  conclusion itself — no closed (arbitrary) linear `int → unit` — is still true, but it
  needs a genuine usage analysis (one must also track how `binop` merges integers and
  how lambdas capture them), which we do not formalize here; the posted proof, going
  through the false Lemma, does not establish it.

## Monoidal categories

The post's definition of a monoidal category (a bifunctor `⊗`, unitors `λ` and `ρ` that
are natural isomorphisms, an associator `α` satisfying the pentagon and the triangle) is
Mathlib's `MonoidalCategory`; its symmetric version acknowledges the remaining hexagon
and symmetry axioms in a footnote, i.e. Mathlib's `SymmetricCategory`.

* **Example (lattices).** A complete lattice, as a thin category, is symmetric monoidal
  under both `(⊔, ⊥)` (`latticeSupMonoidal`, `latticeSupSymmetric`) and `(⊓, ⊤)`
  (Mathlib: `SemilatticeInf.cartesianMonoidalCategory`, `latticeInfCartesian`) — the
  post's units, corrected in this version.
* **Proposition (`prop:ccc-monoidal`).** A category with a terminal object and binary
  products is symmetric monoidal with `⊗ = ×` and `1 = ⊤`: the unitors are isomorphisms
  (`prodTerminalIso`, natural by `prodTerminalIso_naturality`), the associator exists
  (`prodAssocIso`) and is natural (`prodAssocIso_naturality`). The post counts the
  remaining diagrams among the "trivial, if not tedious" ones; they are assembled by
  Mathlib's `CartesianMonoidalCategory.ofChosenFiniteProducts` /
  `toSymmetricCategory`.
* **Aside (sum types).** Dually, `⊥ ⨿ X ≅ X` (`coprodInitialIso`). The post's explicit
  term-level constructions for the unitors of `(+, void)` are ill-typed as written (e.g.
  `λ⁻¹_τ1 (x_L)` applies a function expecting `void + τ1` to `x_L : void`), and without a
  void-elimination form those unitors do not exist as terms at all (e.g.
  `void + (void × void) → void × void` has no derivation: the `L` branch would need a
  closed term of type `void × void`). Semantically (with all functions as morphisms) the
  cocartesian monoidal structure on coproducts does exist.

## Appendix

The post's two questions about equality of lambdas, answered for the extensional notion
of equality the appendix adopts ("a lambda defines a function in Set; two lambdas are
equal if the underlying functions are equal"): α-renaming does not matter, and
`λ (x : unit). x = λ (x : unit). ()`.
-/

namespace CategoryTheory

open Category Limits _root_.CategoryTheory.Functor MonoidalCategory

universe v u

/-! ## Cartesian closed categories -/

section SetCCC

/-- The post's functor `- × Y` (the post calls it `L`). -/
@[simps] def typesProd (Y : Type u) : Type u ⥤ Type u where
  obj X := X × Y
  map {X₁ X₂} f := ↾fun p => (f p.1, p.2)

/-- The post's exponential functor `- ^ Y` (the post calls it `R`): `X ^ Y = Y → X` on
objects, and `f ^ Y (g) = f ∘ g` on morphisms. -/
@[simps] def typesExp (Y : Type u) : Type u ⥤ Type u where
  obj X := Y → X
  map {X₁ X₂} f := ↾fun g => (f : X₁ → X₂) ∘ g

/-- The counit `ε : (- ^ Y) ⋙ (- × Y) ⟶ 𝟭`: evaluation, `ε_X (h, y) = h y`. The
naturality proof is the post's (Naturality) computation. -/
@[simps] def typesCounit (Y : Type u) : typesExp Y ⋙ typesProd Y ⟶ 𝟭 (Type u) where
  app X := ↾fun p => p.1 p.2
  naturality X₁ X₂ f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨g, y⟩
    rfl

/-- The unique-factorization property of the counit (the post's (Existence) and
(Uniqueness)): every `f : Z × Y → X` is `ε_X ∘ (g × id)` for a *unique* `g : Z → X ^ Y`,
namely its curried version. This is the post's proof that `- × Y ⊣ - ^ Y` via Lemma 1,
claim 1 of the previous post. -/
theorem typesProd_existsUnique (Y Z X : Type u) (f : Z × Y ⟶ X) :
    ∃! g : Z ⟶ (Y → X), f = (typesProd Y).map g ≫ (typesCounit Y).app X := by
  refine ⟨↾fun z y => f (z, y), ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨z, y⟩
    rfl
  · intro g hg
    apply ConcreteCategory.hom_ext
    intro z
    apply funext
    intro y
    have h1 := congrArg (fun h : Z × Y ⟶ X => h (z, y)) hg
    show g z y = f (z, y)
    rw [show f (z, y) = ((typesProd Y).map g ≫ (typesCounit Y).app X) (z, y) from h1]
    rfl

/-- The adjunction `- × Y ⊣ - ^ Y` (the post's proof that `Set` is cartesian closed),
built from the counit and its unique-factorization property. -/
noncomputable def typesAdjunction (Y : Type u) : typesProd Y ⊣ typesExp Y :=
  Adjunction.mkOfUniqueCounit (typesCounit Y) (fun Z X f => typesProd_existsUnique Y Z X f)

/-- In `Set`, a singleton is terminal (the post's proof: any two maps `X → {s}` agree
pointwise — note the post's proof has a typo, "there exists `x ∈ S`" where it should read
`x ∈ X`). -/
def typesPUnitIsTerminal : IsTerminal (PUnit.{u+1}) :=
  IsTerminal.ofUniqueHom (fun X => ↾fun _ => PUnit.unit)
    fun X m => ConcreteCategory.hom_ext _ _ fun x => by cases m x; rfl

/-- Mathlib's own cartesian-closure instances for `Type u`; the adjunction behind them is
`Types.tensorProductAdjunction`, whose counit is the same evaluation map. -/
noncomputable example : CartesianMonoidalCategory (Type u) := inferInstance
example : MonoidalClosed (Type u) := inferInstance
example (X : Type u) : (MonoidalCategory.tensorLeft X : Type u ⥤ Type u).IsLeftAdjoint :=
  inferInstance

end SetCCC

/-! ## The language and its categorical semantics -/

/-- Types of the post's language (the sum types of the aside are discussed with the
monoidal section below). -/
inductive Ty : Type
  | unit : Ty
  | int : Ty
  | arrow : Ty → Ty → Ty
  | prod : Ty → Ty → Ty

namespace Ty

/-- The intended semantics of a type: `unit ↦ Unit`, `int ↦ ℤ`, functions and pairs. -/
@[reducible] def interp : Ty → Type
  | unit => Unit
  | int => ℤ
  | arrow a b => interp a → interp b
  | prod a b => interp a × interp b

end Ty

/-- The binary operators `+`, `-`, `*`, `/` of the language. -/
inductive BinOp : Type where
  | add | sub | mul | div

namespace BinOp

/-- Their (total) semantics on integers. -/
def apply : BinOp → ℤ → ℤ → ℤ
  | add => (· + ·)
  | sub => (· - ·)
  | mul => (· * ·)
  | div => (· / ·)

end BinOp

/-- Well-scoped, intrinsically typed de Bruijn terms of the simply typed lambda calculus:
the post's typing rules T-Num, ..., T-Project are exactly the constructors of `Term`
(the projections `e.L` / `e.R` are split into `projL` / `projR`). -/
inductive Term : List Ty → Ty → Type where
  | vz {Γ τ} : Term (τ :: Γ) τ
  | vs {Γ τ σ} : Term Γ τ → Term (σ :: Γ) τ
  | num {Γ} (n : ℤ) : Term Γ Ty.int
  | binop {Γ} (op : BinOp) : Term Γ Ty.int → Term Γ Ty.int → Term Γ Ty.int
  | lam {Γ a b} : Term (a :: Γ) b → Term Γ (.arrow a b)
  | app {Γ a b} : Term Γ (.arrow a b) → Term Γ a → Term Γ b
  | unit {Γ} : Term Γ Ty.unit
  | pair {Γ a b} : Term Γ a → Term Γ b → Term Γ (.prod a b)
  | projL {Γ a b} : Term Γ (.prod a b) → Term Γ a
  | projR {Γ a b} : Term Γ (.prod a b) → Term Γ b

/-- An environment for a context: a value for each entry, innermost binder first. -/
def Env : List Ty → Type
  | [] => Unit
  | τ :: Γ => Ty.interp τ × Env Γ

namespace Env

/-- Appending a value at the bottom of an environment. -/
def snoc : {Γ : List Ty} → Env Γ → (σ : Ty) → Ty.interp σ → Env (Γ ++ [σ])
  | [], _, _σ, v => (v, ())
  | _ :: _, (w, env), σ, v => (w, Env.snoc env σ v)

end Env

/-- The denotation of a term: an element of the interpretation of its type. This
compositional evaluator is what makes the appendix's extensional notion of equality
("two lambdas are equal if their underlying functions are equal") a congruence. -/
def evalD : {Γ : List Ty} → {τ : Ty} → Term Γ τ → Env Γ → Ty.interp τ
  | _, _, Term.vz, (v, _) => v
  | _, _, Term.vs e, (_, env) => evalD e env
  | _, _, Term.num n, _ => n
  | _, _, Term.binop op e₁ e₂, env => BinOp.apply op (evalD e₁ env) (evalD e₂ env)
  | _, _, Term.lam e, env => fun v => evalD e (v, env)
  | _, _, Term.app e₁ e₂, env => evalD e₁ env (evalD e₂ env)
  | _, _, Term.unit, _ => ()
  | _, _, Term.pair e₁ e₂, env => (evalD e₁ env, evalD e₂ env)
  | _, _, Term.projL e, env => (evalD e env).1
  | _, _, Term.projR e, env => (evalD e env).2

/-- A closed term can be used under a new outer binder. -/
def Term.lift0 : {Γ : List Ty} → {τ σ : Ty} → Term Γ τ → Term (Γ ++ [σ]) τ
  | _, _, _, Term.vz => .vz
  | _, _, _, Term.vs e => .vs (Term.lift0 e)
  | _, _, _, Term.num n => .num n
  | _, _, _, Term.binop op e₁ e₂ => .binop op (Term.lift0 e₁) (Term.lift0 e₂)
  | _, _, _, Term.lam e => .lam (Term.lift0 e)
  | _, _, _, Term.app e₁ e₂ => .app (Term.lift0 e₁) (Term.lift0 e₂)
  | _, _, _, Term.unit => .unit
  | _, _, _, Term.pair e₁ e₂ => .pair (Term.lift0 e₁) (Term.lift0 e₂)
  | _, _, _, Term.projL e => .projL (Term.lift0 e)
  | _, _, _, Term.projR e => .projR (Term.lift0 e)

/-- Lifting does not change the denotation. -/
theorem evalD_lift0 : {Γ : List Ty} → {τ σ : Ty} → (e : Term Γ τ) →
    ∀ (env : Env Γ) (v : Ty.interp σ), evalD (e.lift0) (Env.snoc env σ v) = evalD e env := by
  intro _ _ _ e
  induction e with
  | vz => intro (v, env) w; rfl
  | vs e IH => intro (_, env) w; exact IH env w
  | num n => intro _ _; rfl
  | binop op e₁ e₂ IH₁ IH₂ =>
      intro env v
      simp only [Term.lift0, evalD, IH₁ env v, IH₂ env v]
  | @lam _ _ _ e IH =>
      intro env v
      funext w
      exact IH (w, env) v
  | app e₁ e₂ IH₁ IH₂ =>
      intro env v
      simp only [Term.lift0, evalD, IH₁ env v, IH₂ env v]
  | unit => intro _ _; rfl
  | pair e₁ e₂ IH₁ IH₂ =>
      intro env v
      simp only [Term.lift0, evalD, IH₁ env v, IH₂ env v]
  | projL e IH => intro env v; simp only [Term.lift0, evalD, IH env v]
  | projR e IH => intro env v; simp only [Term.lift0, evalD, IH env v]

/-- Closed terms can be lifted under a new outer binder without changing their
meaning. -/
theorem evalD_lift0_closed {τ σ : Ty} (e : Term [] τ) (v : Ty.interp σ) :
    evalD e.lift0 (v, ()) = evalD e () :=
  evalD_lift0 e () v

/-- Likewise for closed terms used under two outer binders. -/
theorem evalD_lift00_closed {τ σ₁ σ₂ : Ty} (e : Term [] τ) (v₁ : Ty.interp σ₁)
    (v₂ : Ty.interp σ₂) : evalD e.lift0.lift0 (v₁, (v₂, ())) = evalD e () := by
  have h1 : evalD (e.lift0.lift0) (v₁, (v₂, ())) = evalD e.lift0 (v₁, ()) :=
    evalD_lift0 e.lift0 (v₁, ()) v₂
  rw [h1, evalD_lift0_closed e v₁]

/-! ### The category of types and lambda-definable functions -/

/-- A function between the interpretations of two types is *lambda-definable* if it is
the denotation of a closed lambda of the corresponding function type: this is the
appendix's choice of morphisms ("a lambda defines a function in Set"). -/
def LamDefinable (a b : Ty) (f : Ty.interp a → Ty.interp b) : Prop :=
  ∃ e : Term [] (.arrow a b), evalD e () = f

/-- The identity is lambda-definable: it is `λ (x : a). x`. -/
theorem LamDefinable_id (a : Ty) : LamDefinable a a id :=
  ⟨.lam .vz, rfl⟩

/-- Definable functions compose: `g ∘ f` is `λ (x : a). g (f x)` (the witnesses are
closed terms, so lifting them past the new binder is all that is needed). -/
theorem LamDefinable_comp {a b c : Ty} {f : Ty.interp a → Ty.interp b}
    {g : Ty.interp b → Ty.interp c} (hf : LamDefinable a b f) (hg : LamDefinable b c g) :
    LamDefinable a c (g ∘ f) := by
  obtain ⟨e₁, rfl⟩ := hf
  obtain ⟨e₂, rfl⟩ := hg
  refine ⟨.lam (.app e₂.lift0 (.app e₁.lift0 .vz)), ?_⟩
  funext v
  show (evalD e₂.lift0 (v, ())) ((evalD e₁.lift0 (v, ())) v) = (evalD e₂ ()) ((evalD e₁ ()) v)
  rw [evalD_lift0_closed e₂ v, evalD_lift0_closed e₁ v]

/-- The category of the post's type system: objects are types and a morphism `a ⟶ b` is
a *lambda-definable* function `⟦a⟧ → ⟦b⟧`, i.e. the post's lambdas with the appendix's
extensional notion of equality. -/
instance : Category Ty where
  Hom a b := { f : Ty.interp a → Ty.interp b // LamDefinable a b f }
  id a := ⟨id, LamDefinable_id a⟩
  comp {a b c} f g := ⟨g.1 ∘ f.1, LamDefinable_comp f.2 g.2⟩

/-- Hom-extensionality: definable functions are equal as morphisms as soon as they are
equal as functions. -/
@[ext] theorem lamHom_ext {a b : Ty} (f g : a ⟶ b) (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

theorem lam_comp_apply {a b c : Ty} (f : a ⟶ b) (g : b ⟶ c) (x : Ty.interp a) :
    (f ≫ g).1 x = g.1 (f.1 x) := rfl

/-- Hom equalities in the category of types can be applied pointwise. -/
theorem lam_hom_apply_eq {x y : Ty} {f g : x ⟶ y} (h : f = g) (v : Ty.interp x) :
    f.1 v = g.1 v := congrFun (congrArg (fun k : x ⟶ y => k.1) h) v

/-- Function extensionality for values of arrow type. -/
theorem lam_funext_arrow {a c : Ty} {f g : Ty.interp (Ty.arrow a c)}
    (h : ∀ x, f x = g x) : f = g := funext h

/-- Surjective pairing for values of product type. -/
theorem lam_prod_eta {a b : Ty} (p : Ty.interp (Ty.prod a b)) : p = (p.1, p.2) :=
  Prod.eta p

/-- **`unit` is a terminal object** (the post's claim 3): from every type there is exactly
one morphism to `unit`, `λ (x : τ). ()` — uniqueness holds because *every* function to
`Unit` is `fun _ => ()`. -/
def lamTerminal : IsTerminal (Ty.unit : Ty) :=
  IsTerminal.ofUniqueHom
    (fun _ => ⟨fun _ => (), ⟨.lam .unit, rfl⟩⟩)
    (fun _ m => lamHom_ext m _ fun _ => rfl)

/-- The projections `λ (p : a × b). p.L` and `λ (p : a × b). p.R`. -/
def lamFst (a b : Ty) : Ty.prod a b ⟶ a := ⟨fun p => p.1, ⟨.lam (.projL .vz), rfl⟩⟩
def lamSnd (a b : Ty) : Ty.prod a b ⟶ b := ⟨fun p => p.2, ⟨.lam (.projR .vz), rfl⟩⟩

/-- **Binary products** (the post's claim 4): `a × b` with the two projections is a
product cone. The pairing of `f : s ⟶ a` and `g : s ⟶ b` is
`λ (x : s). (f x, g x)`, and it is unique because every function into a product is
determined by its components. -/
def lamBinaryFanIsLimit (a b : Ty) : IsLimit (BinaryFan.mk (lamFst a b) (lamSnd a b)) :=
  Fan.IsLimit.mk _
    (fun s => ⟨fun x => ((s.proj WalkingPair.left).1 x, (s.proj WalkingPair.right).1 x), by
      obtain ⟨e₁, he₁⟩ := (s.proj WalkingPair.left).2
      obtain ⟨e₂, he₂⟩ := (s.proj WalkingPair.right).2
      refine ⟨.lam (.pair (.app e₁.lift0 .vz) (.app e₂.lift0 .vz)), ?_⟩
      funext x
      have p1 := congrFun he₁ x
      have p2 := congrFun he₂ x
      show ((evalD e₁.lift0 (x, ())) x, (evalD e₂.lift0 (x, ())) x) = _
      rw [evalD_lift0_closed e₁ x, evalD_lift0_closed e₂ x, p1, p2]⟩)
    (by
      intro s j
      rcases j with _ | _
      · apply lamHom_ext; intro x; rfl
      · apply lamHom_ext; intro x; rfl)
    (by
      intro s m hm
      apply lamHom_ext
      intro x
      have p1 := lam_hom_apply_eq (hm WalkingPair.left) x
      have p2 := lam_hom_apply_eq (hm WalkingPair.right) x
      show m.1 x = ((s.proj WalkingPair.left).1 x, (s.proj WalkingPair.right).1 x)
      exact Prod.ext p1 p2)

/-- **The post's `- × a` functor** (claim 4: types are ×-closed). -/
@[reducible] def lamProdFunctor (a : Ty) : Ty ⥤ Ty where
  obj b := .prod a b
  map {b c} f := ⟨fun p => (p.1, f.1 p.2), by
    obtain ⟨e, he⟩ := f.2
    refine ⟨.lam (.pair (.projL .vz) (.app e.lift0 (.projR .vz))), ?_⟩
    funext p
    show (p.1, evalD e.lift0 (p, ()) p.2) = _
    rw [evalD_lift0_closed e p, ← he]⟩
  map_id := by
    intro b
    apply lamHom_ext
    intro p
    exact (Prod.eta p).symm
  map_comp := by
    intro b c d f g
    apply lamHom_ext
    intro p
    rfl

/-- **The post's exponential functor `- ^ a`**: `b ^ a = a → b`. -/
@[reducible] def lamExpFunctor (a : Ty) : Ty ⥤ Ty where
  obj b := .arrow a b
  map {b c} f := ⟨fun g x => f.1 (g x), by
    obtain ⟨e, he⟩ := f.2
    refine ⟨.lam (.lam (.app e.lift0.lift0 (.app (.vs .vz) .vz))), ?_⟩
    funext g
    funext x
    show evalD e.lift0.lift0 (x, (g, ())) (g x) = _
    rw [evalD_lift00_closed e x g, ← he]⟩
  map_id := by
    intro b
    apply lamHom_ext
    intro g
    rfl
  map_comp := by
    intro b c d f g
    apply lamHom_ext
    intro h
    rfl

/-- Currying a definable function, via the term `λ (b). λ (a). f (a, b)`. -/
def lamCurry {a b c : Ty} (f : Ty.prod a b ⟶ c) : b ⟶ Ty.arrow a c :=
  ⟨fun y x => f.1 (x, y), by
    obtain ⟨e, he⟩ := f.2
    refine ⟨.lam (.lam (.app e.lift0.lift0 (.pair .vz (.vs .vz)))), ?_⟩
    funext y
    apply lam_funext_arrow
    intro x
    show evalD e.lift0.lift0 (x, (y, ())) (x, y) = _
    rw [evalD_lift00_closed e x y, ← he]⟩

@[simp] theorem lamCurry_val {a b c : Ty} (f : Ty.prod a b ⟶ c) (y x) :
    (lamCurry f).1 y x = f.1 (x, y) := rfl

/-- Uncurrying a definable function, via the term `λ (p). g p.R p.L`. -/
def lamUncurry {a b c : Ty} (g : b ⟶ Ty.arrow a c) : Ty.prod a b ⟶ c :=
  ⟨fun p => g.1 p.2 p.1, by
    obtain ⟨e, he⟩ := g.2
    refine ⟨.lam (.app (.app e.lift0 (.projR .vz)) (.projL .vz)), ?_⟩
    funext p
    show evalD e.lift0 (p, ()) p.2 p.1 = _
    rw [evalD_lift0_closed e p, ← he]⟩

@[simp] theorem lamUncurry_val {a b c : Ty} (g : b ⟶ Ty.arrow a c) (p) :
    (lamUncurry g).1 p = g.1 p.2 p.1 := rfl

/-- **The currying adjunction `- × a ⊣ - ^ a`** (the post's claim 5 / property 3):
`(a × b ⟶ c) ≃ (b ⟶ a → c)`. -/
noncomputable def lamAdjunction (a : Ty) : lamProdFunctor a ⊣ lamExpFunctor a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun b c =>
        { toFun := fun f => lamCurry f
          invFun := fun g => lamUncurry g
          left_inv := by
            intro f
            apply lamHom_ext
            intro p
            show (lamCurry f).1 p.2 p.1 = f.1 p
            exact congrArg (fun q => f.1 q) (lam_prod_eta p).symm
          right_inv := by
            intro g
            apply lamHom_ext
            intro y
            show (lamCurry (lamUncurry g)).1 y = g.1 y
            exact lam_funext_arrow (a := a) (c := c) (fun x => rfl) }
      homEquiv_naturality_left_symm := by
        intro b' b c k g
        apply lamHom_ext
        intro p
        rfl
      homEquiv_naturality_right := by
        intro b c c' f k
        apply lamHom_ext
        intro y
        exact lam_funext_arrow (a := a) (c := c') (fun x => rfl) }


/-! ## Linear types

For the linear calculus we use *named* variables (as the post does): the linear rules
split the context by disjoint union, which is not stable under de Bruijn index shifting. -/

/-- Variables (for the named syntax). -/
abbrev Var := ℕ

/-- The named-term grammar of the post: the simply typed calculus of the first section,
plus the `unpack p as (l, r) in e` and `discard u in e` forms of the linear extension.
The projections `e.L` / `e.R` are dropped in the linear system (the post replaces them by
`unpack`); we keep the constructor, it is simply not linearly typable. -/
inductive Tm : Type where
  | var (x : Var)
  | num (n : ℤ)
  | binop (op : BinOp) (e₁ e₂ : Tm)
  | lam (x : Var) (a : Ty) (body : Tm)
  | app (e₁ e₂ : Tm)
  | unit
  | pair (e₁ e₂ : Tm)
  | proj (e : Tm)
  | unpack (l r : Var) (body scrut : Tm)
  | discard (u e : Tm)

/-- The linear typing judgment of the post (T-Num-Linear, T-Binop-Linear, T-App-Linear,
T-Var-Linear, T-Unit-Linear, T-Pair-Linear, T-Unpack, T-Discard), plus the function
introduction rule T-Lam-Linear, which the post uses but never states. Contexts are lists
of variable/type pairs, and `Γ₁ ++ Γ₂` is the post's "disjoint union" of contexts: each
rule consumes its context exactly once, so every variable is used exactly once. -/
inductive Lin : List (Var × Ty) → Tm → Ty → Prop where
  | num (n : ℤ) : Lin [] (.num n) Ty.int
  | binop (op : BinOp) {Γ₁ Γ₂ e₁ e₂} (D₁ : Lin Γ₁ e₁ Ty.int) (D₂ : Lin Γ₂ e₂ Ty.int) :
      Lin (Γ₁ ++ Γ₂) (.binop op e₁ e₂) Ty.int
  | var {x τ} : Lin [(x, τ)] (.var x) τ
  | lam {x Γ τ₁ τ₂ e} (D : Lin ((x, τ₁) :: Γ) e τ₂) :
      Lin Γ (.lam x τ₁ e) (.arrow τ₁ τ₂)
  | app {Γ₁ Γ₂ τ₁ τ₂ f a} (D₁ : Lin Γ₁ f (.arrow τ₁ τ₂)) (D₂ : Lin Γ₂ a τ₁) :
      Lin (Γ₁ ++ Γ₂) (.app f a) τ₂
  | unit : Lin [] .unit Ty.unit
  | pair {Γ₁ Γ₂ e₁ e₂ τ₁ τ₂} (D₁ : Lin Γ₁ e₁ τ₁) (D₂ : Lin Γ₂ e₂ τ₂) :
      Lin (Γ₁ ++ Γ₂) (.pair e₁ e₂) (.prod τ₁ τ₂)
  | unpack {l r Γ₁ Γ₂ p e τL τR τ} (D₁ : Lin Γ₁ p (.prod τL τR))
      (D₂ : Lin ((l, τL) :: (r, τR) :: Γ₂) e τ) :
      Lin (Γ₁ ++ Γ₂) (.unpack l r e p) τ
  | discard {Γ₁ Γ₂ u e τ} (D₁ : Lin Γ₁ u Ty.unit) (D₂ : Lin Γ₂ e τ) :
      Lin (Γ₁ ++ Γ₂) (.discard u e) τ

/-! ### Inversion lemmas -/

/-- The linear variable rule uses exactly one variable. -/
theorem lin_var_inv {Γ x τ} (D : Lin Γ (.var x) τ) : Γ = [(x, τ)] := by
  cases D; rfl

/-- Inverting the linear pair rule splits the context. -/
theorem lin_pair_inv {Γ e₁ e₂ τ} (D : Lin Γ (.pair e₁ e₂) τ) :
    ∃ τ₁ τ₂ Γ₁ Γ₂, τ = .prod τ₁ τ₂ ∧ Γ = Γ₁ ++ Γ₂ ∧ Lin Γ₁ e₁ τ₁ ∧ Lin Γ₂ e₂ τ₂ := by
  cases D with
  | pair D₁ D₂ => exact ⟨_, _, _, _, rfl, rfl, D₁, D₂⟩

/-- Inverting the linear lambda rule. -/
theorem lin_lam_inv {Γ x a e τ} (D : Lin Γ (.lam x a e) τ) :
    ∃ τ₂, τ = .arrow a τ₂ ∧ Lin ((x, a) :: Γ) e τ₂ := by
  cases D with
  | lam D => exact ⟨_, rfl, D⟩

/-- Inverting the linear application rule. -/
theorem lin_app_inv {Γ f a τ} (D : Lin Γ (.app f a) τ) :
    ∃ τ₁ Γ₁ Γ₂, Γ = Γ₁ ++ Γ₂ ∧ Lin Γ₁ f (.arrow τ₁ τ) ∧ Lin Γ₂ a τ₁ := by
  cases D with
  | app D₁ D₂ => exact ⟨_, _, _, rfl, D₁, D₂⟩

/-- If a list splits as `Γ₁ ++ Γ₂ = [a]` then one side is `[a]` and the other empty. -/
theorem append_eq_singleton {α : Type} {Γ₁ Γ₂ : List α} {a : α} (h : Γ₁ ++ Γ₂ = [a]) :
    Γ₁ = [a] ∧ Γ₂ = [] ∨ Γ₁ = [] ∧ Γ₂ = [a] := by
  cases Γ₁ with
  | nil => exact Or.inr ⟨rfl, by simpa using h⟩
  | cons b t =>
      simp only [List.cons_append] at h
      injection h with h₁ h₂
      subst h₁
      simp at h₂
      obtain ⟨rfl, rfl⟩ := h₂
      exact Or.inl ⟨rfl, rfl⟩

/-! ### No copying -/

/-- **Example (`ex:linear-no-copy`)**: the function `λ (x : int). (x, x)` does not
typecheck in the linear type system: the pair rule splits `{x : int}` into two halves,
and the variable rule needs all of `{x : int}` in *one* half. -/
theorem linear_no_copy :
    ¬ Lin [] (.lam 0 Ty.int (.pair (.var 0) (.var 0))) (.arrow Ty.int (.prod Ty.int Ty.int)) := by
  intro D
  obtain ⟨τ₂, hτ, D⟩ := lin_lam_inv D
  injection hτ with _ heq
  subst heq
  obtain ⟨τ₁', τ₂', Γ₁, Γ₂, hτ', hsplit, D₁, D₂⟩ := lin_pair_inv D
  injection hτ' with h1 h2
  subst h1
  subst h2
  rcases append_eq_singleton hsplit.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (lin_var_inv D₂) (by simp)
  · exact absurd (lin_var_inv D₁) (by simp)

/-! ### The order measure: the post's Lemma and Proposition

The post defines the *order* of a type, `ord(unit) = 0`, `ord(int) = 1`,
`ord(τ_arg → τ_ret) = ord(τ_ret)`, `ord(τ_L × τ_R) = ord(τ_L) + ord(τ_R)`, and its sum
over a context, and claims:

* **Lemma (`lem:linear-ord`)**: if `Γ ⊢ e : τ` typechecks and `ord(τ) = 0`, then
  `ord(Γ) = 0`;
* **Proposition (`prop:linear-no-ccc`)**: hence, by inverting `(T-Lam)`, no function
  type `τ → unit` with `ord(τ) > 0` is constructible, so `unit` is not a terminal object
  of `𝓛` and `(𝓛, ×, unit)` is not a CCC.

(Unlike the previous draft, the statement is now correctly relativized to the pure
calculus: the post assumes there are no primitives such as `read`/`write`, and our
`Lin` indeed has none.)

Both claims are nevertheless **false** as stated, and they fail for the same reason: an
`int` can be fed to a function *variable*. The posted proof of the Lemma descends along
the derivation, and in the `(T-App-Linear)` case with `ord(τ_arg) > 0` it invokes
`(T-Lam)` on `Γ₁ ⊢ e_lam : τ_arg → τ` — but that is only possible when `e_lam` is a
lambda abstraction; it can equally be a *variable* (or an application, or an
`unpack`), and then the descent gets stuck:

* `lem_linear_ord_derivation` / `lem_linear_ord_false`: `g x : unit` is derivable in
  the context `g : int → unit, x : int` of order 1, while `ord(unit) = 0`;
* `prop_linear_no_ccc_derivation` / `prop_linear_no_ccc_false`: the *closed* term
  `λ (p : (int → unit) × int). unpack p as (f, i) in f i` constructs a morphism into
  `unit` from the type `(int → unit) × int`, whose order is `1 > 0`.

What survives:

* for *first-order* derivations (no `lam`, no `app`) the broken case cannot arise and
  the Lemma is true: `lemma_linear_ord_firstOrder` (whence
  `prop_linear_no_ccc_firstOrder`: no closed first-order `int → unit`);
* the terminality conclusion itself — there is no closed (arbitrary) linear function
  `int → unit` — is still true, and is proved below via the *phase semantics*
  (`lin_phase`, `no_closed_int_arrow_unit`), not via the Lemma; the posted proof, going
  through the false Lemma, does not establish it. The *balance law* (`lin_bal`) is the
  numerical shadow of the same argument: it shows the last remaining leak is exactly
  `binop` merging (`#binops = #literals + 1` for any witness), so no binop-free witness
  exists either (`no_binop_free_int_arrow_unit`).
-/

/-- The order of a type (the post's `ord`): `unit ↦ 0`, `int ↦ 1`,
`τ_arg → τ_ret ↦ ord(τ_ret)`, `τ_L × τ_R ↦ ord(τ_L) + ord(τ_R)`. An arrow contributes
only its codomain (an `int` in the domain can be annihilated by applying the function to
an argument). -/
def Ty.ord : Ty → ℕ
  | .int => 1
  | .unit => 0
  | .prod a b => a.ord + b.ord
  | .arrow _ b => b.ord

/-- The order of a context: the sum of the orders of its entries. -/
def ordCtx : List (Var × Ty) → ℕ
  | [] => 0
  | (_, τ) :: Γ => τ.ord + ordCtx Γ

/-- Orders add over context concatenation (the post's contexts are disjoint unions). -/
theorem ordCtx_append (Γ₁ Γ₂ : List (Var × Ty)) :
    ordCtx (Γ₁ ++ Γ₂) = ordCtx Γ₁ + ordCtx Γ₂ := by
  induction Γ₁ with
  | nil => simp [ordCtx]
  | cons x Γ IH => simp only [List.cons_append, ordCtx, IH]; omega

/-- The derivation witnessing the failure of the post's Lemma: `g x : unit` in the
context `g : int → unit, x : int`. The `(T-App-Linear)` case of the posted descent
would have to invert `(T-Lam)` on `Γ₁ ⊢ g : int → unit`, but `g` is a variable, not a
lambda abstraction. -/
theorem lem_linear_ord_derivation :
    Lin [(0, .arrow Ty.int Ty.unit), (1, Ty.int)] (.app (.var 0) (.var 1)) Ty.unit :=
  Lin.app Lin.var Lin.var

/-- **The post's Lemma (`lem:linear-ord`) is false**: the judgment above typechecks,
`ord(unit) = 0`, yet the context has order `1`. -/
theorem lem_linear_ord_false :
    ¬ ∀ (Γ : List (Var × Ty)) (e : Tm) (τ : Ty), Lin Γ e τ → τ.ord = 0 → ordCtx Γ = 0 := by
  intro h
  have h1 := h [(0, .arrow Ty.int Ty.unit), (1, Ty.int)] (.app (.var 0) (.var 1)) Ty.unit
    lem_linear_ord_derivation (by simp [Ty.ord])
  simp [ordCtx, Ty.ord] at h1

/-- The derivation witnessing the failure of the post's Proposition: the **closed** term
`λ (p : (int → unit) × int). unpack p as (f, i) in f i`, a morphism from
`(int → unit) × int` to `unit`. -/
theorem prop_linear_no_ccc_derivation :
    Lin [] (.lam 0 (.prod (.arrow Ty.int Ty.unit) Ty.int)
          (.unpack 1 2 (.app (.var 1) (.var 2)) (.var 0)))
        (.arrow (.prod (.arrow Ty.int Ty.unit) Ty.int) Ty.unit) :=
  Lin.lam (Lin.unpack Lin.var (Lin.app Lin.var Lin.var))

/-- **The post's Proposition (`prop:linear-no-ccc`) is false as stated** ("we can't
construct the type `τ → unit` if `ord(τ) > 0`"): for `τ = (int → unit) × int`, whose
order is `1`, the closed term above is such a function. (The proposition's *conclusion*
— `unit` is not terminal, so `𝓛` is not a CCC — is still true, since there is no closed
`int → unit` either; see the discussion above and
`prop_linear_no_ccc_firstOrder`.) -/
theorem prop_linear_no_ccc_false :
    ¬ ∀ (τ : Ty), 0 < τ.ord → ¬ ∃ e : Tm, Lin [] e (.arrow τ Ty.unit) := by
  intro h
  exact h (.prod (.arrow Ty.int Ty.unit) Ty.int) (by decide)
    ⟨_, prop_linear_no_ccc_derivation⟩

/-- `true` on the first-order terms: those containing no lambda and no application. -/
def Tm.fo : Tm → Bool
  | .var _ | .num _ | .unit => true
  | .binop _ e₁ e₂ => e₁.fo && e₂.fo
  | .lam _ _ _ | .app _ _ => false
  | .pair e₁ e₂ => e₁.fo && e₂.fo
  | .proj e => e.fo
  | .unpack _ _ e p => e.fo && p.fo
  | .discard u e => u.fo && e.fo

/-- The number of integer literals of a term (recursing under all binders and through
applications — they are all part of the derivation). -/
def Tm.lits : Tm → ℕ
  | .num _ => 1
  | .binop _ e₁ e₂ => e₁.lits + e₂.lits
  | .lam _ _ e => e.lits
  | .app e₁ e₂ => e₁.lits + e₂.lits
  | .pair e₁ e₂ => e₁.lits + e₂.lits
  | .proj e => e.lits
  | .unpack _ _ e p => e.lits + p.lits
  | .discard u e => u.lits + e.lits
  | .var _ | .unit => 0

/-- The number of `binop` nodes of a term. -/
def Tm.bd : Tm → ℕ
  | .binop _ e₁ e₂ => e₁.bd + e₂.bd + 1
  | .lam _ _ e => e.bd
  | .app e₁ e₂ => e₁.bd + e₂.bd
  | .pair e₁ e₂ => e₁.bd + e₂.bd
  | .proj e => e.bd
  | .unpack _ _ e p => e.bd + p.bd
  | .discard u e => u.bd + e.bd
  | .var _ | .num _ | .unit => 0

/-- **The post's Lemma (`lem:linear-ord`), first-order case**: if a *first-order* term
has a type with order 0, then its context has order 0 too (and the term contains no
integer literal). This is the strongest form of the post's claim that survives: the
`(T-App-Linear)` case — the only broken case of the posted descent — never arises for
first-order derivations, and every other case goes through (in particular `(T-Unpack)`
and `(T-Discard)` reduce as the post says). -/
theorem lemma_linear_ord_firstOrder {Γ e τ} (D : Lin Γ e τ) :
    τ.ord = 0 → e.fo = true → ordCtx Γ = 0 ∧ e.lits = 0 := by
  induction D with
  | num n => intro hτ _; simp [Ty.ord] at hτ
  | binop op D₁ D₂ _ _ => intro hτ _; simp [Ty.ord] at hτ
  | var => intro hτ _; exact ⟨by simp [ordCtx, hτ], rfl⟩
  | lam D IH => intro _ hfo; simp [Tm.fo] at hfo
  | app D₁ D₂ _ _ => intro _ hfo; simp [Tm.fo] at hfo
  | unit => intro _ _; exact ⟨rfl, rfl⟩
  | pair D₁ D₂ IH₁ IH₂ =>
      intro hτ hfo
      simp only [Ty.ord, Nat.add_eq_zero_iff] at hτ
      simp only [Tm.fo, Bool.and_eq_true] at hfo
      obtain ⟨h₁, l₁⟩ := IH₁ hτ.1 hfo.1
      obtain ⟨h₂, l₂⟩ := IH₂ hτ.2 hfo.2
      exact ⟨by simp [ordCtx_append, h₁, h₂], by simp [Tm.lits, l₁, l₂]⟩
  | unpack D₁ D₂ IH₁ IH₂ =>
      intro hτ hfo
      simp only [Tm.fo, Bool.and_eq_true] at hfo
      obtain ⟨h₂, l₂⟩ := IH₂ hτ hfo.1
      simp only [ordCtx, Nat.add_eq_zero_iff] at h₂
      obtain ⟨h₁, l₁⟩ := IH₁ (by simp only [Ty.ord]; omega) hfo.2
      exact ⟨by simp [ordCtx_append, h₁, h₂.2], by simp [Tm.lits, l₁, l₂]⟩
  | discard D₁ D₂ IH₁ IH₂ =>
      intro hτ hfo
      simp only [Tm.fo, Bool.and_eq_true] at hfo
      obtain ⟨h₁, l₁⟩ := IH₁ rfl hfo.1
      obtain ⟨h₂, l₂⟩ := IH₂ hτ hfo.2
      exact ⟨by simp [ordCtx_append, h₁, h₂], by simp [Tm.lits, l₁, l₂]⟩

/-- **The post's Proposition (`prop:linear-no-ccc`), first-order case**: there is no
closed linear function `int → unit` with a first-order body: inverting `(T-Lam)` would
give `x : int ⊢ e : unit` with `x : int` of order 1, contradicting
`lemma_linear_ord_firstOrder`. -/
theorem prop_linear_no_ccc_firstOrder (e : Tm) (hfo : e.fo = true) :
    ¬ Lin [] (.lam 0 Ty.int e) (.arrow Ty.int Ty.unit) := by
  intro D
  obtain ⟨τ₂, hτ, D⟩ := lin_lam_inv D
  injection hτ with _ heq
  subst heq
  obtain ⟨h, _⟩ := lemma_linear_ord_firstOrder D rfl hfo
  simp only [ordCtx, Ty.ord, Nat.add_zero, Nat.one_ne_zero] at h

/-! ### The balance law

The post's *conclusion* — `(ℒ, ×, unit)` is not a CCC because `unit` is not a terminal
object — is true: there is no closed linear function `int → unit` at all. The proof is
the phase semantics of the next subsection; here we first record the exact *numerical*
conserved quantity behind it, formalizable by a straightforward induction: -/

/-- The **balance** of a type: visible `int` atoms count positively, and the domain of
an arrow negatively — a function of type `τ₁ → τ₂` has to be fed a `τ₁`-value, of
balance `bal τ₁`, before it yields its `τ₂`-result (which it then returns with
interest). Balance is *conserved* by the linear rules; only `binop` leaks it, by merging
two `int` values into one. -/
def Ty.bal : Ty → ℤ
  | .int => 1
  | .unit => 0
  | .prod a b => a.bal + b.bal
  | .arrow a b => b.bal - a.bal

/-- The balance of a context. -/
def balCtx : List (Var × Ty) → ℤ
  | [] => 0
  | (_, τ) :: Γ => τ.bal + balCtx Γ

@[simp] theorem balCtx_append (Γ₁ Γ₂ : List (Var × Ty)) :
    balCtx (Γ₁ ++ Γ₂) = balCtx Γ₁ + balCtx Γ₂ := by
  induction Γ₁ with
  | nil => simp [balCtx]
  | cons x Γ IH => simp only [List.cons_append, balCtx, IH]; omega

/-- **The balance law**: every linear judgment `Γ ⊢ e : τ` satisfies
`balance(Γ) + #literals(e) = balance(τ) + #binops(e)`.

A literal creates one unit of balance and a `binop` destroys exactly one (it merges two
`int` values, of balance `1` each, into one); every other rule — including `λ`, whose
domain balance is subtracted exactly as an application later adds it back — is balanced.
This is the sharpest *numerical* necessary condition for a closed `int → unit` witness:
it forces `#binops = #literals + 1` (`lin_arrow_unit_balance`), so the `int` atom can
never be destroyed by lambdas, applications, pairs, unpacks and discards alone. -/
theorem lin_bal {Γ e τ} (D : Lin Γ e τ) :
    balCtx Γ + (e.lits : ℤ) = τ.bal + (e.bd : ℤ) := by
  induction D with
  | num n => rfl
  | unit => rfl
  | var => simp [balCtx, Tm.lits, Tm.bd]
  | binop op D₁ D₂ IH₁ IH₂ =>
      simp only [balCtx_append, Tm.lits, Tm.bd, Ty.bal] at IH₁ IH₂ ⊢
      omega
  | pair D₁ D₂ IH₁ IH₂ =>
      simp only [balCtx_append, Tm.lits, Tm.bd, Ty.bal] at IH₁ IH₂ ⊢
      omega
  | lam D IH =>
      simp only [balCtx, Tm.lits, Tm.bd, Ty.bal] at IH ⊢
      omega
  | app D₁ D₂ IH₁ IH₂ =>
      simp only [balCtx_append, Tm.lits, Tm.bd, Ty.bal] at IH₁ IH₂ ⊢
      omega
  | unpack D₁ D₂ IH₁ IH₂ =>
      simp only [balCtx_append, balCtx, Tm.lits, Tm.bd, Ty.bal] at IH₁ IH₂ ⊢
      omega
  | discard D₁ D₂ IH₁ IH₂ =>
      simp only [balCtx_append, Tm.lits, Tm.bd, Ty.bal] at IH₁ IH₂ ⊢
      omega

/-- Any linear judgment `{x : int} ⊢ e : unit` — the body of a candidate closed
`int → unit` function — must contain exactly one more `binop` than integer literals:
the single `int` atom supplied by the context can only leave the system through merges. -/
theorem lin_unit_balance (e : Tm) (h : Lin [(0, Ty.int)] e Ty.unit) :
    (e.bd : ℤ) = (e.lits : ℤ) + 1 := by
  have hb := lin_bal h
  simp only [balCtx, Ty.bal] at hb
  omega

/-- Hence any *closed* linear function `int → unit` satisfies the same law. -/
theorem lin_arrow_unit_balance (e : Tm) (h : Lin [] e (.arrow Ty.int Ty.unit)) :
    (e.bd : ℤ) = (e.lits : ℤ) + 1 := by
  have hb := lin_bal h
  simp only [balCtx, Ty.bal] at hb
  omega

/-- **Corollary**: there is no binop-free closed linear function `int → unit` —
lambdas, applications, pairs, unpacks and discards alone cannot consume the `int`
atom. -/
theorem no_binop_free_int_arrow_unit {e : Tm} (hbd : e.bd = 0) :
    ¬ Lin [] e (.arrow Ty.int Ty.unit) := by
  intro h
  have hb := lin_arrow_unit_balance e h
  omega

/-- Likewise there is no binop-free `{x : int} ⊢ e : unit`. -/
theorem no_binop_free_unit {e : Tm} (hbd : e.bd = 0) : ¬ Lin [(0, Ty.int)] e Ty.unit := by
  intro h
  have hb := lin_unit_balance e h
  omega

/-! ### The phase semantics: no closed linear `int → unit`

Fittingly, the missing ingredient is exactly what the post's opening quote advertises:
a *denotational model* of the linear calculus. Take the phase space given by the free
commutative monoid on one generator (`ℕ` under addition) with falsity set `{0}`. Its
facts are exactly the three sets `∅ ⊆ {0} ⊆ ℕ`; `X⊥` swaps `∅` and `ℕ` (and fixes
`{0}`); the tensor of facts is the pointwise sum, for which `∅` is absorbing, `{0}` is
neutral and `ℕ` absorbs `{0}`; and the linear implication is `(A ⊗ B⊥)⊥`. Interpreting

* `unit ↦ {0}`, `int ↦ ℕ`, `τ₁ × τ₂ ↦ sum`, `τ₁ → τ₂ ↦ (τ₁ ⊗ τ₂⊥)⊥`,

every rule of the linear judgment is sound (`lin_phase`: the phase of the context is
below the phase of the type), while `int → unit ↦ ∅`. Hence a closed linear
`int → unit` would put `{0} ⊆ ∅`, which is absurd — and likewise for every type whose
phase is `ℕ` (a "live" `int` atom): this is the correct form of the post's
Proposition. Note the model is not degenerate: the counterexample type
`(int → unit) × int → unit` of `prop_linear_no_ccc_false` has phase `ℕ` (consistent
with its closed inhabitant), while its domain `(int → unit) × int` has phase `∅`.
-//-- The three facts of the phase space: `∅`, `{0}` and `ℕ`, with inclusion
`z ≤ e ≤ t` (`Ph.le`), pointwise sum `Ph.mul`, dual `X⊥ = Ph.dual` (which swaps `∅` and
`ℕ`) and linear implication `Ph.imp a b = (a ⊗ b⊥)⊥`. -/
inductive Ph : Type where
  | z : Ph
  | e : Ph
  | t : Ph

namespace Ph

/-- Inclusion of facts: `∅ ⊆ {0} ⊆ ℕ`. -/
def le : Ph → Ph → Prop
  | .z, _ => True
  | .e, .e | .e, .t | .t, .t => True
  | _, _ => False

/-- The tensor (pointwise sum) of facts: `∅` is absorbing, `{0}` is neutral, `ℕ` absorbs
`{0}` but not `∅` (since `ℕ + ∅ = ∅`). -/
def mul : Ph → Ph → Ph
  | .z, _ => .z
  | .e, b => b
  | _, .z => .z
  | a, .e => a
  | _, _ => .t

/-- The dual fact `X⊥`: swaps `∅` and `ℕ`, fixes `{0}`. -/
def dual : Ph → Ph
  | .z => .t
  | .e => .e
  | .t => .z

/-- Linear implication `A ⊸ B = (A ⊗ B⊥)⊥`. -/
def imp (a b : Ph) : Ph := (mul a (dual b)).dual

theorem le_refl (a : Ph) : a.le a := by cases a <;> trivial

theorem le_top (a : Ph) : a.le .t := by cases a <;> trivial

theorem le_trans {a b c : Ph} (h₁ : a.le b) (h₂ : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp_all [Ph.le]

theorem mul_comm (a b : Ph) : a.mul b = b.mul a := by cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : Ph) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_e (a : Ph) : a.mul .e = a := by cases a <;> rfl

/-- Tensor is monotone. -/
theorem mul_le {a b c d : Ph} (h₁ : a.le b) (h₂ : c.le d) : (a.mul c).le (b.mul d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Ph.le, Ph.mul]

/-- Currying: if `a ⊗ x ≤ b` then `x ≤ a ⊸ b`. -/
theorem le_imp_of_mul_le {a x b : Ph} (h : (a.mul x).le b) : x.le (a.imp b) := by
  cases a <;> cases x <;> cases b <;> simp_all [Ph.le, Ph.mul, Ph.dual, Ph.imp]

/-- Application: if `x ≤ a ⊸ b` and `y ≤ a` then `x ⊗ y ≤ b`. -/
theorem mul_le_mul {a b x y : Ph} (h₁ : x.le (a.imp b)) (h₂ : y.le a) : (x.mul y).le b := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [Ph.le, Ph.mul, Ph.dual, Ph.imp]

/-- Cut: if `x ≤ c` and `c ⊗ y ≤ d` then `x ⊗ y ≤ d`. -/
theorem mul_le_of_le_mul {c x d y : Ph} (h₁ : x.le c) (h₂ : (c.mul y).le d) :
    (x.mul y).le d :=
  le_trans (mul_le h₁ (le_refl y)) h₂

/-- Discarding a unit-typed thing: if `x ≤ {0}` then `x ⊗ y ≤ y`. -/
theorem mul_le_of_le_e {x y : Ph} (h : x.le .e) : (x.mul y).le y := by
  cases x <;> cases y <;> simp_all [Ph.le, Ph.mul]

end Ph

/-- The phase interpretation of types: `unit ↦ {0}`, `int ↦ ℕ`, products are summed,
functions are `τ₁ ⊗ τ₂⊥ ⊥`. -/
def Ty.ph : Ty → Ph
  | .unit => .e
  | .int => .t
  | .prod a b => (a.ph).mul (b.ph)
  | .arrow a b => (a.ph).imp (b.ph)

/-- The phase of a context: the sum of the phases of its entries (`{0}` for the empty
context). -/
def phCtx : List (Var × Ty) → Ph
  | [] => .e
  | (_, τ) :: Γ => (τ.ph).mul (phCtx Γ)

theorem phCtx_append (Γ₁ Γ₂ : List (Var × Ty)) :
    phCtx (Γ₁ ++ Γ₂) = (phCtx Γ₁).mul (phCtx Γ₂) := by
  induction Γ₁ with
  | nil => rfl
  | cons x Γ IH => simp only [List.cons_append, phCtx, IH, Ph.mul_assoc]

/-- **Soundness of the phase semantics**: every linear judgment `Γ ⊢ e : τ` satisfies
`phase(Γ) ⊆ phase(τ)`. Each rule is checked against the finite lattice of facts. -/
theorem lin_phase {Γ e τ} (D : Lin Γ e τ) : (phCtx Γ).le (Ty.ph τ) := by
  induction D with
  | num n => exact Ph.le_top _
  | unit => exact Ph.le_refl _
  | var => simp only [phCtx, Ph.mul_e]; exact Ph.le_refl _
  | binop op D₁ D₂ IH₁ IH₂ => exact Ph.le_top _
  | pair D₁ D₂ IH₁ IH₂ =>
      rw [phCtx_append]; exact Ph.mul_le IH₁ IH₂
  | lam D IH => exact Ph.le_imp_of_mul_le IH
  | app D₁ D₂ IH₁ IH₂ =>
      rw [phCtx_append]; exact Ph.mul_le_mul IH₁ IH₂
  | unpack D₁ D₂ IH₁ IH₂ =>
      rw [phCtx_append]
      refine Ph.mul_le_of_le_mul IH₁ ?_
      simp only [Ty.ph, Ph.mul_assoc]
      exact IH₂
  | discard D₁ D₂ IH₁ IH₂ =>
      rw [phCtx_append]
      exact Ph.le_trans (Ph.mul_le_of_le_e IH₁) IH₂

/-- The corrected form of the post's Proposition: there is no closed linear function
`τ → unit` for any type whose phase is `ℕ` — any type carrying a *live* `int` atom
(the post's `ord(τ) > 0` is not the right condition: `(int → unit) × int` has order `1`
but phase `∅`, and `∅ → unit` exists, see `prop_linear_no_ccc_derivation`). -/
theorem no_live_phase_arrow_unit {τ : Ty} (hτ : τ.ph = Ph.t) (e : Tm) :
    ¬ Lin [] e (.arrow τ Ty.unit) := by
  intro D
  have h := lin_phase D
  simp only [phCtx, Ty.ph, hτ, Ph.imp, Ph.dual, Ph.mul, Ph.le] at h

/-- **The general no-closed-`int → unit` theorem**: there is no closed linear function
`int → unit` (whose phase is `∅`). Hence `unit` is not a terminal object of `ℒ` — there
are no morphisms `int ⟶ unit` at all — and the primitive-free `(ℒ, ×, unit)` is not a
cartesian closed category, as the post claims. -/
theorem no_closed_int_arrow_unit (e : Tm) : ¬ Lin [] e (.arrow Ty.int Ty.unit) :=
  no_live_phase_arrow_unit rfl e

/-- More generally, any type of phase `∅` is uninhabited. -/
theorem ph_z_uninhabited {τ : Ty} (hτ : τ.ph = Ph.z) (e : Tm) : ¬ Lin [] e τ := by
  intro D
  have h := lin_phase D
  rw [hτ] at h
  simp only [phCtx, Ph.le] at h

/-- The model is not degenerate: the counterexample function type
`(int → unit) × int → unit` has phase `ℕ` (it is inhabited,
`prop_linear_no_ccc_derivation`), while its domain has phase `∅`. -/
example : (Ty.arrow (Ty.prod (Ty.arrow Ty.int Ty.unit) Ty.int) Ty.unit).ph = Ph.t := rfl

example : (Ty.prod (Ty.arrow Ty.int Ty.unit) Ty.int).ph = Ph.z := rfl

/-- `int → unit` has phase `∅`: it is the smallest inhabited-looking type that the
model kills. -/
example : (Ty.arrow Ty.int Ty.unit).ph = Ph.z := rfl

/-! ### Summary of the primitive-free case

Assuming no primitives, the post's Proposition `prop:linear-no-ccc` is **true**, and now
fully formalized: `(ℒ, ×, unit)` is not a CCC because `unit` is not a terminal object —
there is no morphism `int → unit` (`no_closed_int_arrow_unit`), by soundness of the
phase semantics (`lin_phase`). But the post's own route to it fails:

* `lem_linear_ord_false`: its Lemma (`ord(τ) = 0` forces `ord(Γ) = 0`) is false;
* `prop_linear_no_ccc_false`: its stated obstruction (no `τ → unit` with `ord(τ) > 0`)
  is false — `(int → unit) × int → unit` exists;
* `no_live_phase_arrow_unit`: the *correct* obstruction is `phase(τ) = ℕ` instead of
  `ord(τ) > 0`;
* `prop_linear_no_ccc_firstOrder`, `no_binop_free_int_arrow_unit` and the balance law
  `lin_bal` give the elementary fragments: no first-order and no binop-free witness,
  and `#binops = #literals + 1` for any hypothetical one.
-/

/-! ## Monoidal categories

The post's definition of a monoidal category (a bifunctor `⊗`, unitors `λ` and `ρ` that
are natural isomorphisms, an associator `α` satisfying the pentagon and the triangle) is
Mathlib's `MonoidalCategory`; its symmetric version acknowledges the remaining hexagon
and symmetry axioms in a footnote, i.e. Mathlib's `SymmetricCategory`. -/

section CCCMonoidal

variable {C : Type u} [Category.{v} C] [HasTerminal C] [HasBinaryProducts C]

/-- **Proposition (`prop:ccc-monoidal`), unitors**: the projection `λ_X : ⊤ × X ⟶ X` is
an isomorphism, with inverse the pairing of the unique map `X ⟶ ⊤` and the identity —
the post's proof: the unique `h` with `λ_X = λ_X ∘ h` is the identity, and
`λ_X ∘ (h_X ∘ λ_X) = id_X ∘ λ_X`, so `h_X ∘ λ_X = id` by uniqueness. -/
noncomputable def prodTerminalIso (X : C) : (⊤_ C) ⨯ X ≅ X where
  hom := prod.snd
  inv := prod.lift (terminal.from X) (𝟙 X)
  hom_inv_id := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, Category.id_comp]
      exact Subsingleton.elim _ _
    · rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := prod.lift_snd _ _

/-- **Proposition (`prop:ccc-monoidal`), naturality of the unitors**: the square with
`id_⊤ × f` and `λ_X`, `λ_Y` of the post commutes (similarly for `* × 1`). In Mathlib
this is `MonoidalCategory.leftUnitor_naturality` for the chosen cartesian monoidal
structure. -/
theorem prodTerminalIso_naturality {X Y : C} (f : X ⟶ Y) :
    prod.map (𝟙 (⊤_ C)) f ≫ (prodTerminalIso Y).hom = (prodTerminalIso X).hom ≫ f := by
  simp [prodTerminalIso]

/-- **Proposition (`prop:ccc-monoidal`), associator**: the associator isomorphism
`(X × Y) × Z ≅ X × (Y × Z)` built from the universal property (both sides are products
of the three objects, so the isomorphism is the unique mediating pair). -/
noncomputable def prodAssocIso (X Y Z : C) : (X ⨯ Y) ⨯ Z ≅ X ⨯ (Y ⨯ Z) where
  hom := prod.lift (prod.fst ≫ prod.fst) (prod.lift (prod.fst ≫ prod.snd) prod.snd)
  inv := prod.lift (prod.lift prod.fst (prod.snd ≫ prod.fst)) (prod.snd ≫ prod.snd)
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

omit [HasTerminal C] in
@[reassoc (attr := simp)]
theorem prodAssocIso_hom_fst (X Y Z : C) :
    (prodAssocIso X Y Z).hom ≫ prod.fst = prod.fst ≫ prod.fst := prod.lift_fst _ _

omit [HasTerminal C] in
@[reassoc (attr := simp)]
theorem prodAssocIso_hom_snd (X Y Z : C) :
    (prodAssocIso X Y Z).hom ≫ prod.snd = prod.lift (prod.fst ≫ prod.snd) prod.snd := prod.lift_snd _ _

omit [HasTerminal C] in
@[reassoc (attr := simp)]
theorem prodAssocIso_inv_fst (X Y Z : C) :
    (prodAssocIso X Y Z).inv ≫ prod.fst = prod.lift prod.fst (prod.snd ≫ prod.fst) := prod.lift_fst _ _

omit [HasTerminal C] in
@[reassoc (attr := simp)]
theorem prodAssocIso_inv_snd (X Y Z : C) :
    (prodAssocIso X Y Z).inv ≫ prod.snd = prod.snd ≫ prod.snd := prod.lift_snd _ _

omit [HasTerminal C] in
/-- **Proposition (`prop:ccc-monoidal`), naturality of the associator** (equation
`(eq:ccc-monoidal-commute)` of the post; the post counts this diagram, along with the
pentagon, triangle and hexagons, among the "trivial, if not tedious" ones). Both
composites are checked against the projections of `X₂ × (Y₂ × Z₂)`. -/
theorem prodAssocIso_naturality {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (h : Z₁ ⟶ Z₂) :
    prod.map (prod.map f g) h ≫ (prodAssocIso X₂ Y₂ Z₂).hom =
      (prodAssocIso X₁ Y₁ Z₁).hom ≫ prod.map f (prod.map g h) := by
  ext <;> simp

section SymmetricOfFiniteProducts

/-! The pentagon, triangle and hexagons, which the post counts among the "trivial, if
not tedious" diagrams, are exactly what Mathlib assembles: with the terminal object and
binary products, `C` is a symmetric monoidal category with tensor product `x` and unit
the terminal object. -/

local instance : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal

noncomputable local instance : CartesianMonoidalCategory C :=
  CartesianMonoidalCategory.ofHasFiniteProducts

noncomputable local instance : BraidedCategory C := .ofCartesianMonoidalCategory

noncomputable example : SymmetricCategory C := inferInstance

end SymmetricOfFiniteProducts

end CCCMonoidal

/-! ### Aside: sum types -/

section Sums

variable {C : Type u} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C]

/-- Dually, coproducts make any category with an initial object and binary coproducts
monoidal (`⊗ = ⨿`, `1 = ⊥`); the unitors `⊥ ⨿ X ≅ X` are `case e {L(x) → x | R(x) → x}`,
the map the post's `(+, void)` section should have used. -/
noncomputable def coprodInitialIso (X : C) : (⊥_ C) ⨿ X ≅ X where
  hom := coprod.desc (initial.to X) (𝟙 X)
  inv := coprod.inr
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · exact Subsingleton.elim _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.id_comp, Category.comp_id]
  inv_hom_id := coprod.inr_desc _ _

end Sums

/-! ### Lattices are symmetric monoidal

The post's example (`ex:lattices-monoidal`): a lattice, viewed as a thin category, is a
symmetric monoidal category under both `(⊔, ⊥)` and `(⊓, ⊤)`. -/

section Lattice

/-- A complete lattice `L`, viewed as a thin category, is monoidal under `(⊔, ⊥)`: the
cocartesian monoidal structure. All coherence diagrams commute automatically because
between two objects of a thin category there is at most one morphism. -/
@[reducible]
def latticeSupMonoidalStruct (L : Type u) [CompleteLattice L] : MonoidalCategoryStruct L where
  tensorObj X Y := X ⊔ Y
  tensorUnit := ⊥
  tensorHom f g := homOfLE (sup_le_sup f.le g.le)
  whiskerLeft _ {_ _} g := homOfLE (sup_le_sup le_rfl g.le)
  whiskerRight {_ _} f _ := homOfLE (sup_le_sup f.le le_rfl)
  associator X Y Z := eqToIso (sup_assoc X Y Z)
  leftUnitor X := eqToIso (bot_sup_eq X)
  rightUnitor X := eqToIso (sup_bot_eq X)

/-- The monoidal category `(L, ⊔, ⊥)`: all coherence axioms hold by thinness. -/
@[reducible]
def latticeSupMonoidal (L : Type u) [CompleteLattice L] : MonoidalCategory L :=
  letI : MonoidalCategoryStruct L := latticeSupMonoidalStruct L
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => Subsingleton.elim _ _)
    (id_tensorHom := fun _ {_ _} _ => Subsingleton.elim _ _)
    (tensorHom_id := fun {_ _} _ _ => Subsingleton.elim _ _)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => Subsingleton.elim _ _)
    (associator_naturality := fun _ _ _ => Subsingleton.elim _ _)
    (leftUnitor_naturality := fun _ => Subsingleton.elim _ _)
    (rightUnitor_naturality := fun _ => Subsingleton.elim _ _)
    (pentagon := fun _ _ _ _ => Subsingleton.elim _ _)
    (triangle := fun _ _ => Subsingleton.elim _ _)

section LatticeSupSymmetric

variable (L : Type u) [CompleteLattice L]

local instance : MonoidalCategory L := latticeSupMonoidal L

/-- It is in fact symmetric: the braiding is `sup_comm`, and the hexagons and the
symmetry axiom commute by thinness. -/
@[reducible]
def latticeSupSymmetric : SymmetricCategory L where
  braiding X Y := eqToIso (sup_comm X Y)
  braiding_naturality_right := fun _ {_ _} _ => Subsingleton.elim _ _
  braiding_naturality_left := fun {_ _} _ _ => Subsingleton.elim _ _
  hexagon_forward := fun _ _ _ => Subsingleton.elim _ _
  hexagon_reverse := fun _ _ _ => Subsingleton.elim _ _
  symmetry := fun _ _ => Subsingleton.elim _ _

end LatticeSupSymmetric

/-- The other correct structure is the cartesian one, `(⊓, ⊤)` (Mathlib). -/
@[instance_reducible]
noncomputable def latticeInfCartesian (L : Type u) [CompleteLattice L] :
    CartesianMonoidalCategory L :=
  SemilatticeInf.cartesianMonoidalCategory L

end Lattice

/-! ## Appendix: equality of lambdas

The appendix adopts the extensional notion of equality ("a lambda defines a function in
`Set`; two lambdas are equal if the underlying functions are equal"). Under this
equality, the answers to the appendix's two questions are both *yes*: renaming a bound
variable does not matter, and every function `unit → unit` is `fun _ => ()`. -/

/-- Question 1: `λ (x : τ). x = λ (y : τ). y` — yes (they are the same function). -/
example : (fun x : ℤ => x) = (fun y : ℤ => y) := rfl

/-- Question 2: `λ (x : unit). x = λ (x : unit). ()` — yes: both map everything to `()`. -/
example : (fun x : Unit => x) = (fun _ : Unit => PUnit.unit) := by
  funext x
  cases x
  rfl
