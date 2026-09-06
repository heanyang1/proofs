/-
Formalization of the blog post
  "Soundness of Sign Analysis (Part 3)" (2026-09-06).
-/

import Proofs.SignAnalysis_2026_07_19
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Set.Function
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Soundness of sign analysis

This file formalizes, in the order in which they appear in the blog post, the provable
claims of "Soundness of Sign Analysis (Part 3)", the last post of the series.

## Completing the lattice of signs

Part 1 left the `Sign` lattice as a `Lattice`; here a `CompleteLattice` instance is added
(the post's Part 1 remark that finite lattices are always complete — `⨆`/`⨅` of a set are
computed by joining/meeting the finitely many elements of the set that belong to it).

## The abstraction and the concretization

* `signOf : ℤ → Sign` is the sign of an integer.
* `alpha : Set ℤ → Sign` is the abstraction function `α` of the post, defined by the five
  cases (`∅ ↦ ⊥`, nonempty subsets of `ℤ₊`/`ℤ₋`/`{0}` map to `+`/`-`/`0`, everything else
  to `⊤`).
* `gamma : Sign → Set ℤ` is the concretization function `γ` of the post.
* The post claims, without proof, that `α` and `γ` are monotone and that
  `α D ⊑ s ↔ D ⊆ γ s`, "so `α ⊣ γ`". This is proved here:
  `alpha_monotone`, `gamma_monotone`, `alpha_le_iff` and `galoisConnection_alpha_gamma`.
* `alphaVec`/`gammaVec` are the vectorized versions `α'`/`γ'` of the post (applied
  pointwise at program points *and* variables), and `galoisConnection_alphaVec_gammaVec`
  is the adjunction `α' ⊣ γ'` (Proposition 4 of Part 2).

## Theorem 1 (Knaster–Tarski)

* `lfp f` is defined as the post does in its proof, `⨅ {x | f x ≤ x}` (the meet of all
  post-fixed points), and `lfp_fixed`/`exists_unique_lfp` follow the post's proof that it
  is *the* unique least fixed point of a monotone `f` on a complete lattice. Unlike Part
  1's finite meet, this also applies to the infinite lattice `𝒫(ℤ)^|S|`.
  (Mathlib's version of these facts is `Order.lfp` and `Order.lfp_eq_sInf`.)

## Theorem 2 (the soundness theorem)

* `lfp_sound`: if `F` (the abstract function of Part 1) over-approximates `G` (the
  concrete function of the collecting semantics) in the sense that `G (γ d) ⊑ γ (F d)`
  for every abstract `d`, then `α (lfp G) ⊑ lfp F` — the post's Theorem 2, proved by its
  own proof. (An early draft of the post stated the hypothesis with the inequality
  flipped, which is false: see the `example` right after `lfp_sound`.)
* `sign_analysis_sound` is Theorem 2 instantiated: the least solution of the abstract
  equations (2) of Part 1 is a sound over-approximation of the abstraction of the least
  solution of the concrete equations (1) — with no restrictions on the program.

## The collecting semantics

The post derives the constraint equations (1) of the collecting semantics but says only
that "the definition of the `transfer(s)` will be given later" — it never is. We
transcribe it from StaPL's interpreter (`Stapl.Interpreter.evalExpr`):
* `evalBinOpVal`/`evalUnOpVal` are the concrete integer operations (floor `div`/`mod` as
  in Haskell's `div`/`mod`, comparisons returning `1`/`0` — "true is positive", exactly
  what the sign tables of Part 1 assume — and bitwise `&`/`|`);
* `evalBinOpSet`/`evalUnOpSet`/`evalSet` collect the set of possible values of an
  expression (for `div`/`mod`, division by zero aborts the program and contributes no
  values);
* `transferFnSet` is the transfer function and `collectingF` the function `G` of
  equation (1), both parallel to `transferFn`/`dfaF` of Part 1;
* `collectingF_monotone` proves the post's claim that `G` "is a monotone function like
  what we've done in part 1".

## Local soundness of the sign tables ("the first part can be done mechanically")

The post defers the proof that `F` is a sound estimate of `G` "by decomposing `F` and
`G` into small pieces". This is done here, down to the operator tables, for *every*
operator including `/`:

* `evalBinOpVal_mem_gamma`: for all integers `a b` (with `b ≠ 0` when the operator
  divides), the concrete value is in `γ` of the value of the Part 1 table — the
  pointwise statement behind "the morphism always exists". This is lifted through
  `evalBinOpSet_sound`, `evalUnOpSet_sound`, `evalSet_sound` and `transferFnSet_sound`
  up to `collectingF_le_gammaVec_dfaF`: the constraint functions satisfy
  `G ∘ γ' ⊑ γ' ∘ F`.

  (An early draft of Part 1's post — and of StaPL's `app/Sign.hs` — sent `(+, +)` and
  `(-, -)` of `/` to `+`, which is unsound for floor division since `1/2 = 0`; the
  fixed table maps them, like every other nonzero-sign pair, to `⊤`, which is what the
  transcription in `Proofs/SignAnalysis_2026_07_19.lean` now follows.)

## The categorical soundness definitions

* `CategoryTheory.IsSoundEstimateViaLeft`/`IsSoundEstimateViaRight` are the post's two
  definitions of a sound estimate (morphisms `L₂ (G c) ⟶ F (L₁ c)` in `D₂` and
  `G (R₁ d) ⟶ R₂ (F d)` in `C₂`).
* `CategoryTheory.soundViaLeft_iff_soundViaRight`: the two definitions *are* equivalent
  (transposing along `L₂ ⊣ R₂` and using the unit/counit of `L₁ ⊣ R₁`) — the exercise
  of the SPA textbook that the post's footnote doubts is right after all, so no
  counterexample exists.
* The post's counterexample (`C₁` trivial, `C₂ = D₁ = D₂` the two-object chain, `L₁`
  picking `1`, `R₁` constant) computes its morphisms correctly but does not satisfy its
  own hypotheses: `CategoryTheory.not_adjLcRc` proves `L₁ ⊣ R₁` fails (`Hom (1, 0)` is
  empty, the hom set of the trivial category is not). The final section instantiates
  the equivalence for preorder categories, where it reads
  `α₂ (G c) ≤ F (α₁ c) ↔ G (γ₁ d) ≤ γ₂ (F d)` — the latter being the hypothesis of
  Theorem 2.

## Not formalized

* The worked example computing `collect(p)(x) = {2w+1 | w ∈ ℤ₊}` etc. for the StaPL
  program: it needs an operational semantics and the CFG of a concrete program, which the
  series never defines (the CFG is only available as data, `pred : ι → Finset ι`).
* The iteration/worklist algorithms computing the least fixed points.
-/

namespace Stapl

/-! ## A complete lattice structure on the signs -/

open Classical in
/-- Finite lattices are complete (the remark in Part 1 of the post): `⨆ s`/`⨅ s` are
computed by joining/meeting the (finitely many) elements of `s`. The lattice operations
and the order are those of Part 1. -/
noncomputable instance : CompleteLattice Sign where
  toLattice := inferInstanceAs (Lattice Sign)
  toBoundedOrder := inferInstanceAs (BoundedOrder Sign)
  sSup s := (Finset.univ.filter (· ∈ s)).sup id
  sInf s := (Finset.univ.filter (· ∈ s)).inf id
  isLUB_sSup _ :=
    ⟨fun _ hb => Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩),
      fun _ ha => Finset.sup_le fun _ hb => ha (Finset.mem_filter.1 hb).2⟩
  isGLB_sInf _ :=
    ⟨fun _ hb => Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩),
      fun _ ha => Finset.le_inf fun _ hb => ha (Finset.mem_filter.1 hb).2⟩

/-! ## The abstraction function `α` and the concretization function `γ` -/

section Abstraction

/-- The sign of an integer. -/
def signOf (n : ℤ) : Sign :=
  if n < 0 then Sign.neg else if n = 0 then Sign.zero else Sign.pos

theorem signOf_cases (a : ℤ) :
    (0 < a ∧ signOf a = Sign.pos) ∨ (a < 0 ∧ signOf a = Sign.neg) ∨
      (a = 0 ∧ signOf a = Sign.zero) := by
  by_cases h : a < 0
  · exact Or.inr (Or.inl ⟨h, by simp [signOf, h]⟩)
  · by_cases h' : a = 0
    · exact Or.inr (Or.inr ⟨h', by simp [signOf, h']⟩)
    · exact Or.inl ⟨by omega, by simp [signOf, h, h']⟩

/-- The concretization function `γ : 𝒮 → 𝒫(ℤ)` of the post: a sign stands for the biggest
set of integers it can represent. -/
def gamma : Sign → Set ℤ
  | Sign.bot => ∅
  | Sign.pos => {n : ℤ | 0 < n}
  | Sign.neg => {n : ℤ | n < 0}
  | Sign.zero => {0}
  | Sign.top => Set.univ

open Classical in
/-- The abstraction function `α : 𝒫(ℤ) → 𝒮` of the post. -/
noncomputable def alpha (D : Set ℤ) : Sign :=
  if D ⊆ ∅ then Sign.bot
  else if D ⊆ {n : ℤ | 0 < n} then Sign.pos
  else if D ⊆ {n : ℤ | n < 0} then Sign.neg
  else if D ⊆ {0} then Sign.zero
  else Sign.top

@[simp] theorem sign_le_iff (x y : Sign) :
    x ≤ y ↔ (x = Sign.bot ∨ y = Sign.top ∨ x = y) := Iff.rfl

/-- `n ∈ γ s` exactly when the sign of `n` is below `s`. -/
theorem mem_gamma_of_le {n : ℤ} {s : Sign} (h : signOf n ≤ s) : n ∈ gamma s := by
  rcases signOf_cases n with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩
  · rcases (sign_le_iff _ _).1 h with h' | h' | h'
    · rw [hs] at h'; exact absurd h' (by decide)
    · subst h'; exact Set.mem_univ n
    · rw [← h', hs]; exact hn
  · rcases (sign_le_iff _ _).1 h with h' | h' | h'
    · rw [hs] at h'; exact absurd h' (by decide)
    · subst h'; exact Set.mem_univ n
    · rw [← h', hs]; exact hn
  · rcases (sign_le_iff _ _).1 h with h' | h' | h'
    · rw [hs] at h'; exact absurd h' (by decide)
    · subst h'; exact Set.mem_univ n
    · rw [← h', hs, hn]; exact Set.mem_singleton_iff.2 rfl

theorem le_of_mem_gamma {n : ℤ} {s : Sign} (h : n ∈ gamma s) : signOf n ≤ s := by
  cases s with
  | bot => exact absurd h (by simp [gamma])
  | pos =>
      rcases signOf_cases n with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩
      · exact le_of_eq hs
      · exact absurd h (by simp only [gamma, Set.mem_ofPred_eq]; omega)
      · exact absurd h (by simp only [gamma, Set.mem_ofPred_eq]; omega)
  | neg =>
      rcases signOf_cases n with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩
      · exact absurd h (by simp only [gamma, Set.mem_ofPred_eq]; omega)
      · exact le_of_eq hs
      · exact absurd h (by simp only [gamma, Set.mem_ofPred_eq]; omega)
  | zero =>
      rcases signOf_cases n with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩
      · exact absurd h (by simp only [gamma, Set.mem_singleton_iff]; omega)
      · exact absurd h (by simp only [gamma, Set.mem_singleton_iff]; omega)
      · exact le_of_eq hs
  | top => exact (sign_le_iff _ _).2 (Or.inr (Or.inl rfl))

theorem mem_gamma_iff (n : ℤ) (s : Sign) : n ∈ gamma s ↔ signOf n ≤ s :=
  ⟨le_of_mem_gamma, mem_gamma_of_le⟩

/-- Every element of `D` has its sign below `α D` (`α` is an upper bound of the signs of
the elements — the abstraction is "pessimistic"). -/
theorem signOf_le_alpha {D : Set ℤ} {n : ℤ} (hn : n ∈ D) : signOf n ≤ alpha D := by
  unfold alpha
  split_ifs with h₁ h₂ h₃ h₄
  · exact absurd (h₁ hn) (by simp)
  · rcases signOf_cases n with ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
    · exact le_of_eq hs
    · exact absurd (h₂ hn) (by simp only [Set.mem_ofPred_eq]; omega)
    · exact absurd (h₂ hn) (by simp only [Set.mem_ofPred_eq]; omega)
  · rcases signOf_cases n with ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
    · exact absurd (h₃ hn) (by simp only [Set.mem_ofPred_eq]; omega)
    · exact le_of_eq hs
    · exact absurd (h₃ hn) (by simp only [Set.mem_ofPred_eq]; omega)
  · rcases signOf_cases n with ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
    · exact absurd (h₄ hn) (by simp only [Set.mem_singleton_iff]; omega)
    · exact absurd (h₄ hn) (by simp only [Set.mem_singleton_iff]; omega)
    · exact le_of_eq hs
  · exact le_top

/-- The key property of the abstraction: `α D ⊑ s` iff `D ⊆ γ s` — "for every
`D ∈ 𝒫(ℤ)`, `s ∈ 𝒮`, `α(D) ⊑ s` iff `D ⊆ γ(s)`", the post's unproven claim. -/
theorem alpha_le_iff (D : Set ℤ) (s : Sign) : alpha D ≤ s ↔ D ⊆ gamma s := by
  constructor
  · intro h n hn
    have h1 := signOf_le_alpha hn
    exact mem_gamma_of_le (h1.trans h)
  · intro h
    unfold alpha
    split_ifs with h₁ h₂ h₃ h₄
    · exact bot_le
    · -- `D` is nonempty and consists of positives, so `α D = +`, and `+ ≤ s` because
      -- some positive is in `D ⊆ γ s`
      obtain ⟨n, hnD, -⟩ := Set.not_subset.1 h₁
      have hn := h₂ hnD
      rcases signOf_cases n with ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
      · rw [← hs]; exact (mem_gamma_iff n s).mp (h hnD)
      · exact absurd hn (by simp only [Set.mem_ofPred_eq]; omega)
      · exact absurd hn (by simp only [Set.mem_ofPred_eq]; omega)
    · obtain ⟨n, hnD, -⟩ := Set.not_subset.1 h₁
      have hn := h₃ hnD
      rcases signOf_cases n with ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
      · exact absurd hn (by simp only [Set.mem_ofPred_eq]; omega)
      · rw [← hs]; exact (mem_gamma_iff n s).mp (h hnD)
      · exact absurd hn (by simp only [Set.mem_ofPred_eq]; omega)
    · obtain ⟨n, hnD, -⟩ := Set.not_subset.1 h₁
      have hn := h₄ hnD
      rcases signOf_cases n with ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
      · exact absurd hn (by simp only [Set.mem_singleton_iff]; omega)
      · exact absurd hn (by simp only [Set.mem_singleton_iff]; omega)
      · rw [← hs]; exact (mem_gamma_iff n s).mp (h hnD)
    · -- the last case: `α D = ⊤`, and we must show `s = ⊤` (any two different
      -- non-`⊥` signs below `s` join to `⊤`)
      obtain ⟨a, haD, ha0⟩ := Set.not_subset.1 h₂
      obtain ⟨b, hbD, hb0⟩ := Set.not_subset.1 h₃
      obtain ⟨c, hcD, hc0⟩ := Set.not_subset.1 h₄
      simp only [Set.mem_ofPred_eq] at ha0 hb0
      simp only [Set.mem_singleton_iff] at hc0
      have hA : signOf a ≤ s := (mem_gamma_iff a s).mp (h haD)
      have hB : signOf b ≤ s := (mem_gamma_iff b s).mp (h hbD)
      have hC : signOf c ≤ s := (mem_gamma_iff c s).mp (h hcD)
      rcases signOf_cases a with ⟨hp, hs⟩ | ⟨hp, hs⟩ | ⟨hp, hs⟩
      · exact absurd hp ha0
      · rcases signOf_cases b with ⟨hq, hs'⟩ | ⟨hq, hs'⟩ | ⟨hq, hs'⟩
        · rw [hs] at hA; rw [hs'] at hB; exact sup_le hA hB
        · exact absurd hq hb0
        · rw [hs] at hA; rw [hs'] at hB; exact sup_le hA hB
      · rcases signOf_cases b with ⟨hq, hs'⟩ | ⟨hq, hs'⟩ | ⟨hq, hs'⟩
        · rw [hs] at hA; rw [hs'] at hB; exact sup_le hA hB
        · exact absurd hq hb0
        · -- `a = 0` and `b = 0`; use `c ≠ 0`
          rcases signOf_cases c with ⟨hr, hs''⟩ | ⟨hr, hs''⟩ | ⟨hr, hs''⟩
          · rw [hs] at hA; rw [hs''] at hC; exact sup_le hA hC
          · rw [hs] at hA; rw [hs''] at hC; exact sup_le hA hC
          · exact absurd hr hc0

/-- The counit of `α ⊣ γ`: `α (γ s) ⊑ s`. -/
theorem alpha_gamma_le (s : Sign) : alpha (gamma s) ≤ s := (alpha_le_iff (gamma s) s).mpr subset_rfl

/-- `γ` is a monotone map — "it's easy to verify that `γ` is a monotone map". -/
theorem gamma_monotone : Monotone (gamma : Sign → Set ℤ) := fun s₁ s₂ h n hn =>
  (mem_gamma_iff n s₂).2 ((mem_gamma_iff n s₁).1 hn |>.trans h)

theorem gamma_subset {s t : Sign} (h : s ≤ t) : gamma s ⊆ gamma t := fun _ hx =>
  gamma_monotone h hx

/-- `α` is a monotone map. (The post suggests a proof by contradiction, "assuming
`D₁ ⊆ D₂` but `α(D₁) ⋢ α(D₂)`, then enumerating every case"; here it follows directly
from `alpha_le_iff`.) -/
theorem alpha_monotone : Monotone (alpha : Set ℤ → Sign) := fun D₁ D₂ h =>
  (alpha_le_iff D₁ (alpha D₂)).2 fun _n hn =>
    mem_gamma_of_le (signOf_le_alpha (h hn))

/-- **`α ⊣ γ`**: `α` and `γ` form a Galois connection ("so `α ⊣ γ`"). -/
theorem galoisConnection_alpha_gamma : GaloisConnection (alpha : Set ℤ → Sign) gamma :=
  fun D s => alpha_le_iff D s

end Abstraction

/-! ## Theorem 1: Tarski's fixed point theorem -/

section Tarski

variable {L : Type*} [CompleteLattice L] {f : L → L}

/-- The least fixed point of `f`, as in the proof of Theorem 1: the meet `⨅D` of the set
`D = {x ∈ L | x ⊒ f x}` of post-fixed points. (Mathlib: `Order.lfp`, for which
`Order.lfp_eq_sInf` proves the same characterization.) -/
def lfp (f : L → L) : L := sInf {x : L | f x ≤ x}

/-- `⨅D` is below every post-fixed point. -/
theorem lfp_le {x : L} (h : f x ≤ x) : lfp f ≤ x := sInf_le h

/-- **Theorem 1**, main step (the post's proof): `⨅D` is a fixed point of `f`. -/
theorem lfp_fixed (hf : Monotone f) : f (lfp f) = lfp f := by
  -- First paragraph of the post's proof: for every `x ∈ D` we have `x ⊒ ⨅D`, so by
  -- monotonicity `f x ⊒ f (⨅D)` and (as `x ⊒ f x`) `f (⨅D)` is a lower bound of `D`;
  -- hence `⨅D ⊒ f (⨅D)`, i.e. `⨅D ∈ D`.
  have hD : ∀ x ∈ {x : L | f x ≤ x}, f (lfp f) ≤ x := fun x hx =>
    (hf (lfp_le hx)).trans hx
  have hmem : f (lfp f) ≤ lfp f := le_sInf hD
  -- Second paragraph: `f` maps post-fixed points to post-fixed points (`x ⊒ f x` gives
  -- `f x ⊒ f (f x)` by monotonicity), so `⨅D ≤ f x` for `x ∈ D`; at `x = ⨅D ∈ D` this
  -- gives `⨅D ≤ f (⨅D)`, and antisymmetry finishes.
  have hfD : ∀ x ∈ {x : L | f x ≤ x}, f x ∈ {x : L | f x ≤ x} := fun _ hx => hf hx
  exact le_antisymm hmem (lfp_le (hfD (lfp f) hmem))

/-- **Theorem 1** (Tarski): every monotone function on a complete lattice has a unique
least fixed point, `⨅{x | x ⊒ f x}`. (The post attributes uniqueness to the uniqueness
of products of Part 2 — i.e. to antisymmetry.) -/
theorem exists_unique_lfp (hf : Monotone f) :
    ∃! x₀ : L, f x₀ = x₀ ∧ ∀ x, f x = x → x₀ ≤ x := by
  refine ⟨lfp f, ⟨lfp_fixed hf, fun x hx => lfp_le hx.le⟩, ?_⟩
  rintro y ⟨hy, hleast⟩
  exact le_antisymm (hleast (lfp f) (lfp_fixed hf)) (lfp_le hy.le)

end Tarski

/-! ## Theorem 2: the soundness theorem -/

section SoundnessTheorem

variable {L : Type*} [CompleteLattice L] {M : Type*} [CompleteLattice M]
  {F : M → M} {G : L → L} {α : L → M} {γ : M → L}

/-- **Theorem 2 (the soundness theorem)**: if the abstract function `F` over-approximates
the concrete function `G` in the sense of the soundness morphism
`G (γ d) ⊑ γ (F d)` for every abstract `d`, then the abstraction of the least fixed point
of `G` is below the least fixed point of `F`: the least solution of the abstract
equations is sound for the collecting semantics. -/
theorem lfp_sound (hF : Monotone F) (_hG : Monotone G) (gc : GaloisConnection α γ)
    (hsound : ∀ d : M, G (γ d) ≤ γ (F d)) : α (lfp G) ≤ lfp F := by
  -- The post's proof: instantiate the soundness morphism at `d = lfp F` and use that
  -- `lfp F` is a fixed point of `F`, so `γ (lfp F)` is a post-fixed point of `G`.
  have h1 : G (γ (lfp F)) ≤ γ (lfp F) := by
    have h := hsound (lfp F)
    rwa [lfp_fixed hF] at h
  -- Hence `lfp G = ⨅{x | G x ≤ x} ≤ γ (lfp F)`, and transpose along `α ⊣ γ`.
  exact (gc (lfp G) (lfp F)).2 (sInf_le h1)

/-- The direction of the hypothesis matters: with it flipped (`γ (F d) ≤ G (γ d)` — the
direction an early draft of the post used), the statement of Theorem 2 is false. With
`F` constantly `⊥` and `G` constantly `⊤` on `𝒫(ℤ)`, the flipped hypothesis holds
trivially (`γ ⊥ = ∅`), but `α (lfp G) = α ⊤ = ⊤` is not below `lfp F = ⊥`. -/
example : ¬ (∀ (F : Sign → Sign) (G : Set ℤ → Set ℤ), Monotone F → Monotone G →
    GaloisConnection (alpha : Set ℤ → Sign) gamma → (∀ d : Sign, gamma (F d) ≤ G (gamma d)) →
    alpha (lfp G) ≤ lfp F) := by
  intro h
  have hsound : ∀ d : Sign, gamma ((⊥ : Sign)) ≤ (Set.univ : Set ℤ) := fun d => by
    simp [gamma]
  have hconcl := h (fun _ => (⊥ : Sign)) (fun _ => (Set.univ : Set ℤ)) monotone_const
    monotone_const galoisConnection_alpha_gamma hsound
  have hG : lfp (fun _ => (Set.univ : Set ℤ)) = Set.univ :=
    le_antisymm (lfp_le le_rfl) (le_sInf fun x hx => hx)
  rw [hG] at hconcl
  have hα : alpha (Set.univ : Set ℤ) = Sign.top := by
    unfold alpha
    split_ifs with c1 c2 c3 c4
    · exact absurd (c1 (Set.mem_univ 0)) (by simp)
    · exact absurd (c2 (Set.mem_univ 0)) (by simp)
    · exact absurd (c3 (Set.mem_univ 0)) (by simp)
    · exact absurd (c4 (Set.mem_univ 1)) (by simp)
    · rfl
  rw [hα] at hconcl
  have hF : lfp (fun _ => (⊥ : Sign)) = (⊥ : Sign) := by
    have : {x : Sign | (⊥ : Sign) ≤ x} = Set.univ := by
      ext x; simp
    show sInf {x : Sign | (⊥ : Sign) ≤ x} = _
    rw [this]; exact sInf_univ
  rw [hF] at hconcl
  exact absurd hconcl (by decide)

end SoundnessTheorem

/-! ## The vectorized Galois connection `α' ⊣ γ'` -/

section Vectorized

variable {V ι : Type*}

/-- The vectorized abstraction `α'` of the post: `α` applied pointwise (at program points
and at variables). -/
noncomputable def alphaVec (X : ι → V → Set ℤ) : ι → V → Sign := fun i v => alpha (X i v)

/-- The vectorized concretization `γ'` of the post. -/
def gammaVec (X : ι → V → Sign) : ι → V → Set ℤ := fun i v => gamma (X i v)

/-- **Proposition 4 of Part 2, instantiated**: `α' ⊣ γ'` ("by the proposition 4 in Part 2,
`α' ⊣ γ'`") — here directly, since the order on function lattices is pointwise. -/
theorem galoisConnection_alphaVec_gammaVec :
    GaloisConnection (alphaVec : (ι → V → Set ℤ) → ι → V → Sign) gammaVec := by
  intro X S
  constructor
  · intro h i v
    exact (alpha_le_iff (X i v) (S i v)).mp (h i v)
  · intro h i v
    exact (alpha_le_iff (X i v) (S i v)).mpr (h i v)

theorem alphaVec_monotone :
    Monotone (alphaVec : (ι → V → Set ℤ) → ι → V → Sign) :=
  (galoisConnection_alphaVec_gammaVec (ι := ι) (V := V)).monotone_l

theorem gammaVec_monotone :
    Monotone (gammaVec : (ι → V → Sign) → ι → V → Set ℤ) :=
  (galoisConnection_alphaVec_gammaVec (ι := ι) (V := V)).monotone_u

end Vectorized

/-! ## The collecting semantics and the equations (1)

The post derives the collecting semantics exactly like the data flow analysis of Part 1:
a transfer function per statement, the state at `begin(s)` being the union of the states
at `end(t)` for `t ∈ pred(s)`, i.e. the equations (1). The definition of the transfer
function is never given in the post ("will be given later"); we transcribe it from the
StaPL interpreter. -/

section Collecting

variable {V : Type*}

/-- The concrete binary operations of StaPL, as in `Stapl.Interpreter.evalExpr`:
Haskell's `div`/`mod` (floor division `Int.fdiv`/`Int.fmod`), comparisons returning
`1`/`0` (so "true" is positive, as the sign tables of Part 1 assume), and bitwise
`&`/`|`. -/
def evalBinOpVal : Op → ℤ → ℤ → ℤ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a.fdiv b
  | .mod, a, b => a.fmod b
  | .gt, a, b => if a > b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .and_, a, b => Int.land a b
  | .or_, a, b => Int.lor a b

/-- The concrete unary operations of StaPL: `!` is truth-negation, `-` is negation. -/
def evalUnOpVal : UnOp → ℤ → ℤ
  | .not, a => if a = 0 then 1 else 0
  | .neg, a => -a

/-- The set of divisors actually used by `div`/`mod`: division by zero aborts the program
(`DivByZero` in the interpreter), so it contributes no collected values. -/
def divisorsOf (op : Op) (s₂ : Set ℤ) : Set ℤ :=
  if op = Op.div ∨ op = Op.mod then s₂ \ {0} else s₂

theorem mem_divisorsOf_iff {op : Op} {b : ℤ} {s₂ : Set ℤ} :
    b ∈ divisorsOf op s₂ ↔ b ∈ s₂ ∧ (op = Op.div ∨ op = Op.mod → b ≠ 0) := by
  unfold divisorsOf
  by_cases h : op = Op.div ∨ op = Op.mod
  · rw [ite_eq_left h]
    exact ⟨fun hb => ⟨hb.1, fun _ => hb.2⟩, fun hb => ⟨hb.1, hb.2 h⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun hb => ⟨hb, fun h' => absurd h' h⟩, fun hb => hb.1⟩

theorem divisorsOf_mono {s₂ t₂ : Set ℤ} (h : s₂ ⊆ t₂) (op : Op) :
    divisorsOf op s₂ ⊆ divisorsOf op t₂ := by
  unfold divisorsOf
  by_cases h' : op = Op.div ∨ op = Op.mod
  · rw [ite_eq_left h', ite_eq_left h']
    exact Set.sdiff_subset_sdiff h (subset_refl _)
  · rw [ite_eq_right h', ite_eq_right h']
    exact h

/-- The collecting semantics of a binary operator: the set of all values it can produce. -/
def evalBinOpSet (op : Op) (s₁ s₂ : Set ℤ) : Set ℤ :=
  Set.image2 (evalBinOpVal op) s₁ (divisorsOf op s₂)

/-- The collecting semantics of a unary operator. -/
def evalUnOpSet (op : UnOp) (s : Set ℤ) : Set ℤ := Set.image (evalUnOpVal op) s

/-- The collecting-semantics evaluator: the set of possible values of an expression in a
(possibly non-deterministic) state `ρ`. -/
def evalSet (ρ : V → Set ℤ) : Expr V → Set ℤ
  | .var v => ρ v
  | .int n => {n}
  | .binop op e₁ e₂ => evalBinOpSet op (evalSet ρ e₁) (evalSet ρ e₂)
  | .unop op e => evalUnOpSet op (evalSet ρ e)

/-- `evalBinOpSet` is monotone in both arguments (Lemmas 2–4 of Part 1, as adapted to
unions). -/
theorem evalBinOpSet_mono (op : Op) {s₁ t₁ s₂ t₂ : Set ℤ} (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) :
    evalBinOpSet op s₁ s₂ ⊆ evalBinOpSet op t₁ t₂ := by
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  exact ⟨a, h₁ ha, b, divisorsOf_mono h₂ op hb, rfl⟩

theorem evalUnOpSet_mono (op : UnOp) {s t : Set ℤ} (h : s ⊆ t) :
    evalUnOpSet op s ⊆ evalUnOpSet op t :=
  Set.image_mono h

/-- The evaluator is monotone in the state, for every expression — the analogue of
`evalSign_monotone` for the collecting semantics. -/
theorem evalSet_monotone (e : Expr V) : Monotone (fun ρ => evalSet ρ e) := by
  induction e with
  | var v => intro ρ₁ ρ₂ h; exact h v
  | int n => exact monotone_const
  | binop op e₁ e₂ ih₁ ih₂ =>
      intro ρ₁ ρ₂ h
      exact evalBinOpSet_mono op (ih₁ h) (ih₂ h)
  | unop op e ih =>
      intro ρ₁ ρ₂ h
      exact evalUnOpSet_mono op (ih h)

variable [DecidableEq V]

/-- The transfer function of the collecting semantics, parallel to `transferFn` of
Part 1: an assignment evaluates the expression, an input statement writes the set of all
integers ("we don't know what the user will input"), other statements do not change the
state. -/
def transferFnSet : Stmt V → (V → Set ℤ) → V → Set ℤ
  | .assign var expr, ρ => update ρ var (evalSet ρ expr)
  | .input var, ρ => update ρ var Set.univ
  | _, ρ => ρ

theorem transferFnSet_monotone (s : Stmt V) : Monotone (transferFnSet s) := by
  intro ρ₁ ρ₂ h
  match s with
  | .assign var expr =>
      exact monotone_update (f := fun ρ : V → Set ℤ => ρ) (g := fun ρ => evalSet ρ expr)
        (a₀ := var) monotone_id (evalSet_monotone expr) h
  | .input var =>
      exact monotone_update (f := fun ρ : V → Set ℤ => ρ) (g := fun _ => Set.univ)
        (a₀ := var) monotone_id monotone_const h
  | .if_goto .. | .put .. | .put_char .. => exact h

variable {ι : Type*}

/-- **Equation (1)**: the constraint function `G` of the collecting semantics, parallel
to `dfaF` of Part 1 (joins are unions). -/
def collectingF (pred : ι → Finset ι) (stmt : ι → Stmt V) :
    (ι → V → Set ℤ) → ι → V → Set ℤ :=
  fun X i => transferFnSet (stmt i) ((pred i).sup X)

/-- The post: "we can prove that it's a monotone function like what we've done in part
1" — same proof as `dfaF_monotone`. -/
theorem collectingF_monotone (pred : ι → Finset ι) (stmt : ι → Stmt V) :
    Monotone (collectingF pred stmt) := by
  intro X Y h i
  exact transferFnSet_monotone (stmt i) (monotone_finsetSup (pred i) (f := id) monotone_id h)

/-- The post: "`𝒫(ℤ)^|S|` is an infinite lattice, [so the fixed point theorem of Part 1
does not apply,] nevertheless the least fixed point exists and is unique due to Tarski's
fixed point theorem". -/
theorem exists_unique_lfp_collectingF (pred : ι → Finset ι) (stmt : ι → Stmt V) :
    ∃! X₀ : ι → V → Set ℤ, collectingF pred stmt X₀ = X₀ ∧
      ∀ X, collectingF pred stmt X = X → X₀ ≤ X :=
  exists_unique_lfp (collectingF_monotone pred stmt)

end Collecting

/-! ## Local soundness: the pieces of `F` are sound estimates of the pieces of `G`

"The first part can be done mechanically by decomposing `F` and `G` into small pieces and
prove that the morphism always exists, like what we have done in Part 1." Here are the
pieces. -/

section LocalSoundness

/-! ### Sign facts about integer division and the bitwise operators -/

section IntFacts

/-- `Nat.land 0 n = 0` (by `testBit`s). -/
theorem nat_land_zero_left (n : ℕ) : Nat.land 0 n = 0 := by
  refine Nat.zero_of_testBit_eq_false fun i => ?_
  show ((0 : ℕ) &&& n).testBit i = false
  rw [Nat.testBit_land, Nat.testBit]
  simp

theorem nat_land_zero_right (n : ℕ) : Nat.land n 0 = 0 := by
  refine Nat.zero_of_testBit_eq_false fun i => ?_
  show (n &&& (0 : ℕ)).testBit i = false
  rw [Nat.testBit_land, Nat.testBit]
  simp

theorem nat_ldiff_zero_left (n : ℕ) : Nat.ldiff 0 n = 0 := by
  refine Nat.zero_of_testBit_eq_false fun i => ?_
  show (Nat.ldiff 0 n).testBit i = false
  rw [Nat.testBit_ldiff, Nat.testBit]
  simp

theorem nat_lor_pos (m n : ℕ) (hm : 0 < m) : 0 < Nat.lor m n := by
  by_contra h
  have h0 : Nat.lor m n = 0 := by omega
  have hm0 : m = 0 := Nat.zero_of_testBit_eq_false fun i => by
    have hb : (Nat.lor m n).testBit i = (m.testBit i || n.testBit i) := Nat.testBit_lor m n i
    rw [h0, show (0 : ℕ).testBit i = false from by simp [Nat.testBit]] at hb
    have hb2 := hb.symm
    simp only [Bool.or_eq_false_iff] at hb2
    exact hb2.1
  omega

theorem land_zero_left (b : ℤ) : Int.land 0 b = 0 := by
  cases b with
  | ofNat n =>
      show ((Nat.land 0 n : ℕ) : ℤ) = 0
      exact_mod_cast nat_land_zero_left n
  | negSucc n =>
      show ((Nat.ldiff 0 n : ℕ) : ℤ) = 0
      exact_mod_cast nat_ldiff_zero_left n

theorem land_zero_right (a : ℤ) : Int.land a 0 = 0 := by
  cases a with
  | ofNat m =>
      show ((Nat.land m 0 : ℕ) : ℤ) = 0
      exact_mod_cast nat_land_zero_right m
  | negSucc m =>
      show ((Nat.ldiff 0 m : ℕ) : ℤ) = 0
      exact_mod_cast nat_ldiff_zero_left m

theorem nat_ldiff_zero_right (n : ℕ) : Nat.ldiff n 0 = n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_ldiff]
  simp [Nat.testBit]

theorem land_neg_neg (a b : ℤ) (ha : a < 0) (hb : b < 0) : Int.land a b < 0 := by
  cases a with
  | ofNat m => exact absurd ha (not_lt.2 (Int.natCast_nonneg m))
  | negSucc m =>
      cases b with
      | ofNat n => exact absurd hb (not_lt.2 (Int.natCast_nonneg n))
      | negSucc n => exact Int.negSucc_lt_zero _

theorem lor_neg_left (a b : ℤ) (ha : a < 0) : Int.lor a b < 0 := by
  cases a with
  | ofNat m => exact absurd ha (not_lt.2 (Int.natCast_nonneg m))
  | negSucc m =>
      cases b with
      | ofNat n => exact Int.negSucc_lt_zero _
      | negSucc n => exact Int.negSucc_lt_zero _

theorem lor_neg_right (a b : ℤ) (hb : b < 0) : Int.lor a b < 0 := by
  cases b with
  | ofNat n => exact absurd hb (not_lt.2 (Int.natCast_nonneg n))
  | negSucc n =>
      cases a with
      | ofNat m => exact Int.negSucc_lt_zero _
      | negSucc m => exact Int.negSucc_lt_zero _

theorem lor_zero_zero : Int.lor 0 0 = 0 := rfl

theorem lor_pos_pos (a b : ℤ) (ha : 0 < a) (hb : 0 < b) : 0 < Int.lor a b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          have h1 : 0 < m := Int.natCast_pos.mp ha
          show (0 : ℤ) < ((Nat.lor m n : ℕ) : ℤ)
          exact_mod_cast nat_lor_pos m n h1
      | negSucc n => exact absurd hb (not_lt.2 (Int.negSucc_lt_zero n).le)
  | negSucc m => exact absurd ha (not_lt.2 (Int.negSucc_lt_zero m).le)

end IntFacts

/-! ### Pointwise soundness of the operator tables -/

/-- The pointwise soundness of the sign tables of Part 1, for *every* operator
(including `/`, after the table fix: `1/2 = 0`, so `(+, +) ↦ ⊤`): for all integers
`a b` with `b ≠ 0` when the operator divides, the value of the concrete operation is a
member of `γ` of the value of the abstract one. -/
theorem evalBinOpVal_mem_gamma (op : Op) (a b : ℤ)
    (hb : op = Op.div ∨ op = Op.mod → b ≠ 0) :
    evalBinOpVal op a b ∈ gamma (evalBinOp op (signOf a) (signOf b)) := by
  cases op with
  | add =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb'] <;> simp [evalBinOpVal, evalBinOp, gamma] <;> omega
  | sub =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb'] <;> simp [evalBinOpVal, evalBinOp, gamma] <;> omega
  | div =>
      -- the fixed table: `0 / x = 0` and division by zero aborts; everything else `⊤`
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb']
      · exact Set.mem_univ _
      · exact Set.mem_univ _
      · exact absurd hbb (hb (Or.inl rfl))
      · exact Set.mem_univ _
      · exact Set.mem_univ _
      · exact absurd hbb (hb (Or.inl rfl))
      · rw [show evalBinOpVal Op.div a b = a.fdiv b from rfl, ha, Int.zero_fdiv]
        exact Set.mem_singleton_iff.2 rfl
      · rw [show evalBinOpVal Op.div a b = a.fdiv b from rfl, ha, Int.zero_fdiv]
        exact Set.mem_singleton_iff.2 rfl
      · exact absurd hbb (hb (Or.inl rfl))
  | mod =>
      -- the table: `0 mod anything = 0`, everything else is `⊤`
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb']
      · exact Set.mem_univ _
      · exact Set.mem_univ _
      · exact absurd hbb (hb (Or.inr rfl))
      · exact Set.mem_univ _
      · exact Set.mem_univ _
      · exact absurd hbb (hb (Or.inr rfl))
      · rw [show evalBinOpVal Op.mod a b = a.fmod b from rfl, ha, Int.zero_fmod]
        exact Set.mem_singleton_iff.2 rfl
      · rw [show evalBinOpVal Op.mod a b = a.fmod b from rfl, ha, Int.zero_fmod]
        exact Set.mem_singleton_iff.2 rfl
      · exact absurd hbb (hb (Or.inr rfl))
  | mul =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb']
      · exact show (0 : ℤ) < a * b from Int.mul_pos ha hbb
      · exact show a * b < 0 from Int.mul_neg_of_pos_of_neg ha hbb
      · rw [show evalBinOpVal Op.mul a b = a * b from rfl, hbb, mul_zero]
        exact Set.mem_singleton_iff.2 rfl
      · exact show a * b < 0 from Int.mul_neg_of_neg_of_pos ha hbb
      · exact show (0 : ℤ) < a * b from Int.mul_pos_of_neg_of_neg ha hbb
      · rw [show evalBinOpVal Op.mul a b = a * b from rfl, hbb, mul_zero]
        exact Set.mem_singleton_iff.2 rfl
      · rw [show evalBinOpVal Op.mul a b = a * b from rfl, ha, zero_mul]
        exact Set.mem_singleton_iff.2 rfl
      · rw [show evalBinOpVal Op.mul a b = a * b from rfl, ha, zero_mul]
        exact Set.mem_singleton_iff.2 rfl
      · rw [show evalBinOpVal Op.mul a b = a * b from rfl, ha, hbb, zero_mul]
        exact Set.mem_singleton_iff.2 rfl
  | gt =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb'] <;>
        simp [evalBinOpVal, evalBinOp, gamma] <;> (try split_ifs) <;> omega
  | lt =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb'] <;>
        simp [evalBinOpVal, evalBinOp, gamma] <;> (try split_ifs) <;> omega
  | eq =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb'] <;>
        simp [evalBinOpVal, evalBinOp, gamma] <;> (try split_ifs) <;> omega
  | and_ =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb']
      · exact Set.mem_univ _
      · exact Set.mem_univ _
      · rw [show evalBinOpVal Op.and_ a b = Int.land a b from rfl, hbb, land_zero_right]
        exact Set.mem_singleton_iff.2 rfl
      · exact Set.mem_univ _
      · exact land_neg_neg a b ha hbb
      · rw [show evalBinOpVal Op.and_ a b = Int.land a b from rfl, hbb, land_zero_right]
        exact Set.mem_singleton_iff.2 rfl
      · rw [show evalBinOpVal Op.and_ a b = Int.land a b from rfl, ha, land_zero_left]
        exact Set.mem_singleton_iff.2 rfl
      · rw [show evalBinOpVal Op.and_ a b = Int.land a b from rfl, ha, land_zero_left]
        exact Set.mem_singleton_iff.2 rfl
      · rw [show evalBinOpVal Op.and_ a b = Int.land a b from rfl, ha, hbb,
          land_zero_left]
        exact Set.mem_singleton_iff.2 rfl
  | or_ =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases signOf_cases b with ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ | ⟨hbb, hb'⟩ <;>
        rw [ha', hb']
      · exact lor_pos_pos a b ha hbb
      · exact lor_neg_right a b hbb
      · exact Set.mem_univ _
      · exact lor_neg_left a b ha
      · exact lor_neg_left a b ha
      · exact lor_neg_left a b ha
      · exact Set.mem_univ _
      · exact lor_neg_right a b hbb
      · rw [show evalBinOpVal Op.or_ a b = Int.lor a b from rfl, ha, hbb,
          lor_zero_zero]
        exact Set.mem_singleton_iff.2 rfl

/-! ### Lifting the pointwise soundness through the pieces of `G` -/

/-- The operator-level soundness: the concrete operator on sets is contained in `γ` of
the abstract operator on abstractions, for every operator.

The proof is uniform: a value of `evalBinOpSet op s₁ s₂` is `f a b` for some `a ∈ s₁`,
`b ∈ s₂`; by the pointwise lemma it lies in `γ (evalBinOp op (signOf a) (signOf b))`,
which is below `γ (evalBinOp op (α s₁) (α s₂))` because the tables are monotone
(Part 1) and `signOf a ≤ α s₁` for `a ∈ s₁`. -/
theorem evalBinOpSet_sound (op : Op) (s₁ s₂ : Set ℤ) :
    evalBinOpSet op s₁ s₂ ⊆ gamma (evalBinOp op (alpha s₁) (alpha s₂)) := by
  intro c hc
  rw [evalBinOpSet] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  obtain ⟨hb', hb0⟩ := mem_divisorsOf_iff.1 hb
  have hle : evalBinOp op (signOf a) (signOf b) ≤ evalBinOp op (alpha s₁) (alpha s₂) :=
    evalBinOp_monotone op _ _ _ _ (signOf_le_alpha ha) (signOf_le_alpha hb')
  exact gamma_subset hle (evalBinOpVal_mem_gamma op a b hb0)

theorem evalUnOpVal_mem_gamma (op : UnOp) (a : ℤ) :
    evalUnOpVal op a ∈ gamma (evalUnOp op (signOf a)) := by
  cases op with
  | not =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rw [ha'] <;>
        simp only [evalUnOpVal, evalUnOp, gamma, Set.mem_ofPred_eq,
          Set.mem_singleton_iff] <;>
        (try split_ifs) <;> omega
  | neg =>
      rcases signOf_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rw [ha'] <;>
        simp [evalUnOpVal, evalUnOp, gamma, Set.mem_singleton_iff, ha]

theorem evalUnOpSet_sound (op : UnOp) (s : Set ℤ) :
    evalUnOpSet op s ⊆ gamma (evalUnOp op (alpha s)) := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := hc
  exact gamma_subset (evalUnOp_monotone op _ _ (signOf_le_alpha ha))
    (evalUnOpVal_mem_gamma op a)

end LocalSoundness

/-! ## The soundness of sign analysis -/

section Sound

variable {V : Type*}

/-- The expression-level soundness: evaluating an expression in a concretized abstract
state yields a subset of the concretization of its abstract value. -/
theorem evalSet_sound (e : Expr V) (σ : V → Sign) :
    evalSet (fun v => gamma (σ v)) e ⊆ gamma (evalSign σ e) := by
  induction e with
  | var v => intro n hn; exact hn
  | int n =>
      intro m hm
      rw [mem_gamma_iff]
      have hmn : m = n := Set.mem_singleton_iff.1 hm
      subst hmn
      exact le_refl _
  | binop op e₁ e₂ ih₁ ih₂ =>
      intro c hc
      rw [evalSet, evalBinOpSet] at hc
      obtain ⟨a, ha, b, hb, rfl⟩ := hc
      obtain ⟨hb', hb0⟩ := mem_divisorsOf_iff.1 hb
      -- the concrete value comes from concretized abstract values of the subterms
      have hmem : evalBinOpVal op a b ∈
          evalBinOpSet op (gamma (evalSign σ e₁)) (gamma (evalSign σ e₂)) := by
        rw [evalBinOpSet]
        exact ⟨a, ih₁ ha, b,
          mem_divisorsOf_iff.2 ⟨ih₂ hb', fun h' => hb0 h'⟩, rfl⟩
      -- the table is sound on those, and `α ∘ γ ≤ id` on the way out
      have h1 := evalBinOpSet_sound op (gamma (evalSign σ e₁))
        (gamma (evalSign σ e₂)) hmem
      exact gamma_subset
        (evalBinOp_monotone op _ _ _ _ (alpha_gamma_le _) (alpha_gamma_le _)) h1
  | unop op e ih =>
      intro c hc
      rw [evalSet, evalUnOpSet] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      have h1 : evalUnOpVal op a ∈ evalUnOpSet op (gamma (evalSign σ e)) := by
        rw [evalUnOpSet]
        exact ⟨a, ih ha, rfl⟩
      have h2 := evalUnOpSet_sound op _ h1
      exact gamma_subset (evalUnOp_monotone op _ _ (alpha_gamma_le _)) h2

variable [DecidableEq V]

/-- The statement-level soundness: the collecting-semantics transfer of a concretized
abstract state is contained in the concretization of the abstract transfer. -/
theorem transferFnSet_sound (s : Stmt V) (σ : V → Sign) (v : V) (c : ℤ)
    (hc : c ∈ transferFnSet s (fun v => gamma (σ v)) v) :
    c ∈ gamma (transferFn s σ v) := by
  match s with
  | .assign var expr =>
      by_cases hv : v = var
      · simp only [transferFnSet, transferFn, update, hv, ite_true] at hc ⊢
        exact evalSet_sound expr σ hc
      · simp only [transferFnSet, transferFn, update, if_neg hv] at hc ⊢
        exact hc
  | .input var =>
      by_cases hv : v = var
      · simp only [transferFnSet, transferFn, update, hv, ite_true, gamma] at hc ⊢
        exact hc
      · simp only [transferFnSet, transferFn, update, if_neg hv] at hc ⊢
        exact hc
  | .if_goto cond label => exact hc
  | .put expr => exact hc
  | .put_char expr => exact hc

variable {ι : Type*}

omit [DecidableEq V] in
/-- A concrete joined state is contained in the concretization of the abstract joined
state (the `JOIN` piece of `G`). -/
theorem le_gamma_sup_apply (s : Finset ι) (X : ι → V → Sign) (v : V) :
    (s.sup (gammaVec X)) v ⊆ gamma ((s.sup X) v) := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro a ha
      rw [Finset.sup_empty] at ha
      exact absurd ha (by simp)
  | insert j s hjs ih =>
      intro a ha
      rw [Finset.sup_insert, Pi.sup_apply] at ha ⊢
      rcases (Set.mem_union _ _ _).1 ha with h | h
      · exact gamma_subset le_sup_left h
      · exact gamma_subset le_sup_right (ih h)

/-- **The soundness morphism between the constraint functions**: `G ∘ γ' ⊑ γ' ∘ F` —
the hypothesis of Theorem 2, proved "by decomposing `F` and `G` into small pieces". -/
theorem collectingF_le_gammaVec_dfaF (pred : ι → Finset ι) (stmt : ι → Stmt V)
    (X : ι → V → Sign) :
    collectingF pred stmt (gammaVec X) ≤ gammaVec (dfaF pred stmt X) := by
  intro i v c hc
  -- the joined concrete state is below the concretization of the joined abstract state
  have h1 : (pred i).sup (gammaVec X) ≤ (fun v => gamma ((pred i).sup X v)) :=
    fun v => le_gamma_sup_apply (pred i) X v
  -- transfer functions are monotone, and sound on concretized states
  have h2 : ∀ v, ∀ c : ℤ, c ∈ transferFnSet (stmt i) ((pred i).sup (gammaVec X)) v →
      c ∈ transferFnSet (stmt i) (fun v => gamma ((pred i).sup X v)) v :=
    transferFnSet_monotone (stmt i) h1
  exact transferFnSet_sound (stmt i) ((pred i).sup X) v c (h2 v c hc)

/-- **The soundness of sign analysis** (Theorem 2, instantiated): the least solution of
the abstract constraint equations (2) of Part 1 is a sound over-approximation of the
collecting semantics: the abstraction `α'` of the least fixed point of `G` (equation
(1)) is below the least fixed point of `F` (equation (2)). -/
theorem sign_analysis_sound (pred : ι → Finset ι) (stmt : ι → Stmt V) :
    alphaVec (lfp (collectingF pred stmt)) ≤ lfp (dfaF pred stmt) :=
  lfp_sound (dfaF_monotone pred stmt) (collectingF_monotone pred stmt)
    galoisConnection_alphaVec_gammaVec
    (collectingF_le_gammaVec_dfaF pred stmt)

end Sound

end Stapl

namespace CategoryTheory

/-! ## Soundness of an estimate, categorically

The post sets up the general problem: estimate a functor `G : C₁ ⥤ C₂` (the concrete
semantics) by a functor `F : D₁ ⥤ D₂` (the abstract analysis), given adjunction pairs
`L₁ ⊣ R₁` between `C₁`, `D₁` and `L₂ ⊣ R₂` between `C₂`, `D₂` (in the sign analysis
instance of the post: `C₁ = C₂ = 𝒫(ℤ)^|S|`, `D₁ = D₂ = 𝒮^|S|`, `L₁ = L₂ = α'`,
`R₁ = R₂ = γ'`, `G` from the equations (1), `F` from the equations (2) of Part 1; the
introductory sentence of the post's section swaps `F` and `G`). -/

section SoundnessDefs

variable {C₁ : Type*} [Category C₁] {D₁ : Type*} [Category D₁]
  {C₂ : Type*} [Category C₂] {D₂ : Type*} [Category D₂]

/-- The post's first definition of soundness, via the left adjoints (abstractions): for
every `c ∈ C₁` there is a morphism `L₂ (G c) ⟶ F (L₁ c)` in `D₂`. The estimate is
pessimistic: the abstraction of the concrete semantics is *above* the abstract analysis
of the abstraction. -/
def IsSoundEstimateViaLeft (F : D₁ ⥤ D₂) (G : C₁ ⥤ C₂) (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) :
    Prop := ∀ c : C₁, Nonempty (L₂.obj (G.obj c) ⟶ F.obj (L₁.obj c))

/-- The post's second ("alternative") definition of soundness, via the right adjoints
(concretizations): for every `d ∈ D₁` there is a morphism `G (R₁ d) ⟶ R₂ (F d)` — a
morphism of `C₂` (the post still says "in `D₂`", but `G (R₁ d)` and `R₂ (F d)` are
objects of `C₂`). This is the soundness hypothesis of Theorem 2 (`lfp_sound`). -/
def IsSoundEstimateViaRight (F : D₁ ⥤ D₂) (G : C₁ ⥤ C₂) (R₁ : D₁ ⥤ C₁) (R₂ : D₂ ⥤ C₂) :
    Prop := ∀ d : D₁, Nonempty (G.obj (R₁.obj d) ⟶ R₂.obj (F.obj d))

variable {F : D₁ ⥤ D₂} {G : C₁ ⥤ C₂} {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁}
  {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}

/-- **The two definitions of soundness are equivalent** (given the adjunction pairs):
transposing along `L₂ ⊣ R₂` and composing with the unit of `L₁ ⊣ R₁` turns the second
into the first, and dually with the counit.

So the exercise of the SPA textbook that the post's footnote doubts is right after all —
with the arrows pointing the "pessimistic" way there is no counterexample; the
counterexample in an early draft of the post only separated the two definitions with
the arrows flipped (and the one currently in the post does not apply: its `L₁ ⊣ R₁` is
not an adjunction, see `not_adjLcRc` below). -/
theorem soundViaLeft_iff_soundViaRight (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) :
    IsSoundEstimateViaLeft F G L₁ L₂ ↔ IsSoundEstimateViaRight F G R₁ R₂ := by
  constructor
  · -- left → right: transpose, then follow the counit of `L₁ ⊣ R₁`
    intro hleft d
    obtain ⟨m⟩ := hleft (R₁.obj d)
    exact ⟨(adj₂.homEquiv (G.obj (R₁.obj d)) (F.obj (L₁.obj (R₁.obj d)))) m ≫
      R₂.map (F.map (adj₁.counit.app d))⟩
  · -- right → left: follow the unit of `L₁ ⊣ R₁`, then transpose
    intro hright c
    obtain ⟨m⟩ := hright (L₁.obj c)
    exact ⟨(adj₂.homEquiv (G.obj c) (F.obj (L₁.obj c))).symm
      (G.map (adj₁.unit.app c) ≫ m)⟩

end SoundnessDefs

/-! ### The counterexample of the post

The post doubts the equivalence above and gives a counterexample: `C₁` is the category
with one object and an identity morphism, `C₂ = D₁ = D₂` have two objects `0 < 1` with
a single non-trivial morphism `0 ⟶ 1`, `R₁` "maps everything into `1`", the other
functors are (essentially) identities, and — the post computes —
`F (L₁ c) = L₂ (G c) = G (R₁ d) = 1` and `R₂ (F d) = d`, so the morphism of the first
definition exists (the identity on `1`) while for `d = 0` there is no morphism
`G (R₁ 0) = 1 ⟶ 0 = R₂ (F 0)`.

The computation is right, but the counterexample does not satisfy its own hypotheses:
`L₁ ⊣ R₁` fails. Since `L₁ c = 1` and `C₁` has a single object, `R₁` is forced to be
constant and the adjunction would give `Hom (1, d) ≃ Hom (point, point)` for every
`d : Two` — but `Hom (1, 0) = ∅` while `Hom (point, point)` is a singleton. In fact
*no* counterexample exists, by `soundViaLeft_iff_soundViaRight`. -/

section Counterexample

/-- The category with a single object `point` and its identity (the `C₁` of the post). -/
inductive One where
  | point
  deriving DecidableEq

instance : LE One := ⟨fun _ _ => True⟩

instance : Preorder One where
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- The category with two objects `0 < 1`: "two objects `0, 1` with a non-trivial
morphism `0 ⟶ 1`". As a lattice it is the two-element chain. -/
inductive Two where
  | zero | one
  deriving DecidableEq

instance : LE Two := ⟨fun a b => a = Two.zero ∨ b = Two.one⟩

instance : DecidableRel ((· ≤ ·) : Two → Two → Prop) :=
  fun a b => decidable_of_iff (a = Two.zero ∨ b = Two.one) Iff.rfl

instance : Fintype Two := ⟨{Two.zero, Two.one}, by intro x; cases x <;> simp⟩

instance : Preorder Two where
  le_refl := by decide
  le_trans := by decide

-- (the categories are automatically induced by `Preorder.smallCategory`)

/-- `L₁` of the post's counterexample: maps the unique object of `C₁` to `1`. -/
def Lc : One ⥤ Two := (Functor.const One (C := Two)).obj Two.one

/-- `R₁` of the post's counterexample: maps everything into the unique object of `C₁`. -/
def Rc : Two ⥤ One := (Functor.const Two (C := One)).obj One.point

/-- **The `L₁ ⊣ R₁` of the post's counterexample is not an adjunction**: transposing
the identity along it would give a morphism `1 = L₁ point ⟶ 0` in `Two`, i.e. `1 ≤ 0`,
which is false. -/
theorem not_adjLcRc : ¬ Nonempty (Lc ⊣ Rc) := by
  rintro ⟨adj⟩
  have h1 : Nonempty (Lc.obj One.point ⟶ Two.zero) :=
    ⟨(adj.homEquiv One.point Two.zero).symm (𝟙 One.point)⟩
  obtain ⟨f⟩ := h1
  have h2 : Two.one ≤ Two.zero := f.le
  exact absurd h2 (by decide)

end Counterexample

/-! ### The instance: back to lattices and monotone maps

In the preorder categories of the sign analysis instance, morphisms are inequalities, so
the two definitions read `α₂ (G c) ≤ F (α₁ c)` and `G (γ₁ d) ≤ γ₂ (F d)` — the latter is
exactly the hypothesis of Theorem 2, `collectingF_le_gammaVec_dfaF`. -/

section Instance

variable {X : Type*} [Preorder X] {Y : Type*} [Preorder Y]
  {X' : Type*} [Preorder X'] {Y' : Type*} [Preorder Y']

/-- In a preorder category, the existence of a morphism is the inequality. -/
theorem nonempty_hom_iff_le {x y : X} : Nonempty (x ⟶ y) ↔ x ≤ y :=
  ⟨fun ⟨f⟩ => f.le, fun h => ⟨homOfLE h⟩⟩

/-- The equivalence of the two soundness definitions in the lattice / monotone-map
world (the sign analysis instance): `α₂ ∘ G ⊒ F ∘ α₁` iff `G ∘ γ₁ ⊑ γ₂ ∘ F`. -/
example {α₁ : X → Y} {γ₁ : Y → X} {α₂ : X' → Y'} {γ₂ : Y' → X'}
    {F : Y → Y'} {G : X → X'} (gc₁ : GaloisConnection α₁ γ₁)
    (gc₂ : GaloisConnection α₂ γ₂) (hF : Monotone F) (hG : Monotone G) :
    (∀ c : X, α₂ (G c) ≤ F (α₁ c)) ↔ (∀ d : Y, G (γ₁ d) ≤ γ₂ (F d)) := by
  have h := soundViaLeft_iff_soundViaRight (F := hF.functor) (G := hG.functor)
    (L₁ := (GaloisConnection.monotone_l gc₁).functor)
    (R₁ := (GaloisConnection.monotone_u gc₁).functor)
    (L₂ := (GaloisConnection.monotone_l gc₂).functor)
    (R₂ := (GaloisConnection.monotone_u gc₂).functor)
    gc₁.adjunction gc₂.adjunction
  constructor
  · intro hl d
    exact nonempty_hom_iff_le.1 (h.1 (fun c => ⟨homOfLE (hl c)⟩) d)
  · intro hr c
    exact nonempty_hom_iff_le.1 (h.2 (fun d => ⟨homOfLE (hr d)⟩) c)

end Instance

end CategoryTheory
