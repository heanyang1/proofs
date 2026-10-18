/-
Formalization of the blog post
  "Data Flow Analysis with Category Theory" (2026-08-09).
-/

import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Functor.Hom
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Adjunctions for data flow analysis

This file formalizes, in the order in which they appear in the blog post, the provable
claims of "Data Flow Analysis with Category Theory".

## Basic concepts

* A lattice is a *thin* category, so isomorphic objects in a partial order are equal
  (`Preorder.iso_eq`).
* A function between lattices is a functor iff it is monotone (`exists_functor_iff`).

## Universal constructions

* Initial and terminal objects are unique up to isomorphism (`isoOfIsInitial`,
  `isoOfIsTerminal`), proved by hand as in the post.
* In a complete lattice, `⊤` is terminal, `⊥` is initial, `⨅` is the categorical product
  and `⨆` is the categorical coproduct.

## Bifunctors

* The square built from `F(f, id)` and `F(id, g)` commutes (`bifunctor_commute`);
  this is the post's `bifunctor-commute`.
* **Proposition** (`bifunctor-construct`): functors `F_Y : C₁ ⥤ D` (one for each `Y`) and
  `F_X : C₂ ⥤ D` (one for each `X`) whose object functions agree and which satisfy the
  square condition `F_{Y₂} f ∘ F_{X₁} g = F_{X₂} g ∘ F_{Y₁} f` assemble into a bifunctor
  `C₁ × C₂ ⥤ D` (`mkBifunctor`); its partial applications `F(*, Y)` and `F(X, *)` act as
  `F_Y` and `F_X` (`mkBifunctor_map_compLeft`, `mkBifunctor_map_compRight`).
* **Proposition** (`bifunctor-natural`): a family of morphisms `α_{X,Y}` is a natural
  transformation of bifunctors iff it is natural in each variable separately
  (`bifunctor_naturality_iff`).
* The hom bifunctor `𝒞ᵒᵖ × 𝒞 ⥤ Type` of the post is `Functor.hom`.

## Adjunctions

* **Lemma 1** (`Adjunction.existsUnique_counit`, `Adjunction.existsUnique_unit`,
  `Adjunction.mkOfUniqueCounit`, `Adjunction.mkOfUniqueUnit`, `Adjunction.lemma1`):
  `L ⊣ R` iff there are a counit `ε` and a unit `η` with the unique factorization
  properties of the post's Lemma 1; in fact each claim separately is already equivalent
  to `L ⊣ R`.
* `lemma1_claims_not_triangle`: the two claims of Lemma 1 do *not* imply the triangle
  identities for the given `η` and `ε`, so a pair `(η, ε)` satisfying the claims cannot
  in general be kept as the unit and counit of the adjunction; the post's "if" direction
  instead constructs the transposition `φ_{c,d}(f) = R f ∘ η_d` and derives bijectivity
  from claim 2, which is `Adjunction.mkOfUniqueUnit` below (dually,
  `Adjunction.mkOfUniqueCounit` uses claim 1).
* **Proposition 4** (`Adjunction.isTerminal_obj`): a right adjoint preserves terminal
  objects.
* **Proposition 5** (`Adjunction.isLimit_mapFan`): a right adjoint preserves products; the
  existence part of the statement is `Adjunction.hasProduct_map`, and
  `Adjunction.isLimit_mapFan_pi` identifies the product as `G.obj (∏ᶜ f)`.
* The dual statements ("similarly, left adjoints preserve initial objects and coproducts"):
  `Adjunction.isInitial_obj`, `Adjunction.isColimit_mapCofan`, `Adjunction.hasCoproduct_map`,
  `Adjunction.isColimit_mapCofan_sigma`.
* Corollaries (not in the post), instantiating Propositions 4 and 5 in complete lattices:
  right adjoints preserve `⨅` and `⊤` (`inf_eq_of_gc`, `top_eq_of_gc`), and left adjoints
  preserve `⨆` and `⊥` (`sup_eq_of_gc`, `bot_eq_of_gc`).
* **Proposition 6** (`galoisConnection_leftAdjointOfPreservesInf`): a monotone map between
  complete lattices preserving all infima has a left adjoint, namely
  `L d = ⨅ {c | d ≤ R c}` (`leftAdjointOfPreservesInf`).
* The remark that "Proposition 6 doesn't hold in general": the counterexample
  `prop3_fails_for_categories`, a functor preserving all limits (in particular all products)
  with no left adjoint.
* **Proposition 7** (`Adjunction.prod`): if `L₁ ⊣ R₁` and `L₂ ⊣ R₂` are adjunction pairs,
  then the product functors `L₁.prod L₂ : D₁ × D₂ ⥤ C₁ × C₂` and
  `R₁.prod R₂ : C₁ × C₂ ⥤ D₁ × D₂` form an adjunction pair.
* **Proposition 8** (`Adjunction.postcompose`): if `L ⊣ R` is an adjunction pair, then for
  every category `I`, postcomposition with `L` and postcomposition with `R` form an
  adjunction pair between the functor categories `I ⥤ D` and `I ⥤ C`.

Mathlib already contains Proposition 8 as `CategoryTheory.Adjunction.whiskerRight`; it is
reproved here (with the same construction) for completeness, and it has more general
versions of Propositions 4 and 5 (`Adjunction.rightAdjoint_preservesLimits`,
`Adjunction.leftAdjoint_preservesColimits`).

## Appendix: the equivalence proof, Corollary 1

The equivalence of the two definitions of adjunctions is `Adjunction.lemma1` above:
Mathlib's `Adjunction.homEquiv` is the isomorphism `φ_{c,d}` of the post (defined from the
unit and counit, and natural in both arguments). The (η, ε ⇒ φ) direction of the post's
appendix constructs `φ_{c,d}(f) = R f ∘ η_d` and derives bijectivity from the uniqueness
in claim 2, exactly as in `Adjunction.mkOfUniqueUnit`; the (φ ⇒ η, ε) direction sends the
identity morphisms through `φ` to obtain the unit and the counit. What the appendix's
argument does not give — and what `lemma1_claims_not_triangle` shows cannot be given —
is that an arbitrary pair `(η, ε)` satisfying the two claims satisfies the triangle
identities.

What survives is Corollary 1, which is definitional in Mathlib: `homEquiv` is *defined*
by `φ_{c,d} (f) = η_d ≫ R f` and `φ⁻¹_{c,d} (g) = L g ≫ ε_c`, and the triangle identities
are (components of) the `left_triangle_components` and `right_triangle_components` fields
of `Adjunction`; they are quoted at the end of this file, as in the post's appendix.
-/

namespace CategoryTheory

open Category CategoryTheory.Functor CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ v₅ w u₁ u₂ u₃ u₄ u₅

/-! ## Basic concepts: lattices as categories -/

section Basics

variable {X : Type u₁} [PartialOrder X] {Y : Type u₂} [Preorder Y]

/-- A lattice is a *thin* category, so any two isomorphic objects are equal
(the post derives this from reflexivity of `≤`). -/
theorem Preorder.iso_eq {x y : X} (e : x ≅ y) : x = y :=
  le_antisymm e.hom.le e.inv.le

/-- A function between preorders is a functor between the associated categories if and only
if it is monotone (the post: "a function between lattices is a functor iff it is monotone"). -/
theorem exists_functor_iff {f : X → Y} : (∃ F : X ⥤ Y, F.obj = f) ↔ Monotone f :=
  ⟨fun ⟨F, hF⟩ => hF ▸ F.monotone, fun h => ⟨h.functor, rfl⟩⟩

end Basics

/-! ## Universal constructions -/

/-! ### Initial and terminal objects are unique up to isomorphism -/

section Unique

variable {A : Type u₃} [Category.{v₃} A]

/-- Two initial objects are isomorphic: by initiality there are unique morphisms both ways,
and their composites must be the identities. (Mathlib: `IsInitial.uniqueUpToIso`.) -/
def isoOfIsInitial {Z W : A} (hI : IsInitial Z) (hI' : IsInitial W) : Z ≅ W where
  hom := hI.to W
  inv := hI'.to Z

/-- Two terminal objects are isomorphic, dually. (Mathlib: `IsTerminal.uniqueUpToIso`.) -/
def isoOfIsTerminal {Z W : A} (hT : IsTerminal Z) (hT' : IsTerminal W) : Z ≅ W where
  hom := hT'.from Z
  inv := hT.from W

end Unique

/-! ### The dictionary between lattices and categories -/

section Dictionary

variable {L : Type u₃} [CompleteLattice L] {ι : Type u₄}

/-- In a lattice, the terminal object is `⊤`. -/
example : IsTerminal (⊤ : L) := Preorder.isTerminalTop L

/-- In a lattice, the initial object is `⊥`. -/
example : IsInitial (⊥ : L) := Preorder.isInitialBot L

/-- In a complete lattice, the product of a family is its infimum. -/
example (f : ι → L) :
    IsLimit (Fan.mk (⨅ i, f i) fun i ↦ homOfLE (iInf_le f i)) :=
  Preorder.isLimitIInf f

/-- In a complete lattice, the coproduct of a family is its supremum. -/
example (f : ι → L) :
    IsColimit (Cofan.mk (⨆ i, f i) fun i ↦ homOfLE (le_iSup f i)) :=
  Preorder.isColimitISup f

end Dictionary

/-! ## Bifunctors

A *bifunctor* is a functor `F : C₁ × C₂ ⥤ D` out of a product category. For an object
`Y : C₂`, the post writes `F(*, Y)` for the functor `sectL C₁ Y ⋙ F : C₁ ⥤ D`, and
`F(X, *)` for the functor `sectR X C₂ ⋙ F : C₂ ⥤ D`. -/

section Bifunctors

open CategoryTheory.Prod

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D : Type u₃} [Category.{v₃} D]

/-- **Proposition** (`bifunctor-commute` in the post): for a bifunctor `F : C₁ × C₂ ⥤ D`
and morphisms `f : X₁ ⟶ X₂`, `g : Y₁ ⟶ Y₂`, the square with horizontal maps `F(f, id)`
and vertical maps `F(id, g)` commutes. Both paths are `F.map (f, g)`, since
`(f, g) = (f, 𝟙) ≫ (𝟙, g) = (𝟙, g) ≫ (f, 𝟙)`. -/
theorem bifunctor_commute (F : C₁ × C₂ ⥤ D) {X₁ X₂ : C₁} {Y₁ Y₂ : C₂}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    F.map (𝟙 X₁ ×ₘ g) ≫ F.map (f ×ₘ 𝟙 Y₂) = F.map (f ×ₘ 𝟙 Y₁) ≫ F.map (𝟙 X₂ ×ₘ g) :=
  by simp [← F.map_comp]

variable {FY : C₂ → (C₁ ⥤ D)} {FX : C₁ → (C₂ ⥤ D)}

/-- The action on morphisms of the bifunctor constructed by `mkBifunctor`: a morphism
`(f, g) : (X₁, Y₁) ⟶ (X₂, Y₂)` is mapped to `F_{Y₂}(f) ∘ F_{X₁}(g)` (the post's
definition of `F(f, g)`), transported along the object identifications. -/
def mkBifunctorMap (hobj : ∀ (X : C₁) (Y : C₂), (FY Y).obj X = (FX X).obj Y)
    {p q : C₁ × C₂} (m : p ⟶ q) : (FY p.2).obj p.1 ⟶ (FY q.2).obj q.1 :=
  eqToHom (hobj p.1 p.2) ≫ (FX p.1).map m.2 ≫ eqToHom (hobj p.1 q.2).symm ≫ (FY q.2).map m.1

/-- **Proposition** (`bifunctor-construct` in the post): given a functor `F_Y : C₁ ⥤ D`
for every `Y : C₂` and a functor `F_X : C₂ ⥤ D` for every `X : C₁` (the post's `F(*, Y)`
and `F(X, *)`) such that

1. `F_Y X = F_X Y` for every `X` and `Y`, and
2. for all `f : X₁ ⟶ X₂` and `g : Y₁ ⟶ Y₂`, the two routes
   `F_{Y₂}(f) ∘ F_{X₁}(g)` and `F_{X₂}(g) ∘ F_{Y₁}(f)` (transported along the object
   identifications of 1) agree,

there is a bifunctor `F : C₁ × C₂ ⥤ D` with `F.obj (X, Y) = F_Y X` and
`F(f, g) = F_{Y₂}(f) ∘ F_{X₁}(g)`; its partial applications `F(*, Y)` and `F(X, *)` act
as the given functors (`mkBifunctor_map_compLeft`, `mkBifunctor_map_compRight`). -/
def mkBifunctor
    (hobj : ∀ (X : C₁) (Y : C₂), (FY Y).obj X = (FX X).obj Y)
    (hhex : ∀ {X₁ X₂ : C₁} {Y₁ Y₂ : C₂} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
      eqToHom (hobj X₁ Y₁) ≫ (FX X₁).map g ≫ eqToHom (hobj X₁ Y₂).symm ≫ (FY Y₂).map f =
        (FY Y₁).map f ≫ eqToHom (hobj X₂ Y₁) ≫ (FX X₂).map g ≫ eqToHom (hobj X₂ Y₂).symm) :
    C₁ × C₂ ⥤ D where
  obj p := (FY p.2).obj p.1
  map := mkBifunctorMap hobj
  map_id := by
    intro p
    simp [mkBifunctorMap]
  map_comp := by
    intro X Y Z m n
    have key := hhex m.1 n.2
    have keyTail : ∀ {W : D} (t : (FY Z.2).obj Y.1 ⟶ W),
        eqToHom (hobj X.1 Y.2) ≫ (FX X.1).map n.2 ≫ eqToHom (hobj X.1 Z.2).symm ≫
            (FY Z.2).map m.1 ≫ t =
          (FY Y.2).map m.1 ≫ eqToHom (hobj Y.1 Y.2) ≫ (FX Y.1).map n.2 ≫
            eqToHom (hobj Y.1 Z.2).symm ≫ t := by
      intro W t
      have h := congrArg (· ≫ t) key
      simp only [Category.assoc] at h ⊢
      exact h
    show mkBifunctorMap hobj (m ≫ n) = mkBifunctorMap hobj m ≫ mkBifunctorMap hobj n
    simp only [mkBifunctorMap, prod_comp]
    rw [Functor.map_comp (FX X.1), Functor.map_comp (FY Z.2)]
    simp only [Category.assoc]
    rw [← keyTail ((FY Z.2).map n.1)]
    simp

/-- The constructed bifunctor's partial application `F(*, Y)` acts as `F_Y`. -/
theorem mkBifunctor_map_compLeft
    (hobj : ∀ (X : C₁) (Y : C₂), (FY Y).obj X = (FX X).obj Y)
    (hhex : ∀ {X₁ X₂ : C₁} {Y₁ Y₂ : C₂} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
      eqToHom (hobj X₁ Y₁) ≫ (FX X₁).map g ≫ eqToHom (hobj X₁ Y₂).symm ≫ (FY Y₂).map f =
        (FY Y₁).map f ≫ eqToHom (hobj X₂ Y₁) ≫ (FX X₂).map g ≫ eqToHom (hobj X₂ Y₂).symm)
    {X₁ X₂ : C₁} (f : X₁ ⟶ X₂) (Y : C₂) :
    (sectL C₁ Y ⋙ mkBifunctor hobj hhex).map f = (FY Y).map f := by
  simp [mkBifunctor, mkBifunctorMap, sectL]

/-- The constructed bifunctor's partial application `F(X, *)` acts as `F_X`. -/
theorem mkBifunctor_map_compRight
    (hobj : ∀ (X : C₁) (Y : C₂), (FY Y).obj X = (FX X).obj Y)
    (hhex : ∀ {X₁ X₂ : C₁} {Y₁ Y₂ : C₂} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
      eqToHom (hobj X₁ Y₁) ≫ (FX X₁).map g ≫ eqToHom (hobj X₁ Y₂).symm ≫ (FY Y₂).map f =
        (FY Y₁).map f ≫ eqToHom (hobj X₂ Y₁) ≫ (FX X₂).map g ≫ eqToHom (hobj X₂ Y₂).symm)
    (X : C₁) {Y₁ Y₂ : C₂} (g : Y₁ ⟶ Y₂) :
    (sectR X C₂ ⋙ mkBifunctor hobj hhex).map g =
      eqToHom (hobj X Y₁) ≫ (FX X).map g ≫ eqToHom (hobj X Y₂).symm := by
  simp [mkBifunctor, mkBifunctorMap, sectR]

/-- **Proposition** (`bifunctor-natural` in the post): a family of morphisms
`α_{X,Y} : F(X, Y) ⟶ G(X, Y)` is a natural transformation `F ⟶ G` between bifunctors iff
it is natural in each variable separately, i.e. iff `α_X` is a natural transformation
between `F(X, *)` and `G(X, *)` for every `X`, and `α_Y` is one between `F(*, Y)` and
`G(*, Y)` for every `Y`. -/
theorem bifunctor_naturality_iff {F G : C₁ × C₂ ⥤ D}
    (α : ∀ (X : C₁) (Y : C₂), F.obj (X, Y) ⟶ G.obj (X, Y)) :
    (∀ {p q : C₁ × C₂} (m : p ⟶ q), F.map m ≫ α q.1 q.2 = α p.1 p.2 ≫ G.map m) ↔
      (∀ (X : C₁) {Y₁ Y₂ : C₂} (g : Y₁ ⟶ Y₂),
          F.map (𝟙 X ×ₘ g) ≫ α X Y₂ = α X Y₁ ≫ G.map (𝟙 X ×ₘ g)) ∧
        (∀ (Y : C₂) {X₁ X₂ : C₁} (f : X₁ ⟶ X₂),
          F.map (f ×ₘ 𝟙 Y) ≫ α X₂ Y = α X₁ Y ≫ G.map (f ×ₘ 𝟙 Y)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro X Y₁ Y₂ g
      exact h (𝟙 X ×ₘ g)
    · intro Y X₁ X₂ f
      exact h (f ×ₘ 𝟙 Y)
  · rintro ⟨hX, hY⟩ p q m
    calc F.map m ≫ α q.1 q.2
        = (F.map (m.1 ×ₘ 𝟙 p.2) ≫ F.map (𝟙 q.1 ×ₘ m.2)) ≫ α q.1 q.2 := by
          rw [← F.map_comp]; simp
      _ = F.map (m.1 ×ₘ 𝟙 p.2) ≫ (F.map (𝟙 q.1 ×ₘ m.2) ≫ α q.1 q.2) := Category.assoc _ _ _
      _ = F.map (m.1 ×ₘ 𝟙 p.2) ≫ (α q.1 p.2 ≫ G.map (𝟙 q.1 ×ₘ m.2)) := by rw [hX q.1 m.2]
      _ = (F.map (m.1 ×ₘ 𝟙 p.2) ≫ α q.1 p.2) ≫ G.map (𝟙 q.1 ×ₘ m.2) := (Category.assoc _ _ _).symm
      _ = (α p.1 p.2 ≫ G.map (m.1 ×ₘ 𝟙 p.2)) ≫ G.map (𝟙 q.1 ×ₘ m.2) := by rw [hY p.2 m.1]
      _ = α p.1 p.2 ≫ (G.map (m.1 ×ₘ 𝟙 p.2) ≫ G.map (𝟙 q.1 ×ₘ m.2)) := Category.assoc _ _ _
      _ = α p.1 p.2 ≫ G.map m := by rw [← G.map_comp]; simp

/-- The hom bifunctor `𝒞(*, *) : 𝒞ᵒᵖ × 𝒞 ⥤ Type` of the post (denoted `hom` there) is
Mathlib's `Functor.hom`: it maps `(X, Y)` to the hom-set `X.unop ⟶ Y`, and a pair of
morphisms `f : X₁ ⟶ X₂` in `𝒞ᵒᵖ` and `g : Y₁ ⟶ Y₂` acts on `h : X₁.unop ⟶ Y₁` by
`g ∘ h ∘ f.unop` (the post's `g ∘ h ∘ fᵒᵖ`). -/
example (C : Type u₁) [Category.{v₁} C] {X₁ X₂ : Cᵒᵖ} {Y₁ Y₂ : C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : X₁.unop ⟶ Y₁) :
    (Functor.hom C).map (f ×ₘ g) h = f.unop ≫ h ≫ g := rfl

end Bifunctors

/-! ## Adjunctions

### Lemma 1: the unit-counit characterization of adjunctions

The post defines an adjunction `L ⊣ R` by isomorphisms `φ_{c,d} : 𝒞 (L d, c) ≅ 𝒟 (d, R c)`
that are natural in both `c` and `d` (the two squares
`(eq:adjunction-naturality)` of the post); in Mathlib this is
`Adjunction.homEquiv`, with naturality `Adjunction.homEquiv_naturality_left` / `_right`.
Lemma 1 is the equivalent definition via a unit and a counit with *unique factorization
properties*:

1. there is a counit `ε : R ⋙ L ⟶ 𝟭 C` such that every `f : L d ⟶ c` has the form
   `f = ε_c ∘ L g` for a *unique* `g : d ⟶ R c`;
2. there is a unit `η : 𝟭 D ⟶ L ⋙ R` such that every `g : d ⟶ R c` has the form
   `g = η_d ∘ R f` for a *unique* `f : L d ⟶ c`.

The "only if" direction is `Adjunction.existsUnique_counit` and
`Adjunction.existsUnique_unit`, and `Adjunction.lemma1` states the equivalence as in the
post. For the "if" direction it in fact suffices to assume *one* of the two claims:
`Adjunction.mkOfUniqueCounit` constructs the adjunction from claim 1 alone, sending `f`
to the unique `g` and proving naturality from the uniqueness (the counit of the resulting
adjunction is the given `ε`), and dually `Adjunction.mkOfUniqueUnit` uses claim 2 alone
(keeping the given `η` as the unit).

The post's proof of the "if" direction constructs the transposition map
`φ_{c,d}(f) = η_d ∘ R f` and observes that claim 2 says exactly that `φ_{c,d}` is a
bijection, then proves its naturality from that of `η`. This is `Adjunction.mkOfUniqueUnit`
below; note that only claim 2 is used. Dually, `Adjunction.mkOfUniqueCounit` constructs
the adjunction from claim 1 alone, keeping the given `ε` as the counit. What the two
claims do *not* provide is a pair `(η, ε)` satisfying the triangle identities: keeping
both as the unit and counit of the constructed adjunction is not possible in general;
see `lemma1_claims_not_triangle` below. -/

section Lemma1

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : D ⥤ C} {R : C ⥤ D}

namespace Adjunction

/-- **Lemma 1**, claim 1, "only if" direction: every morphism `f : L d ⟶ c` factors as
`f = ε_c ∘ L g` (`f = L.map g ≫ adj.counit.app c` in Lean's composition order) for a
unique `g : d ⟶ R c`, namely `adj.homEquiv d c f`. -/
theorem existsUnique_counit (adj : L ⊣ R) {d : D} {c : C} (f : L.obj d ⟶ c) :
    ∃! g : d ⟶ R.obj c, f = L.map g ≫ adj.counit.app c := by
  refine ⟨adj.homEquiv d c f, ?_, fun g hg => ?_⟩
  · exact ((Adjunction.homEquiv_counit adj d c ((adj.homEquiv d c) f)).trans
      ((adj.homEquiv d c).symm_apply_apply f)).symm
  · have hg' : f = L.map g ≫ adj.counit.app c := hg
    refine (adj.homEquiv d c).symm.injective ?_
    exact (Adjunction.homEquiv_counit adj d c g).trans
      (hg'.symm.trans ((adj.homEquiv d c).symm_apply_apply f).symm)

/-- **Lemma 1**, claim 2, "only if" direction: every morphism `g : d ⟶ R c` factors as
`g = η_d ∘ R f` (`g = adj.unit.app d ≫ R.map f`) for a unique `f : L d ⟶ c`, namely
`(adj.homEquiv d c).symm g`. -/
theorem existsUnique_unit (adj : L ⊣ R) {d : D} {c : C} (g : d ⟶ R.obj c) :
    ∃! f : L.obj d ⟶ c, g = adj.unit.app d ≫ R.map f := by
  refine ⟨(adj.homEquiv d c).symm g, ?_, fun f hf => ?_⟩
  · exact ((Adjunction.homEquiv_unit adj d c ((adj.homEquiv d c).symm g)).trans
      ((adj.homEquiv d c).apply_symm_apply g)).symm
  · have hf' : g = adj.unit.app d ≫ R.map f := hf
    refine (adj.homEquiv d c).injective ?_
    exact (Adjunction.homEquiv_unit adj d c f).trans
      (hf'.symm.trans ((adj.homEquiv d c).apply_symm_apply g).symm)

/-- **Lemma 1**, "if" direction, from claim 1: a natural transformation `ε : R ⋙ L ⟶ 𝟭 C`
such that every `f : L d ⟶ c` is `ε_c ∘ L g` for a unique `g : d ⟶ R c` makes `L` a left
adjoint of `R`.

The isomorphism `φ` sends `f` to the unique `g`; its naturality in `c` (resp. `d`)
follows from the uniqueness of `g` together with the naturality of `ε`, as in the proof
of Lemma 1. Note that only claim 1 is used, even though Lemma 1 assumes both claims;
the counit of the resulting adjunction is the given `ε`
(`Adjunction.mkOfUniqueCounit_counit_app`), while the unit is `homEquiv d (L d) 𝟙`, which
need not be related to the `η` of claim 2 (see `lemma1_claims_not_triangle` below). -/
noncomputable def mkOfUniqueCounit (ε : R ⋙ L ⟶ 𝟭 C)
    (hε : ∀ (d : D) (c : C) (f : L.obj d ⟶ c),
      ∃! g : d ⟶ R.obj c, f = L.map g ≫ ε.app c) : L ⊣ R := by
  choose φ hφ hφuni using hε
  refine mkOfHomEquiv
    { homEquiv := fun d c =>
        ⟨φ d c, fun g => L.map g ≫ ε.app c, fun f => (hφ d c f).symm,
          fun g => (hφuni d c _ g rfl).symm⟩
      homEquiv_naturality_left_symm := by
        intro d' d c k g
        show L.map (k ≫ g) ≫ ε.app c = L.map k ≫ L.map g ≫ ε.app c
        rw [Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := by
        intro d c c' f k
        refine (hφuni d c' (f ≫ k) (φ d c f ≫ R.map k) ?_).symm
        have hnat := ε.naturality k
        simp only [Functor.comp_map, Functor.id_map] at hnat
        calc f ≫ k = (L.map (φ d c f) ≫ ε.app c) ≫ k := by conv_lhs => rw [hφ d c f]
          _ = L.map (φ d c f) ≫ (ε.app c ≫ k) := Category.assoc _ _ _
          _ = L.map (φ d c f) ≫ (L.map (R.map k) ≫ ε.app c') := by rw [hnat]
          _ = (L.map (φ d c f) ≫ L.map (R.map k)) ≫ ε.app c' := (Category.assoc _ _ _).symm
          _ = L.map (φ d c f ≫ R.map k) ≫ ε.app c' := by rw [L.map_comp] }

@[simp]
theorem mkOfUniqueCounit_counit_app (ε : R ⋙ L ⟶ 𝟭 C)
    (hε : ∀ (d : D) (c : C) (f : L.obj d ⟶ c),
      ∃! g : d ⟶ R.obj c, f = L.map g ≫ ε.app c) (c : C) :
    (mkOfUniqueCounit ε hε).counit.app c = ε.app c := by
  simp [mkOfUniqueCounit]

/-- **Lemma 1**, "if" direction, from claim 2: a natural transformation
`η : 𝟭 D ⟶ L ⋙ R` such that every `g : d ⟶ R c` is `η_d ∘ R f` for a unique
`f : L d ⟶ c` makes `L` a left adjoint of `R`. (Dually to `Adjunction.mkOfUniqueCounit`,
the unit of the resulting adjunction is the given `η`, and only claim 2 is used.) -/
noncomputable def mkOfUniqueUnit (η : 𝟭 D ⟶ L ⋙ R)
    (hη : ∀ (d : D) (c : C) (g : d ⟶ R.obj c),
      ∃! f : L.obj d ⟶ c, g = η.app d ≫ R.map f) : L ⊣ R := by
  choose ψ hψ hψuni using hη
  refine mkOfHomEquiv
    { homEquiv := fun d c =>
        ⟨fun f => η.app d ≫ R.map f, ψ d c, fun f => (hψuni d c _ f rfl).symm,
          fun g => (hψ d c g).symm⟩
      homEquiv_naturality_left_symm := by
        intro d' d c k g
        refine (hψuni d' c (k ≫ g) (L.map k ≫ ψ d c g) ?_).symm
        have hnat := η.naturality k
        simp only [Functor.id_map, Functor.comp_map] at hnat
        calc k ≫ g = k ≫ (η.app d ≫ R.map (ψ d c g)) := by conv_lhs => rw [hψ d c g]
          _ = (k ≫ η.app d) ≫ R.map (ψ d c g) := (Category.assoc _ _ _).symm
          _ = (η.app d' ≫ R.map (L.map k)) ≫ R.map (ψ d c g) := by rw [hnat]
          _ = η.app d' ≫ (R.map (L.map k) ≫ R.map (ψ d c g)) := Category.assoc _ _ _
          _ = η.app d' ≫ R.map (L.map k ≫ ψ d c g) := by rw [← R.map_comp]
      homEquiv_naturality_right := by
        intro d c c' f k
        show η.app d ≫ R.map (f ≫ k) = (η.app d ≫ R.map f) ≫ R.map k
        rw [R.map_comp, Category.assoc] }

@[simp]
theorem mkOfUniqueUnit_unit_app (η : 𝟭 D ⟶ L ⋙ R)
    (hη : ∀ (d : D) (c : C) (g : d ⟶ R.obj c),
      ∃! f : L.obj d ⟶ c, g = η.app d ≫ R.map f) (d : D) :
    (mkOfUniqueUnit η hη).unit.app d = η.app d := by
  simp [mkOfUniqueUnit]

/-- **Lemma 1**: `L ⊣ R` iff there exist a counit `ε` with the unique factorization
property of claim 1 and a unit `η` with that of claim 2. (In fact each claim separately is
already equivalent to `L ⊣ R`, see `Adjunction.mkOfUniqueCounit` and
`Adjunction.mkOfUniqueUnit`.) -/
theorem lemma1 :
    Nonempty (L ⊣ R) ↔
      (∃ ε : R ⋙ L ⟶ 𝟭 C, ∀ (d : D) (c : C) (f : L.obj d ⟶ c),
        ∃! g : d ⟶ R.obj c, f = L.map g ≫ ε.app c) ∧
      (∃ η : 𝟭 D ⟶ L ⋙ R, ∀ (d : D) (c : C) (g : d ⟶ R.obj c),
        ∃! f : L.obj d ⟶ c, g = η.app d ≫ R.map f) := by
  constructor
  · rintro ⟨adj⟩
    exact ⟨⟨adj.counit, fun _ _ f => adj.existsUnique_counit f⟩,
      ⟨adj.unit, fun _ _ g => adj.existsUnique_unit g⟩⟩
  · rintro ⟨-, ⟨η, hη⟩⟩
    exact ⟨mkOfUniqueUnit η hη⟩

end Adjunction

end Lemma1

/-! ### The claims of Lemma 1 do not determine the unit and counit

The two claims of Lemma 1 involve a natural transformation `η` (the putative unit) and
one `ε` (the putative counit), but an adjunction `L ⊣ R` constructed from them keeps only
one of the two: `Adjunction.mkOfUniqueUnit` uses claim 2 (keeping `η` as the unit), and
`Adjunction.mkOfUniqueCounit` uses claim 1 (keeping `ε` as the counit). Keeping both is
not possible in general, because a pair `(η, ε)` satisfying the two claims need not
satisfy the triangle identities, as the following counterexample shows.

The counterexample is the one-object category `cexA = SingleObj (Multiplicative (ZMod 4))`
whose endomorphisms form the abelian group `ℤ/4`, with `cexL = cexR = 𝟭` and
`cexUnit = cexCounit` the central element `1 ∈ ℤ/4`. Both claims hold (multiplication by
`1` is a bijection on `ℤ/4`), but `ε_{L d} ∘ L (η_d)` is `2 ≠ 0 = 𝟙`.

Consequently the "if" direction of Lemma 1 cannot be proved by keeping the given `η`
and `ε` as the unit and counit of the adjunction; `Adjunction.mkOfUniqueCounit` and
`Adjunction.mkOfUniqueUnit` construct the adjunction from a single claim instead, and in
`Adjunction.mkOfUniqueUnit` (the route taken by the post's appendix) it is the given `η`
that becomes the unit, while the counit is the transpose `(adj.homEquiv d c).symm g`,
which need not be the given `ε`. -/

section Lemma1Counterexample

/-- The abelian group `ℤ/4`, as a `Type`. -/
private abbrev cexM₄ : Type := Multiplicative (ZMod 4)

/-- The one-object category with `ℤ/4` as monoid of endomorphisms. -/
private abbrev cexA : Type := SingleObj cexM₄

/-- The central element `1 ∈ ℤ/4`, used both as the putative unit and as the putative
counit. -/
private abbrev cexg : cexM₄ := Multiplicative.ofAdd (1 : ZMod 4)

/-- The putative left adjoint: the identity functor. -/
private abbrev cexL : cexA ⥤ cexA := 𝟭 cexA

/-- The putative right adjoint: the identity functor. -/
private abbrev cexR : cexA ⥤ cexA := 𝟭 cexA

/-- Reinterpret an endomorphism of the unique object as an element of `ℤ/4` (they are
definitionally the same). -/
private def cex_toMul {x y : cexA} (f : x ⟶ y) : cexM₄ := f

/-- The putative counit `ε : R ⋙ L ⟶ 𝟭`: the central element `1 ∈ ℤ/4`. -/
private def cexCounit : cexR ⋙ cexL ⟶ 𝟭 cexA where
  app _ := cexg
  naturality := by
    intro x y f
    simp only [Functor.comp_map, Functor.id_map, SingleObj.comp_as_mul]
    exact mul_comm cexg (cex_toMul f)

/-- The putative unit `η : 𝟭 ⟶ L ⋙ R`: the same central element `1 ∈ ℤ/4`. -/
private def cexUnit : 𝟭 cexA ⟶ cexL ⋙ cexR where
  app _ := cexg
  naturality := by
    intro x y f
    simp only [Functor.comp_map, Functor.id_map, SingleObj.comp_as_mul]
    exact mul_comm cexg (cex_toMul f)

/-- Claim 1 of Lemma 1 holds for `cexCounit`: every endomorphism `f` is
`ε ∘ L g = g + 1` for a unique `g` (namely `g = f - 1`). -/
private theorem cexClaim1 :
    ∀ (d c : cexA) (f : cexL.obj d ⟶ c),
      ∃! g : d ⟶ cexR.obj c, f = cexL.map g ≫ cexCounit.app c := by
  intro d c f
  refine ⟨cexg⁻¹ * cex_toMul f, ?_, ?_⟩
  · show f = cexg * (cexg⁻¹ * cex_toMul f)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  · intro g hg
    show cex_toMul g = cexg⁻¹ * cex_toMul f
    have hg' : cex_toMul f = cexg * cex_toMul g := hg
    rw [hg', ← mul_assoc, inv_mul_cancel, one_mul]

/-- Claim 2 of Lemma 1 holds for `cexUnit`: every endomorphism `g` is `η ∘ R f = f + 1`
for a unique `f` (namely `f = g - 1`). -/
private theorem cexClaim2 :
    ∀ (d c : cexA) (g : d ⟶ cexR.obj c),
      ∃! f : cexL.obj d ⟶ c, g = cexUnit.app d ≫ cexR.map f := by
  intro d c g
  refine ⟨cex_toMul g * cexg⁻¹, ?_, ?_⟩
  · show cex_toMul g = cex_toMul g * cexg⁻¹ * cexg
    rw [mul_assoc, inv_mul_cancel, mul_one]
  · intro f hf
    show cex_toMul f = cex_toMul g * cexg⁻¹
    have hf' : cex_toMul g = cex_toMul f * cexg := hf
    rw [hf', mul_assoc, mul_inv_cancel, mul_one]

/-- The triangle identity `id_{L d} = ε_{L d} ∘ L (η_d)` fails: `ε_{L d} ∘ L (η_d)` is
the endomorphism `2 ≠ 0 = 𝟙`. -/
private theorem cex_not_triangle :
    cexL.map (cexUnit.app (SingleObj.star cexM₄)) ≫
        cexCounit.app (cexL.obj (SingleObj.star cexM₄)) ≠
      𝟙 (cexL.obj (SingleObj.star cexM₄)) := by
  intro h
  have h' : ((1 : ZMod 4) + 1) = (0 : ZMod 4) := congrArg Multiplicative.toAdd h
  exact absurd h' (by decide)

/-- Claims 1 and 2 of Lemma 1 hold for `cexL`, `cexR`, `cexUnit` and `cexCounit`, but the
triangle identity `id_{L d} = ε_{L d} ∘ L (η_d)` fails for them. Hence the two claims do
not imply the triangle identities, the `η` and `ε` satisfying the claims need not be the
unit and counit of an adjunction `L ⊣ R`, and the two transposition maps
`φ f = η_d ∘ R f` and `ψ g = ε_c ∘ L g` need not be mutually inverse. -/
theorem lemma1_claims_not_triangle :
    (∀ (d c : cexA) (f : cexL.obj d ⟶ c),
        ∃! g : d ⟶ cexR.obj c, f = cexL.map g ≫ cexCounit.app c) ∧
    (∀ (d c : cexA) (g : d ⟶ cexR.obj c),
        ∃! f : cexL.obj d ⟶ c, g = cexUnit.app d ≫ cexR.map f) ∧
    cexL.map (cexUnit.app (SingleObj.star cexM₄)) ≫
        cexCounit.app (cexL.obj (SingleObj.star cexM₄)) ≠
      𝟙 (cexL.obj (SingleObj.star cexM₄)) :=
  ⟨cexClaim1, cexClaim2, cex_not_triangle⟩

end Lemma1Counterexample

section AdjointsPreserve

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

namespace Adjunction

/-! ### Proposition 4: right adjoints preserve terminal objects -/

/-- **Proposition 4**: if `t` is a terminal object of `D`, then `G.obj t` is terminal in `C`.

For every `Y : C` there is a bijection `Y ⟶ G.obj t ≃ F.obj Y ⟶ t`, and the right hand side is
a singleton since `t` is terminal; hence so is the left hand side. -/
def isTerminal_obj (adj : F ⊣ G) {t : D} (ht : IsTerminal t) : IsTerminal (G.obj t) :=
  IsTerminal.ofUniqueHom (fun Y => adj.homEquiv Y t (ht.from (F.obj Y))) fun Y m => by
    apply (adj.homEquiv Y t).symm.injective
    rw [Equiv.symm_apply_apply]
    exact ht.hom_ext _ _

/-! ### Proposition 5: right adjoints preserve products -/

/-- The fan over `f` obtained from a fan `s` over `fun i => G.obj (f i)` by transposing every
leg along the adjunction. -/
@[implicit_reducible]
def transposedFan (adj : F ⊣ G) {β : Type w} (f : β → D)
    (s : Fan fun i => G.obj (f i)) : Fan f :=
  Fan.mk (F.obj s.pt) fun i => (adj.homEquiv s.pt (f i)).symm (s.proj i)

/-- **Proposition 5**: if `c` is a limit fan over `f` (i.e. `c.pt` is the product `∏ f` with
projections `c.proj i`), then `G.obj c.pt` is a limit of `fun i => G.obj (f i)` with
projections `G.map (c.proj i)`, i.e. `∏ {G.obj (f i)} = G.obj (∏ f)`. -/
def isLimit_mapFan (adj : F ⊣ G) {β : Type w} (f : β → D) (c : Fan f) (hc : IsLimit c) :
    IsLimit (Fan.mk (G.obj c.pt) fun i => G.map (c.proj i)) :=
  Fan.IsLimit.mk _ (fun s => adj.homEquiv s.pt c.pt (hc.lift (adj.transposedFan f s)))
    (by intro s j
        -- `hc.fac`, stated for this fan:
        have hfac : hc.lift (adj.transposedFan f s) ≫ c.proj j =
            (adj.transposedFan f s).proj j := hc.fac _ _
        show adj.homEquiv s.pt c.pt (hc.lift (adj.transposedFan f s)) ≫ G.map (c.proj j) =
            s.proj j
        rw [← adj.homEquiv_naturality_right (hc.lift (adj.transposedFan f s)) (c.proj j), hfac]
        exact Equiv.apply_symm_apply _ _)
    (by intro s m hm
        have hm' : ∀ j, m ≫ G.map (c.proj j) = s.proj j := fun j => hm j
        have key : (adj.homEquiv s.pt c.pt).symm m = hc.lift (adj.transposedFan f s) := by
          refine hc.uniq (adj.transposedFan f s) _ fun j => ?_
          show (adj.homEquiv s.pt c.pt).symm m ≫ c.proj j.as =
              (adj.transposedFan f s).proj j.as
          rw [← adj.homEquiv_naturality_right_symm, hm' j.as]
          rfl
        calc m = adj.homEquiv s.pt c.pt ((adj.homEquiv s.pt c.pt).symm m) :=
              (Equiv.apply_symm_apply _ m).symm
          _ = adj.homEquiv s.pt c.pt (hc.lift (adj.transposedFan f s)) := by rw [key])

/-- The existence part of Proposition 5: if `f` has a product, then so does
`fun i => G.obj (f i)`. -/
theorem hasProduct_map (adj : F ⊣ G) {β : Type w} (f : β → D) [HasProduct f] :
    HasProduct (fun i => G.obj (f i)) :=
  HasLimit.mk ⟨_, adj.isLimit_mapFan f (limit.cone (Discrete.functor f)) (limit.isLimit _)⟩

/-- The product of Proposition 5 is `G` applied to the original product, as claimed in
`∏ {R c} = R (∏ c)`. -/
noncomputable def isLimit_mapFan_pi (adj : F ⊣ G) {β : Type w} (f : β → D) [HasProduct f] :
    IsLimit (Fan.mk (G.obj (∏ᶜ f)) fun i => G.map (Pi.π f i)) :=
  adj.isLimit_mapFan f (limit.cone (Discrete.functor f)) (limit.isLimit _)

/-! ### The dual statements: left adjoints preserve initial objects and coproducts

The post remarks after the proof of Proposition 5 that "similarly, we can prove that left
adjoints preserve initial objects and coproducts". -/

/-- The dual of Proposition 4: a left adjoint preserves initial objects. -/
def isInitial_obj (adj : F ⊣ G) {s : C} (hs : IsInitial s) : IsInitial (F.obj s) :=
  IsInitial.ofUniqueHom (fun Y => (adj.homEquiv s Y).symm (hs.to (G.obj Y))) fun Y m => by
    apply (adj.homEquiv s Y).injective
    rw [Equiv.apply_symm_apply]
    exact hs.hom_ext _ _

/-- The cofan over `f` obtained from a cofan `s` over `fun i => F.obj (f i)` by transposing
every leg along the adjunction. -/
@[implicit_reducible]
def transposedCofan (adj : F ⊣ G) {β : Type w} (f : β → C)
    (s : Cofan fun i => F.obj (f i)) : Cofan f :=
  Cofan.mk (G.obj s.pt) fun i => adj.homEquiv (f i) s.pt (s.inj i)

/-- The dual of Proposition 5: if `c` is a colimit cofan over `f` (i.e. `c.pt` is the
coproduct `∐ f`), then `F.obj c.pt` is a colimit of `fun i => F.obj (f i)`, i.e.
`∐ {F.obj (f i)} = F.obj (∐ f)`. -/
def isColimit_mapCofan (adj : F ⊣ G) {β : Type w} (f : β → C) (c : Cofan f)
    (hc : IsColimit c) :
    IsColimit (Cofan.mk (F.obj c.pt) fun i => F.map (c.inj i)) :=
  Cofan.IsColimit.mk _ (fun s => (adj.homEquiv c.pt s.pt).symm (hc.desc (adj.transposedCofan f s)))
    (by intro s j
        have hfac : c.inj j ≫ hc.desc (adj.transposedCofan f s) =
            (adj.transposedCofan f s).inj j := hc.fac _ _
        show F.map (c.inj j) ≫ (adj.homEquiv c.pt s.pt).symm
            (hc.desc (adj.transposedCofan f s)) = s.inj j
        rw [← adj.homEquiv_naturality_left_symm (c.inj j)
              (hc.desc (adj.transposedCofan f s)), hfac]
        exact Equiv.symm_apply_apply _ _)
    (by intro s m hm
        have hm' : ∀ j, F.map (c.inj j) ≫ m = s.inj j := fun j => hm j
        have key : adj.homEquiv c.pt s.pt m = hc.desc (adj.transposedCofan f s) := by
          have hfac : ∀ j, c.inj j ≫ hc.desc (adj.transposedCofan f s) =
              (adj.transposedCofan f s).inj j := fun j => hc.fac _ _
          refine Cofan.IsColimit.hom_ext hc _ _ fun j => ?_
          show c.inj j ≫ adj.homEquiv c.pt s.pt m =
              c.inj j ≫ hc.desc (adj.transposedCofan f s)
          rw [← adj.homEquiv_naturality_left, hm' j, hfac]
          rfl
        calc m = (adj.homEquiv c.pt s.pt).symm (adj.homEquiv c.pt s.pt m) :=
              (Equiv.symm_apply_apply _ m).symm
          _ = (adj.homEquiv c.pt s.pt).symm (hc.desc (adj.transposedCofan f s)) := by rw [key])

/-- If `f` has a coproduct, then so does `fun i => F.obj (f i)`. -/
theorem hasCoproduct_map (adj : F ⊣ G) {β : Type w} (f : β → C) [HasCoproduct f] :
    HasCoproduct (fun i => F.obj (f i)) :=
  HasColimit.mk ⟨_, adj.isColimit_mapCofan f (colimit.cocone (Discrete.functor f))
    (colimit.isColimit _)⟩

/-- The coproduct of the dual of Proposition 5 is `F` applied to the original coproduct. -/
noncomputable def isColimit_mapCofan_sigma (adj : F ⊣ G) {β : Type w} (f : β → C) [HasCoproduct f] :
    IsColimit (Cofan.mk (F.obj (∐ f)) fun i => F.map (Sigma.ι f i)) :=
  adj.isColimit_mapCofan f (colimit.cocone (Discrete.functor f)) (colimit.isColimit _)

end Adjunction

end AdjointsPreserve

/-! ### Corollaries in complete lattices (not in the post)

Instantiating Propositions 4 and 5 in complete lattices. -/

section Corollaries

variable {X : Type u₁} [CompleteLattice X] {Y : Type u₂} [CompleteLattice Y]
  {l : X → Y} {u : Y → X} {ι : Type u₄}

/-- Proposition 5, instantiated in complete lattices: right adjoints preserve infima. -/
theorem inf_eq_of_gc (gc : GaloisConnection l u) (f : ι → Y) :
    u (⨅ i, f i) = ⨅ i, u (f i) := by
  have h₁ : IsLimit (Fan.mk (u (⨅ i, f i)) fun i => homOfLE (gc.monotone_u (iInf_le f i))) :=
    Adjunction.isLimit_mapFan gc.adjunction f
      (Fan.mk (⨅ i, f i) fun i => homOfLE (iInf_le f i)) (Preorder.isLimitIInf f)
  have h₂ : IsLimit (Fan.mk (⨅ i, u (f i)) fun i => homOfLE (iInf_le (fun i => u (f i)) i)) :=
    Preorder.isLimitIInf _
  exact Preorder.iso_eq (h₁.conePointUniqueUpToIso h₂)

/-- The dual statement, instantiated in complete lattices: left adjoints preserve suprema. -/
theorem sup_eq_of_gc (gc : GaloisConnection l u) (f : ι → X) :
    l (⨆ i, f i) = ⨆ i, l (f i) := by
  have h₁ : IsColimit (Cofan.mk (l (⨆ i, f i)) fun i => homOfLE (gc.monotone_l (le_iSup f i))) :=
    Adjunction.isColimit_mapCofan gc.adjunction f
      (Cofan.mk (⨆ i, f i) fun i => homOfLE (le_iSup f i)) (Preorder.isColimitISup f)
  have h₂ : IsColimit (Cofan.mk (⨆ i, l (f i)) fun i => homOfLE (le_iSup (fun i => l (f i)) i)) :=
    Preorder.isColimitISup _
  exact Preorder.iso_eq (h₁.coconePointUniqueUpToIso h₂)

/-- Proposition 4, instantiated in complete lattices: a right adjoint preserves `⊤`. -/
theorem top_eq_of_gc (gc : GaloisConnection l u) : u ⊤ = ⊤ :=
  (Preorder.iso_eq
    ((Preorder.isTerminalTop X).uniqueUpToIso
      (Adjunction.isTerminal_obj gc.adjunction (Preorder.isTerminalTop Y)))).symm

/-- The dual statement, instantiated in complete lattices: a left adjoint preserves `⊥`. -/
theorem bot_eq_of_gc (gc : GaloisConnection l u) : l ⊥ = ⊥ :=
  Preorder.iso_eq
    ((Adjunction.isInitial_obj gc.adjunction (Preorder.isInitialBot X)).uniqueUpToIso
      (Preorder.isInitialBot Y))

end Corollaries

/-! ### Proposition 6 -/

section Proposition3

variable {X : Type u₁} [CompleteLattice X] {Y : Type u₂} [CompleteLattice Y] {u : X → Y}

/-- **Proposition 6**: the left adjoint `L d = ∏ {c | d → R c} = ⨅ {c | d ≤ R c}`. -/
def leftAdjointOfPreservesInf (R : X → Y) (d : Y) : X :=
  sInf {c : X | d ≤ R c}

/-- The unit `d ≤ u (L d)` of the adjunction of Proposition 6: since `d` is a lower bound of
`u '' {c | d ≤ u c}` and `u` preserves infima, `d ≤ u (⨅ {c | d ≤ u c})`. -/
theorem le_u_leftAdjointOfPreservesInf
    (hinf : ∀ S : Set X, u (sInf S) = sInf (u '' S)) (d : Y) :
    d ≤ u (leftAdjointOfPreservesInf u d) := by
  show d ≤ u (sInf {c : X | d ≤ u c})
  rw [hinf]
  refine le_sInf fun a ha => ?_
  obtain ⟨c, hc, rfl⟩ := ha
  exact hc

/-- **Proposition 6**: if `u` is a monotone map between complete lattices preserving all
products (infima), then `leftAdjointOfPreservesInf` is left adjoint to `u`. -/
theorem galoisConnection_leftAdjointOfPreservesInf (hu : Monotone u)
    (hinf : ∀ S : Set X, u (sInf S) = sInf (u '' S)) :
    GaloisConnection (leftAdjointOfPreservesInf u) u := by
  intro d c
  constructor
  · intro h
    exact (le_u_leftAdjointOfPreservesInf hinf d).trans (hu h)
  · intro h
    exact sInf_le h

/-- **Proposition 6**, conclusion: `leftAdjointOfPreservesInf` (as a functor between the
associated categories) is left adjoint to the functor associated to `u`. -/
def adjunction_leftAdjointOfPreservesInf (hu : Monotone u)
    (hinf : ∀ S : Set X, u (sInf S) = sInf (u '' S)) :
    (galoisConnection_leftAdjointOfPreservesInf hu hinf).monotone_l.functor ⊣ hu.functor :=
  (galoisConnection_leftAdjointOfPreservesInf hu hinf).adjunction

end Proposition3

/-! ### Proposition 6 does not hold in general

The post remarks after Proposition 6 that it "doesn't hold in general because we may choose
an arbitrary morphism `∏ {c' | Rc → Rc'} → c` that make the diagram not commute".

The counterexample below shows this: it is the functor `R` from the discrete category with
two objects to the terminal category `Discrete PUnit`, sending everything to the unique
object.

* `R` preserves *all* limits (`R_preservesLimit`, `R_preservesProducts`) — in particular all
  products — because every cone in the terminal category is a limit cone
  (`isLimit_of_cone_discretePUnit`);
* `R` has no left adjoint (`not_isRightAdjoint`): a left adjoint `L ⊣ R` would make
  `L.obj ⟨⟨⟩⟩` an initial object of the two-object discrete category, since transposing
  along the adjunction gives a unique morphism `L.obj ⟨⟨⟩⟩ ⟶ c` for every object `c`. But
  in a discrete category morphisms exist only between equal objects, so the initial object
  would have to be equal to both `true` and `false`.

What makes Proposition 6 work for lattices is thinness: there, the would-be left adjoint
`L d = ∏ {c | d ⟶ R c}` and its unit/counit diagrams commute automatically. In a general
category the counit `L (R c) ⟶ c` is an arbitrary morphism whose uniqueness is no longer
automatic, and indeed a left adjoint may fail to exist altogether, as in this example.

(There are also counterexamples in which the source category has all products, e.g. the
category of nonempty types, but the one below is the smallest.) -/

/-- Since all objects and morphisms of `Discrete PUnit` are unique, every cone over any
diagram in `Discrete PUnit` is a limit cone. -/
def isLimit_of_cone_discretePUnit {J : Type u₁} [Category.{v₁} J]
    {K : J ⥤ Discrete PUnit.{u₂ + 1}} (c : Cone K) : IsLimit c where
  lift _ := Discrete.eqToHom (Subsingleton.elim _ _)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- The counterexample (at arbitrary universes): the functor from the discrete category
with two objects to the terminal category, sending everything to the unique object. -/
def R : Discrete (ULift.{u₁} Bool) ⥤ Discrete PUnit.{u₂ + 1} :=
  Functor.star (Discrete (ULift.{u₁} Bool))

/-- `R` preserves every limit: the image of a cone is a cone in the terminal category, and
every cone there is a limit cone. -/
theorem R_preservesLimit {J : Type u₃} [Category.{v₂} J] (K : J ⥤ Discrete (ULift.{u₁} Bool)) :
    PreservesLimit K R :=
  ⟨fun {c} _ => ⟨isLimit_of_cone_discretePUnit (R.mapCone c)⟩⟩

/-- In particular, `R` preserves all products. -/
theorem R_preservesProducts {ι : Type u₃} (f : ι → Discrete (ULift.{u₁} Bool)) :
    PreservesLimit (Discrete.functor f) R :=
  R_preservesLimit _

/-- **`R` has no left adjoint.** A left adjoint `L ⊣ R` would make `L.obj ⟨⟨⟩⟩` an initial
object of the two-object discrete category: for every object `c` there would be a unique
morphism `L.obj ⟨⟨⟩⟩ ⟶ c`, obtained by transposing along the adjunction. In a discrete
category such morphisms exist only between equal objects, so `L.obj ⟨⟨⟩⟩` would have to be
equal to both `true` and `false`. -/
theorem not_isRightAdjoint :
    ¬ ∃ (L : Discrete PUnit.{u₂ + 1} ⥤ Discrete (ULift.{u₁} Bool)), Nonempty (L ⊣ R) := by
  rintro ⟨L, ⟨adj⟩⟩
  have huniq : ∀ c : Discrete (ULift.{u₁} Bool), Unique (L.obj ⟨⟨⟩⟩ ⟶ c) := by
    intro c
    refine ⟨⟨(adj.homEquiv ⟨⟨⟩⟩ c).symm (Discrete.eqToHom (Subsingleton.elim _ _))⟩, ?_⟩
    intro m
    apply (adj.homEquiv ⟨⟨⟩⟩ c).injective
    exact Subsingleton.elim _ _
  have h1 : (L.obj ⟨⟨⟩⟩).as = ULift.up true :=
    Discrete.eq_of_hom (huniq (Discrete.mk (ULift.up true))).default
  have h2 : (L.obj ⟨⟨⟩⟩).as = ULift.up false :=
    Discrete.eq_of_hom (huniq (Discrete.mk (ULift.up false))).default
  exact Bool.noConfusion (congrArg ULift.down (h1.symm.trans h2))

/-- **Proposition 6 does not extend to general categories**: for any pair of universes there
is a functor between categories that preserves all products, yet has no left adjoint. -/
theorem prop3_fails_for_categories :
    ¬ ∀ (C : Type u₁) [Category.{u₁} C] (D : Type u₂) [Category.{u₂} D] (R : C ⥤ D),
      (∀ {ι : Type u₃} (f : ι → C), PreservesLimit (Discrete.functor f) R) →
      R.IsRightAdjoint := by
  intro h
  exact not_isRightAdjoint
    (h (Discrete (ULift.{u₁} Bool)) (Discrete PUnit.{u₂ + 1}) R
      (fun {_} f => R_preservesProducts f)).exists_leftAdjoint

/-! ### Proposition 7 -/

section Proposition4

variable {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
  {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
  {L₁ : D₁ ⥤ C₁} {R₁ : C₁ ⥤ D₁} (adj₁ : L₁ ⊣ R₁)
  {L₂ : D₂ ⥤ C₂} {R₂ : C₂ ⥤ D₂} (adj₂ : L₂ ⊣ R₂)

/-- **Proposition 7** (product of adjunction pairs).

If `L₁ ⊣ R₁` is an adjunction pair between the categories `C₁` and `D₁`, and
`L₂ ⊣ R₂` is an adjunction pair between the categories `C₂` and `D₂`, then the product
functors

* `L' := L₁.prod L₂ : D₁ × D₂ ⥤ C₁ × C₂` and
* `R' := R₁.prod R₂ : C₁ × C₂ ⥤ D₁ × D₂`

form an adjunction pair `L' ⊣ R'`.

The unit and counit are given componentwise:
`(unit.app d).1 = (adj₁.unit).app d.1`, `(unit.app d).2 = (adj₂.unit).app d.2`, and
similarly for the counit. -/
def Adjunction.prod : L₁.prod L₂ ⊣ R₁.prod R₂ where
  unit :=
    { app := fun d => (adj₁.unit.app d.1, adj₂.unit.app d.2)
      naturality := fun {d d'} f => by
        ext
        · exact adj₁.unit.naturality f.1
        · exact adj₂.unit.naturality f.2 }
  counit :=
    { app := fun c => (adj₁.counit.app c.1, adj₂.counit.app c.2)
      naturality := fun {c c'} f => by
        ext
        · exact adj₁.counit.naturality f.1
        · exact adj₂.counit.naturality f.2 }

end Proposition4

/-! ### Proposition 8 -/

section Proposition5

variable (I : Type u₅) [Category.{v₅} I]
  {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)

/-- **Proposition 8** (postcomposition of an adjunction pair).

If `L ⊣ R` is an adjunction pair between the categories `C` and `D`, then for every
category `I`, postcomposition with `L` and postcomposition with `R` form an adjunction
pair between the functor categories `I ⥤ D` and `I ⥤ C`:

* `L' := (whiskeringRight I D C).obj L` sends a functor `X : I ⥤ D` to `X ⋙ L : I ⥤ C`;
* `R' := (whiskeringRight I C D).obj R` sends a functor `F : I ⥤ C` to `F ⋙ R : I ⥤ D`;
* `Adjunction.postcompose I adj : L' ⊣ R'`.

The unit at `X : I ⥤ D` is `X ⟶ X ⋙ 𝟭 D` (the inverse right unitor) whiskered with the
unit of `adj`, followed by the inverse functor associator
`X ⋙ L ⋙ R ⟶ (X ⋙ L) ⋙ R`; the counit is defined dually.

Mathlib provides this adjunction as `CategoryTheory.Adjunction.whiskerRight`. -/
def Adjunction.postcompose :
    (whiskeringRight I D C).obj L ⊣ (whiskeringRight I C D).obj R where
  unit :=
    { app := fun X => whiskerLeft X adj.unit
      naturality := by intros; ext; simp }
  counit :=
    { app := fun F => whiskerLeft F adj.counit
      naturality := by intros; ext; simp }

/-- The functors of Proposition 8 act by postcomposition, as claimed above. -/
example (X : I ⥤ D) (F : I ⥤ C) :
    ((whiskeringRight I D C).obj L).obj X = (X ⋙ L : I ⥤ C) ∧
      ((whiskeringRight I C D).obj R).obj F = (F ⋙ R : I ⥤ D) :=
  ⟨rfl, rfl⟩

/-- Proposition 8 is also available in Mathlib as `Adjunction.whiskerRight`. -/
example : (whiskeringRight I D C).obj L ⊣ (whiskeringRight I C D).obj R :=
  Adjunction.whiskerRight (C := I) adj

end Proposition5

/-! ## Appendix: the equivalence proof, Corollary 1 -/

section Corollary1

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : D ⥤ C} {R : C ⥤ D}

/-- **Corollary 1**, first equation: `φ_{c,d} (f) = R f ∘ η_d`, i.e.
`adj.homEquiv d c f = adj.unit.app d ≫ R.map f`. This is how Mathlib *defines* `homEquiv`. -/
example (adj : L ⊣ R) {d : D} {c : C} (f : L.obj d ⟶ c) :
    adj.homEquiv d c f = adj.unit.app d ≫ R.map f := by rfl

/-- **Corollary 1**, second equation: `φ⁻¹_{c,d} (g) = ε_c ∘ L g`, i.e.
`(adj.homEquiv d c).symm g = L.map g ≫ adj.counit.app c`. -/
example (adj : L ⊣ R) {d : D} {c : C} (g : d ⟶ R.obj c) :
    (adj.homEquiv d c).symm g = L.map g ≫ adj.counit.app c := by rfl

/-- **Corollary 1** (triangle identity for the unit): `id_{L d} = ε_{L d} ∘ L (η_d)`, i.e.
`L.map (adj.unit.app d) ≫ adj.counit.app (L.obj d) = 𝟙 (L.obj d)`. In Mathlib this is a
field of `Adjunction`. -/
example (adj : L ⊣ R) (d : D) :
    L.map (adj.unit.app d) ≫ adj.counit.app (L.obj d) = 𝟙 (L.obj d) :=
  adj.left_triangle_components d

/-- Triangle identity: `id_{R c} = R (ε_c) ∘ η_{R c}`, i.e.
`adj.unit.app (R.obj c) ≫ R.map (adj.counit.app c) = 𝟙 (R.obj c)`. In Mathlib this is a
field of `Adjunction`. -/
example (adj : L ⊣ R) (c : C) :
    adj.unit.app (R.obj c) ≫ R.map (adj.counit.app c) = 𝟙 (R.obj c) :=
  adj.right_triangle_components c

end Corollary1

end CategoryTheory
