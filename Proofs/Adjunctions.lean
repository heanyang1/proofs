/-
Formalization of the blog post
  "Data Flow Analysis with Category Theory (Part 2)" (2026-08-09).
-/

import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Adjunctions for data flow analysis

This file formalizes, in the order in which they appear in the blog post, the provable
claims of "Data Flow Analysis with Category Theory (Part 2)".

## Basic concepts

* A lattice is a *thin* category, so isomorphic objects in a partial order are equal
  (`Preorder.iso_eq`).
* A function between lattices is a functor iff it is monotone (`exists_functor_iff`).

## Universal constructions

* Initial and terminal objects are unique up to isomorphism (`isoOfIsInitial`,
  `isoOfIsTerminal`), proved by hand as in the post.
* In a complete lattice, `⊤` is terminal, `⊥` is initial, `⨅` is the categorical product
  and `⨆` is the categorical coproduct.

## Adjunctions

* **Proposition 1** (`Adjunction.isTerminal_obj`): a right adjoint preserves terminal
  objects.
* **Proposition 2** (`Adjunction.isLimit_mapFan`): a right adjoint preserves products; the
  existence part of the statement is `Adjunction.hasProduct_map`, and
  `Adjunction.isLimit_mapFan_pi` identifies the product as `G.obj (∏ᶜ f)`.
* The dual statements ("similarly, left adjoints preserve initial objects and coproducts"):
  `Adjunction.isInitial_obj`, `Adjunction.isColimit_mapCofan`, `Adjunction.hasCoproduct_map`,
  `Adjunction.isColimit_mapCofan_sigma`.
* Corollaries (not in the post), instantiating Propositions 1 and 2 in complete lattices:
  right adjoints preserve `⨅` and `⊤` (`inf_eq_of_gc`, `top_eq_of_gc`), and left adjoints
  preserve `⨆` and `⊥` (`sup_eq_of_gc`, `bot_eq_of_gc`).
* **Proposition 3** (`galoisConnection_leftAdjointOfPreservesInf`): a monotone map between
  complete lattices preserving all infima has a left adjoint, namely
  `L d = ⨅ {c | d ≤ R c}` (`leftAdjointOfPreservesInf`).
* The remark that "Proposition 3 doesn't hold in general": the counterexample
  `prop3_fails_for_categories`, a functor preserving all limits (in particular all products)
  with no left adjoint.
* **Proposition 4** (`Adjunction.prod`): if `L₁ ⊣ R₁` and `L₂ ⊣ R₂` are adjunction pairs,
  then the product functors `L₁.prod L₂ : D₁ × D₂ ⥤ C₁ × C₂` and
  `R₁.prod R₂ : C₁ × C₂ ⥤ D₁ × D₂` form an adjunction pair.
* **Proposition 5** (`Adjunction.postcompose`): if `L ⊣ R` is an adjunction pair, then for
  every category `I`, postcomposition with `L` and postcomposition with `R` form an
  adjunction pair between the functor categories `I ⥤ D` and `I ⥤ C`.

Mathlib already contains Proposition 5 as `CategoryTheory.Adjunction.whiskerRight`; it is
reproved here (with the same construction) for completeness, and it has more general
versions of Propositions 1 and 2 (`Adjunction.rightAdjoint_preservesLimits`,
`Adjunction.leftAdjoint_preservesColimits`).

## Appendix: Lemma 2

Lemma 2 (the triangle identities) is definitional in Mathlib's `Adjunction`; it is quoted
at the end of this file, as in the post's appendix.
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

/-! ## Adjunctions -/

section AdjointsPreserve

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

namespace Adjunction

/-! ### Proposition 1: right adjoints preserve terminal objects -/

/-- **Proposition 1**: if `t` is a terminal object of `D`, then `G.obj t` is terminal in `C`.

For every `Y : C` there is a bijection `Y ⟶ G.obj t ≃ F.obj Y ⟶ t`, and the right hand side is
a singleton since `t` is terminal; hence so is the left hand side. -/
def isTerminal_obj (adj : F ⊣ G) {t : D} (ht : IsTerminal t) : IsTerminal (G.obj t) :=
  IsTerminal.ofUniqueHom (fun Y => adj.homEquiv Y t (ht.from (F.obj Y))) fun Y m => by
    apply (adj.homEquiv Y t).symm.injective
    rw [Equiv.symm_apply_apply]
    exact ht.hom_ext _ _

/-! ### Proposition 2: right adjoints preserve products -/

/-- The fan over `f` obtained from a fan `s` over `fun i => G.obj (f i)` by transposing every
leg along the adjunction. -/
@[implicit_reducible]
def transposedFan (adj : F ⊣ G) {β : Type w} (f : β → D)
    (s : Fan fun i => G.obj (f i)) : Fan f :=
  Fan.mk (F.obj s.pt) fun i => (adj.homEquiv s.pt (f i)).symm (s.proj i)

/-- **Proposition 2**: if `c` is a limit fan over `f` (i.e. `c.pt` is the product `∏ f` with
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

/-- The existence part of Proposition 2: if `f` has a product, then so does
`fun i => G.obj (f i)`. -/
theorem hasProduct_map (adj : F ⊣ G) {β : Type w} (f : β → D) [HasProduct f] :
    HasProduct (fun i => G.obj (f i)) :=
  HasLimit.mk ⟨_, adj.isLimit_mapFan f (limit.cone (Discrete.functor f)) (limit.isLimit _)⟩

/-- The product of Proposition 2 is `G` applied to the original product, as claimed in
`∏ {R c} = R (∏ c)`. -/
noncomputable def isLimit_mapFan_pi (adj : F ⊣ G) {β : Type w} (f : β → D) [HasProduct f] :
    IsLimit (Fan.mk (G.obj (∏ᶜ f)) fun i => G.map (Pi.π f i)) :=
  adj.isLimit_mapFan f (limit.cone (Discrete.functor f)) (limit.isLimit _)

/-! ### The dual statements: left adjoints preserve initial objects and coproducts

The post remarks after the proof of Proposition 2 that "similarly, we can prove that left
adjoints preserve initial objects and coproducts". -/

/-- The dual of Proposition 1: a left adjoint preserves initial objects. -/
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

/-- The dual of Proposition 2: if `c` is a colimit cofan over `f` (i.e. `c.pt` is the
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

/-- The coproduct of the dual of Proposition 2 is `F` applied to the original coproduct. -/
noncomputable def isColimit_mapCofan_sigma (adj : F ⊣ G) {β : Type w} (f : β → C) [HasCoproduct f] :
    IsColimit (Cofan.mk (F.obj (∐ f)) fun i => F.map (Sigma.ι f i)) :=
  adj.isColimit_mapCofan f (colimit.cocone (Discrete.functor f)) (colimit.isColimit _)

end Adjunction

end AdjointsPreserve

/-! ### Corollaries in complete lattices (not in the post)

Instantiating Propositions 1 and 2 in complete lattices. -/

section Corollaries

variable {X : Type u₁} [CompleteLattice X] {Y : Type u₂} [CompleteLattice Y]
  {l : X → Y} {u : Y → X} {ι : Type u₄}

/-- Proposition 2, instantiated in complete lattices: right adjoints preserve infima. -/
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

/-- Proposition 1, instantiated in complete lattices: a right adjoint preserves `⊤`. -/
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

/-! ### Proposition 3 -/

section Proposition3

variable {X : Type u₁} [CompleteLattice X] {Y : Type u₂} [CompleteLattice Y] {u : X → Y}

/-- **Proposition 3**: the left adjoint `L d = ∏ {c | d → R c} = ⨅ {c | d ≤ R c}`. -/
def leftAdjointOfPreservesInf (R : X → Y) (d : Y) : X :=
  sInf {c : X | d ≤ R c}

/-- The unit `d ≤ u (L d)` of the adjunction of Proposition 3: since `d` is a lower bound of
`u '' {c | d ≤ u c}` and `u` preserves infima, `d ≤ u (⨅ {c | d ≤ u c})`. -/
theorem le_u_leftAdjointOfPreservesInf
    (hinf : ∀ S : Set X, u (sInf S) = sInf (u '' S)) (d : Y) :
    d ≤ u (leftAdjointOfPreservesInf u d) := by
  show d ≤ u (sInf {c : X | d ≤ u c})
  rw [hinf]
  refine le_sInf fun a ha => ?_
  obtain ⟨c, hc, rfl⟩ := ha
  exact hc

/-- **Proposition 3**: if `u` is a monotone map between complete lattices preserving all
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

/-- **Proposition 3**, conclusion: `leftAdjointOfPreservesInf` (as a functor between the
associated categories) is left adjoint to the functor associated to `u`. -/
def adjunction_leftAdjointOfPreservesInf (hu : Monotone u)
    (hinf : ∀ S : Set X, u (sInf S) = sInf (u '' S)) :
    (galoisConnection_leftAdjointOfPreservesInf hu hinf).monotone_l.functor ⊣ hu.functor :=
  (galoisConnection_leftAdjointOfPreservesInf hu hinf).adjunction

end Proposition3

/-! ### Proposition 3 does not hold in general

The post remarks after Proposition 3 that it "doesn't hold in general because we may choose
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

What makes Proposition 3 work for lattices is thinness: there, the would-be left adjoint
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

/-- **Proposition 3 does not extend to general categories**: for any pair of universes there
is a functor between categories that preserves all products, yet has no left adjoint. -/
theorem prop3_fails_for_categories :
    ¬ ∀ (C : Type u₁) [Category.{u₁} C] (D : Type u₂) [Category.{u₂} D] (R : C ⥤ D),
      (∀ {ι : Type u₃} (f : ι → C), PreservesLimit (Discrete.functor f) R) →
      R.IsRightAdjoint := by
  intro h
  exact not_isRightAdjoint
    (h (Discrete (ULift.{u₁} Bool)) (Discrete PUnit.{u₂ + 1}) R
      (fun {_} f => R_preservesProducts f)).exists_leftAdjoint

/-! ### Proposition 4 -/

section Proposition4

variable {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
  {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
  {L₁ : D₁ ⥤ C₁} {R₁ : C₁ ⥤ D₁} (adj₁ : L₁ ⊣ R₁)
  {L₂ : D₂ ⥤ C₂} {R₂ : C₂ ⥤ D₂} (adj₂ : L₂ ⊣ R₂)

/-- **Proposition 4** (product of adjunction pairs).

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
  left_triangle_components d := by
    ext
    · exact adj₁.left_triangle_components d.1
    · exact adj₂.left_triangle_components d.2
  right_triangle_components c := by
    ext
    · exact adj₁.right_triangle_components c.1
    · exact adj₂.right_triangle_components c.2

end Proposition4

/-! ### Proposition 5 -/

section Proposition5

variable (I : Type u₅) [Category.{v₅} I]
  {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)

/-- **Proposition 5** (postcomposition of an adjunction pair).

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
    { app := fun X => (rightUnitor _).inv ≫ whiskerLeft X adj.unit ≫ (associator _ _ _).inv
      naturality := by intros; ext; simp }
  counit :=
    { app := fun F => (associator _ _ _).hom ≫ whiskerLeft F adj.counit ≫ (rightUnitor _).hom
      naturality := by intros; ext; simp }

/-- The functors of Proposition 5 act by postcomposition, as claimed above. -/
example (X : I ⥤ D) (F : I ⥤ C) :
    ((whiskeringRight I D C).obj L).obj X = (X ⋙ L : I ⥤ C) ∧
      ((whiskeringRight I C D).obj R).obj F = (F ⋙ R : I ⥤ D) :=
  ⟨rfl, rfl⟩

/-- Proposition 5 is also available in Mathlib as `Adjunction.whiskerRight`. -/
example : (whiskeringRight I D C).obj L ⊣ (whiskeringRight I C D).obj R :=
  Adjunction.whiskerRight (C := I) adj

end Proposition5

/-! ## Appendix: Lemma 2 -/

section Lemma2

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- **Lemma 2** (first triangle identity): `ε_{L X} ∘ L (η_X) = 𝟙`, i.e.
`F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X) = 𝟙 (F.obj X)`. -/
example (adj : F ⊣ G) (X : C) :
    F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X) = 𝟙 (F.obj X) :=
  adj.left_triangle_components X

/-- **Lemma 2** (second triangle identity): `R (ε_Y) ∘ η_{R Y} = 𝟙`, i.e.
`adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y) = 𝟙 (G.obj Y)`. -/
example (adj : F ⊣ G) (Y : D) :
    adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y) = 𝟙 (G.obj Y) :=
  adj.right_triangle_components Y

end Lemma2

end CategoryTheory
