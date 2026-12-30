module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Proofs.MarkedTransformMergerEquationAux
public import Z6.Proofs.MomentGeneratorAux
public import Z6.Evolution.AttachmentNormalizationAux
public import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-! # Finite-box derivative for a wired seed -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary924

open Auxiliary2965 (Site Config size rate restrictedRate measurable_size measurable_mem)
open Auxiliary818 (window window_measurable window_le boxSites)
open Auxiliary852.MarkedTransform (gain)
open ProbabilityTheory
open PercLib.Probability (prodBernoulli)

abbrev Sample := Config × Config

noncomputable abbrev law (L : ℕ) (βs c : ℝ≥0) : Measure Sample :=
  (percolationMeasure L c).prod (percolationMeasure L (c - βs))

noncomputable abbrev seed (A : Finset Site) (q : Sample) : Config :=
  seedConfig A q.1 q.2

open Classical in
noncomputable def row (L : ℕ) (F : Set Site → ℝ) (x : Site)
    (ω : Config) (a b : Site) : ℝ :=
  if a ∈ cluster ω x ∧ b ∉ cluster ω x then
    interaction L (b - a) * gain F (cluster ω x) (cluster ω b)
  else 0

open Classical in
noncomputable def finiteRow (L : ℕ) (S : Finset Site)
    (F : Set Site → ℝ) (x : Site) (ω : Config) (a b : Site) : ℝ :=
  if a ∈ S ∧ b ∈ S then row L F x (window S ω) a b else 0

noncomputable def finiteScore (L : ℕ) (A S : Finset Site) (βs : ℝ≥0)
    (F : Set Site → ℝ) (x : Site) (t : ℝ) : ℝ :=
  ∫ q, F (cluster (window S (seed A q)) x) ∂law L βs t.toNNReal

noncomputable def finiteFlux (L : ℕ) (A S : Finset Site) (βs : ℝ≥0)
    (F : Set Site → ℝ) (x : Site) (t : ℝ) : ℝ :=
  ∫ q, ∑' a : Site, ∑' b : Site, finiteRow L S F x (seed A q) a b ∂law L βs t.toNNReal

noncomputable def latticeScore (L : ℕ) (A : Finset Site) (βs : ℝ≥0)
    (F : Set Site → ℝ) (x : Site) (t : ℝ) : ℝ :=
  ∫ q, F (cluster (seed A q) x) ∂law L βs t.toNNReal

noncomputable def latticeFlux (L : ℕ) (A : Finset Site) (βs : ℝ≥0)
    (F : Set Site → ℝ) (x : Site) (t : ℝ) : ℝ :=
  ∫ q, ∑' a : Site, ∑' b : Site, row L F x (seed A q) a b ∂law L βs t.toNNReal

abbrev Exterior (A : Finset Site) := Auxiliary59.outerEdges A
abbrev Interior (A : Finset Site) := Auxiliary59.innerSeedEdges A ∅

open Classical in
noncomputable def profile (L : ℕ) (A : Finset Site) (βs c : ℝ≥0)
    (e : Sym2 Site) : unitInterval :=
  if e ∈ Interior A then 1 else if e ∈ Exterior A then
    PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) c e
  else PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) (c - βs) e

theorem seed_map (L : ℕ) (A : Finset Site) (βs c : ℝ≥0) :
    (law L βs c).map (seed A) = (prodBernoulli (profile L A βs c)).map Bridge.toBondConfig := by
  classical
  have he (ω r : Config) : seedConfig ∅ ω r = ω := by
    funext e
    simp [seedConfig]
  have h := Auxiliary59.double_seed_law L c (c - βs) A ∅ (Finset.disjoint_empty_right A)
  simp only [he, Finset.union_empty] at h
  rw [h]
  congr 2

private def liftBond {V : Type*} {S : Finset Site} (ρ : V ≃ S) (e : Auxiliary27.Bond V) : Bond :=
  ⟨e.1.map (fun v => (ρ v : Site)), (Sym2.isDiag_map (Subtype.val_injective.comp ρ.injective)).not.mpr e.2⟩

private theorem liftBond_injective {V : Type*} {S : Finset Site} (ρ : V ≃ S) :
    Function.Injective (liftBond ρ) := by
  intro e f h
  exact Subtype.ext (Sym2.map.injective (Subtype.val_injective.comp ρ.injective)
    (congrArg Subtype.val h))

private theorem cluster_window_image {V : Type*} {S : Finset Site} (ρ : V ≃ S)
    (ω : Config) (x : V) :
    cluster (window S ω) (ρ x : Site) =
      (fun v => (ρ v : Site)) '' {y : V | Auxiliary27.components (fun e => ω (liftBond ρ e)) x y} := by
  classical
  ext y
  constructor
  · intro hy
    change Relation.ReflTransGen _ (ρ x : Site) y at hy
    induction hy with
    | refl => exact ⟨x, (Auxiliary27.components _).iseqv.refl x, rfl⟩
    | @tail u v hxu huv ih =>
      obtain ⟨u', hp, rfl⟩ := ih
      obtain ⟨hne, hopen⟩ := huv
      have ho : (ρ u' : Site) ∈ S ∧ v ∈ S ∧
          ω ⟨s((ρ u' : Site), v), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
        simpa [window, and_assoc] using hopen
      let y : V := ρ.symm ⟨v, ho.2.1⟩
      have hyv : (ρ y : Site) = v := by simp [y]
      refine ⟨y, (Auxiliary27.components_iff _ _ _).2 ?_, hyv⟩
      refine ((Auxiliary27.components_iff _ _ _).1 hp).tail
        ⟨Sym2.mk_isDiag_iff.not.mpr (fun heq => hne ((congrArg (fun w => (ρ w : Site)) heq).trans hyv)), ?_⟩
      convert ho.2.2 using 3
      simp [liftBond, hyv]
  · rintro ⟨z, hz, rfl⟩
    change Auxiliary27.components (fun e => ω (liftBond ρ e)) x z at hz
    rw [Auxiliary27.components_iff] at hz
    change Relation.ReflTransGen _ (ρ x : Site) (ρ z : Site)
    induction hz with
    | refl => exact .refl
    | @tail u v hxu huv ih =>
      obtain ⟨hne, hopen⟩ := huv
      have hne' : (ρ u : Site) ≠ (ρ v : Site) := fun h =>
        hne (Sym2.mk_isDiag_iff.mpr (ρ.injective (Subtype.ext h)))
      have ho : ω ⟨s((ρ u : Site), (ρ v : Site)), Sym2.mk_isDiag_iff.not.mpr hne'⟩ = true := hopen
      exact ih.tail ⟨hne', by simpa [window, (ρ u).2, (ρ v).2] using ho⟩

open Classical in
private noncomputable def rootScore {V : Type*} (F : Finset V → ℝ) (o : V) (π : Finset (Finset V)) : ℝ :=
  ∑ A ∈ π, if o ∈ A then F A else 0

private theorem rootScore_blocks {V : Type*} [Fintype V] (F : Finset V → ℝ) (o : V) (π : Setoid V) :
    rootScore F o (Auxiliary27.blocks π) = F (Auxiliary27.classFinset π o) := by
  classical
  unfold rootScore
  rw [Finset.sum_eq_single (Auxiliary27.classFinset π o)]
  · simp [Auxiliary27.mem_classFinset]
  · intro A hA hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
    refine ite_eq_right (fun h => (hne ?_).elim)
    apply (Auxiliary27.classFinset_eq_iff π o x).2
      (π.iseqv.symm ((Auxiliary27.mem_classFinset π x o).1 h)) |>.symm
  · intro h
    exact (h (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)).elim

open Classical in
private noncomputable def cross {V : Type*} [Fintype V] (F : Finset V → ℝ) (o : V) (π : Setoid V)
    (J : Sym2 V → ℝ) (a b : V) : ℝ :=
  if π o a ∧ ¬ π o b then J s(a, b) * 
    (F (Auxiliary27.classFinset π o ∪ Auxiliary27.classFinset π b) - F (Auxiliary27.classFinset π o)) else 0

private theorem rootScore_increment {V : Type*} [Fintype V] (F : Finset V → ℝ) (o : V) (π : Setoid V)
    (J : Sym2 V → ℝ) (a b : V) :
    J s(a, b) * (rootScore F o (Auxiliary27.blocks (Auxiliary27.merge π s(a, b))) - rootScore F o (Auxiliary27.blocks π)) =
      cross F o π J a b + cross F o π J b a := by
  classical
  simp only [rootScore_blocks]
  by_cases ha : π o a <;> by_cases hb : π o b
  · rw [Auxiliary27.classFinset_merge_same π a b o (π.iseqv.trans (π.iseqv.symm ha) hb)]
    simp [cross, ha, hb]
  · rw [Auxiliary27.classFinset_merge_left π a b o ha,
      ← (Auxiliary27.classFinset_eq_iff π o a).2 ha]
    simp [cross, ha, hb]
  · rw [Auxiliary27.classFinset_merge_right π a b o hb,
      ← (Auxiliary27.classFinset_eq_iff π o b).2 hb, Finset.union_comm (Auxiliary27.classFinset π a)]
    simp [cross, ha, hb, Sym2.eq_swap (a := a) (b := b)]
  · rw [Auxiliary27.classFinset_merge_other π a b o ha hb]
    simp [cross, ha, hb]

private theorem finite_opening_sum {V : Type*} [Fintype V] [LinearOrder V]
    (F : Finset V → ℝ) (o : V) (J : Sym2 V → ℝ) (ω : Auxiliary27.Bond V → Bool) :
    (∑ e : Auxiliary27.Bond V, J e.1 *
      (rootScore F o (Auxiliary27.partition (PercLib.Probability.FiniteProfile.force e true ω)) -
        rootScore F o (Auxiliary27.partition ω))) =
      ∑ a : V, ∑ b : V, cross F o (Auxiliary27.components ω) J a b := by
  classical
  let π := Auxiliary27.components ω
  let G (e : Sym2 V) :=
    J e * (rootScore F o (Auxiliary27.blocks (Auxiliary27.merge π e)) - rootScore F o (Auxiliary27.blocks π))
  have hopening : (∑ e : Auxiliary27.Bond V, J e.1 *
      (rootScore F o (Auxiliary27.partition (PercLib.Probability.FiniteProfile.force e true ω)) -
        rootScore F o (Auxiliary27.partition ω))) = ∑ e : Auxiliary27.Bond V, G e.1 := by
    apply Finset.sum_congr rfl
    intro e _
    rw [Auxiliary27.partition_eq_blocks, Auxiliary27.components_force, Auxiliary27.partition_eq_blocks]
  have hsum : (∑ e : Auxiliary27.Bond V, G e.1) =
      ∑ e ∈ (Finset.univ : Finset V).sym2 with ¬ e.IsDiag, G e := by
    rw [← Finset.sum_subtype]
    intro e
    simp
  rw [hopening, hsum, ← Auxiliary27.half_offDiag_eq_sym2 (Finset.univ : Finset V) G]
  have hsplit :
      (∑ p ∈ (Finset.univ : Finset V).offDiag, G s(p.1, p.2)) =
        ∑ a : V, ∑ b : V, G s(a, b) := by
    have heq : (Finset.univ : Finset V).offDiag =
        ((Finset.univ : Finset V) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2) := by
      ext p
      simp
    rw [heq, Finset.sum_filter,
      ← Finset.sum_product (f := fun p : V × V => G s(p.1, p.2))]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ _
    by_cases hab : a = b
    · subst b
      simp [G, rootScore_increment, cross]
    · simp [hab]
  rw [hsplit]
  simp_rw [show ∀ a b, G s(a, b) = cross F o π J a b + cross F o π J b a from
    rootScore_increment F o π J, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => cross F o π J b a)]
  ring

private theorem cluster_window_finset {V : Type*} [Fintype V] {S : Finset Site}
    (ρ : V ≃ S) (ω : Config) (x : V) :
    cluster (window S ω) (ρ x : Site) =
      (fun v => (ρ v : Site)) '' (Auxiliary27.classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) x :
        Set V) := by
  rw [cluster_window_image]
  congr 1
  ext y
  exact (Auxiliary27.mem_classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) x y).symm

private theorem finiteRow_sum {V : Type*} [Fintype V] (L : ℕ) (S : Finset Site)
    (ρ : V ≃ S) (o : V) (F : Set Site → ℝ) (ω : Config) :
    (∑' a : Site, ∑' b : Site, finiteRow L S F (ρ o) ω a b) =
      ∑ a : V, ∑ b : V, cross (fun C => F ((fun v => (ρ v : Site)) '' (C : Set V)))
        o (Auxiliary27.components (fun e => ω (liftBond ρ e))) (restrictedRate L ρ) a b := by
  classical
  let g (a b : Site) := row L F (ρ o) (window S ω) a b
  have hg (a : Site) :
      (∑' b, finiteRow L S F (ρ o) ω a b) =
        (S : Set Site).indicator (fun a => ∑' b : S, g a b) a := by
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem (show a ∈ (S : Set Site) from ha)]
      change (∑' b : Site, finiteRow L S F (ρ o) ω a b) = ∑' b : (S : Set Site), g a b
      rw [tsum_subtype (S : Set Site) (g a)]
      exact tsum_congr fun b => by by_cases hb : b ∈ S <;> simp [finiteRow, ha, hb, g]
    · simp [finiteRow, ha]
  simp_rw [hg]
  rw [← tsum_subtype (S : Set Site) (fun a => ∑' b : S, g a b)]
  simp only [tsum_fintype]
  trans ∑ a : V, ∑ b : S, g (ρ a) b
  · exact (Equiv.sum_comp ρ (fun a : S => ∑ b : S, g a b)).symm
  refine Finset.sum_congr rfl fun a _ => ?_
  trans ∑ b : V, g (ρ a) (ρ b)
  · exact (Equiv.sum_comp ρ (fun b : S => g (ρ a) b)).symm
  refine Finset.sum_congr rfl fun b _ => ?_
  have hi : Function.Injective (fun v => (ρ v : Site)) := Subtype.val_injective.comp ρ.injective
  have hmem (v : V) : (ρ v : Site) ∈ cluster (window S ω) (ρ o : Site) ↔
      Auxiliary27.components (fun e => ω (liftBond ρ e)) o v := by
    rw [cluster_window_image ρ ω o, hi.mem_set_image]
    rfl
  simp only [g, row, hmem, cross]
  split_ifs
  · rw [cluster_window_finset ρ ω o, cluster_window_finset ρ ω b,
      gain, ite_eq_left (_ : _ ∧ _)]
    · rw [Finset.coe_union, Set.image_union, restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk]
    · exact ⟨(Finset.finite_toSet _).image _, (Finset.finite_toSet _).image _⟩
  · rfl

open Classical in
private noncomputable def unforcedTime (A : Finset Site) (βs : ℝ≥0) (e : Sym2 Site) : ℝ :=
  if e ∈ Exterior A then 0 else βs

open Classical in
private noncomputable def boxWeight {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset Site} (ρ : V ≃ S) (L : ℕ) (A : Finset Site) (βs : ℝ≥0)
    (t : ℝ) (ω : Auxiliary27.Bond V → Bool) : ℝ :=
  ∏ e, if (liftBond ρ e).1 ∈ Interior A then (if ω e = true then 1 else 0)
    else if ω e = true then
      1 - Real.exp (-((t - unforcedTime A βs (liftBond ρ e).1) * restrictedRate L ρ e.1))
    else Real.exp (-((t - unforcedTime A βs (liftBond ρ e).1) * restrictedRate L ρ e.1))

private theorem finite_integral {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset Site} (ρ : V ≃ S) (L : ℕ) (A : Finset Site) {βs c : ℝ≥0} (hc : βs ≤ c)
    (f : (Auxiliary27.Bond V → Bool) → ℝ) :
    (∫ q, f (fun e => seed A q (liftBond ρ e)) ∂law L βs c) =
      ∑ η, boxWeight ρ L A βs c η * f η := by
  classical
  let g : Auxiliary27.Bond V → Sym2 Site := fun e => (liftBond ρ e).1
  have hg : Function.Injective g :=
    Subtype.val_injective.comp (liftBond_injective ρ)
  let eval (ω : Config) := f (fun e => ω (liftBond ρ e))
  let bools (B : Set (Auxiliary27.Bond V)) (e : Auxiliary27.Bond V) : Bool := decide (e ∈ B)
  have hmeval : Measurable eval :=
    Measurable.of_discrete.comp (measurable_pi_iff.mpr fun e => measurable_pi_apply (liftBond ρ e))
  have he (B : Set (Sym2 Site)) : eval (Bridge.toBondConfig B) = f (bools (g ⁻¹' B)) := by
    apply congrArg f
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [bools, mem_preimage, decide_eq_true_eq, Bridge.toBondConfig_apply, g]
  have hb (η : Auxiliary27.Bond V → Bool) :
      bools (PercLib.Probability.FiniteProfile.toSet η) = η := by
    ext e
    simp [bools, PercLib.Probability.FiniteProfile.toSet]
  change (∫ q, eval (seed A q) ∂law L βs c) = _
  rw [← integral_map (Auxiliary59.measurable_seedConfig A).aemeasurable hmeval.aestronglyMeasurable,
    seed_map, integral_map Bridge.measurable_toBondConfig.aemeasurable hmeval.aestronglyMeasurable]
  simp_rw [he]
  change (∫ B : Set (Sym2 Site), (f ∘ bools) (g ⁻¹' B) ∂prodBernoulli (profile L A βs c)) = _
  rw [← integral_map (PercLib.Probability.measurable_preimage_set g).aemeasurable
    (Measurable.of_discrete : Measurable (f ∘ bools)).aestronglyMeasurable,
    PercLib.Probability.prodBernoulli_map_preimage _ hg,
    PercLib.Probability.FiniteProfile.integral_prodBernoulli_eq_expectation]
  simp only [PercLib.Probability.FiniteProfile.expectation, Function.comp_apply, hb]
  refine Finset.sum_congr ?_ (fun η _ => ?_)
  · ext η
    simp
  rw [mul_comm (f η)]
  apply congrArg (fun w : ℝ => w * f η)
  unfold PercLib.Probability.FiniteProfile.weight boxWeight
  refine Finset.prod_congr rfl fun e _ => ?_
  change (if η e = true then (profile L A βs c (g e) : ℝ) else 1 - (profile L A βs c (g e) : ℝ)) =
    (if g e ∈ Interior A then (if η e = true then 1 else 0)
    else if η e = true then 1 - Real.exp (-(((c : ℝ) - unforcedTime A βs (g e)) * restrictedRate L ρ e.1))
    else Real.exp (-(((c : ℝ) - unforcedTime A βs (g e)) * restrictedRate L ρ e.1)))
  have hp (d : ℝ≥0) :
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) d (g e) : ℝ) =
        1 - Real.exp (-((d : ℝ) * restrictedRate L ρ e.1)) := by
    simp [g, liftBond, restrictedRate, PercLib.Percolation.Bond.intensityProfile, neg_mul]
  by_cases hi : g e ∈ Interior A
  · cases η e <;> simp [profile, hi]
  · by_cases hx : g e ∈ Exterior A
    · cases η e <;> simp [profile, hi, hx, hp, unforcedTime]
    · cases η e <;> simp [profile, hi, hx, hp, unforcedTime, NNReal.coe_sub hc]

universe u

abbrev OffsetGenerator := ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
    (J o : Sym2 Λ → ℝ) (forced : Sym2 Λ → Prop) (_instP : DecidablePred forced)
    (f : Finset (Finset Λ) → ℝ) (β : ℝ),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if forced e.1 then (if ω e = true then 1 else 0) else
        if ω e = true then 1 - Real.exp (-((b - o e.1) * J e.1))
        else Real.exp (-((b - o e.1) * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β

theorem finite_derivative
    (hgen : OffsetGenerator.{u}) (L : ℕ) (A S : Finset Site) (βs : ℝ≥0)
    (F : Set Site → ℝ) {x : Site} (hx : x ∈ S) :
    (∀ t ∈ Ici (βs : ℝ),
        HasDerivWithinAt (finiteScore L A S βs F x) (finiteFlux L A S βs F x t) (Ici (βs : ℝ)) t) ∧
      ContinuousOn (finiteFlux L A S βs F x) (Ici (βs : ℝ)) := by
  classical
  let V := ULift.{u} S
  let ρ : V ≃ S := Equiv.ulift
  let instLinearOrder : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let instDecidableEq_alt : DecidableEq V := instLinearOrder.toDecidableEq
  let J := restrictedRate L ρ
  let root : V := ρ.symm ⟨x, hx⟩
  have hroot : (ρ root : Site) = x := by simp [root]
  let f (C : Finset V) := F ((fun v => (ρ v : Site)) '' (C : Set V))
  let Q (t : ℝ) := ∑ η, boxWeight ρ L A βs t η * rootScore f root (Auxiliary27.partition η)
  let R (t : ℝ) := ∑ η, boxWeight ρ L A βs t η *
    ∑ a : V, ∑ b : V, cross f root (Auxiliary27.components η) J a b
  have hQ (t : ℝ) (ht : t ∈ Ici (βs : ℝ)) : finiteScore L A S βs F x t = Q t := by
    have ht0 : 0 ≤ t := βs.coe_nonneg.trans ht
    have hts : βs ≤ t.toNNReal := by exact_mod_cast ht.trans_eq (Real.coe_toNNReal t ht0).symm
    have he (q : Sample) : F (cluster (window S (seed A q)) x) =
        rootScore f root (Auxiliary27.partition (fun e => seed A q (liftBond ρ e))) := by
      rw [Auxiliary27.partition_eq_blocks, rootScore_blocks, ← hroot, cluster_window_finset]
    unfold finiteScore
    simp_rw [he]
    rw [finite_integral ρ L A hts (fun η => rootScore f root (Auxiliary27.partition η)),
      Real.coe_toNNReal t ht0]
  have hR (t : ℝ) (ht : t ∈ Ici (βs : ℝ)) : finiteFlux L A S βs F x t = R t := by
    have ht0 : 0 ≤ t := βs.coe_nonneg.trans ht
    have hts : βs ≤ t.toNNReal := by exact_mod_cast ht.trans_eq (Real.coe_toNNReal t ht0).symm
    simp only [finiteFlux, ← hroot, finiteRow_sum]
    rw [finite_integral ρ L A hts (fun η => ∑ a : V, ∑ b : V, cross f root (Auxiliary27.components η) J a b),
      Real.coe_toNNReal t ht0]
  refine ⟨?_, ?_⟩
  · intro t ht
    let lift (e : Sym2 V) := e.map (fun v => (ρ v : Site))
    have h := hgen V inferInstance instDecidableEq_alt J (fun e => unforcedTime A βs (lift e))
      (fun e => lift e ∈ Interior A) (fun _ => Classical.propDecidable _) (rootScore f root) t
    simp only [← Auxiliary27.partition_eq_draft] at h
    simp_rw [← Auxiliary27.opening_sum_eq_block_generator J (rootScore f root),
      @finite_opening_sum V inferInstance instLinearOrder f root J] at h
    have hd : HasDerivAt Q (R t) t := h
    rw [hR t ht]
    exact hd.hasDerivWithinAt.congr_of_mem (fun v hv => hQ v hv) ht
  · have hc : Continuous R := by
      apply continuous_finsetSum
      intro η _
      apply Continuous.mul _ continuous_const
      unfold boxWeight
      apply continuous_finsetProd
      intro e _
      split_ifs <;> fun_prop
    exact hc.continuousOn.congr hR

private theorem tsum_outside (ω : Config) (x : Site) (r : Site → ℝ) (h : Set Site → ℝ)
    (hs : Summable (fun b : {b : Site // b ∉ cluster ω x} => r b * h (cluster ω b))) :
    Summable (fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x} =>
        (∑' c : (B : Set Site), r c) * h B) ∧
    ∑' b : {b : Site // b ∉ cluster ω x}, r b * h (cluster ω b) =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x},
        (∑' c : (B : Set Site), r c) * h B := by
  have hB (p : Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x}, B.1) :
      cluster ω (p.2 : Site) = p.1.1 := by
    rcases p.1.2.1 with ⟨u, hu⟩
    exact (cluster_eq_of_mem (hu.symm ▸ p.2.2)).trans hu
  have hs' : Summable (fun p : (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x}, B.1) =>
      r p.2 * h p.1.1) := by
    refine ((Auxiliary818.clusterOutsideEquiv ω x).summable_iff.mpr hs).congr fun p => ?_
    change r (p.2 : Site) * h (cluster ω (p.2 : Site)) = _
    rw [hB p]
  have hfib : ∀ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x},
      ∑' c : (B : Set Site), r c * h B.1 = (∑' c : (B : Set Site), r c) * h B.1 :=
    fun B => tsum_mul_right
  refine ⟨hs'.sigma.congr fun B => hfib B, ?_⟩
  calc _ = ∑' p : (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x}, B.1),
        r p.2 * h p.1.1 := by
        rw [← (Auxiliary818.clusterOutsideEquiv ω x).tsum_eq]
        refine tsum_congr fun p => ?_
        change r (p.2 : Site) * h (cluster ω (p.2 : Site)) = _
        rw [hB p]
    _ = _ := by rw [hs'.tsum_sigma]; exact tsum_congr fun B => hfib B

private theorem mergeRate_toReal (L : ℕ) {A B : Set Site} (hA : A.Finite) (hB : B.Finite) :
    (mergeRate L A B).toReal = ∑' a : A, ∑' b : B, interaction L ((b : Site) - a) := by
  classical
  have instFintypeBP924 := hB.fintype
  have instFintypeAP924 := hA.fintype
  unfold mergeRate
  have h1 : ∀ a : A, ∑' b : B, ENNReal.ofReal (interaction L ((b : Site) - a)) ≠ ⊤ := fun a => by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_toReal_eq (fun a => h1 a)]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun b => ENNReal.toReal_ofReal (Bridge.interaction_nonneg L _)

theorem flux_row_eq (L : ℕ) (F : Set Site → ℝ) (x : Site)
    (ω : Config) (hfin : ∀ y : Site, (cluster ω y).Finite)
    (hrowsum : ∀ a : Site, Summable (fun b => row L F x ω a b)) :
    Summable (fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x} =>
      (mergeRate L (cluster ω x) B).toReal * (F (cluster ω x ∪ B) - F (cluster ω x))) ∧
    (∑' a : Site, ∑' b : Site, row L F x ω a b) =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω x},
        (mergeRate L (cluster ω x) B).toReal * (F (cluster ω x ∪ B) - F (cluster ω x)) := by
  classical
  set A := cluster ω x with hA
  have hAfin : A.Finite := hfin x
  let gB (B : Set Site) : ℝ := F (A ∪ B) - F A
  have hrowa (a : Site) : ∑' b, row L F x ω a b =
      if a ∈ A then ∑' b : {b : Site // b ∉ A}, interaction L (b - a) * gB (cluster ω b) else 0 := by
    by_cases ha : a ∈ A
    · rw [ite_eq_left ha, ← tsum_subtype_eq_of_support_subset (s := {b : Site | b ∉ A})]
      · refine tsum_congr fun b => ?_
        have hb : (b : Site) ∉ A := b.2
        simp [row, ← hA, ha, hb, gain, hAfin, hfin b, gB]
      · intro b hb
        by_contra hbA
        exact hb (by simp [row, ← hA, not_not.mp hbA, ha])
    · rw [ite_eq_right ha]
      simp [row, ← hA, ha]
  have hsum_a (a : Site) (ha : a ∈ A) : Summable (fun b : {b : Site // b ∉ A} =>
      interaction L (b - a) * gB (cluster ω b)) := by
    refine ((hrowsum a).comp_injective Subtype.val_injective).congr fun b => ?_
    have hb : (b : Site) ∉ A := b.2
    simp [Function.comp, row, ← hA, ha, hb, gain, hAfin, hfin b, gB]
  have hout (a : Site) (ha : a ∈ A) := tsum_outside ω x (fun c => interaction L (c - a)) gB
    (by simpa only [← hA] using hsum_a a ha)
  have instFintypeRoot := hAfin.fintype
  let T := hAfin.toFinset
  have hT (a : Site) : a ∈ T ↔ a ∈ A := Set.Finite.mem_toFinset hAfin
  have hmr (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) :
      (mergeRate L A B.1).toReal = ∑ a ∈ T, ∑' c : (B.1 : Set Site), interaction L (c - a) := by
    have hBf : B.1.Finite := by
      obtain ⟨x, hx⟩ := B.2.1
      exact hx ▸ hfin x
    rw [mergeRate_toReal L hAfin hBf, tsum_fintype]
    exact Finset.sum_bij (fun a _ => (a : Site)) (fun a _ => (hT a).mpr a.2)
      (fun a _ b _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (hT a).mp ha⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ => rfl)
  have hsumB (a : Site) (ha : a ∈ T) : Summable (fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A} =>
      (∑' c : (B.1 : Set Site), interaction L (c - a)) * gB B.1) := (hout a ((hT a).mp ha)).1
  have hfun : (fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A} =>
      (mergeRate L A B.1).toReal * (F (A ∪ B.1) - F A)) = fun B =>
      ∑ a ∈ T, (∑' c : (B.1 : Set Site), interaction L (c - a)) * gB B.1 := by
    funext B
    rw [hmr B, Finset.sum_mul]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact summable_sum hsumB
  · rw [hfun, Summable.tsum_finsetSum hsumB]
    simp_rw [hrowa]
    rw [tsum_eq_sum (s := T)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [ite_eq_left ((hT a).mp ha)]
      exact (hout a ((hT a).mp ha)).2
    · intro a ha
      rw [ite_eq_right (fun h => ha ((hT a).mpr h))]

theorem calculus_of_flux_limit (score flux : ℝ → ℝ) (Fc Ff : ℕ → ℝ → ℝ) {a b : ℝ}
    (hfinite : ∀ᶠ n in atTop, ContinuousOn (Ff n) (Ici a) ∧
      ∀ t ∈ Ici a, HasDerivWithinAt (Fc n) (Ff n t) (Ici a) t)
    (hu : TendstoUniformlyOn Ff flux atTop (Icc a b))
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun n => Fc n t) atTop (𝓝 (score t))) :
    (∀ c ∈ Ico a b, HasDerivWithinAt score (flux c) (Ici a) c) ∧
    ContinuousOn flux (Icc a b) ∧
      ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, flux u) = score t - score s := by
  have hGc : ContinuousOn flux (Icc a b) := hu.continuousOn
    (hfinite.mono fun n hn => hn.1.mono Icc_subset_Ici_self).frequently
  have hing (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      IntervalIntegrable flux volume s t :=
    (hGc.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
  have hint (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      (∫ u in s..t, flux u) = score t - score s := by
    have hsub : Icc s t ⊆ Ici a := fun _ hu => hs.trans hu.1
    have hlims : Tendsto (fun n => ∫ u in s..t, Ff n u) atTop (𝓝 (∫ u in s..t, flux u)) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hden : 0 < t - s + 1 := by linarith
      filter_upwards [hfinite, Metric.tendstoUniformlyOn_iff.1 hu _ (div_pos hε hden)]
        with n hfin hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        ((hfin.1.mono hsub).intervalIntegrable_of_Icc hst) (hing s t hs hst ht)]
      have hB := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
        (f := fun u => Ff n u - flux u) (C := ε / (t - s + 1)) (fun u hu' => by
          rw [uIoc_of_le hst] at hu'
          rw [← dist_eq_norm, dist_comm]
          exact (hn u ⟨hs.trans hu'.1.le, hu'.2.trans ht⟩).le)
      rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hB
      exact hB.trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith)
    have hlim' := (hlim t ⟨hs.trans hst, ht⟩).sub (hlim s ⟨hs, hst.trans ht⟩)
    refine tendsto_nhds_unique hlims (hlim'.congr' ?_)
    filter_upwards [hfinite] with n hn
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst
      (fun u hu => (hn.2 u (hs.trans hu.1)).continuousWithinAt.mono fun v hv => hs.trans hv.1)
      (fun u hu => (hn.2 u (hs.trans hu.1.le)).mono fun v hv => hs.trans (hu.1.le.trans hv.le))
      ((hn.1.mono hsub).intervalIntegrable_of_Icc hst)
  refine ⟨?_, hGc, hint⟩
  intro c hc
  let G (t : ℝ) := flux (max t a)
  have hG : ContinuousOn G (Iio b) := hGc.comp (by fun_prop)
    (fun t ht => ⟨le_max_right _ _, max_le ht.le (hc.1.trans hc.2.le)⟩)
  have hsub : Icc a c ⊆ Iio b := fun _ ht => ht.2.trans_lt hc.2
  have hGint : IntervalIntegrable G volume a c := (hG.mono hsub).intervalIntegrable_of_Icc hc.1
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      score t = (∫ u in a..t, G u) + score a := by
    have heq : (∫ u in a..t, G u) = ∫ u in a..t, flux u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      simp [G, max_eq_left hu.1]
    rw [heq, hint a t le_rfl ht.1 ht.2, sub_add_cancel]
  have hd := (intervalIntegral.integral_hasDerivAt_right hGint
    (hG.stronglyMeasurableAtFilter isOpen_Iio _ hc.2)
    (hG.continuousAt (Iio_mem_nhds hc.2))).add_const (score a)
  have hevent : score =ᶠ[𝓝[Ici a] c] (fun t => (∫ u in a..t, G u) + score a) := by
    filter_upwards [self_mem_nhdsWithin (s := Ici a),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc.2)] with t ht htb
    exact he t ⟨ht, htb.le⟩
  have hd' := hd.hasDerivWithinAt.congr_of_eventuallyEq hevent (he c ⟨hc.1, hc.2.le⟩)
  simpa only [G, max_eq_left hc.1] using hd'

end Z6.Auxiliary924
