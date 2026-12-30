module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Proofs.MomentGenerator
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.RootedLaw

/-!
# Box-to-lattice transfer for the marked cluster sums

eq:marked-hierarchy
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary852.MarkedTransform

open Auxiliary2965 (Site Config size rate restrictedRate finiteWeight measurable_size measurable_mem)
open Auxiliary818 (window window_measurable window_le)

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

private theorem monotone_percolation_integral {L : ℕ} {β b : ℝ≥0} (hβb : β ≤ b)
    {F : Config → ℝ≥0∞} (hm : Measurable F) (hF : Monotone F) :
    (∫⁻ ω, F ω ∂percolationMeasure L β) ≤ ∫⁻ ω, F ω ∂percolationMeasure L b := by
  simp only [Bridge.percolationMeasure_eq_map, lintegral_map hm Bridge.measurable_toBondConfig]
  apply PercLib.Probability.lintegral_prodBernoulli_mono _ _
    (fun e => PercLib.Percolation.Bond.intensityProfile_mono _ hβb e)
    (hm.comp Bridge.measurable_toBondConfig)
  intro ω η h
  apply hF
  intro e
  exact Bool.le_iff_imp.2 fun he => (Bridge.toBondConfig_apply _ _).2
    (h ((Bridge.toBondConfig_apply _ _).1 he))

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

private theorem finite_integral {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (S : Finset Site) (ρ : V ≃ S) (β : ℝ≥0)
    (F : (Auxiliary27.Bond V → Bool) → ℝ) :
    (∫ ω, F (fun e => ω (liftBond ρ e)) ∂percolationMeasure L β) =
      ∑ η, finiteWeight (restrictedRate L ρ) β η * F η := by
  classical
  open ProbabilityTheory in
  let μ (e : Bond) := bernoulliMeasure true false (percolationProfile L β e)
  have hmap : (percolationMeasure L β).map (fun ω (e : Auxiliary27.Bond V) => ω (liftBond ρ e)) =
      Measure.infinitePi (fun e : Auxiliary27.Bond V => μ (liftBond ρ e)) :=
    PercLib.Probability.infinitePi_map_comp_injective μ (liftBond_injective ρ)
  rw [← integral_map (by fun_prop : Measurable fun ω : Config =>
    fun e : Auxiliary27.Bond V => ω (liftBond ρ e)).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hmap, integral_fintype]
  · refine Finset.sum_congr rfl fun η _ => ?_
    simp only [Measure.real_def, smul_eq_mul]
    rw [Measure.infinitePi_singleton, tprod_fintype, ENNReal.toReal_prod, finiteWeight]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    have hp := coe_percolationProfile L β (liftBond ρ e)
    have hrate : bondRate L (liftBond ρ e) = restrictedRate L ρ e.1 := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simpa only [liftBond, restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk] using
          (show bondRate L ⟨s((ρ a : Site), (ρ b : Site)), _⟩ =
            interaction L ((ρ b : Site) - ρ a) from rfl)
    rw [hrate, neg_mul] at hp
    change (μ (liftBond ρ e)).real {η e} = _
    cases hη : η e <;> simp [μ, hp]
  · exact Integrable.of_finite

@[expose] noncomputable def gain (F : Set Site → ℝ) (A B : Set Site) : ℝ :=
  open Classical in if A.Finite ∧ B.Finite then F (A ∪ B) - F A else 0

@[expose] noncomputable def row (L : ℕ) (F : Set Site → ℝ) (ω : Config) (a b : Site) : ℝ :=
  open Classical in
  if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 then
    interaction L (b - a) * gain F (cluster ω 0) (cluster ω b)
  else 0

@[expose] noncomputable def finiteRow (L : ℕ) (S : Finset Site)
    (F : Set Site → ℝ) (ω : Config) (a b : Site) : ℝ :=
  open Classical in if a ∈ S ∧ b ∈ S then row L F (window S ω) a b else 0

@[expose] noncomputable def finiteScore (L : ℕ) (S : Finset Site) (F : Set Site → ℝ)
    (t : ℝ) : ℝ :=
  ∫ ω, F (cluster (window S ω) 0) ∂percolationMeasure L t.toNNReal

@[expose] noncomputable def finiteFlux (L : ℕ) (S : Finset Site) (F : Set Site → ℝ)
    (t : ℝ) : ℝ :=
  ∫ ω, ∑' a : Site, ∑' b : Site, finiteRow L S F ω a b ∂percolationMeasure L t.toNNReal

@[expose] noncomputable def latticeScore (L : ℕ) (F : Set Site → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, F (cluster ω 0) ∂percolationMeasure L t.toNNReal

@[expose] noncomputable def latticeFlux (L : ℕ) (F : Set Site → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, ∑' a : Site, ∑' b : Site, row L F ω a b ∂percolationMeasure L t.toNNReal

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
    (ρ : V ≃ S) (o : V) (ho : (ρ o : Site) = 0) (F : Set Site → ℝ) (ω : Config) :
    (∑' a : Site, ∑' b : Site, finiteRow L S F ω a b) =
      ∑ a : V, ∑ b : V, cross (fun C => F ((fun v => (ρ v : Site)) '' (C : Set V)))
        o (Auxiliary27.components (fun e => ω (liftBond ρ e))) (restrictedRate L ρ) a b := by
  classical
  let g (a b : Site) := row L F (window S ω) a b
  have hg (a : Site) :
      (∑' b, finiteRow L S F ω a b) =
        (S : Set Site).indicator (fun a => ∑' b : S, g a b) a := by
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem (show a ∈ (S : Set Site) from ha)]
      change (∑' b : Site, finiteRow L S F ω a b) = ∑' b : (S : Set Site), g a b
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
  have hmem (v : V) : (ρ v : Site) ∈ cluster (window S ω) (0 : Site) ↔
      Auxiliary27.components (fun e => ω (liftBond ρ e)) o v := by
    rw [← ho, cluster_window_image ρ ω o, hi.mem_set_image]
    rfl
  simp only [g, row, hmem, cross]
  split_ifs
  · rw [← ho, cluster_window_finset ρ ω o, cluster_window_finset ρ ω b,
      gain, ite_eq_left (_ : _ ∧ _)]
    · rw [Finset.coe_union, Set.image_union, restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk]
    · exact ⟨(Finset.finite_toSet _).image _, (Finset.finite_toSet _).image _⟩
  · rfl

universe u

abbrev FiniteGenerator := ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β

theorem finite_derivative_within
    (h_merger_generator_deriv : FiniteGenerator.{u})
    (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S) (F : Set Site → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (finiteScore L S F) (finiteFlux L S F t) (Ici 0) t := by
  classical
  let V := ULift.{u} S
  let ρ : V ≃ S := Equiv.ulift
  let order : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : DecidableEq V := order.toDecidableEq
  let J := restrictedRate L ρ
  let o : V := ρ.symm ⟨0, h0⟩
  have ho : (ρ o : Site) = 0 := by simp [o]
  let f (C : Finset V) := F ((fun v => (ρ v : Site)) '' (C : Set V))
  have h := h_merger_generator_deriv V inferInstance inferInstance J
    (fun _ => NNReal.coe_nonneg _) (rootScore f o) t ht
  simp only [← Auxiliary27.partition_eq_draft] at h
  simp_rw [← Auxiliary27.opening_sum_eq_block_generator J (rootScore f o),
    @finite_opening_sum V inferInstance order f o J] at h
  have hscore (x : ℝ) (hx : 0 ≤ x) :
      finiteScore L S F x = ∑ η, finiteWeight J x η * rootScore f o (Auxiliary27.partition η) := by
    have he (ω : Config) : F (cluster (window S ω) 0) =
        rootScore f o (Auxiliary27.partition (fun e => ω (liftBond ρ e))) := by
      rw [Auxiliary27.partition_eq_blocks, rootScore_blocks, ← ho, cluster_window_finset]
    unfold finiteScore
    simp_rw [he]
    rw [finite_integral L S ρ x.toNNReal (fun η => rootScore f o (Auxiliary27.partition η)),
      Real.coe_toNNReal x hx]
  have hflux : finiteFlux L S F t = ∑ η, finiteWeight J t η *
      ∑ a : V, ∑ b : V, cross f o (Auxiliary27.components η) J a b := by
    simp only [finiteFlux, finiteRow_sum L S ρ o ho]
    rw [finite_integral L S ρ t.toNNReal
      (fun η => ∑ a : V, ∑ b : V, cross f o (Auxiliary27.components η) J a b),
      Real.coe_toNNReal t ht]
  rw [hflux]
  exact h.hasDerivWithinAt.congr_of_mem (fun x hx => hscore x hx) ht

private theorem finiteFlux_continuous (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (F : Set Site → ℝ) : Continuous (finiteFlux L S F) := by
  classical
  let ρ : S ≃ S := Equiv.refl S
  let J := restrictedRate L ρ
  let o : S := ⟨0, h0⟩
  let f (C : Finset S) := F ((fun v => (ρ v : Site)) '' (C : Set S))
  let P (t : ℝ) : ℝ := ∑ η, finiteWeight J t η *
    ∑ a : S, ∑ b : S, cross f o (Auxiliary27.components η) J a b
  have hP : Continuous P := by
    apply continuous_finsetSum
    intro η _
    apply Continuous.mul _ continuous_const
    unfold finiteWeight
    apply continuous_finsetProd
    intro e _
    split_ifs <;> fun_prop
  have he : finiteFlux L S F = P ∘ fun t : ℝ => (t.toNNReal : ℝ) := by
    funext t
    simp only [finiteFlux, finiteRow_sum L S ρ o rfl, Function.comp]
    rw [finite_integral L S ρ t.toNNReal
      (fun η => ∑ a : S, ∑ b : S, cross f o (Auxiliary27.components η) J a b)]
  rw [he]
  exact hP.comp continuous_real_toNNReal.subtype_val

theorem measurable_row (L : ℕ) (F : Set Site → ℝ) (a b : Site) :
    Measurable fun ω => row L F ω a b := by
  classical
  exact (measurable_const.mul (Auxiliary45.measurable_pair_of_zero_infinite (gain F)
    (fun A B h => by simp [gain, h]) (fun A B h => by simp [gain, h]) 0 b)).ite
      ((measurable_mem 0 a).inter (measurable_mem 0 b).compl) measurable_const

private theorem measurable_finiteRow (L : ℕ) (S : Finset Site) (F : Set Site → ℝ) (a b : Site) :
    Measurable fun ω => finiteRow L S F ω a b := by
  classical
  by_cases h : a ∈ S ∧ b ∈ S
  · simpa only [finiteRow, ite_eq_left h, Function.comp_def] using
      (measurable_row L F a b).comp (window_measurable S)
  · simpa only [finiteRow, ite_eq_right h] using
      (measurable_const : Measurable fun _ : Config => (0 : ℝ))

theorem row_bound (L p : ℕ) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖row L F ω a b‖ₑ ≤ 2 * Auxiliary818.env L p ω a b := by
  classical
  unfold row Auxiliary818.env
  split_ifs with h h'
  · let A := cluster ω 0
    let B := cluster ω b
    have hnorm : ‖gain F A B‖ₑ ≤ 2 * (size A + size B) ^ p := by
      by_cases hfin : A.Finite ∧ B.Finite
      · rw [gain, ite_eq_left hfin]
        have hle : size (A ∪ B) ≤ size A + size B := by
          rw [← ENat.toENNReal_add]
          exact ENat.toENNReal_le.2 (Set.encard_union_le A B)
        have hterm (C : Set Site) : ‖F C‖ₑ ≤ size C ^ p := by
          rw [← ofReal_norm]
          refine (ENNReal.ofReal_le_ofReal (hF C)).trans ?_
          rw [← ENNReal.toReal_pow]
          exact ENNReal.ofReal_toReal_le
        calc
          _ ≤ ‖F (A ∪ B)‖ₑ + ‖F A‖ₑ := eNorm_sub_le
          _ ≤ (size A + size B) ^ p + (size A + size B) ^ p :=
            add_le_add ((hterm _).trans (pow_le_pow_left' hle _))
              ((hterm _).trans (pow_le_pow_left' (le_add_right le_rfl) _))
          _ = _ := (two_mul _).symm
      · simp [gain, hfin]
    rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg (Bridge.interaction_nonneg L _),
      ENNReal.ofReal_mul (Bridge.interaction_nonneg L _), ofReal_norm]
    simpa only [rate, mul_left_comm] using mul_le_mul_right hnorm (rate L a b)
  · exact (h' h.1).elim
  · simp
  · simp

private theorem finiteRow_bound (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b‖ₑ ≤ 2 * Auxiliary818.env L p ω a b := by
  classical
  unfold finiteRow
  split_ifs
  · exact (row_bound L p hF _ a b).trans (mul_le_mul_right (Auxiliary818.env_mono L p a b (window_le S ω)) 2)
  · simp

abbrev windowSites (L n : ℕ) : Finset Site := Auxiliary818.boxSites (2 * n + L)

def Localized (n : ℕ) (ω : Config) (x : Site) : Prop :=
  (∀ i, |x i| ≤ (n : ℤ)) ∧ ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (n : ℤ)

private theorem window_localized {L n : ℕ}
    (hbox : ∀ (m R : ℕ) (x : Site) (ω : Config), (∀ i, |x i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) ω) x =
          cluster ω x)
    (ω : Config) (x : Site) (hx : Localized n ω x) :
    cluster (window (windowSites L n) ω) x = cluster ω x :=
  hbox (2 * n + L) n x ω (fun i => by push_cast; linarith [hx.1 i]) hx.2

theorem sum_bound {Y : Site → Site → ℝ} {E : Site → Site → ℝ≥0∞}
    (hY : ∀ a b, ‖Y a b‖ₑ ≤ E a b) :
    ‖∑' a, ∑' b, Y a b‖ₑ ≤ ∑' a, ∑' b, E a b :=
  eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun a =>
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun b => hY a b))

private theorem sum_sub_of_bound {X Y : Site → Site → ℝ} {E : Site → Site → ℝ≥0∞}
    (hX : ∀ a b, ‖X a b‖ₑ ≤ E a b) (hY : ∀ a b, ‖Y a b‖ₑ ≤ E a b)
    (hE : (∑' a, ∑' b, E a b) < ⊤) :
    (∑' a, ∑' b, X a b) - (∑' a, ∑' b, Y a b) = ∑' a, ∑' b, (X a b - Y a b) := by
  have hinner (a : Site) : (∑' b, E a b) < ⊤ := (le_tsum _ a).trans_lt hE
  have hs (Z : Site → Site → ℝ) (hZ : ∀ a b, ‖Z a b‖ₑ ≤ E a b) :
      (Summable fun a => ∑' b, Z a b) ∧ ∀ a, Summable (Z a) :=
    ⟨Summable.of_eNorm ((tsum_le_tsum fun a => eNorm_tsum_le_tsum_eNorm.trans
      (tsum_le_tsum (hZ a))).trans_lt hE).ne,
      fun a => Summable.of_eNorm ((tsum_le_tsum (hZ a)).trans_lt (hinner a)).ne⟩
  obtain ⟨hx, hxi⟩ := hs X hX
  obtain ⟨hy, hyi⟩ := hs Y hY
  rw [← hx.tsum_sub hy]
  exact tsum_congr fun a => (hxi a).tsum_sub (hyi a) |>.symm

private theorem row_error (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b - row L F ω a b‖ₑ ≤ 4 * Auxiliary818.tailRow L p S ω a b := by
  classical
  by_cases h : cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site)
  · have hb : b ∈ S := h.2 (mem_cluster_self ω b)
    have h0 := Auxiliary818.cluster_window_eq S ω 0 h.1
    have hB := Auxiliary818.cluster_window_eq S ω b h.2
    by_cases ha : a ∈ cluster ω 0
    · have ha' : a ∈ S := h.1 ha
      simp [finiteRow, row, ha, ha', hb, h0, hB]
    · simp [finiteRow, row, ha, h0]
  · rw [Auxiliary818.tailRow, ite_eq_right h]
    calc
      _ ≤ ‖finiteRow L S F ω a b‖ₑ + ‖row L F ω a b‖ₑ := eNorm_sub_le
      _ ≤ 2 * Auxiliary818.env L p ω a b + 2 * Auxiliary818.env L p ω a b :=
        add_le_add (finiteRow_bound L p S hF ω a b) (row_bound L p hF ω a b)
      _ = _ := by rw [← add_mul]; norm_num

theorem lintegral_envelope_lt_top {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' a : Site, ∑' b : Site, 2 * Auxiliary818.env L p ω a b
      ∂percolationMeasure L β) < ⊤ := by
  simp_rw [ENNReal.tsum_mul_left]
  rw [lintegral_const_mul _ (Measurable.tsum fun a => Measurable.tsum fun b =>
    Auxiliary818.measurable_env L p a b)]
  exact ENNReal.mul_lt_top (by simp) (Auxiliary818.lintegral_env_lt_top hL p hβ)

private theorem flux_uniform {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    TendstoUniformlyOn (fun n => finiteFlux L (windowSites L n) F) (latticeFlux L F)
      atTop (Icc 0 (b : ℝ)) := by
  let E (ω : Config) := ∑' a : Site, ∑' c : Site, 2 * Auxiliary818.env L p ω a c
  let D (n : ℕ) (ω : Config) := ∑' a : Site, ∑' c : Site, Auxiliary818.tailRow L p (windowSites L n) ω a c
  have hme : Measurable E := Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_const.mul (Auxiliary818.measurable_env L p a c)
  have hDm (n : ℕ) : Measurable (D n) := Measurable.tsum fun a => Measurable.tsum fun c =>
    Auxiliary818.measurable_tailRow L p (windowSites L n) a c
  have hmono (n : ℕ) : Monotone (D n) := fun _ _ h => tsum_le_tsum fun a => tsum_le_tsum fun c =>
    Auxiliary818.tailRow_mono L p _ a c h
  have hfin (n : ℕ) : (∫⁻ ω, D n ω ∂percolationMeasure L b) < ⊤ := by
    refine (lintegral_mono (g := E) fun ω => tsum_le_tsum fun a => tsum_le_tsum fun c => ?_).trans_lt
      (lintegral_envelope_lt_top p hL hb)
    exact (Auxiliary818.tailRow_le L p _ ω a c).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hD : Tendsto (fun n => ∫⁻ ω, D n ω ∂percolationMeasure L b) atTop (𝓝 0) :=
    (Auxiliary818.tail_integral_tendsto hL p hb).comp (tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2 * n + L)
      (fun n => by dsimp; omega) tendsto_id)
  have hscaled : Tendsto (fun n => 4 * ∫⁻ ω, D n ω ∂percolationMeasure L b) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)) hD (Or.inr (by simp))
  have hd := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hscaled
  simp only [ENNReal.toReal_zero, Function.comp_def] at hd
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn t ht
  let μ := percolationMeasure L t.toNNReal
  let U (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L (windowSites L n) F ω a c
  let V (ω : Config) := ∑' a : Site, ∑' c : Site, row L F ω a c
  have hμ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hE : (∫⁻ ω, E ω ∂μ) < ⊤ :=
    lintegral_envelope_lt_top p hL ((ENNReal.coe_le_coe.2 hμ).trans_lt hb)
  have hU : Integrable U μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_finiteRow L _ F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (finiteRow_bound L p _ hF ω)).trans_lt hE⟩
  have hV : Integrable V μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_row L F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (row_bound L p hF ω)).trans_lt hE⟩
  have hcompare : ‖∫ ω, (U ω - V ω) ∂μ‖ₑ ≤ 4 * ∫⁻ ω, D n ω ∂percolationMeasure L b := by
    rw [← lintegral_const_mul _ (hDm n)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae (g := fun ω => 4 * D n ω) ?_).trans ?_)
    · filter_upwards [ae_lt_top hme hE.ne] with ω hf
      dsimp only [U, V]
      rw [sum_sub_of_bound (finiteRow_bound L p _ hF ω) (row_bound L p hF ω) hf]
      simp_rw [D, ← ENNReal.tsum_mul_left]
      exact sum_bound (row_error L p _ hF ω)
    · exact monotone_percolation_integral hμ (measurable_const.mul (hDm n))
        (fun _ _ h => mul_le_mul_right (hmono n h) 4)
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ ω, U ω ∂μ) - ∫ ω, V ω ∂μ‖ < ε
  rw [← integral_sub hU hV]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp : (4 : ℝ≥0∞) ≠ ⊤) (hfin n).ne) hcompare
  exact (show ‖∫ ω, (U ω - V ω) ∂μ‖ ≤ _ by simpa using hr).trans_lt hn

private theorem score_limit {L : ℕ} (p : ℕ) (hp : 1 ≤ p) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hmom : volumeMoment L β p < ⊤)
    (hwindow : ∀ n ω x, Localized n ω x → cluster (window (windowSites L n) ω) x = cluster ω x)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    Tendsto (fun n => finiteScore L (windowSites L n) F β) atTop (𝓝 (latticeScore L F β)) := by
  classical
  have h0 (A : Set Site) (hA : ¬A.Finite) : F A = 0 := by
    have htop : A.encard = ⊤ := Set.encard_eq_top_iff.mpr hA
    exact norm_le_zero_iff.mp (by simpa [size, htop, zero_pow (by omega : p ≠ 0)] using hF A)
  have hme : Measurable fun ω => F (cluster ω 0) := by
    have h := Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if B.Finite then F A else 0) (fun A B hA => by simp [h0 A hA])
      (fun A B hB => by simp [hB]) 0 0
    convert h using 1
    funext ω
    split_ifs with hf
    · rfl
    · exact h0 _ hf
  have hs : Integrable (fun ω => (size (cluster ω 0) ^ p).toReal) (percolationMeasure L β) :=
    integrable_toReal_of_lintegral_ne_top ((measurable_size 0).pow_const p).aemeasurable
      hmom.ne
  simp only [finiteScore, latticeScore, Real.toNNReal_coe]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hs ?_
  · exact Eventually.of_forall fun n => (hme.comp (window_measurable _)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    rw [ENNReal.toReal_pow]
    refine (hF _).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hω ?_) _)
    exact ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono (window_le _ ω) 0))
  · filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [Auxiliary818.eventually_subset_boxSites (hω 0)] with n hn
    rw [hwindow n ω 0 ⟨fun _ => by simp, fun y hy i => by
      simpa using (Auxiliary818.mem_boxSites n y).1 (hn hy) i⟩]

theorem lattice_hasDerivWithinAt
    (h_merger_generator_deriv : FiniteGenerator.{u})
    {L : ℕ} (p : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) {F : Set Site → ℝ}
    (hbox : ∀ (m R : ℕ) (x : Site) (ω : Config), (∀ i, |x i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) ω) x =
          cluster ω x)
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    (hmom : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → volumeMoment L β p < ⊤)
    {β b : ℝ≥0} (hβb : β < b) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (latticeScore L F) (latticeFlux L F β) (Ici 0) β := by
  have hwindow : ∀ n ω x, Localized n ω x →
      cluster (window (windowSites L n) ω) x = cluster ω x :=
    fun n ω x hx => window_localized hbox ω x hx
  have h0 (n : ℕ) : (0 : Site) ∈ windowSites L n :=
    Auxiliary818.zero_boxSites (2 * n + L)
  refine Auxiliary818.hasDerivWithinAt_of_flux_limit (latticeScore L F) (latticeFlux L F)
    (fun n => finiteScore L (windowSites L n) F) (fun n => finiteFlux L (windowSites L n) F)
    (β := (β : ℝ)) (b := (b : ℝ)) β.coe_nonneg (by exact_mod_cast hβb)
    (fun n => finiteFlux_continuous L _ (h0 n) F)
    (fun n t ht => finite_derivative_within h_merger_generator_deriv L _ (h0 n) F ht)
    (flux_uniform p hL hb hF) ?_ ?_
  · intro t ht
    have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
    have htβ := (ENNReal.coe_le_coe.2 htb).trans_lt hb
    have h := score_limit p hp htβ (hmom t.toNNReal htβ) hwindow hF
    rwa [Real.coe_toNNReal t ht.1] at h
  · intro t
    unfold latticeFlux
    congr 2
    rcases le_total t 0 with h | h
    · simp [max_eq_right h, Real.toNNReal_of_nonpos h]
    · simp [max_eq_left h]

private theorem tsum_outside (ω : Config) (r : Site → ℝ) (h : Set Site → ℝ)
    (hs : Summable (fun b : {b : Site // b ∉ cluster ω 0} => r b * h (cluster ω b))) :
    Summable (fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0} =>
        (∑' c : (B : Set Site), r c) * h B) ∧
    ∑' b : {b : Site // b ∉ cluster ω 0}, r b * h (cluster ω b) =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (∑' c : (B : Set Site), r c) * h B := by
  have hB (p : Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, B.1) :
      cluster ω (p.2 : Site) = p.1.1 := by
    rcases p.1.2.1 with ⟨u, hu⟩
    exact (cluster_eq_of_mem (hu.symm ▸ p.2.2)).trans hu
  have hs' : Summable (fun p : (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, B.1) =>
      r p.2 * h p.1.1) := by
    refine ((Auxiliary818.clusterOutsideEquiv ω 0).summable_iff.mpr hs).congr fun p => ?_
    change r (p.2 : Site) * h (cluster ω (p.2 : Site)) = _
    rw [hB p]
  have hfib : ∀ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      ∑' c : (B : Set Site), r c * h B.1 = (∑' c : (B : Set Site), r c) * h B.1 :=
    fun B => tsum_mul_right
  refine ⟨hs'.sigma.congr fun B => hfib B, ?_⟩
  calc _ = ∑' p : (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, B.1),
        r p.2 * h p.1.1 := by
        rw [← (Auxiliary818.clusterOutsideEquiv ω 0).tsum_eq]
        refine tsum_congr fun p => ?_
        change r (p.2 : Site) * h (cluster ω (p.2 : Site)) = _
        rw [hB p]
    _ = _ := by rw [hs'.tsum_sigma]; exact tsum_congr fun B => hfib B

private theorem mergeRate_toReal (L : ℕ) {A B : Set Site} (hA : A.Finite) (hB : B.Finite) :
    (mergeRate L A B).toReal = ∑' a : A, ∑' b : B, interaction L ((b : Site) - a) := by
  classical
  have := hB.fintype
  have := hA.fintype
  unfold mergeRate
  have h1 : ∀ a : A, ∑' b : B, ENNReal.ofReal (interaction L ((b : Site) - a)) ≠ ⊤ := fun a => by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_toReal_eq (fun a => h1 a)]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun b => ENNReal.toReal_ofReal (Bridge.interaction_nonneg L _)

theorem flux_row_eq (L p : ℕ) {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    (ω : Config) (hfin : ∀ x : Site, (cluster ω x).Finite)
    (hE : (∑' a : Site, ∑' b : Site, (2 * Auxiliary818.env L p ω a b)) ≠ ⊤) :
    Summable (fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0} =>
      (mergeRate L (cluster ω 0) B).toReal * (F (cluster ω 0 ∪ B) - F (cluster ω 0))) ∧
    (∑' a : Site, ∑' b : Site, row L F ω a b) =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (mergeRate L (cluster ω 0) B).toReal * (F (cluster ω 0 ∪ B) - F (cluster ω 0)) := by
  classical
  set A := cluster ω 0 with hA
  have hAfin : A.Finite := hfin 0
  let gB (B : Set Site) : ℝ := F (A ∪ B) - F A
  have hrowsum (a : Site) : Summable (fun b => row L F ω a b) := by
    refine Summable.of_eNorm ?_
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun b => row_bound L p hF ω a b)
    exact ne_top_of_le_ne_top hE (le_tsum (fun a => ∑' b, (2 * Auxiliary818.env L p ω a b)) a)
  have hrowa (a : Site) : ∑' b, row L F ω a b =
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
  have hout (a : Site) (ha : a ∈ A) := tsum_outside ω (fun c => interaction L (c - a)) gB
    (by simpa only [← hA] using hsum_a a ha)
  have hfinA := hAfin.fintype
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

abbrev Others (ω : Config) (A : Set Site) := {B : Set Site // B ∈ clusters ω ∧ B ≠ A}

@[expose] noncomputable def pairSum (H : Set Site → Set Site → ℂ) (ω : Config) (x : Site) : ℂ :=
  ∑' B : Others ω (cluster ω x), H (cluster ω x) B
theorem measurable_pairSum (H : Set Site → Set Site → ℂ)
    (hA : ∀ A B, ¬ A.Finite → H A B = 0) (hB : ∀ A B, ¬ B.Finite → H A B = 0)
    (x : Site) : Measurable (fun ω => pairSum H ω x) := by
  classical
  let f (A B : Finset Site) (ω : Config) :=
    ({η | cluster η x = (A : Set Site) ∧ (B : Set Site) ∈ clusters η ∧ B ≠ A} : Set Config).indicator
      (fun _ => H (A : Set Site) (B : Set Site)) ω
  have hm (A B : Finset Site) : Measurable (f A B) := measurable_const.indicator (by
    have h : {η : Config | (B : Set Site) ∈ clusters η} = ⋃ y : Site, {η | cluster η y = B} := by
      ext η; simp [clusters]
    exact (measurableSet_cluster_eq x A).inter ((h.symm ▸
      MeasurableSet.iUnion fun y => measurableSet_cluster_eq y B).inter (MeasurableSet.const _)))
  suffices he : (fun ω => pairSum H ω x) = (fun ω => ∑' A, ∑' B, f A B ω) by
    rw [he]; exact Measurable.tsum fun A => Measurable.tsum fun B => hm A B
  funext ω
  by_cases hf : (cluster ω x).Finite
  · rw [tsum_eq_single hf.toFinset]
    · let S : Set (Set Site) := {B | B ∈ clusters ω ∧ B ≠ cluster ω x}
      change (∑' B : S, H (cluster ω x) (B : Set Site)) = _
      rw [tsum_subtype S]
      rw [← tsum_subtype_eq_of_support_subset (s := {B : Set Site | B.Finite})]
      · refine (Auxiliary45.finsetFiniteEquiv.tsum_eq
          (fun B => S.indicator (H (cluster ω x)) B.1)).symm.trans (tsum_congr fun B => ?_)
        change S.indicator (H (cluster ω x)) (B : Set Site) = f hf.toFinset B ω
        have he : (B : Set Site) = cluster ω x ↔ B = hf.toFinset :=
          ⟨fun h => Finset.coe_inj.mp (h.trans hf.coe_toFinset.symm), fun h => h ▸ hf.coe_toFinset⟩
        simp only [S, f, Set.indicator_apply, hf.coe_toFinset, Set.mem_ofPred_eq, true_and, ne_eq, he]
      · intro B h
        by_contra hn
        exact h (by simp [Set.indicator_apply, hB _ _ hn])
    · intro A h
      have hne : cluster ω x ≠ (A : Set Site) := fun he =>
        h (Finset.coe_inj.mp (he.symm.trans hf.coe_toFinset.symm))
      simp [f, Set.indicator_apply, hne]
  · simp [pairSum, hA _ _ hf, f, Set.indicator_apply, fun A : Finset Site =>
      show cluster ω x ≠ (A : Set Site) from fun h => hf (h.symm ▸ A.finite_toSet)]
theorem pairSum_shift (H : Set Site → Set Site → ℂ) (ω : Config) (x z : Site) (c : ℂ)
    (h : ∀ A B, H ((· + z) '' A) ((· + z) '' B) = c * H A B) :
    pairSum H (shiftConfig z ω) (x + z) = c * pairSum H ω x := by
  let e := (Equiv.addRight z).setCongr
  have he (A : Set Site) : e A ∈ clusters (shiftConfig z ω) ↔ A ∈ clusters ω := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y - z, e.injective ?_⟩
      change (· + z) '' cluster ω (y - z) = e A
      simpa only [← cluster_shiftConfig, sub_add_cancel] using hy
    · rintro ⟨y, rfl⟩
      exact ⟨y + z, cluster_shiftConfig z ω y⟩
  unfold pairSum
  rw [cluster_shiftConfig]
  let E := e.subtypeEquiv (p := fun B => B ∈ clusters ω ∧ B ≠ cluster ω x)
    (q := fun B => B ∈ clusters (shiftConfig z ω) ∧ B ≠ e (cluster ω x))
    (fun B => and_congr (he B).symm e.injective.ne_iff.symm)
  change (∑' B : Others (shiftConfig z ω) (e (cluster ω x)), H (e (cluster ω x)) B) = _
  rw [← E.tsum_eq (fun B => H (e (cluster ω x)) B), ← tsum_mul_left]
  exact tsum_congr fun B => h _ _
theorem volumeMoment_lt_top_of_ui {L : ℕ} {b : ℝ≥0} (k : ℕ)
    (h : Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) :
    volumeMoment L b k < ⊤ := by
  obtain ⟨M, hm⟩ := (h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  let f (ω : Bond → Bool) := ((cluster ω 0).encard : ℝ≥0∞) ^ k
  let A : Set (Bond → Bool) := {ω | (M : ℝ≥0∞) ≤ f ω}
  have hf : Measurable f := Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0) |>.pow_const k
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  have ht : (∫⁻ ω in A, f ω ∂percolationMeasure L b) < ⊤ :=
    (le_iSup_of_le b (le_iSup (fun _ : b ≤ b => ∫⁻ ω in A, f ω ∂percolationMeasure L b)
      le_rfl)).trans_lt (hm.trans (by simp))
  have hb : (∫⁻ ω in Aᶜ, f ω ∂percolationMeasure L b) < ⊤ := by
    have ha : f ≤ᵐ[(percolationMeasure L b).restrict Aᶜ] fun _ => (M : ℝ≥0∞) :=
      (ae_restrict_mem hA.compl).mono fun _ hx => le_of_lt (lt_of_not_ge hx)
    refine (lintegral_mono_ae ha).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  change (∫⁻ ω, f ω ∂percolationMeasure L b) < ⊤
  rw [← lintegral_add_compl _ hA]
  exact ENNReal.add_lt_top.2 ⟨ht, hb⟩

theorem size_pos {A : Set Site} (hA : A.Finite) (ha : A.Nonempty) :
    0 < (size A).toReal := by
  rw [size, hA.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  exact_mod_cast (hA.toFinset_nonempty.mpr ha).card_pos

end Z6.Auxiliary852.MarkedTransform
