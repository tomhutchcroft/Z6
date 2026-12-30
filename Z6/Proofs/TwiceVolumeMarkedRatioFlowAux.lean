module
public import Z6.Proofs.MomentGenerator
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.RootedLaw
import Z6.Evolution.MarkedAttachmentMeansAux
@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary833.Box
open Auxiliary818 (window window_le window_measurable boxSites mem_boxSites cluster_window_eq)
open Auxiliary2965 (Site Config size rate restrictedRate finiteWeight measurable_size
  measurable_mem size_shift rate_row reroot_rows)

def liftBond {V : Type*} {S : Finset Site} (ρ : V ≃ S) (e : Auxiliary27.Bond V) : Bond :=
  ⟨e.1.map (fun v => (ρ v : Site)), (Sym2.isDiag_map (Subtype.val_injective.comp ρ.injective)).not.mpr e.2⟩
theorem liftBond_injective {V : Type*} {S : Finset Site} (ρ : V ≃ S) :
    Function.Injective (liftBond ρ) := by
  intro e f h
  exact Subtype.ext (Sym2.map.injective (Subtype.val_injective.comp ρ.injective)
    (congrArg Subtype.val h))
theorem cluster_window_image {V : Type*} {S : Finset Site} (ρ : V ≃ S)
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
theorem monotone_percolation_integral {L : ℕ} {β b : ℝ≥0} (hβb : β ≤ b)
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
noncomputable def rootScore {V : Type*} (F : Finset V → ℝ) (o : V) (π : Finset (Finset V)) : ℝ :=
  ∑ A ∈ π, if o ∈ A then F A else 0
theorem rootScore_blocks {V : Type*} [Fintype V] (F : Finset V → ℝ) (o : V) (π : Setoid V) :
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
noncomputable def cross {V : Type*} [Fintype V] (F : Finset V → ℝ) (o : V) (π : Setoid V)
    (J : Sym2 V → ℝ) (a b : V) : ℝ :=
  if π o a ∧ ¬ π o b then J s(a, b) * 
    (F (Auxiliary27.classFinset π o ∪ Auxiliary27.classFinset π b) - F (Auxiliary27.classFinset π o)) else 0
theorem rootScore_increment {V : Type*} [Fintype V] (F : Finset V → ℝ) (o : V) (π : Setoid V)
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
theorem finite_opening_sum {V : Type*} [Fintype V] [LinearOrder V]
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
theorem finite_integral {V : Type*} [Fintype V] [DecidableEq V]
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
noncomputable def gain (F : Set Site → ℝ) (A B : Set Site) : ℝ :=
  open Classical in if A.Finite ∧ B.Finite then F (A ∪ B) - F A else 0
noncomputable def row (L : ℕ) (F : Set Site → ℝ) (ω : Config) (a b : Site) : ℝ :=
  open Classical in
  if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 then
    interaction L (b - a) * gain F (cluster ω 0) (cluster ω b)
  else 0
noncomputable def finiteRow (L : ℕ) (S : Finset Site)
    (F : Set Site → ℝ) (ω : Config) (a b : Site) : ℝ :=
  open Classical in if a ∈ S ∧ b ∈ S then row L F (window S ω) a b else 0
noncomputable def finiteScore (L : ℕ) (S : Finset Site) (F : Set Site → ℝ)
    (t : ℝ) : ℝ :=
  ∫ ω, F (cluster (window S ω) 0) ∂percolationMeasure L t.toNNReal
noncomputable def finiteFlux (L : ℕ) (S : Finset Site) (F : Set Site → ℝ)
    (t : ℝ) : ℝ :=
  ∫ ω, ∑' a : Site, ∑' b : Site, finiteRow L S F ω a b ∂percolationMeasure L t.toNNReal
noncomputable def latticeScore (L : ℕ) (F : Set Site → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, F (cluster ω 0) ∂percolationMeasure L t.toNNReal
noncomputable def latticeFlux (L : ℕ) (F : Set Site → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, ∑' a : Site, ∑' b : Site, row L F ω a b ∂percolationMeasure L t.toNNReal
theorem cluster_window_finset {V : Type*} [Fintype V] {S : Finset Site}
    (ρ : V ≃ S) (ω : Config) (x : V) :
    cluster (window S ω) (ρ x : Site) =
      (fun v => (ρ v : Site)) '' (Auxiliary27.classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) x :
        Set V) := by
  rw [cluster_window_image]
  congr 1
  ext y
  exact (Auxiliary27.mem_classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) x y).symm
theorem finiteRow_sum {V : Type*} [Fintype V] (L : ℕ) (S : Finset Site)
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
theorem finite_derivative_within
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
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
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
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
theorem finiteFlux_continuous (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S)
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
theorem measurable_finiteRow (L : ℕ) (S : Finset Site) (F : Set Site → ℝ) (a b : Site) :
    Measurable fun ω => finiteRow L S F ω a b := by
  classical
  by_cases h : a ∈ S ∧ b ∈ S
  · simpa only [finiteRow, ite_eq_left h, Function.comp_def] using
      (measurable_row L F a b).comp (window_measurable S)
  · simpa only [finiteRow, ite_eq_right h] using
      (measurable_const : Measurable fun _ : Config => (0 : ℝ))
noncomputable def envelope (L p : ℕ) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if a ∈ cluster ω 0 then rate L a b * (2 * (size (cluster ω 0) + size (cluster ω b)) ^ p)
  else 0
theorem envelope_eq (L p : ℕ) (ω : Config) (a b : Site) :
    envelope L p ω a b = 2 * Auxiliary818.env L p ω a b := by
  classical
  unfold envelope Auxiliary818.env
  split_ifs <;> first | ac_rfl | simp
theorem lintegral_envelope_lt_top {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' a : Site, ∑' b : Site, envelope L p ω a b ∂percolationMeasure L β) < ⊤ := by
  simp_rw [envelope_eq, ENNReal.tsum_mul_left, lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
  exact ENNReal.mul_lt_top (by simp) (Auxiliary818.lintegral_env_lt_top hL p hb)
theorem row_bound (L p : ℕ) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖row L F ω a b‖ₑ ≤ envelope L p ω a b := by
  classical
  unfold row envelope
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
    exact mul_le_mul_right hnorm _
  · exact (h' h.1).elim
  · simp
  · simp
theorem finiteRow_bound (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b‖ₑ ≤ envelope L p ω a b := by
  classical
  unfold finiteRow
  split_ifs
  · refine (row_bound L p hF _ a b).trans ?_
    rw [envelope_eq, envelope_eq]
    exact mul_le_mul_right (Auxiliary818.env_mono L p a b (window_le S ω)) _
  · simp
theorem sum_bound {Y : Site → Site → ℝ} {E : Site → Site → ℝ≥0∞}
    (hY : ∀ a b, ‖Y a b‖ₑ ≤ E a b) :
    ‖∑' a, ∑' b, Y a b‖ₑ ≤ ∑' a, ∑' b, E a b :=
  eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun a =>
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun b => hY a b))
theorem sum_sub_of_bound {X Y : Site → Site → ℝ} {E : Site → Site → ℝ≥0∞}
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
theorem row_error (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b - row L F ω a b‖ₑ ≤ 4 * Auxiliary818.tailRow L p S ω a b := by
  classical
  by_cases h : cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site)
  · have hb : b ∈ S := h.2 (mem_cluster_self ω b)
    by_cases ha : a ∈ cluster ω 0
    · have ha' : a ∈ S := h.1 ha
      simp [finiteRow, ha', hb, row, cluster_window_eq S ω 0 h.1, cluster_window_eq S ω b h.2]
    · simp [finiteRow, row, cluster_window_eq S ω 0 h.1, ha]
  · refine eNorm_sub_le.trans ((add_le_add (finiteRow_bound L p S hF ω a b)
      (row_bound L p hF ω a b)).trans_eq ?_)
    rw [Auxiliary818.tailRow, ite_eq_right h, envelope_eq, ← add_mul]
    norm_num
theorem flux_uniform {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    TendstoUniformlyOn (fun n => finiteFlux L (boxSites n) F)
      (latticeFlux L F) atTop (Icc 0 (b : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let E (ω : Config) := ∑' a : Site, ∑' c : Site, envelope L p ω a c
  let D (n : ℕ) (ω : Config) := ∑' a : Site, ∑' c : Site, Auxiliary818.tailRow L p (boxSites n) ω a c
  have hme : Measurable E := Measurable.tsum fun a => Measurable.tsum fun c =>
    by simp_rw [envelope_eq]; exact measurable_const.mul (Auxiliary818.measurable_env L p a c)
  have h4 := ((ENNReal.continuous_const_mul (by simp : (4 : ℝ≥0∞) ≠ ⊤)).tendsto 0).comp
    (Auxiliary818.tail_integral_tendsto hL p hb)
  simp only [mul_zero] at h4
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h4
  rw [ENNReal.toReal_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn t ht
  let μ := percolationMeasure L t.toNNReal
  let U (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L (boxSites n) F ω a c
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
  have hD : 4 * (∫⁻ ω, D n ω ∂percolationMeasure L b) < ⊤ :=
    ENNReal.mul_lt_top (by simp) ((lintegral_mono fun ω => tsum_le_tsum fun a =>
      tsum_le_tsum fun c => Auxiliary818.tailRow_le L p (boxSites n) ω a c).trans_lt
        (Auxiliary818.lintegral_env_lt_top hL p hb))
  have hcompare : ‖∫ ω, (U ω - V ω) ∂μ‖ₑ ≤ 4 * (∫⁻ ω, D n ω ∂percolationMeasure L b) := by
    rw [← lintegral_const_mul' _ _ (by simp : (4 : ℝ≥0∞) ≠ ⊤)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae (g := fun ω => 4 * D n ω) ?_).trans ?_)
    · filter_upwards [ae_lt_top hme hE.ne] with ω hf
      dsimp only [U, V]
      rw [sum_sub_of_bound (finiteRow_bound L p _ hF ω) (row_bound L p hF ω) hf]
      simp only [D, ← ENNReal.tsum_mul_left]
      exact sum_bound (row_error L p _ hF ω)
    · exact monotone_percolation_integral hμ (measurable_const.mul (Measurable.tsum fun a =>
        Measurable.tsum fun c => Auxiliary818.measurable_tailRow L p _ a c)) (fun _ _ h' =>
          mul_le_mul_right (tsum_le_tsum fun a => tsum_le_tsum fun c => Auxiliary818.tailRow_mono L p _ a c h') _)
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ ω, U ω ∂μ) - ∫ ω, V ω ∂μ‖ < ε
  rw [← integral_sub hU hV]
  exact (by simpa using ENNReal.toReal_mono hD.ne hcompare : _ ≤ _).trans_lt hn
theorem score_limit {L : ℕ} (p : ℕ) (hp : 1 ≤ p) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hwindow : ∀ ω : Config, (cluster ω 0).Finite → ∀ᶠ n in atTop,
      cluster (window (boxSites n) ω) 0 = cluster ω 0)
    (hvol : volumeMoment L β p < ⊤)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    Tendsto (fun n => finiteScore L (boxSites n) F β) atTop (𝓝 (latticeScore L F β)) := by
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
      hvol.ne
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
    filter_upwards [hwindow ω (hω 0)] with n hn
    rw [hn]
theorem finite_interaction_support (L : ℕ) (a : Site) :
    (Function.support (fun b : Site => interaction L (b - a))).Finite := by
  let S := Finset.Icc ((fun _ => -(L : ℤ)) : Site) (fun _ => (L : ℤ))
  refine (S.finite_toSet.image (· + a)).subset ?_
  intro b hb
  refine ⟨b - a, (mem_boxSites L (b - a)).2 ?_, sub_add_cancel _ _⟩
  by_contra! h
  rw [Function.mem_support, interaction, ite_eq_right
    (fun hd => by obtain ⟨i, hi⟩ := h; exact hi.not_ge (hd.2 i))] at hb
  exact hb rfl
noncomputable def edgeTerm {𝕜 : Type*} [RCLike 𝕜]
    (L : ℕ) (H : Set Site → Set Site → 𝕜) (ω : Config) (a b : Site) : 𝕜 :=
  open Classical in if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 then
    (interaction L (b - a) : 𝕜) * H (cluster ω 0) (cluster ω b) else 0
theorem collapse_edges {𝕜 : Type*} [RCLike 𝕜]
    (L : ℕ) (H : Set Site → Set Site → 𝕜) (ω : Config)
    (hfin : ∀ x, (cluster ω x).Finite) :
    let A := cluster ω 0
    let G := fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A} =>
      ((mergeRate L A B.1).toReal : 𝕜) * H A B.1
    Summable G ∧ (∑' a, ∑' b, edgeTerm L H ω a b) = ∑' B, G B := by
  classical
  dsimp only
  let A := cluster ω 0
  let B₀ := {B : Set Site // B ∈ clusters ω ∧ B ≠ A}
  let := (hfin 0).fintype
  let X (b : {b : Site // b ∉ A}) : 𝕜 :=
    ∑ a : A, (interaction L (b.1 - a.1) : 𝕜) * H A (cluster ω b.1)
  have hs (a : A) :
      Summable fun b : {b : Site // b ∉ A} =>
        (interaction L (b.1 - a.1) : 𝕜) * H A (cluster ω b.1) := by
    have hf := (finite_interaction_support L a.1).preimage
      (f := (Subtype.val : {b : Site // b ∉ A} → Site)) Subtype.val_injective.injOn
    refine summable_of_ne_finset_zero (s := hf.toFinset) fun b hb => ?_
    have hn : interaction L (b.1 - a.1) = 0 := by
      simpa only [Set.Finite.mem_toFinset, Set.mem_preimage, Function.notMem_support] using hb
    rw [hn, RCLike.ofReal_zero, zero_mul]
  have hX : Summable X := summable_sum fun a _ => hs a
  let e := Auxiliary818.clusterOutsideEquiv ω 0
  have hS := hX.comp_injective e.injective
  have hB (B : B₀) : B.1.Finite := by
    obtain ⟨x, hx⟩ := B.2.1
    rw [← hx]
    exact hfin x
  have he (B : B₀) :
      (∑' b : B.1, X (e ⟨B, b⟩)) = ((mergeRate L A B.1).toReal : 𝕜) * H A B.1 := by
    let := (hB B).fintype
    have hh (b : B.1) : cluster ω b.1 = B.1 := by
      obtain ⟨x, hx⟩ := B.2.1
      exact (cluster_eq_of_mem (hx.symm ▸ b.2)).trans hx
    have hr : (mergeRate L A B.1).toReal = ∑ a : A, ∑ b : B.1, interaction L (b.1 - a.1) := by
      unfold mergeRate
      simp only [tsum_fintype]
      rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.toReal_sum]
        · exact Finset.sum_congr rfl fun b _ => ENNReal.toReal_ofReal (Bridge.interaction_nonneg L _)
        · simp
      · simp
    rw [hr]
    change (∑' b : B.1, ∑ a : A, (interaction L (b.1 - a.1) : 𝕜) *
      H A (cluster ω b.1)) = _
    simp only [tsum_fintype, hh, RCLike.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_comm
  refine ⟨hS.sigma.congr he, ?_⟩
  calc
    (∑' a, ∑' b, edgeTerm L H ω a b) = ∑' b, X b := by
      change _ = ∑' b : {b : Site // b ∉ A}, ∑ a : A,
        (interaction L (b.1 - a.1) : 𝕜) * H A (cluster ω b.1)
      rw [Summable.tsum_finsetSum (fun a _ => hs a)]
      rw [← tsum_fintype (L := .unconditional A) (f := fun a : A => ∑' b : {b : Site // b ∉ A},
        (interaction L (b.1 - a.1) : 𝕜) * H A (cluster ω b.1))]
      rw [tsum_subtype A (fun a => ∑' b : {b : Site // b ∉ A},
        (interaction L (b.1 - a) : 𝕜) * H A (cluster ω b.1))]
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ A
      · rw [Set.indicator_of_mem ha]
        change _ = ∑' b : ↥(Aᶜ), (interaction L (b.1 - a) : 𝕜) * H A (cluster ω b.1)
        rw [tsum_subtype Aᶜ (fun b => (interaction L (b - a) : 𝕜) * H A (cluster ω b))]
        exact tsum_congr fun b => by
          by_cases hb : b ∈ A
          · rw [Set.indicator_of_notMem (show b ∉ Aᶜ from not_not_intro hb)]
            simp [edgeTerm, ← show A = cluster ω 0 from rfl, hb]
          · rw [Set.indicator_of_mem (show b ∈ Aᶜ from hb)]
            simp [edgeTerm, ← show A = cluster ω 0 from rfl, ha, hb]
      · simp [edgeTerm, ← show A = cluster ω 0 from rfl, ha]
    _ = ∑' p : Σ B : B₀, B.1, X (e p) := (e.tsum_eq X).symm
    _ = ∑' B : B₀, ∑' b : B.1, X (e ⟨B, b⟩) :=
      hS.tsum_sigma' fun B => by let := (hB B).fintype; exact Summable.of_finite
    _ = _ := tsum_congr he
noncomputable def clusterRow {𝕜 : Type*} [RCLike 𝕜]
    (L : ℕ) (H : Set Site → Set Site → 𝕜) (ω : Config) : 𝕜 :=
  ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((mergeRate L (cluster ω 0) B.1).toReal : 𝕜) * H (cluster ω 0) B.1
theorem integrable_clusterRow {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (H : Set Site → Set Site → 𝕜) (p : ℕ) (hH : ∀ A B, ‖H A B‖ₑ ≤ 2 * (size A + size B) ^ p) :
    Integrable (clusterRow L H) (percolationMeasure L β) := by
  classical
  let V (A B : Set Site) := if A.Finite ∧ B.Finite then H A B else 0
  have hm (a b : Site) : Measurable fun ω => edgeTerm L V ω a b :=
    (measurable_const.mul (Auxiliary45.measurable_pair_of_zero_infinite V
      (fun _ _ h => by simp [V, h]) (fun _ _ h => by simp [V, h]) 0 b)).ite
        ((measurable_mem 0 a).inter (measurable_mem 0 b).compl) measurable_const
  have hbound (ω : Config) (a b : Site) : ‖edgeTerm L V ω a b‖ₑ ≤ envelope L p ω a b := by
    rw [edgeTerm]
    split_ifs with h
    · have hV : ‖V (cluster ω 0) (cluster ω b)‖ₑ ≤
          2 * (size (cluster ω 0) + size (cluster ω b)) ^ p := by
        unfold V
        split_ifs <;> first | exact hH _ _ | simp
      have hj := Bridge.interaction_nonneg L (b - a)
      rw [eNorm_mul, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg hj,
        envelope, ite_eq_left h.1]
      exact mul_le_mul_right hV _
    · simp
  have hi : Integrable (fun ω => ∑' a : Site, ∑' b : Site, edgeTerm L V ω a b)
      (percolationMeasure L β) :=
    ⟨(Measurable.tsum fun a => Measurable.tsum (hm a)).aestronglyMeasurable,
      (lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun a =>
        eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum (hbound ω a)))).trans_lt
        (lintegral_envelope_lt_top p hL hβ)⟩
  apply hi.congr
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  rw [(collapse_edges L V ω hfin).2]
  refine tsum_congr fun B => ?_
  obtain ⟨x, hx⟩ := B.2.1
  simp [V, hfin 0, ← hx, hfin x]
/-- The lattice flux is the average of the cluster row of the gain. -/
theorem latticeFlux_eq_clusterRow {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℝ) :
    latticeFlux L F β =
      ∫ ω, clusterRow L (gain F) ω ∂percolationMeasure L β := by
  rw [latticeFlux, Real.toNNReal_coe]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  have he (a b : Site) : row L F ω a b = edgeTerm L (gain F) ω a b := by
    simp only [row, edgeTerm, RCLike.ofReal_real_eq_id, id_eq]
  simp_rw [he]
  exact (collapse_edges L (gain F) ω hfin).2

theorem mark_norm_le (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖fourierMark θ A‖ ≤ 1 := by
  by_cases hA : A.Finite
  · exact Auxiliary2966.norm_fourierMark_le_one θ A hA
  · simp [fourierMark, Set.encard_eq_top_iff.mpr hA]

/-- The raw (unnormalized) mark `a * X_k`. -/
noncomputable def rawMark (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℂ :=
  (size A).toReal * fourierMark θ A

/-- The numerator score `a * |a X_k|^2`. -/
noncomputable def phiScore (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℝ :=
  (size A).toReal * ‖rawMark θ A‖ ^ 2

theorem rawMark_norm_le (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖rawMark θ A‖ ≤ (size A).toReal := by
  rw [rawMark, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (mark_norm_le θ A)

theorem phiScore_bound (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖phiScore θ A‖ ≤ (size A).toReal ^ 3 := by
  rw [phiScore, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
  calc (size A).toReal * ‖rawMark θ A‖ ^ 2 ≤ (size A).toReal * (size A).toReal ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (rawMark_norm_le θ A) _)
          ENNReal.toReal_nonneg
    _ = _ := by ring

theorem rawMark_union (θ : UnitAddTorus (Fin 6)) {A B : Set Site}
    (hA : A.Finite) (hB : B.Finite) (hAB : Disjoint A B) :
    rawMark θ (A ∪ B) = rawMark θ A + rawMark θ B := by
  classical
  simp only [rawMark, ← Complex.real_smul, Auxiliary2966.mass_smul_fourierMark θ _ (hA.union hB),
    Auxiliary2966.mass_smul_fourierMark θ _ hA, Auxiliary2966.mass_smul_fourierMark θ _ hB]
  let f (x : Site) := mFourier x θ
  have hSum (C : Set Site) (hC : C.Finite) :
      (∑' x : C, f x) = ∑ x ∈ hC.toFinset, f x := by
    let := hC.fintype
    rw [tsum_fintype]
    exact (hC.subtypeEquivToFinset.sum_comp (fun x => f x)).trans
      (Finset.sum_coe_sort hC.toFinset f)
  change (∑' x : ↥(A ∪ B), f x) = (∑' x : A, f x) + ∑' x : B, f x
  rw [hSum (A ∪ B) (hA.union hB), hSum A hA, hSum B hB,
    hA.toFinset_union hB (hA.union hB), Finset.sum_union]
  exact Set.Finite.disjoint_toFinset.mpr hAB

theorem size_union_toReal {A B : Set Site} (hA : A.Finite) (hB : B.Finite)
    (hAB : Disjoint A B) :
    (size (A ∪ B)).toReal = (size A).toReal + (size B).toReal := by
  unfold size
  rw [Set.encard_union_eq hAB, hA.encard_eq_coe_toFinset_card, hB.encard_eq_coe_toFinset_card]
  push_cast
  rw [← Nat.cast_add, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  exact Nat.cast_add _ _

/-- Gain of the numerator score in a merger of two disjoint finite clusters. -/
theorem gain_phiScore (θ : UnitAddTorus (Fin 6)) {A B : Set Site}
    (hA : A.Finite) (hB : B.Finite) (hAB : Disjoint A B) :
    gain (phiScore θ) A B =
      (size B).toReal * ‖rawMark θ A‖ ^ 2 +
        ((size A).toReal + (size B).toReal) *
          (‖rawMark θ B‖ ^ 2 + 2 * (conj (rawMark θ A) * rawMark θ B).re) := by
  classical
  rw [gain, ite_eq_left ⟨hA, hB⟩, phiScore, phiScore, rawMark_union θ hA hB hAB,
    size_union_toReal hA hB hAB]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Transfer of the cubic marked numerator to the lattice. -/
theorem phiScore_hasDerivWithinAt
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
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
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    {L : ℕ} (hL : 1 ≤ L)

    (hbox : ∀ n R : ℕ, ∀ ω : Config, R + L ≤ n →
      (∀ y ∈ cluster ω 0, ∀ i, |y i| ≤ (R : ℤ)) → cluster (window (boxSites n) ω) 0 = cluster ω 0)
    {β b : ℝ≥0} (hβb : β < b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hui : Tendsto (fun M : ℕ => ⨆ (t : ℝ≥0) (_ : t ≤ b),
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ size (cluster ω 0) ^ 3},
        size (cluster ω 0) ^ 3 ∂percolationMeasure L t) atTop (𝓝 0))
    (θ : UnitAddTorus (Fin 6)) :
    HasDerivWithinAt (latticeScore L (phiScore θ)) (latticeFlux L (phiScore θ) β) (Ici 0) β := by
  have hw (ω : Config) (h : (cluster ω 0).Finite) :
      ∀ᶠ n in atTop, cluster (window (boxSites n) ω) 0 = cluster ω 0 := by
    obtain ⟨R, hR⟩ := (Auxiliary818.eventually_subset_boxSites h).exists
    filter_upwards [eventually_ge_atTop (R + L)] with n hn
    exact hbox n R ω hn fun y hy => (mem_boxSites _ _).mp (hR hy)
  refine Auxiliary818.hasDerivWithinAt_of_flux_limit _ _ (fun n => finiteScore L (boxSites n) (phiScore θ))
    (fun n => finiteFlux L (boxSites n) (phiScore θ)) (b := (b : ℝ))
    β.coe_nonneg (by exact_mod_cast hβb) (fun n => finiteFlux_continuous L _ (Auxiliary818.zero_boxSites n) _)
    (fun n _ ht => finite_derivative_within h_merger_generator_deriv L _ (Auxiliary818.zero_boxSites n) _ ht)
    (flux_uniform 3 hL hb (phiScore_bound θ)) ?_ ?_
  · intro t ht
    have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
    have hv : volumeMoment L t.toNNReal 3 < ⊤ := by
      obtain ⟨M, hM⟩ := (hui.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))).exists
      let f (ω : Config) := size (cluster ω 0) ^ 3
      let S := {ω | (M : ℝ≥0∞) ≤ f ω}
      have hS : MeasurableSet S := measurableSet_le measurable_const ((measurable_size 0).pow_const 3)
      refine (lintegral_mono (g := fun ω => (M : ℝ≥0∞) + S.indicator f ω) ?_).trans_lt ?_
      · intro ω
        by_cases h : ω ∈ S
        · beta_reduce; rw [Set.indicator_of_mem h]; exact le_add_left le_rfl
        · exact (lt_of_not_ge h).le.trans le_self_add
      · rw [lintegral_add_left measurable_const, lintegral_indicator hS, lintegral_const]
        exact ENNReal.add_lt_top.mpr ⟨by simp, (le_iSup₂_of_le t.toNNReal htb le_rfl).trans_lt hM⟩
    have hs := score_limit 3 (by decide) ((ENNReal.coe_le_coe.mpr htb).trans_lt hb) hw hv (phiScore_bound θ)
    rwa [Real.coe_toNNReal t ht.1] at hs
  · intro t
    unfold latticeFlux
    rcases le_total t 0 with h | h
    · simp [max_eq_right h, Real.toNNReal_of_nonpos h]
    · simp [max_eq_left h]

/-- `Φ = χ⁻¹ ζ⁻² 𝔼 [a³ |X|²]`, in terms of the lattice score. -/
theorem Phi_toReal_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    (volumeBiased L β fun A =>
        ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2)).toReal =
      latticeScore L (phiScore θ) β / (chiReal L β * zetaReal L β ^ 2) := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hF : ∀ A, 0 ≤ normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2 := fun A =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← Auxiliary49.volumeBiasedReal_eq_toReal hβ _ hF, volumeBiasedReal, latticeScore,
    Real.toNNReal_coe]
  have hc : ∀ ω : Config, (size (cluster ω 0)).toReal *
      (normalizedVolume L β (cluster ω 0) ^ 2 * ‖fourierMark θ (cluster ω 0)‖ ^ 2) =
      phiScore θ (cluster ω 0) / zetaReal L β ^ 2 := by
    intro ω
    simp only [phiScore, rawMark, normalizedVolume, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    field_simp
  simp_rw [hc]
  rw [integral_div, div_div, mul_comm (zetaReal L β ^ 2)]
end Auxiliary833.Box
end Z6
