module

public import Z6.Proofs.MomentGenerator
import all Z6.Proofs.MomentGeneratorAux
import all Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Foundations.RootedLaw

/-!
# Box-to-lattice derivative for marked cluster scores
eq:three-point-flow
-/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary834.ThreeMark
open Auxiliary2965 (Site Config size rate restrictedRate finiteWeight measurable_size measurable_mem)
open Auxiliary818 (window window_measurable window_le boxSites zero_boxSites cluster_window_eq
  eventually_subset_boxSites env env_mono measurable_env lintegral_env_lt_top tailRow
  tail_integral_tendsto tailRow_le tailRow_mono measurable_tailRow clusterOutsideEquiv)
open Auxiliary818 (liftBond liftBond_injective cluster_window_image monotone_percolation_integral)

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

theorem row_bound (L p : ℕ) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖row L F ω a b‖ₑ ≤ 2 * env L p ω a b := by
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
    rw [mul_left_comm]
    exact mul_le_mul_right hnorm _
  · exact (h' h.1).elim
  · simp
  · simp

theorem finiteRow_bound (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b‖ₑ ≤ 2 * env L p ω a b := by
  classical
  unfold finiteRow
  split_ifs
  · exact (row_bound L p hF _ a b).trans (mul_le_mul_right (env_mono L p a b (window_le S ω)) _)
  · simp

theorem row_error (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b - row L F ω a b‖ₑ ≤ 4 * tailRow L p S ω a b := by
  classical
  by_cases h : cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site)
  · have hb : b ∈ S := h.2 (mem_cluster_self ω b)
    by_cases ha : a ∈ cluster ω 0
    · have ha' : a ∈ S := h.1 ha
      simp [finiteRow, row, ha', hb, cluster_window_eq _ _ _ h.1, cluster_window_eq _ _ _ h.2]
    · simp [finiteRow, row, ha, cluster_window_eq _ _ _ h.1]
  · rw [tailRow, ite_eq_right h, show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul]
    exact eNorm_sub_le.trans (add_le_add (finiteRow_bound L p _ hF _ _ _) (row_bound L p hF _ _ _))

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

theorem flux_uniform {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    TendstoUniformlyOn (fun n => finiteFlux L (boxSites n) F)
      (latticeFlux L F) atTop (Icc 0 (b : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let E (ω : Config) := ∑' a : Site, ∑' c : Site, 2 * env L p ω a c
  let D (n : ℕ) (ω : Config) := ∑' a : Site, ∑' c : Site, 4 * tailRow L p (boxSites n) ω a c
  have hme : Measurable E := Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_const.mul (measurable_env L p a c)
  have hlim : Tendsto (fun n => ∫⁻ ω, D n ω ∂percolationMeasure L b) atTop (𝓝 0) := by
    simp_rw [D, ENNReal.tsum_mul_left, lintegral_const_mul' _ _ (by simp : (4 : ℝ≥0∞) ≠ ⊤)]
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul
      (by simp : (4 : ℝ≥0∞) ≠ ⊤)).continuousAt.tendsto.comp (tail_integral_tendsto hL p hb)
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  rw [ENNReal.toReal_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with n hn hD t ht
  let μ := percolationMeasure L t.toNNReal
  let U (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L (boxSites n) F ω a c
  let V (ω : Config) := ∑' a : Site, ∑' c : Site, row L F ω a c
  have hμ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hE : (∫⁻ ω, E ω ∂μ) < ⊤ := by
    simp_rw [E, ENNReal.tsum_mul_left, lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
    exact ENNReal.mul_lt_top (by simp) (lintegral_env_lt_top hL p ((ENNReal.coe_le_coe.2 hμ).trans_lt hb))
  have hU : Integrable U μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_finiteRow L _ F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (finiteRow_bound L p _ hF ω)).trans_lt hE⟩
  have hV : Integrable V μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_row L F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (row_bound L p hF ω)).trans_lt hE⟩
  have hcompare : ‖∫ ω, (U ω - V ω) ∂μ‖ₑ ≤ ∫⁻ ω, D n ω ∂percolationMeasure L b := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae (g := D n) ?_).trans ?_)
    · filter_upwards [ae_lt_top hme hE.ne] with ω hf
      dsimp only [U, V]
      rw [sum_sub_of_bound (finiteRow_bound L p _ hF ω) (row_bound L p hF ω) hf]
      exact sum_bound (row_error L p (boxSites n) hF ω)
    · exact monotone_percolation_integral hμ (Measurable.tsum fun a => Measurable.tsum fun c =>
        measurable_const.mul (measurable_tailRow L p (boxSites n) a c)) (fun _ _ h' => tsum_le_tsum fun a => tsum_le_tsum fun c =>
          mul_le_mul_right (tailRow_mono L p (boxSites n) a c h') _)
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ ω, U ω ∂μ) - ∫ ω, V ω ∂μ‖ < ε
  rw [← integral_sub hU hV]
  exact (by simpa using ENNReal.toReal_mono hD.ne hcompare : _ ≤ _).trans_lt hn

theorem score_limit {L : ℕ} (p : ℕ) (hp : 1 ≤ p) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hbox : ∀ ω : Config, (cluster ω 0).Finite →
      ∀ᶠ n in atTop, cluster (window (boxSites n) ω) 0 = cluster ω 0)
    (hm : volumeMoment L β p < ⊤)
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
      hm.ne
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
    filter_upwards [hbox ω (hω 0)] with n hn
    rw [hn]

theorem tsum_outside (ω : Config) (r : Site → ℝ) (h : Set Site → ℝ)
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
    refine ((clusterOutsideEquiv ω 0).summable_iff.mpr hs).congr fun p => ?_
    change r (p.2 : Site) * h (cluster ω (p.2 : Site)) = _
    rw [hB p]
  have hfib : ∀ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      ∑' c : (B : Set Site), r c * h B.1 = (∑' c : (B : Set Site), r c) * h B.1 :=
    fun B => tsum_mul_right
  refine ⟨hs'.sigma.congr fun B => hfib B, ?_⟩
  calc _ = ∑' p : (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, B.1),
        r p.2 * h p.1.1 := by
        rw [← (clusterOutsideEquiv ω 0).tsum_eq]
        refine tsum_congr fun p => ?_
        change r (p.2 : Site) * h (cluster ω (p.2 : Site)) = _
        rw [hB p]
    _ = _ := by
        rw [hs'.tsum_sigma]
        exact tsum_congr fun B => hfib B

theorem mergeRate_toReal (L : ℕ) {A B : Set Site} (hA : A.Finite) (hB : B.Finite) :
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
    (hE : (∑' a : Site, ∑' b : Site, 2 * env L p ω a b) ≠ ⊤) :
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
    exact ne_top_of_le_ne_top hE (le_tsum (fun a => ∑' b, 2 * env L p ω a b) a)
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

theorem score_hasDerivWithinAt_cluster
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
    {L : ℕ} (p : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) {F : Set Site → ℝ}
    (hbox : ∀ ω : Config, (cluster ω 0).Finite →
      ∀ᶠ n in atTop, cluster (window (boxSites n) ω) 0 = cluster ω 0)
    (hm : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → volumeMoment L b p < ⊤)
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (latticeScore L F)
      (∫ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (mergeRate L (cluster ω 0) B).toReal * (F (cluster ω 0 ∪ B) - F (cluster ω 0))
        ∂percolationMeasure L β) (Ici 0) (β : ℝ) := by
  obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hβb' : β < b := by exact_mod_cast hβb
  have h : HasDerivWithinAt (latticeScore L F) (latticeFlux L F β) (Ici 0) β := by
    refine Auxiliary818.hasDerivWithinAt_of_flux_limit (latticeScore L F) (latticeFlux L F)
      (fun n => finiteScore L (boxSites n) F) (fun n => finiteFlux L (boxSites n) F)
      (β := (β : ℝ)) (b := (b : ℝ)) β.coe_nonneg (by exact_mod_cast hβb')
      (fun n => finiteFlux_continuous L _ (zero_boxSites n) F)
      (fun n t ht => finite_derivative_within h_merger_generator_deriv L _ (zero_boxSites n) F ht)
      (flux_uniform p hL hb hF) ?_ ?_
    · intro t ht
      have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
      have ht' := (ENNReal.coe_le_coe.2 htb).trans_lt hb
      have h := score_limit p hp ht' hbox (hm _ ht') hF
      rwa [Real.coe_toNNReal t ht.1] at h
    · intro t
      unfold latticeFlux
      congr 2
      rcases le_total t 0 with h | h
      · simp [max_eq_right h, Real.toNNReal_of_nonpos h]
      · simp [max_eq_left h]
  have hmeas : Measurable fun ω : Config => ∑' a : Site, ∑' b : Site, env L p ω a b :=
    Measurable.tsum fun a => Measurable.tsum fun b => measurable_env L p a b
  convert h using 1
  unfold latticeFlux
  rw [Real.toNNReal_coe]
  refine integral_congr_ae ?_
  filter_upwards [ae_lt_top hmeas (lintegral_env_lt_top hL p hβ).ne,
    Auxiliary45.ae_all_clusters_finite hβ] with ω hω hfin
  refine (flux_row_eq L p hF ω hfin ?_).2.symm
  simp_rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by simp) hω.ne

/- Unordered mergers via mass transport. The factor for the exterior cluster
is its multiplicity as the cluster of a site. -/
open Classical
abbrev Kernel := Set Site → Set Site → ℂ
noncomputable abbrev cardC (A : Set Site) := ((size A).toReal : ℂ)
abbrev Others (ω : Config) := {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}
noncomputable def cost (K : Kernel) (ω : Config) :=
  ∑' B : Others ω, size B * ‖K (cluster ω 0) B‖ₑ
noncomputable def total (K : Kernel) (ω : Config) :=
  ∑' B : Others ω, cardC B * K (cluster ω 0) B
noncomputable def evalPair (L : ℕ) (β : ℝ≥0) (K : Kernel) :=
  ∫ ω, total K ω ∂percolationMeasure L β
def Valid (L : ℕ) (β : ℝ≥0) (K : Kernel) :=
  (∫⁻ ω, cost K ω ∂percolationMeasure L β) < ⊤
variable {L : ℕ} {β : ℝ≥0} {K H : Kernel}

theorem valid_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (h : ∀ A B : Set Site, A.Finite → B.Finite → B.Nonempty →
      size B * ‖K A B‖ₑ ≤ mergeRate L A B * (2 * (size A + size B) ^ 2)) :
    Valid L β K := by
  let E (ω : Config) := ∑' a : Site, ∑' b : Site, env L 2 ω a b
  have hf : (∫⁻ ω, 2 * E ω ∂percolationMeasure L β) < ⊤ := by
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_lt_top (by simp) (lintegral_env_lt_top hL 2 hβ)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  let A := cluster ω 0
  trans ∑' B : Others ω, mergeRate L A B * (2 * (size A + size B) ^ 2)
  · refine tsum_le_tsum fun B => h A B (hω _) ?_ ?_
    · obtain ⟨x,hx⟩ := B.2.1
      exact hx ▸ hω x
    · obtain ⟨x,hx⟩ := B.2.1
      exact ⟨x, hx ▸ mem_cluster_self ω x⟩
  rw [Auxiliary818.sum_cluster_rows L (fun B => 2 * (size A + size B) ^ 2) ω]
  simp_rw [E, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => tsum_le_tsum fun b => ?_
  by_cases ha : a ∈ cluster ω 0 <;> by_cases hb : b ∈ cluster ω 0 <;>
    simp [env, A, ha, hb, mul_left_comm]

noncomputable def send (K : Kernel) (ω : Config) (x y : Site) :=
  if cluster ω y = cluster ω x then 0 else K (cluster ω x) (cluster ω y)

theorem send_norm (K : Kernel) (ω : Config) :
    (∑' y, ‖send K ω 0 y‖ₑ) = cost K ω := by
  simp only [send, apply_ite (‖·‖ₑ), eNorm_zero]
  exact Auxiliary45.tsum_cluster_partition_except ω _ (fun B => ‖K (cluster ω 0) B‖ₑ)

theorem send_meas (hK : ∀ A B, ¬(A.Finite ∧ B.Finite) → K A B = 0) (x y : Site) :
    Measurable fun ω => send K ω x y :=
  Auxiliary45.measurable_pair_of_zero_infinite (fun A B => if B = A then 0 else K A B)
    (fun A B h => by simp [hK A B (by simp [h])])
    (fun A B h => by simp [hK A B (by simp [h])]) x y

theorem Valid.sum (hv : Valid L β K) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, Summable fun B : Others ω => cardC B * K (cluster ω 0) B := by
  filter_upwards [ae_lt_top' (Auxiliary45.aemeasurable_pair_row hβ (fun A B => size B * ‖K A B‖ₑ))
    hv.ne] with ω hω
  apply Summable.of_eNorm
  refine ne_top_of_le_ne_top hω.ne (tsum_le_tsum fun B => ?_)
  rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

theorem Valid.sites (hv : Valid L β K) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    total K =ᵐ[percolationMeasure L β] fun ω => ∑' y, send K ω 0 y := by
  filter_upwards [ae_lt_top' (Auxiliary45.aemeasurable_pair_row hβ (fun A B => size B * ‖K A B‖ₑ))
    hv.ne, Auxiliary45.ae_all_clusters_finite hβ] with ω hω hf
  exact (Auxiliary45.tsum_cluster_partition_except_complex ω hf _ (K (cluster ω 0))
    (Summable.of_eNorm ((send_norm K ω).trans_ne hω.ne))).symm

theorem Valid.integrable (hv : Valid L β K) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hK : ∀ A B, ¬(A.Finite ∧ B.Finite) → K A B = 0) :
    Integrable (total K) (percolationMeasure L β) := by
  refine Integrable.congr ?_ (hv.sites hβ).symm
  exact ⟨(Measurable.tsum fun y => send_meas hK 0 y).aestronglyMeasurable,
    (lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm.trans_eq (send_norm K ω)).trans_lt hv⟩

theorem Valid.swap (hv : Valid L β K) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hK : ∀ A B, ¬(A.Finite ∧ B.Finite) → K A B = 0)
    (hs : ∀ z A B, K ((· + z) '' A) ((· + z) '' B) = K A B) :
    Valid L β (flip K) ∧ evalPair L β K = evalPair L β (flip K) := by
  have hm := send_meas hK
  have he (ω : Config) (x : Site) : send K ω x 0 = send (flip K) ω 0 x := by
    simp [send, flip, eq_comm]
  have hi (ω : Config) (z x y : Site) :
      send K (shiftConfig z ω) (x + z) (y + z) = send K ω x y := by
    simp only [send, cluster_shiftConfig, (add_left_injective z).image_injective.eq_iff, hs]
  have hv' : Valid L β (flip K) := by
    unfold Valid
    refine lt_of_eq_of_lt ?_ hv
    simp_rw [← send_norm, ← he]
    exact (Auxiliary818.lintegral_swap L β (fun ω x y => ‖send K ω x y‖ₑ)
      (fun x y => (hm x y).eNorm) (fun ω x y z => by rw [hi])).symm
  refine ⟨hv', ?_⟩
  rw [evalPair, evalPair, integral_congr_ae (hv.sites hβ), integral_congr_ae (hv'.sites hβ)]
  simp_rw [← he]
  refine Auxiliary45.complex_integral_mass_transport L β _ hm hi ?_ ?_
  · rw [← lintegral_tsum fun y => (hm 0 y).eNorm.aemeasurable]
    simp_rw [send_norm]
    exact hv.ne
  · rw [← lintegral_tsum fun x => (hm x 0).eNorm.aemeasurable]
    simp_rw [he, send_norm]
    exact hv'.ne

def Regular (L : ℕ) (β : ℝ≥0) (K : Kernel) :=
  Valid L β K ∧ (∀ A B, ¬(A.Finite ∧ B.Finite) → K A B = 0) ∧
    ∀ z A B, K ((· + z) '' A) ((· + z) '' B) = K A B

theorem Regular.double (hr : Regular L β K) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let F := fun ω => total K ω + total (flip K) ω
    Integrable F (percolationMeasure L β) ∧
    (∫ ω, F ω ∂percolationMeasure L β) = 2 * evalPair L β K ∧
    ∀ᵐ ω ∂percolationMeasure L β, Summable (fun B : Others ω =>
      cardC B * (K (cluster ω 0) B + K B (cluster ω 0))) ∧
      F ω = ∑' B : Others ω, cardC B * (K (cluster ω 0) B + K B (cluster ω 0)) := by
  obtain ⟨hv,h⟩ := hr.1.swap hβ hr.2.1 hr.2.2
  have ha := hr.1.integrable hβ hr.2.1
  have hb := hv.integrable hβ (fun A B hn => hr.2.1 B A (fun hh => hn hh.symm))
  refine ⟨ha.add hb, ?_, ?_⟩
  · rw [integral_add ha hb, two_mul, ← show (∫ ω, total K ω ∂percolationMeasure L β) =
        ∫ ω, total (flip K) ω ∂percolationMeasure L β from h]
    rfl
  · filter_upwards [hr.1.sum hβ, hv.sum hβ] with ω h₁ h₂
    simp_rw [mul_add]
    exact ⟨h₁.add h₂, (h₁.tsum_add h₂).symm⟩

theorem eval_eq_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hr : Regular L β K)
    (J : Fin 3 → Kernel) (hj : ∀ i, Regular L β (J i))
    (h : ∀ A B : Set Site, A.Finite → B.Finite → A.Nonempty → B.Nonempty → Disjoint A B →
      K A B + K B A = ∑ i, (J i A B + J i B A)) :
    evalPair L β K = ∑ i, evalPair L β (J i) := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [← (hr.double hβ).2.1, Finset.mul_sum]
  simp_rw [← fun i => ((hj i).double hβ).2.1]
  rw [← integral_finsetSum _ (fun i _ => ((hj i).double hβ).1)]
  apply integral_congr_ae
  filter_upwards [(hr.double hβ).2.2, ae_all_iff.mpr (fun i => ((hj i).double hβ).2.2),
    Auxiliary45.ae_all_clusters_finite hβ] with ω ha hb hf
  simp_rw [ha.2, fun i => (hb i).2, ← Summable.tsum_finsetSum (fun i _ => (hb i).1)]
  refine tsum_congr fun B => ?_
  rw [← Finset.mul_sum]
  congr 1
  obtain ⟨B, ⟨x, rfl⟩, hn⟩ := B
  refine h _ _ (hf 0) (hf x) ⟨0, mem_cluster_self _ _⟩ ⟨x, mem_cluster_self _ _⟩ ?_
  exact Set.disjoint_left.mpr fun _ h₁ h₂ => hn ((cluster_eq_of_mem h₂).symm.trans
    (cluster_eq_of_mem h₁))
end Z6.Auxiliary834.ThreeMark
