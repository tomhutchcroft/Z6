module

public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.RootedLaw

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary837

open Auxiliary2965 (Site Config size rate restrictedRate finiteWeight measurable_size
  measurable_mem size_shift rate_row reroot_rows)

private def liftBond {V : Type*} {S : Finset Site} (ρ : V ≃ S) (e : Auxiliary27.Bond V) : Bond :=
  ⟨e.1.map (fun v => (ρ v : Site)), (Sym2.isDiag_map (Subtype.val_injective.comp ρ.injective)).not.mpr e.2⟩

private theorem liftBond_injective {V : Type*} {S : Finset Site} (ρ : V ≃ S) :
    Function.Injective (liftBond ρ) := by
  intro e f h
  exact Subtype.ext (Sym2.map.injective (Subtype.val_injective.comp ρ.injective)
    (congrArg Subtype.val h))

@[expose] noncomputable def window (S : Finset Site) (ω : Config) : Config :=
  open Classical in fun e => if ∀ u ∈ e.1, u ∈ S then ω e else false

private theorem window_measurable (S : Finset Site) : Measurable (window S) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  dsimp only [window]
  split_ifs
  · exact measurable_pi_apply e
  · exact measurable_const

private theorem window_le (S : Finset Site) (ω : Config) : window S ω ≤ ω := by
  classical
  intro e
  unfold window
  split_ifs <;> simp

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

theorem mem_sites (n : ℕ) (x : Site) : x ∈ Finset.Icc ((fun _ => -(n : ℤ)) : Site) (fun _ => (n : ℤ)) ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

private theorem eventually_subset_sites {A : Set Site} (hA : A.Finite) :
    ∀ᶠ n : ℕ in atTop, A ⊆ (↑(Finset.Icc ((fun _ => -(n : ℤ)) : Site) (fun _ => (n : ℤ))) : Set Site) := by
  apply hA.eventually_all.2
  intro x _
  simp only [Finset.mem_coe, mem_sites]
  apply eventually_all.2
  intro i
  filter_upwards [eventually_ge_atTop (x i).natAbs] with n hn
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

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

private noncomputable def finiteRow (L : ℕ) (S : Finset Site)
    (F : Set Site → ℝ) (ω : Config) (a b : Site) : ℝ :=
  open Classical in if a ∈ S ∧ b ∈ S then row L F (window S ω) a b else 0

noncomputable def finiteScore (L : ℕ) (S : Finset Site) (F : Set Site → ℝ)
    (t : ℝ) : ℝ :=
  ∫ ω, F (cluster (window S ω) 0) ∂percolationMeasure L t.toNNReal

noncomputable def finiteFlux (L : ℕ) (S : Finset Site) (F : Set Site → ℝ)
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

theorem finite_derivative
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
    (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S) (F : Set Site → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (finiteScore L S F) (finiteFlux L S F t) t := by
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
    (fun _ => NNReal.coe_nonneg _) (rootScore f o) t ht.le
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
    simp only [finiteFlux, finiteRow_sum L S ρ o ho F]
    rw [finite_integral L S ρ t.toNNReal
      (fun η => ∑ a : V, ∑ b : V, cross f o (Auxiliary27.components η) J a b),
      Real.coe_toNNReal t ht.le]
  rw [hflux]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht] with x hx
  exact hscore x hx

private theorem measurable_row (L : ℕ) (F : Set Site → ℝ) (a b : Site) :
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

@[expose] noncomputable def envelope (L : ℕ) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if a ∈ cluster ω 0 then rate L a b * (2 * (size (cluster ω 0) + size (cluster ω b)) ^ 2)
  else 0

theorem measurable_envelope (L : ℕ) (a b : Site) :
    Measurable fun ω => envelope L ω a b := by
  classical
  exact (measurable_const.mul (measurable_const.mul
    (((measurable_size 0).add (measurable_size b)).pow_const 2))).ite
    (measurable_mem 0 a) measurable_const

private theorem monotone_envelope (L : ℕ) (a b : Site) :
    Monotone fun ω => envelope L ω a b := by
  classical
  intro ω η h
  dsimp only [envelope]
  by_cases ha : a ∈ cluster ω 0
  · rw [ite_eq_left ha, ite_eq_left (cluster_mono h 0 ha)]
    gcongr <;> exact ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono h _))
  · rw [ite_eq_right ha]
    exact bot_le

theorem row_bound (L : ℕ) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ 2) (ω : Config) (a b : Site) :
    ‖row L F ω a b‖ₑ ≤ envelope L ω a b := by
  classical
  unfold row envelope
  split_ifs with h h'
  · let A := cluster ω 0
    let B := cluster ω b
    have hnorm : ‖gain F A B‖ₑ ≤ 2 * (size A + size B) ^ 2 := by
      by_cases hfin : A.Finite ∧ B.Finite
      · rw [gain, ite_eq_left hfin]
        have hle : size (A ∪ B) ≤ size A + size B := by
          rw [← ENat.toENNReal_add]
          exact ENat.toENNReal_le.2 (Set.encard_union_le A B)
        have hterm (C : Set Site) : ‖F C‖ₑ ≤ size C ^ 2 := by
          rw [← ofReal_norm]
          refine (ENNReal.ofReal_le_ofReal (hF C)).trans ?_
          rw [← ENNReal.toReal_pow]
          exact ENNReal.ofReal_toReal_le
        calc
          _ ≤ ‖F (A ∪ B)‖ₑ + ‖F A‖ₑ := eNorm_sub_le
          _ ≤ (size A + size B) ^ 2 + (size A + size B) ^ 2 :=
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

private theorem finiteRow_bound (L : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ 2) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b‖ₑ ≤ envelope L ω a b := by
  classical
  unfold finiteRow
  split_ifs
  · exact (row_bound L hF _ a b).trans (monotone_envelope L a b (window_le S ω))
  · simp

theorem lintegral_envelope_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (h3 : volumeMoment L β 3 < ⊤) :
    (∫⁻ ω, ∑' a : Site, ∑' b : Site, envelope L ω a b ∂percolationMeasure L β) < ⊤ := by
  classical
  let q (ω : Config) (a : Site) (A : Set Site) :=
    ∑' b : Site, rate L a b * (2 * (size A + size (cluster ω b)) ^ 2)
  have hm (x a : Site) : Measurable fun ω => q ω a (cluster ω x) :=
    Measurable.tsum fun b => measurable_const.mul
      (measurable_const.mul (((measurable_size x).add (measurable_size b)).pow_const 2))
  have hq (ω : Config) (a z : Site) (A : Set Site) :
      q (shiftConfig z ω) (a + z) ((· + z) '' A) = q ω a A := by
    unfold q
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun b => ?_
    change rate L (a + z) (b + z) *
      (2 * (size ((· + z) '' A) + size (cluster (shiftConfig z ω) (b + z))) ^ 2) = _
    rw [size_shift, show size ((· + z) '' A) = size A by
      unfold size
      rw [(add_left_injective z).encard_image]]
    simp only [rate, add_sub_add_right_eq_sub]
  simp_rw [show ∀ (ω : Config) (a : Site),
      (∑' b, envelope L ω a b) =
        (if a ∈ cluster ω 0 then q ω a (cluster ω 0) else 0) from
    fun ω a => by by_cases ha : a ∈ cluster ω 0 <;> simp [q, envelope, ha]]
  rw [reroot_rows L β q hm hq]
  have hle (a b : ℝ≥0∞) : a * (2 * (a + b) ^ 2) ≤ 8 * (a ^ 3 + b ^ 3) := by
    have hp (z : ℝ≥0∞) : z * (2 * (z + z) ^ 2) = 8 * z ^ 3 := by
      rw [← two_mul, mul_pow, pow_succ z 2]
      calc
        _ = (2 * 2 ^ 2) * (z ^ 2 * z) := by ac_rfl
        _ = _ := by norm_num
    rcases le_total a b with h | h
    · calc
        _ ≤ b * (2 * (b + b) ^ 2) := by gcongr
        _ = 8 * b ^ 3 := hp _
        _ ≤ _ := mul_le_mul_right (show b ^ 3 ≤ a ^ 3 + b ^ 3 from le_add_left le_rfl) _
    · calc
        _ ≤ a * (2 * (a + a) ^ 2) := by gcongr
        _ = 8 * a ^ 3 := hp _
        _ ≤ _ := mul_le_mul_right (show a ^ 3 ≤ a ^ 3 + b ^ 3 from le_add_right le_rfl) _
  have hvol (x : Site) :
      (∫⁻ ω, size (cluster ω x) ^ 3 ∂percolationMeasure L β) = volumeMoment L β 3 := by
    have he := lintegral_cluster_add L β 0 x (fun C => (C.encard : ℝ≥0∞) ^ 3)
    simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using he
  calc
    _ ≤ ∫⁻ ω, ∑' b : Site, (rate L 0 b * 8) *
        (size (cluster ω 0) ^ 3 + size (cluster ω b) ^ 3) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      change size (cluster ω 0) * (∑' b : Site, rate L 0 b *
        (2 * (size (cluster ω 0) + size (cluster ω b)) ^ 2)) ≤ _
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun b => ?_
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_right (hle _ _) _
    _ = (1 * 8) * (volumeMoment L β 3 + volumeMoment L β 3) := by
      have hme (b : Site) : Measurable fun ω =>
          size (cluster ω 0) ^ 3 + size (cluster ω b) ^ 3 :=
        ((measurable_size 0).pow_const 3).add ((measurable_size b).pow_const 3)
      have hm' (b : Site) : Measurable fun ω =>
          (rate L 0 b * 8) * (size (cluster ω 0) ^ 3 + size (cluster ω b) ^ 3) :=
        (hme b).const_mul _
      rw [lintegral_tsum fun b => (hm' b).aemeasurable]
      have he (b : Site) :
          (∫⁻ ω, (rate L 0 b * 8) * (size (cluster ω 0) ^ 3 + size (cluster ω b) ^ 3)
            ∂percolationMeasure L β) =
          (rate L 0 b * 8) * (volumeMoment L β 3 + volumeMoment L β 3) := by
        rw [lintegral_const_mul _ (hme b), lintegral_add_left ((measurable_size 0).pow_const 3),
          hvol, hvol]
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, rate_row L 0 hL]
    _ < ⊤ := ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨h3, h3⟩)

abbrev windowSites (L n : ℕ) : Finset Site :=
  Finset.Icc ((fun _ => -((2 * n + L : ℕ) : ℤ)) : Site) (fun _ => ((2 * n + L : ℕ) : ℤ))

def Localized (n : ℕ) (ω : Config) (x : Site) : Prop :=
  (∀ i, |x i| ≤ (n : ℤ)) ∧ ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (n : ℤ)

private theorem measurableSet_localized (n : ℕ) (x : Site) :
    MeasurableSet {ω | Localized n ω x} := by
  classical
  unfold Localized
  change MeasurableSet ({ω : Config | ∀ i, |x i| ≤ (n : ℤ)} ∩
    {ω : Config | ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (n : ℤ)})
  refine (MeasurableSet.const _).inter ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun y => ?_
  by_cases h : ∀ i, |y i - x i| ≤ (n : ℤ)
  · simp [h]
  · convert (measurable_mem x y).compl using 1
    ext ω
    simp [h]

private theorem eventually_localized (ω : Config) (x : Site) (hx : (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, Localized n ω x := by
  filter_upwards [eventually_subset_sites (Set.finite_singleton x),
    eventually_subset_sites (hx.image (· - x))] with n hx hy
  exact ⟨(mem_sites n x).1 (hx (Set.mem_singleton x)),
    fun y hy' i => (mem_sites n (y - x)).1 (hy ⟨y, hy', rfl⟩) i⟩

private noncomputable def tailRow (L n : ℕ) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if Localized n ω 0 ∧ Localized n ω b then 0 else 2 * envelope L ω a b

private theorem measurable_tailRow (L n : ℕ) (a b : Site) :
    Measurable fun ω => tailRow L n ω a b := by
  classical
  exact measurable_const.ite ((measurableSet_localized n 0).inter (measurableSet_localized n b))
    ((measurable_envelope L a b).const_mul _)

private theorem tailRow_le (L n : ℕ) (ω : Config) (a b : Site) :
    tailRow L n ω a b ≤ 2 * envelope L ω a b := by
  classical
  unfold tailRow
  split_ifs <;> simp

private theorem monotone_tailRow (L n : ℕ) (a b : Site) :
    Monotone fun ω => tailRow L n ω a b := by
  classical
  intro ω η h
  dsimp only [tailRow]
  split_ifs with hω hη hη
  · rfl
  · exact bot_le
  · exact (hω ⟨⟨hη.1.1, fun y hy => hη.1.2 y (cluster_mono h 0 hy)⟩,
      ⟨hη.2.1, fun y hy => hη.2.2 y (cluster_mono h b hy)⟩⟩).elim
  · exact mul_le_mul_right (monotone_envelope L a b h) _

private theorem eventually_zero_tail (L : ℕ) (ω : Config)
    (hω : ∀ x : Site, (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Site, tailRow L n ω a b = 0 := by
  classical
  obtain ⟨R, hR⟩ := (eventually_subset_sites (hω 0)).exists
  let B := Finset.Icc ((fun _ => -((R + L : ℕ) : ℤ)) : Site) (fun _ => ((R + L : ℕ) : ℤ))
  have hB : ∀ᶠ n : ℕ in atTop, ∀ b ∈ B, Localized n ω b :=
    B.eventually_all.2 fun b _ => eventually_localized ω b (hω b)
  filter_upwards [eventually_localized ω 0 (hω 0), hB] with n hn hnear
  intro a b
  by_cases ha : a ∈ cluster ω 0
  · by_cases hb : b ∈ B
    · simp [tailRow, hn, hnear b hb]
    · have hz : rate L a b = 0 := by
        have hfar : ¬ ∀ i, |(b - a) i| ≤ (L : ℤ) := by
          intro h
          apply hb
          rw [mem_sites]
          intro i
          have hc := (mem_sites R a).1 (hR ha) i
          have hd := h i
          simp only [Pi.sub_apply] at hd
          rw [abs_le] at hc hd ⊢
          push_cast
          constructor <;> linarith
        rw [rate, interaction, ite_eq_right (fun h => hfar h.2), ENNReal.ofReal_zero]
      simp [tailRow, envelope, hz]
  · simp [tailRow, envelope, ha]

theorem window_localized {L n : ℕ}
    (hbox : ∀ (m R : ℕ) (x : Site) (ω : Config), (∀ i, |x i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) ω) x =
          cluster ω x)
    (ω : Config) (x : Site) (hx : Localized n ω x) :
    cluster (window (windowSites L n) ω) x = cluster ω x :=
  hbox (2 * n + L) n x ω (fun i => by push_cast; linarith [hx.1 i]) hx.2

private theorem row_error {L n : ℕ}
    (hwindow : ∀ ω x, Localized n ω x → cluster (window (windowSites L n) ω) x = cluster ω x)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ 2)
    (ω : Config) (a b : Site) :
    ‖finiteRow L (windowSites L n) F ω a b - row L F ω a b‖ₑ ≤ tailRow L n ω a b := by
  classical
  by_cases h : Localized n ω 0 ∧ Localized n ω b
  · have hb : b ∈ windowSites L n := (mem_sites _ b).2 fun i => by
      push_cast
      linarith [h.2.1 i]
    have h0 := hwindow ω 0 h.1
    have hb' := hwindow ω b h.2
    by_cases ha : a ∈ cluster ω 0
    · have ha' : a ∈ windowSites L n := (mem_sites _ a).2 fun i => by
        push_cast
        have hi := h.1.2 a ha i
        simp only [Pi.zero_apply, sub_zero] at hi
        linarith
      simp [finiteRow, row, tailRow, h, hb, ha', h0, hb']
    · simp [finiteRow, row, tailRow, h, hb, ha, h0]
  · rw [tailRow, ite_eq_right h, two_mul]
    exact eNorm_sub_le.trans (add_le_add (finiteRow_bound L _ hF _ _ _) (row_bound L hF _ _ _))

private theorem tail_integral_tendsto {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (h3 : volumeMoment L b 3 < ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∑' a : Site, ∑' c : Site, tailRow L n ω a c
      ∂percolationMeasure L b) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := percolationMeasure L b)]
  apply tendsto_lintegral_filter_of_dominated_convergence
    (fun ω => 2 * ∑' a : Site, ∑' c : Site, envelope L ω a c)
  · exact Eventually.of_forall fun n => Measurable.tsum fun a => Measurable.tsum fun c =>
      measurable_tailRow L n a c
  · refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    simp_rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun a => tsum_le_tsum fun c => tailRow_le L n ω a c
  · rw [lintegral_const_mul _ (Measurable.tsum fun a => Measurable.tsum fun c =>
      measurable_envelope L a c)]
    exact ENNReal.mul_ne_top (by simp) (lintegral_envelope_lt_top hL h3).ne
  · filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_zero_tail L ω hω] with n hn
    simp [hn]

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

private theorem flux_uniform {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (h3 : volumeMoment L b 3 < ⊤)
    (hwindow : ∀ n ω x, Localized n ω x → cluster (window (windowSites L n) ω) x = cluster ω x)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ 2) :
    TendstoUniformlyOn (fun n => finiteFlux L (windowSites L n) F)
      (latticeFlux L F) atTop (Icc 0 (b : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let E (ω : Config) := ∑' a : Site, ∑' c : Site, envelope L ω a c
  let D (n : ℕ) (ω : Config) := ∑' a : Site, ∑' c : Site, tailRow L n ω a c
  have hme : Measurable E := Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_envelope L a c
  have h := ((ENNReal.continuousAt_toReal (x := 0) ENNReal.zero_ne_top).tendsto.comp
    (tail_integral_tendsto hL hb h3))
  rw [ENNReal.toReal_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn t ht
  let μ := percolationMeasure L t.toNNReal
  let U (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L (windowSites L n) F ω a c
  let V (ω : Config) := ∑' a : Site, ∑' c : Site, row L F ω a c
  have hμ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hm : volumeMoment L t.toNNReal 3 < ⊤ :=
    volumeMoment_lt_top ((ENNReal.coe_le_coe.2 hμ).trans_lt hb) _
  have hE : (∫⁻ ω, E ω ∂μ) < ⊤ := lintegral_envelope_lt_top hL hm
  have hU : Integrable U μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_finiteRow L _ F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (finiteRow_bound L _ hF ω)).trans_lt hE⟩
  have hV : Integrable V μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_row L F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (row_bound L hF ω)).trans_lt hE⟩
  have hDt (ω : Config) : D n ω ≤ 2 * E ω := by
    simp_rw [D, E, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun a => tsum_le_tsum fun c => tailRow_le L n ω a c
  have hD : (∫⁻ ω, D n ω ∂percolationMeasure L b) < ⊤ :=
    (lintegral_mono hDt).trans_lt (by
      rw [lintegral_const_mul _ hme]
      exact ENNReal.mul_lt_top (by simp) (lintegral_envelope_lt_top hL h3))
  have hcompare : ‖∫ ω, (U ω - V ω) ∂μ‖ₑ ≤ ∫⁻ ω, D n ω ∂percolationMeasure L b := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae (g := D n) ?_).trans ?_)
    · filter_upwards [ae_lt_top hme hE.ne] with ω hf
      dsimp only [U, V]
      rw [sum_sub_of_bound (finiteRow_bound L _ hF ω) (row_bound L hF ω) hf]
      exact sum_bound (row_error (hwindow n) hF ω)
    · exact monotone_percolation_integral hμ (Measurable.tsum fun a => Measurable.tsum fun c =>
        measurable_tailRow L n a c) (fun _ _ h' => tsum_le_tsum fun a => tsum_le_tsum fun c =>
          monotone_tailRow L n a c h')
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ ω, U ω ∂μ) - ∫ ω, V ω ∂μ‖ < ε
  rw [← integral_sub hU hV]
  exact (by simpa using ENNReal.toReal_mono hD.ne hcompare : _ ≤ _).trans_lt hn

private theorem score_limit {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hwindow : ∀ n ω x, Localized n ω x → cluster (window (windowSites L n) ω) x = cluster ω x)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ 2) :
    Tendsto (fun n => finiteScore L (windowSites L n) F β) atTop (𝓝 (latticeScore L F β)) := by
  classical
  have h0 (A : Set Site) (hA : ¬A.Finite) : F A = 0 := by
    have htop : A.encard = ⊤ := Set.encard_eq_top_iff.mpr hA
    exact norm_le_zero_iff.mp (by simpa [size, htop] using hF A)
  have hme : Measurable fun ω => F (cluster ω 0) := by
    have h := Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if B.Finite then F A else 0) (fun A B hA => by simp [h0 A hA])
      (fun A B hB => by simp [hB]) 0 0
    convert h using 1
    funext ω
    split_ifs with hf
    · rfl
    · exact h0 _ hf
  have hs : Integrable (fun ω => (size (cluster ω 0) ^ 2).toReal) (percolationMeasure L β) :=
    integrable_toReal_of_lintegral_ne_top ((measurable_size 0).pow_const 2).aemeasurable
      (volumeMoment_lt_top hβ 2).ne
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
    filter_upwards [eventually_localized ω 0 (hω 0)] with n hn
    rw [hwindow n ω 0 hn]

theorem box_to_lattice {L : ℕ} (hL : 1 ≤ L) {F : Set Site → ℝ}
    (hfinite : ∀ n, ∀ t : ℝ, 0 < t →
      HasDerivAt (finiteScore L (windowSites L n) F) (finiteFlux L (windowSites L n) F t) t)
    (hwindow : ∀ n ω x, Localized n ω x → cluster (window (windowSites L n) ω) x = cluster ω x)
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ 2)
    {β b : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβb : β < b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (h3 : volumeMoment L b 3 < ⊤) :
    HasDerivAt (latticeScore L F) (latticeFlux L F β) β := by
  apply hasDerivAt_of_tendstoUniformlyOn (s := Ioo 0 (b : ℝ)) isOpen_Ioo
    ((flux_uniform hL hb h3 hwindow hF).mono Ioo_subset_Icc_self)
    (Eventually.of_forall fun n t ht => hfinite n t ht.1)
  · intro t ht
    have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2.le
    have h := score_limit ((ENNReal.coe_le_coe.2 htb).trans_lt hb) hwindow hF
    rwa [Real.coe_toNNReal t ht.1.le] at h
  · exact ⟨hβ0, hβb⟩

theorem cube_finite_of_ui {L : ℕ} {b : ℝ≥0}
    (h : Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ size (cluster ω 0) ^ 3},
          size (cluster ω 0) ^ 3 ∂percolationMeasure L β) atTop (𝓝 0)) :
    volumeMoment L b 3 < ⊤ := by
  obtain ⟨M, hm⟩ := (h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  let f (ω : Config) := size (cluster ω 0) ^ 3
  let A : Set Config := {ω | (M : ℝ≥0∞) ≤ f ω}
  have hf : Measurable f := (measurable_size 0).pow_const 3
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

end Auxiliary837
end Z6
