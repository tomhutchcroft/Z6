module

public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.RootedLaw

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary832

open Auxiliary2965 (Site Config size rate restrictedRate finiteWeight measurable_size
  measurable_mem size_shift rate_row reroot_rows)

def liftBond {V : Type*} {S : Finset Site} (ρ : V ≃ S) (e : Auxiliary27.Bond V) : Bond :=
  ⟨e.1.map (fun v => (ρ v : Site)), (Sym2.isDiag_map (Subtype.val_injective.comp ρ.injective)).not.mpr e.2⟩

theorem liftBond_injective {V : Type*} {S : Finset Site} (ρ : V ≃ S) :
    Function.Injective (liftBond ρ) := by
  intro e f h
  exact Subtype.ext (Sym2.map.injective (Subtype.val_injective.comp ρ.injective)
    (congrArg Subtype.val h))

@[expose] noncomputable def window (S : Finset Site) (ω : Config) : Config :=
  open Classical in fun e => if ∀ u ∈ e.1, u ∈ S then ω e else false

theorem window_measurable (S : Finset Site) : Measurable (window S) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  dsimp only [window]
  split_ifs
  · exact measurable_pi_apply e
  · exact measurable_const

theorem window_le (S : Finset Site) (ω : Config) : window S ω ≤ ω := by
  classical
  intro e
  unfold window
  split_ifs <;> simp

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

theorem mem_sites (n : ℕ) (x : Site) : x ∈ Finset.Icc ((fun _ => -(n : ℤ)) : Site) (fun _ => (n : ℤ)) ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

theorem eventually_subset_sites {A : Set Site} (hA : A.Finite) :
    ∀ᶠ n : ℕ in atTop, A ⊆ (↑(Finset.Icc ((fun _ => -(n : ℤ)) : Site) (fun _ => (n : ℤ))) : Set Site) := by
  apply hA.eventually_all.2
  intro x _
  simp only [Finset.mem_coe, mem_sites]
  apply eventually_all.2
  intro i
  filter_upwards [eventually_ge_atTop (x i).natAbs] with n hn
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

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

end Auxiliary832
end Z6
