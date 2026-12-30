module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.GhostPivotalFactorialRecursionAux
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Ghost pivotal factorial recursion

The first bond of each selected subset separates the unmarked root cluster from the remaining
selected bonds.
-/

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

namespace Auxiliary109

open SimpleGraph TreeWitnesses ProbabilityTheory

private theorem integral_indep {ι : Type*} (p : ι → unitInterval) {S T : Set ι}
    (hST : Disjoint S T) {F G : (ι → Bool) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hFS : ∀ ⦃ω τ⦄, Set.EqOn ω τ S → F ω = F τ)
    (hGT : ∀ ⦃ω τ⦄, Set.EqOn ω τ T → G ω = G τ) :
    (∫⁻ ω, F ω * G ω ∂bernoulliPi p) =
      (∫⁻ ω, F ω ∂bernoulliPi p) * ∫⁻ ω, G ω ∂bernoulliPi p := by
  let extend (A : Set ι) (ω : A → Bool) (i : ι) :=
    if hi : i ∈ A then ω ⟨i, hi⟩ else false
  have hext (A : Set ι) : Measurable (extend A) := by
    apply measurable_pi_iff.2
    intro i
    by_cases hi : i ∈ A
    · simpa only [extend, hi, dite_true] using (measurable_pi_apply (⟨i, hi⟩ : A))
    · simpa only [extend, hi, dite_false] using
        (measurable_const : Measurable fun _ : A → Bool => false)
  have hbase :
      IndepFun (fun (ω : ι → Bool) (i : S) => ω i)
        (fun (ω : ι → Bool) (i : T) => ω i) (bernoulliPi p) :=
    (iIndepFun_infinitePi (P := fun i => bernoulliMeasure true false (p i))
      (X := fun _ (v : Bool) => v) (by fun_prop)).indepFun_set S T hST (by fun_prop)
  have hF' : ((F ∘ extend S) ∘ fun (ω : ι → Bool) (i : S) => ω i) = F := by
    funext ω
    exact hFS fun i hi => by simp [extend, hi]
  have hG' : ((G ∘ extend T) ∘ fun (ω : ι → Bool) (i : T) => ω i) = G := by
    funext ω
    exact hGT fun i hi => by simp [extend, hi]
  have hind := hbase.comp (hF.comp (hext S)) (hG.comp (hext T))
  rw [hF', hG'] at hind
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hF hG hind

private theorem closeAt_congr {U : Finset Site} {ω τ : Config}
    (h : Set.EqOn ω τ (touching ↑U)ᶜ) : closeAt U ω = closeAt U τ := by
  funext e
  by_cases he : e ∈ touching ↑U
  · simp only [closeAt, show ∃ a ∈ U, a ∈ e.1 from he, ↓reduceIte]
  · simp only [closeAt, show ¬ ∃ a ∈ U, a ∈ e.1 from he, ↓reduceIte, h he]

private theorem hit_congr {U : Finset Site} {u : Site} {p q : Sample}
    (hω : closeAt U p.1 = closeAt U q.1) (hη : Set.EqOn p.2 q.2 (↑U : Set Site)ᶜ) :
    p ∈ hit U u ↔ q ∈ hit U u := by
  by_cases hu : u ∈ U
  · simp [hit, clusterOff_of_mem hu]
  · change (∃ v ∈ clusterOff U p.1 u, p.2 v = true) ↔
        ∃ v ∈ clusterOff U q.1 u, q.2 v = true
    simp only [clusterOff_of_notMem hu, ← hω]
    exact exists_congr fun v => and_congr_right fun hv => by rw [hη (cluster_avoids hu hv)]

private theorem count_congr {n : ℕ} {U : Finset Site} {u : Site} {p q : Sample}
    (hω : Set.EqOn p.1 q.1 (touching ↑U)ᶜ) (hη : Set.EqOn p.2 q.2 (↑U : Set Site)ᶜ) :
    count n U u p = count n U u q := by
  have hc := closeAt_congr hω
  have hH := hit_congr (u := u) hc hη
  have hP : pivots U u p = pivots U u q := by
    ext e
    have hcut : closeAt U (Function.update p.1 e false) =
        closeAt U (Function.update q.1 e false) := by
      rw [closeAt_update_false, closeAt_update_false, hc]
    exact and_congr (by rw [hc]) (not_congr (hit_congr (u := u) hcut hη))
  simp only [count, indicator_apply, hH, hP]

private theorem closed_factor (L : ℕ) (β : ℝ≥0) (h : unitInterval) (n : ℕ)
    {U : Finset Site} (u : Site) (d : Contact U) :
    let μ := percolationMeasure L β
    let ν := bernoulliPi (fun _ : Site => h)
    (∫⁻ p, (closedGate u d).indicator (count n (U ∪ d.1) d.2.1) p ∂μ.prod ν) =
      μ (clusterEvent U u d.1) * ν (unmarked ↑d.1) *
        ∫⁻ p, count n (U ∪ d.1) d.2.1 p ∂μ.prod ν := by
  dsimp only
  let μ := percolationMeasure L β
  let ν := bernoulliPi (fun _ : Site => h)
  let A := d.1
  let V := U ∪ A
  let F := count n V d.2.1
  let C := clusterEvent U u A
  let D := unmarked ↑A
  let G (ω : Config) := ∫⁻ η, F (ω, η) ∂ν
  have hF : Measurable F := measurable_count _ _ _
  have hC : MeasurableSet C := measurable_clusterEvent _ _ _
  have hD : MeasurableSet D := measurable_unmarked _
  have hG : Measurable G := hF.lintegral_prod_right'
  have hmark (ω : Config) :
      (∫⁻ η, (closedGate u d).indicator F (ω, η) ∂ν) =
        ν D * (C.indicator (1 : Config → ℝ≥0∞) ω * G ω) := by
    by_cases hω : ω ∈ C
    · rw [indicator_of_mem hω, Pi.one_apply, one_mul]
      have hdep {η θ : Marks} (hEq : Set.EqOn η θ (A : Set Site)) : η ∈ D ↔ θ ∈ D := by
        change (∀ a ∈ (A : Set Site), η a = false) ↔ ∀ a ∈ (A : Set Site), θ a = false
        exact forall₂_congr fun a ha => by rw [hEq ha]
      have hind := integral_indep (fun _ : Site => h)
        (F := D.indicator 1) (G := fun η => F (ω, η))
        (S := (A : Set Site)) (T := (V : Set Site)ᶜ)
        (Set.disjoint_left.2 fun _ ha hv => hv (Finset.mem_union_right _ ha))
        (measurable_one.indicator hD)
        (hF.comp (measurable_prodMk_left (x := ω)))
        (fun _ _ hEq => by simp only [indicator_apply, hdep hEq, Pi.one_apply])
        (fun {η θ} hEq => count_congr (p := (ω, η)) (q := (ω, θ)) (fun _ _ => rfl) hEq)
      rw [lintegral_indicator_one hD] at hind
      refine (lintegral_congr fun η => ?_).trans hind
      by_cases hη : η ∈ D
      · have hg : (ω, η) ∈ closedGate u d := ⟨hω, hη⟩
        simp only [indicator_of_mem hg, indicator_of_mem hη, Pi.one_apply, one_mul]
      · have hg : (ω, η) ∉ closedGate u d := fun hg => hη hg.2
        simp only [indicator_of_notMem hg, indicator_of_notMem hη, zero_mul]
    · rw [indicator_of_notMem hω, zero_mul, mul_zero]
      exact (lintegral_congr fun η => indicator_of_notMem
        (show (ω, η) ∉ closedGate u d from fun hmem => hω hmem.1) F).trans lintegral_zero
  have hB :
      (∫⁻ ω, C.indicator (1 : Config → ℝ≥0∞) ω * G ω ∂μ) = μ C * ∫⁻ ω, G ω ∂μ := by
    have hdep {ω τ : Config} (hEq : Set.EqOn ω τ (touching ↑A)) : ω ∈ C ↔ τ ∈ C := by
      constructor
      · intro hω
        have hω' : clusterOff U ω u = ↑A := hω
        exact (clusterOff_eq_of_agree_touching (U := U) (u := u) (hω' ▸ hEq)).symm.trans hω'
      · intro hτ
        have hτ' : clusterOff U τ u = ↑A := hτ
        exact (clusterOff_eq_of_agree_touching (U := U) (u := u) (hτ' ▸ hEq.symm)).symm.trans hτ'
    have hind := integral_indep (percolationProfile L β)
      (F := C.indicator 1) (G := G)
      (S := touching ↑A) (T := (touching ↑A)ᶜ) disjoint_compl_right
      (measurable_one.indicator hC) hG
      (fun _ _ hEq => by simp only [indicator_apply, hdep hEq, Pi.one_apply])
      (fun _ _ hEq => lintegral_congr fun _ => count_congr
        (fun _ hb => hEq (fun ⟨a, ha, he⟩ => hb ⟨a, Finset.mem_union_right _ ha, he⟩)) (fun _ _ => rfl))
    rw [lintegral_indicator_one hC] at hind
    exact hind
  change (∫⁻ p, (closedGate u d).indicator F p ∂μ.prod ν) = μ C * ν D * ∫⁻ p, F p ∂μ.prod ν
  rw [lintegral_prod _ (hF.indicator (measurable_closedGate u d)).aemeasurable,
    lintegral_congr hmark, lintegral_const_mul _ (f := fun ω => C.indicator 1 ω * G ω)
      ((measurable_one.indicator hC).mul hG), hB,
    lintegral_prod _ hF.aemeasurable]
  ac_rfl

private noncomputable def scale (L : ℕ) (β : ℝ≥0) : ℝ :=
  entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)

private theorem scale_denom_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
  sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos (NNReal.coe_pos.2 hβ) (entryJ_pos hL)))

private theorem scale_nonneg {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 ≤ scale L β := div_nonneg (entryJ_pos hL).le (scale_denom_pos hL hβ).le

private def coin {ι : Type*} (e : ι) (b : Bool) : Set (ι → Bool) :=
  {ω | ω e = b}

private theorem measurable_coin {ι : Type*} (e : ι) (b : Bool) : MeasurableSet (coin e b) :=
  (measurable_pi_apply e : Measurable (fun ω : ι → Bool => ω e)) (measurableSet_singleton b)

private theorem coin_mass {ι : Type*} (p : ι → unitInterval) (e : ι) (b : Bool) :
    bernoulliPi p (coin e b) =
      ENNReal.ofReal (if b then (p e : ℝ) else 1 - (p e : ℝ)) := by
  change bernoulliPi p ((fun ω : ι → Bool => ω e) ⁻¹' {b}) = _
  rw [bernoulliPi_eq, ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton b),
    Measure.infinitePi_map_eval]
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    rfl
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    rfl

private def SingleSwitch (L : ℕ) (β : ℝ≥0) : Prop :=
  ∀ e : Bond, bondRate L e = entryJ L → ∀ G : Config → ℝ≥0∞, Measurable G →
    ENNReal.ofReal (entryJ L) *
        (∫⁻ ω, if ω e = false then G (Function.update ω e true) else 0 ∂percolationMeasure L β) =
      ENNReal.ofReal (scale L β) *
        ∫⁻ ω, if ω e = true then G ω else 0 ∂percolationMeasure L β

private theorem switch_one {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (hs : (β : ℝ≥0∞) < criticalIntensity L → SingleSwitch L β)
    (e : Bond) (G : Config → ℝ≥0∞) (hG : Measurable G)
    (hdep : ∀ ω, G (Function.update ω e false) = G ω) :
    ENNReal.ofReal (scale L β) * (∫⁻ ω, (coin e true).indicator G ω ∂percolationMeasure L β) =
      ENNReal.ofReal (bondRate L e) * ∫⁻ ω, (coin e false).indicator G ω ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  have hGtrue (ω : Config) : G (Function.update ω e true) = G ω := by
    rw [← hdep (Function.update ω e true), Function.update_idem, hdep]
  by_cases hsub : (β : ℝ≥0∞) < criticalIntensity L ∧ bondRate L e = entryJ L
  · simpa only [hsub.2, Set.indicator_apply, coin, Set.mem_ofPred_eq, hGtrue] using
      (hs hsub.1 e hsub.2 G hG).symm
  have hfactor (b : Bool) :
      (∫⁻ ω, (coin e b).indicator G ω ∂μ) = μ (coin e b) * ∫⁻ ω, G ω ∂μ := by
    let I := (coin e b).indicator (1 : Config → ℝ≥0∞)
    have hI : Measurable I := measurable_one.indicator (measurable_coin e b)
    have hIdep ⦃ω τ : Config⦄ (h : Set.EqOn ω τ ({e} : Set Bond)) : I ω = I τ := by
      have he := h (Set.mem_singleton e)
      simp only [I, indicator_apply, coin, Set.mem_ofPred_eq, he, Pi.one_apply]
    have hGdep ⦃ω τ : Config⦄ (h : Set.EqOn ω τ ({e} : Set Bond)ᶜ) : G ω = G τ := by
      have hcut : Function.update ω e false = Function.update τ e false := by
        funext f
        by_cases hf : f = e
        · subst f
          simp
        · simp only [Function.update_of_ne hf, h (by simpa using hf)]
      rw [← hdep ω, hcut, hdep]
    have hind := integral_indep (percolationProfile L β)
      (S := {e}) (T := ({e} : Set Bond)ᶜ) disjoint_compl_right hI hG hIdep hGdep
    change (∫⁻ ω, I ω * G ω ∂μ) = (∫⁻ ω, I ω ∂μ) * ∫⁻ ω, G ω ∂μ at hind
    rw [show (∫⁻ ω, I ω ∂μ) = μ (coin e b) from lintegral_indicator_one (measurable_coin e b)] at hind
    refine (lintegral_congr fun ω => ?_).trans hind
    by_cases h : ω ∈ coin e b
    · simp only [I, indicator_of_mem h, Pi.one_apply, one_mul]
    · simp only [I, indicator_of_notMem h, zero_mul]
  have htrue : μ (coin e true) = ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * bondRate L e))) :=
    Auxiliary218.percolation_eval_true L β e
  have hfalse : μ (coin e false) = ENNReal.ofReal (Real.exp (-((β : ℝ) * bondRate L e))) := by
    rw [show μ = bernoulliPi (percolationProfile L β) from percolationMeasure_eq_bernoulliPi L β,
      coin_mass]
    simp only [Bool.false_eq_true, ↓reduceIte, coe_percolationProfile, sub_sub_cancel, neg_mul]
  change ENNReal.ofReal (scale L β) * (∫⁻ ω, (coin e true).indicator G ω ∂μ) =
    ENNReal.ofReal (bondRate L e) * ∫⁻ ω, (coin e false).indicator G ω ∂μ
  rw [hfactor true, hfactor false, htrue, hfalse, ← mul_assoc, ← mul_assoc]
  rcases Auxiliary218.bondRate_cases L e with hr | hr
  · simp [hr]
  · rw [hr, ← ENNReal.ofReal_mul (scale_nonneg hL hβ), ← ENNReal.ofReal_mul (entryJ_pos hL).le]
    congr 2
    let t := (β : ℝ) * entryJ L
    change (entryJ L / (Real.exp t - 1)) * (1 - Real.exp (-t)) =
      entryJ L * Real.exp (-t)
    have hexp : 1 - Real.exp (-t) = (Real.exp t - 1) * Real.exp (-t) := by
      rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp, ← mul_assoc, div_mul_cancel₀ _ (scale_denom_pos hL hβ).ne']

private theorem bond_val {U : Finset Site} (d : Contact U) :
    (contactBond d).1 = s((d.2.2 : Site), (d.2.1 : Site)) :=
  Auxiliary218.mkBond_val (contact_ne d)

private theorem contact_closed {U : Finset Site} {u : Site} {d : Contact U} {p : Sample}
    (h : p ∈ closedGate u d) : p.1 (contactBond d) = false := by
  apply Bool.eq_false_iff.2
  intro ho
  have hx : (d.2.2 : Site) ∈ clusterOff U p.1 u := by
    rw [h.1]
    exact d.2.2.property
  have hxU := cluster_avoids hx.1 hx.2
  have hvU : (d.2.1 : Site) ∉ U := fun hv => d.2.1.property (Finset.mem_union_left _ hv)
  have hn : ¬ ∃ a ∈ U, a ∈ (contactBond d).1 := by
    rw [bond_val]
    rintro ⟨a, ha, hm⟩
    rcases Sym2.mem_iff.1 hm with he | he
    · exact hxU (he ▸ ha)
    · exact hvU (he ▸ ha)
  have ho' : closeAt U p.1 (contactBond d) = true := by
    rwa [closeAt, ite_eq_right hn]
  have hv : (d.2.1 : Site) ∈ clusterOff U p.1 u :=
    ⟨hx.1, Auxiliary218.mem_cluster_of_bond (contactBond d) (bond_val d) hx.2 ho'⟩
  rw [h.1] at hv
  exact d.2.1.property (Finset.mem_union_right _ hv)

private theorem switch_contact {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (hs : (β : ℝ≥0∞) < criticalIntensity L → SingleSwitch L β)
    (h : unitInterval) (n : ℕ) {U : Finset Site} (u : Site) (d : Contact U) :
    let μ := (percolationMeasure L β).prod (bernoulliPi (fun _ : Site => h))
    ENNReal.ofReal (scale L β) *
        (∫⁻ p, (openGate u d).indicator (count n (U ∪ d.1) d.2.1) p ∂μ) =
      ENNReal.ofReal (bondRate L (contactBond d)) *
        ∫⁻ p, (closedGate u d).indicator (count n (U ∪ d.1) d.2.1) p ∂μ := by
  dsimp only
  let F := count n (U ∪ d.1) d.2.1
  let e := contactBond d
  let M := percolationMeasure L β
  let N := bernoulliPi (fun _ : Site => h)
  let _ : IsProbabilityMeasure M := by
    dsimp [M, percolationMeasure_eq_bernoulliPi]
    infer_instance
  have hO := (measurable_count n (U ∪ d.1) d.2.1).indicator (measurable_openGate u d)
  have hC := (measurable_count n (U ∪ d.1) d.2.1).indicator (measurable_closedGate u d)
  rw [lintegral_prod_symm' _ hO, lintegral_prod_symm' _ hC,
    ← lintegral_const_mul _ hO.lintegral_prod_left', ← lintegral_const_mul _ hC.lintegral_prod_left']
  refine lintegral_congr fun η => ?_
  let G (ω : Config) :=
    (closedGate u d).indicator F (Function.update ω e false, η)
  have hG : Measurable G := by
    exact hC.comp (by fun_prop)
  have hGdep (ω : Config) : G (Function.update ω e false) = G ω := by
    simp only [G, Function.update_idem]
  have hFe (ω : Config) : F (Function.update ω e false, η) = F (ω, η) := by
    have htouch : e ∈ touching (↑(U ∪ d.1) : Set Site) :=
      ⟨d.2.2, Finset.mem_union_right _ d.2.2.property, (bond_val d).symm ▸ Sym2.mem_mk_left _ _⟩
    exact count_congr (p := (Function.update ω e false, η)) (q := (ω, η))
      (fun f hf => Function.update_of_ne (show f ≠ e from fun he => hf (he.symm ▸ htouch)) _ _)
      (fun _ _ => rfl)
  have hO' (ω : Config) : (openGate u d).indicator F (ω, η) = (coin e true).indicator G ω := by
    by_cases he : ω e = true
    · rw [indicator_of_mem (show ω ∈ coin e true from he)]
      by_cases hg : (Function.update ω e false, η) ∈ closedGate u d
      · rw [indicator_of_mem (show (ω, η) ∈ openGate u d from ⟨he, hg⟩)]
        change F (ω, η) = (closedGate u d).indicator F (Function.update ω e false, η)
        rw [indicator_of_mem hg, hFe]
      · rw [indicator_of_notMem (show (ω, η) ∉ openGate u d from fun h => hg h.2)]
        exact (indicator_of_notMem hg F).symm
    · rw [indicator_of_notMem (show ω ∉ coin e true from he),
        indicator_of_notMem (show (ω, η) ∉ openGate u d from fun h => he h.1)]
  have hC' (ω : Config) : (closedGate u d).indicator F (ω, η) = (coin e false).indicator G ω := by
    by_cases he : ω e = false
    · rw [indicator_of_mem (show ω ∈ coin e false from he)]
      change _ = (closedGate u d).indicator F (Function.update ω e false, η)
      rw [Function.update_eq_self_iff.2 he.symm]
    · rw [indicator_of_notMem (show ω ∉ coin e false from he),
        indicator_of_notMem (show (ω, η) ∉ closedGate u d from fun h => he (contact_closed h))]
  rw [lintegral_congr hO', lintegral_congr hC']
  exact switch_one hL hβ hs _ _ hG hGdep

private noncomputable def moment (L : ℕ) (β : ℝ≥0) (h : unitInterval) (n : ℕ)
    (U : Finset Site) (u : Site) : ℝ≥0∞ :=
  (ENNReal.ofReal (scale L β)) ^ n *
    ∫⁻ p, count n U u p ∂(percolationMeasure L β).prod (bernoulliPi (fun _ : Site => h))

private theorem sum_contact_rates (L : ℕ) (U A : Finset Site) (v : Exterior U A) :
    ∑' x : {x : Site // x ∈ A}, ENNReal.ofReal (bondRate L (contactBond ⟨A, v, x⟩)) =
      ENNReal.ofReal (attachWeight L A v) := by
  let f (x : Site) := ENNReal.ofReal (interaction L ((v : Site) - x))
  calc
    _ = ∑' x : A, f x := by
      refine tsum_congr fun x => ?_
      rw [bondRate_eq, bond_val (⟨A, v, x⟩ : Contact U)]
      rfl
    _ = ∑ x ∈ A, f x := Finset.tsum_subtype A f
    _ = _ := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro x _
      unfold interaction
      split_ifs <;> positivity

private theorem moment_succ {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (hs : (β : ℝ≥0∞) < criticalIntensity L → SingleSwitch L β)
    (h : unitInterval) (hh : 0 < (h : ℝ)) (n : ℕ) (U : Finset Site) (u : Site) :
    moment L β h (n + 1) U u =
      ∑' A : Finset Site, percolationMeasure L β (clusterEvent U u A) *
        ENNReal.ofReal ((1 - (h : ℝ)) ^ A.card) *
        ∑' v : Exterior U A, ENNReal.ofReal (attachWeight L A v) * moment L β h n (U ∪ A) v := by
  let μ := percolationMeasure L β
  let ν := bernoulliPi (fun _ : Site => h)
  let a := ENNReal.ofReal (scale L β)
  let I (d : Contact U) := ∫⁻ p, (openGate u d).indicator
    (count n (U ∪ d.1) d.2.1) p ∂μ.prod ν
  have hsum : (∫⁻ p, count (n + 1) U u p ∂μ.prod ν) = ∑' d : Contact U, I d := by
    calc
      _ = ∫⁻ p, ∑' d : Contact U, (openGate u d).indicator
          (count n (U ∪ d.1) d.2.1) p ∂μ.prod ν :=
        lintegral_congr_ae ((finite_cut_ae μ h hh U u).mono fun p hp => count_first n U u p hp)
      _ = _ := lintegral_tsum fun d =>
        ((measurable_count n (U ∪ d.1) d.2.1).indicator (measurable_openGate u d)).aemeasurable
  have hcontact (d : Contact U) :
      a ^ n * (a * I d) =
        (μ (clusterEvent U u d.1) * ENNReal.ofReal ((1 - (h : ℝ)) ^ d.1.card)) *
          (ENNReal.ofReal (bondRate L (contactBond d)) * moment L β h n (U ∪ d.1) d.2.1) := by
    have hs' := switch_contact hL hβ hs h n u d
    change a * I d = _ at hs'
    rw [hs', closed_factor, unmarked_mass]
    unfold moment
    change _ = _ * (_ * (a ^ n * _))
    ac_rfl
  calc
    _ = a ^ (n + 1) * ∑' d : Contact U, I d := by rw [moment, hsum]
    _ = ∑' d : Contact U, a ^ n * (a * I d) := by
      rw [pow_succ, mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = ∑' d : Contact U,
        (μ (clusterEvent U u d.1) * ENNReal.ofReal ((1 - (h : ℝ)) ^ d.1.card)) *
          (ENNReal.ofReal (bondRate L (contactBond d)) * moment L β h n (U ∪ d.1) d.2.1) :=
      tsum_congr hcontact
    _ = _ := by
      rw [tsum_sigma']
      refine tsum_congr fun A => ?_
      rw [tsum_prod']
      let c := μ (clusterEvent U u A) * ENNReal.ofReal ((1 - (h : ℝ)) ^ A.card)
      change (∑' (v : Exterior U A) (x : A), c * (ENNReal.ofReal (bondRate L
        (contactBond ⟨A, v, x⟩)) * moment L β h n (U ∪ A) v)) =
        c * ∑' v : Exterior U A, ENNReal.ofReal (attachWeight L A v) * moment L β h n (U ∪ A) v
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      refine tsum_congr fun v => ?_
      rw [ENNReal.tsum_mul_right, sum_contact_rates]

end Auxiliary109

open Auxiliary109 TreeWitnesses

set_option linter.unusedVariables false in
/-- The recursion sums over finite unmarked root clusters. For positive mark density an infinite root
cluster has conditional probability zero of being unmarked. -/
theorem ghost_pivotal_factorial_recursion_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let j : ℝ := entryJ L
        let aβ : ℝ := j / (Real.exp (β * j) - 1)
        (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
          ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
            ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
                ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                    else 0) ∂percolationMeasure L β ∧
              ENNReal.ofReal (j ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                    else 0) ∂percolationMeasure L β =
                ENNReal.ofReal (aβ ^ R.card) *
                  ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
        (∀ x : Fin 6 → ℤ,
          ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
          HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
            (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
              ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
        ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
            chiReal L β = flowG L β * chiReal L β / aβ)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2) :
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let marks : Measure ((Fin 6 → ℤ) → Bool) :=
        Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
    let hit : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Finset (Fin 6 → ℤ) →
          (Fin 6 → ℤ) → Prop := fun ω η U u => ∃ v ∈ clusterOff U ω u, η v = true
    let mj : ℕ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun j U u =>
        ENNReal.ofReal (a ^ j) *
          (∫⁻ p in {p | hit p.1 p.2 U u},
            (({e : Bond | closeAt U p.1 e = true ∧
                ¬ ∃ v ∈ clusterOff U (Function.update p.1 e false) u, p.2 v = true} :
                  Set Bond).ncard.choose j : ℝ≥0∞)
                ∂(percolationMeasure L β).prod marks)
    (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), mj 0 U u = (percolationMeasure L β).prod marks {p | hit p.1 p.2 U u}) ∧
      ∀ (j : ℕ), 1 ≤ j → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        mj j U u =
          ∑' A : Finset (Fin 6 → ℤ),
            percolationMeasure L β {ω | clusterOff U ω u = (A : Set (Fin 6 → ℤ))} *
            ENNReal.ofReal ((1 - (h : ℝ)) ^ A.card) *
            ∑' v : {v : Fin 6 → ℤ // v ∉ U ∪ A},
              ENNReal.ofReal (attachWeight L A v) * mj (j - 1) (U ∪ A) v := by
  intro a marks hitDraft mj
  have hm (n : ℕ) (U : Finset Site) (u : Site) : mj n U u = moment L β h n U u := by
    change ENNReal.ofReal (scale L β ^ n) *
      (∫⁻ p in hit U u, ((pivots U u p).ncard.choose n : ℝ≥0∞)
        ∂(percolationMeasure L β).prod (bernoulliPi (fun _ : Site => h))) = _
    rw [moment, ENNReal.ofReal_pow (scale_nonneg hL hβ)]
    congr 1
    exact (lintegral_indicator (measurable_hit U u)
      (fun p => ((pivots U u p).ncard.choose n : ℝ≥0∞))).symm
  have hs (hcrit : (β : ℝ≥0∞) < criticalIntensity L) : SingleSwitch L β := by
    intro e he G hG
    have hR : ∀ f ∈ ({e} : Finset Bond), bondRate L f = entryJ L := by simpa using he
    have hx := ((h_switching_lemma L hL β hβ hcrit).1 {e} hR G hG).2
    have hupdate (ω : Config) :
        (fun f => if f = e then true else ω f) = Function.update ω e true := by
      funext f
      by_cases hf : f = e <;> simp [hf, Function.update_of_ne]
    simpa only [hupdate, Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, scale]
      using hx
  constructor
  · intro U u
    rw [hm, moment, pow_zero, one_mul]
    let μ := (percolationMeasure L β).prod (bernoulliPi (fun _ : Site => h))
    change (∫⁻ p, count 0 U u p ∂μ) = μ (hit U u)
    have hzero (p : Sample) : count 0 U u p = (hit U u).indicator 1 p := by
      simp only [count, Nat.choose_zero_right, Nat.cast_one]
      rfl
    rw [lintegral_congr hzero]
    exact lintegral_indicator_one (measurable_hit U u)
  · intro j hj U u
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, hm]
    exact moment_succ hL hβ hs h hh n U u

end Z6

end
