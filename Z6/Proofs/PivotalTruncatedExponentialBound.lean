module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Statements.IsISELaw
import Z6.Bridge.Moments

/-!
# Truncated exponential bound for the pivotal distance

The comparison uses configurations with exactly one marked vertex in the truncated cluster.
-/

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

public section

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Marks := Site → Bool

private def ghostHit (U : Finset Site) (u : Site) : Set (Config × Marks) :=
  {p | ∃ v ∈ clusterOff U p.1 u, p.2 v = true}

private def ghostBonds (U : Finset Site) (u : Site) (p : Config × Marks) : Set Bond :=
  {e | closeAt U p.1 e = true ∧
    ¬ ∃ v ∈ clusterOff U (Function.update p.1 e false) u, p.2 v = true}

private theorem measurableSet_ghostHit (U : Finset Site) (u : Site) :
    MeasurableSet (ghostHit U u) := by
  have heq : ghostHit U u = ⋃ v : Site, {p : Config × Marks |
      v ∈ clusterOff U p.1 u ∧ p.2 v = true} := by
    ext p
    simp [ghostHit]
  rw [heq]
  refine MeasurableSet.iUnion fun v => ?_
  by_cases hu : u ∈ U
  · simp [clusterOff_of_mem hu]
  · simp only [clusterOff_of_notMem hu]
    have hm : Measurable (fun p : Config × Marks => p.2 v) :=
      (measurable_pi_apply v).comp measurable_snd
    exact (((measurable_clusterOff U u) (measurableSet_mem v)).preimage
      (measurable_fst : Measurable (Prod.fst : Config × Marks → Config))).inter
      (hm (measurableSet_singleton true))

private theorem measurable_ghost_count (U : Finset Site) (u : Site) :
    Measurable (fun p => (ghostBonds U u p).ncard) := by
  refine measurable_ncard.comp (Measurable.of_mem fun e => ?_)
  apply measurableSet_setOfPred.mp
  change MeasurableSet {p : Config × Marks | closeAt U p.1 e = true ∧
    (Function.update p.1 e false, p.2) ∉ ghostHit U u}
  have hm : Measurable (fun p : Config × Marks => (Function.update p.1 e false, p.2)) := by
    fun_prop
  exact (((measurable_pi_apply e).comp ((measurable_closeAt U).comp measurable_fst))
    (measurableSet_singleton true)).inter ((measurableSet_ghostHit U u).compl.preimage hm)

private noncomputable def onlyMark (S : Finset Site) (v : Site) : Set Marks :=
  Set.pi (S : Set Site) (fun w => {if w = v then true else false})

private theorem measurableSet_onlyMark (S : Finset Site) (v : Site) :
    MeasurableSet (onlyMark S v) := by
  exact MeasurableSet.pi S.countable_toSet fun _ _ => measurableSet_singleton _

private theorem mark_probability (h : unitInterval) (v : Site) :
    bernoulliPi (fun _ : Site => h) {η : Marks | η v = true} = ENNReal.ofReal (h : ℝ) := by
  change bernoulliPi (fun _ : Site => h) ((fun η : Marks => η v) ⁻¹' {true}) = _
  rw [← Measure.map_apply (measurable_pi_apply v) (measurableSet_singleton true),
    bernoulliPi_eq, Measure.infinitePi_map_eval]
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
    (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private theorem onlyMark_probability (h : unitInterval) {S : Finset Site} {v : Site}
    (hv : v ∈ S) :
    bernoulliPi (fun _ : Site => h) (onlyMark S v) =
      ENNReal.ofReal ((h : ℝ) * (1 - (h : ℝ)) ^ (S.card - 1)) := by
  classical
  rw [onlyMark, bernoulliPi_eq, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  rw [← Finset.mul_prod_erase _ _ hv]
  have hprod : ∀ w ∈ S.erase v, (if w = v then true else false) = false :=
    fun w hw => ite_eq_right (Finset.ne_of_mem_erase hw)
  rw [Finset.prod_congr rfl (fun w hw => congrArg
    (fun b : Bool => ProbabilityTheory.bernoulliMeasure true false h {b}) (hprod w hw))]
  simp only [↓reduceIte, Finset.prod_const, Finset.card_erase_of_mem hv]
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (by simp) (by simp),
    ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (by simp),
    ENNReal.ofReal_mul h.2.1, ENNReal.ofReal_pow (sub_nonneg.mpr h.2.2),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

private theorem ghostHit_measure_le {μ : Measure Config} [SFinite μ] (h : unitInterval)
    (hh : 0 < (h : ℝ)) (U : Finset Site) (u : Site) :
    μ.prod (bernoulliPi (fun _ : Site => h)) (ghostHit U u) ≤
      ENNReal.ofReal (h : ℝ) * ∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ∂μ := by
  classical
  rw [Measure.prod_apply (measurableSet_ghostHit U u), ← lintegral_const_mul'
    _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  let K := clusterOff U ω u
  rcases K.finite_or_infinite with hK | hK
  · let S := hK.toFinset
    have hS : ∀ v, v ∈ S ↔ v ∈ K := fun v => hK.mem_toFinset
    change bernoulliPi (fun _ : Site => h) {η : Marks | ∃ v ∈ K, η v = true} ≤
      ENNReal.ofReal (h : ℝ) * (K.encard : ℝ≥0∞)
    have heq : {η : Marks | ∃ v ∈ K, η v = true} =
        ⋃ v ∈ S, {η : Marks | η v = true} := by
      ext η
      simp [hS]
    rw [heq, hK.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    calc
      _ ≤ ∑ v ∈ S, bernoulliPi (fun _ : Site => h) {η : Marks | η v = true} :=
        measure_biUnion_finset_le _ _
      _ = _ := by simp [mark_probability, S, mul_comm]
  · change _ ≤ ENNReal.ofReal (h : ℝ) * (K.encard : ℝ≥0∞)
    rw [hK.encard_eq, ENat.toENNReal_top,
      ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hh))]
    exact le_top

private theorem closeAt_update_false (U : Finset Site) (ω : Config) (e : Bond) :
    closeAt U (Function.update ω e false) = Function.update (closeAt U ω) e false := by
  classical
  ext f
  by_cases h : f = e
  · subst f
    simp [closeAt]
  · simp [closeAt, Function.update_of_ne h]

private theorem ghostBonds_eq_of_onlyMark {U : Finset Site} {u v : Site} {ω : Config}
    {η : Marks} (hv : v ∈ clusterOff U ω u) (hm : η v = true)
    (honly : ∀ w ∈ clusterOff U ω u, η w = true → w = v) :
    ghostBonds U u (ω, η) = pivotalBonds (closeAt U ω) u v := by
  have hu : u ∉ U := hv.1
  have hc : v ∈ cluster (closeAt U ω) u := hv.2
  ext e
  have hsub : clusterOff U (Function.update ω e false) u ⊆ clusterOff U ω u := by
    simp only [clusterOff_of_notMem hu]
    refine cluster_mono (monotone_closeAt U ?_) u
    intro f
    by_cases hf : f = e
    · subst f
      simp
    · simp [Function.update_of_ne hf]
  have heq : (∃ w ∈ clusterOff U (Function.update ω e false) u, η w = true) ↔
      v ∈ cluster (Function.update (closeAt U ω) e false) u := by
    rw [← closeAt_update_false, ← clusterOff_of_notMem hu]
    exact ⟨fun ⟨w, hw, hw'⟩ => honly w (hsub hw) hw' ▸ hw, fun h => ⟨v, h, hm⟩⟩
  simp only [ghostBonds, pivotalBonds, Set.mem_ofPred_eq, hc, true_and, heq]

private theorem unmarked_weight {h : ℝ} (hhalf : h ≤ 1 / 2)
    {n : ℕ} (hn : 0 < n) (hsize : h * (n : ℝ) ≤ 1) :
    1 ≤ Real.exp 1 * (1 - h) ^ (n - 1) := by
  have ht : 0 < 1 - h := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hlog
  have hinv : (1 - h)⁻¹ - 1 = h / (1 - h) := by
    field_simp; ring
  rw [hinv] at hlog
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
  have hmul : ((n - 1 : ℕ) : ℝ) * (h / (1 - h)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ ht, one_mul, hcast]
    nlinarith
  have harg : 0 ≤ 1 + ((n - 1 : ℕ) : ℝ) * Real.log (1 - h) := by
    nlinarith [mul_le_mul_of_nonneg_left (show -(h / (1 - h)) ≤ Real.log (1 - h) by linarith)
      (show 0 ≤ ((n - 1 : ℕ) : ℝ) by positivity)]
  simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log ht] using Real.one_le_exp harg

private theorem exp_le_binomial {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) :
    ENNReal.ofReal (Real.exp (b * (n : ℝ) / 2)) ≤ (1 + ENNReal.ofReal b) ^ n := by
  have hp : 0 < 1 + b := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hi : (1 + b)⁻¹ - 1 = -(b / (1 + b)) := by
    field_simp; ring
  rw [hi] at hl
  have harg : b / 2 ≤ Real.log (1 + b) := by
    have hdiv : b / 2 ≤ b / (1 + b) :=
      div_le_div_of_nonneg_left hb hp (by linarith)
    linarith
  have heq : b * (n : ℝ) / 2 = (n : ℝ) * (b / 2) := by ring
  rw [heq, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (show 0 ≤ (1 : ℝ) by positivity) hb]
  apply pow_le_pow_left'
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr harg |>.trans_eq (Real.exp_log hp))

private noncomputable def ghostPower (b : ℝ) (U : Finset Site) (u : Site)
    (p : Config × Marks) : ℝ≥0∞ :=
  (1 + ENNReal.ofReal b) ^ (ghostBonds U u p).ncard

private theorem measurable_ghostPower (b : ℝ) (U : Finset Site) (u : Site) :
    Measurable (ghostPower b U u) :=
  (measurable_of_countable (f := fun n : ℕ => (1 + ENNReal.ofReal b) ^ n)).comp
    (measurable_ghost_count U u)

private theorem onlyMark_lower (h : unitInterval) (hhalf : (h : ℝ) ≤ 1 / 2)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (U : Finset Site) (u : Site) (ω : Config)
    (hK : (clusterOff U ω u).Finite)
    (hsize : (h : ℝ) * (hK.toFinset.card : ℝ) ≤ 1) :
    ENNReal.ofReal (h : ℝ) *
      (∑' v : clusterOff U ω u,
        ENNReal.ofReal (Real.exp (b * pivotalDist (closeAt U ω) u v / 2))) ≤
      ENNReal.ofReal (Real.exp 1) * ∫⁻ η,
        (ghostHit U u).indicator (ghostPower b U u) (ω, η) ∂bernoulliPi (fun _ => h) := by
  classical
  let K := clusterOff U ω u
  let : Fintype K := hK.fintype
  let S := hK.toFinset
  let A (v : K) := onlyMark S v
  let W (v : K) := (1 + ENNReal.ofReal b) ^ pivotalDist (closeAt U ω) u v
  let ν := bernoulliPi (fun _ : Site => h)
  have hmarked (v : K) {η : Marks} (hη : η ∈ A v) :
      η v = true ∧ ∀ w ∈ K, η w = true → w = v := by
    have hv : (v : Site) ∈ S := hK.mem_toFinset.mpr v.2
    have hv' := Set.mem_pi.mp hη v hv
    refine ⟨by simpa using hv', ?_⟩
    intro w hw hw'
    by_contra hne
    have hw'' := Set.mem_pi.mp hη w (hK.mem_toFinset.mpr hw)
    simp [hne, hw'] at hw''
  have hdisj {v w : K} (hv : v ≠ w) {η : Marks} (hη : η ∈ A v) : η ∉ A w := by
    intro hw
    exact hv (Subtype.ext ((hmarked v hη).2 w w.2 (hmarked w hw).1).symm)
  have hinner : (∑ v : K, W v * bernoulliPi (fun _ : Site => h) (A v)) ≤
      ∫⁻ η, (ghostHit U u).indicator (ghostPower b U u) (ω, η) ∂bernoulliPi (fun _ => h) := by
    let F (v : K) := (A v).indicator (fun _ => W v)
    have hsum : (∫⁻ η, ∑ v : K, F v η ∂ν) = ∑ v : K, W v * ν (A v) := by
      rw [lintegral_finsetSum (f := F) Finset.univ (fun v _ =>
        measurable_const.indicator (measurableSet_onlyMark S v))]
      exact Finset.sum_congr rfl fun v _ =>
        lintegral_indicator_const (measurableSet_onlyMark S v) (W v)
    change (∑ v : K, W v * ν (A v)) ≤ _
    rw [← hsum]
    apply lintegral_mono
    intro η
    change (∑ v : K, F v η) ≤ (ghostHit U u).indicator (ghostPower b U u) (ω, η)
    by_cases hex : ∃ v : K, η ∈ A v
    · obtain ⟨v, hv⟩ := hex
      have hhit : (ω, η) ∈ ghostHit U u := ⟨v, v.2, (hmarked v hv).1⟩
      rw [Set.indicator_of_mem hhit, Finset.sum_eq_single v]
      · change (A v).indicator (fun _ => W v) η ≤ ghostPower b U u (ω, η)
        rw [Set.indicator_of_mem hv, ghostPower,
          ghostBonds_eq_of_onlyMark v.2 (hmarked v hv).1 (hmarked v hv).2]
        exact le_rfl
      · intro w _ hw
        exact Set.indicator_of_notMem (hdisj hw.symm hv) _
      · simp
    · push Not at hex
      simp only [F, Set.indicator_of_notMem (hex _), Finset.sum_const_zero, zero_le]
  have hweight (v : K) :
      ENNReal.ofReal (h : ℝ) ≤ ENNReal.ofReal (Real.exp 1) *
        bernoulliPi (fun _ : Site => h) (A v) := by
    have hv : (v : Site) ∈ S := hK.mem_toFinset.mpr v.2
    rw [onlyMark_probability h hv, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hn : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
    have hw := unmarked_weight hhalf hn hsize
    simpa only [mul_one, mul_left_comm] using mul_le_mul_of_nonneg_left hw h.2.1
  rw [tsum_fintype, Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_right hinner _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  calc
    _ ≤ ENNReal.ofReal (h : ℝ) * W v :=
      mul_le_mul_right (exp_le_binomial hb hb1 _) _
    _ ≤ _ := by
      rw [mul_comm (W v), ← mul_assoc]
      exact mul_le_mul_left (hweight v) (W v)

private theorem ghostPower_integral_le (U : Finset Site) (u : Site)
    (ν : Measure (Config × Marks)) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hfactorial : ∀ j : ℕ, ENNReal.ofReal (a ^ j) *
      (∫⁻ p in ghostHit U u, ((ghostBonds U u p).ncard.choose j : ℝ≥0∞) ∂ν) ≤
        ν (ghostHit U u) * ENNReal.ofReal (s⁻¹ ^ j)) :
    (∫⁻ p in ghostHit U u, ghostPower (s / 2 * a) U u p ∂ν) ≤ 2 * ν (ghostHit U u) := by
  let c := ENNReal.ofReal (s / 2)
  let A := ENNReal.ofReal a
  let r := ENNReal.ofReal s⁻¹
  have hc : 0 ≤ s / 2 := by positivity
  have hcr : c * r = (2 : ℝ≥0∞)⁻¹ := by
    change ENNReal.ofReal (s / 2) * ENNReal.ofReal s⁻¹ = _
    rw [← ENNReal.ofReal_mul hc, show s / 2 * s⁻¹ = 1 / 2 by field_simp]
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
    norm_num [div_eq_mul_inv]
  let Q (j : ℕ) (p : Config × Marks) : ℝ≥0∞ := ((ghostBonds U u p).ncard.choose j : ℝ≥0∞)
  have hQ (j : ℕ) : Measurable (Q j) :=
    (measurable_of_countable (f := fun n : ℕ => (n.choose j : ℝ≥0∞))).comp
      (measurable_ghost_count U u)
  let F (j : ℕ) (p : Config × Marks) := c ^ j * (A ^ j * Q j p)
  have hF (j : ℕ) : Measurable (F j) := measurable_const.mul (measurable_const.mul (hQ j))
  have hsum (p : Config × Marks) : ghostPower (s / 2 * a) U u p ≤ ∑' j, F j p := by
    rw [ghostPower, ENNReal.ofReal_mul hc, add_comm 1, add_pow]
    simp only [one_pow, mul_one, mul_pow]
    simp only [F, Q, c, A, mul_assoc] at *
    exact sum_le_tsum _
  calc
    _ ≤ ∫⁻ p in ghostHit U u, ∑' j, F j p ∂ν := lintegral_mono hsum
    _ = ∑' j, ∫⁻ p in ghostHit U u, F j p ∂ν := lintegral_tsum fun j => (hF j).aemeasurable
    _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j * ν (ghostHit U u) := by
      apply tsum_le_tsum
      intro j
      have hj : A ^ j * (∫⁻ p in ghostHit U u, Q j p ∂ν) ≤ ν (ghostHit U u) * r ^ j := by
        simpa only [ENNReal.ofReal_pow ha, ENNReal.ofReal_pow (inv_nonneg.mpr hs.le)]
          using hfactorial j
      change (∫⁻ p in ghostHit U u, c ^ j * (A ^ j * Q j p) ∂ν) ≤ _
      rw [lintegral_const_mul (f := fun p => A ^ j * Q j p) _
        (measurable_const.mul (hQ j)), lintegral_const_mul (f := Q j) _ (hQ j)]
      calc
        _ ≤ c ^ j * (ν (ghostHit U u) * r ^ j) := mul_le_mul_right hj _
        _ = _ := by rw [mul_comm (ν (ghostHit U u)), ← mul_assoc, ← mul_pow, hcr]
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]

set_option linter.unusedVariables false in
/-- The only-mark comparison identifies the pivotal sets directly. -/
theorem pivotal_truncated_exponential_bound_of_inputs
    (h_ghost_pivotal_factorial_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : 0 < β)
        (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2),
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
        ∀ (j : ℕ) (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
            mj j U u ≤ (percolationMeasure L β).prod marks {p | hit p.1 p.2 U u} *
              ENNReal.ofReal (((β : ℝ) * Real.sqrt (h : ℝ))⁻¹ ^ j))
    (h_pivotal_path_order :
      ∀ (ω : Bond → Bool) (u v : Fin 6 → ℤ) (huv : v ∈ cluster ω u),
        (∀ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath →
          ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
        (∀ p q : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath → q.IsPath →
          ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
            p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1)) :
    ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
    ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : clusterOff U ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
            (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u := by
  classical
  clear h_pivotal_path_order
  intro L hL β hβ U u R hR a
  have hR0 : 0 < R := by linarith
  have hhalf : R⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hR
  let h : unitInterval := ⟨R⁻¹, (inv_pos.mpr hR0).le, by linarith⟩
  have hh : 0 < (h : ℝ) := inv_pos.mpr hR0
  have hβ0 : 0 < (β : ℝ) := NNReal.coe_pos.mpr hβ
  have hJ := entryJ_pos hL
  have hd : 0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ0 hJ))
  have ha : 0 ≤ a := (div_pos hJ hd).le
  have hba : (β : ℝ) * a ≤ 1 := by
    dsimp [a]
    rw [← mul_div_assoc, div_le_one₀ hd]
    linarith [Real.add_one_le_exp ((β : ℝ) * entryJ L)]
  let s := (β : ℝ) * Real.sqrt (h : ℝ)
  let b := s / 2 * a
  have hs : 0 < s := mul_pos hβ0 (Real.sqrt_pos.mpr hh)
  have hb : 0 ≤ b := mul_nonneg (by positivity) ha
  have hb1 : b ≤ 1 := by
    have hsqrt : Real.sqrt (h : ℝ) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h.2.2
    have hprod : ((β : ℝ) * a) * Real.sqrt (h : ℝ) ≤ 1 := by
      calc
        _ ≤ 1 * Real.sqrt (h : ℝ) := mul_le_mul_of_nonneg_right hba (Real.sqrt_nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using hsqrt
    have heq : b = (((β : ℝ) * a) * Real.sqrt (h : ℝ)) / 2 := by dsimp [b, s]; ring
    rw [heq]
    linarith
  have hcoeff (n : ℕ) : (β : ℝ) * a * n / (4 * Real.sqrt R) = b * n / 2 := by
    change _ = ((β : ℝ) * Real.sqrt R⁻¹ / 2 * a) * n / 2
    rw [Real.sqrt_inv]
    field_simp [(Real.sqrt_pos.mpr hR0).ne']; ring
  let μ := percolationMeasure L β
  let ν := bernoulliPi (fun _ : Site => h)
  let H := ENNReal.ofReal (h : ℝ)
  let E := ENNReal.ofReal (Real.exp 1)
  let M ω : ℝ≥0∞ := ((clusterOff U ω u).encard : ℝ≥0∞)
  let T := {ω | M ω ≤ ENNReal.ofReal R}
  let f (ω : Config) := ∑' v : clusterOff U ω u,
    ENNReal.ofReal (Real.exp (b * pivotalDist (closeAt U ω) u v / 2))
  let F := (ghostHit U u).indicator (ghostPower b U u)
  have hT : MeasurableSet T := by
    by_cases hu : u ∈ U
    · have heq : M = fun _ => 0 := by
        funext ω
        simp [M, clusterOff_of_mem hu]
      exact measurableSet_le (heq ▸ measurable_const) measurable_const
    · have hM : Measurable M := by
        change Measurable (fun ω : Config => ((clusterOff U ω u).encard : ℝ≥0∞))
        simp only [clusterOff_of_notMem hu]
        exact Bridge.measurable_coe_encard.comp (measurable_clusterOff U u)
      exact measurableSet_le hM measurable_const
  have hF : Measurable F :=
    (measurable_ghostPower b U u).indicator (measurableSet_ghostHit U u)
  have : SFinite μ := (inferInstance : SFinite (percolationMeasure L β))
  have : SFinite ν := (inferInstance : SFinite (bernoulliPi (fun _ : Site => h)))
  have hlower : H * (∫⁻ ω in T, f ω ∂μ) ≤
      E * (∫⁻ p in ghostHit U u, ghostPower b U u p ∂μ.prod ν) := by
    rw [← lintegral_indicator hT, ← lintegral_indicator (measurableSet_ghostHit U u)]
    change H * (∫⁻ ω, T.indicator f ω ∂μ) ≤ E * ∫⁻ p, F p ∂μ.prod ν
    rw [lintegral_prod F hF.aemeasurable, ← lintegral_const_mul' H _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' E _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    change H * T.indicator f ω ≤ E * ∫⁻ η, F (ω, η) ∂ν
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω]
      have hK : (clusterOff U ω u).Finite := by
        rcases (clusterOff U ω u).finite_or_infinite with hf | hi
        · exact hf
        · have hle : ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R := hω
          rw [hi.encard_eq, ENat.toENNReal_top] at hle
          exact (not_lt_of_ge hle ENNReal.ofReal_lt_top).elim
      have hn : (hK.toFinset.card : ℝ) ≤ R := by
        have hle : ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R := hω
        rw [hK.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at hle
        exact (ENNReal.ofReal_le_ofReal_iff hR0.le).mp hle
      have hsize : (h : ℝ) * (hK.toFinset.card : ℝ) ≤ 1 := by
        change R⁻¹ * (hK.toFinset.card : ℝ) ≤ 1
        rw [← inv_mul_cancel₀ hR0.ne']
        exact mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hR0.le)
      exact onlyMark_lower h hhalf hb hb1 U u ω hK hsize
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact zero_le
  have hupper : (∫⁻ p in ghostHit U u, ghostPower b U u p ∂μ.prod ν) ≤
      2 * (μ.prod ν) (ghostHit U u) :=
    ghostPower_integral_le U u (μ.prod ν) hs ha fun j =>
      h_ghost_pivotal_factorial_bound L hL β hβ h hh hhalf j U u
  have hhit : (μ.prod ν) (ghostHit U u) ≤ H * offMoment L β U 1 u := by
    simpa only [offMoment, pow_one] using ghostHit_measure_le (μ := μ) h hh U u
  simp only [hcoeff]
  change (∫⁻ ω in T, f ω ∂μ) ≤ _
  have hH : H ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  apply (ENNReal.mul_le_mul_iff_right hH ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ E * (∫⁻ p in ghostHit U u, ghostPower b U u p ∂μ.prod ν) := hlower
    _ ≤ E * (2 * (H * offMoment L β U 1 u)) :=
      mul_le_mul_right (hupper.trans (mul_le_mul_right hhit 2)) E
    _ = _ := by
      rw [ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by positivity),
        show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
      change E * (2 * (H * offMoment L β U 1 u)) = H * (2 * E * offMoment L β U 1 u)
      ac_rfl

end Z6

end
