module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
public import Z6.Proofs.EarlierExplorationGeneralTestBoundTailAux
import Z6.Assembly.TwoStageClusterExplorationTranscript
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.EntryTwoRootDeficitBounds

/-!
# Exploration at an earlier intensity: the tail of the tested martingale

Every process of the paper (`P_n`, `S_n` and the comparison product `∏ (1 - X_i v_i / 2) / (1 - p
v_i / 2)`) is a function of the earlier configuration and the current transcript. One exploration
step averages a function of the state against the test outcome. The product restarted at the first
time `P_n ≥ 1` is a martingale that stays at least `exp (P_n / 2 - S_n - 1)` after that time, and
its mean equals `P(P_n ≥ 1) ≤ 𝔼 P_n = 𝔼 S_n`. Finally `a S_n ≤ H_g(terminal)` and the law of the
terminal cluster (`superposition_law`) give `𝔼 S_n ≤ a⁻¹ ∑ τ g`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2455

open Auxiliary218

/-! ### The tested functional and the terminal law -/

theorem ofReal_tsum_le {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases hs : Summable f
  · rw [ENNReal.ofReal_tsum_of_nonneg hf hs]
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
    exact zero_le

theorem measurable_testedSum (g : Site → ℝ) (hg : ∀ x, 0 ≤ g x) (w z : Site) :
    Measurable fun ω1 : Bond → Bool => ∑' x : cluster ω1 z, g ((x : Site) - w) := by
  classical
  have h : (fun ω1 : Bond → Bool => ∑' x : cluster ω1 z, g ((x : Site) - w)) = fun ω1 =>
      (∑' v, {ω1 : Bond → Bool | v ∈ cluster ω1 z}.indicator
        (fun _ => ENNReal.ofReal (g (v - w))) ω1).toReal := by
    funext ω1
    rw [ENNReal.tsum_toReal_eq (fun v => by
      simp only [Set.indicator_apply]
      split_ifs <;> simp)]
    rw [show (∑' x : cluster ω1 z, g ((x : Site) - w)) =
      ∑' v, (cluster ω1 z).indicator (fun v => g (v - w)) v from
        tsum_subtype (cluster ω1 z) (fun v => g (v - w))]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ cluster ω1 z <;> simp [hv, hg]
  rw [h]
  exact (Measurable.tsum fun v => measurable_const.indicator
    (measurableSet_mem_cluster' v z)).ennreal_toReal

theorem measurable_vS (a : ℝ) (g : Site → ℝ) (hg : ∀ x, 0 ≤ g x) (w : Site)
    (far : (Bond → Bool) → Tr → Site) (hfar : ∀ T z, MeasurableSet {ω : Bond → Bool | far ω T = z})
    (T : Tr) :
    Measurable fun ω1 : Bond → Bool =>
      min ((∑' x : cluster ω1 (far ω1 T), g ((x : Site) - w)) / a) 1 := by
  have hcomp : Measurable fun ω1 : Bond → Bool =>
      ∑' x : cluster ω1 (far ω1 T), g ((x : Site) - w) := by
    intro s hs
    have : (fun ω1 : Bond → Bool => ∑' x : cluster ω1 (far ω1 T), g ((x : Site) - w)) ⁻¹' s =
        ⋃ z, {ω1 | far ω1 T = z} ∩
          (fun ω1 : Bond → Bool => ∑' x : cluster ω1 z, g ((x : Site) - w)) ⁻¹' s := by
      ext ω1
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨far ω1 T, rfl, h⟩
      · rintro ⟨z, hz, h⟩
        rw [hz]
        exact h
    rw [this]
    exact MeasurableSet.iUnion fun z => (hfar T z).inter (measurable_testedSum g hg w z hs)
  exact (hcomp.div_const a).min measurable_const

/-- `𝔼 H_g(terminal) ≤ ∑ τ_β g` (the terminal cluster has the law of `P_β`, `superposition_law`). -/
theorem lintegral_terminal_le (L : ℕ) (βy β : ℝ≥0) (hβy : βy ≤ β) (g : Site → ℝ)
    (hg : ∀ x, 0 ≤ g x) (w : Site) :
    ∫⁻ ω, ENNReal.ofReal (∑' x : cluster (fun e => ω.1 e || ω.2 e) w, g ((x : Site) - w))
        ∂((percolationMeasure L βy).prod (percolationMeasure L (β - βy))) ≤
      ∑' x : Site, twoPoint L β x * ENNReal.ofReal (g x) := by
  classical
  have hor : Measurable (fun q : Om => fun e => q.1 e || q.2 e) := by fun_prop
  have hmeas : ∀ v, MeasurableSet {ω : Om | v ∈ cluster (fun e => ω.1 e || ω.2 e) w} :=
    fun v => hor (measurableSet_mem_cluster' v w)
  have hlaw : ∀ v, ((percolationMeasure L βy).prod (percolationMeasure L (β - βy)))
      {ω : Om | v ∈ cluster (fun e => ω.1 e || ω.2 e) w} = twoPoint L β (v - w) := by
    intro v
    rw [← Auxiliary474.measure_mem_cluster L β w v, ← Auxiliary59.superposition_law L βy β hβy,
      Measure.map_apply hor (measurableSet_mem_cluster' v w)]
    rfl
  calc ∫⁻ ω, ENNReal.ofReal (∑' x : cluster (fun e => ω.1 e || ω.2 e) w, g ((x : Site) - w))
        ∂((percolationMeasure L βy).prod (percolationMeasure L (β - βy)))
      ≤ ∫⁻ ω, ∑' v, {ω : Om | v ∈ cluster (fun e => ω.1 e || ω.2 e) w}.indicator
          (fun _ => ENNReal.ofReal (g (v - w))) ω
          ∂((percolationMeasure L βy).prod (percolationMeasure L (β - βy))) := by
        refine lintegral_mono fun ω => ?_
        refine (ofReal_tsum_le _ (fun _ => hg _)).trans (le_of_eq ?_)
        rw [show (∑' x : cluster (fun e => ω.1 e || ω.2 e) w,
            ENNReal.ofReal (g ((x : Site) - w))) = ∑' v, (cluster (fun e => ω.1 e || ω.2 e) w).indicator
              (fun v => ENNReal.ofReal (g (v - w))) v from
                tsum_subtype (cluster (fun e => ω.1 e || ω.2 e) w)
                  (fun v => ENNReal.ofReal (g (v - w)))]
        refine tsum_congr fun v => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ = ∑' v, ENNReal.ofReal (g (v - w)) * twoPoint L β (v - w) := by
        rw [lintegral_tsum fun v => (measurable_const.indicator (hmeas v)).aemeasurable]
        refine tsum_congr fun v => ?_
        rw [lintegral_indicator_const (hmeas v), hlaw]
    _ = ∑' x : Site, twoPoint L β x * ENNReal.ofReal (g x) := by
        rw [← (Equiv.subRight w).tsum_eq (fun x => twoPoint L β x * ENNReal.ofReal (g x))]
        refine tsum_congr fun v => ?_
        simp only [Equiv.subRight_apply]
        rw [mul_comm]

end Auxiliary2455

/-- `P_n = ∑_(i<n) p v_i` counts only steps at which a bond is tested (`next ≠ none`); `X_i = 0` at
the other steps, so `P_n`, `S_n` are constant from the end of the exploration on, and `N` is any
index at which the exploration has ended. `τ` is the two-point function at the terminal intensity
`β`; the test enters as the nonnegative real `g` of the input. -/
theorem earlier_exploration_general_test_bound_tail (L : ℕ) (hL : 1 ≤ L)
    (βy β : ℝ≥0) (hβy : βy < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℝ) (ha : 0 < a) (g : (Fin 6 → ℤ) → ℝ) (hg : ∀ x, 0 ≤ g x) (w : (Fin 6 → ℤ)) :
    let Ω := (Bond → Bool) × (Bond → Bool)
    let Transcript := List (Bond × Bool)
    let P : Measure Ω := (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
    let terminal := fun ω : Ω => cluster (fun e => ω.1 e || ω.2 e) w
    let discovered := fun (ω : Bond → Bool) (T : Transcript) =>
      cluster ω w ∪ {v : (Fin 6 → ℤ) | ∃ p ∈ T, p.2 = true ∧ ∃ u ∈ p.1.1, v ∈ cluster ω u}
    ∃ next : (Bond → Bool) → Transcript → Option Bond,
    ∃ far : (Bond → Bool) → Transcript → (Fin 6 → ℤ),
      let run := fun (ω : Ω) (n : ℕ) =>
        (fun T : Transcript => (next ω.1 T).elim T (fun e => T ++ [(e, ω.2 e)]))^[n] []
      let earlier := fun (ω : Ω) (i : ℕ) => cluster ω.1 (far ω.1 (run ω i))
      let Hg := fun C : Set (Fin 6 → ℤ) => ∑' v : C, g ((v : (Fin 6 → ℤ)) - w)
      let v := fun ω i => min (Hg (earlier ω i) / a) 1
      let X := fun (ω : Ω) i => (next ω.1 (run ω i)).elim 0 (fun e => if ω.2 e then (1 : ℝ) else 0)
      let p := 1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L))
      let Pn := fun (ω : Ω) (n : ℕ) => ∑ i ∈ Finset.range n,
        p * (next ω.1 (run ω i)).elim 0 (fun _ => (1 : ℝ)) * v ω i
      let Sn := fun (ω : Ω) (n : ℕ) => ∑ i ∈ Finset.range n, X ω i * v ω i
      (∀ T e, MeasurableSet {ω : Bond → Bool | next ω T = some e}) ∧
      (∀ T z, MeasurableSet {ω : Bond → Bool | far ω T = z}) ∧
      (∀ (T : Transcript) (e : Bond) (i : ℕ), ∀ A : Set (Bond → Bool), MeasurableSet A →
        let event := {ω : Ω | ω.1 ∈ A ∧ run ω i = T ∧ next ω.1 T = some e}
        P (event ∩ {ω | ω.2 e = true}) = ENNReal.ofReal p * P event) ∧
      (∀ᵐ ω ∂P,
        (∀ i e, next ω.1 (run ω i) = some e →
          0 < bondRate L e ∧ e ∉ (run ω i).map Prod.fst ∧
          ∃ u ∈ discovered ω.1 (run ω i),
            far ω.1 (run ω i) ∉ discovered ω.1 (run ω i) ∧
              e.1 = s(u, far ω.1 (run ω i))) ∧
        ∃ N : ℕ, next ω.1 (run ω N) = none ∧ discovered ω.1 (run ω N) = terminal ω ∧
          (∀ i < N, X ω i = 1 → earlier ω i ⊆ terminal ω) ∧
          (∀ i < N, ∀ j < N, i ≠ j → X ω i = 1 → X ω j = 1 →
            Disjoint (earlier ω i) (earlier ω j)) ∧
          a * (∑ i ∈ Finset.range N, X ω i * v ω i) ≤ Hg (terminal ω) ∧
          (∀ (e : Bond) u v, e.1 = s(u, v) → 0 < bondRate L e → u ∈ terminal ω →
            v ∉ terminal ω → (e, false) ∈ run ω N)) ∧
      (∀ u : ℝ, 1 ≤ u →
        P {ω | ∃ N : ℕ, next ω.1 (run ω N) = none ∧ u < Pn ω N / 2 - Sn ω N} ≤
          ENNReal.ofReal (Real.exp (1 - u) / a) *
            ∑' x : (Fin 6 → ℤ), twoPoint L β x * ENNReal.ofReal (g x)) ∧
      ∀ (C : Finset (Fin 6 → ℤ)) (A : Set (Bond → Bool)), MeasurableSet A →
        P {ω | terminal ω = (C : Set (Fin 6 → ℤ)) ∧ closeAt C ω.1 ∈ A} =
          P {ω | terminal ω = (C : Set (Fin 6 → ℤ))} *
            percolationMeasure L βy {ω | closeAt C ω ∈ A} := by
  intro Ω Transcript P terminal discovered
  obtain ⟨next, far, h1, h2, h3, h4, h5⟩ :=
    two_stage_cluster_exploration_transcript L hL βy β hβy hβ a ha g hg w
  refine ⟨next, far, ?_⟩
  intro run earlier Hg v X p Pn Sn
  refine ⟨h1, h2, h3, h4, ?_, h5⟩
  intro u hu
  have : IsProbabilityMeasure P := by
    change IsProbabilityMeasure ((percolationMeasure L βy).prod (percolationMeasure L (β - βy)))
    infer_instance
  have hp0 : 0 ≤ p := by
    have hJ : 0 ≤ entryJ L := by unfold entryJ; positivity
    have hb : (0 : ℝ) ≤ (β : ℝ) - (βy : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 hβy.le)
    have : Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    simp only [p]
    linarith
  have hp1 : p ≤ 1 := by
    simp only [p]
    linarith [Real.exp_pos (-(((β : ℝ) - (βy : ℝ)) * entryJ L))]
  let vS : (Bond → Bool) → Auxiliary218.Tr → ℝ := fun ω1 T =>
    min ((∑' x : cluster ω1 (far ω1 T), g ((x : Fin 6 → ℤ) - w)) / a) 1
  have hv0 : ∀ ω1 T, 0 ≤ vS ω1 T := fun ω1 T =>
    le_min (div_nonneg (tsum_nonneg fun _ => hg _) ha.le) zero_le_one
  have hv1 : ∀ ω1 T, vS ω1 T ≤ 1 := fun ω1 T => min_le_right _ _
  have hvm : ∀ T, Measurable fun ω1 => vS ω1 T := Auxiliary2455.measurable_vS a g hg w far h2
  have hfac : ∀ (T : Auxiliary218.Tr) (e : Bond) (i : ℕ) (A : Set (Bond → Bool)), MeasurableSet A →
      P ({ω : Auxiliary218.Om | ω.1 ∈ A ∧ Auxiliary218.runF next ω i = T ∧ next ω.1 T = some e} ∩
        {ω | ω.2 e = true}) =
        ENNReal.ofReal p * P {ω : Auxiliary218.Om | ω.1 ∈ A ∧ Auxiliary218.runF next ω i = T ∧ next ω.1 T = some e} :=
    fun T e i A hA => h3 T e i A hA
  have hPn : ∀ ω n, Pn ω n = Auxiliary2455.pSum vS p ω.1 (Auxiliary218.runF next ω n) := fun ω n =>
    Auxiliary2455.sum_eq_pSum next vS p ω n
  have hSn : ∀ ω n, Sn ω n = Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω n) := fun ω n =>
    Auxiliary2455.sum_eq_sSum next vS ω n
  let B : ℕ → Set Ω := fun N => {ω | next ω.1 (Auxiliary218.runF next ω N) = none ∧
    u < Auxiliary2455.pSum vS p ω.1 (Auxiliary218.runF next ω N) / 2 - Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω N)}
  have hsub : {ω : Ω | ∃ N : ℕ, next ω.1 (run ω N) = none ∧ u < Pn ω N / 2 - Sn ω N} ⊆
      ⋃ N, B N := by
    rintro ω ⟨N, hN1, hN2⟩
    rw [hPn, hSn] at hN2
    exact Set.mem_iUnion.2 ⟨N, hN1, hN2⟩
  have hmono : Monotone B := by
    refine monotone_nat_of_le_succ fun N ω hω => ?_
    obtain ⟨hN1, hN2⟩ := hω
    have hst : Auxiliary218.runF next ω (N + 1) = Auxiliary218.runF next ω N :=
      Auxiliary2455.runF_stable hN1 (Nat.le_succ N)
    refine ⟨?_, ?_⟩
    · rw [hst]
      exact hN1
    · rw [hst]
      exact hN2
  have hint : ∀ N, ∫⁻ ω, ENNReal.ofReal (Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω N)) ∂P ≤
      ENNReal.ofReal a⁻¹ * ∑' x : (Fin 6 → ℤ), twoPoint L β x * ENNReal.ofReal (g x) := by
    intro N
    calc ∫⁻ ω, ENNReal.ofReal (Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω N)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal a⁻¹ * ENNReal.ofReal (Hg (terminal ω)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [h4] with ω hω
          obtain ⟨-, N₀, hN₀, -, -, -, hS, -⟩ := hω
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle := Auxiliary2455.sSum_le_of_stop hv0 hN₀ N
          have heq : Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω N₀) =
              ∑ i ∈ Finset.range N₀, X ω i * v ω i := (Auxiliary2455.sum_eq_sSum next vS ω N₀).symm
          rw [le_inv_mul_iff₀ ha]
          calc a * Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω N)
              ≤ a * Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω N₀) :=
                mul_le_mul_of_nonneg_left hle ha.le
            _ ≤ Hg (terminal ω) := by rw [heq]; exact hS
      _ = ENNReal.ofReal a⁻¹ * ∫⁻ ω, ENNReal.ofReal (Hg (terminal ω)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          exact Auxiliary2455.lintegral_terminal_le L βy β hβy.le g hg w
  calc P {ω : Ω | ∃ N : ℕ, next ω.1 (run ω N) = none ∧ u < Pn ω N / 2 - Sn ω N}
      ≤ P (⋃ N, B N) := measure_mono hsub
    _ = ⨆ N, P (B N) := hmono.measure_iUnion
    _ ≤ _ := iSup_le fun N => ?_
  calc P (B N)
      ≤ P {ω : Auxiliary218.Om | u < Auxiliary2455.pSum vS p ω.1 (Auxiliary218.runF next ω N) / 2 -
          Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω N)} := measure_mono fun ω hω => hω.2
    _ ≤ ENNReal.ofReal (Real.exp (1 - u)) *
          ∫⁻ ω, ENNReal.ofReal (Auxiliary2455.sSum vS ω.1 (Auxiliary218.runF next ω N)) ∂P :=
        Auxiliary2455.tail_core P hp0 hp1 h1 hfac hvm hv0 hv1 u hu N
    _ ≤ ENNReal.ofReal (Real.exp (1 - u)) *
          (ENNReal.ofReal a⁻¹ * ∑' x : (Fin 6 → ℤ), twoPoint L β x * ENNReal.ofReal (g x)) := by
        gcongr
        exact hint N
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, div_eq_mul_inv]

end Z6
