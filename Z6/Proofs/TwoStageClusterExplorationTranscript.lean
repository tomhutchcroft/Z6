module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Brackets

/-! # Two-stage cluster exploration transcript -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary218

/-! ### Independence of disjoint blocks of bonds -/

theorem indep_percolation (L : ℕ) (b : ℝ≥0) {S T : Set Bond} (hST : Disjoint S T)
    {U V : Set (Bond → Bool)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUd : ∀ ω ω' : Bond → Bool, (∀ e ∈ S, ω e = ω' e) → (ω ∈ U ↔ ω' ∈ U))
    (hVd : ∀ ω ω' : Bond → Bool, (∀ e ∈ T, ω e = ω' e) → (ω ∈ V ↔ ω' ∈ V)) :
    percolationMeasure L b (U ∩ V) = percolationMeasure L b U * percolationMeasure L b V := by
  classical
  have hind : ProbabilityTheory.iIndepFun (fun (e : Bond) (ω : Bond → Bool) => ω e)
      (percolationMeasure L b) := by
    unfold percolationMeasure
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : Bond) (x : Bool) => x)
      (fun _ => measurable_id)
  rw [ProbabilityTheory.iIndepFun_iff_iIndep (fun _ => inferInstance)] at hind
  set m : Bond → MeasurableSpace (Bond → Bool) :=
    fun e => (inferInstance : MeasurableSpace Bool).comap (fun ω : Bond → Bool => ω e) with hm
  have hle : ∀ e, m e ≤ (inferInstance : MeasurableSpace (Bond → Bool)) := fun e =>
    (measurable_pi_apply e).comap_le
  have hI := ProbabilityTheory.indep_iSup_of_disjoint hle hind hST
  rw [ProbabilityTheory.Indep_iff] at hI
  have hmeas : ∀ R : Set Bond, ∀ W : Set (Bond → Bool), MeasurableSet W →
      (∀ ω ω' : Bond → Bool, (∀ e ∈ R, ω e = ω' e) → (ω ∈ W ↔ ω' ∈ W)) →
      MeasurableSet[⨆ i ∈ R, m i] W := by
    intro R W hW hWd
    let mask : (Bond → Bool) → (Bond → Bool) := fun ω e => if e ∈ R then ω e else false
    have hmask : Measurable[⨆ i ∈ R, m i, _] mask := by
      refine @measurable_pi_iff _ _ _ (⨆ i ∈ R, m i) _ _ |>.2 fun e => ?_
      by_cases he : e ∈ R
      · simp only [mask, he, ite_true]
        exact Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ R) => m i) e he)
      · simp only [mask, he, ite_false]
        exact @measurable_const _ _ _ (⨆ i ∈ R, m i) _
    have : W = mask ⁻¹' W := by
      ext ω
      exact hWd ω (mask ω) fun e he => by simp [mask, he]
    rw [this]
    exact hmask hW
  exact hI U V (hmeas S U hU hUd) (hmeas T V hV hVd)

/-! ### Rates and marginals -/

theorem bondRate_cases (L : ℕ) (e : Bond) : bondRate L e = 0 ∨ bondRate L e = entryJ L := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    rw [bondRate_mk, interaction_eq_ite]
    by_cases h : b - a ≠ 0 ∧ ∀ i, |(b - a) i| ≤ (L : ℤ)
    · exact Or.inr (by split_ifs <;> rfl)
    · exact Or.inl (by split_ifs with hh; exact absurd hh h; rfl)

theorem entryJ_nonneg' (L : ℕ) : 0 ≤ entryJ L := by
  unfold entryJ
  positivity

theorem bondRate_nonneg (L : ℕ) (e : Bond) : 0 ≤ bondRate L e := by
  rcases bondRate_cases L e with h | h
  · rw [h]
  · rw [h]; exact entryJ_nonneg' L

theorem bondRate_eq_entryJ {L : ℕ} {e : Bond} (h : 0 < bondRate L e) : bondRate L e = entryJ L := by
  rcases bondRate_cases L e with h' | h'
  · rw [h'] at h; exact absurd h (lt_irrefl _)
  · exact h'

theorem bondRate_eq_zero {L : ℕ} {e : Bond} (h : ¬ 0 < bondRate L e) : bondRate L e = 0 :=
  le_antisymm (not_lt.1 h) (bondRate_nonneg L e)

theorem percolation_eval_true (L : ℕ) (b : ℝ≥0) (e : Bond) :
    percolationMeasure L b {ω | ω e = true} =
      ENNReal.ofReal (1 - Real.exp (-((b : ℝ) * bondRate L e))) := by
  have h1 : {ω : Bond → Bool | ω e = true} = (fun ω : Bond → Bool => ω e) ⁻¹' {true} := rfl
  rw [h1]
  unfold percolationMeasure
  rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true),
    Measure.infinitePi_map_eval]
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
    (by simp) (by simp)]
  rw [ENNReal.ofReal_eq_coe_nnreal]
  rfl

/-! ### One-bond factorization -/

theorem factorization (L : ℕ) (βy β : ℝ≥0) (hβy : βy < β) (w : Site) (T : Tr) (e : Bond) (i : ℕ)
    (A : Set (Bond → Bool)) (hA : MeasurableSet A) :
    (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
        ({ω : Om | ω.1 ∈ A ∧ runF (nextF L w) ω i = T ∧ nextF L w ω.1 T = some e} ∩
          {ω | ω.2 e = true}) =
      ENNReal.ofReal (1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L))) *
        (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
          {ω : Om | ω.1 ∈ A ∧ runF (nextF L w) ω i = T ∧ nextF L w ω.1 T = some e} := by
  set μ1 := percolationMeasure L βy
  set μ2 := percolationMeasure L (β - βy)
  set ev : Set Om := {ω : Om | ω.1 ∈ A ∧ runF (nextF L w) ω i = T ∧ nextF L w ω.1 T = some e}
    with hev
  have hevm : MeasurableSet ev :=
    (measurable_fst hA).inter ((measurableSet_runF _ (measurableSet_nextF L w) i T).inter
      (measurable_fst (measurableSet_nextF L w T e)))
  have hVm : MeasurableSet {ω : Om | ω.2 e = true} :=
    (((measurable_pi_apply e).comp measurable_snd : Measurable fun ω : Om => ω.2 e)
      (measurableSet_singleton true))
  rw [Measure.prod_apply (hevm.inter hVm), Measure.prod_apply hevm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω1 => ?_
  by_cases hc : ω1 ∈ A ∧ nextF L w ω1 T = some e
  · obtain ⟨hr, hnot, -⟩ := nextF_spec hc.2
    set R : Set (Bond → Bool) := {ω2 | runF (nextF L w) (ω1, ω2) i = T} with hR
    have hsec : Prod.mk ω1 ⁻¹' ev = R := by
      ext ω2
      simp only [hev, mem_preimage, mem_ofPred_eq, hR]
      exact ⟨fun h => h.2.1, fun h => ⟨hc.1, h, hc.2⟩⟩
    have hsec' : Prod.mk ω1 ⁻¹' (ev ∩ {ω | ω.2 e = true}) = R ∩ {ω2 | ω2 e = true} := by
      rw [preimage_inter, hsec]
      rfl
    rw [hsec', hsec]
    have hRm : MeasurableSet R :=
      measurable_prodMk_left (measurableSet_runF _ (measurableSet_nextF L w) i T)
    have hVm' : MeasurableSet {ω2 : Bond → Bool | ω2 e = true} :=
      (measurable_pi_apply e : Measurable fun ω2 : Bond → Bool => ω2 e)
        (measurableSet_singleton true)
    have hRd : ∀ ω2 ω2' : Bond → Bool, (∀ e' ∈ ({e}ᶜ : Set Bond), ω2 e' = ω2' e') →
        (ω2 ∈ R ↔ ω2' ∈ R) := by
      have key : ∀ ω2 ω2' : Bond → Bool, (∀ e' ∈ ({e}ᶜ : Set Bond), ω2 e' = ω2' e') →
          ω2 ∈ R → ω2' ∈ R := by
        intro ω2 ω2' hag h
        simp only [hR, mem_ofPred_eq] at h ⊢
        have := runF_congr (nextF L w) (ω1, ω2) (ω1, ω2') rfl i (fun b hb => by
          rw [h] at hb
          exact hag b (fun hbe => hnot (by rw [← Set.mem_singleton_iff.1 hbe]; exact hb)))
        rw [this, h]
      exact fun ω2 ω2' hag => ⟨key ω2 ω2' hag, key ω2' ω2 fun e' he' => (hag e' he').symm⟩
    have hVd : ∀ ω2 ω2' : Bond → Bool, (∀ e' ∈ ({e} : Set Bond), ω2 e' = ω2' e') →
        (ω2 ∈ {ω2 : Bond → Bool | ω2 e = true} ↔ ω2' ∈ {ω2 : Bond → Bool | ω2 e = true}) := by
      intro ω2 ω2' hag
      have := hag e rfl
      simp only [mem_ofPred_eq, this]
    rw [indep_percolation L (β - βy) (S := ({e}ᶜ : Set Bond)) (T := {e})
      (disjoint_compl_left) hRm hVm' hRd hVd, percolation_eval_true, bondRate_eq_entryJ hr,
      NNReal.coe_sub hβy.le, mul_comm]
  · have hempty : Prod.mk ω1 ⁻¹' ev = ∅ := by
      ext ω2
      simp only [hev, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hc ⟨h.1, h.2.2⟩
    have hempty' : Prod.mk ω1 ⁻¹' (ev ∩ {ω | ω.2 e = true}) = ∅ := by
      rw [preimage_inter, hempty]; simp
    rw [hempty', hempty]
    simp

/-! ### The conditional law -/

theorem measurable_supC : Measurable supC := by
  refine measurable_pi_iff.2 fun e => ?_
  have h1 : Measurable fun ω : Om => ω.1 e := (measurable_pi_apply e).comp measurable_fst
  have h2 : Measurable fun ω : Om => ω.2 e := (measurable_pi_apply e).comp measurable_snd
  show Measurable fun ω : Om => ω.1 e || ω.2 e
  fun_prop

theorem terminal_factor (L : ℕ) (βy β : ℝ≥0) (w : Site) (C : Finset Site)
    (A : Set (Bond → Bool)) (hA : MeasurableSet A) :
    (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
        {ω : Om | cluster (supC ω) w = (C : Set Site) ∧ closeAt C ω.1 ∈ A} =
      (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
          {ω : Om | cluster (supC ω) w = (C : Set Site)} *
        percolationMeasure L βy {ω | closeAt C ω ∈ A} := by
  set μ1 := percolationMeasure L βy
  set μ2 := percolationMeasure L (β - βy)
  have hFm : MeasurableSet {ω : Om | cluster (supC ω) w = (C : Set Site)} :=
    (Bridge.measurable_cluster w).comp measurable_supC (measurableSet_singleton _)
  have hGm : MeasurableSet {ω : Bond → Bool | closeAt C ω ∈ A} := (measurable_closeAt C) hA
  by_cases hw : w ∈ C
  · have hGm' : MeasurableSet {ω : Om | closeAt C ω.1 ∈ A} :=
      (measurable_closeAt C |>.comp measurable_fst) hA
    have hset : {ω : Om | cluster (supC ω) w = (C : Set Site) ∧ closeAt C ω.1 ∈ A} =
        {ω : Om | cluster (supC ω) w = (C : Set Site)} ∩ {ω : Om | closeAt C ω.1 ∈ A} := rfl
    rw [hset, Measure.prod_apply_symm (hFm.inter hGm'), Measure.prod_apply_symm hFm,
      ← lintegral_mul_const' _ _ (measure_ne_top μ1 _)]
    refine lintegral_congr fun ω2 => ?_
    have hF1 : MeasurableSet {ω1 : Bond → Bool | cluster (supC (ω1, ω2)) w = (C : Set Site)} :=
      measurable_prodMk_right hFm
    have : (fun x : Bond → Bool => (x, ω2)) ⁻¹'
        ({ω : Om | cluster (supC ω) w = (C : Set Site)} ∩ {ω : Om | closeAt C ω.1 ∈ A}) =
        {ω1 : Bond → Bool | cluster (supC (ω1, ω2)) w = (C : Set Site)} ∩
          {ω | closeAt C ω ∈ A} := rfl
    rw [this]
    refine indep_percolation L βy (S := {e : Bond | ∃ a ∈ C, a ∈ e.1})
      (T := {e : Bond | ∃ a ∈ C, a ∈ e.1}ᶜ) disjoint_compl_right hF1 hGm ?_ ?_
    · intro ω ω' hag
      have := Auxiliary59.cluster_eq_of_agree_touching C w hw (supC (ω, ω2)) (supC (ω', ω2))
        (fun e he => by
          have := hag e he
          simp only [supC, this])
      exact this
    · intro ω ω' hag
      have : closeAt C ω = closeAt C ω' := by
        funext e
        by_cases h : ∃ a ∈ C, a ∈ e.1
        · simp only [closeAt, h, ite_true]
        · have := hag e h
          simp only [closeAt, h, ite_false, this]
      simp only [mem_ofPred_eq, this]
  · have hsub : {ω : Om | cluster (supC ω) w = (C : Set Site)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      apply hw
      have : w ∈ cluster (supC ω) w := mem_cluster_self _ _
      rw [h] at this
      exact_mod_cast this
    rw [hsub]
    have h2 : {ω : Om | cluster (supC ω) w = (C : Set Site) ∧ closeAt C ω.1 ∈ A} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      have : ω ∈ {ω : Om | cluster (supC ω) w = (C : Set Site)} := h.1
      rw [hsub] at this
      exact this
    rw [h2]
    simp

/-! ### Almost sure properties -/

theorem ae_good (L : ℕ) (βy β : ℝ≥0) (hβy : βy < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂(percolationMeasure L βy).prod (percolationMeasure L (β - βy)),
      (∀ z : Site, (cluster (supC ω) z).Finite) ∧ ∀ e : Bond, ω.2 e = true → 0 < bondRate L e := by
  set P := (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
  have hmap : P.map supC = percolationMeasure L β := Auxiliary59.superposition_law L βy β hβy.le
  have h1 : ∀ᵐ ω ∂P, ∀ z : Site, (cluster (supC ω) z).Finite := by
    refine ae_of_ae_map (p := fun x : Bond → Bool => ∀ z : Site, (cluster x z).Finite)
      measurable_supC.aemeasurable ?_
    rw [hmap]
    exact Auxiliary2965.ae_finite_clusters hβ
  have h2 : ∀ᵐ ω ∂P, ∀ e : Bond, ω.2 e = true → 0 < bondRate L e := by
    rw [ae_all_iff]
    intro e
    by_cases hr : 0 < bondRate L e
    · exact Eventually.of_forall fun _ _ => hr
    · have h0 : percolationMeasure L (β - βy) {ω | ω e = true} = 0 := by
        rw [percolation_eval_true, bondRate_eq_zero hr]
        simp
      have h3 : ∀ᵐ ω2 ∂percolationMeasure L (β - βy), ω2 e ≠ true := by
        rw [ae_iff]
        simpa using h0
      have h4 : ∀ᵐ ω ∂P, ω.2 e ≠ true :=
        (measurePreserving_snd (μ := percolationMeasure L βy)
          (ν := percolationMeasure L (β - βy))).quasiMeasurePreserving.ae
          (p := fun ω2 : Bond → Bool => ω2 e ≠ true) h3
      filter_upwards [h4] with ω hω h
      exact absurd h hω
  filter_upwards [h1, h2] with ω a b using ⟨a, b⟩

theorem X_eq_one {o : Option Bond} {ω2 : Bond → Bool}
    (h : o.elim (0 : ℝ) (fun e => if ω2 e then (1 : ℝ) else 0) = 1) :
    ∃ e, o = some e ∧ ω2 e = true := by
  cases o with
  | none => simp at h
  | some e =>
    refine ⟨e, rfl, ?_⟩
    by_contra hne
    simp [hne] at h

theorem X_cases (o : Option Bond) (ω2 : Bond → Bool) :
    o.elim (0 : ℝ) (fun e => if ω2 e then (1 : ℝ) else 0) = 0 ∨
      o.elim (0 : ℝ) (fun e => if ω2 e then (1 : ℝ) else 0) = 1 := by
  cases o with
  | none => simp
  | some e => by_cases h : ω2 e = true <;> simp [h]

end Auxiliary218

open Auxiliary218 in
/-- Conditional on the cluster-conditioning input, which is not needed by this proof. -/
theorem two_stage_cluster_exploration_transcript_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (L : ℕ) (hL : 1 ≤ L)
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
      ∀ (C : Finset (Fin 6 → ℤ)) (A : Set (Bond → Bool)), MeasurableSet A →
        P {ω | terminal ω = (C : Set (Fin 6 → ℤ)) ∧ closeAt C ω.1 ∈ A} =
          P {ω | terminal ω = (C : Set (Fin 6 → ℤ))} *
            percolationMeasure L βy {ω | closeAt C ω ∈ A} := by
  have _ := h_cluster_conditioning_indep
  have _ := hL
  intro Ω Transcript P terminal discovered
  refine ⟨nextF L w, farF L w, ?_⟩
  intro run earlier Hg v X p
  refine ⟨fun T e => measurableSet_nextF L w T e, fun T z => measurableSet_farF L w T z, ?_, ?_, ?_⟩
  · intro T e i A hA event
    exact factorization L βy β hβy w T e i A hA
  · filter_upwards [ae_good L βy β hβy hβ] with ω ⟨hfin, hpos⟩
    refine ⟨fun i e he => nextF_spec he, ?_⟩
    obtain ⟨N, hN⟩ := exists_stop L w ω (hfin w)
    refine ⟨N, hN, disc_eq_terminal L w ω hN hpos, ?_, ?_, ?_, tested_false L w ω hN hpos⟩
    · intro i _ hX
      obtain ⟨e, hn, ho⟩ := X_eq_one hX
      exact earlier_sub L w ω hn ho
    · intro i hi j hj hij hXi hXj
      obtain ⟨e, hn, ho⟩ := X_eq_one hXi
      obtain ⟨e', hn', ho'⟩ := X_eq_one hXj
      rcases lt_or_gt_of_ne hij with h | h
      · exact earlier_disjoint L w ω h hn ho hn'
      · exact (earlier_disjoint L w ω h hn' ho' hn).symm
    · exact sum_bound (fun x => g (x - w)) (fun x => hg _) a ha N (fun i => X ω i)
        (fun i => earlier ω i) (terminal ω) (hfin w)
        (fun i => X_cases _ _) (fun i _ hX => earlier_sub L w ω (X_eq_one hX).choose_spec.1
          (X_eq_one hX).choose_spec.2)
        (fun i hi j hj hij hXi hXj => by
          obtain ⟨e, hn, ho⟩ := X_eq_one hXi
          obtain ⟨e', hn', ho'⟩ := X_eq_one hXj
          rcases lt_or_gt_of_ne hij with h | h
          · exact earlier_disjoint L w ω h hn ho hn'
          · exact (earlier_disjoint L w ω h hn' ho' hn).symm)
  · intro C A hA
    exact terminal_factor L βy β w C A hA

end Z6

end
