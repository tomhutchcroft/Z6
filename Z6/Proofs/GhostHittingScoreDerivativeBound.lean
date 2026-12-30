module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.GhostHittingScoreDerivativeBoundAux

/-! # Ghost hitting and the exploration score -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary110

set_option linter.unusedVariables false in
theorem ghost_hitting_score_derivative_bound_of_inputs
    (h_exploration_score : ∀ (L : ℕ) (hL : 1 ≤ L),
      (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
          (Y : List (Bond × Bool) → ℝ),
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
          (T.map fun p => if p.2 = true then
              bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                (1 - Real.exp (-(b * bondRate L p.1)))
            else -bondRate L p.1).sum
        (∀ ω, next (run ω N) = none) →
        (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
        (∀ ω m e, next (run ω m) = some e →
          ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
        (∃ C, ∀ T, |Y T| ≤ C) →
        ∀ β : ℝ, 0 < β →
          HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
            (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
          ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
          ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
            β⁻¹ ^ 2 *
              ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → (β : ℝ) ≤ flowB L β)
    (h_ghost_pivotal_factorial_recursion :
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
        (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
          mj 0 U u = (percolationMeasure L β).prod marks {p | hit p.1 p.2 U u}) ∧
          ∀ (j : ℕ), 1 ≤ j → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
            mj j U u =
              ∑' A : Finset (Fin 6 → ℤ),
                percolationMeasure L β {ω | clusterOff U ω u = (A : Set (Fin 6 → ℤ))} *
                ENNReal.ofReal ((1 - (h : ℝ)) ^ A.card) *
                ∑' v : {v : Fin 6 → ℤ // v ∉ U ∪ A},
                  ENNReal.ofReal (attachWeight L A v) * mj (j - 1) (U ∪ A) v)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2)
    (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (n N : ℕ)
    (next : ((Fin 6 → ℤ) → Bool) → List (Bond × Bool) → Option Bond) :
    let marks : Measure ((Fin 6 → ℤ) → Bool) :=
      Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
    let box : ℕ → Set (Fin 6 → ℤ) := fun n => {x | ∀ i, |x i| ≤ (n : ℤ)}
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      if ∀ x ∈ e.1, x ∈ box n then ω e else false
    let hitBox : ℕ → (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Prop :=
      fun n ω η => u ∈ box n ∧ ∃ v ∈ clusterOff U (cfg n ω) u, η v = true
    let massBox : ℕ → ℝ≥0 → ℝ := fun n b =>
      ((percolationMeasure L b).prod marks {p | hitBox n p.1 p.2}).toReal
    let run : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → ℕ → List (Bond × Bool) :=
      fun ω η m =>
        (fun T : List (Bond × Bool) =>
          (next η T).elim T fun e => T ++ [(e, closeAt U (cfg n ω) e)])^[m] []
    let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
      insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
    let score : List (Bond × Bool) → ℝ := fun T =>
      (T.map fun p => if p.2 = true then
        bondRate L p.1 * Real.exp (-((β : ℝ) * bondRate L p.1)) /
          (1 - Real.exp (-((β : ℝ) * bondRate L p.1)))
        else -bondRate L p.1).sum
    u ∈ box n → u ∉ U →
    (∀ η η' T, (∀ x ∈ box n, η x = η' x) → next η T = next η' T) →
    (∀ ω η, next η (run ω η N) = none) →
    (∀ ω η m e, next η (run ω η m) = some e →
      e ∉ (run ω η m).map Prod.fst ∧
      (∀ x ∈ e.1, x ∈ box n ∧ x ∉ U) ∧
      ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω η m) ∧ w ∉ disc (run ω η m)) →
    (∀ ω η m, (∃ v ∈ disc (run ω η m), η v = true) → next η (run ω η m) = none) →
    (∀ ω η, hitBox n ω η ↔ ∃ v ∈ disc (run ω η N), η v = true) →
    (∀ ω η η' m, (∀ v ∈ disc (run ω η m), η v = η' v) →
      run ω η' m = run ω η m ∧ next η' (run ω η' m) = next η (run ω η m)) →
    let μ := (percolationMeasure L β).prod marks
    let m := massBox n β
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let m₁ := a * (∫⁻ p in {p | hitBox n p.1 p.2},
        (({e : Bond | closeAt U (cfg n p.1) e = true ∧
            ¬ ∃ v ∈ clusterOff U (Function.update (cfg n p.1) e false) u, p.2 v = true} :
              Set Bond).ncard : ℝ≥0∞) ∂μ).toReal
    let scoreSq : ((Bond → Bool) × ((Fin 6 → ℤ) → Bool)) → ℝ :=
      fun p => (score (run p.1 p.2 N)) ^ 2
    Integrable scoreSq μ ∧
      HasDerivAt (fun b : ℝ => massBox n b.toNNReal) m₁ (β : ℝ) ∧
      m₁ ≤ Real.sqrt (∫ p, scoreSq p ∂μ) * Real.sqrt (m * (1 - m)) ∧
      Real.sqrt (∫ p, scoreSq p ∂μ) * Real.sqrt (m * (1 - m)) ≤
        m / ((β : ℝ) * Real.sqrt (h : ℝ)) := by
  classical
  intro marks box cfg hitBox massBox run disc score hu huU hnext hstop hquery hmarked hhit hlocal
    μ m a m₁ scoreSq
  let B := box n
  let K : Set Bond := {e | ∀ x ∈ e.1, x ∈ B}
  have hB : B.Finite := box_finite n
  have hK := internal_bonds_finite hB
  let F := hK.toFinset
  let C (p : Sample) := closeAt U (cfg n p.1)
  let T (p : Sample) := run p.1 p.2 N
  let A : Set Sample := {p | hitBox n p.1 p.2}
  let Aη (η : Marks) : Set Config := {ω | (ω, η) ∈ A}
  let I := A.indicator (1 : Sample → ℝ)
  let S (p : Sample) := score (T p)
  let D (p : Sample) := disc (T p)
  let X (p : Sample) := ((D p).ncard : ℝ)
  have hbr : 0 < (β : ℝ) := NNReal.coe_pos.mpr hβ
  have hcfg (ω : Config) (e : Bond) :
      cfg n ω e = if e ∈ K then ω e else false := rfl
  have hallowed (ω : Config) (e : Bond) (he : e ∈ K) (hU : ∀ x ∈ e.1, x ∉ U) :
      closeAt U (cfg n ω) e = ω e := by
    simp only [closeAt, hcfg, he, ite_true]
    have hd : ¬ ∃ x ∈ U, x ∈ e.1 := fun ⟨x, hxU, hxe⟩ => hU x hxe hxU
    simp only [hd, ite_false]
  have hrun (ω τ : Config) (η θ : Marks) (hω : EqOn ω τ K) (hη : EqOn η θ B) :
      T (ω, η) = T (τ, θ) := by
    apply explore_congr (fun j => hnext η θ _ hη) (fun j e he => ?_) N
    have heK : e ∈ K := fun x hx => ((hquery ω η j e he).2.1 x hx).1
    have heU : ∀ x ∈ e.1, x ∉ U := fun x hx => ((hquery ω η j e he).2.1 x hx).2
    rw [hallowed ω e heK heU, hallowed τ e heK heU, hω heK]
  have hraw (ω : Config) (η : Marks) (j : ℕ) :
      run ω η j = explore next ω η j :=
    explore_congr (fun _ => rfl) (fun k e he =>
      hallowed ω e (fun x hx => ((hquery ω η k e he).2.1 x hx).1)
        (fun x hx => ((hquery ω η k e he).2.1 x hx).2)) j
  have hdisc (ω : Config) := discovery B u hu next (closeAt U (cfg n ω))
    (fun η j e he => ⟨fun x hx => ((hquery ω η j e he).2.1 x hx).1, (hquery ω η j e he).2.2⟩)
    (hmarked ω) (hlocal ω)
  have hAdep (p q : Sample) (hω : EqOn p.1 q.1 K) (hη : EqOn p.2 q.2 B) :
      p ∈ A ↔ q ∈ A := by
    have hT : T p = T q := hrun p.1 q.1 p.2 q.2 hω hη
    change hitBox n p.1 p.2 ↔ hitBox n q.1 q.2
    rw [hhit, hhit]
    change (∃ v ∈ D p, p.2 v = true) ↔ ∃ v ∈ D q, q.2 v = true
    have hD : D p = D q := congrArg disc hT
    rw [← hD]
    exact exists_congr fun v => and_congr_right fun hv => by
      have hvB : v ∈ B := ((hdisc p.1).1 p.2 N).1 hv
      rw [hη hvB]
  have hA := finite_event hK hB hAdep
  have hS := finite_coordinates hK hB S (fun p q hω hη =>
    congrArg score (hrun p.1 q.1 p.2 q.2 hω hη))
  have hX := finite_coordinates hK hB X (fun p q hω hη =>
    congrArg (fun t => ((disc t).ncard : ℝ)) (hrun p.1 q.1 p.2 q.2 hω hη))
  have hSq := finite_coordinates hK hB scoreSq (fun p q hω hη =>
    congrArg (fun t => (score t) ^ 2) (hrun p.1 q.1 p.2 q.2 hω hη))
  have hIi {b : ℝ≥0} : Integrable I ((percolationMeasure L b).prod marks) :=
    (integrable_const _).indicator hA
  have hIX (b : ℝ≥0) : (∫ p, I p ∂(percolationMeasure L b).prod marks) = massBox n b :=
    integral_indicator_one hA
  have hScore (η : Marks) :
      HasDerivAt (fun b : ℝ => ∫ ω, I (ω, η) ∂percolationMeasure L b.toNNReal)
        (∫ ω, I (ω, η) * S (ω, η) ∂percolationMeasure L β) (β : ℝ) ∧
      (∫ ω, S (ω, η) ∂percolationMeasure L β) = 0 ∧
      (∫ ω, scoreSq (ω, η) ∂percolationMeasure L β) ≤
        (β : ℝ)⁻¹ ^ 2 * ∫ ω, X (ω, η) - 1 ∂percolationMeasure L β := by
    let Y (t : Transcript) : ℝ := if ∃ v ∈ disc t, η v = true then 1 else 0
    have hYi (ω : Config) : Y (run ω η N) = I (ω, η) := by
      simp only [Y, I, Set.indicator_apply, Pi.one_apply, ← hhit]
      rfl
    have hY : ∃ C, ∀ t, |Y t| ≤ C := by
      refine ⟨1, fun t => ?_⟩
      dsimp only [Y]
      split_ifs <;> norm_num
    have hstop' (ω : Config) : next η (explore next ω η N) = none := by
      rw [← hraw]
      exact hstop ω η
    have hfresh' (ω : Config) (j : ℕ) (e : Bond) :
        next η (explore next ω η j) = some e → e ∉ (explore next ω η j).map Prod.fst := by
      rw [← hraw]
      exact fun he => (hquery ω η j e he).1
    have hquery' (ω : Config) (j : ℕ) (e : Bond) :
        next η (explore next ω η j) = some e →
          ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (explore next ω η j) ∧
            w ∉ disc (explore next ω η j) := by
      rw [← hraw]
      exact fun he => (hquery ω η j e he).2.2
    have hs := (h_exploration_score L hL).1 u (next η) N Y
      hstop' hfresh' hquery' hY (β : ℝ) hbr
    simp only [Real.toNNReal_coe] at hs
    change HasDerivAt (fun b : ℝ => ∫ ω, Y (explore next ω η N) ∂percolationMeasure L b.toNNReal)
        (∫ ω, Y (explore next ω η N) * score (explore next ω η N) ∂percolationMeasure L β)
        (β : ℝ) ∧
      (∫ ω, score (explore next ω η N) ∂percolationMeasure L β) = 0 ∧
      (∫ ω, score (explore next ω η N) ^ 2 ∂percolationMeasure L β) ≤
        (β : ℝ)⁻¹ ^ 2 * ∫ ω, ((disc (explore next ω η N)).ncard : ℝ) - 1
          ∂percolationMeasure L β at hs
    simpa only [← hraw, hYi] using hs
  have hIb : ∃ C, ∀ p, |I p| ≤ C := by
    refine ⟨1, fun p => ?_⟩
    by_cases hp : p ∈ A <;> simp [I, hp]
  have hId (p q : Sample) (hω : EqOn p.1 q.1 K) (hη : EqOn p.2 q.2 B) : I p = I q := by
    simp only [I, indicator_apply, hAdep p q hω hη, Pi.one_apply]
  have hIS := finite_coordinates hK hB (fun p => I p * S p) (fun p q hω hη => by
    rw [hId p q hω hη, show S p = S q from congrArg score (hrun p.1 q.1 p.2 q.2 hω hη)])
  have hsderiv : HasDerivAt (fun b : ℝ => massBox n b.toNNReal)
      (∫ p, I p * S p ∂μ) (β : ℝ) := by
    have hd := integral_bond_sections_deriv hB L marks I (fun p => I p * S p)
      (measurable_if_mem hA) hIS.1 hIb (bound_of_finite_range hIS.2)
      (fun ω η θ he => hId (ω, η) (ω, θ) (fun _ _ => rfl) he)
      (fun ω η θ he => by
        rw [hId (ω, η) (ω, θ) (fun _ _ => rfl) he,
          show S (ω, η) = S (ω, θ) from congrArg score (hrun ω ω η θ (fun _ _ => rfl) he)])
      (β : ℝ) (fun η => by simpa only [Real.toNNReal_coe] using (hScore η).1)
    simpa only [hIX, Real.toNNReal_coe] using hd
  have hSi : Integrable S μ := integrable_bounded hS.1 (bound_of_finite_range hS.2)
  have hSqi : Integrable scoreSq μ := integrable_bounded hSq.1 (bound_of_finite_range hSq.2)
  have hXi : Integrable X μ := integrable_bounded hX.1 (bound_of_finite_range hX.2)
  have hs0 : (∫ p, S p ∂μ) = 0 := by
    rw [integral_prod_symm S hSi]
    simp only [(hScore _).2.1, integral_zero]
  have hvar : (∫ p, scoreSq p ∂μ) ≤
      (β : ℝ)⁻¹ ^ 2 * ((∫ p, X p ∂μ) - 1) := by
    have hH : Integrable (fun p => X p - 1) μ := hXi.sub (integrable_const (1 : ℝ))
    have hE : (∫ p, X p - 1 ∂μ) = (∫ p, X p ∂μ) - 1 := by
      rw [integral_sub hXi (integrable_const _)]
      simp
    rw [← hE, integral_prod_symm scoreSq hSqi, integral_prod_symm (fun p => X p - 1) hH,
      ← integral_const_mul]
    apply integral_mono hSqi.integral_prod_right (hH.integral_prod_right.const_mul _)
    exact fun η => (hScore η).2.2
  -- Conditioning on the bonds leaves each site's mark independent of its discovery.
  have hMean : m = (h : ℝ) * ∫ p, X p ∂μ := by
    let Bf := hB.toFinset
    have hBf : (Bf : Set Site) = B := hB.coe_toFinset
    have hMeas (v : Site) : MeasurableSet {p : Sample | v ∈ D p} := by
      apply finite_event hK hB
      intro p q hω hη
      change v ∈ D p ↔ v ∈ D q
      exact Iff.of_eq (congrArg (fun t => v ∈ disc t) (hrun p.1 q.1 p.2 q.2 hω hη))
    have hp (ω : Config) :
        (∫ η, I (ω, η) ∂marks) = (h : ℝ) * ∫ η, X (ω, η) ∂marks := by
      let Aω : Set Marks := {η | (ω, η) ∈ A}
      change (∫ η, Aω.indicator (1 : Marks → ℝ) η ∂bernoulliPi (fun _ : Site => h)) = _
      exact marked_discovery_mean Bf h (fun η => D (ω, η))
        (fun v => measurable_prodMk_left (x := ω) (hMeas v))
        (fun η => by rw [hBf]; exact ((hdisc ω).1 η N).1)
        (fun η => ((hdisc ω).1 η N).2)
        (fun η θ v => (hdisc ω).2 η θ v N)
        (A := Aω) (hhit ω)
    change massBox n β = _
    rw [← hIX β, integral_prod I hIi, integral_prod X hXi, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hp)
  have hXval : (∫ p, X p ∂μ) = m / (h : ℝ) :=
    (eq_div_iff hh.ne').2 (by rw [mul_comm, ← hMean])
  
  let J (p : Sample) : Set Bond := {e | C p e = true ∧
    ¬ ∃ v ∈ clusterOff U (Function.update (cfg n p.1) e false) u, p.2 v = true}
  let P (p : Sample) := if p ∈ A then J p else (∅ : Set Bond)
  let G (p : Sample) := a * ((P p).ncard : ℝ)
  have hF : (F : Set Bond) = K := hK.coe_toFinset
  have hclose (ω : Config) (e : Bond) :
      closeAt U (cfg n ω) e =
        if e ∈ K ∧ ¬ ∃ x ∈ U, x ∈ e.1 then ω e else false := by
    by_cases hU : ∃ x ∈ U, x ∈ e.1 <;> simp [closeAt, hcfg, hU]
  have hsubJ (p : Sample) : J p ⊆ (F : Set Bond) := by
    intro e he
    rw [hF]
    by_contra hn
    have he' : C p e = true := he.1
    simp [C, hclose, hn] at he'
  have hsubP (p : Sample) : P p ⊆ (F : Set Bond) := by
    by_cases hp : p ∈ A <;> simp [P, hp, hsubJ p]
  have hcut (ω : Config) (e : Bond) :
      cfg n (Function.update ω e false) = Function.update (cfg n ω) e false := by
    funext f
    by_cases he : f = e
    · subst f
      simp [hcfg]
    · simp [hcfg, Function.update_of_ne he]
  have hPiv (ω : Config) (η : Marks) (e : Bond) :
      e ∈ P (ω, η) ↔ ω ∈ PivotalEvent (Aη η) e ∩ coin e := by
    change _ ↔ (Function.update ω e true ∈ Aη η ∧ Function.update ω e false ∉ Aη η) ∧
      ω e = true
    by_cases he : e ∈ K ∧ ¬ ∃ x ∈ U, x ∈ e.1
    · by_cases hw : ω e = true
      · have hself : Function.update ω e true = ω := Function.update_eq_self_iff.2 hw.symm
        have hJ : e ∈ J (ω, η) ↔ Function.update ω e false ∉ Aη η := by
          change (closeAt U (cfg n ω) e = true ∧ _) ↔ ¬ hitBox n (Function.update ω e false) η
          simp [hclose, he, hw, hitBox, hu, hcut]
        rw [hself]
        by_cases hp : (ω, η) ∈ A <;> simp [P, hp, hJ, Aη, hw]
      · have hn : e ∉ J (ω, η) := by
          change ¬ (closeAt U (cfg n ω) e = true ∧ _)
          simp [hclose, he, hw]
        by_cases hp : (ω, η) ∈ A <;> simp [P, hp, hn, hw]
    · have hmask :
          closeAt U (cfg n (Function.update ω e true)) =
            closeAt U (cfg n (Function.update ω e false)) := by
        funext f
        by_cases hf : f = e
        · subst f; simp only [hclose, he, ite_false]
        · simp [hclose, Function.update_of_ne hf]
      have hsame : Function.update ω e true ∈ Aη η ↔ Function.update ω e false ∈ Aη η := by
        simp only [Aη, Set.mem_ofPred_eq, A, hitBox, clusterOff_of_notMem huU, hmask]
      have hn : e ∉ J (ω, η) := by
        change ¬ (closeAt U (cfg n ω) e = true ∧ _)
        rw [hclose]
        simp only [he, ite_false, Bool.false_eq_true, false_and, not_false_eq_true]
      by_cases hp : (ω, η) ∈ A <;> simp [P, hp, hn, hsame]
  have hPdep (p q : Sample) (hω : EqOn p.1 q.1 K) (hη : EqOn p.2 q.2 B) : P p = P q := by
    ext e
    by_cases he : e ∈ K
    · rw [show e ∈ P p ↔ _ from hPiv p.1 p.2 e, show e ∈ P q ↔ _ from hPiv q.1 q.2 e]
      have hcutdep (b : Bool) : EqOn (Function.update p.1 e b) (Function.update q.1 e b) K := by
        intro f hf
        by_cases he : f = e
        · subst f; simp
        · simp [Function.update_of_ne he, hω hf]
      change ((Function.update p.1 e true, p.2) ∈ A ∧
          (Function.update p.1 e false, p.2) ∉ A) ∧ p.1 e = true ↔
        ((Function.update q.1 e true, q.2) ∈ A ∧
          (Function.update q.1 e false, q.2) ∉ A) ∧ q.1 e = true
      exact and_congr (and_congr (hAdep _ _ (hcutdep true) hη)
        (not_congr (hAdep _ _ (hcutdep false) hη))) (by rw [hω he])
    · have hn (r : Sample) : e ∉ P r := by
        intro hp
        exact he (hF ▸ hsubP r hp)
      exact iff_of_false (hn p) (hn q)
  have hG := finite_coordinates hK hB G (fun p q hω hη => by
    dsimp only [G]
    rw [hPdep p q hω hη])
  have hPcount := (finite_coordinates hK hB (fun p => ((P p).ncard : ℝ≥0∞))
    (fun p q hω hη => by rw [hPdep p q hω hη])).1
  have hGval : (∫ p, G p ∂μ) = m₁ := by
    have hr := integral_toReal (μ := μ) hPcount.aemeasurable
      (ae_of_all _ fun p => ENNReal.natCast_lt_top (P p).ncard)
    have hpoint (p : Sample) :
        ((P p).ncard : ℝ≥0∞) = A.indicator (fun q => ((J q).ncard : ℝ≥0∞)) p := by
      by_cases hp : p ∈ A <;> simp [P, hp]
    rw [show (∫ p, G p ∂μ) = a * ∫ p, ((P p).ncard : ℝ) ∂μ from integral_const_mul _ _]
    simp only [ENNReal.toReal_natCast] at hr
    rw [hr, lintegral_congr hpoint, lintegral_indicator hA]
  have hPderiv (η : Marks) :
      HasDerivAt (fun b : ℝ => ∫ ω, I (ω, η) ∂percolationMeasure L b.toNNReal)
        (∫ ω, G (ω, η) ∂percolationMeasure L β) (β : ℝ) := by
    have hUpr : IsUpperSet (Aη η) := by
      intro ω τ hle hω
      have hcfgLe : cfg n ω ≤ cfg n τ := by
        intro e
        by_cases he : e ∈ K <;> simp [hcfg, he, hle e]
      obtain ⟨hu', v, hv, hvmark⟩ := hω
      exact ⟨hu', v, ⟨hv.1, cluster_mono (monotone_closeAt U hcfgLe) u hv.2⟩, hvmark⟩
    have hdep (ω τ : Config) (he : ∀ e ∈ F, ω e = τ e) : ω ∈ Aη η ↔ τ ∈ Aη η :=
      hAdep (ω, η) (τ, η) (fun e heK => he e (show e ∈ (F : Set Bond) from hF.symm ▸ heK)) (fun _ _ => rfl)
    have hd := pivotal_deriv_open hL hβ F hUpr hdep
    have hmeAη : MeasurableSet (Aη η) := measurable_prodMk_right (y := η) hA
    have hIη (b : ℝ≥0) : (∫ ω, I (ω, η) ∂percolationMeasure L b) =
        (percolationMeasure L b).real (Aη η) := integral_indicator_one hmeAη
    have hSum (ω : Config) :
        G (ω, η) = a * ∑ e ∈ F,
          (PivotalEvent (Aη η) e ∩ coin e).indicator (1 : Config → ℝ) ω := by
      dsimp only [G]
      rw [ncard_eq_sum_indicator F (P (ω, η)) (hsubP (ω, η))]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by simp only [indicator_apply, hPiv, Pi.one_apply]
    have hme (e : Bond) : MeasurableSet (PivotalEvent (Aη η) e ∩ coin e) :=
      (measurable_pivotal hmeAη e).inter (measurable_coin e)
    have hGη : (∫ ω, G (ω, η) ∂percolationMeasure L β) =
        a * ∑ e ∈ F, (percolationMeasure L β).real (PivotalEvent (Aη η) e ∩ coin e) := by
      let g (e : Bond) := (PivotalEvent (Aη η) e ∩ coin e).indicator (1 : Config → ℝ)
      have hg (e : Bond) (_ : e ∈ F) : Integrable (g e) (percolationMeasure L β) :=
        (integrable_const (1 : ℝ)).indicator (hme e)
      have heq (ω : Config) : G (ω, η) = a * ∑ e ∈ F, g e ω := hSum ω
      simp_rw [heq]
      rw [integral_const_mul, integral_finsetSum (f := g) F hg]
      simp_rw [g, integral_indicator_one (hme _)]
    simp_rw [hIη, hGη]
    exact hd
  have hmderiv : HasDerivAt (fun b : ℝ => massBox n b.toNNReal) m₁ (β : ℝ) := by
    have hd := integral_bond_sections_deriv hB L marks I G (measurable_if_mem hA) hG.1
      hIb (bound_of_finite_range hG.2)
      (fun ω η θ he => hId (ω, η) (ω, θ) (fun _ _ => rfl) he)
      (fun ω η θ he => by dsimp only [G]; rw [hPdep (ω, η) (ω, θ) (fun _ _ => rfl) he])
      (β : ℝ) (fun η => by simpa only [Real.toNNReal_coe] using hPderiv η)
    simp only [Real.toNNReal_coe] at hd
    change HasDerivAt _ (∫ p, G p ∂μ) (β : ℝ) at hd
    simpa only [hIX, hGval] using hd
  refine ⟨hSqi, hmderiv, ?_, ?_⟩
  · rw [hmderiv.unique hsderiv]
    exact centered_score_bound hA S hS.1 (bound_of_finite_range hS.2) hs0
  · rw [hXval] at hvar
    exact score_sqrt_bound hbr hh (measureReal_nonneg (μ := μ) (s := A))
      (measureReal_le_one (μ := μ) (s := A)) hvar

end Z6
