module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Proofs.MarkedContactShortStretchMomentAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Spatial.PivotalPathSwitchingAux

/-! # Marked contact short stretch moments -/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private def shortStretch (ω : Config) (u v : Site) (m : ℕ) (R : ℝ) : Prop :=
  ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
    ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
      p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
      m ≤ ({e ∈ pivotalBonds ω u v |
        p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
          p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
      ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
        ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
          ℝ≥0∞) ≤ ENNReal.ofReal R

private theorem measurableSet_pivotal (u v : Site) (e : Bond) :
    MeasurableSet {ω : Config | e ∈ pivotalBonds ω u v} := by
  have hv : MeasurableSet {ω : Config | v ∈ cluster ω u} :=
    Bridge.measurable_cluster u (measurableSet_mem v)
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    (hv.inter (hv.preimage
      (show Measurable fun ω : Config => Function.update ω e false by fun_prop)).compl)

-- Fix a walk in the complete graph to express the event with countable unions.
private theorem measurableSet_shortStretch (u v : Site) (m : ℕ) (R : ℝ) :
    MeasurableSet {ω : Config | shortStretch ω u v m R} := by
  classical
  let G : SimpleGraph Site := ⊤
  have : Countable (G.Walk u v) := SimpleGraph.Walk.support_injective.countable
  let event (p : G.Walk u v) (e₁ e₂ : Bond) (w : Site) : Set Config :=
    {ω | p.IsPath ∧ (∀ e ∈ p.edges, e ∈ (TreeWitnesses.openGraph ω).edgeSet) ∧
      e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
      p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
      m ≤ ({e ∈ pivotalBonds ω u v |
        p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
          p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
      w ∈ e₁.1 ∧ w ∉ cluster (Function.update ω e₁ false) u ∧
      ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
        ℝ≥0∞) ≤ ENNReal.ofReal R}
  have heq : {ω : Config | shortStretch ω u v m R} =
      ⋃ p : G.Walk u v, ⋃ e₁ : Bond, ⋃ e₂ : Bond, ⋃ w : Site, event p e₁ e₂ w := by
    ext ω
    simp only [mem_iUnion, Set.mem_ofPred_eq, event, shortStretch]
    constructor
    · rintro ⟨p, hp, e₁, e₂, h₁, h₂, horder, hcard, w, hw, hcut, hsize⟩
      let q := p.transfer G (fun _ he => SimpleGraph.edgeSet_mono
        (show TreeWitnesses.openGraph ω ≤ G from le_top) (p.edges_subset_edgeSet he))
      have hq : q.edges = p.edges := SimpleGraph.Walk.edges_transfer _ _
      refine ⟨q, e₁, e₂, w, hp.transfer _, ?_, h₁, h₂, ?_, ?_, hw, hcut, hsize⟩
      · simpa only [hq] using (fun _ he => p.edges_subset_edgeSet he)
      · simpa only [hq] using horder
      · simpa only [hq] using hcard
    · rintro ⟨p, e₁, e₂, w, hp, hopen, h₁, h₂, horder, hcard, hw, hcut, hsize⟩
      let q := p.transfer (TreeWitnesses.openGraph ω) hopen
      have hq : q.edges = p.edges := SimpleGraph.Walk.edges_transfer _ _
      refine ⟨q, hp.transfer _, e₁, e₂, h₁, h₂, ?_, ?_, w, hw, hcut, hsize⟩
      · simpa only [hq] using horder
      · simpa only [hq] using hcard
  rw [heq]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun e₁ =>
    MeasurableSet.iUnion fun e₂ => MeasurableSet.iUnion fun w => ?_
  have hopen (e : Sym2 Site) : MeasurableSet {ω : Config | e ∈ (TreeWitnesses.openGraph ω).edgeSet} := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet]
      change MeasurableSet {ω : Config | TreeWitnesses.adj ω a b}
      have h (hab : a ≠ b) : MeasurableSet {ω : Config |
          ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ = true} := by
        let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
        change MeasurableSet ((fun ω : Config => ω e) ⁻¹' ({true} : Set Bool))
        exact (measurable_pi_apply e) (measurableSet_singleton true)
      convert MeasurableSet.iUnion h using 1
      ext ω
      simp [TreeWitnesses.adj]
  have hwalk : MeasurableSet {ω : Config | ∀ e ∈ p.edges,
      e ∈ (TreeWitnesses.openGraph ω).edgeSet} := by
    convert MeasurableSet.iInter (fun e : {e // e ∈ p.edges} => hopen e) using 1
    ext ω
    simp
  have hpivs : Measurable fun ω : Config =>
      ({e ∈ pivotalBonds ω u v |
        p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
          p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond) := by
    apply Measurable.of_mem
    intro e
    apply measurableSet_setOfPred.mp
    exact (measurableSet_pivotal u v e).inter (MeasurableSet.const _)
  have hcard : MeasurableSet {ω : Config | m ≤ ({e ∈ pivotalBonds ω u v |
      p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
        p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard} :=
    (measurable_ncard.comp hpivs) (measurableSet_Ici (a := m))
  have hcut : MeasurableSet {ω : Config | w ∉ cluster (Function.update ω e₁ false) u} :=
    ((Bridge.measurable_cluster u (measurableSet_mem w)).preimage
      (show Measurable fun ω : Config => Function.update ω e₁ false by fun_prop)).compl
  have hsize : MeasurableSet {ω : Config |
      ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
        ℝ≥0∞) ≤ ENNReal.ofReal R} :=
    (Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster w).comp
      (show Measurable fun ω : Config => Function.update (Function.update ω e₁ false) e₂ false
        by fun_prop))) measurableSet_Iic
  exact (MeasurableSet.const _).inter (hwalk.inter ((measurableSet_pivotal u v e₁).inter
    ((measurableSet_pivotal u v e₂).inter ((MeasurableSet.const _).inter
      (hcard.inter ((MeasurableSet.const _).inter (hcut.inter hsize)))))))

private noncomputable def offIntegral (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site)
    (f : Config → Site → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' w : clusterOff U ω u, f ω w ∂percolationMeasure L β

private theorem measurable_offSum (U : Finset Site) (u : Site) (f : Config → Site → ℝ≥0∞)
    (hf : ∀ w, Measurable (f · w)) :
    Measurable fun ω => ∑' w : clusterOff U ω u, f ω w := by
  simp_rw [tsum_subtype]
  exact Measurable.tsum fun w => (hf w).indicator (Auxiliary257.measurableSet_mem_clusterOff U u w)

private theorem offIntegral_cs (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site)
    (event : Config → Site → Prop) (he : ∀ w, MeasurableSet {ω | event ω w})
    (f : Config → Site → ℝ≥0∞) (hf : ∀ w, Measurable (f · w)) :
    (offIntegral L β U u (fun ω w => if event ω w then f ω w else 0) /
        susceptibility L β) ^ 2 ≤
      (offIntegral L β U u (fun ω w => if event ω w then 1 else 0) / susceptibility L β) *
      (offIntegral L β U u (fun ω w => f ω w ^ 2) / susceptibility L β) := by
  classical
  let W (w : Site) (ω : Config) : ℝ≥0∞ := if w ∈ clusterOff U ω u ∧ event ω w then 1 else 0
  have hW (w : Site) : Measurable (W w) :=
    Measurable.ite ((Auxiliary257.measurableSet_mem_clusterOff U u w).inter (he w))
      measurable_const measurable_const
  have hsum (g : Config → Site → ℝ≥0∞) (ω : Config) :
      (∑' w : clusterOff U ω u, if event ω w then g ω w else 0) =
        ∑' w, W w ω * g ω w := by
    rw [tsum_subtype (clusterOff U ω u) (fun w => if event ω w then g ω w else 0)]
    exact tsum_congr fun w => by
      by_cases hw : w ∈ clusterOff U ω u <;> by_cases hev : event ω w <;> simp [W, hw, hev]
  have key := Auxiliary301.cs_tsum (percolationMeasure L β) W (fun w ω => f ω w) hW hf
  have key' :
      offIntegral L β U u (fun ω w => if event ω w then f ω w else 0) ^ 2 ≤
        offIntegral L β U u (fun ω w => if event ω w then 1 else 0) *
        offIntegral L β U u (fun ω w => if event ω w then f ω w ^ 2 else 0) := by
    simp_rw [offIntegral, hsum f, hsum (fun _ _ => 1), hsum (fun ω w => f ω w ^ 2)]
    simpa only [mul_one] using key
  apply Auxiliary301.div_sq_le_mul_div
  refine key'.trans (mul_le_mul_right ?_ _)
  unfold offIntegral
  apply lintegral_mono
  intro ω
  exact tsum_le_tsum fun w => by dsimp only; split_ifs <;> simp

private theorem offIntegral_one_le (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site) :
    offIntegral L β U u (fun _ _ => 1) ≤ susceptibility L β := by
  unfold offIntegral
  simp_rw [ENNReal.tsum_set_one]
  by_cases hu : u ∈ U
  · simp [Auxiliary257.clusterOff_eq_empty_of_mem hu]
  · simpa only [offMoment, pow_one] using Auxiliary49.offMoment_one_le_susceptibility L β U u hu

private theorem shifted_power_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
  by_cases h : x ≤ 1
  · calc
      (1 + x) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 2 ^ k * (1 + x ^ k) := by
        rw [mul_add, mul_one]
        exact le_add_of_nonneg_right (by positivity)
  · calc
      (1 + x) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 2 ^ k * (1 + x ^ k) := by
        rw [mul_pow, mul_add, mul_one]
        exact le_add_of_nonneg_left (by positivity)

private theorem short_stretch_factors (r : ℕ) (G χ a m H D s b : ℝ)
    (hG : 0 < G) (hχ : 0 < χ) (ha : 0 < a) (hm : 0 < m)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hb : 0 ≤ b) (P V : ℝ≥0∞) :
    ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) * P ^ (1 / 2 : ℝ) *
      (((ENNReal.ofReal (H * Real.exp (-s)) *
          (ENNReal.ofReal χ / ENNReal.ofReal (a * m)) ^ 2) ^ (1 / 2 : ℝ)) *
        ((ENNReal.ofReal (D * b ^ (4 * r)) * V ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) =
    ENNReal.ofReal ((H ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) *
      G⁻¹ * b ^ r * (G * χ / a / m) ^ (1 / 2 : ℝ) * Real.exp (-(s / 4))) *
      P ^ (1 / 2 : ℝ) * V ^ (1 / 8 : ℝ) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hquarter : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hχam : 0 ≤ χ / (a * m) := by positivity
  have hratio : ((ENNReal.ofReal χ / ENNReal.ofReal (a * m)) ^ 2) ^ (1 / 4 : ℝ) =
      ENNReal.ofReal ((χ / (a * m)) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_div_of_pos (mul_pos ha hm), ← ENNReal.rpow_natCast_mul,
      show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg hχam hhalf]
  have hsplit : G ^ (-(1 / 2) : ℝ) * (χ / (a * m)) ^ (1 / 2 : ℝ) =
      G⁻¹ * (G * χ / a / m) ^ (1 / 2 : ℝ) := by
    rw [show G * χ / a / m = G * (χ / (a * m)) by ring,
      Real.mul_rpow hG.le hχam, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hG]
    norm_num
  have hbpow : (b ^ (4 * r)) ^ (1 / 4 : ℝ) = b ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num]
  rw [hratio, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hH (Real.exp_pos _).le) hquarter,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD (pow_nonneg hb _)) hquarter,
    Real.mul_rpow hH (Real.exp_pos _).le, Real.mul_rpow hD (pow_nonneg hb _), hbpow,
    ← Real.exp_mul, show -s * (1 / 4 : ℝ) = -(s / 4) by ring]
  rw [show (H ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) * G⁻¹ * b ^ r *
      (G * χ / a / m) ^ (1 / 2 : ℝ) * Real.exp (-(s / 4)) =
      (H ^ (1 / 4 : ℝ) * Real.exp (-(s / 4))) * (D ^ (1 / 4 : ℝ) * b ^ r) *
        (G⁻¹ * (G * χ / a / m) ^ (1 / 2 : ℝ)) by ring, ← hsplit]
  simp (disch := positivity) only [ENNReal.ofReal_mul]
  ac_rfl

set_option linter.unusedVariables false in
/-- The marked measure is evaluated by exposing `C` first, summing out its volume vertex and its
endpoints of the ordered contact bonds via `attachWeight`, and keeping the exterior configuration,
the contact ends in `A`, and its volume vertex `w`. The short-stretch event uses the two closing
bonds and the intervening component from the pivotal-tail statement. -/
theorem marked_contact_short_stretch_moment_of_inputs
    (h_marked_contact_test_bound : ∀ (j : ℕ) (hj : 1 ≤ j)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ν (j : ℕ)
              (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
                (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
              (C.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' A : clustersOff C ω,
                  ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                    (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                      ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
                ∂percolationMeasure L β) C) /
              ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
          ν j (fun _ _ _ _ => 1) = pair (fun A C => Y A C ^ j) ∧
            ∀ (i : Fin (j + 1))
              (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ)
              (hF : ∀ A u w, Measurable fun ω => F ω A u w),
              let Φ₂ := ⨆ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
                (∫⁻ ω, ∑' w : clusterOff U ω u,
                  ENNReal.ofReal (F (closeAt U ω) (clusterOff U ω u) u w ^ 2)
                    ∂percolationMeasure L β) /
                  susceptibility L β
              let bound := ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) *
                (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) * Φ₂ ^ (1 / 2 : ℝ)
              (Φ₂ < ⊤ → ν j (fun ω A u w => ENNReal.ofReal |F ω A (u i) w|) < ⊤) ∧
                ν j (fun ω A u w => ENNReal.ofReal (F ω A (u i) w)) ≤
                  ν j (fun ω A u w => ENNReal.ofReal (-F ω A (u i) w)) + bound)
    (h_pivotal_short_stretch_bound : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
            p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
            m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
              ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2)
    (h_pivotal_volume_moment_bound : ∀ (j : ℕ) (hj : 1 ≤ j),
      ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let z := volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
        (∫⁻ ω, ∑' v : clusterOff U ω u,
            ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
              ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
            (1 + z) ^ (1 / 2 : ℝ))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
          ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω u v |
                p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                  p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal R
        ∀ (j : ℕ), 1 ≤ j → ∀ (i : Fin (j + 1)) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          ν j (fun ω _ u w =>
              if E ω (u i) w m R then
                ENNReal.ofReal ((1 + (pivotalDist ω (u i) w : ℝ) / nχ) ^ r) else 0) ≤
            ENNReal.ofReal (C₁ * G⁻¹ * (1 + flowB L β) ^ r *
              (nχ / (m : ℝ)) ^ (1 / 2 : ℝ) *
              Real.exp (-((β : ℝ) * a * (m : ℝ) / (32 * Real.sqrt R)))) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
              (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ) := by
  -- The direct contact estimate supplies the bound at every j with one range threshold.
  clear h_marked_contact_test_bound hδ
  let k := 4 * r
  obtain ⟨C, hC⟩ := h_pivotal_volume_moment_bound k (by dsimp [k]; omega)
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, hwindow⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let H : ℝ := 128 * Real.exp 1
  let D : ℝ := 2 ^ k * (1 + max C 0 * 2 ^ k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ), max 1 L₀, ?_⟩
  intro L hL T history β hβ hentry hT G χ pair Y Z z ν a nχ E j hj i m R hm hR
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hentry' : entryS0 L / 2 ≤ flowTime L β := by
    have hs : 0 ≤ entryS0 L := by rw [entryS0]; positivity
    exact (by linarith : entryS0 L / 2 ≤ entryS0 L).trans hentry
  have hβhalf := ((hwindow L ((le_max_right _ _).trans hL) T history).2.2 β hβ hentry' hT).1
  have hβr : 0 < (β : ℝ) := by linarith
  have hβnn : 0 < β := NNReal.coe_pos.mp hβr
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < G := Auxiliary243.flowG_pos hL₁ hβ
  have hχ : 0 < χ := chiReal_pos hsub
  have ha : 0 < a :=
    div_pos (entryJ_pos hL₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβr (entryJ_pos hL₁))))
  have hnχ : 0 < nχ := div_pos (mul_pos hG hχ) ha
  have hζ : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal hsub)
  have hmr : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let q := susceptibility L β
  have hq : q = ENNReal.ofReal χ := by
    dsimp only [q, χ]
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hq₀ : q ≠ 0 := hq ▸ ENNReal.ofReal_ne_zero_iff.mpr hχ
  have hqt : q ≠ ⊤ := (susceptibility_lt_top hβ).ne
  let B := flowB L β
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) hG.le
  let V := 1 + z (4 * r + 2)
  have hV : 1 ≤ V := le_add_of_nonneg_right zero_le
  have hVhalf : 1 ≤ V ^ (1 / 2 : ℝ) := ENNReal.one_le_rpow hV (by norm_num)
  let scale := ((β : ℝ) * (G * χ))⁻¹
  have hscale : 0 ≤ scale := inv_nonneg.mpr (mul_nonneg hβr.le (mul_nonneg hG.le hχ.le))
  have hscale_eq : scale * Real.sqrt (zetaReal L β) = B / (β : ℝ) := by
    dsimp only [scale, B]
    rw [flowB, flowV, Real.sqrt_div hζ, Real.sqrt_sq hχ.le]
    change ((β : ℝ) * (G * χ))⁻¹ * Real.sqrt (zetaReal L β) =
      Real.sqrt (zetaReal L β) / χ / G / (β : ℝ)
    rw [div_div, div_div, ← div_eq_inv_mul]
    congr 1
    ring
  have hscale_le : scale * Real.sqrt (zetaReal L β) ≤ 2 * B := by
    rw [hscale_eq, div_le_iff₀ hβr]
    nlinarith only [mul_nonneg hB (sub_nonneg.mpr hβhalf)]
  have hζpow : zetaReal L β ^ ((k : ℝ) / 2) = Real.sqrt (zetaReal L β) ^ k := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hζ]
    congr 1
    ring
  let C' := max C 0 * (2 * B) ^ k
  have hC' : 0 ≤ C' := mul_nonneg (le_max_right _ _) (pow_nonneg (by positivity) _)
  have hcoeff : scale ^ k * (C * zetaReal L β ^ ((k : ℝ) / 2)) ≤ C' := by
    calc
      _ ≤ scale ^ k * (max C 0 * zetaReal L β ^ ((k : ℝ) / 2)) := by
        gcongr
        exact le_max_left _ _
      _ = max C 0 * (scale * Real.sqrt (zetaReal L β)) ^ k := by
        rw [hζpow, mul_pow]
        ring
      _ ≤ C' := by dsimp only [C']; gcongr
  let x (ω : Config) (u w : Site) := (pivotalDist ω u w : ℝ) / nχ
  have hx (ω : Config) (u w : Site) : 0 ≤ x ω u w := by dsimp [x]; positivity
  have hxmeas (u w : Site) : Measurable (fun ω => x ω u w) :=
    (measurable_from_nat (f := fun k : ℕ => (k : ℝ) / nχ)).comp
      (Auxiliary107.pivotalDist_measurable u w)
  have hscaled (U : Finset Site) (u : Site) :
      offIntegral L β U u (fun ω w => ENNReal.ofReal (x (closeAt U ω) u w ^ k)) ≤
        ENNReal.ofReal C' * q * V ^ (1 / 2 : ℝ) := by
    have hsplit (ω : Config) (w : Site) :
        ENNReal.ofReal (x ω u w ^ k) = ENNReal.ofReal (scale ^ k) *
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist ω u w) ^ k) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hscale _), ← mul_pow]
      congr 2
      dsimp only [x, nχ, scale]
      field_simp [hG.ne', hχ.ne', ha.ne', hβr.ne']
    have hzindex : 4 * r + 2 - 1 = k + 1 := by simp [k]
    have hvol :
        (∫⁻ ω, ∑' w : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u w) ^ k)
          ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ ((k : ℝ) / 2)) * q * V ^ (1 / 2 : ℝ) := by
      simpa only [q, V, z, Z, hzindex] using hC L hL₁ β hβnn U u hβ
    simp_rw [offIntegral, hsplit, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hvol _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hscale _)]
    gcongr
  let moment := ENNReal.ofReal (D * (1 + B) ^ k) * V ^ (1 / 2 : ℝ)
  have hshifted (U : Finset Site) (u : Site) :
      offIntegral L β U u (fun ω w => ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ k)) ≤
        q * moment := by
    let f (ω : Config) (w : Site) := ENNReal.ofReal (x (closeAt U ω) u w ^ k)
    have hsplit :
        offIntegral L β U u (fun ω w => ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ k)) ≤
          ENNReal.ofReal (2 ^ k) *
            (offIntegral L β U u (fun _ _ => 1) + offIntegral L β U u f) := by
      unfold offIntegral
      rw [← lintegral_add_left (measurable_offSum U u _ (fun _ => measurable_const)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← tsum_add, ← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro w
      dsimp only [f]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (pow_nonneg (hx _ _ _) _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (shifted_power_le k (hx _ _ _))
    have hC'le : C' ≤ max C 0 * 2 ^ k * (1 + B) ^ k := by
      rw [mul_assoc, ← mul_pow]
      dsimp only [C']
      gcongr
      linarith
    have hDle : 2 ^ k * (1 + C') ≤ D * (1 + B) ^ k := by
      dsimp only [D]
      rw [mul_assoc, add_mul, one_mul]
      have hBpow : 1 ≤ (1 + B) ^ k := one_le_pow₀ (by linarith)
      gcongr
    calc
      _ ≤ ENNReal.ofReal (2 ^ k) *
          (q + ENNReal.ofReal C' * q * V ^ (1 / 2 : ℝ)) :=
        hsplit.trans (mul_le_mul_right (add_le_add (offIntegral_one_le L β U u) (hscaled U u)) _)
      _ ≤ ENNReal.ofReal (2 ^ k) *
          (q * V ^ (1 / 2 : ℝ) + ENNReal.ofReal C' * q * V ^ (1 / 2 : ℝ)) := by
        gcongr
        simpa only [mul_one] using mul_le_mul_right hVhalf q
      _ = q * (ENNReal.ofReal (2 ^ k * (1 + C')) * V ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (p := 2 ^ k) (by positivity),
          ENNReal.ofReal_add zero_le_one hC', ENNReal.ofReal_one, ← add_mul, ← one_add_mul]
        ac_rfl
      _ ≤ q * moment := by
        dsimp only [moment]
        gcongr
  let s := (β : ℝ) * a * (m : ℝ) / (8 * Real.sqrt R)
  let tail := ENNReal.ofReal (H * Real.exp (-s)) * (q / ENNReal.ofReal (a * m)) ^ 2
  let F (ω : Config) (u w : Site) :=
    if shortStretch ω u w m R then ENNReal.ofReal ((1 + x ω u w) ^ r) else 0
  have hF (u w : Site) : Measurable (fun ω => F ω u w) :=
    Measurable.ite (measurableSet_shortStretch u w m R)
      ((measurable_const.add (hxmeas u w)).pow_const r).ennreal_ofReal measurable_const
  let D₂ := tail ^ (1 / 2 : ℝ) * moment ^ (1 / 2 : ℝ)
  have hRow (U : Finset Site) (u : Site) :
      (∫⁻ ω, ∑' w : clusterOff U ω u, F (closeAt U ω) u w ^ 2 ∂percolationMeasure L β) ≤
        q * D₂ := by
    let event (ω : Config) (w : Site) := shortStretch (closeAt U ω) u w m R
    let f (ω : Config) (w : Site) := ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ (2 * r))
    have hmask (ω : Config) (w : Site) :
        F (closeAt U ω) u w ^ 2 = if event ω w then f ω w else 0 := by
      change (if event ω w then ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ r) else 0) ^ 2 = _
      split_ifs
      · dsimp only [f]
        rw [← ENNReal.ofReal_pow (pow_nonneg (add_nonneg zero_le_one (hx _ _ _)) _) 2, ← pow_mul']
      · simp
    have hf2 (ω : Config) (w : Site) :
        f ω w ^ 2 = ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ k) := by
      dsimp only [f]
      rw [← ENNReal.ofReal_pow (pow_nonneg (add_nonneg zero_le_one (hx _ _ _)) _) 2,
        ← pow_mul', show 2 * (2 * r) = k by dsimp [k]; omega]
    have htail : offIntegral L β U u (fun ω w => if event ω w then 1 else 0) / q ≤ tail :=
      h_pivotal_short_stretch_bound L hL₁ β hβnn U u m R hm hR
    have hs :=
      offIntegral_cs L β U u event
        (fun w => (measurableSet_shortStretch u w m R).preimage (measurable_closeAt U))
        f (fun w => ((measurable_const.add ((hxmeas u w).comp (measurable_closeAt U))).pow_const
          (2 * r)).ennreal_ofReal)
    change (offIntegral L β U u (fun ω w => if event ω w then f ω w else 0) / q) ^ 2 ≤ _ at hs
    have hmoment : offIntegral L β U u (fun ω w => f ω w ^ 2) / q ≤ moment := by
      simp_rw [hf2]
      exact (ENNReal.div_le_iff' hq₀ hqt).mpr (hshifted U u)
    simp_rw [hmask]
    apply (ENNReal.div_le_iff' hq₀ hqt).mp
    have hsq := hs.trans (mul_le_mul' htail hmoment)
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h := ENNReal.rpow_le_rpow hsq hhalf
    simpa only [← ENNReal.rpow_natCast_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hhalf, D₂, offIntegral] using h
  have hmarked := Auxiliary88.marked_contact_cs hL₁ hβ j i F hF D₂ hRow
  change ν j (fun ω _ u w => F ω (u i) w) ≤ _
  refine hmarked.trans_eq ?_
  change ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) *
    (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) * D₂ ^ (1 / 2 : ℝ) = _
  dsimp only [D₂, tail, moment, k]
  rw [hq, short_stretch_factors r G χ a m H D s (1 + B) hG hχ ha hmr hH hD
    (by positivity)]
  have hs : s / 4 = (β : ℝ) * a * (m : ℝ) / (32 * Real.sqrt R) := by dsimp only [s]; ring
  rw [hs]

end Z6
