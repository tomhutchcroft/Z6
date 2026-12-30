module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-!
# Removing the volume cap in the triple-contact bound

The inequality `b(a) ≥ a/(1+a/M₀)` gives the pointwise comparison of the product of volumes with
the capped product on small volumes; the complement is the pair-interpolation tail. Conditional on
the initial-value identity of the separated count (`ana:triple-contact#setup`) and on
`ana:pair-interpolation`.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1013

/-- The elementary comparison `a ≤ 2 s b(a)` for the capped volume. -/
theorem cap_core (s a M₀ : ℝ) (hM : 0 < M₀) (hs : 1 ≤ s) (ha : 0 ≤ a) (hat : a / M₀ ≤ s) :
    a ≤ 2 * s * (M₀ * (1 - Real.exp (-a / M₀))) := by
  set t := a / M₀ with ht
  have hat' : a = M₀ * t := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := div_nonneg ha hM.le
  have he : Real.exp (-t) * (1 + t) ≤ 1 := by
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc Real.exp (-t) * (1 + t) ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : t ≤ (1 + t) * (1 - Real.exp (-t)) := by nlinarith
  have h3 : (1 + t) * (1 - Real.exp (-t)) ≤ 2 * s * (1 - Real.exp (-t)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hneg : -a / M₀ = -t := by rw [ht, neg_div]
  rw [hneg, hat']
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3) hM.le]

noncomputable def cnt (L : ℕ) (βy b : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ p, (∑' B : {B : Set (Fin 6 → ℤ) //
        B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
      F p.1 (cluster (fun e => p.1 e || p.2 e) 0) B) /
      ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)
    ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))) /
    ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)

/-- The separated triples of the statement. -/
noncomputable def tri (L : ℕ) (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
    if Function.Injective (fun i => cluster ω (u i)) ∧
        Function.Injective (fun i => cluster ω (v i)) then
      ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0

theorem tri_le (L : ℕ) (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) :
    tri L ω A B ≤ mergeRate L A B ^ 3 := by
  unfold tri
  calc _ ≤ ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
        ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) := by
        refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
        split_ifs
        · exact le_rfl
        · exact bot_le
    _ = _ := by
        rw [Auxiliary243.tsum_pi_prod (fun (a : A) (b : B) => ENNReal.ofReal (interaction L (b.1 - a.1))) 3]
        rfl

theorem cnt_mono (L : ℕ) (βy b : ℝ≥0)
    (F F' : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (h : ∀ ω A B, F ω A B ≤ F' ω A B) : cnt L βy b F ≤ cnt L βy b F' := by
  unfold cnt
  refine ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _
  exact ENNReal.div_le_div_right (tsum_le_tsum fun B => h _ _ _) _

/-- The row function of the late configuration is a.e. measurable for the joint law. -/
theorem aemeasurable_row {L : ℕ} {βy b : ℝ≥0} (hyb : βy ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (T : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    AEMeasurable (fun p : (Bond → Bool) × (Bond → Bool) =>
      (∑' B : {B : Set (Fin 6 → ℤ) //
          B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
        T (cluster (fun e => p.1 e || p.2 e) 0) B.1) /
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞))
      ((percolationMeasure L βy).prod (percolationMeasure L (b - βy))) := by
  have hmap := Auxiliary59.superposition_law L βy b hyb
  have h1 := (Auxiliary45.aemeasurable_pair_row hb T).div measurable_encard_cluster.aemeasurable
  rw [← hmap] at h1
  exact h1.comp_aemeasurable Auxiliary243.measurable_late.aemeasurable

/-- The count splits along a constant multiple plus a row-function-only part. -/
theorem cnt_split {L : ℕ} {βy b : ℝ≥0} (hyb : βy ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : ℝ≥0∞) (hk : k ≠ ⊤)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (T : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    cnt L βy b (fun ω A B => k * F ω A B + T A B) =
      k * cnt L βy b F + cnt L βy b (fun _ A B => T A B) := by
  unfold cnt
  have hg := aemeasurable_row hyb hb T
  have hpt : ∀ p : (Bond → Bool) × (Bond → Bool),
      (∑' B : {B : Set (Fin 6 → ℤ) //
          B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
        (k * F p.1 (cluster (fun e => p.1 e || p.2 e) 0) B.1 +
          T (cluster (fun e => p.1 e || p.2 e) 0) B.1)) /
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞) =
      k * ((∑' B : {B : Set (Fin 6 → ℤ) //
          B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
        F p.1 (cluster (fun e => p.1 e || p.2 e) 0) B.1) /
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)) +
      (∑' B : {B : Set (Fin 6 → ℤ) //
          B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
        T (cluster (fun e => p.1 e || p.2 e) 0) B.1) /
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞) := by
    intro p
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.add_div, mul_div_assoc]
  simp_rw [hpt]
  rw [lintegral_add_right' _ hg, lintegral_const_mul' _ _ hk, ENNReal.add_div, mul_div_assoc]

/-- The tail count is the pair bracket, up to the normalization `(G χ)²`. -/
theorem tail_eq {L : ℕ} {βy b : ℝ≥0} (hyb : βy ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) (hχ : 0 < chiReal L b)
    (Fp : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    cnt L βy b (fun _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B *
        Fp A B * ENNReal.ofReal (flowG L b * chiReal L b) ^ 2) =
      rootBracket L b (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            mergeRate L A C * Fp A C) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) := by
  set w := ENNReal.ofReal (flowG L b * chiReal L b) with hw
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hu0 : ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hD : ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4) =
      w ^ 2 * ENNReal.ofReal (flowG L b * chiReal L b ^ 2) := by
    rw [hw, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hmap := Auxiliary59.superposition_law L βy b hyb
  set H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ := fun A B =>
    (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * Fp A B with hH
  set G' : (Bond → Bool) → ℝ≥0∞ := fun ω =>
    (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      H (cluster ω 0) C.1 * w ^ 2) / ((cluster ω 0).encard : ℝ≥0∞) with hG'
  set g : (Bond → Bool) → ℝ≥0∞ := fun ω =>
    (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      H (cluster ω 0) C.1) / ((cluster ω 0).encard : ℝ≥0∞) with hg
  have hrow : ∀ ω, G' ω = g ω * w ^ 2 := by
    intro ω
    simp only [hG', hg]
    rw [ENNReal.tsum_mul_right, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
  have hG'm : AEMeasurable G' (percolationMeasure L b) := by
    have := (Auxiliary45.aemeasurable_pair_row hb (fun A B => H A B * w ^ 2)).div
      measurable_encard_cluster.aemeasurable
    exact this
  have hmapm : AEMeasurable G' (((percolationMeasure L βy).prod
      (percolationMeasure L (b - βy))).map (fun p : (Bond → Bool) × (Bond → Bool) =>
        fun e => p.1 e || p.2 e)) := by rw [hmap]; exact hG'm
  have hlate : (∫⁻ p : (Bond → Bool) × (Bond → Bool), G' (fun e => p.1 e || p.2 e)
      ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))) =
      (∫⁻ ω, g ω ∂percolationMeasure L b) * w ^ 2 := by
    rw [← lintegral_map' hmapm Auxiliary243.measurable_late.aemeasurable, hmap,
      lintegral_congr hrow, lintegral_mul_const' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  show (∫⁻ p : (Bond → Bool) × (Bond → Bool), G' (fun e => p.1 e || p.2 e)
      ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))) /
      ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4) =
    (∫⁻ ω, g ω ∂percolationMeasure L b) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
  rw [hlate, hD, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (pow_ne_zero 2 hw0)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  have hc : (w ^ 2)⁻¹ * w ^ 2 = 1 :=
    ENNReal.inv_mul_cancel (pow_ne_zero 2 hw0) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  calc _ = ((w ^ 2)⁻¹ * w ^ 2) * (ENNReal.ofReal (flowG L b * chiReal L b ^ 2))⁻¹ *
        ∫⁻ ω, g ω ∂percolationMeasure L b := by ring
    _ = _ := by rw [hc, one_mul]

/-- A volume with small normalized volume is finite and small. -/
theorem vol_le {n : ℝ≥0∞} {ζ r : ℝ} (hζ : 0 < ζ) (hr : 0 ≤ r)
    (h : n / ENNReal.ofReal ζ ≤ ENNReal.ofReal r) : n ≠ ⊤ ∧ n.toReal ≤ ζ * r := by
  have h1 : n ≤ ENNReal.ofReal r * ENNReal.ofReal ζ :=
    (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hζ).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 h
  rw [← ENNReal.ofReal_mul hr] at h1
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1, ?_⟩
  have := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hr hζ.le) h1
  linarith

end Auxiliary1013

theorem triple_contact_remove_poisson_cap_of_inputs
    (h_separated_triple_contact_initial_value :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let d := flowLambda L β
          let κ : ℝ := 11/5000
          let ι₀ : ℝ := 1/100000
          let κM := 4 * κ + 3 * ι₀
          let x := chiReal L β
          let y := x * d ^ (2 * κ)
          let M₀ := zetaReal L β * d ^ κM
          ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
            let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
            let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
            let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
              ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
                if Function.Injective (fun i => cluster ω (u i)) ∧
                    Function.Injective (fun i => cluster ω (v i)) then
                  ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
            let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
              (∫⁻ p, let A := cluster (late p) 0
                     (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                       F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
                ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
            let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
            let h (b : ℝ≥0) := count b (fun ω A B =>
              cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
            let separated (b : ℝ≥0) := count b (fun ω A B =>
              (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
            let total (b : ℝ≥0) := count b (fun _ A B =>
              (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
            let ns (b : ℝ≥0) := total b - separated b
            (∀ A : Finset (Fin 6 → ℤ),
              let marks := Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal))
              cap A.card = ENNReal.ofReal M₀ * marks {n | ∃ i : A, 0 < n i}) ∧
            h βy = 0 ∧ ∀ b ∈ Set.Icc βy β, separated b ≤ total b ∧ ns b + separated b = total b ∧ total b < ⊤)
    (h_pair_contact_interpolation_bounds :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ (C₁ C₂ : ℕ → ℝ → ℝ) (C₃ : ℕ → ℕ → ℝ),
        ∀ (j r N : ℕ), 1 ≤ j → ∀ ε : ℝ, 0 < ε →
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
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let d := flowLambda L β
            pair (fun A C => Y A C ^ j) ≤ ENNReal.ofReal (C₁ j ε * d ^ (1 - ε)) ∧
              pair (fun A C => Y A C * Z A ^ r) ≤ ENNReal.ofReal (C₂ r ε * d ^ (1 - ε)) ∧
              ∀ a : ℝ, 0 < a →
                pair (fun A C => if ENNReal.ofReal (d ^ (-a)) < max (Z A) (Z C) then
                  Y A C ^ j else 0) ≤ ENNReal.ofReal (C₃ j N * d ^ (a * N)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
          let h (b : ℝ≥0) := count b (fun ω A B =>
            cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          let ι₂ : ℝ := 3/2000
          (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ zetaReal L β * d ^ (-ι₂) →
            b ≤ zetaReal L β * d ^ (-ι₂) →
            ENNReal.ofReal (a*b) ≤ ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) * cap a * cap b) ∧
          total β ≤ ns β + ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) * h β +
            ENNReal.ofReal (C * d ^ (1.005 : ℝ)) := by
  obtain ⟨L₁, hL₁⟩ := h_separated_triple_contact_initial_value δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₁, C₂, C₃, hC⟩ := h_pair_contact_interpolation_bounds δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L₂, hL₂⟩ := hC 2 0 671 (by norm_num) 1 one_pos
  refine ⟨max (C₃ 2 671) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    max (max L₁ L₂) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T H β hβ hs ht
  have hLa : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLd : ⌈c₀⁻¹⌉₊ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hsep := hL₁ L hLa T H β hβ hs ht
  have hpair := hL₂ L hLb T H β hβ hs ht
  intro d κ ι₀ κM x y M₀ βy hβy hχy joint late triples count cap h separated total ns ι₂
  obtain ⟨hd0, hd1⟩ := Auxiliary242.lambda_le_one hLc hLd H hβ hs ht
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hζ : 1 ≤ zetaReal L β := one_le_zetaReal hβ'
  have hM : 0 < M₀ := mul_pos (by linarith) (Real.rpow_pos_of_pos hd0 _)
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hLc hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hκM : 0 ≤ κM := by simp only [κM, κ, ι₀]; norm_num
  have hι₂ : 0 ≤ ι₂ := by simp only [ι₂]; norm_num
  have hcap : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ zetaReal L β * d ^ (-ι₂) →
      b ≤ zetaReal L β * d ^ (-ι₂) →
      ENNReal.ofReal (a*b) ≤ ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) * cap a * cap b := by
    intro a b ha hb haz hbz
    have hs1 : 1 ≤ d ^ (-ι₂ - κM) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by linarith)
    have hMs : d ^ (-ι₂ - κM) * M₀ = zetaReal L β * d ^ (-ι₂) := by
      simp only [M₀]
      rw [mul_left_comm, ← Real.rpow_add hd0]
      congr 2
      ring
    have hat : ∀ a : ℝ, a ≤ zetaReal L β * d ^ (-ι₂) → a / M₀ ≤ d ^ (-ι₂ - κM) := by
      intro a h
      rw [div_le_iff₀ hM, hMs]
      exact h
    have hcn : ∀ a : ℝ, 0 ≤ a → 0 ≤ M₀ * (1 - Real.exp (-a / M₀)) := by
      intro a ha
      refine mul_nonneg hM.le (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
      have : 0 ≤ a / M₀ := div_nonneg ha hM.le
      rw [neg_div]
      linarith
    have h1 := Auxiliary1013.cap_core _ a M₀ hM hs1 ha (hat a haz)
    have h2 := Auxiliary1013.cap_core _ b M₀ hM hs1 hb (hat b hbz)
    have hss : d ^ (-ι₂ - κM) * d ^ (-ι₂ - κM) = d ^ (-2*ι₂ - 2*κM) := by
      rw [← Real.rpow_add hd0]
      congr 1
      ring
    have hca := hcn a ha
    have hcb := hcn b hb
    have hsn : 0 ≤ d ^ (-ι₂ - κM) := by linarith
    have hprod : a * b ≤ 4 * d ^ (-2*ι₂ - 2*κM) * (M₀ * (1 - Real.exp (-a / M₀))) *
        (M₀ * (1 - Real.exp (-b / M₀))) := by
      calc a * b ≤ (2 * d ^ (-ι₂ - κM) * (M₀ * (1 - Real.exp (-a / M₀)))) *
            (2 * d ^ (-ι₂ - κM) * (M₀ * (1 - Real.exp (-b / M₀)))) :=
            mul_le_mul h1 h2 hb (by positivity)
        _ = _ := by rw [← hss]; ring
    have hd4 : 0 ≤ 4 * d ^ (-2*ι₂ - 2*κM) := by positivity
    calc ENNReal.ofReal (a * b) ≤ ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM) *
          (M₀ * (1 - Real.exp (-a / M₀))) * (M₀ * (1 - Real.exp (-b / M₀)))) :=
          ENNReal.ofReal_le_ofReal hprod
      _ = ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) * cap a * cap b := by
          rw [ENNReal.ofReal_mul (mul_nonneg hd4 hca), ENNReal.ofReal_mul hd4]
  refine ⟨hcap, ?_⟩
  set k := ENNReal.ofReal (4 * d ^ (-2*ι₂ - 2*κM)) with hk
  set w := ENNReal.ofReal (flowG L β * chiReal L β) with hw
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hwt : w ≠ ⊤ := ENNReal.ofReal_ne_top
  set Fp : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ := fun A C =>
    if ENNReal.ofReal (d ^ (-ι₂)) < max ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β))
        ((C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) then
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2 else 0 with hFp
  have hpt : ∀ (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)),
      (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * Auxiliary1013.tri L ω A B ≤
        k * (cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal *
          Auxiliary1013.tri L ω A B) +
        (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * Fp A B * w ^ 2 := by
    intro ω A B
    by_cases hc : ENNReal.ofReal (d ^ (-ι₂)) <
        max ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β))
          ((B.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β))
    · have hF : Fp A B = (mergeRate L A B / w) ^ 2 := by simp only [hFp, hc, ↓reduceIte]; rfl
      refine le_trans ?_ le_add_self
      rw [hF]
      calc (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * Auxiliary1013.tri L ω A B
          ≤ (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B ^ 3 := by
            gcongr
            exact Auxiliary1013.tri_le L ω A B
        _ = (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B *
            (mergeRate L A B / w) ^ 2 * w ^ 2 := by
            have key : (mergeRate L A B / w) ^ 2 * w ^ 2 = mergeRate L A B ^ 2 := by
              rw [← mul_pow, ENNReal.div_mul_cancel hw0 hwt]
            rw [mul_assoc ((A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B)
              ((mergeRate L A B / w) ^ 2) (w ^ 2), key]
            ring
    · have hc' := not_lt.1 hc
      have hA := (le_max_left _ _).trans hc'
      have hB := (le_max_right _ _).trans hc'
      have hr : 0 ≤ d ^ (-ι₂) := (Real.rpow_pos_of_pos hd0 _).le
      obtain ⟨hAt, hAle⟩ := Auxiliary1013.vol_le (by linarith) hr hA
      obtain ⟨hBt, hBle⟩ := Auxiliary1013.vol_le (by linarith) hr hB
      have hcab := hcap (A.encard : ℝ≥0∞).toReal (B.encard : ℝ≥0∞).toReal ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (by linarith) (by linarith)
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAt,
        ENNReal.ofReal_toReal hBt] at hcab
      refine le_trans ?_ le_self_add
      calc (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * Auxiliary1013.tri L ω A B
          ≤ (k * cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal) *
            Auxiliary1013.tri L ω A B := by gcongr
        _ = _ := by ring
  have hsepb : Auxiliary1013.cnt L βy β (fun ω A B =>
        (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * Auxiliary1013.tri L ω A B) ≤
      k * Auxiliary1013.cnt L βy β (fun ω A B =>
        cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * Auxiliary1013.tri L ω A B) +
      ENNReal.ofReal (max (C₃ 2 671) 1 * d ^ (1.005 : ℝ)) := by
    have h3 := (hpair.2.2 ι₂ (by simp only [ι₂]; norm_num))
    have hexp : d ^ (ι₂ * ((671 : ℕ) : ℝ)) ≤ d ^ (1.005 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by simp only [ι₂]; norm_num)
    have hd5 : 0 ≤ d ^ (ι₂ * ((671 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos hd0 _).le
    have hdd : 0 ≤ max (C₃ 2 671) 1 := le_trans zero_le_one (le_max_right _ _)
    have htail : Auxiliary1013.cnt L βy β (fun _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
        mergeRate L A B * Fp A B * w ^ 2) ≤
        ENNReal.ofReal (max (C₃ 2 671) 1 * d ^ (1.005 : ℝ)) := by
      rw [hw, Auxiliary1013.tail_eq hβy hβ hG hχ Fp]
      refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
      calc C₃ 2 671 * d ^ (ι₂ * ((671 : ℕ) : ℝ))
          ≤ max (C₃ 2 671) 1 * d ^ (ι₂ * ((671 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hd5
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp hdd
    calc _ ≤ Auxiliary1013.cnt L βy β (fun ω A B =>
          k * (cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal *
            Auxiliary1013.tri L ω A B) +
          (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * Fp A B * w ^ 2) :=
          Auxiliary1013.cnt_mono L βy β _ _ hpt
      _ = _ := Auxiliary1013.cnt_split hβy hβ k ENNReal.ofReal_ne_top _ _
      _ ≤ _ := by gcongr
  have hs3 := (hsep βy hβy hχy).2.2 β ⟨hβy, le_rfl⟩
  calc total β = ns β + separated β := hs3.2.1.symm
    _ ≤ ns β + (k * h β + ENNReal.ofReal (max (C₃ 2 671) 1 * d ^ (1.005 : ℝ))) :=
        add_le_add le_rfl hsepb
    _ = _ := by rw [add_assoc]

end Z6
