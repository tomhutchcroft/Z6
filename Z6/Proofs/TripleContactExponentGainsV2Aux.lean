module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
import Z6.Proofs.TripleContactRemovePoissonCap
import Z6.Proofs.TripleContactPairMoments
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.FourierVarianceThresholds

/-! The numerical gains, the identification of the joint count with the pair bracket, the swap of the
pair bracket, an intermediate value statement for the flow time, and the pointwise and integral
estimates used to collect the powers of the coupling. -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Aux3V2

/-- The three gains `E₁, E₂, E₃` of the paper. -/
theorem gains (δ : ℝ) (hδ : δ ≤ 1e-8) :
    let κ : ℝ := 11/5000
    let κS : ℝ := 23/1000
    let ι₀ : ℝ := 1/100000
    let ι₁ : ℝ := 1/500
    let ι₂ : ℝ := 3/2000
    let θ := 2/7 + 8*δ
    2*κ - ι₀ = 0.00439 ∧
    κS - 6*κ - 7*ι₀ - ι₁ - 2*ι₂ = 0.00473 ∧
    0.0051 < 1 - 3*θ - 8*κ - 5*κS - 7*ι₀ - ι₁ - 2*ι₂ := by
  intro κ κS ι₀ ι₁ ι₂ θ
  refine ⟨by norm_num [κ, ι₀], by norm_num [κS, κ, ι₀, ι₁, ι₂], ?_⟩
  simp only [θ, κ, κS, ι₀, ι₁, ι₂]
  norm_num at hδ ⊢
  linarith

theorem tail_eq {L : ℕ} {βy b : ℝ≥0} (hyb : βy ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) (hχ : 0 < chiReal L b)
    (Fp : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∫⁻ p, (∑' B : {B : Set (Fin 6 → ℤ) //
          B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
        (cluster (fun e => p.1 e || p.2 e) 0).encard * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          mergeRate L (cluster (fun e => p.1 e || p.2 e) 0) B *
          Fp (cluster (fun e => p.1 e || p.2 e) 0) B * ENNReal.ofReal (flowG L b * chiReal L b) ^ 2) /
        ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)
      ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))) /
      ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4) =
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

/-- Swap of the two clusters in the pair bracket, for a translation-invariant weight. -/
theorem pair_swap {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ (z : Fin 6 → ℤ) A C, F ((· + z) '' A) ((· + z) '' C) = F A C) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * F A C) =
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * F C A) := by
  let W (A C : Set (Fin 6 → ℤ)) :=
    (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * F A C
  have hW (z : Fin 6 → ℤ) (A C : Set (Fin 6 → ℤ)) :
      W ((· + z) '' A) ((· + z) '' C) = W A C := by
    simp only [W, (add_left_injective z).encard_image, Auxiliary45.mergeRate_shift, hF]
  have h := Auxiliary538.pair_mt hβ (fun _ => W) (fun z _ A C => hW z A C)
    (fun _ _ => measurable_const)
  unfold rootBracket
  refine h.trans ?_
  refine lintegral_congr fun ω => congrArg (fun x : ℝ≥0∞ => x / _) (tsum_congr fun C => ?_)
  simp only [W, Auxiliary45.mergeRate_symm L C.1 (cluster ω 0)]
  rw [mul_comm (C.1.encard : ℝ≥0∞) _]

/-- Intermediate values of the flow time between two positive subcritical intensities. -/
theorem exists_flowTime_eq {L : ℕ} {b₁ b₂ : ℝ≥0} (h₀ : 0 < b₁) (h₁₂ : b₁ ≤ b₂)
    (hb₂ : (b₂ : ℝ≥0∞) < criticalIntensity L) {s : ℝ}
    (hs : s ∈ Set.Icc (flowTime L b₁) (flowTime L b₂)) :
    ∃ b : ℝ≥0, b ∈ Set.Icc b₁ b₂ ∧ flowTime L b = s := by
  have hb₂' : ENNReal.ofReal (b₂ : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hcont : ContinuousOn (flowTime L) (Set.Icc (b₁ : ℝ) b₂) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast h₀) hx.1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb₂'
    have hc := (Auxiliary269.analyticOnNhd_chiReal L x ⟨hx0, hxc⟩).continuousAt
    exact (hc.log (chiReal_pos hxc).ne').continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by exact_mod_cast h₁₂) hcont hs
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  refine ⟨⟨x, hx0⟩, ⟨?_, ?_⟩, he⟩
  · exact_mod_cast hx.1
  · exact_mod_cast hx.2

/-- The set integral of a function bounded by a constant on an interval. -/
theorem setLIntegral_Icc_le {f : ℝ → ℝ≥0∞} {a b P : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, f s ≤ ENNReal.ofReal P) :
    (∫⁻ s in Set.Icc a b, f s) ≤ ENNReal.ofReal (P * (b - a)) := by
  calc (∫⁻ s in Set.Icc a b, f s) ≤ ∫⁻ _ in Set.Icc a b, ENNReal.ofReal P :=
        setLIntegral_mono measurable_const hf
    _ = ENNReal.ofReal P * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ ≤ ENNReal.ofReal (P * (b - a)) := by
        rw [← ENNReal.ofReal_mul' (sub_nonneg.mpr hab)]

/-- The pointwise split `Y Z ≤ t Y + t⁻⁵⁰⁰ (Y² + Z¹⁰⁰²)`. -/
theorem yz_split (Y Z t : ℝ≥0∞) (ht0 : t ≠ 0) (htt : t ≠ ⊤) :
    Y * Z ≤ t * Y + (t ^ 500)⁻¹ * (Y ^ 2 + Z ^ 1002) := by
  by_cases hZ : Z ≤ t
  · calc Y * Z ≤ Y * t := by gcongr
      _ = t * Y := mul_comm _ _
      _ ≤ _ := le_self_add
  · have hZ' : t < Z := not_le.mp hZ
    have htp : t ^ 500 ≠ 0 := pow_ne_zero _ ht0
    have htp' : t ^ 500 ≠ ⊤ := ENNReal.pow_ne_top htt
    have h1 : 1 ≤ (t ^ 500)⁻¹ * Z ^ 500 := by
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl htp) (Or.inl htp'), one_mul]
      gcongr
    have h2 : Y * Z ^ 501 ≤ Y ^ 2 + Z ^ 1002 := by
      rcases le_total Y (Z ^ 501) with h | h
      · calc Y * Z ^ 501 ≤ Z ^ 501 * Z ^ 501 := by gcongr
          _ = Z ^ 1002 := by rw [← pow_add]
          _ ≤ _ := le_add_self
      · calc Y * Z ^ 501 ≤ Y * Y := by gcongr
          _ = Y ^ 2 := (sq Y).symm
          _ ≤ _ := le_self_add
    calc Y * Z = Y * Z * 1 := (mul_one _).symm
      _ ≤ Y * Z * ((t ^ 500)⁻¹ * Z ^ 500) := by gcongr
      _ = (t ^ 500)⁻¹ * (Y * Z ^ 501) := by ring
      _ ≤ (t ^ 500)⁻¹ * (Y ^ 2 + Z ^ 1002) := by gcongr
      _ ≤ _ := le_add_self

/-- Monotonicity of the pair bracket in its test function. -/
theorem pair_mono {L : ℕ} {β : ℝ≥0} {D : ℝ≥0∞}
    {F G : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞} (hFG : ∀ A C, F A C ≤ G A C) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * F A C) / D ≤
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * G A C) / D := by
  unfold rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right
    (tsum_le_tsum fun C => ?_) _) _
  gcongr
  exact hFG _ _

/-- A finite constant factor leaves the pair bracket. -/
theorem pair_const_mul {L : ℕ} {β : ℝ≥0} {D : ℝ≥0∞} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
          (c * F A C)) / D =
    c * (rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * F A C) / D) := by
  unfold rootBracket
  rw [← mul_div_assoc, ← lintegral_const_mul' c _ hc]
  congr 2
  funext ω
  have h1 : ∀ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      ((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) C * (c * F (cluster ω 0) C) =
      c * (((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) C * F (cluster ω 0) C) := fun C => by ring
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, mul_div_assoc]

/-- Additivity of the pair bracket. -/
theorem pair_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {D : ℝ≥0∞}
    (F G : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
          (F A C + G A C)) / D =
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * F A C) / D +
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * G A C) / D := by
  rw [← ENNReal.add_div]
  congr 1
  simp only [mul_add]
  exact Auxiliary45.rootBracket_pair_add hβ
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * F A C)
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * G A C)

/-- The split bound for an abstract monotone, additive and homogeneous functional:
`P(Y Z) ≤ (6 + b + c) λ^(1 - 1/500)` from `P(Y) ≤ 6 λ`, `P(Y²) ≤ b`, `P(Z¹⁰⁰²) ≤ c`. -/
theorem split_bound {S : Type*} (P : (S → S → ℝ≥0∞) → ℝ≥0∞)
    (hmono : ∀ F G : S → S → ℝ≥0∞, (∀ A C, F A C ≤ G A C) → P F ≤ P G)
    (hadd : ∀ F G : S → S → ℝ≥0∞, P (fun A C => F A C + G A C) = P F + P G)
    (hmul : ∀ (c : ℝ≥0∞) (F : S → S → ℝ≥0∞), c ≠ ⊤ → P (fun A C => c * F A C) = c * P F)
    (Y : S → S → ℝ≥0∞) (Z : S → ℝ≥0∞) {lam b c : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hY : P Y ≤ ENNReal.ofReal (6 * lam)) (hY2 : P (fun A C => Y A C ^ 2) ≤ ENNReal.ofReal b)
    (hZ : P (fun A _ => Z A ^ 1002) ≤ ENNReal.ofReal c) :
    P (fun A C => Y A C * Z A) ≤ ENNReal.ofReal ((6 + b + c) * lam ^ (1 - 1/500 : ℝ)) := by
  set t : ℝ≥0∞ := ENNReal.ofReal (lam ^ (-(1/500 : ℝ))) with ht
  have hpos : 0 < lam ^ (-(1/500 : ℝ)) := Real.rpow_pos_of_pos hlam _
  have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have htt : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (t ^ 500)⁻¹ = ENNReal.ofReal lam := by
    rw [ht, ← ENNReal.ofReal_pow hpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    norm_num
    rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hlam, inv_inv]
  have h1 : P (fun A C => Y A C * Z A) ≤
      t * P Y + (t ^ 500)⁻¹ * (P (fun A C => Y A C ^ 2) + P (fun A _ => Z A ^ 1002)) := by
    have hi := ENNReal.inv_ne_top.mpr (pow_ne_zero 500 ht0)
    calc P (fun A C => Y A C * Z A)
        ≤ P (fun A C => t * Y A C + (t ^ 500)⁻¹ * (Y A C ^ 2 + Z A ^ 1002)) :=
          hmono _ _ fun A C => yz_split _ _ _ ht0 htt
      _ = t * P Y + (t ^ 500)⁻¹ * (P (fun A C => Y A C ^ 2) + P (fun A _ => Z A ^ 1002)) := by
          rw [hadd, hmul _ _ htt, hmul _ (fun A C => Y A C ^ 2 + Z A ^ 1002) hi, hadd]
  refine h1.trans ?_
  rw [hinv]
  calc t * P Y + ENNReal.ofReal lam * (P (fun A C => Y A C ^ 2) + P (fun A _ => Z A ^ 1002))
      ≤ ENNReal.ofReal (lam ^ (-(1/500 : ℝ))) * ENNReal.ofReal (6 * lam) +
          ENNReal.ofReal lam * (ENNReal.ofReal b + ENNReal.ofReal c) := by
        gcongr
    _ = ENNReal.ofReal (lam ^ (-(1/500 : ℝ)) * (6 * lam) + lam * (b + c)) := by
        rw [← ENNReal.ofReal_add hb hc, ← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul hlam.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((6 + b + c) * lam ^ (1 - 1/500 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : lam ^ (-(1/500 : ℝ)) * lam = lam ^ (1 - 1/500 : ℝ) := by
          rw [show (1 - 1/500 : ℝ) = -(1/500) + 1 by norm_num, Real.rpow_add hlam, Real.rpow_one]
        have e2 : lam ≤ lam ^ (1 - 1/500 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by norm_num : (1 - 1/500 : ℝ) ≤ 1)
        nlinarith [e1, e2, mul_le_mul_of_nonneg_left e2 (add_nonneg hb hc)]

/-- Subadditivity of the volume-biased expectation when one summand is measurable along the root
cluster. -/
theorem vb_add_le {L : ℕ} {β : ℝ≥0} (f g : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : Measurable fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) * f (cluster ω 0)) :
    volumeBiased L β (fun A => f A + g A) ≤ volumeBiased L β f + volumeBiased L β g := by
  unfold volumeBiased
  rw [ENNReal.div_add_div_same]
  gcongr
  simp_rw [mul_add]
  exact (lintegral_add_left hf _).le

/-- `Ê Z^k = m_(k+1)/(χ ζ^k)`. -/
theorem vb_Z_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k) =
      ENNReal.ofReal ((volumeMoment L β (k + 1)).toReal /
        (chiReal L β * zetaReal L β ^ k)) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hm := volumeMoment_lt_top hβ (k + 1)
  have hsus : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  unfold volumeBiased
  have hpt : ∀ ω : Bond → Bool, ((cluster ω 0).encard : ℝ≥0∞) *
      (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k =
      ((cluster ω 0).encard : ℝ≥0∞) ^ (k + 1) * (ENNReal.ofReal (zetaReal L β) ^ k)⁻¹ := by
    intro ω
    rw [ENNReal.div_eq_inv_mul, mul_pow, pow_succ, ENNReal.inv_pow]
    ring
  simp_rw [hpt]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (pow_ne_zero _
    (ENNReal.ofReal_pos.mpr hζ).ne'))]
  change volumeMoment L β (k + 1) * _ / _ = _
  rw [hsus, ← ENNReal.ofReal_toReal hm.ne, ← ENNReal.ofReal_pow hζ.le,
    ← ENNReal.ofReal_inv_of_pos (pow_pos hζ k), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_div_of_pos hχ]
  congr 1
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  field_simp

/-- `Ê[D₁ Z¹⁰⁰²] ≤ Ê Z²⁰⁰⁴ + 2 + 2 η₁`, from `Ê D₁ = 1`. -/
theorem vb_D1Z_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {e c₂ : ℝ}
    (he : 0 ≤ e) (hc₂ : 0 ≤ c₂)
    (hD : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hη : eta1 L β ≤ ENNReal.ofReal e)
    (hZ : volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 2004) ≤
      ENNReal.ofReal c₂) :
    volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) *
        ((K.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 1002) ≤
      ENNReal.ofReal (c₂ + 2 + 2 * e) := by
  set g : Set (Fin 6 → ℤ) → ℝ≥0∞ := finLift fun A =>
    ENNReal.ofReal ((attachRate L β 1 A - volumeBiasedReal L β (finLift (attachRate L β 1))) ^ 2)
    with hg
  have hη' : volumeBiased L β g ≤ ENNReal.ofReal e := hη
  have hpt : ∀ K : Set (Fin 6 → ℤ), ENNReal.ofReal (finLift (attachRate L β 1) K) *
      ((K.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 1002 ≤
      ((K.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 2004 + (2 + 2 * g K) := by
    intro K
    set z := ((K.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 1002
    set x := finLift (attachRate L β 1) K
    have hz2 : ((K.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 2004 = z ^ 2 := by
      rw [← pow_mul]
    have hx2 : ENNReal.ofReal x ^ 2 ≤ 2 + 2 * g K := by
      by_cases hK : K.Finite
      · have hgK : g K = ENNReal.ofReal ((x - 1) ^ 2) := by
          simp only [hg, x, finLift, hK, hD, dite_true]
        rw [hgK]
        by_cases hx : x ≤ 0
        · rw [ENNReal.ofReal_of_nonpos hx]
          simp
        · rw [← ENNReal.ofReal_pow (le_of_lt (not_le.mp hx))]
          calc ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (2 + 2 * (x - 1) ^ 2) :=
                ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - 2)])
            _ = 2 + 2 * ENNReal.ofReal ((x - 1) ^ 2) := by
                rw [ENNReal.ofReal_add (by norm_num) (by positivity),
                  ENNReal.ofReal_mul (by norm_num)]
                norm_num
      · have hx0 : x = 0 := by simp only [x, finLift, hK, dite_false]
        rw [hx0]
        simp
    rw [hz2]
    rcases le_total (ENNReal.ofReal x) z with h | h
    · calc ENNReal.ofReal x * z ≤ z * z := by gcongr
        _ = z ^ 2 := (sq z).symm
        _ ≤ _ := le_self_add
    · calc ENNReal.ofReal x * z ≤ ENNReal.ofReal x * ENNReal.ofReal x := by gcongr
        _ = ENNReal.ofReal x ^ 2 := (sq _).symm
        _ ≤ 2 + 2 * g K := hx2
        _ ≤ _ := le_add_self
  have hmZ : Measurable fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) *
      (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 2004 :=
    measurable_encard_cluster.mul ((measurable_encard_cluster.div_const _).pow_const _)
  have hm2 : Measurable fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) * (2 : ℝ≥0∞) :=
    measurable_encard_cluster.mul_const _
  have h2 : volumeBiased L β (fun _ => (2 : ℝ≥0∞)) = 2 := by
    have := volumeBiased_const_mul hβ 2 (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Auxiliary265.volumeBiased_one hβ, mul_one]
  calc _ ≤ volumeBiased L β (fun K =>
        ((K.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 2004 + (2 + 2 * g K)) := by
        unfold volumeBiased
        gcongr with ω
        exact hpt _
    _ ≤ volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ 2004) +
        volumeBiased L β (fun K => 2 + 2 * g K) := vb_add_le _ _ hmZ
    _ ≤ ENNReal.ofReal c₂ + (2 + 2 * ENNReal.ofReal e) := by
        gcongr
        calc volumeBiased L β (fun K => 2 + 2 * g K)
            ≤ volumeBiased L β (fun _ => (2 : ℝ≥0∞)) + volumeBiased L β (fun K => 2 * g K) :=
              vb_add_le _ _ hm2
          _ = 2 + 2 * volumeBiased L β g := by rw [h2, volumeBiased_const_mul hβ]
          _ ≤ 2 + 2 * ENNReal.ofReal e := by gcongr
    _ = ENNReal.ofReal (c₂ + 2 + 2 * e) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hc₂ (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        norm_num
        ring

/-- The damping factor times the non-separated weight: `e^(-3(log x - log z)) m(z) ≤ 2 λ^(-ι₀) y/x`. -/
theorem em_le {x y z d : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hzx : z ≤ x) (hd : 0 < d)
    (hd1 : d ≤ 1) :
    Real.exp (-3 * (Real.log x - Real.log z)) *
        (if z = y then 1 else min 1 (d ^ (-(1/100000 : ℝ)) * y / (z - y))) ≤
      2 * d ^ (-(1/100000 : ℝ)) * y / x := by
  have hz : 0 < z := hy.trans_le hyz
  have hx : 0 < x := hz.trans_le hzx
  have hp : 1 ≤ d ^ (-(1/100000 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num)
  have hlx : Real.log z ≤ Real.log x := Real.log_le_log hz hzx
  have he : Real.exp (-3 * (Real.log x - Real.log z)) ≤ z / x := by
    calc Real.exp (-3 * (Real.log x - Real.log z)) ≤ Real.exp (Real.log z - Real.log x) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = z / x := by rw [Real.exp_sub, Real.exp_log hz, Real.exp_log hx]
  set m := (if z = y then 1 else min 1 (d ^ (-(1/100000 : ℝ)) * y / (z - y))) with hm
  have hm0 : 0 ≤ m := by
    rw [hm]
    split_ifs with h
    · norm_num
    · have : 0 < z - y := sub_pos.mpr (lt_of_le_of_ne hyz (Ne.symm h))
      exact le_min zero_le_one (by positivity)
  have hmz : m ≤ 2 * d ^ (-(1/100000 : ℝ)) * y / z := by
    rw [hm]
    split_ifs with h
    · rw [h, mul_div_assoc, div_self hy.ne', mul_one]
      linarith
    · have hlt : y < z := lt_of_le_of_ne hyz (Ne.symm h)
      by_cases h2 : z ≤ 2 * y
      · refine (min_le_left _ _).trans ?_
        rw [le_div_iff₀ hz]
        nlinarith
      · push Not at h2
        refine (min_le_right _ _).trans ?_
        rw [div_le_div_iff₀ (sub_pos.mpr hlt) hz]
        have : 0 < d ^ (-(1/100000 : ℝ)) * y := by positivity
        nlinarith
  calc Real.exp (-3 * (Real.log x - Real.log z)) * m ≤ z / x * (2 * d ^ (-(1/100000 : ℝ)) * y / z) :=
        mul_le_mul he hmz hm0 (by positivity)
    _ = 2 * d ^ (-(1/100000 : ℝ)) * y / x := by field_simp

/-- The integrand of the transport inequality, bounded by a constant. -/
theorem integrand_le {e r Q R6 Cn m PU D2 : ℝ} {ns U E : ℝ≥0∞} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hm0 : 0 ≤ m) (hem : e * m ≤ Q) (hr : r ≤ R6) (hR6 : 0 ≤ R6) (hCn : 0 ≤ Cn)
    (hPU : 0 ≤ PU) (hD2 : 0 ≤ D2)
    (hns : ns ≤ ENNReal.ofReal (Cn * m)) (hU : U ≤ ENNReal.ofReal PU)
    (hE : E ≤ ENNReal.ofReal D2) :
    ENNReal.ofReal e * (ENNReal.ofReal r * ns + U + E) ≤
      ENNReal.ofReal (R6 * Cn * Q + PU + D2) := by
  have hQ : 0 ≤ Q := (mul_nonneg he0 hm0).trans hem
  have he1' : ENNReal.ofReal e ≤ 1 := ENNReal.ofReal_le_one.mpr he1
  calc ENNReal.ofReal e * (ENNReal.ofReal r * ns + U + E)
      = ENNReal.ofReal e * ENNReal.ofReal r * ns + ENNReal.ofReal e * U +
          ENNReal.ofReal e * E := by ring
    _ ≤ ENNReal.ofReal e * ENNReal.ofReal R6 * ENNReal.ofReal (Cn * m) + 1 * ENNReal.ofReal PU +
          1 * ENNReal.ofReal D2 := by gcongr
    _ = ENNReal.ofReal (R6 * Cn * (e * m)) + ENNReal.ofReal PU + ENNReal.ofReal D2 := by
        rw [← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_mul (by positivity), one_mul, one_mul]
        congr 3
        ring
    _ ≤ ENNReal.ofReal (R6 * Cn * Q) + ENNReal.ofReal PU + ENNReal.ofReal D2 := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) hPU, ← ENNReal.ofReal_add (by positivity) hD2]

/-- The real factor of the main source term, bounded by a power of the coupling. -/
theorem U_factor_le {n ζb ζ d lb Gb g c4 : ℝ} (hn : 0 < n) (hζb : 0 < ζb) (hd : 0 < d)
    (hlb0 : 0 ≤ lb) (hlb : lb ≤ 2 * d) (hg : 0 < g) (hGb : g ≤ Gb) (hc4 : 0 < c4)
    (hζ0 : 0 ≤ ζ) (hζζ : ζ ≤ 2 * ζb * d ^ (-(4 * (11/5000 : ℝ)))) :
    24 * n * (ζ * d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ))) /
        (c4 * (⌈n * d ^ (23/1000 : ℝ)⌉₊ : ℝ) * ζb) *
        (ζb / (ζb * d ^ (2 * (23/1000 : ℝ) + 2 * (1/100000 : ℝ)))) ^ 2 * lb / Gb ^ 3 ≤
      96 / (c4 * g ^ 3) * d ^ (1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ)) := by
  set m : ℝ := (⌈n * d ^ (23/1000 : ℝ)⌉₊ : ℝ) with hm
  have hnd : 0 < n * d ^ (23/1000 : ℝ) := by positivity
  have hmn : n * d ^ (23/1000 : ℝ) ≤ m := Nat.le_ceil _
  have hm0 : 0 < m := hnd.trans_le hmn
  have hG : 0 < Gb := hg.trans_le hGb
  have hD : 0 < d ^ (2 * (23/1000 : ℝ) + 2 * (1/100000 : ℝ)) := by positivity
  -- the three factors
  have hF1 : 24 * n * (ζ * d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ))) / (c4 * m * ζb) ≤
      48 / c4 * d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ) - 4 * (11/5000 : ℝ) - 23/1000) := by
    rw [div_le_iff₀ (by positivity)]
    have hn' : n ≤ m * d ^ (-(23/1000 : ℝ)) := by
      rw [Real.rpow_neg hd.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hmn
    have hexp : d ^ (-(23/1000 : ℝ)) * d ^ (-(4 * (11/5000 : ℝ))) *
        d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ)) =
        d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ) - 4 * (11/5000 : ℝ) - 23/1000) := by
      rw [← Real.rpow_add hd, ← Real.rpow_add hd]
      congr 1
      ring
    have hpos : 0 ≤ d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ)) := by positivity
    calc 24 * n * (ζ * d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ)))
        ≤ 24 * (m * d ^ (-(23/1000 : ℝ))) *
            ((2 * ζb * d ^ (-(4 * (11/5000 : ℝ)))) * d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ))) := by
          gcongr
      _ = 48 * m * ζb * (d ^ (-(23/1000 : ℝ)) * d ^ (-(4 * (11/5000 : ℝ))) *
            d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ))) := by ring
      _ = _ := by
          rw [hexp]
          field_simp
  have hF2 : (ζb / (ζb * d ^ (2 * (23/1000 : ℝ) + 2 * (1/100000 : ℝ)))) ^ 2 =
      d ^ (-(4 * (23/1000 : ℝ) + 4 * (1/100000 : ℝ))) := by
    rw [div_mul_cancel_left₀ hζb.ne', inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hd.le,
      ← Real.rpow_neg hd.le]
    congr 1
    norm_num
  have hF3 : lb / Gb ^ 3 ≤ 2 * d / g ^ 3 := by
    gcongr
  have hexp2 : d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ) - 4 * (11/5000 : ℝ) - 23/1000) *
      d ^ (-(4 * (23/1000 : ℝ) + 4 * (1/100000 : ℝ))) * d =
      d ^ (1 - 5 * (23/1000 : ℝ) - (1/100000 : ℝ)) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add_one hd.ne']
    congr 1
    ring
  rw [mul_div_assoc, hF2]
  calc 24 * n * (ζ * d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ))) / (c4 * m * ζb) *
        d ^ (-(4 * (23/1000 : ℝ) + 4 * (1/100000 : ℝ))) * (lb / Gb ^ 3)
      ≤ 48 / c4 * d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ) - 4 * (11/5000 : ℝ) - 23/1000) *
        d ^ (-(4 * (23/1000 : ℝ) + 4 * (1/100000 : ℝ))) * (2 * d / g ^ 3) := by
        gcongr
    _ = 96 / (c4 * g ^ 3) * (d ^ (4 * (11/5000 : ℝ) + 3 * (1/100000 : ℝ) - 4 * (11/5000 : ℝ) - 23/1000) *
        d ^ (-(4 * (23/1000 : ℝ) + 4 * (1/100000 : ℝ))) * d) := by
        field_simp
        ring
    _ = _ := by rw [hexp2]

end Aux3V2

end Z6
