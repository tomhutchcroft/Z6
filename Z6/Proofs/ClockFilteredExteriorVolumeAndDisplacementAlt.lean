module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Foundations.RootedLaw
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Filtered exterior volume and displacement

clk:exterior-cap
-/

public section

open MeasureTheory Filter UnitAddTorus Classical Set Asymptotics ProbabilityTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise ComplexConjugate Topology
open scoped DiscreteConvolution RealInnerProductSpace Classical

namespace Z6

namespace Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement

/-- The stopped comparison with the entry coupling makes the inverse clock at most one. -/
theorem scales {L : ℕ} {δ M c₀ T A : ℝ} {K K' : ℕ → ℝ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hA : 0 < A) (hlarge : ⌈c₀⁻¹ * (A + 1)⌉₊ ≤ L)
    (he : EntryHistory L δ M c₀ K K' T) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T)
    (hl : 0 < flowLambda L β) (hn : 0 < clockScale L β)
    (hr : 0 < (rangeCount L : ℝ) * flowG L β * chiReal L β)
    (hi : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
      A * flowLambda L β ^ (1 : ℝ)) :
    flowLambda L β ≤ 1 ∧ 1 ≤ clockScale L β := by
  have hR : (L : ℝ) ≤ rangeCount L := by
    exact_mod_cast (show L ≤ rangeCount L by have := two_mul_le_rangeCount L; omega)
  have hR0 : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hbound : c₀⁻¹ * (A + 1) ≤ (rangeCount L : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr hlarge).trans hR)
  have hsmall : (A + 1) * flowLambda L β ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Auxiliary269.lambda_le_of_stopped hL he hβ hs ht).2
      (by positivity : 0 ≤ A + 1)).trans ?_
    rw [entryJ, ← mul_assoc, ← div_eq_mul_inv, div_le_one hR0, mul_comm]
    exact hbound
  rw [Real.rpow_one] at hi
  constructor
  · nlinarith only [hsmall, mul_pos hA hl]
  · apply (inv_le_one₀ hn).mp
    linarith only [hi, hsmall, hl, inv_pos.mpr hr]

/-- The common denominator in both tails absorbs a full power of the coupling. -/
theorem tail {δ g G x a R : ℝ} {J : ℕ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hδ : δ ≤ 1e-8) (hg : 0 < g) (hG : g * x ^ (2 / 7 + δ / 8 : ℝ) ≤ G)
    (hJ : 3 < (J : ℝ) * a) (hR : 0 ≤ R) :
    R / ((x ^ (-a)) ^ J * G ^ 2 * x) ≤ R / g ^ 2 * x ^ min 1 a := by
  have hG0 : 0 < g * x ^ (2 / 7 + δ / 8 : ℝ) := by positivity
  have hGp := hG0.trans_le hG
  have hd : g ^ 2 * x ^ (-1 : ℝ) ≤ (x ^ (-a)) ^ J * G ^ 2 * x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hG0.le hG 2) (by positivity : 0 ≤ (x ^ (-a)) ^ J)) hx.le)
    calc
      _ ≤ g ^ 2 * x ^ (-a * J + (2 / 7 + δ / 8) * (2 : ℕ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply Real.rpow_le_rpow_of_exponent_ge hx hx1
        push_cast
        linarith only [hδ, hJ]
      _ = _ := by
        rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one,
          Real.rpow_mul_natCast hx.le, Real.rpow_mul_natCast hx.le]
        ring
  calc
    _ ≤ R / (g ^ 2 * x ^ (-1 : ℝ)) := div_le_div_of_nonneg_left hR (by positivity) hd
    _ = R / g ^ 2 * x ^ (1 : ℝ) := by
      rw [Real.rpow_neg hx.le, div_mul_eq_div_div, div_inv_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (min_le_left _ _)) (by positivity)

/-- Add the two capped estimates and the tails with one common error exponent. -/
theorem combine {δ g G x e C V D k v d : ℝ} {J m : ℕ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hδ : δ ≤ 1e-8) (hg : 0 < g)
    (hG : g * x ^ (2 / 7 + δ / 8 : ℝ) ≤ G) (he : 0 < e)
    (hJ : 3 < (J : ℝ) * (e / 4)) (hC : 0 < C) (hV : 0 < V) (hD : 0 < D)
    (hv : v ≤ C * k / (m : ℝ) ^ 3 + C * x ^ (-(e / 4)) * 8 ^ m * x ^ (e / 2) +
      V / ((x ^ (-(e / 4))) ^ J * G ^ 2 * x))
    (hd : d ≤ C * k / (m : ℝ) ^ 3 + C * x ^ (-(e / 4)) * 8 ^ m * x ^ (e / 2) +
      D / ((x ^ (-(e / 4))) ^ J * G ^ 2 * x)) :
    let c : Set.Ioi (0 : ℝ) := ⟨min 1 (e / 4), lt_min one_pos (by positivity)⟩
    v + d ≤ 2 * C * k / (m : ℝ) ^ 3 + clockAdmissibleError
      [⟨2 * C, 0, ⟨8, by norm_num⟩, c⟩, ⟨(V + D) / g ^ 2, 0, ⟨1, le_rfl⟩, c⟩] m x := by
  have hf : C * x ^ (-(e / 4)) * 8 ^ m * x ^ (e / 2) ≤
      C * 8 ^ m * x ^ min 1 (e / 4) := by
    calc
      _ = C * 8 ^ m * (x ^ (-(e / 4)) * x ^ (e / 2)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hx]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge hx hx1
        linarith only [min_le_right (1 : ℝ) (e / 4)]
  have ht := tail hx hx1 hδ hg hG hJ (add_pos hV hD).le
  simp only [clockAdmissibleError, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, NNReal.coe_zero, Real.rpow_zero, one_pow, mul_one]
  rw [add_div] at ht
  simp only [div_eq_mul_inv] at hv hd hf ht ⊢
  linarith only [hv, hd, hf, ht]

/-- A finite upper bound after normalization also proves integrability. -/
theorem normalized {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {μ : Measure α} {f : α → ℝ} {d Λ b r : ℝ} {W : ℕ → ℝ} {σ : Measure ℕ}
    (hf : ∀ x, 0 ≤ f x) (hd : 0 < d) (hΛ : 0 < Λ) (hr : 0 ≤ r)
    (hW : ∀ N, 0 ≤ W N) (hσ : Integrable W σ) (hb : Λ * (∫ N, W N ∂σ) ≤ b)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) / ENNReal.ofReal d ≤
      ENNReal.ofReal Λ * (∫⁻ N, ENNReal.ofReal (W N) ∂σ) + ENNReal.ofReal r) :
    Integrable f μ ∧ (∫ x, f x ∂μ) / d ≤ b + r := by
  have hi : 0 ≤ (∫ N, W N ∂σ) := integral_nonneg hW
  rw [← ofReal_integral_eq_lintegral_ofReal hσ (ae_of_all σ hW),
    ← ENNReal.ofReal_mul hΛ.le, ← ENNReal.ofReal_add (mul_nonneg hΛ.le hi) hr,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (add_nonneg (mul_nonneg hΛ.le hi) hr)] at h
  have hnon : 0 ≤ᵐ[μ] f := ae_of_all μ hf
  have hi' : Integrable f μ :=
    ⟨(measurable_of_countable f).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnon).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hnon, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (add_nonneg (mul_nonneg hΛ.le hi) hr) hd.le)] at h
  exact ⟨hi', ((div_le_iff₀ hd).mpr h).trans (add_le_add_left hb _)⟩

/-- Apply the split to the normalized K law. -/
theorem volume {L : ℕ} {β : ℝ≥0} {μ ν σ : Measure ℕ} {Λ b V t : ℝ}
    {W : ℕ → ℝ} {M : ℝ≥0∞}
    (hz : 0 < zetaReal L β) (hu : 0 < cycleUnitU L β 2) (hΛ : 0 < Λ)
    (hV : 0 < V) (ht : 0 < t) (hW : ∀ N, 0 ≤ W N)
    (hσ : Integrable W σ) (hb : Λ * (∫ N, W N ∂σ) ≤ b)
    (hs : clockMuK L β = μ + ν)
    (hc : (∫⁻ N, ENNReal.ofReal (W N) ∂μ) / ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β) ≤
      ENNReal.ofReal Λ * (∫⁻ N, ENNReal.ofReal (W N) ∂σ))
    (hr : (∫⁻ N, ENNReal.ofReal (W N) ∂ν) / ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β) ≤
      M / ENNReal.ofReal t)
    (hM : M ≤ ENNReal.ofReal V) :
    Integrable W (clockK L β) ∧ (∫ N, W N ∂clockK L β) ≤ b + V / t := by
  suffices Integrable W (clockK L β) ∧ (∫ N, W N ∂clockK L β) / 1 ≤ b + V / t by
    simpa only [div_one] using this
  refine normalized hW one_pos hΛ (by positivity) hW hσ hb ?_
  rw [clockK, hs, lintegral_smul_measure, smul_eq_mul, lintegral_add_measure,
    ENNReal.ofReal_one, div_one, ENNReal.ofReal_inv_of_pos (mul_pos hu hz),
    ← ENNReal.div_eq_inv_mul, ENNReal.add_div, ENNReal.ofReal_div_of_pos ht]
  exact add_le_add hc (hr.trans (ENNReal.div_le_div_right hM _))

/-- Cancel the third power of the susceptibility from the labelled tail. -/
theorem labelledTail {L : ℕ} {β : ℝ≥0} {Λ D : ℝ} {J : ℕ} {w : Site → ℝ}
    (hχ : 0 < chiReal L β) (hG : 0 < flowG L β) (hl : 0 < flowLambda L β)
    (hΛ : 0 < Λ) (hw : ∀ v, 0 ≤ w v)
    (hi : Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
      w (p.2.2.2 - p.2.2.1)) (clockLabelledMeasure L β))
    (h : clockLabelledH L β w (fun _ => 1) ≤ D * chiReal L β ^ 3) :
    ENNReal.ofReal ((Λ ^ J)⁻¹) *
      (∫⁻ p, ENNReal.ofReal (w (p.2.2.2 - p.2.2.1)) ∂clockLabelledMeasure L β) /
      ENNReal.ofReal (cycleUnitU L β 2) ≤
      ENNReal.ofReal (D / (Λ ^ J * flowG L β ^ 2 * flowLambda L β)) := by
  simp only [clockLabelledH, mul_one] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p => hw _)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Λ ^ J)⁻¹), cycleUnitU_two,
    ← ENNReal.ofReal_div_of_pos (by positivity : 0 < flowG L β ^ 2 * chiReal L β ^ 3 *
      flowLambda L β)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) ?_
  exact le_of_eq (by field_simp)

/-- Pass from the scalar squared distance used in the split to the displacement vector. -/
theorem displacement {L : ℕ} {β : ℝ≥0} {Λ b r : ℝ} {W : ℕ → ℝ}
    {σ : Measure ℕ} {R : ℝ≥0∞} (hξ : 0 < corrLength L β) (hu : 0 < cycleUnitU L β 2)
    (hΛ : 0 < Λ) (hr : 0 ≤ r) (hW : ∀ N, 0 ≤ W N)
    (hσ : Integrable W σ) (hb : Λ * (∫ N, W N ∂σ) ≤ b)
    (hc : (∫⁻ p, ENNReal.ofReal (‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 /
      corrLength L β ^ 2) * ENNReal.ofReal (W p.2.1) ∂clockLabelledMeasure L β) /
      ENNReal.ofReal (cycleUnitU L β 2) ≤
      ENNReal.ofReal Λ * (∫⁻ N, ENNReal.ofReal (W N) ∂σ) + R)
    (hR : R ≤ ENNReal.ofReal r) :
    let Y (p : (Finset Site × Finset Bond) × ℕ × Site × Site) :=
      ‖clockDisplacement L β p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
    Integrable Y (clockLabelledMeasure L β) ∧
      (∫ p, Y p ∂clockLabelledMeasure L β) / cycleUnitU L β 2 ≤ b + r := by
  intro Y
  have hy (p) : 0 ≤ Y p := mul_nonneg (sq_nonneg _) (hW _)
  refine normalized hy hu hΛ hr hW hσ hb ?_
  refine le_trans ?_ (hc.trans (add_le_add_right hR _))
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro p
  dsimp only [Y]
  rw [ENNReal.ofReal_mul (sq_nonneg _), clockDisplacement, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hξ), mul_pow, inv_pow, mul_comm (_ : ℝ)⁻¹, ← div_eq_mul_inv]

/-- Domination of a finite-cluster mark lifts to the volume-biased bracket. -/
theorem biased {L : ℕ} {β : ℝ≥0} {F : Finset Site → ℝ≥0} {G : Set Site → ℝ}
    {B : ℝ} (h : ∀ A : Finset Site, (F A : ℝ) ≤ G A)
    (hb : volumeBiased L β (fun A => ENNReal.ofReal (G A)) ≤ ENNReal.ofReal B) :
    volumeBiased L β (finLift fun A => (F A : ℝ≥0∞)) ≤ ENNReal.ofReal B := by
  refine le_trans ?_ hb
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro cfg
  dsimp only
  gcongr
  by_cases hf : (cluster cfg 0).Finite
  · rw [finLift, dite_eq_left hf, ENNReal.coe_nnreal_eq]
    simpa only [Set.Finite.coe_toFinset] using ENNReal.ofReal_le_ofReal (h hf.toFinset)
  · simp [finLift, hf]

/-- Rewrite the stopped moment with the real power inside the positive-part map. -/
theorem moment {L : ℕ} {β : ℝ≥0} {J : ℕ} {z V : ℝ} (hz : 0 < zetaReal L β)
    (hv : z ≤ V) (hm : volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A) ^ (J + 2 - 1)) = ENNReal.ofReal z) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ (J + 1))) ≤
      ENNReal.ofReal V := by
  have h (A : Set Site) : 0 ≤ normalizedVolume L β A :=
    div_nonneg ENNReal.toReal_nonneg hz.le
  simp_rw [fun A => ENNReal.ofReal_pow (h A)]
  exact hm.le.trans (ENNReal.ofReal_le_ofReal hv)

/-- The volume cap is invariant under translation and increasing at fixed labels. -/
theorem volumeCap {L : ℕ} {β : ℝ≥0} {Λ B : ℝ} (hz : 0 < zetaReal L β) (hΛ : 0 < Λ)
    (hmark : ∀ A : Finset Site, let Z := normalizedVolume L β A
      Λ * (Z ^ 2 * min Z Λ / Λ) ≤ Z ^ 3)
    (hB : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 3)) ≤
      ENNReal.ofReal B) :
    let cap (A : Finset Site) (_ _ : Site) :=
      Real.toNNReal (min (normalizedVolume L β A) Λ / Λ)
    let F (A : Finset Site) := Real.toNNReal (normalizedVolume L β A ^ 3)
    (∀ A u v, cap A u v ≤ 1) ∧
    (∀ A u v y, cap (y +ᵥ A) (y + u) (y + v) = cap A u v) ∧
    (∀ A B u v, A ⊆ B → u ∈ A → v ∈ A → cap A u v ≤ cap B u v) ∧
    (∀ A, Λ * ((∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2) ≤ (F A : ℝ)) ∧
    volumeBiased L β (finLift fun A => (F A : ℝ≥0∞)) ≤ ENNReal.ofReal B := by
  intro cap F
  have hZ (A : Finset Site) : normalizedVolume L β A = A.card / zetaReal L β := by
    simp [normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
  have hzA (A : Finset Site) : 0 ≤ normalizedVolume L β A := by rw [hZ]; positivity
  refine ⟨fun A _ _ => Real.toNNReal_le_one.mpr ((div_le_one hΛ).mpr (min_le_right _ _)),
    ?_, ?_, ?_, biased ?_ hB⟩
  · intro A u v y
    simp only [cap, hZ, Finset.card_vadd_finset]
  · intro A B _ _ hAB _ _
    apply Real.toNNReal_le_toNNReal
    rw [hZ, hZ]
    gcongr
  · intro A
    refine le_trans ?_ ((hmark A).trans (Real.le_coe_toNNReal _))
    have h0 := div_nonneg (le_min (hzA A) hΛ.le) hΛ.le
    simp only [cap, Real.coe_toNNReal _ h0, Finset.sum_const, nsmul_eq_mul]
    rw [hZ]
    exact le_of_eq (by ring)
  · intro A
    exact (Real.coe_toNNReal _ (pow_nonneg (hzA A) 3)).le

/-- The two forms of the pair average agree after interchanging the labels. -/
theorem shapeCap {L : ℕ} {β : ℝ≥0} {Λ B : ℝ}
    {cap : Finset Site → Site → Site → ℝ≥0}
    (hmark : ∀ A : Finset Site, A.Nonempty →
      Λ * ((∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2) ≤
        normalizedVolume L β A ^ 2 *
          ((∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (v - u)‖ ^ 2 / corrLength L β ^ 2) /
            (A.card : ℝ) ^ 2)) :
    let shape := finLift fun A : Finset Site =>
      (((A.card : ℝ) ^ 2 * corrLength L β ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2)
    let F (A : Finset Site) := Real.toNNReal (normalizedVolume L β A ^ 2 * shape A)
    let mixed := volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A ^ 2 * shape A))
    mixed < ⊤ → mixed.toReal ≤ B →
    (∀ A, Λ * ((∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2) ≤ (F A : ℝ)) ∧
    volumeBiased L β (finLift fun A => (F A : ℝ≥0∞)) ≤ ENNReal.ofReal B := by
  intro shape F mixed hfin hB
  constructor
  · intro A
    by_cases ha : A.Nonempty
    · refine (hmark A ha).trans (le_trans ?_ (Real.le_coe_toNNReal _))
      unfold shape
      rw [finLift_coe, Finset.sum_comm]
      simp_rw [← Finset.sum_div]
      exact le_of_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
      simp
  · have hb : mixed ≤ ENNReal.ofReal B :=
      (ENNReal.ofReal_toReal hfin.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hB)
    refine biased (G := fun A => normalizedVolume L β A ^ 2 * shape A) ?_ hb
    intro A
    apply (Real.coe_toNNReal _ _).le
    unfold shape
    rw [finLift_coe]
    positivity

end Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement

set_option linter.unusedVariables false in
/-- clk:exterior-cap -/
theorem clock_filtered_exterior_volume_and_displacement_of_inputs
    (h_clock_filtered_dominated_spectator_bound :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ cₑ > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (B : ℝ) (profileOrder : ℕ), 1 ≤ profileOrder → 0 ≤ B →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (Λ : ℝ), 1 ≤ Λ →
        ∀ (cap : Finset Site → Site → Site → ℝ≥0) (F : Finset Site → ℝ≥0),
          (∀ A u v, cap A u v ≤ 1) →
          (∀ A u v y, cap (y +ᵥ A) (y + u) (y + v) = cap A u v) →
          (∀ A B u v, A ⊆ B → u ∈ A → v ∈ A → cap A u v ≤ cap B u v) →
          let mark (A : Finset Site) :=
            (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2
          (∀ A, Λ * mark A ≤ (F A : ℝ)) →
          volumeBiased L β (finLift fun A => (F A : ℝ≥0∞)) ≤ ENNReal.ofReal B →
          ∀ m ≥ 3 * q + 10,
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L β) z N)
          let capClosure := F18.seedClockSum L β fun U _ b c N =>
            let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
              ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                  finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                    (clusterOff U ω x) ∂percolationMeasure L β)
            (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
          Integrable W capClosure ∧
          Λ * (∫ N, W N ∂capClosure) ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 3 +
              C * Λ * 8 ^ m * flowLambda L β ^ (cₑ / 2))
    (h_clock_exterior_volume_increasing_cap_split :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ Λ : ℝ, 1 ≤ Λ →
        let ζ := zetaReal L β
        let capSize := ENNReal.ofReal (Λ * ζ)
        let hcap (a : ℝ≥0∞) := a * min a capSize
        let htail (a : ℝ≥0∞) := a * (a - capSize)
        let volume (U : Finset Site) (ω : Bond → Bool) (x : Site) :=
          ((clusterOff U ω x).encard : ℝ≥0∞)
        let deficit (h : ℝ≥0∞ → ℝ≥0∞) (U : Finset Site) (x y : Site) :=
          (offMoment L β U 1 x).toReal *
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β).toReal -
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β).toReal
        let μ (h : ℝ≥0∞ → ℝ≥0∞) := F18.seedClockSum L β fun U _ b c N =>
          ENNReal.ofReal (F18.contactSum L U b c (deficit h U)) • Measure.dirac N
        let cap (A : Finset Site) (_ _ : Site) :=
          Real.toNNReal (min (normalizedVolume L β A) Λ / Λ)
        let capClosure := F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
        0 < ζ ∧ 0 < cycleUnitU L β 2 ∧
        Monotone hcap ∧ Monotone htail ∧
        (∀ a : ℕ, (a : ℝ≥0∞) ^ 2 = hcap a + htail a) ∧
        (∀ (U : Finset Site) (x y : Site), x ∉ U → y ∉ U →
          offMoment L β U 1 x < ⊤ ∧
          (∀ h ∈ [hcap, htail],
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β) < ⊤ ∧
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β) < ⊤ ∧
            0 ≤ deficit h U x y)) ∧
        clockMuK L β = μ hcap + μ htail ∧
        (∀ φ : ℕ → ℝ≥0∞,
          (∫⁻ N, φ N ∂μ hcap) / ENNReal.ofReal (cycleUnitU L β 2 * ζ) ≤
            ENNReal.ofReal Λ * (∫⁻ N, φ N ∂capClosure)) ∧
        (∀ A : Finset Site, let Z := normalizedVolume L β A
          Λ * (Z ^ 2 * min Z Λ / Λ) ≤ Z ^ 3) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 3)) ≤
          ENNReal.ofReal C)
    (h_clock_exterior_volume_tail_by_biased_moment :
      ∀ (J : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (Λ : ℝ) (φ : ℕ → ℝ≥0∞), 1 ≤ Λ → (∀ N, φ N ≤ 1) →
        let capSize := ENNReal.ofReal (Λ * zetaReal L β)
        let htail (a : ℝ≥0∞) := a * (a - capSize)
        let volume (U : Finset Site) (ω : Bond → Bool) (x : Site) :=
          ((clusterOff U ω x).encard : ℝ≥0∞)
        let deficit (h : ℝ≥0∞ → ℝ≥0∞) (U : Finset Site) (x y : Site) :=
          (offMoment L β U 1 x).toReal *
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β).toReal -
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β).toReal
        let μ (h : ℝ≥0∞ → ℝ≥0∞) := F18.seedClockSum L β fun U _ b c N =>
          ENNReal.ofReal (F18.contactSum L U b c (deficit h U)) • Measure.dirac N
        let moment := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ (J + 1)))
        0 < zetaReal L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < flowG L β ∧ 0 < flowLambda L β ∧
        moment < ⊤ ∧
        (∫⁻ N, φ N ∂μ htail) / ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β) ≤
          moment / ENNReal.ofReal (Λ ^ J * flowG L β ^ 2 * flowLambda L β))
    (h_clock_exterior_displacement_cap_and_tail :
      ∀ (J : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (Λ : ℝ) (φ : ℕ → ℝ≥0∞), 1 ≤ Λ → (∀ N, φ N ≤ 1) →
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let ySq (v : Site) := ‖latticeEuclid v‖ ^ 2 / ξ ^ 2
        let cap (_ : Finset Site) (u v : Site) := Real.toNNReal (min (ySq (v - u)) Λ / Λ)
        let mark (A : Finset Site) := (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / ζ ^ 2
        let shape (A : Finset Site) :=
          (∑ u ∈ A, ∑ v ∈ A, ySq (v - u)) / (A.card : ℝ) ^ 2
        let tail (v : Site) := ENNReal.ofReal ((1 + ‖latticeEuclid v‖ / ξ) ^ (2 * (J + 1)))
        let capClosure := F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
        let μ := clockLabelledMeasure L β
        0 < ξ ∧ 0 < ζ ∧ 0 < cycleUnitU L β 2 ∧
        (∀ A u v, cap A u v ≤ 1) ∧
        (∀ (A B : Finset Site) (u v : Site), A ⊆ B → u ∈ A → v ∈ A → cap A u v ≤ cap B u v) ∧
        (∀ A : Finset Site, A.Nonempty → let Z := normalizedVolume L β A
          0 ≤ mark A ∧ mark A ≤ Z ^ 2 ∧ Λ * mark A ≤ Z ^ 2 * shape A) ∧
        (∀ (U : Finset Site) (x x' y y' : Site), x ∉ U → y ∉ U →
          vertexDeficit L β U x x' y y' ≤ (percolationMeasure L β
            {cfg | x' ∈ clusterOff U cfg x ∧ y' ∈ clusterOff U cfg y ∧
              y ∈ clusterOff U cfg x}).toReal) ∧
        (∫⁻ p, tail (p.2.2.2 - p.2.2.1) ∂μ) < ⊤ ∧
        (∫⁻ p, ENNReal.ofReal (ySq (p.2.2.2 - p.2.2.1)) * φ p.2.1 ∂μ) /
            ENNReal.ofReal (cycleUnitU L β 2) ≤
          ENNReal.ofReal Λ * (∫⁻ N, φ N ∂capClosure) +
            ENNReal.ofReal ((Λ ^ J)⁻¹) * (∫⁻ p, tail (p.2.2.2 - p.2.2.1) ∂μ) /
              ENNReal.ofReal (cycleUnitU L β 2))
    (h_clock_labelled_displacement_polynomial_moment :
      ∀ (j : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let ξ := corrLength L β
          let χ := chiReal L β
          let w (v : Site) : ℝ := (1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j)
          let seed := finLift fun A : Finset Site => ∑ b ∈ A, ∑ c ∈ A, w (c - b)
          let spatial (x : Site) := w x * (twoPoint L β x).toReal
          0 < ξ ∧
          Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
            w (p.2.2.2 - p.2.2.1)) (clockLabelledMeasure L β) ∧
          Integrable (fun ω => seed (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          Summable spatial ∧
          clockLabelledH L β w (fun _ => 1) ≤ C * χ ^ 2 * clusterAverageReal L β seed ∧
          C * χ ^ 2 * clusterAverageReal L β seed = C * χ ^ 2 * (∑' x, spatial x) ∧
          C * χ ^ 2 * (∑' x, spatial x) ≤ C' * χ ^ 3)
    (h_clock_biased_cluster_shape_fourth_moment :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let ξ := corrLength L β
          let shape := finLift fun A : Finset Site =>
            (((A.card : ℝ) ^ 2 * ξ ^ 2)⁻¹ * ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2)
          let fourth := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 4))
          let square := volumeBiased L β (fun A => ENNReal.ofReal (shape A ^ 2))
          let mixed := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * shape A))
          0 < ξ ∧ 0 < chiReal L β ∧ fourth < ⊤ ∧ mixed < ⊤ ∧ square < ⊤ ∧
          Summable (fun x : Site => ‖latticeEuclid x‖ ^ 4 * (twoPoint L β x).toReal) ∧
          square.toReal ≤ twoPointMoment L β 4 / ξ ^ 4 ∧
          twoPointMoment L β 4 / ξ ^ 4 ≤ C ∧
          mixed.toReal ≤ Real.sqrt (fourth.toReal * square.toReal) ∧
          Real.sqrt (fourth.toReal * square.toReal) ≤ C)
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_stopped_normalized_volume_moments :
      ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_clock_geometric_filter_binomial_mass :
      ∀ (n : ℝ) (hn : 1 ≤ n) (m N : ℕ) (hm : 1 ≤ m),
    let p : Set.Icc (0 : ℝ) 1 := ⟨(4 * n)⁻¹, by
      constructor
      · exact inv_nonneg.mpr (by linarith)
      · exact inv_le_one_of_one_le₀ (by linarith)⟩
    let f (z : ℝ) := clockTest n z N
    let W := clockFilter m f
    ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧
    W = (N.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m) ∧
    W = (ProbabilityTheory.binomial N p).real {m} ∧
    (N < m → W = 0) ∧ 0 ≤ W ∧ W ≤ 1)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let Y (p : (Finset Site × Finset Bond) × ℕ × Site × Site) :=
            ‖clockDisplacement L β p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
          Integrable W (clockK L β) ∧ Integrable Y (clockLabelledMeasure L β) ∧
          (∫ N, W N ∂clockK L β) +
              (∫ p, Y p ∂clockLabelledMeasure L β) / cycleUnitU L β 2 ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam := by
  -- Fix the exponent and both powers before the entry data. The same order J
  -- handles the two tails, using biased moment J+1 and labelled weight J+1.
  obtain ⟨e, he, τ₀, hτ₀, spec⟩ := h_clock_filtered_dominated_spectator_bound
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  let c : Set.Ioi (0 : ℝ) := ⟨min 1 (e / 4), lt_min one_pos (by positivity)⟩
  refine ⟨c, c.property, [(0, ⟨8, by norm_num⟩, c), (0, ⟨1, le_rfl⟩, c)], τ₀, hτ₀, ?_⟩
  obtain ⟨J, hJ₀⟩ := exists_nat_gt (3 / (e / 4))
  have hJ := (div_lt_iff₀ (by positivity : 0 < e / 4)).mp hJ₀
  obtain ⟨Bv, hBv, Lv, splitV⟩ :=
    h_clock_exterior_volume_increasing_cap_split δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨Lt, tailV⟩ :=
    h_clock_exterior_volume_tail_by_biased_moment J δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨Ld, splitD⟩ :=
    h_clock_exterior_displacement_cap_and_tail J δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨_, D, _, hD, Lw, labelled⟩ :=
    h_clock_labelled_displacement_polynomial_moment (J + 1) δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨Bs, hBs, Ls, shape⟩ :=
    h_clock_biased_cluster_shape_fourth_moment δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨_, g, _, hg, scale⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨A, hA, La, scale⟩ := scale 1
  obtain ⟨V, hV, Lm, moments⟩ :=
    h_stopped_normalized_volume_moments (J + 2) δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  intro τ hτ hτ' Klook r₁ r₂ r₃ Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    cutC pairC tailC pivC srcC traceC splitC envC profileOrder hProfileOrder
  obtain ⟨C, hC, Lc, spec⟩ := spec τ hτ hτ' Klook r₁ r₂ r₃ Re ae radius threshold cut
    CI Cweak Cop Cprofile Cmark Cform cutC pairC tailC pivC srcC traceC splitC envC
    (Bv + Bs) profileOrder hProfileOrder (add_pos hBv hBs).le
  refine ⟨2 * C, by positivity,
    [⟨2 * C, 0, ⟨8, by norm_num⟩, c⟩, ⟨(V + D) / g ^ 2, 0, ⟨1, le_rfl⟩, c⟩],
    rfl, ?_, ?_, Lv + Lt + Ld + Lw + Ls + La + Lm + Lc + ⌈c₀⁻¹ * (A + 1)⌉₊ + 1, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> dsimp <;> positivity
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> rfl
  intro L hL T heS hstop hvar hloss β hβ hs ht m hm
  have hist := heS.1
  obtain ⟨_, _, _, _, hl, hn, hr, _, _, _, hG, hi⟩ :=
    scale L (by omega) T hist hstop β hβ hs ht
  obtain ⟨hl1, hn1⟩ := Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement.scales (by omega) hA (by omega) hist hβ hs ht hl hn hr hi
  let Λ := flowLambda L β ^ (-(e / 4))
  have hΛ : 1 ≤ Λ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by linarith only [he])
  have hΛ0 := one_pos.trans_le hΛ
  let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L β) z N)
  have hw (N) : 0 ≤ W N ∧ W N ≤ 1 :=
    (h_clock_geometric_filter_binomial_mass _ hn1 m N (by omega)).2.2.2.2
  let φ (N : ℕ) := ENNReal.ofReal (W N)
  have hφ (N) : φ N ≤ 1 := ENNReal.ofReal_le_one.mpr (hw N).2
  have hW (N) := (hw N).1
  specialize spec L (by omega) T heS hstop hvar hloss β hβ hs ht Λ hΛ
  -- Volume: test the split with the binomial mass and use the cubic majorant.
  obtain ⟨hz, hu, _, _, _, _, heq, hcap, hmark, hB⟩ :=
    splitV L (by omega) T hist hstop β hβ hs ht Λ hΛ
  obtain ⟨_, _, hG0, _, _, htail⟩ :=
    tailV L (by omega) T hist hstop β hβ hs ht Λ φ hΛ hφ
  obtain ⟨_, hv, hmv⟩ :=
    moments L (by omega) T hist β hβ hs ht (J + 2) (by omega) le_rfl
  have hM := Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement.moment (J := J) hz hv hmv
  obtain ⟨hv1, hvt, hvi, hvF, hvB⟩ := Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement.volumeCap hz hΛ0 hmark hB
  obtain ⟨hiv, hsv⟩ := spec _ _ hv1 hvt hvi hvF
    (hvB.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hBs.le))) m hm
  have hden : 0 < Λ ^ J * flowG L β ^ 2 * flowLambda L β := by positivity
  obtain ⟨hK, hk⟩ := Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement.volume hz hu hΛ0 hV hden hW hiv hsv heq (hcap φ) htail hM
  -- Displacement: use the mixed shape moment for the cap and the labelled
  -- polynomial moment for the excess.
  obtain ⟨hξ, _, _, hd1, hdi, hdmark, _, _, hd⟩ :=
    splitD L (by omega) T hist hstop β hβ hs ht Λ φ hΛ hφ
  obtain ⟨_, hχ, _, hfin, _, _, _, _, hmix, hbound⟩ :=
    shape L (by omega) T hist hstop β hβ hs ht
  obtain ⟨hdF, hdB⟩ := Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement.shapeCap (L := L) (β := β) (Λ := Λ)
    (cap := fun _ u v => Real.toNNReal
      (min (‖latticeEuclid (v - u)‖ ^ 2 / corrLength L β ^ 2) Λ / Λ))
    (fun U hU => (hdmark U hU).2.2) hfin (hmix.trans hbound)
  obtain ⟨hid, hsd⟩ := spec _ _ hd1 (by
    intro U u v y
    dsimp only
    rw [add_sub_add_left_eq_sub]) hdi hdF
    (hdB.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hBv.le))) m hm
  obtain ⟨_, hiw, _, _, hw₁, hw₂, hw₃⟩ :=
    labelled L (by omega) T hist hstop β hβ hs ht
  have hR := Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement.labelledTail (J := J) hχ hG0 hl hΛ0
    (w := fun v => (1 + ‖latticeEuclid v‖ / corrLength L β) ^ (2 * (J + 1)))
    (fun _ => by positivity) hiw (hw₁.trans (hw₂.le.trans hw₃))
  obtain ⟨hY, hy⟩ := Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement.displacement hξ hu hΛ0 (div_nonneg hD.le hden.le)
    hW hid hsd hd hR
  exact ⟨hK, hY, Auxiliary2991.ClockFilteredExteriorVolumeAndDisplacement.combine hl hl1 hδ hg hG he hJ hC hV hD hk hy⟩

end Z6
