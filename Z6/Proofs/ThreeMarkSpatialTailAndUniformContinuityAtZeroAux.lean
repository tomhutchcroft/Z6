module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10

/-! # Three-mark spatial tail: helper layer 1 -/

public section

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6
namespace Auxiliary853

/-- The expected sum of a weight over the root cluster is the weighted sum of the two-point
function. -/
theorem lintegral_tsum_cluster (L : ℕ) (β : ℝ≥0) (w : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, ∑' x : cluster ω 0, w x ∂percolationMeasure L β = ∑' x, w x * twoPoint L β x := by
  have h : ∀ ω : Bond → Bool, ∑' x : cluster ω 0, w x =
      ∑' x, {ω' : Bond → Bool | x ∈ cluster ω' 0}.indicator (fun _ => w x) ω := by
    intro ω
    classical
    rw [tsum_subtype (cluster ω 0) w]
    refine tsum_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [h]
  rw [lintegral_tsum fun x => (measurable_const.indicator
    (measurableSet_mem_cluster x)).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_indicator_const (measurableSet_mem_cluster x), twoPoint]

/-- Below the threshold the root cluster is almost surely a finite set. -/
theorem ae_cluster_finset {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∃ A : Finset (Fin 6 → ℤ), cluster ω 0 = (A : Set (Fin 6 → ℤ)) := by
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω h
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h'
    exact h (by rw [h']; rfl)
  exact ⟨hfin.toFinset, by simp⟩

/-- The expected number of sites of the root cluster in a set is the two-point tail sum. -/
theorem lintegral_finLift_filter_card {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (out : (Fin 6 → ℤ) → Prop) [DecidablePred out] :
    ∫⁻ ω, finLift (fun A => ((A.filter out).card : ℝ≥0∞)) (cluster ω 0) ∂percolationMeasure L β =
      ∑' x, if out x then twoPoint L β x else 0 := by
  have h := lintegral_tsum_cluster L β (fun x => if out x then 1 else 0)
  have h2 : ∑' x, (if out x then (1 : ℝ≥0∞) else 0) * twoPoint L β x =
      ∑' x, if out x then twoPoint L β x else 0 :=
    tsum_congr fun x => by by_cases hx : out x <;> simp [hx]
  rw [← h2, ← h]
  refine lintegral_congr_ae ((ae_cluster_finset hβ).mono fun ω ⟨A, hA⟩ => ?_)
  show finLift (fun A => ((A.filter out).card : ℝ≥0∞)) (cluster ω 0) =
    ∑' x : cluster ω 0, if out x then (1 : ℝ≥0∞) else 0
  rw [hA, finLift_coe, Finset.tsum_subtype' A (fun x => if out x then (1 : ℝ≥0∞) else 0),
    Finset.sum_boole]

/-- The spatial second moment as a two-point sum. -/
theorem spatialSecondMoment_eq_tsum (L : ℕ) (β : ℝ≥0) :
    spatialSecondMoment L β =
      ∑' x, ENNReal.ofReal (‖latticeEuclid x‖ ^ 2) * twoPoint L β x := by
  have hn : ∀ x : Fin 6 → ℤ, ‖latticeEuclid x‖ ^ 2 = ∑ i, (((x i : ℤ) : ℝ)) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [latticeEuclid]
  rw [← lintegral_tsum_cluster]
  simp_rw [hn]
  rfl

/-- The tail of the two-point function beyond radius `R ξ` is at most `1/R²` of `χ`. -/
theorem tail_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {R : ℝ} (hR : 0 < R)
    (out : (Fin 6 → ℤ) → Prop) [DecidablePred out]
    (hout : ∀ x, out x → R * corrLength L β < ‖latticeEuclid x‖) :
    (∑' x, if out x then twoPoint L β x else 0) / susceptibility L β ≤
      (ENNReal.ofReal R ^ 2)⁻¹ := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hχtop := susceptibility_lt_top hβ
  have hS : spatialSecondMoment L β = ENNReal.ofReal (corrLength L β ^ 2) * susceptibility L β := by
    have h1 : (spatialSecondMoment L β).toReal = corrLength L β ^ 2 * chiReal L β := by
      rw [corrLength_sq, xiSqReal, Real.toNNReal_coe, div_mul_cancel₀ _ hχ.ne']
    rw [← ENNReal.ofReal_toReal (spatialSecondMoment_lt_top hβ).ne, h1,
      ENNReal.ofReal_mul (by positivity), chiReal_coe, ENNReal.ofReal_toReal hχtop.ne]
  have hc : ENNReal.ofReal ((R * corrLength L β) ^ 2) *
      (∑' x, if out x then twoPoint L β x else 0) ≤
      ENNReal.ofReal (corrLength L β ^ 2) * susceptibility L β := by
    rw [← hS, spatialSecondMoment_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : out x
    · simp only [hx, ite_true]
      gcongr
      exact (hout x hx).le
    · simp [hx]
  have hpos : 0 < ENNReal.ofReal ((R * corrLength L β) ^ 2) :=
    ENNReal.ofReal_pos.2 (by positivity)
  have hχ0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  rw [ENNReal.div_le_iff hχ0 hχtop.ne]
  calc (∑' x, if out x then twoPoint L β x else 0)
      ≤ ENNReal.ofReal (corrLength L β ^ 2) * susceptibility L β /
          ENNReal.ofReal ((R * corrLength L β) ^ 2) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hc
    _ = (ENNReal.ofReal R ^ 2)⁻¹ * susceptibility L β := by
        rw [div_eq_mul_inv, mul_right_comm, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hR.le,
          ← ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 2
        field_simp

/-- Monotonicity of the volume-biased expectation. -/
theorem volumeBiased_mono (L : ℕ) (β : ℝ≥0) {F G : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A, F A ≤ G A) : volumeBiased L β F ≤ volumeBiased L β G :=
  ENNReal.div_le_div_right (lintegral_mono fun _ => mul_le_mul_right (h _) _) _

/-- The volume-biased expectation as an integral against a measure. -/
theorem volumeBiased_eq_lintegral {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β F = ∫⁻ ω, F (cluster ω 0) ∂((susceptibility L β)⁻¹ •
      (percolationMeasure L β).withDensity fun ω => ((cluster ω 0).encard : ℝ≥0∞)) := by
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀
    measurable_encard_cluster.aemeasurable (aemeasurable_comp_cluster' hβ F), volumeBiased,
    div_eq_mul_inv, mul_comm]
  rfl

/-- Cauchy-Schwarz for the volume-biased expectation. -/
theorem volumeBiased_mul_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => F A * G A) ≤
      volumeBiased L β (fun A => F A ^ 2) ^ (1 / 2 : ℝ) *
        volumeBiased L β (fun A => G A ^ 2) ^ (1 / 2 : ℝ) := by
  simp only [volumeBiased_eq_lintegral hβ]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq
    ((susceptibility L β)⁻¹ • (percolationMeasure L β).withDensity fun ω =>
      ((cluster ω 0).encard : ℝ≥0∞)) Real.HolderConjugate.two_two
    (f := fun ω => F (cluster ω 0)) (g := fun ω => G (cluster ω 0))
    (aemeasurable_comp_cluster' hβ F |>.mono_ac
      (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)))
    (aemeasurable_comp_cluster' hβ G |>.mono_ac
      (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)))
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using h

/-- Normalized volume of a finite set, in `ℝ≥0∞`. -/
theorem ofReal_normalizedVolume_coe (L : ℕ) (β : ℝ≥0) (hζ : 0 < zetaReal L β)
    (A : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal (normalizedVolume L β (A : Set (Fin 6 → ℤ))) =
      (A.card : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) := by
  rw [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_natCast]

theorem zetaReal_pos' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < zetaReal L β :=
  zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))

/-- The biased law of the outside fraction against the normalized volume is the unnormalized
count divided by `ζ χ`. -/
theorem q_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (out : (Fin 6 → ℤ) → Prop) [DecidablePred out] :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
        finLift (fun F => ((F.filter out).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A) =
      (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        finLift (fun A => ((A.filter out).card : ℝ≥0∞)) (cluster ω 0) ∂percolationMeasure L β) /
        ENNReal.ofReal (zetaReal L β) / susceptibility L β := by
  have hζ := zetaReal_pos' hβ
  have hζ0 : (ENNReal.ofReal (zetaReal L β))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hζ).ne'
  rw [volumeBiased, div_eq_mul_inv _ (ENNReal.ofReal (zetaReal L β)), ← lintegral_mul_const' _ _ hζ0]
  congr 1
  refine lintegral_congr_ae ((ae_cluster_finset hβ).mono fun ω ⟨A, hA⟩ => ?_)
  simp only [hA, finLift_coe, ofReal_normalizedVolume_coe L β hζ, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, div_eq_mul_inv]
  by_cases h0 : A.card = 0
  · simp [h0]
  · have hn : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
    calc (A.card : ℝ≥0∞) * ((A.card : ℝ≥0∞) * (ENNReal.ofReal (zetaReal L β))⁻¹ *
          (((A.filter out).card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹))
        = ((A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * ((A.card : ℝ≥0∞) *
          ((A.filter out).card : ℝ≥0∞) * (ENNReal.ofReal (zetaReal L β))⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _), one_mul]

/-- Ordered pairs with a vertex outside, divided by `χ ζ`, are at most twice `q`. -/
theorem p_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (out : (Fin 6 → ℤ) → Prop) [DecidablePred out] :
    (∫⁻ ω, finLift (fun A => (((A.product A).filter (fun xy => out xy.1 ∨ out xy.2)).card : ℝ≥0∞))
        (cluster ω 0) ∂percolationMeasure L β) /
        (susceptibility L β * ENNReal.ofReal (zetaReal L β)) ≤
      2 * volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
        finLift (fun F => ((F.filter out).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A) := by
  have hζ := zetaReal_pos' hβ
  have hζ0 : ENNReal.ofReal (zetaReal L β) ≠ 0 := (ENNReal.ofReal_pos.2 hζ).ne'
  have hχ0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχt := (susceptibility_lt_top hβ).ne
  rw [q_eq hβ out]
  have hX : ∫⁻ ω, finLift (fun A => (((A.product A).filter
        (fun xy => out xy.1 ∨ out xy.2)).card : ℝ≥0∞)) (cluster ω 0) ∂percolationMeasure L β ≤
      2 * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        finLift (fun A => ((A.filter out).card : ℝ≥0∞)) (cluster ω 0) ∂percolationMeasure L β := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono_ae ((ae_cluster_finset hβ).mono fun ω ⟨A, hA⟩ => ?_)
    simp only [hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      Finset.product_eq_sprod]
    have hsub : (A ×ˢ A).filter (fun xy => out xy.1 ∨ out xy.2) ⊆
        (A.filter out) ×ˢ A ∪ A ×ˢ (A.filter out) := by
      intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_product] at hxy
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
      rcases hxy.2 with h | h
      · exact Or.inl ⟨⟨hxy.1.1, h⟩, hxy.1.2⟩
      · exact Or.inr ⟨hxy.1.1, hxy.1.2, h⟩
    have hc : ((A ×ˢ A).filter (fun xy => out xy.1 ∨ out xy.2)).card ≤
        2 * (A.card * (A.filter out).card) := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_product]
      nlinarith
    calc (((A ×ˢ A).filter (fun xy => out xy.1 ∨ out xy.2)).card : ℝ≥0∞)
        ≤ ((2 * (A.card * (A.filter out).card) : ℕ) : ℝ≥0∞) := by exact_mod_cast hc
      _ = 2 * ((A.card : ℝ≥0∞) * ((A.filter out).card : ℝ≥0∞)) := by push_cast; ring
  calc _ ≤ (2 * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        finLift (fun A => ((A.filter out).card : ℝ≥0∞)) (cluster ω 0) ∂percolationMeasure L β) /
        (susceptibility L β * ENNReal.ofReal (zetaReal L β)) := ENNReal.div_le_div_right hX _
    _ = _ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hχ0) (Or.inl hχt)]
      ring

/-- The fourth biased moment of the normalized volume is finite. -/
theorem volumeBiased_sq_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) < ⊤ := by
  have hζ := zetaReal_pos' hβ
  have hχ0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hc : ((ENNReal.ofReal (zetaReal L β))⁻¹) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hζ).ne')
  refine ENNReal.div_lt_top ?_ hχ0
  show ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ 2 ∂percolationMeasure L β ≠ ⊤
  have : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ 2 ∂percolationMeasure L β =
      (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 3 ∂percolationMeasure L β) *
        ((ENNReal.ofReal (zetaReal L β))⁻¹) ^ 2 := by
    rw [← lintegral_mul_const' _ _ hc]
    refine lintegral_congr_ae ((ae_cluster_finset hβ).mono fun ω ⟨A, hA⟩ => ?_)
    simp only [hA, ofReal_normalizedVolume_coe L β hζ, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, div_eq_mul_inv]
    ring
  rw [this]
  exact ENNReal.mul_ne_top (lintegral_encard_pow_lt_top hβ 3).ne hc

/-- The outside fraction is at most one. -/
theorem finLift_frac_le_one (out : (Fin 6 → ℤ) → Prop) [DecidablePred out]
    (A : Set (Fin 6 → ℤ)) :
    finLift (fun F : Finset (Fin 6 → ℤ) => ((F.filter out).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A ≤ 1 := by
  unfold finLift
  split_ifs with h
  · refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast Finset.card_filter_le _ _
  · exact zero_le_one

/-- The biased mean of the outside fraction is the normalized tail. -/
theorem volumeBiased_frac {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (out : (Fin 6 → ℤ) → Prop) [DecidablePred out] :
    volumeBiased L β (finLift (fun F : Finset (Fin 6 → ℤ) =>
        ((F.filter out).card : ℝ≥0∞) / (F.card : ℝ≥0∞))) =
      (∑' x, if out x then twoPoint L β x else 0) / susceptibility L β := by
  rw [volumeBiased, ← lintegral_finLift_filter_card hβ out]
  congr 1
  refine lintegral_congr_ae ((ae_cluster_finset hβ).mono fun ω ⟨A, hA⟩ => ?_)
  simp only [hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    div_eq_mul_inv]
  by_cases h0 : A.card = 0
  · have : (A.filter out).card = 0 := Nat.eq_zero_of_le_zero
      (h0 ▸ Finset.card_filter_le _ _)
    simp [h0, this]
  · have hn : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
    rw [mul_comm (((A.filter out).card : ℝ≥0∞)), ← mul_assoc,
      ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _), one_mul]

/-- Part one of the target: the spatial tail of the three-mark law. -/
theorem spatial_tail {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {R : ℝ} (hR : 0 < R) :
    let outside := fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖
    let p := (∫⁻ ω, finLift (fun A =>
          ((A.product A).filter (fun xy => outside xy.1 ∨ outside xy.2)).card) (cluster ω 0)
        ∂percolationMeasure L β) / (susceptibility L β * ENNReal.ofReal (zetaReal L β))
    let q := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
      finLift (fun F => ((F.filter outside).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A)
    let b₄ := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2)
    let τ := (∑' x, if outside x then twoPoint L β x else 0) / susceptibility L β
    b₄ < ⊤ ∧ τ < ⊤ ∧ p ≤ 2 * q ∧
    2 * q ≤ 2 * b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) ∧
    2 * b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) ≤ 2 * b₄ ^ (1 / 2 : ℝ) / ENNReal.ofReal R := by
  intro outside p q b₄ τ
  have hτ : τ ≤ (ENNReal.ofReal R ^ 2)⁻¹ := tail_le hβ hξ hR outside fun _ h => h
  have hRpos : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  have hτhalf : τ ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal R)⁻¹ := by
    calc τ ^ (1 / 2 : ℝ) ≤ ((ENNReal.ofReal R ^ 2)⁻¹) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hτ (by norm_num)
      _ = (ENNReal.ofReal R)⁻¹ := by
          rw [ENNReal.inv_rpow]
          congr 1
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  have hq : q ≤ b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) := by
    refine (volumeBiased_mul_le hβ _ _).trans ?_
    gcongr
    calc volumeBiased L β (fun A => finLift (fun F : Finset (Fin 6 → ℤ) =>
            ((F.filter outside).card : ℝ≥0∞) / (F.card : ℝ≥0∞)) A ^ 2)
        ≤ volumeBiased L β (finLift (fun F : Finset (Fin 6 → ℤ) =>
            ((F.filter outside).card : ℝ≥0∞) / (F.card : ℝ≥0∞))) :=
          volumeBiased_mono L β fun A => by
            have h := finLift_frac_le_one outside A
            calc _ = _ * _ := sq _
              _ ≤ _ * 1 := mul_le_mul_right h _
              _ = _ := mul_one _
      _ = τ := volumeBiased_frac hβ outside
  refine ⟨volumeBiased_sq_lt_top hβ, ?_, p_le hβ outside, ?_, ?_⟩
  · exact hτ.trans_lt (ENNReal.inv_lt_top.2 (ENNReal.pow_pos hRpos 2))
  · calc 2 * q ≤ 2 * (b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  · calc 2 * b₄ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) ≤
        2 * b₄ ^ (1 / 2 : ℝ) * (ENNReal.ofReal R)⁻¹ := by gcongr
      _ = _ := (div_eq_mul_inv _ _).symm

end Auxiliary853
end Z6
