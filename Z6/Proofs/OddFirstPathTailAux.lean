module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation

/-! # Odd-first path tails: helper lemmas -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2203

/-- Expansion of the odd-first exposure sum of a tuple test. -/
theorem ptl_es_eq (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (t : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a (fun _ A _ _ => t A) =
      ∑' A, ∑' B, Auxiliary164.Ex.coeff L root (a := a) (fun _ _ _ _ => 1) A B * t A *
        Auxiliary164.Ex.lawMeasure g L β (Auxiliary164.Ex.atom g (Set.univ \ (g.oddUnion A : Set (Fin 6 → ℤ)))
          Set.univ A B) := by
  rw [Auxiliary164.jo_expand L β g root a _ (fun _ _ _ _ _ _ => rfl)]
  refine tsum_congr fun A => tsum_congr fun B => ?_
  congr 1
  simpa using Auxiliary164.Ex.coeff_mul L root (a := a) (fun _ _ _ _ => (1 : ℝ≥0∞)) t A B

/-- Exposure sums of tuple tests are additive. -/
theorem ptl_es_add (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (t r : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a (fun _ A _ _ => t A + r A) =
      exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a (fun _ A _ _ => t A) +
      exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a (fun _ A _ _ => r A) := by
  rw [ptl_es_eq, ptl_es_eq, ptl_es_eq, ← tsum_add]
  refine tsum_congr fun A => ?_
  rw [← tsum_add]
  refine tsum_congr fun B => ?_
  rw [mul_add, add_mul]

/-- Exposure sums of tuple tests are additive over finite sums. -/
theorem ptl_es_sum (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    {ι : Type} (S : Finset ι) (t : ι → (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞) :
    exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a (fun _ A _ _ => ∑ k ∈ S, t k A) =
      ∑ k ∈ S, exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a
        (fun _ A _ _ => t k A) := by
  induction S using Finset.induction_on with
  | empty => simp [ptl_es_eq]
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    rw [ptl_es_add, ih]

/-- The law-form bridge: `parityClass`/`Set.InjOn` against the explicit odd-first law. -/
theorem ptl_es_law (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (a : Fin g.n → ℕ) (F : LabelledTest g a) :
    exposureSum L β g root
      (fun ω A => (∀ j ∈ g.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
        ∀ j ∈ g.parityClass false,
          (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some j)))
      η a F = exposureSum L β g root (Auxiliary164.joLaw g) η a F := by
  congr 1
  funext ω A
  rw [Auxiliary164.Ex.inj]
  simp only [Auxiliary164.joLaw, ContactGraph.parityClass, Finset.mem_filter, Finset.mem_univ, true_and]

theorem ptl_zpow_le {x z : ℝ} {e : ℤ} (hx : 1 ≤ x) (hz : x⁻¹ ≤ z) (he : -1 ≤ e)
    (he' : e ≤ 4) : z ^ e ≤ x ^ 5 * z ^ 4 := by
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := (inv_pos.mpr hx0).trans_le hz
  have hxz : 1 ≤ x * z := by
    have := mul_le_mul_of_nonneg_left hz hx0.le
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have h4 : 1 ≤ (x * z) ^ 4 := one_le_pow₀ hxz
  rcases (show e = -1 ∨ 0 ≤ e by omega) with rfl | he0
  · rw [zpow_neg_one]
    calc z⁻¹ ≤ x := (inv_le_comm₀ hx0 hz0).mp hz
      _ = x * 1 := (mul_one x).symm
      _ ≤ x * (x * z) ^ 4 := by gcongr
      _ = x ^ 5 * z ^ 4 := by ring
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he0
    rw [zpow_natCast]
    have hn : n ≤ 4 := by omega
    rcases le_total 1 z with h1 | h1
    · calc z ^ n ≤ z ^ 4 := pow_le_pow_right₀ h1 hn
        _ = 1 * z ^ 4 := (one_mul _).symm
        _ ≤ x ^ 5 * z ^ 4 := by gcongr; exact one_le_pow₀ hx
    · calc z ^ n ≤ 1 := pow_le_one₀ hz0.le h1
        _ ≤ (x * z) ^ 4 := h4
        _ = 1 * (x ^ 4 * z ^ 4) := by ring
        _ ≤ x * (x ^ 4 * z ^ 4) := by gcongr
        _ = x ^ 5 * z ^ 4 := by ring

theorem ptl_four_le {x z : ℝ} (j : ℕ) (hx : 0 < x) (hz : 0 ≤ z) :
    z ^ 4 ≤ x ^ 4 + z ^ (4 + j) / x ^ j := by
  rcases le_total z x with h | h
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hz h 4) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [le_div_iff₀ (by positivity), pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h j) (by positivity)

theorem ptl_avg_mono {L : ℕ} {β : ℝ≥0} {f g : Finset (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A, f A ≤ g A) : Auxiliary1205.avg L β f ≤ Auxiliary1205.avg L β g :=
  tsum_le_tsum fun A => mul_le_mul_right (h A) _

theorem ptl_avg_add {L : ℕ} {β : ℝ≥0} (f g : Finset (Fin 6 → ℤ) → ℝ≥0∞) :
    Auxiliary1205.avg L β (fun A => f A + g A) = Auxiliary1205.avg L β f + Auxiliary1205.avg L β g := by
  simp only [Auxiliary1205.avg, mul_add, tsum_add]

theorem ptl_avg_const {L : ℕ} {β : ℝ≥0} (c : ℝ≥0∞) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) :
    Auxiliary1205.avg L β (fun A => c * f A) = c * Auxiliary1205.avg L β f := by
  simp only [Auxiliary1205.avg, mul_left_comm _ c, ENNReal.tsum_mul_left]

/-- A cluster-weighted moment from a pointwise bound and an average bound. -/
theorem ptl_moment {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (e : ℤ) (f b : Finset (Fin 6 → ℤ) → ℝ≥0∞) {R : ℝ}
    (hpt : ∀ A, ENNReal.ofReal (Auxiliary1205.Z L β A ^ e) * f A ≤ b A)
    (hR : Auxiliary1205.avg L β b ≤ susceptibility L β * ENNReal.ofReal R) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^ e) * f A) ≤
      ENNReal.ofReal R := by
  have h := Auxiliary1205.avg_eq hb (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^ e) * f A)
  simp only [finLift_coe, Auxiliary1205.normalized_finset] at h
  simp only [Auxiliary1205.normalized_finset]
  rw [← ENNReal.mul_le_mul_iff_right (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    (susceptibility_lt_top hb).ne, ← h]
  exact (ptl_avg_mono hpt).trans hR

/-- The moment of the cutoff indicator. -/
theorem ptl_moment_cut {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {x t B : ℝ} (hx : 1 ≤ x) (ht : x⁻¹ ≤ t) {e : ℤ} (he : -1 ≤ e) (he' : e ≤ 4)
    (hB : Auxiliary1205.avg L β (fun A => ENNReal.ofReal (Auxiliary1205.Z L β A) ^ 4) ≤
      susceptibility L β * ENNReal.ofReal B) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^ e) *
      (if t ≤ normalizedVolume L β A then 1 else 0)) ≤ ENNReal.ofReal (x ^ 5 * B) := by
  refine ptl_moment hb e (fun A => if t ≤ normalizedVolume L β A then 1 else 0)
    (fun A => ENNReal.ofReal (x ^ 5) * ENNReal.ofReal (Auxiliary1205.Z L β A) ^ 4) (fun A => ?_) ?_
  · split_ifs with h
    · rw [Auxiliary1205.normalized_finset] at h
      have hz0 : 0 ≤ Auxiliary1205.Z L β A :=
        (inv_pos.mpr (show (0:ℝ) < x by linarith)).le.trans (ht.trans h)
      rw [mul_one, ← ENNReal.ofReal_pow hz0,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (ptl_zpow_le hx (ht.trans h) he he')
    · simp
  · rw [ptl_avg_const, ENNReal.ofReal_mul (by positivity), mul_left_comm]
    exact mul_le_mul_right hB _

/-- The moment of the volume tail. -/
theorem ptl_moment_big {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {x B : ℝ} (hx : 1 ≤ x) (j : ℕ) {e : ℤ} (he : -1 ≤ e) (he' : e ≤ 4)
    (hB : Auxiliary1205.avg L β (fun A => ENNReal.ofReal (Auxiliary1205.Z L β A) ^ (4 + j)) ≤
      susceptibility L β * ENNReal.ofReal B) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^ e) *
      (if x < normalizedVolume L β A then 1 else 0)) ≤ ENNReal.ofReal (x ^ 5 / x ^ j * B) := by
  have hx0 : 0 < x := by linarith
  refine ptl_moment hb e (fun A => if x < normalizedVolume L β A then 1 else 0)
    (fun A => ENNReal.ofReal (x ^ 5 / x ^ j) * ENNReal.ofReal (Auxiliary1205.Z L β A) ^ (4 + j))
    (fun A => ?_) ?_
  · split_ifs with h
    · rw [Auxiliary1205.normalized_finset] at h
      have hz : x⁻¹ ≤ Auxiliary1205.Z L β A := (inv_le_one_of_one_le₀ hx).trans (hx.trans h.le)
      have hz0 : 0 ≤ Auxiliary1205.Z L β A := hx0.le.trans h.le
      rw [mul_one, ← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((ptl_zpow_le hx hz he he').trans ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx0.le h.le j) (by positivity)) (by positivity)
    · simp
  · rw [ptl_avg_const, ENNReal.ofReal_mul (by positivity), mul_left_comm]
    exact mul_le_mul_right hB _

/-- The moment of the attachment-rate tail, through the average of `exc`. -/
theorem ptl_moment_attach {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {x t B Q : ℝ} (hx : 1 ≤ x) (ht : x⁻¹ ≤ t) (hB0 : 0 ≤ B) (hQ0 : 0 ≤ Q) (j : ℕ) {e : ℤ} (he : -1 ≤ e) (he' : e ≤ 4)
    (hB : Auxiliary1205.avg L β (fun A => ENNReal.ofReal (Auxiliary1205.Z L β A) ^ (4 + j)) ≤
      susceptibility L β * ENNReal.ofReal B)
    (hQ : Auxiliary1205.avg L β (Auxiliary1205.exc L β x j) ≤ susceptibility L β * ENNReal.ofReal Q) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^ e) *
      ((if t ≤ normalizedVolume L β A then 1 else 0) *
        (if x ^ 3 < max (attachRate L β 1 A) (attachRate L β 2 A) then 1 else 0))) ≤
      ENNReal.ofReal (x ^ 9 / x ^ j * Q + x ^ 5 / x ^ j * B) := by
  have hx0 : 0 < x := by linarith
  refine ptl_moment hb e (fun A => (if t ≤ normalizedVolume L β A then 1 else 0) *
        (if x ^ 3 < max (attachRate L β 1 A) (attachRate L β 2 A) then 1 else 0))
    (fun A => ENNReal.ofReal (x ^ 9 / x ^ j) * Auxiliary1205.exc L β x j A +
      ENNReal.ofReal (x ^ 5 / x ^ j) * ENNReal.ofReal (Auxiliary1205.Z L β A) ^ (4 + j))
    (fun A => ?_) ?_
  · split_ifs with h h'
    · rw [Auxiliary1205.normalized_finset] at h
      have hz : x⁻¹ ≤ Auxiliary1205.Z L β A := ht.trans h
      have hz0 : 0 ≤ Auxiliary1205.Z L β A := (inv_pos.mpr hx0).le.trans hz
      have hD : Auxiliary1205.D L β x A := ⟨hz, h'⟩
      rw [Auxiliary1205.exc, ite_eq_left hD, mul_one, mul_one, ← ENNReal.ofReal_pow hz0,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((ptl_zpow_le hx hz he he').trans ?_)
      calc x ^ 5 * Auxiliary1205.Z L β A ^ 4
          ≤ x ^ 5 * (x ^ 4 + Auxiliary1205.Z L β A ^ (4 + j) / x ^ j) := by
            gcongr; exact ptl_four_le j hx0 hz0
        _ = _ := by field_simp
    · simp
    · simp
    · simp
  · rw [ptl_avg_add, ptl_avg_const, ptl_avg_const, ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      mul_add, mul_left_comm, mul_left_comm (susceptibility L β)]
    exact add_le_add (mul_le_mul_right hQ _) (mul_le_mul_right hB _)

/-- A product of moments each at most `m ≥ 1`. -/
theorem ptl_prod_le {v : ℕ} (S : Finset (Fin v)) (f : Fin v → ℝ≥0∞) {m : ℝ} (hm : 1 ≤ m)
    (h : ∀ j, f j ≤ ENNReal.ofReal m) : ∏ j ∈ S, f j ≤ ENNReal.ofReal (m ^ v) := by
  refine (Finset.prod_le_prod fun j _ => h j).trans ?_
  rw [Finset.prod_const, ENNReal.ofReal_pow (by linarith)]
  refine pow_le_pow_right₀ (by simpa using hm) ?_
  exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin v)

theorem ptl_pair_mono {L : ℕ} {β : ℝ≥0} {F G : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A C, F A C ≤ G A C) : Auxiliary1205.pair L β F ≤ Auxiliary1205.pair L β G :=
  tsum_le_tsum fun A => mul_le_mul_right (tsum_le_tsum fun C => mul_le_mul_right (h A C) _) _

theorem ptl_pair_const {L : ℕ} {β : ℝ≥0} (c : ℝ≥0∞)
    (F : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞) :
    Auxiliary1205.pair L β (fun A C => c * F A C) = c * Auxiliary1205.pair L β F := by
  simp only [Auxiliary1205.pair, mul_left_comm _ c, ENNReal.tsum_mul_left]

/-- The pair test of a contact-rate tail is dominated by the score tail. -/
theorem ptl_pair_point {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hg : 0 < flowG L β)
    (hc : 0 < chiReal L β) {x t : ℝ} (hx : 1 ≤ x) (ht : x⁻¹ ≤ t) {e₁ e₂ : ℤ} (h1 : -1 ≤ e₁)
    (h1' : e₁ ≤ 4) (h2 : -1 ≤ e₂) (h2' : e₂ ≤ 4) (A C : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal (normalizedVolume L β A ^ e₁) * (if t ≤ normalizedVolume L β A then 1 else 0) *
      ENNReal.ofReal (normalizedVolume L β C ^ e₂) *
      (if t ≤ normalizedVolume L β C then 1 else 0) *
      (if ENNReal.ofReal (flowG L β * chiReal L β * x) < mergeRate L A C then 1 else 0) ≤
    ENNReal.ofReal (x ^ 10) * Auxiliary1205.tail L β x 8 A C := by
  have hx0 : 0 < x := by linarith
  have hZ (D : Finset (Fin 6 → ℤ)) : normalizedVolume L β D = Auxiliary1205.Z L β D :=
    Auxiliary1205.normalized_finset L β D
  split_ifs with hA hC hW
  · rw [hZ] at hA hC
    simp only [hZ, mul_one]
    have hzA : x⁻¹ ≤ Auxiliary1205.Z L β A := ht.trans hA
    have hzC : x⁻¹ ≤ Auxiliary1205.Z L β C := ht.trans hC
    have hA0 : 0 ≤ Auxiliary1205.Z L β A := (inv_pos.mpr hx0).le.trans hzA
    have hC0 : 0 ≤ Auxiliary1205.Z L β C := (inv_pos.mpr hx0).le.trans hzC
    have hWt : mergeRate L A C ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C)
    have hgc := mul_pos hg hc
    have hY : x < Auxiliary1205.Y L β A C := by
      rw [Auxiliary1205.Y, lt_div_iff₀ hgc, mul_comm]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hWt).mp hW
    have hqA : Auxiliary1205.Z L β A ≤ Auxiliary1205.score L β x A C :=
      le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
    have hqC : Auxiliary1205.Z L β C ≤ Auxiliary1205.score L β x A C :=
      le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    have hqY : Auxiliary1205.Y L β A C ≤ Auxiliary1205.score L β x A C := le_max_of_le_left (le_max_right _ _)
    rw [Auxiliary1205.tail, ite_eq_left (hY.le.trans hqY), ← ENNReal.ofReal_mul (zpow_nonneg hA0 _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc Auxiliary1205.Z L β A ^ e₁ * Auxiliary1205.Z L β C ^ e₂
        ≤ (x ^ 5 * Auxiliary1205.Z L β A ^ 4) * (x ^ 5 * Auxiliary1205.Z L β C ^ 4) :=
          mul_le_mul (ptl_zpow_le hx hzA h1 h1') (ptl_zpow_le hx hzC h2 h2')
            (zpow_nonneg hC0 _) (by positivity)
      _ ≤ (x ^ 5 * Auxiliary1205.score L β x A C ^ 4) * (x ^ 5 * Auxiliary1205.score L β x A C ^ 4) := by
          gcongr
      _ = x ^ 10 * Auxiliary1205.score L β x A C ^ 8 := by ring
  all_goals simp

/-- The pair sum of a contact-rate tail, divided by `χ^2`. -/
theorem ptl_pair_term {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) {x t R : ℝ} (hx : 1 ≤ x) (ht : x⁻¹ ≤ t) (hR0 : 0 ≤ R) {e₁ e₂ : ℤ}
    (h1 : -1 ≤ e₁) (h1' : e₁ ≤ 4) (h2 : -1 ≤ e₂) (h2' : e₂ ≤ 4)
    (hR : Auxiliary1205.pair L β (Auxiliary1205.tail L β x 8) ≤ ENNReal.ofReal (chiReal L β ^ 2 * R)) :
    (∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        ∑' C : Finset (Fin 6 → ℤ),
          percolationMeasure L β {ω | (C : Set (Fin 6 → ℤ)) ∈ clustersOff A ω} *
            ((C.card : ℝ≥0∞) * mergeRate L A C) *
            (ENNReal.ofReal (normalizedVolume L β A ^ e₁) *
              (if t ≤ normalizedVolume L β A then 1 else 0) *
              ENNReal.ofReal (normalizedVolume L β C ^ e₂) *
              (if t ≤ normalizedVolume L β C then 1 else 0) *
              (if ENNReal.ofReal (flowG L β * chiReal L β * x) < mergeRate L A C then 1 else 0))) /
      susceptibility L β ^ 2 ≤ ENNReal.ofReal (x ^ 10 * R) := by
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hχ : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  change Auxiliary1205.pair L β (fun A C => ENNReal.ofReal (normalizedVolume L β A ^ e₁) *
              (if t ≤ normalizedVolume L β A then 1 else 0) *
              ENNReal.ofReal (normalizedVolume L β C ^ e₂) *
              (if t ≤ normalizedVolume L β C then 1 else 0) *
              (if ENNReal.ofReal (flowG L β * chiReal L β * x) < mergeRate L A C then 1 else 0)) /
      susceptibility L β ^ 2 ≤ _
  refine ENNReal.div_le_of_le_mul ?_
  refine ((ptl_pair_mono fun A C => ptl_pair_point hL hg hc hx ht h1 h1' h2 h2' A C).trans
    ((ptl_pair_const _ _).trans_le (mul_le_mul_right hR _))).trans_eq ?_
  rw [← hχ, ← ENNReal.ofReal_pow hc.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

/-- The union bound of the exceptional event under the cutoff. -/
theorem ptl_union {L : ℕ} {β : ℝ≥0} {v s : ℕ} (u w : Fin s → Fin v) (odd : Fin v → Bool)
    (γ : ℝ) (hx3 : flowLambda L β ^ (-3 * γ) = (flowLambda L β ^ (-γ)) ^ 3)
    (A : Fin v → Finset (Fin 6 → ℤ)) {b : Prop} {_ : Decidable b}
    (hb : b → ((∃ i, flowLambda L β ^ (-γ) < normalizedVolume L β (A i)) ∨
        (∃ i, flowLambda L β ^ (-3 * γ) <
          max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
        ∃ j, ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) <
          mergeRate L (A (u j)) (A (w j)))) :
    cutoffWeight L β (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph) γ A *
      (if b then 1 else 0) ≤
      ∑ i, cutoffWeight L β (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph) γ A *
          (if flowLambda L β ^ (-γ) < normalizedVolume L β (A i) then 1 else 0) +
        ∑ i, cutoffWeight L β (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph) γ A *
          ((if flowLambda L β ^ γ ≤ normalizedVolume L β (A i) then 1 else 0) *
            (if (flowLambda L β ^ (-γ)) ^ 3 <
              max (attachRate L β 1 (A i)) (attachRate L β 2 (A i)) then 1 else 0)) +
        ∑ k, cutoffWeight L β (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph) γ A *
          (if ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) <
            mergeRate L (A (u k)) (A (w k)) then 1 else 0) := by
  by_cases hall : ∀ i, flowLambda L β ^ γ ≤ normalizedVolume L β (A i)
  · have h1 : cutoffWeight L β (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph) γ A = 1 :=
      Finset.prod_eq_one fun i _ => ite_eq_left (hall i)
    rw [h1]
    simp only [one_mul]
    split_ifs with hbad
    · have hbad' := hb hbad
      rw [hx3] at hbad'
      rcases hbad' with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨k, hk⟩
      · refine le_add_right (le_add_right (le_trans ?_ (Finset.single_le_sum
          (f := fun i => if flowLambda L β ^ (-γ) < normalizedVolume L β (A i) then (1:ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ i))))
        simp [hi]
      · refine le_add_right (le_add_left (le_trans ?_ (Finset.single_le_sum
          (f := fun i => (if flowLambda L β ^ γ ≤ normalizedVolume L β (A i) then (1:ℝ≥0∞) else 0) *
            (if (flowLambda L β ^ (-γ)) ^ 3 <
              max (attachRate L β 1 (A i)) (attachRate L β 2 (A i)) then 1 else 0))
          (fun _ _ => zero_le) (Finset.mem_univ i))))
        simp [hi, hall i]
      · refine le_add_left (le_trans ?_ (Finset.single_le_sum
          (f := fun k => if ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) <
            mergeRate L (A (u k)) (A (w k)) then (1:ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ k)))
        simp [hk]
    · exact zero_le
  · simp only [not_forall, not_le] at hall
    obtain ⟨i, hi⟩ := hall
    have h0 : cutoffWeight L β (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph) γ A = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [not_le.mpr hi])
    simp [h0]

/-- Absorb the powers of `λ`. -/
theorem ptl_absorb {d G c γ P : ℝ} {p q s : ℕ} (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 < c)
    (hG : c * d ≤ G) (hp : P + ((s:ℝ) + 1) + γ * q ≤ γ * p) :
    (d ^ (-γ)) ^ q / ((d ^ (-γ)) ^ p * G ^ (s + 1)) ≤ d ^ P / c ^ (s + 1) := by
  have hcd : 0 < c * d := mul_pos hc hd
  have hE : (d ^ (-γ)) ^ q =
      d ^ (γ * p - γ * q - ((s:ℝ) + 1)) * ((d ^ (-γ)) ^ p * d ^ (s + 1)) := by
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast d (s+1),
      ← Real.rpow_add hd, ← Real.rpow_add hd]
    congr 1; push_cast; ring
  have hdp : 0 < (d ^ (-γ)) ^ p := by positivity
  calc (d ^ (-γ)) ^ q / ((d ^ (-γ)) ^ p * G ^ (s + 1))
      ≤ (d ^ (-γ)) ^ q / ((d ^ (-γ)) ^ p * (c * d) ^ (s + 1)) := by gcongr
    _ = d ^ (γ * p - γ * q - ((s:ℝ) + 1)) / c ^ (s + 1) := by
        rw [hE, mul_pow]; field_simp
    _ ≤ d ^ P / c ^ (s + 1) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith))
          (by positivity)

/-- The three single-term bounds against the common bound `x^10 Q / (G x^p)`. -/
theorem ptl_E {x G Bm Q1 W Q2 : ℝ} (p : ℕ) (hx : 1 ≤ x) (hG : 0 < G) (hG1 : G ≤ 1)
    (hBm : 0 ≤ Bm) (hQ1 : 0 ≤ Q1) (hW : 0 ≤ W) (hQ2 : Bm + Q1 + W ≤ Q2) :
    x ^ 5 / x ^ (p + 8) * Bm ≤ x ^ 10 * Q2 / (G * x ^ p) ∧
    x ^ 9 / x ^ (p + 8) * (Q1 / G) + x ^ 5 / x ^ (p + 8) * Bm ≤ x ^ 10 * Q2 / (G * x ^ p) ∧
    x ^ 10 * W / (G * x ^ p) ≤ x ^ 10 * Q2 / (G * x ^ p) := by
  have hx0 : 0 < x := by linarith
  have hr : x ^ 10 * Q2 / (G * x ^ p) = x ^ 10 / x ^ p * (Q2 / G) := by field_simp
  have h9 : x ^ 9 / x ^ (p + 8) ≤ x ^ 10 / x ^ p := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hx (by omega)
  have h5 : x ^ 5 / x ^ (p + 8) ≤ x ^ 10 / x ^ p := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hx (by omega)
  have hBG : Bm ≤ Bm / G := le_div_self hBm hG hG1
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]
    exact mul_le_mul h5 (hBG.trans (div_le_div_of_nonneg_right (by linarith) hG.le))
      hBm (by positivity)
  · rw [hr]
    calc x ^ 9 / x ^ (p + 8) * (Q1 / G) + x ^ 5 / x ^ (p + 8) * Bm
        ≤ x ^ 10 / x ^ p * (Q1 / G) + x ^ 10 / x ^ p * (Bm / G) := by gcongr
      _ = x ^ 10 / x ^ p * ((Q1 + Bm) / G) := by ring
      _ ≤ _ := by gcongr; linarith
  · gcongr; linarith

end Auxiliary2203
end Z6
