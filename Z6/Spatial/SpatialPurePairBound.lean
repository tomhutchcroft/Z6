module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.FiniteVolumeTreeBound
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.Generator
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The pure-term spatial pair bound

The one-ended pair bound handles the seed factor; the second factor is `1 + X` and the error term
is controlled by the seed bound and the transport estimate for `X`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

private theorem intensity_pos_of_time_pos {L : ℕ} {b : ℝ≥0}
    (ht : 0 < flowTime L b) : 0 < b := by
  by_contra! hb
  have hz : b = 0 := le_antisymm hb zero_le
  simp [hz, flowTime, chiReal, Bridge.susceptibility_eq_chi,
    PercLib.Percolation.Bond.chi_intensity_zero] at ht

/-- Pass the finite-volume monotonicity of the reciprocal susceptibility to the subcritical limit. -/
private theorem reciprocal_add_mono (L : ℕ) :
    MonotoneOn (fun b : ℝ => 1 / chiReal L b + b)
      {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  obtain ⟨_, _, hpos, hmono, hlim⟩ := finite_volume_tree_bound_of_inputs
    (fun (Λ : Type) _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
    (fun L b A x _ hE => cluster_conditioning_indep L b A x hE) L
  intro a ha b hb hab
  have hconv (x : ℝ) (hx : 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L) :=
    (ENNReal.tendsto_toReal (susceptibility_lt_top hx.2).ne).comp (hlim x hx.1).2
  have hlim' (x : ℝ) (hx : 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L) :=
    ((hconv x hx).inv₀ (chiReal_pos hx.2).ne').add (tendsto_const_nhds (x := x))
  simp only [one_div]
  apply le_of_tendsto_of_tendsto' (hlim' a ha) (hlim' b hb)
  intro n
  have h := hmono n ha.1 hb.1 hab
  simp only [Function.comp_def, ENNReal.toReal_ofReal (zero_le_one.trans (hpos n a ha.1)),
    ENNReal.toReal_ofReal (zero_le_one.trans (hpos n b hb.1)), ← one_div]
  exact h

private theorem flowG_le_one_of_pos {L : ℕ} {b : ℝ≥0} (hb₀ : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L b) :
    flowG L b ≤ 1 := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hb₀' : 0 < (b : ℝ) := by exact_mod_cast hb₀
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hnhds := Ioo_mem_nhds hb₀' hbc'
  have hm := (reciprocal_add_mono L).mono (s₂ := Set.Ioo 0 (c : ℝ)) (fun x hx => by
    refine ⟨hx.1.le, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt (by simpa using hc))
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hd := (Auxiliary2967.chi_deriv_of_pos hg hχ).hasDerivAt (Ici_mem_nhds hb₀')
  have hf : HasDerivAt (fun x : ℝ => 1 / chiReal L x + x) (1 - flowG L b) (b : ℝ) := by
    convert (hd.inv hχ.ne').add (hasDerivAt_id (b : ℝ)) using 1
    · funext x
      change 1 / chiReal L x + x = (chiReal L x)⁻¹ + x
      rw [one_div]
    · field_simp
      ring
  have h := hm.derivWithin_nonneg (x := (b : ℝ))
  rw [derivWithin_of_mem_nhds hnhds, hf.deriv] at h
  linarith

private noncomputable def internalMoment (p : ℕ) (A : Finset Site) : ℝ≥0∞ :=
  ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
    ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ p)

private noncomputable abbrev pairAverage (L : ℕ) (b : ℝ≥0)
    (F : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
  Auxiliary415.pairNum L b F / ENNReal.ofReal (flowG L b * chiReal L b ^ 2)

private theorem pairAverage_add {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F G : Set Site → Set Site → ℝ≥0∞) :
    pairAverage L b (fun A B => F A B + G A B) =
      pairAverage L b F + pairAverage L b G := by
  unfold pairAverage
  rw [Auxiliary415.pairNum_add hb, ENNReal.add_div]

private theorem pairAverage_const_mul {L : ℕ} {b : ℝ≥0}
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (F : Set Site → Set Site → ℝ≥0∞) :
    pairAverage L b (fun A B => c * F A B) = c * pairAverage L b F := by
  unfold pairAverage
  rw [Auxiliary415.pairNum_const_mul hc, mul_div_assoc]

private theorem pair_left_lift {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ≥0∞) :
    pairAverage L b (fun A B => finLift (fun A' => finLift (fun _ => F A') B) A) =
      pairAverage L b (fun A _ => finLift F A) := by
  classical
  unfold pairAverage Auxiliary415.pairNum rootBracket
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hω
  congr 1
  apply tsum_congr
  intro B
  obtain ⟨x, hx⟩ := B.property.1
  have hB : (B : Set Site).Finite := hx ▸ hω x
  simp only [finLift, dite_eq_left (hω 0), dite_eq_left hB]

private theorem finLift_two_mul (f g : Finset Site → ℝ≥0∞) (A B : Set Site) :
    finLift (fun A' => finLift (fun B' => f A' * g B') B) A = finLift f A * finLift g B := by
  classical
  by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [finLift, hA, hB]

private theorem volumeBiased_lift_bound {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (f g k : Finset Site → ℝ≥0∞)
    {a c : ℝ≥0∞} (ha : a ≠ ⊤) (hc : c ≠ ⊤)
    (h : ∀ A, A.Nonempty → f A ≤ a * g A + c * k A) :
    volumeBiased L b (finLift f) ≤
      a * volumeBiased L b (finLift g) + c * volumeBiased L b (finLift k) :=
  Auxiliary2967.vb_linear_bound hb _ _ _ a c ha hc
    (fun A hA => by simpa only [finLift_coe] using h A hA)

/-- Monotonicity of the pair average that only tests finite nonempty clusters. -/
private theorem pairAverage_mono_good {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {F G : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ a c : Finset Site, a.Nonempty → c.Nonempty →
      F (a : Set Site) (c : Set Site) ≤ G (a : Set Site) (c : Set Site)) :
    pairAverage L b F ≤ pairAverage L b G := by
  classical
  unfold pairAverage Auxiliary415.pairNum rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
  filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hω
  refine ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
  obtain ⟨x, hx⟩ := B.property.1
  have hB : (B : Set Site).Finite := hx ▸ hω x
  have hA : (cluster ω 0).Finite := hω 0
  have h' := h hA.toFinset hB.toFinset ⟨0, hA.mem_toFinset.mpr (mem_cluster_self ω 0)⟩
    ⟨x, hB.mem_toFinset.mpr (hx ▸ mem_cluster_self ω x)⟩
  rw [hA.coe_toFinset, hB.coe_toFinset] at h'
  exact mul_le_mul_right h' _

private theorem pair_right_eq_left {L : ℕ} (hL1 : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (φ : Set Site → ℝ≥0∞)
    (hφ : ∀ (z : Site) (K : Set Site), φ ((· + z) '' K) = φ K) :
    pairAverage L b (fun _ B => φ B) = pairAverage L b (fun A _ => φ A) := by
  unfold pairAverage
  rw [(Auxiliary415.pair_marginals hL1 hb).2 φ hφ, (Auxiliary415.pair_marginals hL1 hb).1 φ]

private theorem zero_one_comparison (x : ℝ≥0∞) (hx : x ≠ ⊤) :
    x ≤ 1 + ENNReal.ofReal |x.toReal - 1| ∧ 1 ≤ x + ENNReal.ofReal |x.toReal - 1| := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ x = ENNReal.ofReal r :=
    ⟨x.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hx).symm⟩
  rw [ENNReal.toReal_ofReal hr]
  constructor
  · calc ENNReal.ofReal r = ENNReal.ofReal (1 + (r - 1)) := by ring_nf
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (r - 1) := ENNReal.ofReal_add_le
      _ ≤ 1 + ENNReal.ofReal |r - 1| := by
        rw [ENNReal.ofReal_one]
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_abs_self _))
  · calc (1 : ℝ≥0∞) = ENNReal.ofReal (r + (1 - r)) := by ring_nf; simp
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal (1 - r) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal |r - 1| :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith only [neg_abs_le (r - 1)]))

/-- The mean of a product of a density and a square-integrable error. -/
private theorem vb_prod_le {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (D x : Finset Site → ℝ) {d a : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ 1) (ha : 0 < a) (hD : ∀ A, 0 ≤ D A)
    (hvar : volumeBiased L b (finLift fun A => ENNReal.ofReal ((D A - 1) ^ 2)) ≤
      ENNReal.ofReal (2 * d))
    (hx : volumeBiased L b (finLift fun A => ENNReal.ofReal (x A ^ 2)) ≤
      ENNReal.ofReal (a ^ 2)) :
    volumeBiased L b (finLift fun A => ENNReal.ofReal (D A) * ENNReal.ofReal |x A|) ≤
      ENNReal.ofReal (4 * a) := by
  have hsq : volumeBiased L b (finLift fun A => ENNReal.ofReal (D A ^ 2)) ≤ ENNReal.ofReal 6 := by
    have h := volumeBiased_lift_bound hb (fun A => ENNReal.ofReal (D A ^ 2))
      (fun A => ENNReal.ofReal ((D A - 1) ^ 2)) (fun _ => 1)
      (a := ENNReal.ofReal 2) (c := ENNReal.ofReal 2) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (fun A _ => by
        rw [mul_one, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) zero_le_two]
        exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (D A - 2)]))
    have h1 : volumeBiased L b (finLift fun _ : Finset Site => (1 : ℝ≥0∞)) ≤ 1 := by
      calc _ ≤ volumeBiased L b (fun _ => 1) := by
            refine Auxiliary415.volumeBiased_mono_pt fun K => ?_
            by_cases hK : K.Finite <;> simp [finLift, hK]
        _ = 1 := Auxiliary2967.vb_one hb
    refine h.trans ?_
    calc ENNReal.ofReal 2 * volumeBiased L b (finLift fun A => ENNReal.ofReal ((D A - 1) ^ 2)) +
          ENNReal.ofReal 2 * volumeBiased L b (finLift fun _ : Finset Site => (1 : ℝ≥0∞))
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * d) + ENNReal.ofReal 2 * 1 := by gcongr
      _ = ENNReal.ofReal (2 * (2 * d) + 2) := by
        rw [mul_one, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
      _ ≤ ENNReal.ofReal 6 := ENNReal.ofReal_le_ofReal (by linarith only [hd])
  have h := volumeBiased_lift_bound hb (fun A => ENNReal.ofReal (D A) * ENNReal.ofReal |x A|)
    (fun A => ENNReal.ofReal (D A ^ 2)) (fun A => ENNReal.ofReal (x A ^ 2))
    (a := ENNReal.ofReal (a / 2)) (c := ENNReal.ofReal (1 / (2 * a)))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun A _ => by
      rw [← ENNReal.ofReal_mul (hD A), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : a / 2 * D A ^ 2 + 1 / (2 * a) * x A ^ 2 - D A * |x A| =
          (a * D A - |x A|) ^ 2 / (2 * a) := by
        rw [← sq_abs (x A)]
        field_simp
        ring
      nlinarith only [h1, div_nonneg (sq_nonneg (a * D A - |x A|)) (by positivity : 0 ≤ 2 * a)])
  refine h.trans ?_
  calc _ ≤ ENNReal.ofReal (a / 2) * ENNReal.ofReal 6 +
        ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal (a ^ 2) := by gcongr
    _ = ENNReal.ofReal (a / 2 * 6 + 1 / (2 * a) * a ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (4 * a) := by
      have h7 : a / 2 * 6 + 1 / (2 * a) * a ^ 2 = 7 / 2 * a := by
        field_simp
        ring
      exact ENNReal.ofReal_le_ofReal (by linarith only [h7, ha])

private theorem final_arith {G d h Mt Ms C1 Cs Cw : ℝ} (hG : 0 < G) (hG₁ : G ≤ 1)
    (hd : 0 < d) (hh : 0 ≤ h) (hMt : 0 ≤ Mt) (hMs : 0 ≤ Ms) (hCs : 1 ≤ Cs) (hCw : 1 ≤ Cw) :
    |C1| * (Real.sqrt d / G * Mt + Ms / G ^ 2) +
      ((Cs / G) * Mt * (4 * (Cw * (1 + h) * Real.sqrt (d / G))) +
        (Cs / G) * (Cw / G) * (G⁻¹ * Ms)) ≤
    (|C1| + 4 * Cs * Cw) * ((1 + h) * Real.sqrt (d / G ^ 3) * Mt + Ms / G ^ 3) := by
  have hs1 : Real.sqrt (d / G) / G = Real.sqrt (d / G ^ 3) := by
    rw [show d / G ^ 3 = d / G / G ^ 2 by field_simp, Real.sqrt_div' _ (sq_nonneg G),
      Real.sqrt_sq hG.le]
  have hs2 : Real.sqrt d / G ≤ Real.sqrt (d / G ^ 3) := by
    have : Real.sqrt d / G = Real.sqrt (d / G ^ 2) := by
      rw [Real.sqrt_div' _ (sq_nonneg G), Real.sqrt_sq hG.le]
    rw [this]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hd.le (by positivity) ?_)
    exact pow_le_pow_of_le_one hG.le hG₁ (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (d / G ^ 3) := Real.sqrt_nonneg _
  set s := Real.sqrt (d / G ^ 3)
  have h3 : Ms / G ^ 2 ≤ Ms / G ^ 3 :=
    div_le_div_of_nonneg_left hMs (by positivity) (pow_le_pow_of_le_one hG.le hG₁ (by norm_num))
  have hr1 : (Cs / G) * Mt * (4 * (Cw * (1 + h) * Real.sqrt (d / G))) =
      4 * Cs * Cw * ((1 + h) * s * Mt) := by
    rw [← hs1]
    field_simp
  have hr2 : (Cs / G) * (Cw / G) * (G⁻¹ * Ms) = Cs * Cw * (Ms / G ^ 3) := by
    field_simp
  have hu : 0 ≤ (1 + h) * s * Mt := by positivity
  have hv : 0 ≤ Ms / G ^ 3 := by positivity
  have hE1 : Real.sqrt d / G * Mt + Ms / G ^ 2 ≤ (1 + h) * s * Mt + Ms / G ^ 3 := by
    have : Real.sqrt d / G * Mt ≤ (1 + h) * s * Mt :=
      mul_le_mul_of_nonneg_right (hs2.trans (by nlinarith only [hs0, hh])) hMt
    linarith only [this, h3]
  have hk : 1 ≤ Cs * Cw := by nlinarith only [hCs, hCw]
  rw [hr1, hr2]
  have := mul_le_mul_of_nonneg_left hE1 (abs_nonneg C1)
  nlinarith only [this, hu, hv, hk, mul_le_mul_of_nonneg_right hk hv]

private theorem final_step {P0 P Q : ℝ≥0∞} {M e r CE : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hup : P ≤ P0 + Q) (hlo : P0 ≤ P + Q) (hQ : Q ≤ ENNReal.ofReal r)
    (hP0u : P0 ≤ ENNReal.ofReal (M + e)) (hP0l : ENNReal.ofReal (M - e) ≤ P0)
    (hCE : e + r ≤ CE) :
    P ≤ ENNReal.ofReal (M + CE) ∧ ENNReal.ofReal (M - CE) ≤ P := by
  constructor
  · calc P ≤ P0 + Q := hup
      _ ≤ ENNReal.ofReal (M + e) + ENNReal.ofReal r := add_le_add hP0u hQ
      _ = ENNReal.ofReal (M + e + r) := (ENNReal.ofReal_add (by positivity) hr).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [hCE])
  · calc ENNReal.ofReal (M - CE) ≤ ENNReal.ofReal (M - e - r) :=
        ENNReal.ofReal_le_ofReal (by linarith only [hCE])
      _ = ENNReal.ofReal (M - e) - ENNReal.ofReal r := ENNReal.ofReal_sub _ hr
      _ ≤ P0 - ENNReal.ofReal r := tsub_le_tsub_right hP0l _
      _ ≤ P0 - Q := tsub_le_tsub_left hQ _
      _ ≤ P := tsub_le_iff_right.mpr hlo

private theorem ennreal_error_eq {Cs Cw G Mt Ms a : ℝ} (hG : 0 < G) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw)
    (hMt : 0 ≤ Mt) (hMs : 0 ≤ Ms) (ha : 0 ≤ a) :
    ENNReal.ofReal (Cs / G) * ENNReal.ofReal Mt * ENNReal.ofReal (4 * a) +
      ENNReal.ofReal (Cs / G) * ENNReal.ofReal (Cw / G) * (ENNReal.ofReal G⁻¹ * ENNReal.ofReal Ms) =
    ENNReal.ofReal ((Cs / G) * Mt * (4 * a) + (Cs / G) * (Cw / G) * (G⁻¹ * Ms)) := by
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

theorem spatial_pure_pair_bound_of_inputs
    (h_spatial_one_end_pair_bound : ∀ (p : ℕ) (_hp : 2 ≤ p) (κ : ℕ) (_hκ : κ = 1 ∨ κ = 2)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun _B' : Finset (Fin 6 → ℤ) =>
                    seedSpatialMoment L βs βt p A') (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
            ENNReal.ofReal (twoPointMoment L βt p + C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt p +
              twoPointMoment L βs p / flowG L βs ^ 2)) ∧
          ENNReal.ofReal (twoPointMoment L βt p - C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt p +
              twoPointMoment L βs p / flowG L βs ^ 2)) ≤
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun _B' : Finset (Fin 6 → ℤ) =>
                    seedSpatialMoment L βs βt p A') (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)))
    (h_spatial_seed_bound : ∀ (p : ℕ) (_hp : 2 ≤ p)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          seedSpatialMoment L βs βt p A ≤
            ENNReal.ofReal (C / flowG L βs) * (ENNReal.ofReal (twoPointMoment L βt p) +
              (((A.card : ℝ≥0∞) ^ 2)⁻¹ * ∑ u ∈ A, ∑ u' ∈ A,
              ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p))))
    (h_crude_spatial_window_transport : ∀ (κ : ℕ) (_hκ : κ = 1 ∨ κ = 2)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
          entryS0 L / 2 ≤ flowTime L βs ∧ βs ≤ βt ∧
          (∀ F : Finset (Fin 6 → ℤ) → ℝ≥0∞,
            (rootBracket L βs (fun ω A =>
                ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun _B' : Finset (Fin 6 → ℤ) =>
                      F A') (B : Set (Fin 6 → ℤ))) A) /
              ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) =
              volumeBiased L βs (finLift fun A =>
                ENNReal.ofReal (attachRate L βs 1 A) * F A)) ∧
          volumeBiased L βs (finLift fun A => ENNReal.ofReal ((attachRate L βs 1 A - 1) ^ 2)) ≤
            ENNReal.ofReal (2 * flowLambda L βt) ∧
          (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L βs 1 A ≤ (flowG L βs)⁻¹) ∧
          volumeBiased L βs (finLift fun A =>
              ENNReal.ofReal (((seedSpatialMoment L βs βt 0 A).toReal - 1) ^ 2)) ≤
            ENNReal.ofReal ((C * (κ * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs)) ^ 2) ∧
          ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
            seedSpatialMoment L βs βt 0 A ≤ ENNReal.ofReal (1 + C / flowG L βs) ∧
              ENNReal.ofReal (1 - C / flowG L βs) ≤ seedSpatialMoment L βs βt 0 A)
    (h_spatial_reroot : ∀ (L : ℕ) (βs βt : ℝ≥0) (_hst : βs < βt)
      (_hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        seedSpatialMoment L βs βt 0 A =
          susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
            ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
              ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
      volumeBiased L βs (finLift fun A =>
          ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
            ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
        ENNReal.ofReal (twoPointMoment L βs p) ∧
      volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
        ENNReal.ofReal (twoPointMoment L βt p))
    (p : ℕ) (hp : 2 ≤ p) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A' *
            seedSpatialMoment L βs βt 0 B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (twoPointMoment L βt p + C * ((1 + (κ * Real.log (1 / flowLambda L βt))) * Real.sqrt (flowLambda L βt / flowG L βs ^ 3) * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 3)) ∧
        ENNReal.ofReal (twoPointMoment L βt p - C * ((1 + (κ * Real.log (1 / flowLambda L βt))) * Real.sqrt (flowLambda L βt / flowG L βs ^ 3) * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 3)) ≤
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A' *
            seedSpatialMoment L βs βt 0 B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) := by
  classical
  obtain ⟨C1, N1, hone⟩ := h_spatial_one_end_pair_bound p hp κ hκ δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cs₀, Ns, hseed⟩ := h_spatial_seed_bound p hp δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cw₀, Nw, hwindow⟩ := h_crude_spatial_window_transport κ hκ δ M c₀ K K' hc₀ hc₀1
  let Cs := max Cs₀ 1
  let Cw := |Cw₀| + 1
  have hCs : 1 ≤ Cs := le_max_right _ _
  have hCw₀ : Cw₀ ≤ Cw := by
    have := le_abs_self Cw₀
    simp only [Cw]
    linarith only [this]
  have hCw : 1 ≤ Cw := by
    have := abs_nonneg Cw₀
    simp only [Cw]
    linarith only [this]
  refine ⟨|C1| + 4 * Cs * Cw, max (max N1 Ns) (max Nw (max 1 ⌈2 * c₀⁻¹⌉₊)), ?_⟩
  intro L hL T hist βt hβt ht₀ htT βs htime
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨hs₀, hst, hmarginal, hvar, hcap, hX2, hbounds⟩ :=
    hwindow L (by omega) T hist βt hβt ht₀ htT βs htime
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  let G := flowG L βs
  let d := flowLambda L βt
  have hG : 0 < G := Auxiliary243.flowG_pos hL₁ hβs
  have hs0pos : 0 < entryS0 L := by
    rw [entryS0]
    exact sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL₁))
  have hβs₀ := intensity_pos_of_time_pos (show 0 < flowTime L βs by linarith only [hs₀, hs0pos])
  have hG₁ : G ≤ 1 := flowG_le_one_of_pos hβs₀ hβs hG
  obtain ⟨hβt_half, hd_upper⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hist hβt ht₀ htT
  have hd : 0 < d :=
    flowLambda_pos hL₁ (by linarith only [hβt_half]) (by simpa using hβt)
  have hd_small : d < 1 := by
    have hLlarge : ⌈2 * c₀⁻¹⌉₊ ≤ L := by omega
    have hcount : L ≤ rangeCount L := by have := two_mul_le_rangeCount L; omega
    have hlarge : 2 * c₀⁻¹ ≤ (rangeCount L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hLlarge.trans hcount)
    have hcount_pos : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL₁
    have hc_inv : 0 < c₀⁻¹ := inv_pos.mpr hc₀
    apply hd_upper.trans_lt
    rw [entryJ, ← div_eq_mul_inv, div_lt_one hcount_pos]
    linarith
  have hlog : 0 < Real.log (1 / d) :=
    Real.log_pos ((lt_div_iff₀ hd).2 (by simpa using hd_small))
  have hκ1 : (1 : ℝ) ≤ κ := by rcases hκ with rfl | rfl <;> norm_num
  have hh : 0 < (κ : ℝ) * Real.log (1 / d) := mul_pos (by linarith only [hκ1]) hlog
  have hst' : βs < βt := by
    refine lt_of_le_of_ne hst fun heq => ?_
    change flowTime L βs = flowTime L βt - κ * Real.log (1 / d) at htime
    rw [heq] at htime
    linarith only [htime, hh]
  have hm (b : ℝ≥0) (q : ℕ) : 0 ≤ twoPointMoment L b q :=
    tsum_nonneg fun x => mul_nonneg (by positivity) (normalizedTwoPoint_nonneg L b x)
  let H := seedSpatialMoment L βs βt
  let J := internalMoment
  let mt := ENNReal.ofReal (twoPointMoment L βt p)
  let ms := ENNReal.ofReal (twoPointMoment L βs p)
  let g := ENNReal.ofReal G⁻¹
  let ci := ENNReal.ofReal (Cs / G)
  let cx := ENNReal.ofReal (Cw / G)
  have hci : ci ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcx : cx ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcimt : ci * mt ≠ ⊤ := ENNReal.mul_ne_top hci ENNReal.ofReal_ne_top
  have hcicx : ci * cx ≠ ⊤ := ENNReal.mul_ne_top hci hcx
  let Xf : Finset Site → ℝ≥0∞ := fun A => ENNReal.ofReal |(H 0 A).toReal - 1|
  let a : ℝ := Cw * (1 + κ * Real.log (1 / d)) * Real.sqrt (d / G)
  have ha : 0 < a :=
    mul_pos (mul_pos (by linarith only [hCw]) (by linarith only [hh]))
      (Real.sqrt_pos.2 (div_pos hd hG))
  have hseedI (A : Finset Site) (hA : A.Nonempty) : H p A ≤ ci * (mt + J p A) :=
    (hseed L (by omega) T hist βs βt hst' hβt hs₀ htT A hA).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (le_max_left Cs₀ 1) hG.le)) _)
  have hJ : volumeBiased L βs (finLift (J p)) = ms :=
    (h_spatial_reroot L βs βt hst' hβt p).2.1
  have hH0 (A : Finset Site) (hA : A.Nonempty) : H 0 A ≠ ⊤ ∧ Xf A ≤ cx := by
    obtain ⟨hup, hlo⟩ := hbounds A hA
    have hup' : H 0 A ≤ ENNReal.ofReal (1 + Cw / G) :=
      hup.trans (ENNReal.ofReal_le_ofReal
        (add_le_add le_rfl (div_le_div_of_nonneg_right hCw₀ hG.le)))
    have hlo' : ENNReal.ofReal (1 - Cw / G) ≤ H 0 A :=
      (ENNReal.ofReal_le_ofReal (sub_le_sub_left
        (div_le_div_of_nonneg_right hCw₀ hG.le) 1)).trans hlo
    have hne : H 0 A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup'
    have hx1 : (H 0 A).toReal ≤ 1 + Cw / G :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hup'
    have hx2 : 1 - Cw / G ≤ (H 0 A).toReal := (ENNReal.ofReal_le_iff_le_toReal hne).1 hlo'
    exact ⟨hne, ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith only [hx2], by linarith only [hx1]⟩)⟩
  have hvar2 : volumeBiased L βs (finLift fun A =>
      ENNReal.ofReal (((H 0 A).toReal - 1) ^ 2)) ≤ ENNReal.ofReal (a ^ 2) := by
    refine hX2.trans (ENNReal.ofReal_le_ofReal (sq_le_sq.mpr ?_))
    rw [abs_of_nonneg ha.le, abs_mul, abs_mul, abs_of_nonneg hh.le,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have := abs_nonneg Cw₀
    have hs := Real.sqrt_nonneg (d / G)
    have hCw₁ : |Cw₀| ≤ Cw := by simp only [Cw]; linarith only
    have : |Cw₀| * (κ * Real.log (1 / d)) ≤ Cw * (1 + κ * Real.log (1 / d)) :=
      mul_le_mul hCw₁ (by linarith only) hh.le (by linarith only [hCw])
    exact mul_le_mul_of_nonneg_right this hs
  have hcap' (A : Set Site) : ENNReal.ofReal (finLift (attachRate L βs 1) A) ≤ g := by
    by_cases hA : A.Finite
    · obtain ⟨a, rfl⟩ := hA.exists_finset_coe
      rw [finLift_coe]
      rcases a.eq_empty_or_nonempty with rfl | ha
      · simp [attachRate]
      · exact ENNReal.ofReal_le_ofReal (hcap a ha)
    · simp [finLift, hA]
  have hD₀ (A : Finset Site) : 0 ≤ attachRate L βs 1 A := by
    unfold attachRate
    exact div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hXtrans : ∀ (z : Site) (K : Set Site), finLift Xf ((· + z) '' K) = finLift Xf K :=
    fun z K => Auxiliary60.lift_shift Xf (fun z A => by
      simp only [Xf, H, Auxiliary60.moment_shift]) z K
  have hPX : pairAverage L βs (fun _ B => finLift Xf B) ≤ ENNReal.ofReal (4 * a) := by
    rw [pair_right_eq_left hL₁ hβs _ hXtrans, ← pair_left_lift hβs Xf]
    unfold pairAverage Auxiliary415.pairNum
    rw [hmarginal Xf]
    exact vb_prod_le hβs (attachRate L βs 1) (fun A => (H 0 A).toReal - 1) hd.le hd_small.le
      ha hD₀ hvar hvar2
  have hPJ : pairAverage L βs (fun A _ => finLift (J p) A) ≤ g * ms := by
    simpa only [← hJ] using Auxiliary415.pair_left_le hL₁ hβs hcap' (finLift (J p))
  have hPHX : pairAverage L βs (fun A B => finLift (H p) A * finLift Xf B) ≤
      ci * mt * ENNReal.ofReal (4 * a) + ci * cx * (g * ms) := by
    calc _ ≤ pairAverage L βs (fun A B =>
          (ci * mt) * finLift Xf B + (ci * cx) * finLift (J p) A) := by
          refine pairAverage_mono_good hβs fun a' c' ha' hc' => ?_
          have h1 := hseedI a' ha'
          have h2 := (hH0 c' hc').2
          simp only [finLift_coe]
          calc H p a' * Xf c' ≤ (ci * (mt + J p a')) * Xf c' := mul_le_mul_left h1 _
            _ = (ci * mt) * Xf c' + ci * (J p a' * Xf c') := by ring
            _ ≤ (ci * mt) * Xf c' + ci * (J p a' * cx) := by gcongr
            _ = _ := by ring
      _ = (ci * mt) * pairAverage L βs (fun _ B => finLift Xf B) +
          (ci * cx) * pairAverage L βs (fun A _ => finLift (J p) A) := by
          rw [pairAverage_add hβs, pairAverage_const_mul _ hcimt, pairAverage_const_mul _ hcicx]
      _ ≤ _ := add_le_add (mul_le_mul_right hPX _) (mul_le_mul_right hPJ _)
  have hone' := hone L (by omega) T hist βt hβt ht₀ htT βs htime
  obtain ⟨hone_u, hone_l⟩ := hone'
  have hone_u' := (pair_left_lift hβs (H p)).symm.le.trans hone_u
  have hone_l' := hone_l.trans (pair_left_lift hβs (H p)).le
  have hup : pairAverage L βs (fun A B => finLift (H p) A * finLift (H 0) B) ≤
      pairAverage L βs (fun A _ => finLift (H p) A) +
        pairAverage L βs (fun A B => finLift (H p) A * finLift Xf B) := by
    rw [← pairAverage_add hβs]
    refine pairAverage_mono_good hβs fun a' c' ha' hc' => ?_
    simp only [finLift_coe]
    calc H p a' * H 0 c' ≤ H p a' * (1 + Xf c') :=
          mul_le_mul_right (zero_one_comparison _ (hH0 c' hc').1).1 _
      _ = _ := by rw [mul_add, mul_one]
  have hlo : pairAverage L βs (fun A _ => finLift (H p) A) ≤
      pairAverage L βs (fun A B => finLift (H p) A * finLift (H 0) B) +
        pairAverage L βs (fun A B => finLift (H p) A * finLift Xf B) := by
    rw [← pairAverage_add hβs]
    refine pairAverage_mono_good hβs fun a' c' ha' hc' => ?_
    simp only [finLift_coe]
    calc H p a' = H p a' * 1 := (mul_one _).symm
      _ ≤ H p a' * (H 0 c' + Xf c') :=
          mul_le_mul_right (zero_one_comparison _ (hH0 c' hc').1).2 _
      _ = _ := mul_add _ _ _
  have hMt := hm βt p
  have hMs := hm βs p
  have hE1 : 0 ≤ Real.sqrt d / G * twoPointMoment L βt p + twoPointMoment L βs p / G ^ 2 := by
    positivity
  have key := final_step (P0 := pairAverage L βs (fun A _ => finLift (H p) A))
    (P := pairAverage L βs (fun A B => finLift (H p) A * finLift (H 0) B))
    (Q := pairAverage L βs (fun A B => finLift (H p) A * finLift Xf B))
    (M := twoPointMoment L βt p)
    (e := |C1| * (Real.sqrt d / G * twoPointMoment L βt p + twoPointMoment L βs p / G ^ 2))
    (r := (Cs / G) * twoPointMoment L βt p * (4 * a) +
      (Cs / G) * (Cw / G) * (G⁻¹ * twoPointMoment L βs p))
    (CE := (|C1| + 4 * Cs * Cw) * ((1 + κ * Real.log (1 / d)) * Real.sqrt (d / G ^ 3) *
      twoPointMoment L βt p + twoPointMoment L βs p / G ^ 3))
    hMt (by positivity) (by have := ha; have := hCs; positivity) hup hlo
    (by
      refine hPHX.trans (le_of_eq ?_)
      exact ennreal_error_eq hG (by linarith only [hCs]) (by linarith only [hCw]) hMt hMs ha.le)
    (hone_u'.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_abs_self C1) hE1))))
    ((ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (le_abs_self C1) hE1))).trans hone_l')
    (final_arith hG hG₁ hd hh.le hMt hMs hCs hCw)
  simp only [finLift_two_mul]
  exact key

end Z6

end
