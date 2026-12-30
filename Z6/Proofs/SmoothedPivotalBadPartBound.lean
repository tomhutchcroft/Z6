module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.SwitchingLemma
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LatticeWeakConvolutionPowerBound
import Z6.Proofs.SmoothedPivotalGoodPartBound
import Z6.External.WeakLp
import Z6.Bridge.Critical

/-!
# Exceptional pivotal mass after smoothing

The pivotal tree inequality gives a convolution square. Interpolating its scaled square norm with
the cut estimate costs five powers of the coupling in the required mass estimate, using the weaker
linear lower bound on G.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1195

private abbrev Site := Fin 6 → ℤ

private lemma smooth_mass {L : ℕ} (hL : 1 ≤ L) {f : Site → ℝ}
    (hf : Summable f) (hf0 : ∀ x, 0 ≤ f x) :
    HasSum (fun x => ∑' y, interaction L y * f (x - y)) (∑' x, f x) := by
  have hs : Summable fun p : Site × Site => interaction L p.1 * f (p.2 - p.1) := by
    have hn : 0 ≤ (fun p : Site × Site => interaction L p.1 * f (p.2 - p.1)) :=
      fun p => mul_nonneg (Bridge.interaction_nonneg L p.1) (hf0 _)
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun y => ((Equiv.subRight y).summable_iff.mpr hf).mul_left (interaction L y), ?_⟩
    refine ((Bridge.summable_interaction L).mul_right (∑' x, f x)).congr fun y => ?_
    change interaction L y * ∑' x, f x = ∑' x, interaction L y * f (x-y)
    rw [tsum_mul_left, (show ∑' x, f (x - y) = ∑' x, f x from (Equiv.subRight y).tsum_eq f)]
  suffices he : (∑' x, ∑' y, interaction L y * f (x-y)) = ∑' x, f x by
    rw [← he]
    exact hs.prod_symm.prod.hasSum
  rw [Summable.tsum_comm (f := fun y x => interaction L y * f (x - y)) hs]
  simp_rw [tsum_mul_left, show ∀ y, ∑' x, f (x - y) = ∑' x, f x from
    fun y => (Equiv.subRight y).tsum_eq f]
  rw [tsum_mul_right, Auxiliary269.tsum_interaction_eq_one hL, one_mul]

private lemma smooth_tree {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {G : ℝ} {F b : Site → ℝ} (hs : Summable F) (hn : ∀ x, 0 ≤ F x)
    (hF : ∀ x, F x = ∑' y, interaction L y * normalizedTwoPoint L β (x-y))
    (hb : ∀ x, 0 ≤ b x)
    (hle : ∀ v, b v ≤ G⁻¹ * ∑' y, F y * normalizedTwoPoint L β (v-y)) (x : Site) :
    (∑' z, interaction L z * b (x-z)) ≤ G⁻¹ * ∑' y, F y * F (x-y) := by
  let μ := normalizedTwoPoint L β
  let w := fun z y => interaction L z * F y * μ (x - z - y)
  have hw : Summable fun p : Site × Site => w p.1 p.2 := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _) (hn _))
        (normalizedTwoPoint_nonneg L β _)) (fun p => ?_)
      (summable_mul_of_summable_norm (Bridge.summable_interaction L).norm hs.norm)
    exact mul_le_of_le_one_right (mul_nonneg (Bridge.interaction_nonneg L _) (hn _))
      (Auxiliary426.normalizedTwoPoint_le_one hβ _)
  have hcomp (z : Site) : interaction L z * b (x-z) ≤ G⁻¹ * ∑' y, w z y := by
    refine (mul_le_mul_of_nonneg_left (hle _) (Bridge.interaction_nonneg L z)).trans_eq ?_
    rw [mul_left_comm, ← tsum_mul_left]
    simp only [w, μ, mul_assoc]
  have ht : Summable fun z => G⁻¹ * ∑' y, w z y := hw.prod.mul_left _
  have hl := Summable.of_nonneg_of_le
    (fun z => mul_nonneg (Bridge.interaction_nonneg L z) (hb (x-z))) hcomp ht
  refine (hl.tsum_le_tsum hcomp ht).trans_eq ?_
  rw [tsum_mul_left, ← Summable.tsum_comm (f := w) hw]
  congr 1
  refine tsum_congr fun y => ?_
  rw [hF (x-y), ← tsum_mul_left]
  exact tsum_congr fun z => by
    simp only [w, μ, sub_right_comm x z y]
    ring

private lemma profile_eq {L : ℕ} {β : ℝ≥0} (hs : 0 < corrLength L β ^ 6)
    (p : ℝ≥0∞) (f : Site → ℝ) :
    eLpNorm ((corrLength L β ^ 6) • f) p
      (ENNReal.ofReal (corrLength L β ^ 6)⁻¹ • Measure.count) = scaledNorm L β p f := by
  rw [eLpNorm_const_smul, eLpNorm_smul_measure_of_ne_zero (by positivity),
    Real.eNorm_eq_ofReal_abs, abs_of_pos hs, smul_eq_mul, ← mul_assoc, one_div,
    ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hs.le, Real.inv_rpow hs.le, scaledNorm,
    show (6:ℝ) = (↑(6:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast_mul (corrLength_nonneg L β) 6, Real.rpow_sub hs,
    Real.rpow_one, div_eq_mul_inv]

private lemma interpolate (m : Measure Site) (f : Site → ℝ) :
    eLpNorm f (ENNReal.ofReal (12/7)) m ≤
      eLpNorm f 1 m ^ (1/6 : ℝ) * eLpNorm f 2 m ^ (5/6 : ℝ) := by
  have hf := (measurable_of_countable f).aestronglyMeasurable (μ := m)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m
    (show (7 / 2 : ℝ).HolderConjugate (7 / 5) by rw [Real.holderConjugate_iff]; norm_num)
    (measurable_of_countable (fun x => ‖f x‖ₑ ^ (2/7 : ℝ))).aemeasurable
    (measurable_of_countable (fun x => ‖f x‖ₑ ^ (10/7 : ℝ))).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2/7)
    (by norm_num : (0:ℝ) ≤ 10/7), ← ENNReal.rpow_mul,
    show (2:ℝ)/7 + 10/7 = 12/7 by norm_num, show (2:ℝ)/7 * (7/2) = 1 by norm_num,
    show (10:ℝ)/7 * (7/5) = 2 by norm_num, ENNReal.rpow_one] at h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top hf,
    eLpNorm_one_eq_lintegral_eNorm hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/(12/7))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simp only [← ENNReal.rpow_mul]
  norm_num

private lemma sqrt_weight {s z t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.sqrt (s / z) * (t / Real.sqrt s) ≤ t / Real.sqrt z := by
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    simp only [Real.sqrt_zero, div_zero, mul_zero]
    exact div_nonneg ht (Real.sqrt_nonneg _)
  rw [Real.sqrt_div h.le]
  exact le_of_eq (by field_simp [(Real.sqrt_pos.mpr h).ne'])

-- The full-space switching formula suffices, since smoothing is only used at U = ∅.
private lemma cut_le_sigma {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < (β : ℝ))
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β)
    (v : Site) (E : Set (Bond → Bool)) (hE : E ⊆ {ω | v ∈ clusterOff ∅ ω 0}) :
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    (ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
      ∫⁻ ω in E, ENNReal.ofReal
        (Real.sqrt (((clusterOff ∅ ω 0).encard : ℝ≥0∞).toReal / zetaReal L β) *
          ((β : ℝ) * a * pivotalDist (closeAt ∅ ω) 0 v /
            Real.sqrt ((clusterOff ∅ ω 0).encard : ℝ≥0∞).toReal)) ∂percolationMeasure L β).toReal ≤
      sigmaOff L β ∅ 0 v := by
  intro a
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hz := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have ha : 0 < a := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ0 (entryJ_pos hL))))
  have hcl : ∀ ω : Bond → Bool, closeAt ∅ ω = ω := by
    intro ω; funext e; simp [closeAt]
  have hsub : E ⊆ {ω | v ∈ cluster ω 0} := by simpa [clusterOff, hcl] using hE
  obtain ⟨hi, hd⟩ := (switching_lemma hL (NNReal.coe_pos.mp hβ0) hβ).2.1 v
  have hb : 0 ≤ flowB L β / ((β : ℝ) * chiReal L β) :=
    div_nonneg (div_nonneg (Real.sqrt_nonneg _) hg.le) (by positivity)
  let k := (β : ℝ) * a / Real.sqrt (zetaReal L β)
  have hk : 0 ≤ k := by unfold k; positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := k)) hi.ne) ?_) hb).trans_eq ?_
  swap
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk, sigmaOff]
    simp_rw [Auxiliary426.twoPointOff_empty]
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg), flowB, flowV,
      Real.sqrt_div hz.le, Real.sqrt_sq hχ.le]
    unfold k a
    field_simp [hg.ne', hχ.ne', (Real.sqrt_pos.mpr hz).ne', hβ0.ne']
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono' (Measure.restrict_mono hsub le_rfl) ?_
    intro ω
    dsimp only
    rw [hcl, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hk]
    apply ENNReal.ofReal_le_ofReal
    refine (sqrt_weight ENNReal.toReal_nonneg (by positivity)).trans_eq ?_
    unfold k
    ring

private lemma scaled_one {L : ℕ} {β : ℝ≥0} {f : Site → ℝ}
    (hf : Summable f) (hn : ∀ x, 0 ≤ f x) :
    scaledNorm L β 1 f = ENNReal.ofReal (∑' x, f x) := by
  rw [scaledNorm, eLpNorm_one_eq_lintegral_eNorm
    (measurable_of_countable f).aestronglyMeasurable, lintegral_count,
    ENNReal.ofReal_tsum_of_nonneg hn hf]
  simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hn _)]

private lemma square_root_bound {D : ℝ} (hD : 0 < D) {A X : ℝ≥0∞}
    (h : X ^ 2 ≤ ENNReal.ofReal D * A ^ 3) :
    X ≤ ENNReal.ofReal (D ^ (1/2 : ℝ)) * A ^ (3/2 : ℝ) := by
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hD.le (by norm_num),
    ← ENNReal.rpow_natCast X 2, ← ENNReal.rpow_natCast A 3,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h'
  norm_num at h' ⊢
  exact h'

private lemma square_profile {s G D : ℝ} (hs : 0 < s) (hg : 0 < G) (hD : 0 < D)
    (F b : Site → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hle : ∀ x, b x ≤ G⁻¹ * ∑' y, F y * F (x-y))
    (A : ℝ≥0∞)
    (hc : let m : Measure Site := ENNReal.ofReal s⁻¹ • Measure.count
          eLpNorm (convolution (s • F) (s • F) (ContinuousLinearMap.mul ℝ ℝ) m) 2 m ^ 2 ≤
            ENNReal.ofReal D * A ^ 3) :
    eLpNorm (s • b) 2 (ENNReal.ofReal s⁻¹ • Measure.count) ≤
      ENNReal.ofReal (D ^ (1/2 : ℝ) / G) * A ^ (3/2 : ℝ) := by
  let m : Measure Site := ENNReal.ofReal s⁻¹ • Measure.count
  let g := convolution (s • F) (s • F) (ContinuousLinearMap.mul ℝ ℝ) m
  have h : ∀ x, ‖(s • b) x‖ ≤ (G⁻¹ • g) x := by
    intro x
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le (hb x))]
    have he : g x = s * ∑' y, F y * F (x-y) := by
      unfold g m
      rw [Auxiliary220.convolution_eq_tsum (by positivity)]
      simp only [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm s (F _) s, tsum_mul_left]
      field_simp
    rw [he, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle x) hs.le
  refine (eLpNorm_mono_real (measurable_of_countable _).aestronglyMeasurable h).trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity),
    div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact mul_le_mul' le_rfl (square_root_bound hD hc)

-- The two powers of d cancel down to the prescribed exponent P.
private lemma combine {P B c D G d : ℝ} (hB : 0 < B) (hc : 0 < c) (hD : 0 < D)
    (hd : 0 < d) (hg : c * d ≤ G) (A : ℝ≥0∞) :
    ENNReal.ofReal (B * d ^ (6*P+5)) ^ (1/6 : ℝ) *
      (ENNReal.ofReal (D / G) * A ^ (3/2 : ℝ)) ^ (5/6 : ℝ) ≤
      ENNReal.ofReal (B ^ (1/6 : ℝ) * (D/c) ^ (5/6 : ℝ) * d ^ P) * A ^ (5/4 : ℝ) := by
  have h : D / G ≤ D / c * d ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left hD.le (by positivity) hg
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, ← ENNReal.rpow_mul,
    show (3:ℝ)/2*(5/6) = 5/4 by norm_num]
  apply mul_le_mul' _ le_rfl
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h)
    (by norm_num : (0:ℝ) ≤ 5/6))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow hB.le (by positivity), Real.mul_rpow (by positivity : 0 ≤ D / c)
      (by positivity), ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le, mul_mul_mul_comm,
    ← Real.rpow_add hd, show (6*P+5)*(1/6) + -1*(5/6) = P by ring]

-- Extend the comparison across the entry interval.
private lemma scale_history (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hsmall : δ ≤ 1e-8 →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        1 ≤ L ∧ 0 < (β : ℝ) ∧ 0 < corrLength L β ^ 6 ∧ 0 < flowLambda L β ∧
          c * flowLambda L β ≤ flowG L β := by
  have hex : ∃ θ ≤ (1 : ℝ), ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ L : ℕ, 1 ≤ L → N ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        c * flowLambda L β ^ θ ≤ flowG L β := by
    by_cases hδ : δ ≤ 1e-8
    · obtain ⟨c, hc, N, hN⟩ := hsmall hδ
      exact ⟨2/7+8*δ, by linarith, c, hc, N, fun L _ => hN L⟩
    obtain ⟨c, hc, N, hN⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀1
    refine ⟨0.287, by norm_num, c, hc, N, ?_⟩
    intro L hL hNL T H β hβ hs ht
    obtain ⟨b, hb, hle, he⟩ := Auxiliary269.exists_entry_time hL hβ hs
    let b₀ : ℝ≥0 := ⟨b, by linarith⟩
    have hb₀ : b₀ ≤ β := NNReal.coe_le_coe.mp hle
    exact (hN L hNL T H b₀ ((ENNReal.coe_le_coe.mpr hb₀).trans_lt hβ) he β hβ hs ht).2.2
  obtain ⟨θ, hθ, c, hc, N, hN⟩ := hex
  refine ⟨min c (1/2), by positivity, max (max 1 N) ⌈c₀⁻¹⌉₊, ?_⟩
  intro L hNL T H β hβ hs ht
  have hL : 1 ≤ L := by omega
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have h : 1/2 ≤ (β : ℝ) ∧ flowLambda L β ≤ c₀⁻¹ * entryJ L := by
    rcases le_total (flowTime L β) (entryS0 L) with he | he
    · have he' := H.2 β hβ hs he
      exact ⟨he'.2.2.2.1, he'.2.2.1⟩
    exact Auxiliary269.lambda_le_of_stopped hL H hβ he ht
  have hb : 0 < (β : ℝ) := (by norm_num : (0:ℝ) < 1/2).trans_le h.1
  have hξ : 0 < corrLength L β :=
    Real.sqrt_pos.mpr ((div_pos_iff_of_pos_right (chiReal_pos hβ')).mp (flowS_pos hL hb hβ'))
  have hd := flowLambda_pos hL hb hβ'
  have hd1 : flowLambda L β ≤ 1 := by
    apply h.2.trans
    have hn : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
    rw [entryJ, ← div_eq_mul_inv, div_le_one hn]
    have := two_mul_le_rangeCount L
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈c₀⁻¹⌉₊ ≤ rangeCount L))
  refine ⟨hL, hb, pow_pos hξ _, hd, ?_⟩
  rcases le_total (flowTime L β) (entryS0 L) with he | he
  · exact (mul_le_of_le_one_right (by positivity) hd1).trans
      ((min_le_right _ _).trans (H.2 β hβ hs he).1)
  refine le_trans ?_ (hN L hL (by omega) T H β hβ he ht)
  exact mul_le_mul (min_le_left _ _)
    ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hd hd1 hθ)) hd.le hc.le

private lemma norm_bounds {L : ℕ} {β : ℝ≥0} {P B c D C : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hD : 0 < D) (hs : 0 < corrLength L β ^ 6)
    (hd : 0 < flowLambda L β) (hg : c * flowLambda L β ≤ flowG L β)
    (hC₂ : D ^ (1/2 : ℝ) ≤ C)
    (hC₁ : B ^ (1/6 : ℝ) * (D ^ (1/2 : ℝ) / c) ^ (5/6 : ℝ) ≤ C)
    (F b : Site → ℝ) (hF : scaledNorm L β 1 F = 1)
    (hb : ∀ x, 0 ≤ b x)
    (hm : scaledNorm L β 1 b ≤ ENNReal.ofReal (B * flowLambda L β ^ (6*P+5)))
    (hle : ∀ x, b x ≤ (flowG L β)⁻¹ * ∑' y, F y * F (x-y))
    (hconv : ∀ a : ℝ, 0 < a →
      let m : Measure Site := ENNReal.ofReal a • Measure.count
      ∀ f : Site → ℝ, MemLp f 1 m → weakK m (3/2) f < ⊤ →
        eLpNorm (convolution f f (ContinuousLinearMap.mul ℝ ℝ) m) 2 m ^ 2 ≤
          ENNReal.ofReal D * eLpNorm f 1 m * weakK m (3/2) f ^ 3)
    (A : ℝ≥0∞) (hA : latticeWeakNorm L β (3 / 2) F ≤ A) :
    scaledNorm L β 2 b ≤ ENNReal.ofReal (C / flowG L β) * A ^ (3 / 2 : ℝ) ∧
    scaledNorm L β (ENNReal.ofReal (12 / 7)) b ≤
      ENNReal.ofReal (C * flowLambda L β ^ P) * A ^ (5 / 4 : ℝ) := by
  let s := corrLength L β ^ 6
  let m : Measure Site := ENNReal.ofReal s⁻¹ • Measure.count
  let : SigmaFinite m := Auxiliary426.sigmaFinite_scaled _ ENNReal.ofReal_ne_top
  have hG := (mul_pos hc hd).trans_le hg
  have h1 : eLpNorm (s • F) 1 m = 1 := (profile_eq hs 1 F).trans hF
  have hK : weakK m (3/2) (s • F) ≤ A :=
    (Auxiliary24.weakK_le_weakN (by norm_num : (1:ℝ) < 3/2) (measurable_of_countable _)).trans hA
  have hsq : eLpNorm (convolution (s • F) (s • F) (ContinuousLinearMap.mul ℝ ℝ) m) 2 m ^ 2 ≤
      ENNReal.ofReal D * A ^ 3 := by
    rcases eq_or_lt_of_le (le_top : A ≤ ⊤) with rfl | hfin
    · rw [ENNReal.top_pow (by decide : 3 ≠ 0), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hD).ne']
      exact le_top
    have hmem : MemLp (s • F) 1 m :=
      h1.trans_lt ENNReal.one_lt_top
    have h := hconv s⁻¹ (inv_pos.mpr hs) _ hmem (hK.trans_lt hfin)
    refine h.trans ?_
    change ENNReal.ofReal D * eLpNorm (s • F) 1 m * weakK m (3/2) (s • F) ^ 3 ≤ _
    rw [h1, mul_one]
    gcongr
  have h2 := square_profile hs hG hD F b hb hle A hsq
  rw [profile_eq hs] at h2
  refine ⟨h2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hC₂ hG.le)) le_rfl), ?_⟩
  have hint := interpolate m (s • b)
  unfold m s at hint
  rw [profile_eq hs, profile_eq hs, profile_eq hs] at hint
  refine hint.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hm (by norm_num))
    (ENNReal.rpow_le_rpow h2 (by norm_num))).trans ?_)
  exact (combine hB hc (by positivity : 0 < D ^ (1/2 : ℝ)) hd hg A).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁
      (Real.rpow_pos_of_pos hd P).le)) le_rfl)

end Auxiliary1195
open Auxiliary1195

set_option linter.unusedVariables false in
/-- The bad part is the Russo weight strictly above the cutoff. The weak-norm bound for the current
smoothed kernel can be any past bound. -/
theorem smoothed_pivotal_bad_part_bound_of_inputs
    (h_sigmaOff_le_interaction_mu_convolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
    Summable (fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)) ∧
    sigmaOff L β U u v ≤ (flowG L β)⁻¹ *
      (∑' x : (Fin 6 → ℤ), (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)))
    (h_lattice_weak_convolution_power_bound :
    ∃ C > (0 : ℝ), ∀ (a : ℝ), 0 < a →
      let m : Measure (Fin 6 → ℤ) := ENNReal.ofReal a • Measure.count
      ∀ f : (Fin 6 → ℤ) → ℝ, MemLp f 1 m → weakK m (3 / 2) f < ⊤ →
        let M := eLpNorm f 1 m
        let K := weakK m (3 / 2) f
        let conv := fun g => convolution f g (ContinuousLinearMap.mul ℝ ℝ) m
        let pow := fun j : ℕ => (conv^[j - 1]) f
        eLpNorm (pow 2) 2 m ^ 2 + eLpNorm (pow 4) ⊤ m ≤ ENNReal.ofReal C * M * K ^ 3 ∧
        ∀ j : ℕ, 4 ≤ j →
          eLpNorm (pow j) ⊤ m ≤ ENNReal.ofReal C * M ^ (j - 3) * K ^ 3)
    (h_global_pivotal_exponential_and_cut :
    ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ),
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C₂ > (0 : ℝ), ∀ P > (0 : ℝ), ∃ cut > (0 : ℝ), ∃ C₃ > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (U : Finset (Fin 6 → ℤ)) (u : (Fin 6 → ℤ)),
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    (susceptibility L β)⁻¹ *
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
          ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
    C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / flowLambda L β ∧
    (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * Real.log (1 / flowLambda L β) < pv U u v ω},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (C₃ * flowLambda L β ^ P))
    (h_scale_exponent_lower_bound : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8),
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (P : ℝ) (hP : 0 < P) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ cut > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    let bad := fun v : (Fin 6 → ℤ) => (ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff (∅ : Finset (Fin 6 → ℤ)) ω 0 ∧ cut * Real.log (1 / flowLambda L β) < pv (∅ : Finset (Fin 6 → ℤ)) 0 v ω},
          ENNReal.ofReal (Real.sqrt (((clusterOff (∅ : Finset (Fin 6 → ℤ)) ω 0).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv (∅ : Finset (Fin 6 → ℤ)) 0 v ω) ∂percolationMeasure L β).toReal
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    let Jbad := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * bad (x - y))
    Summable bad ∧
    (∀ x, Jbad x ≤ (flowG L β)⁻¹ * (∑' y : Fin 6 → ℤ, F y * F (x - y))) ∧
    ∀ A : ℝ≥0∞, latticeWeakNorm L β (3 / 2) F ≤ A →
      scaledNorm L β 2 Jbad ≤ ENNReal.ofReal (C / flowG L β) * A ^ (3 / 2 : ℝ) ∧
      scaledNorm L β (ENNReal.ofReal (12 / 7)) Jbad ≤
        ENNReal.ofReal (C * flowLambda L β ^ P) * A ^ (5 / 4 : ℝ) := by
  obtain ⟨c, hc, N, hN⟩ := scale_history δ M c₀ K K' hc₀ hc₀1
    (h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀1)
  obtain ⟨D, hD, hconv⟩ := h_lattice_weak_convolution_power_bound
  obtain ⟨_, _, _, _, hcut⟩ := h_global_pivotal_exponential_and_cut
  obtain ⟨_, _, hcut⟩ := hcut δ M c₀ K K' hc₀ hc₀1
  obtain ⟨cut, hcut, B, hB, N', hmass⟩ := hcut (6*P+5) (by positivity)
  let C₂ := D ^ (1/2 : ℝ)
  let C₁ := B ^ (1/6 : ℝ) * (C₂ / c) ^ (5/6 : ℝ)
  refine ⟨cut, hcut, max C₂ C₁, lt_max_of_lt_left (by unfold C₂; positivity), max N N', ?_⟩
  intro L hNL T H β hβ hs ht
  obtain ⟨hL, hb, hξ, hd, hg⟩ := hN L ((le_max_left _ _).trans hNL) T H β hβ hs ht
  have hG := (mul_pos hc hd).trans_le hg
  have hm := (hmass L ((le_max_right _ _).trans hNL) T H β hβ hs ht ∅ 0).2.2
  intro a pv bad F Jbad
  have hsumm : Summable bad :=
    ENNReal.summable_toReal (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have hn : ∀ x, 0 ≤ bad x := fun _ => ENNReal.toReal_nonneg
  have hjn : ∀ x, 0 ≤ Jbad x :=
    fun x => tsum_nonneg fun y => mul_nonneg (Bridge.interaction_nonneg L y) (hn _)
  have hj : HasSum Jbad (∑' x, bad x) := smooth_mass hL hsumm hn
  have hjm : scaledNorm L β 1 Jbad ≤ ENNReal.ofReal (B * flowLambda L β ^ (6*P+5)) := by
    rw [scaled_one hj.summable hjn, hj.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn hsumm]
    exact (tsum_le_tsum fun _ => ENNReal.ofReal_toReal_le).trans hm
  have hf : HasSum F (∑' x, normalizedTwoPoint L β x) :=
    smooth_mass hL (summable_normalizedTwoPoint hβ) (normalizedTwoPoint_nonneg L β)
  have hfn : ∀ x, 0 ≤ F x := fun x => tsum_nonneg fun y =>
    mul_nonneg (Bridge.interaction_nonneg L y) (normalizedTwoPoint_nonneg L β _)
  have hf1 : scaledNorm L β 1 F = 1 := by
    rw [scaled_one hf.summable hfn, hf.tsum_eq, tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have point : ∀ v, bad v ≤ (flowG L β)⁻¹ * ∑' y, F y * normalizedTwoPoint L β (v-y) := by
    intro v
    have htree := (h_sigmaOff_le_interaction_mu_convolution L hL β hβ ∅ 0 v).2
    rw [sub_zero] at htree
    exact (cut_le_sigma hL hb hβ hG v
      {ω | v ∈ clusterOff ∅ ω 0 ∧ cut * Real.log (1 / flowLambda L β) < pv ∅ 0 v ω}
      (fun _ h => h.1)).trans htree
  have smooth : ∀ x, Jbad x ≤ (flowG L β)⁻¹ * ∑' y, F y * F (x-y) :=
    smooth_tree hβ hf.summable hfn (fun _ => rfl) hn point
  refine ⟨hsumm, smooth, norm_bounds hB hc hD hξ hd hg (le_max_left C₂ C₁)
    (le_max_right C₂ C₁) F Jbad hf1 hjn hjm smooth ?_⟩
  intro r hr m f hf' hK
  exact le_self_add.trans (hconv r hr f hf' hK).1

end Z6
