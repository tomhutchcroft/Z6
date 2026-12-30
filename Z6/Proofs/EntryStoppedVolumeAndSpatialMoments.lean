module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryStoppedVolumeAndSpatialMomentsAux
import Z6.Assembly.SpatialMomentFlow
import Z6.Proofs.EventuallyBoundedVolumeBiasedMoments
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux
import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraph
import Z6.Proofs.EntryDyadicPositivePiecesAux5

/-!
# Volume and spatial moments up to the coarse stop

The pivotal premise gives the derivative data used for the spatial recursion. The initial walk
estimates control the past before entry. The bootstrap setup provides a positive entry time, and
the assumed stops give the subsequent bounds directly. For mixed moments, rerooting and a square
inequality reduce the estimate to the two pure moments at twice the orders.
-/

public section
open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary1319
open Auxiliary527
noncomputable section
variable {L : ℕ} {b : ℝ≥0}

-- A factorial majorant for the n-th volume-biased moment.
def V (n : ℕ) : ℝ := 4^n * n.factorial

lemma df_le (n : ℕ) : Nat.doubleFactorial (2*n-1) ≤ 2^n * n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)-1 = 2*n+1 by omega, Nat.doubleFactorial_add_one,
      Nat.factorial_succ, pow_succ]
    exact (Nat.mul_le_mul (by omega : 2*n+1 ≤ 2*(n+1)) ih).trans_eq (by ring)

lemma vol (hb : (b : ℝ≥0∞) < criticalIntensity L) (hv : 1/2 ≤ flowV L b) (n : ℕ) :
    (volumeMoment L b (n+1)).toReal / (chiReal L b * zetaReal L b ^ n) ≤ V n := by
  have hc := chiReal_pos (crit hb)
  have hz := zero_lt_one.trans_le (one_le_zetaReal (crit hb))
  have hh := (le_div_iff₀ (sq_pos_of_pos hc)).mp hv
  have ht := volumeMoment_le_tree L b (k := n+1) (by omega)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top (susceptibility_lt_top hb).ne)) ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ← chiReal_coe,
    show 2*(n+1)-3 = 2*n-1 by omega, show 2*(n+1)-1 = 2*n+1 by omega, pow_succ,
    pow_mul] at he
  rw [div_le_iff₀ (by positivity)]
  refine he.trans ?_
  calc
    _ ≤ ((2:ℝ)^n * n.factorial) * ((2*zetaReal L b)^n * chiReal L b) := by
      gcongr
      · exact_mod_cast df_le n
      · linarith
    _ = _ := by unfold V; rw [mul_pow, show (4:ℝ) = 2*2 by norm_num, mul_pow]; ring

lemma vb (hb : (b : ℝ≥0∞) < criticalIntensity L) (hv : 1/2 ≤ flowV L b) (n : ℕ) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ n) ≤
      ENNReal.ofReal (V n) := by
  rw [Auxiliary802.biased_pow_eq hb]
  exact ENNReal.ofReal_le_ofReal (vol hb hv n)

lemma zpos (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Set Pt) :
    0 ≤ normalizedVolume L b A := div_nonneg ENNReal.toReal_nonneg
  (zero_le_one.trans (one_le_zetaReal (crit hb)))

lemma volume_exp (hb : (b : ℝ≥0∞) < criticalIntensity L) (hv : 1/2 ≤ flowV L b)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/8) :
    volumeBiased L b (fun A => ENNReal.ofReal (Real.exp (c * normalizedVolume L b A))) ≤
      ENNReal.ofReal 2 := by
  let a (n : ℕ) := c^n / n.factorial
  have hp (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have e (A : Set Pt) : ENNReal.ofReal (Real.exp (c * normalizedVolume L b A)) =
      ∑' n, ENNReal.ofReal (a n) * ENNReal.ofReal (normalizedVolume L b A) ^ n := by
    have h := NormedSpace.expSeries_div_hasSum_exp (c * normalizedVolume L b A)
    rw [Real.exp_eq_exp_ℝ, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n =>
      div_nonneg (pow_nonneg (mul_nonneg hc.le (zpos hb A)) _) (by positivity)) h.summable]
    exact tsum_congr fun n => by rw [mul_pow, mul_div_right_comm,
      ENNReal.ofReal_mul (show 0 ≤ c^n / n.factorial by positivity), ENNReal.ofReal_pow (zpos hb A)]
  calc
    _ = ∑' n, ENNReal.ofReal (a n) * volumeBiased L b
          (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ n) := by
      simp only [Auxiliary214.volumeBiased_eq_tsum hb, e, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      exact tsum_congr fun n => tsum_congr fun A => by ac_rfl
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (1 * (1/2:ℝ)^n) := by
      refine tsum_le_tsum fun n => (mul_le_mul_right (vb hb hv n) _).trans ?_
      rw [← ENNReal.ofReal_mul (hp n), one_mul]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans (b := (c*4)^n) ?_ (pow_le_pow_left₀ (by positivity) (by linarith) _)
      unfold a V
      rw [mul_pow]
      exact le_of_eq (by field_simp)
    _ = _ := by rw [geom zero_le_one, one_mul]

private theorem reroot_pairs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Pt → ℝ≥0∞) :
    volumeBiased L β (finLift fun A => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ u ∈ A, ∑ v ∈ A, a (u - v)) =
        (∑' x, a x * twoPoint L β x) / susceptibility L β := by
  classical
  let row (A : Set Pt) (v : Pt) := ∑' u : Pt, A.indicator (fun z => a (z - v)) u
  let F : Set Pt × Pt → ℝ≥0∞ := fun q => (q.1.encard : ℝ≥0∞)⁻¹ * row q.1 q.2
  have hinv (A : Set Pt) (v z : Pt) : F ((· + z) '' A, v + z) = F (A, v) := by
    simp only [F, row, (add_left_injective z).encard_image]
    congr 1
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun u => ?_
    simp [Set.indicator_apply, add_sub_add_right_eq_sub]
  have hsum (A : Finset Pt) : (∑' v : (A : Set Pt), row A v) =
      ∑ u ∈ A, ∑ v ∈ A, a (u - v) := by
    refine (Finset.tsum_subtype A (row A)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold row
    rw [← tsum_subtype (A : Set Pt) (fun u => a (u - v))]
    exact Finset.tsum_subtype A (fun u => a (u - v))
  calc
    _ = ∫⁻ q, F q ∂rootedLaw L β := by
      rw [lintegral_rootedLaw_eq_volumeBiased hβ]
      unfold volumeBiased
      congr 1
      apply lintegral_congr_ae
      filter_upwards [Auxiliary853.ae_cluster_finset hβ] with ω hω
      obtain ⟨A, hA⟩ := hω
      rw [hA, finLift_coe]
      simp only [F, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.tsum_mul_left, ← mul_assoc, ← pow_two, ← ENNReal.inv_pow, hsum]
    _ = _ := by
      rw [lintegral_rootedLaw_of_invariant hβ F hinv, ← Auxiliary853.lintegral_tsum_cluster]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      dsimp only [F, row]
      rw [← mul_assoc, ENNReal.mul_inv_cancel
        (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω, one_mul,
        tsum_subtype (cluster ω 0) a]
      simp only [sub_zero]

private theorem pair_mean (p : ℕ) {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : Summable fun x : Pt => ‖latticeEuclid x‖ ^ p * (twoPoint L β x).toReal) :
    volumeBiased L β (finLift fun A => ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ p)) =
        ENNReal.ofReal (twoPointMoment L β p) := by
  rw [reroot_pairs hβ (fun x => ENNReal.ofReal (‖latticeEuclid x‖ ^ p))]
  simp only [twoPointMoment, normalizedTwoPoint, ← mul_div_assoc, tsum_div_const]
  rw [ENNReal.ofReal_div_of_pos (Auxiliary214.chiReal_pos' hβ), Auxiliary214.ofReal_chiReal hβ,
    ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (by positivity) ENNReal.toReal_nonneg) hs]
  congr 1
  exact tsum_congr fun x => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (twoPoint_ne_top L β x)]

lemma pair_sq (p : ℕ) (A : Finset Pt) :
    ((∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u-v)‖ ^ p) / (A.card:ℝ)^2)^2 ≤
      (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u-v)‖ ^ (p*2)) / (A.card:ℝ)^2 := by
  have h := sum_div_card_sq_le_sum_sq_div_card (s := A ×ˢ A)
    (f := fun z => ‖latticeEuclid (z.1 - z.2)‖ ^ p)
  simpa only [Finset.sum_product, Finset.card_product, Nat.cast_mul,
    ← pow_two (A.card : ℝ), ← pow_mul] using h

lemma pair_e (p : ℕ) (A : Finset Pt) :
    ENNReal.ofReal ((∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u-v)‖ ^ p) / (A.card:ℝ)^2) = ((A.card : ℝ≥0∞)^2)⁻¹ *
      ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ p) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rw [ENNReal.ofReal_div_of_pos (pow_pos (by exact_mod_cast hA.card_pos) _),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun v _ =>
    pow_nonneg (norm_nonneg (latticeEuclid (u - v))) p)]
  exact Finset.sum_congr rfl fun u _ =>
    ENNReal.ofReal_sum_of_nonneg (fun v _ => pow_nonneg (norm_nonneg (latticeEuclid (u - v))) p)

def shape (m : ℕ) (r : ℝ) := finLift fun A : Finset Pt =>
  ((A.card:ℝ)^2 * r^(2*m))⁻¹ * ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x-y)‖^(2*m)

lemma shape_sq (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (m : ℕ)
    {r : ℝ} (hr : 0 < r) :
    volumeBiased L b (fun A => ENNReal.ofReal (shape m r A ^ 2)) ≤
      ENNReal.ofReal (twoPointMoment L b (2*(2*m)) / r^(2*(2*m))) := by
  let p := 2*(2*m)
  let F := finLift fun A : Finset Pt => ((A.card : ℝ≥0∞)^2)⁻¹ *
    ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u-v)‖ ^ p)
  let c := (r^p)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hf : volumeBiased L b F = ENNReal.ofReal (twoPointMoment L b p) :=
    pair_mean p hb (radial (2*m) (fun _ => ENNReal.toReal_nonneg) (st hl hb · (2*m))).1
  calc
    _ ≤ volumeBiased L b (fun A => ENNReal.ofReal c * F A) := by
      refine Auxiliary214.volumeBiased_mono _ _ fun B => ?_
      by_cases h : B.Finite
      · unfold F
        rw [← h.coe_toFinset, shape, finLift_coe, finLift_coe,
          ← pair_e, ← ENNReal.ofReal_mul hc]
        apply ENNReal.ofReal_le_ofReal
        have a := mul_le_mul_of_nonneg_left (pair_sq (2*m) h.toFinset) hc
        rw [mul_comm (2*m) 2] at a
        refine le_trans (le_of_eq ?_) a
        unfold c p
        rw [pow_mul r 2 (2*m)]
        ring
      · simp [shape, F, finLift, h]
    _ = _ := by
      rw [Auxiliary214.volumeBiased_const_mul' L b _ ENNReal.ofReal_ne_top, hf,
        ← ENNReal.ofReal_mul hc, div_eq_inv_mul]

def H (A : ℝ) (n : ℕ) := 6 * (6*A)^n * B 2 n
lemma hpos {A : ℝ} (ha : 0 < A) (n : ℕ) : 0 ≤ H A n := by unfold H B; positivity

-- Use the square inequality before averaging. This avoids any need for
-- independence between the spatial and volume marks.
lemma mixed (hl : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hv : 1/2 ≤ flowV L b) (hs : S L b ≤ 2 * xiSqReal L b)
    {A : ℝ} (ha : 0 < A) (hu : ∀ i n, U L i n b ≤ A^n) (m k : ℕ) :
    volumeBiased L b (fun a => ENNReal.ofReal (normalizedVolume L b a ^ k *
      shape m (corrLength L b) a)) ≤ ENNReal.ofReal (V (2*k) + H A (2*m)) := by
  have hx : 0 < xiSqReal L b := by linarith [sp hl hb]
  have hr : 0 < corrLength L b := Real.sqrt_pos.mpr hx
  have he : corrLength L b ^ 2 = xiSqReal L b := Real.sq_sqrt hx.le
  have h (n : ℕ) : twoPointMoment L b (2*n) / corrLength L b ^ (2*n) ≤ H A n := by
    rw [div_le_iff₀ (by positivity), pow_mul, he]
    refine (mu_bound hl hb hu n).trans ?_
    calc
      _ ≤ 6 * (6*A)^n * B (2*xiSqReal L b) n := by
        have := sp hl hb
        unfold B
        gcongr
      _ = _ := by unfold H B; rw [mul_pow 2]; ring
  let f (a : Set Pt) := ENNReal.ofReal (normalizedVolume L b a) ^ (2*k)
  let g (a : Set Pt) := ENNReal.ofReal (shape m (corrLength L b) a ^ 2)
  have hle (a : Set Pt) : ENNReal.ofReal (normalizedVolume L b a ^ k *
      shape m (corrLength L b) a) ≤ f a + g a := by
    unfold f g
    rw [← ENNReal.ofReal_pow (zpos hb _),
      ← ENNReal.ofReal_add (pow_nonneg (zpos hb _) _) (sq_nonneg _), mul_comm 2 k, pow_mul]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (normalizedVolume L b a ^ k - shape m (corrLength L b) a)]
  refine (Auxiliary214.volumeBiased_mono _ (fun a => f a + g a) hle).trans ?_
  have ha' : volumeBiased L b (fun a => f a + g a) = volumeBiased L b f + volumeBiased L b g := by
    simp only [Auxiliary214.volumeBiased_eq_tsum hb, mul_add, tsum_add]
  rw [ha', ENNReal.ofReal_add (by unfold V; positivity) (hpos ha _)]
  exact add_le_add (vb hb hv _) ((shape_sq hl hb m hr).trans (ENNReal.ofReal_le_ofReal (h _)))

def bound (A : ℝ) (m k : ℕ) := A^m + V (k-1) + (V (2*k) + H A (2*m))
lemma bounds {A : ℝ} (ha : 0 < A) (m k : ℕ) :
    0 < bound A m k ∧ A^m ≤ bound A m k ∧ V (k-1) ≤ bound A m k ∧
    V (2*k) + H A (2*m) ≤ bound A m k := by
  have hp (n : ℕ) : 0 ≤ V n := by unfold V; positivity
  have h := hpos ha (2*m)
  unfold bound
  exact ⟨by linarith [hp (k-1),hp (2*k),pow_pos ha m], by linarith [hp (k-1),hp (2*k)],
    by linarith [hp (2*k), pow_pos ha m], by linarith [hp (k-1), pow_pos ha m]⟩

lemma sizes {A : ℝ} (ha : 2 ≤ A) :
    24 ≤ 200000*A^2 ∧ 0 < (100*A)⁻¹ ∧ (100*A)⁻¹ ≤ 1/8 ∧
    ((100*A)⁻¹)^2 * (6*A) ≤ 1/2 := by
  have hp : 0 < A := by linarith
  refine ⟨by nlinarith, by positivity, ?_, ?_⟩
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  · field_simp
    linarith

end
end Auxiliary1319

open Auxiliary1319 in
/-- The constants for the moments and exponential series precede the square stop constant. Jᵢ uses the
same factorial and spatial scale as Uᵢ. The volume series uses the volume-biased Z, and mixed
moments use rooted volume-biased products of normalized volumes and spatial pair moments. -/
theorem entry_stopped_volume_and_spatial_moments_of_inputs
    (h_entry_pivotal_pointwise_inequalities : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let J := interaction L
      let χ := chiReal L β
      let G := flowG L β
      let atom : (Fin 6 → ℤ) → ℝ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ) : ℕ → (Fin 6 → ℤ) → ℝ
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      let τ (b : ℝ) z := (twoPoint L b.toNNReal z).toReal
      let μ := normalizedTwoPoint L β
      0 < G ∧
      DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      (∀ n : ℕ, Summable (convPow J n) ∧ Summable (convPow (τ β) n)) ∧
      (∀ z, let f := fun b => τ b z
        let fμ := fun b : ℝ => normalizedTwoPoint L b.toNNReal z
        DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ fμ (Set.Ici 0) β ∧
        Summable (fun w => τ β w * τ β (z - w)) ∧
        Summable (fun w => μ w * μ (z - w)) ∧
        Summable (fun w => J w * (τ β ⋆ᵣ₊ τ β) (z - w)) ∧
        Summable (fun w => J w * (μ ⋆ᵣ₊ μ) (z - w)) ∧
        derivWithin f (Set.Ici 0) β ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z ∧
        sigmaLaw L β z ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z ∧
        timeDeriv L fμ β ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z - μ z) ∧
      (∀ a r : ℕ, 1 ≤ r → ∀ z,
        let f := fun b => (convPow J a ⋆ᵣ₊ convPow (τ b) r) z
        DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
        Summable (fun w => convPow J (a + 1) w * convPow (τ β) (r + 1) (z - w)) ∧
        derivWithin f (Set.Ici 0) β / (G * χ ^ 2) ≤
          ((r : ℝ) / G) * (χ ^ 2)⁻¹ * (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (r + 1)) z))
    (h_entry_coarse_bootstrap_setup :
      ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
      ∀ Cstar : ℝ, Cmin ≤ Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
          ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
        let T := sInf (insert (entryS0 L) exits)
        (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
        0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
        stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
        stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
        |gRate L βe| ≤ Cg * entryJ L ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L β → flowTime L β ≤ T → good β))
    (h_entry_initial_walk_comparison :
      ∃ C c radius : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < radius ∧
      let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      (∀ L : ℕ, 1 ≤ L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
        let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d θ := 1 - (Jhat θ).re
        (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
          ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
        Integrable (fun θ => ‖Jhat θ‖) volume ∧
        (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
        (∀ θ, torusFreqNorm θ ≤ radius / L →
          c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
          d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
        (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ) ∧
        (∀ β : ℝ≥0, β ≤ βe L →
          let χ := chiReal L β
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
          DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
          C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
          1 - flowG L β ≤ C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ∧
          (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) ∧
        0 < entryQJ L ∧ 0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
      Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0)) :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ m k : ℕ, ∃ Cmk > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let scale := entryQJ L * chiReal L β
      let μ := normalizedTwoPoint L β
      let Z := normalizedVolume L β
      let N4 (b : ℝ) := twoPointMoment L b.toNNReal 4 / (entryQJ L * chiReal L b) ^ 2
      let U (i : Fin 6) (n : ℕ) (b : ℝ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * normalizedTwoPoint L b.toNNReal z) /
          ((2 * n).factorial * (entryQJ L * chiReal L b) ^ n)
      let Ji (i : Fin 6) (n : ℕ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) /
          ((2 * n).factorial * scale ^ n)
      let spatial := finLift fun A : Finset (Fin 6 → ℤ) =>
        ((A.card : ℝ) ^ 2 * corrLength L β ^ (2 * m))⁻¹ *
          ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ (2 * m)
      0 < j ∧ 0 < scale ∧ 0 < zetaReal L β ∧ 0 < corrLength L β ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * μ z) ∧
      twoPointMoment L β 4 ≤ C * scale ^ 2 ∧
      DifferentiableWithinAt ℝ N4 (Set.Ici 0) β ∧
      timeDeriv L N4 β + (3 - 2 / flowG L β) * N4 β ≤ C ∧
      (∀ i : Fin 6,
        Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * μ z) ∧
        U i m β ≤ Cmk ∧
        (1 ≤ m →
          U i m 0 = 0 ∧
          (∀ n ≤ m, Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * μ z) ∧
            Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) ∧ Ji i n ≤ C ^ n) ∧
          DifferentiableWithinAt ℝ (U i m) (Set.Ici 0) β ∧
          timeDeriv L (U i m) β + ((m : ℝ) + 1 - 2 / flowG L β) * U i m β ≤
            (flowG L β)⁻¹ * ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range m,
              if h + l ≤ m then Ji i (m - h - l) * U i h β * U i l β else 0)) ∧
      (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt scale) * μ z)) ≤
        ENNReal.ofReal C ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (c * Z A))) ≤ ENNReal.ofReal C ∧
      (1 ≤ k → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmk) ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ k * spatial A)) ≤ ENNReal.ofReal Cmk := by
  obtain ⟨W,_,_,hw,_,_,walk,_⟩ := h_entry_initial_walk_comparison
  obtain ⟨εm,_,M,hem,_,_,_,setup⟩ := h_entry_coarse_bootstrap_setup
  let A := 16*(W+1)
  have ha : 2 ≤ A := by unfold A; linarith
  have ha' : 0 < A := by linarith
  obtain ⟨hC,hc,hc',hca⟩ := sizes ha
  refine ⟨min εm (1/10),200000*A^2,(100*A)⁻¹,lt_min hem (by norm_num),min_le_right _ _,
    by positivity,hc,fun m k => ?_⟩
  obtain ⟨hp,hmk,hvk,hxk⟩ := bounds ha' m k
  refine ⟨bound A m k,hp,fun ε₀ Cstar he he' _ => ?_⟩
  obtain ⟨N,hN,hsetup⟩ := setup ε₀ he (le_min_iff.mp he').1 M le_rfl
  obtain ⟨N',hsmall⟩ := eventually_atTop.1 (walk_small hw)
  refine ⟨max N N', hN.trans (le_max_left _ _), fun L hL => ?_⟩
  have hl := hN.trans (max_le_iff.mp hL).1
  have hs := hsetup L (max_le_iff.mp hL).1
  have heps := (le_min_iff.mp he').2
  -- Extract only the sitewise intensity derivative and the susceptibility data.
  have piv : Piv L := by
    refine ⟨fun b hb => (h_entry_pivotal_pointwise_inequalities L hl b hb).1,
      fun b hb => (h_entry_pivotal_pointwise_inequalities L hl b hb).2.1, ?_⟩
    intro b hb z
    have h := (h_entry_pivotal_pointwise_inequalities L hl b hb).2.2.2.2.1 z
    exact ⟨h.1, h.2.2.2.2.2.2.1.trans_eq (toK hb z).symm⟩
  intro βe te J K4 stop₁ stop₂ stop₃ good T _ _ hgood β hb ht ht'
  obtain ⟨hg,hv,_,hx⟩ := stop hl hb heps (hgood β hb ht ht').1
  -- The walk comparison and the stops give one bound on the full history.
  have hU (i : Fin 6) (n : ℕ) : U L i n β ≤ A^n := by
    refine ubound piv hl hb (D := W+1) (by linarith) rfl i (fun t htb => ?_) n
    have htc := (ENNReal.coe_le_coe.mpr htb).trans_lt hb
    rcases le_total t βe with h | h
    · have init := (walk L hl).2.2.2.2.2.1 t h
      have hg' := init.2.2.2.2.2.1.trans (hsmall L (max_le_iff.mp hL).2 t h)
      exact ⟨by linarith only [hg'], initial_second hl htc hw init.2.2.2.2.2.2.2.1
        init.2.2.2.2.2.2.2.2 i⟩
    · have st := stop hl htc heps (hgood t htc (tm htc h) ((tm hb htb).trans ht')).1
      exact ⟨st.1, (stopped_second hl htc st.2.2.1 i).trans (by linarith)⟩
  have hβ0 : 0 < β := by
    have hp' : 0 < flowTime L β := hs.2.1.trans_le ht
    by_contra! hn
    rw [nonpos_iff_eq_zero.mp hn, NNReal.coe_zero, flowTime, Auxiliary523.chiReal_zero,
      Real.log_one] at hp'
    exact lt_irrefl _ hp'
  have hp' := sp hl hb
  have hz := zero_lt_one.trans_le (one_le_zetaReal (crit hb))
  have hr : 0 < corrLength L β := Real.sqrt_pos.mpr (by linarith only [hp',hx])
  obtain ⟨h4,hd,hde⟩ := nfour piv hl hb ha hU hg
  intro j scale μ Z N4 U' Ji spatial
  refine ⟨entryJ_pos hl,hp',hz,hr,(spatial_moment_flow hl hβ0 hb 4).1,h4,hd,hde,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨sx hl hb i m,(hU i m).trans hmk,fun hm => ?_⟩
    refine ⟨uinit L i hm,fun n _ => ?_,ud piv hl hb i hm⟩
    exact ⟨sx hl hb i n, sj L i n, (jb hl hb i n).trans (one_le_pow₀ (by linarith only [hC]))⟩
  · exact (spatial_exp hl hb hc ha hca hU).trans (ENNReal.ofReal_le_ofReal hC)
  · exact (volume_exp hb hv hc hc').trans (ENNReal.ofReal_le_ofReal (by linarith only [hC]))
  · intro hk
    refine ⟨volumeMoment_lt_top hb _, ?_⟩
    have a := vol hb hv (k-1)
    rw [Nat.sub_add_cancel hk] at a
    exact a.trans hvk
  · exact (mixed hl hb hv hx ha' hU m k).trans (ENNReal.ofReal_le_ofReal hxk)

end Z6
