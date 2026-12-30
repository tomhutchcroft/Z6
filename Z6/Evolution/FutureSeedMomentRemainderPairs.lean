module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.TreeGraph
import Z6.Evolution.FutureSeedPairMassErrorAux

/-! # Pair bounds for the future seed moment remainder -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary67

abbrev Site := Fin 6 → ℤ

-- Dividing the volume by χ² leaves a uniform tree bound for each biased moment.
private noncomputable def sizeMark (L : ℕ) (b : ℝ≥0) (A : Set Site) : ℝ :=
  max 1 (((A.encard : ℝ≥0∞)).toReal / chiReal L b ^ 2)

private theorem tree_real {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) :
    (volumeMoment L b (k+1)).toReal ≤
      (Nat.doubleFactorial (2*(k+1)-3) : ℝ) * chiReal L b ^ (2*k+1) := by
  have ht := volumeMoment_le_tree L b (k := k+1) (by omega)
  rw [show 2*(k+1)-1 = 2*k+1 by omega] at ht
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (ENNReal.pow_ne_top (susceptibility_lt_top hb).ne)) ht
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, chiReal_coe] using hr

private theorem z_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {Q : ℝ} (hv : 1 ≤ flowV L b * Q ^ 2) (k : ℕ) :
    (volumeMoment L b (k+1)).toReal / (chiReal L b * zetaReal L b ^ k) ≤
      (Nat.doubleFactorial (2*(k+1)-3) : ℝ) * Q ^ (2*k) := by
  have hr : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hc := chiReal_pos hr
  have hz := zero_lt_one.trans_le (one_le_zetaReal hr)
  have hscale : chiReal L b ^ 2 ≤ zetaReal L b * Q ^ 2 := by
    unfold flowV at hv
    rwa [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc), one_mul] at hv
  apply (div_le_iff₀ (mul_pos hc (pow_pos hz _))).mpr
  calc
    _ ≤ _ := tree_real hb k
    _ = (Nat.doubleFactorial (2*(k+1)-3) : ℝ) * ((chiReal L b ^ 2)^k * chiReal L b) := by
      rw [← pow_mul, pow_succ]
    _ ≤ _ * ((zetaReal L b * Q^2)^k * chiReal L b) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

private theorem normalized_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {Q : ℝ} (hv : 1 ≤ flowV L b * Q ^ 2) (A : Set Site) :
    normalizedVolume L b A ≤ Q ^ 2 * sizeMark L b A := by
  have hr : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hc := sq_pos_of_pos (chiReal_pos hr)
  have hz := zero_lt_one.trans_le (one_le_zetaReal hr)
  unfold flowV at hv
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul] at hv
  calc
    _ ≤ Q^2 * (((A.encard : ℝ≥0∞)).toReal / chiReal L b ^ 2) := by
      unfold normalizedVolume
      rw [mul_div_assoc', div_le_div_iff₀ hz hc]
      calc
        _ ≤ ((A.encard : ℝ≥0∞)).toReal * (zetaReal L b * Q^2) :=
          mul_le_mul_of_nonneg_left hv ENNReal.toReal_nonneg
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)

private abbrev treeConst (k : ℕ) := Nat.doubleFactorial (2*(k+1)-3)

private theorem mark_moment {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) :
    volumeBiased L b (fun A => ENNReal.ofReal (sizeMark L b A ^ k)) ≤ 1 + treeConst k := by
  let χ := susceptibility L b
  have hχ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
  have hf : χ ≠ ⊤ := (susceptibility_lt_top hb).ne
  have hχr : 0 < chiReal L b := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hχeq : ENNReal.ofReal (chiReal L b) = χ := by
    rw [chiReal_coe, ENNReal.ofReal_toReal hf]
  let a := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞)
  have hm (A : Set Site) : ENNReal.ofReal (sizeMark L b A ^ k) ≤
      1 + (A.encard : ℝ≥0∞) ^ k / (χ ^ 2) ^ k := by
    unfold sizeMark
    rcases le_total (((A.encard : ℝ≥0∞)).toReal / chiReal L b ^ 2) 1 with h | h
    · simp [max_eq_left h]
    rw [max_eq_right h, div_pow, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow (sq_nonneg _), ENNReal.ofReal_pow hχr.le, hχeq]
    apply le_trans _ (le_add_left le_rfl)
    gcongr
    exact ENNReal.ofReal_toReal_le
  have htree := volumeMoment_le_tree L b (k := k+1) (by omega)
  rw [show 2*(k+1)-1 = 2*k+1 by omega] at htree
  have hcanc : χ ^ (2*k+1) / (χ^2)^k = χ := by
    rw [pow_succ, pow_mul, mul_comm, ENNReal.mul_div_cancel_right (pow_ne_zero _ (pow_ne_zero _ hχ))
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top hf))]
  have hmom : volumeMoment L b (k+1) / (χ^2)^k ≤ (treeConst k : ℝ≥0∞) * χ := by
    calc
      _ ≤ (treeConst k : ℝ≥0∞) * χ^(2*k+1) / (χ^2)^k := by gcongr
      _ = _ := by rw [mul_div_assoc, hcanc]
  have hfirst : (∫⁻ ω, a ω ∂percolationMeasure L b) = χ := by
    simpa only [volumeMoment, pow_one, a] using volumeMoment_one L b
  unfold volumeBiased
  calc
    _ ≤ (∫⁻ ω, a ω + a ω ^ (k+1) / (χ^2)^k ∂percolationMeasure L b) / χ := by
      gcongr with ω
      calc
        _ ≤ a ω * (1 + a ω ^ k / (χ^2)^k) := mul_le_mul_right (hm _) _
        _ = _ := by simp only [mul_add, mul_one, div_eq_mul_inv, pow_succ', mul_assoc]
    _ = (χ + volumeMoment L b (k+1) / (χ^2)^k) / χ := by
      simp only [lintegral_add_left measurable_encard_cluster, hfirst, div_eq_mul_inv,
        lintegral_mul_const _ (measurable_encard_cluster.pow_const (k+1)), volumeMoment, a, χ]
    _ ≤ (χ + (treeConst k : ℝ≥0∞) * χ) / χ := by gcongr
    _ = _ := by rw [← one_add_mul, ENNReal.mul_div_cancel_right hχ hf]

private noncomputable abbrev squaredMark (L : ℕ) (b : ℝ≥0) (n : ℕ) (A : Set Site) :=
  ENNReal.ofReal (sizeMark L b A ^ (2*n))

private theorem squaredMark_shift (L : ℕ) (b : ℝ≥0) (n : ℕ) (z : Site) (A : Set Site) :
    squaredMark L b n ((· + z) '' A) = squaredMark L b n A := by
  simp only [squaredMark, sizeMark, (add_left_injective z).injOn.encard_image]

private theorem weighted_mark {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hrate : ∀ A : Finset Site, A.Nonempty → attachRate L b 1 A ≤ Q) :
    volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) *
      squaredMark L b n A) ≤ ENNReal.ofReal Q * (1 + treeConst (2*n)) := by
  unfold volumeBiased
  calc
    _ ≤ (∫⁻ ω, ENNReal.ofReal Q * (((cluster ω 0).encard : ℝ≥0∞) *
          squaredMark L b n (cluster ω 0)) ∂percolationMeasure L b) / susceptibility L b := by
      simp only [div_eq_mul_inv]
      apply mul_le_mul_left
      apply lintegral_mono
      intro ω
      dsimp only
      rw [mul_left_comm]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      classical
      by_cases h : (cluster ω 0).Finite
      · simpa [finLift, h] using hrate h.toFinset ⟨0, h.mem_toFinset.mpr (mem_cluster_self ω 0)⟩
      · simpa [finLift, h] using hQ
    _ = ENNReal.ofReal Q * volumeBiased L b (squaredMark L b n) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_assoc]; rfl
    _ ≤ _ := mul_le_mul_right (mark_moment hb (2*n)) _

private theorem pair_mono (L : ℕ) (b : ℝ≥0) {f g : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ A B, f A B ≤ g A B) : Auxiliary60.pairEval L b f ≤ Auxiliary60.pairEval L b g := by
  unfold Auxiliary60.pairEval rootBracket
  gcongr with ω
  exact tsum_le_tsum fun B => mul_le_mul_right (h _ B) _

private theorem product_mark_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (N : ℝ≥0∞)
    (h₁ : Auxiliary60.pairEval L b (fun A _ => squaredMark L b n A) ≤ N)
    (h₂ : Auxiliary60.pairEval L b (fun _ B => squaredMark L b n B) ≤ N) :
    Auxiliary60.pairEval L b (Auxiliary60.pairLift (fun A B =>
      ENNReal.ofReal (sizeMark L b A ^ n) * ENNReal.ofReal (sizeMark L b B ^ n))) ≤ N := by
  have h (A : Set Site) : finLift (fun A' => ENNReal.ofReal (sizeMark L b A' ^ n) ^ 2) A ≤
      squaredMark L b n A := by
    classical
    by_cases hf : A.Finite
    · rw [← hf.coe_toFinset, finLift_coe]
      unfold squaredMark
      rw [Nat.mul_comm 2 n, pow_mul]
      exact (ENNReal.ofReal_pow (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n : 0 ≤ sizeMark L b (hf.toFinset : Set Site) ^ n) 2).ge
    · simp [finLift, hf]
  apply Auxiliary60.pair_upper L b hb
  all_goals first | exact (pair_mono L b fun A _ => h A).trans h₁
                  | exact (pair_mono L b fun _ B => h B).trans h₂

private theorem pair_scale (L : ℕ) (b : ℝ≥0) (p : ℝ) (f : Finset Site → Finset Site → ℝ≥0∞) :
    Auxiliary60.pairEval L b (Auxiliary60.pairLift fun A B => ENNReal.ofReal p * f A B) =
      ENNReal.ofReal p * Auxiliary60.pairEval L b (Auxiliary60.pairLift f) := by
  classical
  have hl (A B : Set Site) : Auxiliary60.pairLift (fun a b => ENNReal.ofReal p * f a b) A B =
      ENNReal.ofReal p * Auxiliary60.pairLift f A B := by
    by_cases ha : A.Finite <;> by_cases hb : B.Finite <;> simp [Auxiliary60.pairLift, finLift, ha, hb]
  unfold Auxiliary60.pairEval rootBracket
  simp only [hl, mul_left_comm _ (ENNReal.ofReal p), ENNReal.tsum_mul_left, mul_div_assoc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem rem_le {n k : ℕ} (hk : k ≤ n) {C H d G Q Z Y : ℝ}
    (hC : 0 ≤ C) (hCH : C ≤ H) (hd : 0 ≤ d) (hG : 0 < G)
    (hiG : G⁻¹ ≤ Q) (hQ : 1 ≤ Q) (hY : 1 ≤ Y) (hZ : 0 ≤ Z) (hZY : Z ≤ Q^2 * Y) :
    C * d ^ (10*(n+1)) / G ^ (2*k+2) * (1 + Z ^ k) ≤
      2*H * d^(10*(n+1)) * Q^(4*n+2) * Y^n := by
  have hH0 := hC.trans hCH
  have hq := zero_le_one.trans hQ
  have hy := zero_le_one.trans hY
  have hone : 1 ≤ Q^(2*k) * Y^n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ) (one_le_pow₀ hY)
  have hz : Z^k ≤ Q^(2*k) * Y^n := calc
    _ ≤ (Q^2 * Y)^k := pow_le_pow_left₀ hZ hZY k
    _ ≤ _ := by rw [mul_pow, ← pow_mul]; gcongr
  have hsum : 1 + Z^k ≤ 2 * (Q^(2*k)*Y^n) := by linarith
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ H * d^(10*(n+1)) * Q^(2*k+2) * (2 * (Q^(2*k) * Y^n)) := by
      exact mul_le_mul (by gcongr) hsum (by positivity) (by positivity)
    _ = 2*H * d^(10*(n+1)) * Q^((2*k+2)+(2*k)) * Y^n := by rw [pow_add]; ring
    _ ≤ _ := by
      have he : (2*k+2)+(2*k) ≤ 4*n+2 := by omega
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ he) (by positivity)) (by positivity)

private theorem seed_le {n k : ℕ} (hk : k ≤ n) {C H d G Q Z Y z : ℝ}
    (hH : 1 ≤ H) (hC : 0 ≤ C) (hCH : C ≤ H) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hG : 0 < G) (hiG : G⁻¹ ≤ Q) (hQ : 1 ≤ Q) (hY : 1 ≤ Y)
    (hZ : 0 ≤ Z) (hZY : Z ≤ Q^2 * Y) (hz : 0 ≤ z) (hzt : z ≤ H * Q^(2*k)) :
    C/G * z + C * d^(10*(n+1)) / G^(2*k+2) * (1+Z^k) ≤
      3*H^2 * Q^(4*n+2) * Y^n := by
  have hH0 := zero_le_one.trans hH
  have hQ0 := zero_le_one.trans hQ
  have hY0 := zero_le_one.trans hY
  have hr := rem_le hk hC hCH hd hG hiG hQ hY hZ hZY
  have hlead : C/G*z ≤ H^2 * Q^(4*n+2) * Y^n := calc
    _ ≤ H * Q * (H * Q^(2*k)) := by rw [div_eq_mul_inv]; gcongr
    _ = H^2 * Q^(2*k+1) * 1 := by rw [pow_succ]; ring
    _ ≤ _ := by gcongr <;> first | omega | exact one_le_pow₀ hY
  have hr' : 2*H * d^(10*(n+1)) * Q^(4*n+2) * Y^n ≤ 2*H^2 * Q^(4*n+2) * Y^n := by
    have hd' := pow_le_one₀ hd hd1 (n := 10*(n+1))
    have hH' : H ≤ H^2 := by nlinarith [mul_nonneg hH0 (sub_nonneg.mpr hH)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc _ ≤ 2*H * 1 := mul_le_mul_of_nonneg_left hd' (by positivity)
         _ ≤ _ := by linarith
  linarith [hr.trans hr']

private theorem pair_dom {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {p N : ℝ} (hp : 0 ≤ p) (D : Finset Site → ℝ≥0∞)
    (hD : Auxiliary60.pairEval L b (Auxiliary60.pairLift fun A B => D A * D B) ≤ ENNReal.ofReal N)
    (f : Finset Site → Finset Site → ℝ≥0∞)
    (hf : ∀ A B, A.Nonempty → B.Nonempty → f A B ≤ ENNReal.ofReal p * (D A * D B)) :
    Auxiliary60.pairEval L b (Auxiliary60.pairLift f) ≤ ENNReal.ofReal (p*N) := by
  have h := Auxiliary60.pair_gap L b hb (fun A B => ENNReal.ofReal p * (D A * D B)) f
    (fun A B ha hb' _ => hf A B ha hb')
  refine (le_add_left le_rfl).trans (h.trans ?_)
  rw [pair_scale, ENNReal.ofReal_mul hp]
  exact mul_le_mul_right hD _

private theorem large_entry (t : ℝ) : ∃ m : ℕ, ∀ L ≥ m, t ≤ entryS0 L / 2 := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_log_rangeCount (|t|+2))
  refine ⟨m, fun L hL => ?_⟩
  have h := hm L hL
  rw [entryS0_eq]
  nlinarith [sq_nonneg (Real.log (rangeCount L)-1), le_abs_self t]

private theorem intensity_le {L : ℕ} {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hs : 0 < flowTime L s) (hst : flowTime L s < flowTime L t) : s ≤ t := by
  by_contra! hn
  have hf : susceptibility L s ≠ ⊤ := by
    intro h
    simp [flowTime_coe, h] at hs
  have hc := ENNReal.toReal_mono hf (susceptibility_mono L hn.le)
  have hr := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (t : ℝ) < _)
  rw [chiReal_coe] at hr
  rw [flowTime_coe, flowTime_coe] at hst
  exact hst.not_ge (Real.log_le_log hr hc)

private theorem reciprocal_scales {x d V G : ℝ} (hx : 1/2 ≤ x) (hd : 0 < d)
    (hG : 0 < G) {J : ℝ} (hJG : 2*d ≤ J*G) (hV : x^2 * G^2 ≤ V) :
    G⁻¹ ≤ J/d ∧ 1 ≤ V*(J/d)^2 := by
  have h2 : 2 ≤ G * (J/d) := by rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm G]; exact hJG
  refine ⟨(inv_le_iff_one_le_mul₀ hG).mpr (by linarith), ?_⟩
  calc
    1 ≤ (x * (G*(J/d)))^2 := by
      have h := mul_le_mul hx h2 (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ x)
      nlinarith [sq_nonneg (x * (G*(J/d)) - 1)]
    _ = x^2*G^2*(J/d)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hV (sq_nonneg _)

private theorem absorb {d J H F : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hF : 0 ≤ F) (hJ : 0 ≤ J) (n : ℕ) :
    d^(10*(n+1)) * (3*H^2*(J/d)^(4*n+2))^2 * ((J/d)*F) ≤
      ((3*H^2)^2 * J^(8*n+5) * F) * d := by
  have he : 8*n+5 + (2*n+4) + 1 = 10*(n+1) := by omega
  have he' : (4*n+2)*2+1 = 8*n+5 := by omega
  calc
    _ = (3*H^2)^2 * (d^(10*(n+1)) * (J/d)^(8*n+5)) * F := by
      rw [← he', pow_succ, pow_mul]; ring
    _ = (3*H^2)^2 * J^(8*n+5) * F * d * d^(2*n+4) := by
      rw [← he, pow_succ, pow_add, div_pow]
      field_simp
      rw [pow_add d (8*n+5) (2*n+4)]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd1)

end Auxiliary67

open Auxiliary67

/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. The bound with one other mark uses the other endpoint of the pair.
Cs is fixed as in the preceding seed bound. -/
theorem future_seed_moment_remainder_pairs_of_inputs
    (h_future_seed_volume_moment_bound : ∀ (n i : ℕ) (_hi : i < n)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let z := fun (b : ℝ≥0) k =>
              (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
            let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
            let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
              ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
            let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
              susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
                ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
            ∀ A : Finset Site, A.Nonempty →
              let G := flowG L βs
              let Z := normalizedVolume L βs (A : Set Site)
              U βs βt i A ≤ ENNReal.ofReal (C / G * z βt (i + 1) +
                C * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) * (1 + Z ^ i)))
    (h_first_second_attach_rate_bounds : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        attachRate L β 1 A ≤ (flowG L β)⁻¹ ∧
        0 ≤ attachRate L β 2 A ∧ attachRate L β 2 A ≤ (flowG L β)⁻¹)
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
        (∀ k : ℕ, 1 ≤ k →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
          HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
            ((rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
            (Set.Ici 0) β) ∧
        volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f A) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f B) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        vRate L β = 3 * vbCov L β (attachRate L β 1)
          (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (n : ℕ) (Cs : ℕ → ℝ) (hCs : ∀ i, i < n → 0 < Cs i)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let Efin := fun b (f : Finset Site → Finset Site → ℝ≥0∞) =>
          E b (fun A B => finLift (fun A' => finLift (f A') B) A)
        let G := flowG L βs
        let R := fun i (A : Finset Site) => ENNReal.ofReal
          (Cs i * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) *
            (1 + normalizedVolume L βs (A : Set Site) ^ i))
        ∀ i : ℕ, i < n →
          Efin βs (fun A _ => R i A) ≤ ENNReal.ofReal (C * d) ∧
          Efin βs (fun _ B => R i B) ≤ ENNReal.ofReal (C * d) ∧
          ∀ j : ℕ, j < n →
            Efin βs (fun A B => R i A * U βs βt j B) ≤ ENNReal.ofReal (C * d) ∧
            Efin βs (fun A B => U βs βt j A * R i B) ≤ ENNReal.ofReal (C * d) := by
  classical
  choose C hC m hseed using fun j : Fin n =>
    h_future_seed_volume_moment_bound n j j.isLt δ M c₀ K K' hc₀ hc₀1
  let H : ℝ := 1 + ∑ j : Fin n, (|Cs j| + |C j| + treeConst j)
  have hsum (j : Fin n) : 0 ≤ |Cs j| + |C j| + (treeConst j : ℝ) := by positivity
  have hH : 1 ≤ H := by unfold H; linarith only [Finset.sum_nonneg (s := Finset.univ) fun j _ => hsum j]
  have hBds (j : Fin n) : Cs j ≤ H ∧ C j ≤ H ∧ (treeConst j : ℝ) ≤ H := by
    have hu := Finset.single_le_sum (s := Finset.univ) (fun j _ => hsum j) (Finset.mem_univ j)
    unfold H
    have hnat : 0 ≤ (treeConst j : ℝ) := by positivity
    constructor <;> [skip; constructor] <;> linarith only [hu, hnat, le_abs_self (Cs j), le_abs_self (C j),
      abs_nonneg (Cs j), abs_nonneg (C j)]
  let W := 10 * ((n : ℝ) + 1)
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨c, hc, Ct, hCt, _, _, _, _, m₀, hwindow⟩ :=
    h_stopped_scale_window W 1 hW.le zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨m₁, hlarge⟩ := large_entry (Ct+1)
  let J := max 4 (2 / c)
  have hJ : 4 ≤ J := le_max_left _ _
  have hJc : 2 ≤ J*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  let F : ℝ := 1 + treeConst (2*n)
  have hF : 0 < F := by dsimp [F]; positivity
  have hJ0 : 0 < J := by linarith only [hJ]
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  refine ⟨(3*H^2)^2 * J^(8*n+5) * F, by positivity,
    max (max 1 m₀) (max m₁ (Finset.univ.sup m)), ?_⟩
  intro L hL T Hst t ht het hT d h st s hs S law later U E Ef G R i hi
  obtain ⟨⟨hL1, hL0⟩, hL' , hm⟩ := (max_le_iff.mp hL).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨_, hpost, hall⟩ := hwindow L hL0 T Hst
  have he := hlarge L hL'
  have het' : entryS0 L / 2 ≤ flowTime L t := by linarith only [he, hCt, het]
  obtain ⟨ht0, _, htime, hGt, hVt, _⟩ := hall t ht het' hT
  have hd : 0 < d := flowLambda_pos hL1 (by linarith only [ht0]) (by rwa [ENNReal.ofReal_coe_nnreal])
  have hd1 : d < 1 := by
    have htd := (le_div_iff₀ hd).mp htime
    by_contra! hd'
    have htpos : 0 ≤ flowTime L t := by linarith only [he, hCt, het]
    have hle := mul_le_mul_of_nonneg_left hd' htpos
    rw [mul_one] at hle
    linarith only [he, het, hCt, htd, hle]
  obtain ⟨_, _, hmono, _, w, _, hw, hwt⟩ := hpost t ht het hT
  have hsw : flowTime L s = flowTime L w := hs.trans hwt.symm
  have hes : entryS0 L / 2 ≤ flowTime L s := hsw ▸ hw
  have hst : flowTime L s < flowTime L t := by
    rw [hs]
    exact sub_lt_self _ (mul_pos hW (Real.log_pos ((one_lt_div hd).mpr hd1)))
  have hsle := intensity_le ht (by linarith only [he, hCt, hes] : 0 < flowTime L s) hst
  have hsc : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hsle).trans_lt ht
  obtain ⟨hs0, _, _, _, hVs, _⟩ := hall s hsc hes (hst.le.trans hT)
  have hdg : c*d ≤ flowG L t := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hGt
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1.le (by norm_num : (0.287 : ℝ) ≤ 1)
  have hgt : 0 < flowG L t := (mul_pos hc hd).trans_le hdg
  have hGt' : 2*d ≤ J*flowG L t := by
    linarith only [mul_le_mul_of_nonneg_left hdg hJ0.le,
      mul_le_mul_of_nonneg_right hJc hd.le]
  have hGs' : 2*d ≤ J*G := by
    by_cases hh : entryS0 L ≤ flowTime L s
    · exact hGt'.trans (mul_le_mul_of_nonneg_left (hmono s hsle hh).1 hJ0.le)
    · have hhalf := (Hst.2 s hsc hes (le_of_not_ge hh)).1
      change 2*d ≤ J*flowG L s
      linarith only [hJ, hd1, mul_le_mul_of_nonneg_left hhalf hJ0.le]
  have hg : 0 < G := pos_of_mul_pos_right ((by positivity : 0 < 2*d).trans_le hGs') hJ0.le
  -- The stopped window controls both inverse flow factors by the same scale.
  let Q := J/d
  have hQ : 1 ≤ Q := (le_div_iff₀ hd).mpr (by linarith only [hd1,hJ])
  have ⟨hGi, hvs⟩ := reciprocal_scales hs0 hd hg hGs' hVs
  have hvt := (reciprocal_scales ht0 hd hgt hGt' hVt).2
  let B := 3*H^2*Q^(4*n+2)
  let a := d^(10*(n+1))
  let D := fun A : Finset Site => ENNReal.ofReal (sizeMark L s A ^ n)
  have hQ0 := zero_lt_one.trans_le hQ
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hQ)
    linarith only [one_le_pow₀ (n := 2) hH]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hD1 (A : Finset Site) : 1 ≤ sizeMark L s A ^ n := one_le_pow₀ (le_max_left _ _)
  have hz0 (A : Set Site) : 0 ≤ normalizedVolume L s A := div_nonneg ENNReal.toReal_nonneg
    (zero_le_one.trans (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal])))
  have hR (A : Finset Site) : R i A ≤ ENNReal.ofReal (a*B) * D A := by
    rw [← ENNReal.ofReal_mul (mul_nonneg ha (zero_le_one.trans hB))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ _ := rem_le hi.le (hCs i hi).le (hBds ⟨i,hi⟩).1 hd.le hg hGi hQ (le_max_left _ _) (hz0 _) (normalized_le hsc hvs A)
      _ ≤ _ := by
        change 2*H*a*Q^(4*n+2)*sizeMark L s A^n ≤ (a*(3*H^2*Q^(4*n+2))) * sizeMark L s A^n
        have hh : 2*H ≤ 3*H^2 := by linarith only [hH, mul_nonneg hH0.le (sub_nonneg.mpr hH)]
        calc _ = (a * (2*H * Q^(4*n+2))) * sizeMark L s A ^ n := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
               (mul_le_mul_of_nonneg_right hh (pow_nonneg hQ0.le _)) ha) (zero_le_one.trans (hD1 A))
  have hU (j : Fin n) (A : Finset Site) (hne : A.Nonempty) :
      U s t j A ≤ ENNReal.ofReal B * D A := by
    have hmj := (Finset.le_sup (f := m) (Finset.mem_univ j)).trans hm
    have hu := hseed j L hmj T Hst t ht het hT s hs A hne
    apply hu.trans
    change _ ≤ ENNReal.ofReal B * ENNReal.ofReal (sizeMark L s A ^ n)
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hB)]
    apply ENNReal.ofReal_le_ofReal
    have hz := z_bound ht hvt (j : ℕ)
    apply seed_le j.isLt.le hH (hC j).le (hBds j).2.1 hd.le hd1.le hg hGi hQ
      (le_max_left _ _) (hz0 _) (normalized_le hsc hvs A)
    · apply div_nonneg ENNReal.toReal_nonneg
      exact mul_nonneg (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])).le
        (pow_nonneg (zero_le_one.trans (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))) _)
    · exact hz.trans (mul_le_mul_of_nonneg_right (hBds j).2.2 (by positivity))
  have hwm := weighted_mark hsc n hQ0.le (fun A hA =>
    ((h_first_second_attach_rate_bounds L hL1 s hsc A hA).1).trans hGi)
  have hF' : ENNReal.ofReal F = 1 + treeConst (2*n) := by simp [F, ENNReal.ofReal_add]
  have hNF : ENNReal.ofReal (Q*F) = ENNReal.ofReal Q * (1 + treeConst (2*n)) := by
    rw [ENNReal.ofReal_mul hQ0.le, hF']
  obtain ⟨_, _, hleft, hright, _⟩ := h_moment_generator L hL1 s hsc
  have hden : ENNReal.ofReal (flowG L s * chiReal L s ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hg (sq_pos_of_pos (chiReal_pos
      (by rwa [ENNReal.ofReal_coe_nnreal]))))).ne'
  -- The two pair marginals control the product of the endpoint marks.
  have hpair : Auxiliary60.pairEval L s (Auxiliary60.pairLift fun A B => D A * D B) ≤ ENNReal.ofReal (Q*F) := by
    apply product_mark_bound hsc
    · unfold Auxiliary60.pairEval
      rw [hleft, mul_comm (ENNReal.ofReal _), ENNReal.mul_div_cancel_right hden ENNReal.ofReal_ne_top, hNF]
      exact hwm
    · unfold Auxiliary60.pairEval
      rw [hright _ (squaredMark_shift L s n), mul_comm (ENNReal.ofReal _),
        ENNReal.mul_div_cancel_right hden ENNReal.ofReal_ne_top, hNF]
      exact hwm
  have hdom (f : Finset Site → Finset Site → ℝ≥0∞)
      (hf : ∀ A B', A.Nonempty → B'.Nonempty →
        f A B' ≤ ENNReal.ofReal (a*B^2) * (D A * D B')) :
      Ef s f ≤ ENNReal.ofReal ((3*H^2)^2 * J^(8*n+5) * F * d) :=
    (pair_dom hsc (mul_nonneg ha (sq_nonneg B)) D hpair f hf).trans
      (ENNReal.ofReal_le_ofReal (absorb hd hd1.le hF.le hJ0.le n))
  have hcoeff : ENNReal.ofReal (a*B^2) = ENNReal.ofReal (a*B) * ENNReal.ofReal B := by
    rw [pow_two, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ha (zero_le_one.trans hB))]
  have hone (A : Finset Site) : 1 ≤ ENNReal.ofReal B * D A := by
    change _ ≤ ENNReal.ofReal B * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hB), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hB (hD1 A))
  have hprod {x y : ℝ≥0∞} {A B' : Finset Site} (hx : x ≤ ENNReal.ofReal (a*B) * D A)
      (hy : y ≤ ENNReal.ofReal B * D B') : x*y ≤ ENNReal.ofReal (a*B^2) * (D A * D B') := by
    rw [hcoeff, mul_mul_mul_comm]
    exact mul_le_mul' hx hy
  refine ⟨hdom _ (fun A B' _ _ => ?_), hdom _ (fun A B' _ _ => ?_), ?_⟩
  · simpa only [mul_one] using hprod (hR A) (hone B')
  · simpa only [mul_one, mul_comm (D B') (D A)] using hprod (hR B') (hone A)
  intro j hj
  constructor
  · exact hdom _ fun A B' _ hb => hprod (hR A) (hU ⟨j,hj⟩ B' hb)
  · apply hdom
    intro A B' ha' _
    simpa only [mul_comm (R i B') _, mul_comm (D B') (D A)] using hprod (hR B') (hU ⟨j,hj⟩ A ha')

end Z6
