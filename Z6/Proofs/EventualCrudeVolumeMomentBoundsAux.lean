module

public import Mathlib
public import Z6.Evolution.FutureVolumePairMomentUpper
public import Z6.Evolution.StoppedPairVolumeMomentBoundsAux
public import Z6.Evolution.StoppedCrudeVolumeMomentInductionAux
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.FutureWiredSeedTupleDomination
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.MomentGenerator
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraph

/-!
# Seed and pair estimates at fixed range

The pair comparison and tree estimates apply to the window above entry.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Asymptotics
open scoped NNReal ENNReal ComplexConjugate Topology
namespace Z6.Auxiliary1347
abbrev Site := Fin 6 → ℤ
open Auxiliary60
private theorem seed_pair_factor {L : ℕ} {b βt : ℝ≥0}
    (hbt : b ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L) (i j : ℕ)
    (A B : Finset Site) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) :
      ENNReal.ofReal ((chiReal L βt / chiReal L b)^2) * (Auxiliary59.pairScore A B *
          Auxiliary60.pairLift (fun A B => Auxiliary73.seedU L b βt i A * Auxiliary73.seedU L b βt j B) A B) =
        ENNReal.ofReal (1 / zetaReal L βt ^ (i+j)) * ((∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) ^ (i+1) ∂Auxiliary52.seedLaw L b βt) *
          (∫⁻ q, Auxiliary52.mass (Auxiliary52.later B q) ^ (j+1) ∂Auxiliary52.seedLaw L b βt)) := by
  have hbcrit := (ENNReal.coe_le_coe.mpr hbt).trans_lt hβt
  let R := ENNReal.ofReal ((chiReal L βt / chiReal L b)^2)
  let Z := ENNReal.ofReal (1 / zetaReal L βt ^ (i+j))
  have hne : (A : Set Site) ≠ B := fun h =>
    (Finset.disjoint_left.mp hAB) hA.choose_spec (Finset.coe_inj.mp h ▸ hA.choose_spec)
  simp only [Auxiliary59.pairScore, hne, ite_false,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  simp only [finLift_coe]
  rw [show (A.card : ℝ≥0∞) * B.card * (Auxiliary73.seedU L b βt i A * Auxiliary73.seedU L b βt j B) =
    (A.card * Auxiliary73.seedU L b βt i A) * (B.card * Auxiliary73.seedU L b βt j B) by ac_rfl]
  rw [Auxiliary64.seed_mark_card_factor hbt hβt i hA,
    Auxiliary64.seed_mark_card_factor hbt hβt j hB]
  have hχb := chiReal_pos (by simpa using hbcrit : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hχt := chiReal_pos (by simpa using hβt : ENNReal.ofReal (βt : ℝ) < criticalIntensity L)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβt : ENNReal.ofReal (βt : ℝ) < criticalIntensity L))
  let X := ∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) ^ (i+1) ∂Auxiliary52.seedLaw L b βt
  let Y := ∫⁻ q, Auxiliary52.mass (Auxiliary52.later B q) ^ (j+1) ∂Auxiliary52.seedLaw L b βt
  change R * ((ENNReal.ofReal (chiReal L b / (chiReal L βt * zetaReal L βt ^ i)) * X) *
    (ENNReal.ofReal (chiReal L b / (chiReal L βt * zetaReal L βt ^ j)) * Y)) = Z * (X * Y)
  calc
    _ = (R * ENNReal.ofReal (chiReal L b / (chiReal L βt * zetaReal L βt ^ i)) *
        ENNReal.ofReal (chiReal L b / (chiReal L βt * zetaReal L βt ^ j))) * (X * Y) := by ac_rfl
    _ = _ := by rw [Auxiliary64.mark_coefficient _ _ _ hχb hχt hζ i j]

private theorem normalized_score_le {L : ℕ} {βt : ℝ≥0} (hζ : 0 < zetaReal L βt)
    (i j : ℕ) (A B : Set Site) (he : A ≠ B) :
    Auxiliary59.pairScore A B *
      (ENNReal.ofReal (normalizedVolume L βt A) ^ i * ENNReal.ofReal (normalizedVolume L βt B) ^ j) ≤
      ENNReal.ofReal (1 / zetaReal L βt ^ (i+j)) *
        (Auxiliary52.mass A ^ (i+1) * Auxiliary52.mass B ^ (j+1)) := by
  classical
  let Z := ENNReal.ofReal (1 / zetaReal L βt ^ (i+j))
  let c := ENNReal.ofReal (zetaReal L βt)⁻¹
  have hv (C : Set Site) : ENNReal.ofReal (normalizedVolume L βt C) ≤ Auxiliary52.mass C * c := by
    rw [normalizedVolume, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact mul_le_mul_left ENNReal.ofReal_toReal_le _
  have hc : c ^ (i + j) = Z := by
    simp only [c, Z, one_div, ← ENNReal.ofReal_pow (inv_nonneg.mpr hζ.le), inv_pow]
  rw [Auxiliary59.pairScore, ite_eq_right he]
  change _ ≤ Z * _
  apply (mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (hv _) i)
    (pow_le_pow_left' (hv _) j)) _).trans_eq
  rw [← hc, pow_add, mul_pow, mul_pow, pow_succ, pow_succ]
  dsimp only [Auxiliary52.mass]
  ac_rfl

private theorem wired_score_le {L : ℕ} {b t : ℝ≥0} (hζ : 0 < zetaReal L t)
    (i j : ℕ) (A B : Finset Site) :
    (∫⁻ q, Auxiliary59.pairScore (Auxiliary2967.joined A B q) (Auxiliary2967.joined B A q) *
      (ENNReal.ofReal (normalizedVolume L t (Auxiliary2967.joined A B q)) ^ i *
       ENNReal.ofReal (normalizedVolume L t (Auxiliary2967.joined B A q)) ^ j) ∂Auxiliary52.seedLaw L b t) ≤
    ENNReal.ofReal (1 / zetaReal L t ^ (i+j)) *
      ∫⁻ q in {q | Auxiliary2967.joined A B q ≠ Auxiliary2967.joined B A q},
        Auxiliary52.mass (Auxiliary2967.joined A B q) ^ (i+1) * Auxiliary52.mass (Auxiliary2967.joined B A q) ^ (j+1)
          ∂Auxiliary52.seedLaw L b t := by
  classical
  let Z := ENNReal.ofReal (1 / zetaReal L t ^ (i+j))
  change _ ≤ Z * _
  have hmD : MeasurableSet {q | Auxiliary2967.joined A B q ≠ Auxiliary2967.joined B A q} := Auxiliary59.measurable_distinct A B
  rw [← lintegral_indicator hmD, ← lintegral_const_mul' Z _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => ?_
  by_cases he : Auxiliary2967.joined A B q = Auxiliary2967.joined B A q
  · simp [Auxiliary59.pairScore, he, Set.indicator]
  rw [Set.indicator_of_mem (show q ∈ {q | Auxiliary2967.joined A B q ≠ Auxiliary2967.joined B A q} from he)]
  exact normalized_score_le hζ i j _ _ he

/-- Summing weighted contacts and dividing by the terminal pair normalization leaves the ratio of flowG values. -/
private theorem pair_eval_le_of_contacts {L : ℕ} {b βt : ℝ≥0}
    (hbcrit : (b : ℝ≥0∞) < criticalIntensity L) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (hGb : 0 < flowG L b) (hGt : 0 < flowG L βt)
    (f g : Set Site → Set Site → ℝ≥0∞)
    (hf : Measurable (fun p : Set Site × Set Site => f p.1 p.2))
    (hg : ∀ x y, Measurable fun ω => g (cluster ω x) (cluster ω y))
    (hfInv : ∀ z A B, f ((· + z) '' A) ((· + z) '' B) = f A B)
    (hgInv : ∀ z A B, g ((· + z) '' A) ((· + z) '' B) = g A B)
    (hedge : ∀ y : Site,
      (∫⁻ ω, Auxiliary59.pairScore (cluster ω 0) (cluster ω y) *
        f (cluster ω 0) (cluster ω y) ∂percolationMeasure L βt) ≤
      ENNReal.ofReal ((chiReal L βt / chiReal L b)^2) *
        ∫⁻ ω, Auxiliary59.pairScore (cluster ω 0) (cluster ω y) *
          g (cluster ω 0) (cluster ω y) ∂percolationMeasure L b) :
    Auxiliary60.pairEval L βt f ≤ ENNReal.ofReal (flowG L b / flowG L βt) * Auxiliary60.pairEval L b g := by
  have hχb := chiReal_pos (by simpa using hbcrit : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hχt := chiReal_pos (by simpa using hβt : ENNReal.ofReal (βt : ℝ) < criticalIntensity L)
  rw [Auxiliary2967.contact_sum hβt f (fun x y =>
    hf.comp ((Bridge.measurable_cluster x).prodMk (Bridge.measurable_cluster y)))
    hfInv, Auxiliary2967.contact_sum hbcrit g hg hgInv]
  let R := ENNReal.ofReal ((chiReal L βt / chiReal L b)^2)
  have hnum : (∑' y : Site, Auxiliary2965.rate L 0 y * _) ≤ ∑' y : Site, Auxiliary2965.rate L 0 y * (R * _) :=
    tsum_le_tsum fun y => mul_le_mul_right (hedge y) (Auxiliary2965.rate L 0 y)
  simp_rw [mul_left_comm (Auxiliary2965.rate L 0 _) R] at hnum
  rw [ENNReal.tsum_mul_left] at hnum
  apply (ENNReal.div_le_div_right hnum _).trans_eq
  simp only [div_eq_mul_inv]
  rw [show ∀ n a : ℝ≥0∞, R * n * a = (R * a) * n from fun _ _ => by ac_rfl]
  rw [mul_left_comm _ _ (_ : ℝ≥0∞)⁻¹, mul_comm _ (∑' _ : Site, _)]
  congr 1
  change ENNReal.ofReal ((chiReal L βt / chiReal L b)^2) /
      ENNReal.ofReal (flowG L βt * chiReal L βt ^ 2) =
    ENNReal.ofReal (flowG L b / flowG L βt) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
  rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

private theorem pair_mark_transport {L : ℕ} {b βt : ℝ≥0}
    (hbt : b ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (hGb : 0 < flowG L b) (hGt : 0 < flowG L βt) (i j : ℕ)
    (hraw : ∀ A B : Finset Site, A.Nonempty → B.Nonempty → Disjoint A B →
      (∫⁻ q in {q | Auxiliary2967.joined A B q ≠ Auxiliary2967.joined B A q},
        Auxiliary52.mass (Auxiliary2967.joined A B q) ^ (i + 1) * Auxiliary52.mass (Auxiliary2967.joined B A q) ^ (j + 1)
          ∂Auxiliary52.seedLaw L b βt) ≤
        (∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) ^ (i+1) ∂Auxiliary52.seedLaw L b βt) *
          (∫⁻ q, Auxiliary52.mass (Auxiliary52.later B q) ^ (j+1) ∂Auxiliary52.seedLaw L b βt)) :
    Auxiliary60.pairEval L βt (fun A B => ENNReal.ofReal (normalizedVolume L βt A) ^ i *
        ENNReal.ofReal (normalizedVolume L βt B) ^ j) ≤ ENNReal.ofReal (flowG L b / flowG L βt) *
      Auxiliary60.pairEval L b (Auxiliary60.pairLift (fun A B => Auxiliary73.seedU L b βt i A * Auxiliary73.seedU L b βt j B)) := by
  classical
  have hbcrit := (ENNReal.coe_le_coe.mpr hbt).trans_lt hβt
  let R : ℝ≥0∞ := ENNReal.ofReal ((chiReal L βt / chiReal L b) ^ 2)
  let Z : ℝ≥0∞ := ENNReal.ofReal (1 / zetaReal L βt ^ (i + j))
  let g := Auxiliary60.pairLift (fun A B => Auxiliary73.seedU L b βt i A * Auxiliary73.seedU L b βt j B)
  let f : Set Site → Set Site → ℝ≥0∞ := fun A B =>
    ENNReal.ofReal (normalizedVolume L βt A) ^ i *
      ENNReal.ofReal (normalizedVolume L βt B) ^ j
  have hζ := zero_lt_one.trans_le (one_le_zetaReal
    (by simpa using hβt : ENNReal.ofReal (βt : ℝ) < criticalIntensity L))
  have hf : Measurable (fun p : Set Site × Set Site => f p.1 p.2) :=
    Auxiliary64.measurable_normalized_pair L βt i j
  have hg (x y : Site) : Measurable fun ω => g (cluster ω x) (cluster ω y) :=
    Auxiliary64.measurable_pair_lift_mul (Auxiliary73.seedU L b βt i) (Auxiliary73.seedU L b βt j) x y
  have hgInv (z : Site) (A B : Set Site) : g ((· + z) '' A) ((· + z) '' B) = g A B := by
    simp only [g, Auxiliary64.pair_lift_mul, Auxiliary60.lift_shift _ (Auxiliary73.seedU_shift L b βt i), Auxiliary60.lift_shift _ (Auxiliary73.seedU_shift L b βt j)]
  have hedge (y : Site) :
      (∫⁻ ω, Auxiliary59.pairScore (cluster ω 0) (cluster ω y) *
        f (cluster ω 0) (cluster ω y) ∂percolationMeasure L βt) ≤
      R * ∫⁻ ω, Auxiliary59.pairScore (cluster ω 0) (cluster ω y) *
        g (cluster ω 0) (cluster ω y) ∂percolationMeasure L b := by
    rw [← lintegral_const_mul' R _ ENNReal.ofReal_ne_top]
    have hscore := Auxiliary59.measurable_pairScore.comp
      ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster y))
    apply Auxiliary2967.vertex_comparison hbt hβt 0 y
      (fun A B => Auxiliary59.pairScore A B * f A B) (fun A B => R * (Auxiliary59.pairScore A B * g A B))
      (Auxiliary59.measurable_pairScore.mul hf) ((hscore.mul (hg 0 y)).const_mul R)
      (by simp [Auxiliary59.pairScore])
    intro A B hA hB hd
    exact ((wired_score_le (b := b) hζ i j A B).trans
      (mul_le_mul_right (hraw A B hA hB hd) Z)).trans_eq (seed_pair_factor hbt hβt i j A B hA hB hd).symm
  exact pair_eval_le_of_contacts hbcrit hβt hGb hGt f g hf hg
    (Auxiliary64.normalized_pair_shift L βt i j) hgInv hedge

theorem pair_comparison {L : ℕ} (hL : 1 ≤ L) {b βt : ℝ≥0}
    (hbt : b ≤ βt) (hβt : Auxiliary71.Sub L βt) (i j : ℕ) :
    Auxiliary71.moment L βt i j ≤ ENNReal.ofReal (flowG L b / flowG L βt) *
      pairEval L b (pairLift (fun A B => Auxiliary73.seedU L b βt i A * Auxiliary73.seedU L b βt j B)) := by
  have hbcrit := (ENNReal.coe_le_coe.mpr hbt).trans_lt hβt
  have htuple := future_wired_seed_tuple_domination hL hbt hβt
  have hraw (A B : Finset Site) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : Disjoint A B) (k l : ℕ) :
      (∫⁻ q in {q | Auxiliary2967.joined A B q ≠ Auxiliary2967.joined B A q},
        Auxiliary52.mass (Auxiliary2967.joined A B q) ^ k *
          Auxiliary52.mass (Auxiliary2967.joined B A q) ^ l ∂Auxiliary52.seedLaw L b βt) ≤
        (∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) ^ k ∂Auxiliary52.seedLaw L b βt) *
          (∫⁻ q, Auxiliary52.mass (Auxiliary52.later B q) ^ l ∂Auxiliary52.seedLaw L b βt) := by
    let scale := susceptibility L b ^ 2 /
      (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
    have hscale0 : scale ≠ 0 := by
      dsimp [scale]
      refine ENNReal.div_ne_zero.2 ⟨pow_ne_zero _
        (zero_lt_one.trans_le (one_le_susceptibility L b)).ne', ?_⟩
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (susceptibility_lt_top hβt).ne) (by simp)) (by simp)
    have hscaletop : scale ≠ ⊤ := by
      dsimp [scale]
      apply (ENNReal.div_lt_top (ENNReal.pow_ne_top (susceptibility_lt_top hbcrit).ne) ?_).ne
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _
        (zero_lt_one.trans_le (one_le_susceptibility L βt)).ne')
        (by exact_mod_cast hA.card_pos.ne')) (by exact_mod_cast hB.card_pos.ne')
    apply Auxiliary2967.independent_card_powers (Auxiliary52.seedLaw L b βt) _
      (Auxiliary2967.joined A B) (Auxiliary2967.joined B A) (Auxiliary52.later A) (Auxiliary52.later B)
      (Auxiliary59.measurable_merged A B) (Auxiliary59.measurable_merged B A)
      (Auxiliary64.measurable_single A) (Auxiliary64.measurable_single B) k l
    intro u v
    apply (ENNReal.mul_le_mul_iff_right hscale0 hscaletop).mp
    simpa only [scale, Auxiliary2967.joined, Auxiliary52.later, Auxiliary52.seedLaw, Set.mem_ofPred_eq, mul_assoc]
      using (htuple A B hA hB hAB).2 k l u v

  exact pair_mark_transport hbt hβt (flowG_flowV_bounds hL hbcrit).1
    (flowG_flowV_bounds hL hβt).1 i j fun A B hA hB hd => hraw A B hA hB hd _ _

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

theorem tree_normalized {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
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

abbrev treeConst (k : ℕ) := Nat.doubleFactorial (2*(k+1)-3)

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
  have hmom : volumeMoment L b (k+1) / (χ^2)^k ≤ (treeConst k : ℝ≥0∞) * χ := by calc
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

private theorem weighted_mark {L : ℕ} {b : ℝ≥0} (hb : Auxiliary71.Sub L b)
    (n : ℕ) {Q : ℝ} (hrate : ∀ A : Set Site, finLift (attachRate L b 1) A ≤ Q) :
    volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) *
      squaredMark L b n A) ≤ ENNReal.ofReal Q * (1 + treeConst (2*n)) := by
  have hm : Measurable (squaredMark L b n) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.max
      ((ENNReal.measurable_toReal.comp Bridge.measurable_coe_encard).div_const _)).pow_const _)
  exact (Auxiliary64.volumeBiased_mul_le_const L b _ _ hm _ (fun A => ENNReal.ofReal_le_ofReal (hrate A))).trans
    (mul_le_mul_right (mark_moment hb (2*n)) _)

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
    C * d ^ (10*(n+2)) / G ^ (2*k+2) * (1 + Z ^ k) ≤
      2*H * d^(10*(n+2)) * Q^(4*n+2) * Y^n := by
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
    _ ≤ H * d^(10*(n+2)) * Q^(2*k+2) * (2 * (Q^(2*k) * Y^n)) := by
      exact mul_le_mul (by gcongr) hsum (by positivity) (by positivity)
    _ = 2*H * d^(10*(n+2)) * Q^((2*k+2)+(2*k)) * Y^n := by rw [pow_add]; ring
    _ ≤ _ := by
      have he : (2*k+2)+(2*k) ≤ 4*n+2 := by omega
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ he) (by positivity)) (by positivity)

private theorem seed_le {n k : ℕ} (hk : k ≤ n) {C H d G Q Z Y z : ℝ}
    (hH : 1 ≤ H) (hC : 0 ≤ C) (hCH : C ≤ H) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hG : 0 < G) (hiG : G⁻¹ ≤ Q) (hQ : 1 ≤ Q) (hY : 1 ≤ Y)
    (hZ : 0 ≤ Z) (hZY : Z ≤ Q^2 * Y) (hz : 0 ≤ z) (hzt : z ≤ H * Q^(2*k)) :
    C/G * z + C * d^(10*(n+2)) / G^(2*k+2) * (1+Z^k) ≤
      3*H^2 * Q^(4*n+2) * Y^n := by
  have hH0 := zero_le_one.trans hH
  have hQ0 := zero_le_one.trans hQ
  have hY0 := zero_le_one.trans hY
  have hr := rem_le hk hC hCH hd hG hiG hQ hY hZ hZY
  have hlead : C/G*z ≤ H^2 * Q^(4*n+2) * Y^n := calc
    _ ≤ H * Q * (H * Q^(2*k)) := by rw [div_eq_mul_inv]; gcongr
    _ = H^2 * Q^(2*k+1) * 1 := by rw [pow_succ]; ring
    _ ≤ _ := by gcongr <;> first | omega | exact one_le_pow₀ hY
  have hr' : 2*H * d^(10*(n+2)) * Q^(4*n+2) * Y^n ≤ 2*H^2 * Q^(4*n+2) * Y^n := by
    have hd' := pow_le_one₀ hd hd1 (n := 10*(n+2))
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

theorem inverse_scales {x d V G : ℝ} (hx : 1/2 ≤ x) (hd : 0 < d)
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
    d^(10*(n+2)) * (3*H^2*(J/d)^(4*n+2))^2 * ((J/d)*F) ≤
      ((3*H^2)^2 * J^(8*n+5) * F) * d := by
  have he : 8*n+5 + (2*n+14) + 1 = 10*(n+2) := by omega
  have he' : (4*n+2)*2+1 = 8*n+5 := by omega
  calc
    _ = (3*H^2)^2 * (d^(10*(n+2)) * (J/d)^(8*n+5)) * F := by
      rw [← he', pow_succ, pow_mul]; ring
    _ = (3*H^2)^2 * J^(8*n+5) * F * d * d^(2*n+14) := by
      rw [← he, pow_succ, pow_add, div_pow]
      field_simp
      rw [pow_add d (8*n+5) (2*n+14)]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd1)

theorem remainder_pairs {L n : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    {d J H C : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hJ : 1 ≤ J) (hH : 1 ≤ H)
    (hC : 0 ≤ C) (hCH : C ≤ H)
    (htree : ∀ j ≤ n, (treeConst j : ℝ) ≤ H)
    (hGi : (flowG L s)⁻¹ ≤ J/d)
    (hvs : 1 ≤ flowV L s * (J/d)^2) (hvt : 1 ≤ flowV L t * (J/d)^2)
    (hseed : ∀ j ≤ n, ∀ A : Finset Site, A.Nonempty →
      Auxiliary73.seedU L s t j A ≤ ENNReal.ofReal (C / flowG L s * Auxiliary71.z L t (j+1) +
        C * d ^ (10*(n+2)) / flowG L s ^ (2*j+2) * (1 + normalizedVolume L s A ^ j))) :
    let R (i : ℕ) (A : Finset Site) := ENNReal.ofReal
      (C * d ^ (10*(n+2)) / flowG L s ^ (2*i+2) * (1 + normalizedVolume L s A ^ i))
    let Cr := (3*H^2)^2 * J^(8*n+5) * (1 + (treeConst (2*n) : ℝ))
    ∀ i ≤ n, ∀ j ≤ n,
      pairEval L s (pairLift (fun A B => R i A * Auxiliary73.seedU L s t j B)) ≤ ENNReal.ofReal (Cr*d) ∧
      pairEval L s (pairLift (fun A B => Auxiliary73.seedU L s t j A * R i B)) ≤ ENNReal.ofReal (Cr*d) := by
  classical
  intro R Cr i hi j hj
  have hsc := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hg := (flowG_flowV_bounds hL hsc).1
  let Q := J/d
  have hQ : 1 ≤ Q := (le_div_iff₀ hd).mpr (by linarith)
  let F : ℝ := 1 + treeConst (2*n)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hJ0 := zero_lt_one.trans_le hJ
  have hH0 := zero_lt_one.trans_le hH
  let B := 3*H^2*Q^(4*n+2)
  let a := d^(10*(n+2))
  let D := fun A : Finset Site => ENNReal.ofReal (sizeMark L s A ^ n)
  have hQ0 := zero_lt_one.trans_le hQ
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hQ)
    linarith only [one_le_pow₀ (n := 2) hH]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hD1 (A : Finset Site) : 1 ≤ sizeMark L s A ^ n := one_le_pow₀ (le_max_left _ _)
  have hz0 (A : Set Site) : 0 ≤ normalizedVolume L s A := by
    exact div_nonneg ENNReal.toReal_nonneg
      (zero_le_one.trans (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal])))
  have hR (A : Finset Site) : R i A ≤ ENNReal.ofReal (a*B) * D A := by
    rw [← ENNReal.ofReal_mul (mul_nonneg ha (zero_le_one.trans hB))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ _ := rem_le hi hC hCH hd.le hg hGi hQ (le_max_left _ _) (hz0 _) (normalized_le hsc hvs A)
      _ ≤ _ := by
        change 2*H*a*Q^(4*n+2)*sizeMark L s A^n ≤ (a*(3*H^2*Q^(4*n+2))) * sizeMark L s A^n
        have hh : 2*H ≤ 3*H^2 := by linarith only [hH, mul_nonneg hH0.le (sub_nonneg.mpr hH)]
        have := (hD1 A).trans' zero_le_one
        calc _ = (a * (2*H * Q^(4*n+2))) * sizeMark L s A ^ n := by ring
             _ ≤ _ := by gcongr
  have hU (A : Finset Site) (hne : A.Nonempty) : Auxiliary73.seedU L s t j A ≤ ENNReal.ofReal B * D A := by
    apply (hseed j hj A hne).trans
    change _ ≤ ENNReal.ofReal B * ENNReal.ofReal (sizeMark L s A ^ n)
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hB)]
    apply ENNReal.ofReal_le_ofReal
    have hz := tree_normalized ht hvt j
    apply seed_le hj hH hC hCH hd.le hd1 hg hGi hQ (le_max_left _ _) (hz0 _) (normalized_le hsc hvs A)
    · exact Auxiliary71.z_nonneg L t _
    · exact hz.trans (mul_le_mul_of_nonneg_right (htree j hj) (by positivity))
  have hwm := weighted_mark hsc n (fun A => (Auxiliary49.finLift_attachRate_one_bounds hL hsc hg A).2.trans hGi)
  have hF' : ENNReal.ofReal F = 1 + treeConst (2*n) := by simp [F, ENNReal.ofReal_add]
  have hNF : ENNReal.ofReal (Q*F) = ENNReal.ofReal Q * (1 + treeConst (2*n)) := by
    rw [ENNReal.ofReal_mul hQ0.le, hF']
  obtain ⟨_, _, _, _, hleft, hright⟩ := attachment_normalization hL hsc
  have hden : ENNReal.ofReal (flowG L s * chiReal L s ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hg (sq_pos_of_pos (chiReal_pos
      (by rwa [ENNReal.ofReal_coe_nnreal]))))).ne'
  have hpair : pairEval L s (pairLift fun A B => D A * D B) ≤ ENNReal.ofReal (Q*F) := by
    apply product_mark_bound hsc
    · unfold pairEval
      rw [hleft, mul_comm (ENNReal.ofReal _), ENNReal.mul_div_cancel_right hden ENNReal.ofReal_ne_top, hNF]
      exact hwm
    · unfold pairEval
      rw [hright _ (squaredMark_shift L s n), mul_comm (ENNReal.ofReal _),
        ENNReal.mul_div_cancel_right hden ENNReal.ofReal_ne_top, hNF]
      exact hwm
  have hdom (f : Finset Site → Finset Site → ℝ≥0∞)
      (hf : ∀ A B', A.Nonempty → B'.Nonempty →
        f A B' ≤ ENNReal.ofReal (a*B^2) * (D A * D B')) :
      pairEval L s (pairLift f) ≤ ENNReal.ofReal (Cr*d) :=
    (pair_dom hsc (mul_nonneg ha (sq_nonneg B)) D hpair f hf).trans
      (ENNReal.ofReal_le_ofReal (absorb (H := H) hd hd1 hF hJ0.le n))
  have hcoeff : ENNReal.ofReal (a*B^2) = ENNReal.ofReal (a*B) * ENNReal.ofReal B := by
    rw [pow_two, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ha (zero_le_one.trans hB))]
  have hprod {x y : ℝ≥0∞} {A B' : Finset Site} (hx : x ≤ ENNReal.ofReal (a*B) * D A)
      (hy : y ≤ ENNReal.ofReal B * D B') : x*y ≤ ENNReal.ofReal (a*B^2) * (D A * D B') := by
    rw [hcoeff, mul_mul_mul_comm]
    exact mul_le_mul' hx hy
  refine ⟨hdom _ (fun A B' _ hb => hprod (hR A) (hU B' hb)), hdom _ ?_⟩
  intro A B' hA _
  simpa only [mul_comm (R i B') _, mul_comm (D B') (D A)] using hprod (hR B') (hU A hA)

open Auxiliary69
private theorem square_root_scales {d G : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hG : 0 < G) (hG₂ : G ≤ 2) :
    let k := Real.sqrt (2 * d)
    let w := Real.sqrt (d / G ^ 3)
    d ≤ 3 * w ∧ k / G ≤ 2 * w ∧ k / (G * Real.sqrt G) ≤ 2 * w := by
  intro k w
  let q := Real.sqrt d
  let r := Real.sqrt G
  have hq : 0 < q := Real.sqrt_pos.mpr hd
  have hr : 0 < r := Real.sqrt_pos.mpr hG
  have hqq : q ^ 2 = d := Real.sq_sqrt hd.le
  have hrr : r ^ 2 = G := Real.sq_sqrt hG.le
  have hprod : w * (G * r) = q := by
    dsimp [w, r, q]
    rw [Real.sqrt_div hd.le, show G ^ 3 = G ^ 2 * G by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hG.le, div_mul_cancel₀ _ (mul_pos hG (Real.sqrt_pos.mpr hG)).ne']
  have hkq : k ≤ 2 * q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [show k ^ 2 = 2*d from Real.sq_sqrt (by positivity), mul_pow, hqq]
    linarith
  have hr₁ : r ≤ 3/2 := by nlinarith [hrr]
  have hq₁ : q ≤ 1 := by nlinarith [hqq]
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  refine ⟨?_, ?_, (div_le_iff₀ (mul_pos hG hr)).mpr (by nlinarith only [hkq,hprod])⟩
  · have hscale : G * r ≤ 3 := by nlinarith [mul_le_mul_of_nonneg_left hr₁ hG.le]
    nlinarith only [mul_le_mul_of_nonneg_left hscale hw, hprod, mul_le_mul_of_nonneg_left hq₁ hq.le, hqq]
  · apply (div_le_iff₀ hG).mpr
    have hkr : k * r ≤ 2 * q := by
      have hsqk : k ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, hsqk, hrr, mul_pow, hqq]
      nlinarith only [mul_le_mul_of_nonneg_left hG₂ hd.le]
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith only [hkr, hprod]

private theorem scalar_one {C S d G h w k Cv Cr Cw r z m : ℝ}
    (hd : 0 ≤ d) (hG : 0 < G) (hh : 0 ≤ h) (hw : 0 ≤ w) (hk : 0 ≤ k) (hk₁ : k ≤ 1)
    (hCv : 0 ≤ Cv) (hCr : 0 ≤ Cr) (hCw : 0 ≤ Cw) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (hmS : m ≤ S) (hr₂ : r ≤ 2) (hr₁ : r ≤ 1 + 3*Cw*h*w)
    (hkG : k/G ≤ 2*w) (hkG' : k/(G * Real.sqrt G) ≤ 2*w)
    (hC₁ : 3*Cw + 4*S + 8*S*Cv ≤ C) (hC₂ : 2*Cr ≤ C) :
    let cap := m/G*z
    let V := Cv*(k*h)/Real.sqrt G
    r * (z + k*cap + cap*(V + k*V) + Cr*d) ≤ (1 + C*(1+h)*w)*z + C*d := by
  intro cap V
  have hS := hm.trans hmS
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have ha : 0 ≤ cap := by dsimp [cap]; positivity
  have hV₂ : V + k * V ≤ 2 * V := by linarith only [mul_le_mul_of_nonneg_right hk₁ hv]
  have h₁ : k*cap ≤ S*z*(2*w) := calc
    _ = m*z*(k/G) := by dsimp [cap]; ring
    _ ≤ _ := by gcongr
  have h₂ : cap*(V+k*V) ≤ (S*z*2*Cv*h)*(2*w) := calc
    _ ≤ cap*(2*V) := by gcongr
    _ = (m*z*2*Cv*h)*(k/(G*Real.sqrt G)) := by dsimp [cap,V]; ring
    _ ≤ _ := by gcongr
  have ht : 0 ≤ k*cap + cap*(V+k*V) + Cr*d := by positivity
  calc
    _ = r*z + r*(k*cap + cap*(V+k*V) + Cr*d) := by ring
    _ ≤ (1+3*Cw*h*w)*z + 2*(S*z*(2*w) + (S*z*2*Cv*h)*(2*w) + Cr*d) := by gcongr
    _ ≤ (1+(3*Cw+4*S+8*S*Cv)*(1+h)*w)*z + (2*Cr)*d := by
      nlinarith only [mul_nonneg (mul_nonneg hCw hw) hz,
        mul_nonneg (mul_nonneg (mul_nonneg hS hh) hw) hz,
        mul_nonneg (mul_nonneg (mul_nonneg hS hCv) hw) hz]
    _ ≤ _ := by gcongr

private theorem scalar_two {C S d G k Cr c r z y m l : ℝ}
    (hd : 0 ≤ d) (hG : 0 < G) (hk : 0 ≤ k) (hCr : 0 ≤ Cr) (_hc : 0 < c)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hm : 0 ≤ m) (hmS : m ≤ S) (hl : 0 ≤ l) (hlS : l ≤ S)
    (hr : r ≤ 2) (hkG : k/G ≤ 4/c) (hC₁ : 2*S*(1+4*S/c) ≤ C) (hC₂ : 4*Cr ≤ C) :
    r*((l/G*y)*(z + k*(m/G*z)) + Cr*d + Cr*d) ≤ C/G*z*y + C*d := by
  have hS := hm.trans hmS
  have h₁ : z+k*(m/G*z) ≤ (1+4*S/c)*z := calc
    _ = (1+m*(k/G))*z := by ring
    _ ≤ (1+S*(4/c))*z := by gcongr
    _ = _ := by ring
  calc
    _ ≤ 2*((S/G*y)*((1+4*S/c)*z) + Cr*d + Cr*d) := by gcongr
    _ = (2*S*(1+4*S/c))/G*z*y + (4*Cr)*d := by ring
    _ ≤ _ := by gcongr

noncomputable abbrev pairConstant (S Cv Cr c : ℝ) :=
  1 + (120 + 4 * S + 8 * S * Cv) + 2 * S * (1 + 4 * S / c) + 4 * Cr

theorem volume_error_norms :
    ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → Auxiliary71.Sub L βt →
    (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ 1/2) →
      let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
      let e := fun (p : Set Site × Site) => finLift
        (fun A => (seedSpatialMoment L βs βt 0 A).toReal - 1) p.1
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      eLpNorm e 2 (rootedLaw L βs) ≤
        ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)) :=
  future_volume_error_norms_of_inputs @future_volume_terminal_derivative
    @future_volume_semigroup_mean future_volume_sprinkling @moment_generator (1/2) (by norm_num)

theorem pair_bounds {L n : ℕ} (hL₁ : 1 ≤ L) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : Auxiliary71.Sub L t) {d h G S Cv Cr c : ℝ}
    (hGdef : G = flowG L s) (hh : 0 ≤ h) (hd : 0 < d) (hd₁ : d ≤ 1/2)
    (hc : 0 < c) (hGd : c * d ^ (0.287 : ℝ) ≤ G)
    (hS : 0 ≤ S) (hCr : 0 ≤ Cr) (hCv : 0 ≤ Cv)
    (hratio₂ : G / flowG L t ≤ 2)
    (hratio' : G / flowG L t ≤ 1 + 40*d*h)
    (he : eta1 L s ≤ ENNReal.ofReal (2*d))
    (hVX : eLpNorm (fun p : Set Site × Site => finLift
      (fun A => (seedSpatialMoment L s t 0 A).toReal - 1) p.1) 2 (rootedLaw L s) ≤
        ENNReal.ofReal (Cv * (Real.sqrt (2*d) * h) / Real.sqrt G))
    {R : ℕ → Finset Site → ℝ≥0∞}
    (hU : ∀ i ≤ n, ∀ A : Finset Site, A.Nonempty →
      Auxiliary73.seedU L s t i A ≤ ENNReal.ofReal (S/G*Auxiliary71.z L t (i+1)) + R i A)
    (hrem : ∀ i ≤ n, ∀ j ≤ n,
      pairEval L s (pairLift (fun A B => R i A * Auxiliary73.seedU L s t j B)) ≤ ENNReal.ofReal (Cr*d) ∧
      pairEval L s (pairLift (fun A B => Auxiliary73.seedU L s t j A * R i B)) ≤ ENNReal.ofReal (Cr*d)) :
    let C := pairConstant S Cv Cr c
    ∀ i ≤ n,
      Auxiliary71.moment L t i 0 ≤ ENNReal.ofReal ((1+C*(1+h)*Real.sqrt (d/G^3))*Auxiliary71.z L t (i+1)+C*d) ∧
      ∀ j ≤ n, Auxiliary71.moment L t i j ≤ ENNReal.ofReal (C/G*Auxiliary71.z L t (i+1)*Auxiliary71.z L t (j+1)+C*d) := by
  subst G
  intro C i hin
  let G := flowG L s
  let U := Auxiliary73.seedU L s t
  let pair := fun (f : Finset Site → Finset Site → ℝ≥0∞) => pairEval L s (pairLift f)
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  obtain ⟨hG, hG₁, _, _⟩ := flowG_flowV_bounds hL₁ hs
  have hGt := (flowG_flowV_bounds hL₁ ht).1
  let k := Real.sqrt (2*d)
  let w := Real.sqrt (d/G^3)
  let V := Cv * (k*h) / Real.sqrt G
  have hV : 0 ≤ V := by dsimp [V]; positivity
  let ratio := G / flowG L t
  have hratio : 0 ≤ ratio := div_nonneg hG.le hGt.le
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk₁ : k ≤ 1 := by
    apply (Real.sqrt_le_left zero_le_one).2
    linarith only [hd₁]
  have hd₁' : d ≤ 1 := by linarith only [hd₁]
  obtain ⟨hdw,hkw,hkw'⟩ := square_root_scales hd hd₁' hG (hG₁.trans (by norm_num))
  have hratio'' : ratio ≤ 1 + 3*40*h*w := by
    nlinarith only [hratio', mul_le_mul_of_nonneg_right hdw (show 0 ≤ 40*h by positivity)]
  have hkc : k/G ≤ 4/c := by
    have hsq : k ≤ 2 * Real.sqrt d := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [show k^2 = 2*d from Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hd.le]
      linarith only [hd]
    have hpow : Real.sqrt d ≤ d ^ (0.287 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd₁' (by norm_num)
    apply (div_le_div_iff₀ hG hc).mpr
    nlinarith only [hGd, mul_le_mul_of_nonneg_left (hsq.trans
      (mul_le_mul_of_nonneg_left hpow (by norm_num))) hc.le, hG]
  have hvol := future_volume_semigroup_mean hL₁ hst ht
  let Z (j : ℕ) := Auxiliary71.z L t (j+1)
  have hz (j : ℕ) : 0 ≤ Z j := Auxiliary71.z_nonneg L t _
  let cap (j : ℕ) := S/G*Z j
  have hcap (j : ℕ) : 0 ≤ cap j := mul_nonneg (div_nonneg hS hG.le) (hz j)
  have hmean (j : ℕ) : volumeBiased L s (finLift (U j)) = ENNReal.ofReal (Z j) := by
    simp only [Z,Auxiliary71.z,Nat.add_sub_cancel]
    exact seed_volume_mean s t ht j
      ((hvol.2.1 _ ((Bridge.measurable_coe_encard.pow_const j).div_const _)).2.2)
  have hD := mean_seed_of_transport L s t hs ht _ hvol.1 ((hvol.2.1 1 measurable_one).2.2)
  have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (s : ℝ) < _)
  have hn : ENNReal.ofReal (flowG L s * chiReal L s ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  obtain ⟨_, _, _, hrate, hleft, hright⟩ := attachment_normalization hL₁ hs
  have hrate₂ := rate_norm hs hrate (by positivity : 0 ≤ 2*d) he
  have hcapmean (j : ℕ) :
      pair (fun A _ => min (U j A) (ENNReal.ofReal (cap j))) ≤
        ENNReal.ofReal (Z j) + ENNReal.ofReal k * ENNReal.ofReal (cap j) := by
    refine (cap_left_le L s _).trans ((normalize_pair_marginal hn ENNReal.ofReal_ne_top
      (hleft _)).le.trans ?_)
    exact (capped_marginal hs (U j) _ _ hrate₂).trans_eq (by rw [hmean])
  have herror : pair (fun _ B => U 0 B - 1) ≤ ENNReal.ofReal V + ENNReal.ofReal k * ENNReal.ofReal V := by
    let f := fun A => seedSpatialMoment L s t 0 A - 1
    have hinv := lift_shift f (fun z A => congrArg (fun x : ℝ≥0∞ => x - 1) (moment_shift L s t z A))
    refine (excess_right_le L s _ f (fun A _ => congrArg (fun x : ℝ≥0∞ => x - 1)
      (Auxiliary64.mark_zero_eq_seedSpatialMoment_all L s t A))).trans
      ((normalize_pair_marginal hn ENNReal.ofReal_ne_top (hright _ hinv)).le.trans ?_)
    exact excess_marginal hs _ _ hrate₂ hD hVX
  have hA : 0 ≤ 120 + 4*S + 8*S*Cv := by positivity
  have hB : 0 ≤ 2*S*(1+4*S/c) := by positivity
  have hC₁ : 3*40 + 4*S + 8*S*Cv ≤ C := by dsimp [C, pairConstant]; linarith only [hB,hCr]
  have hC₂ : 2*S*(1+4*S/c) ≤ C := by dsimp [C, pairConstant]; linarith only [hA,hCr]
  have hC₃ : 4*Cr ≤ C := by dsimp [C, pairConstant]; linarith only [hA,hB]
  constructor
  · have hrem := (hrem i hin 0 (Nat.zero_le _)).1
    have hbound := one_mark_estimate L s hs (U i) (U 0) (R i) _ ENNReal.ofReal_ne_top (hU i hin)
    have hval : pair (fun A B => U i A * U 0 B) ≤
        ENNReal.ofReal (Z i + k*cap i + cap i*(V+k*V) + Cr*d) := by
      refine hbound.trans ((add_le_add (add_le_add (hcapmean i) (mul_le_mul_right herror _)) hrem).trans_eq ?_)
      have hi₀ := hz i
      have ha := hcap i
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ Z i + k*cap i + cap i*(V+k*V)) (by positivity),
        ENNReal.ofReal_add (by positivity : 0 ≤ Z i + k*cap i) (by positivity),
        ENNReal.ofReal_add hi₀ (by positivity), ENNReal.ofReal_mul hk, ENNReal.ofReal_mul ha,
        ENNReal.ofReal_add hV (by positivity), ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hCr]
    refine (pair_comparison hL₁ hst ht i 0).trans ((mul_le_mul_right hval _).trans ?_)
    rw [← ENNReal.ofReal_mul hratio]
    exact ENNReal.ofReal_le_ofReal (scalar_one hd.le hG hh (Real.sqrt_nonneg _) hk hk₁ hCv hCr (by norm_num)
      (hz i) hS le_rfl hratio₂ hratio'' hkw hkw' hC₁
      (by linarith only [hC₃,hCr]))
  · intro j hjn
    have hrem₁ := (hrem i hin j hjn).1
    have hrem₂ := (hrem j hjn i hin).2
    have hbound := two_mark_estimate L s hs (U i) (U j) (R i) (R j) _ _ ENNReal.ofReal_ne_top
      (hU i hin) (hU j hjn)
    have hval : pair (fun A B => U i A * U j B) ≤
        ENNReal.ofReal (cap j*(Z i+k*cap i) + Cr*d + Cr*d) := by
      refine hbound.trans ((add_le_add (add_le_add (mul_le_mul_right (hcapmean i) _) hrem₁) hrem₂).trans_eq ?_)
      have hi₀ := hz i
      have ha := hcap i
      have hb := hcap j
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ cap j*(Z i+k*cap i) + Cr*d) (by positivity),
        ENNReal.ofReal_add (by positivity : 0 ≤ cap j*(Z i+k*cap i)) (by positivity),
        ENNReal.ofReal_mul hb, ENNReal.ofReal_add hi₀ (by positivity),
        ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hCr]
    refine (pair_comparison hL₁ hst ht i j).trans ((mul_le_mul_right hval _).trans ?_)
    rw [← ENNReal.ofReal_mul hratio]
    exact ENNReal.ofReal_le_ofReal (scalar_two hd.le hG hk hCr hc (hz i) (hz j)
      hS le_rfl hS le_rfl hratio₂ hkc hC₂ hC₃)

theorem eventual_clock_gap {W A S : ℝ} (hW : 0 < W) : ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ d : ℝ, 0 < d → d⁻¹ ≤ A + 11*t →
      S ≤ t - W * Real.log (1/d) := by
  have hev := Real.isLittleO_log_id_atTop.bound (show 0 < 1/(44*W) by positivity)
  have htend : Tendsto (fun t : ℝ => A + 11*t) atTop atTop :=
    (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (by norm_num))).mono_right le_rfl
  have hh := htend.eventually hev
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hh
  refine ⟨max t₀ (max 0 (max (A/11) (2*S))), ?_⟩
  intro t ht d hd hInv
  have hh' := ht₀ t ((le_max_left _ _).trans ht)
  have hA : A/11 ≤ t := le_trans (by simp) ht
  have hS : 2*S ≤ t := le_trans (by simp) ht
  have hAt : 0 < A + 11*t := (inv_pos.mpr hd).trans_le hInv
  have hz : Real.log (1/d) ≤ (1/(44*W))*(A + 11*t) := by
    refine (Real.log_le_log (by positivity) (by simpa only [one_div] using hInv)).trans ?_
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_pos hAt] using hh')
  have hhl := mul_le_mul_of_nonneg_left hz hW.le
  rw [← mul_assoc, show W * (1/(44*W)) = 1/44 by field_simp] at hhl
  linarith

end Z6.Auxiliary1347
