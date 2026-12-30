module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Evolution.FutureSeedPairMassErrorAux
public import Z6.Evolution.FutureVolumeSemigroupMeanAux
public import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Defs.Sec5
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
public import Z6.Evolution.StoppedRefinedPairVolumeMomentBoundAux

/-!
# Future volume pair moment upper bound

Conditional assembly of the future two seed comparison and stopped future marks.
The vertex comparison and the contact sum transport the two marked powers.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false

namespace Auxiliary64

theorem measurable_normalized_pair (L : ℕ) (β : ℝ≥0) (i j : ℕ) :
    Measurable fun p : Set Site × Set Site =>
      ENNReal.ofReal (normalizedVolume L β p.1) ^ i *
        ENNReal.ofReal (normalizedVolume L β p.2) ^ j := by
  have hv : Measurable (normalizedVolume L β) := by
    unfold normalizedVolume
    exact (ENNReal.measurable_toReal.comp Bridge.measurable_coe_encard).div_const _
  exact ((ENNReal.measurable_ofReal.comp (hv.comp measurable_fst)).pow_const i).mul
    ((ENNReal.measurable_ofReal.comp (hv.comp measurable_snd)).pow_const j)

theorem normalized_pair_shift (L : ℕ) (β : ℝ≥0) (i j : ℕ) (z : Site)
    (A B : Set Site) :
    ENNReal.ofReal (normalizedVolume L β ((· + z) '' A)) ^ i *
        ENNReal.ofReal (normalizedVolume L β ((· + z) '' B)) ^ j =
      ENNReal.ofReal (normalizedVolume L β A) ^ i *
        ENNReal.ofReal (normalizedVolume L β B) ^ j := by
  simp only [normalizedVolume, (add_left_injective z).encard_image]

theorem seed_mark_shift (L : ℕ) (b c : ℝ≥0) (i : ℕ) (z : Site)
    (A : Finset Site) :
    (susceptibility L b /
      (susceptibility L c * ((A.map (Equiv.addRight z).toEmbedding).card : ℝ≥0∞) *
        ENNReal.ofReal (zetaReal L c) ^ i) *
      ∫⁻ q, ((⋃ a ∈ A.map (Equiv.addRight z).toEmbedding,
        cluster (seedConfig (A.map (Equiv.addRight z).toEmbedding) q.1 q.2) a).encard : ℝ≥0∞) ^
          (i + 1) ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) =
    susceptibility L b /
      (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
      ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞) ^
        (i + 1) ∂(percolationMeasure L c).prod (percolationMeasure L (c - b)) := by
  exact Auxiliary73.seedU_shift L b c i z A

theorem pair_fin_mono (L : ℕ) (b : ℝ≥0)
    (f g : Finset Site → Finset Site → ℝ≥0∞)
    (h : ∀ A B, f A B ≤ g A B) :
    Auxiliary60.pairEval L b (Auxiliary60.pairLift f) ≤ Auxiliary60.pairEval L b (Auxiliary60.pairLift g) := by
  classical
  unfold Auxiliary60.pairEval rootBracket
  gcongr with ω
  apply tsum_le_tsum
  intro B
  apply mul_le_mul_right
  by_cases hA : (cluster ω 0).Finite <;>
    by_cases hB : (B : Set Site).Finite <;>
    simp [Auxiliary60.pairLift, finLift, hA, hB, h]

theorem add_square_le (a b : ℝ≥0∞) :
    (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast (show (a + b) ^ 2 ≤ (2 : ℝ≥0) * (a ^ 2 + b ^ 2) by
    exact_mod_cast (show ((a : ℝ) + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) by
      nlinarith [sq_nonneg ((a : ℝ) - b)]))

theorem seed_mark_card_factor {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (i : ℕ)
    {A : Finset Site} (hA : A.Nonempty) :
    (A.card : ℝ≥0∞) * Auxiliary73.seedU L s t i A =
      ENNReal.ofReal (chiReal L s / (chiReal L t * zetaReal L t ^ i)) *
        ∫⁻ q, Auxiliary52.mass (Auxiliary52.later A q) ^ (i + 1) ∂Auxiliary52.seedLaw L s t := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos ht'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal ht')
  have hA' : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hc : susceptibility L s /
      (susceptibility L t * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L t)^i) =
      ENNReal.ofReal (chiReal L s / (chiReal L t * A.card * zetaReal L t^i)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_natCast, ENNReal.ofReal_pow hζ.le,
      chiReal_coe, chiReal_coe,
      ENNReal.ofReal_toReal (susceptibility_lt_top hs).ne,
      ENNReal.ofReal_toReal (susceptibility_lt_top ht).ne]
  dsimp only [Auxiliary73.seedU]
  rw [hc, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

theorem mark_coefficient (a b z : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) (i j : ℕ) :
    ENNReal.ofReal ((b / a) ^ 2) *
        ENNReal.ofReal (a / (b * z ^ i)) *
        ENNReal.ofReal (a / (b * z ^ j)) =
      ENNReal.ofReal (1 / z ^ (i + j)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

theorem pair_lift_mul (u v : Finset Site → ℝ≥0∞) (A B : Set Site) :
    Auxiliary60.pairLift (fun C D => u C * v D) A B = finLift u A * finLift v B := by
  by_cases hA : A.Finite <;> by_cases hB : B.Finite <;>
    simp [Auxiliary60.pairLift, finLift, hA, hB]

theorem measurable_pair_lift_mul (u v : Finset Site → ℝ≥0∞) (x y : Site) :
    Measurable fun ω : Bond → Bool =>
      Auxiliary60.pairLift (fun A B => u A * v B) (cluster ω x) (cluster ω y) := by
  simp only [pair_lift_mul]
  exact ((Auxiliary52.meas_finLift u).comp (Bridge.measurable_cluster x)).mul
    ((Auxiliary52.meas_finLift v).comp (Bridge.measurable_cluster y))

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

end Auxiliary64

/-- The tuple estimate is used with one additional vertex on each side to account for the two
cardinality factors in the pair law. -/
theorem future_volume_pair_moment_upper_of_inputs
    (h_future_wired_seed_pair_comparison :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  (∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    let Site := Fin 6 → ℤ
    let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
    let single := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
    let scale := fun (A B : Finset Site) =>
      susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L βs (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
    let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
      E (fun A B => finLift (fun A' => finLift (f A') B) A)
    let lower := fun A B => scale A B *
      ∫⁻ q in {q | merged A B q ≠ merged B A q},
        ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
    (∀ A B : Finset Site, A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ u v : Site,
        scale A B * seedLaw {q | u ∈ merged A B q ∧ v ∈ merged B A q ∧
          merged A B q ≠ merged B A q} ≤
          scale A B * futureJoinProb L βs βt A u * futureJoinProb L βs βt B v) ∧
      ∀ (i j : ℕ) (u : Fin i → Site) (v : Fin j → Site),
        scale A B * seedLaw {q | (∀ a, u a ∈ merged A B q) ∧
          (∀ b, v b ∈ merged B A q) ∧ merged A B q ≠ merged B A q} ≤
          scale A B * seedLaw {q | ∀ a, u a ∈ single A q} *
            seedLaw {q | ∀ b, v b ∈ single B q}) ∧
    pairFin lower = ENNReal.ofReal (flowG L βt / flowG L βs)) ∧
  (∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
    let Site := Fin 6 → ℤ
    let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
    let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
    let scale := fun (A B : Finset Site) =>
      susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L βs (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
    let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
      E (fun A B => finLift (fun A' => finLift (f A') B) A)
    let lower := fun A B => scale A B *
      ∫⁻ q in {q | merged A B q ≠ merged B A q},
        ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
    let upper := fun A B => seedSpatialMoment L βs βt 0 A * seedSpatialMoment L βs βt 0 B
    let h := flowTime L βt - flowTime L βs
    pairFin upper < ⊤ ∧ pairFin lower < ⊤ ∧
    pairFin (fun A B => upper A B - lower A B) ≤
      ENNReal.ofReal (C * (h + h ^ 2) * flowLambda L βs / (flowG L βs ^ (3 / 2 : ℝ)))))
    (h_stopped_future_volume_marks :
      ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let Site := Fin 6 → ℤ
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
          ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
      ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧ flowTime L βs = s ∧
        chiReal L βs = d ^ (10 * (n + 1)) * chiReal L βt ∧
        ∀ i : ℕ,
          (∀ A : Finset Site, A.Nonempty →
            (∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw βs βt) < ⊤) ∧
          volumeBiased L βs (finLift (U βs βt i)) = ENNReal.ofReal (z βt (i + 1)))
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        let moment := fun b i j =>
          E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
            (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
        ∀ i j : ℕ,
          Efin βs (fun A B => U βs βt i A * U βs βt j B) < ⊤ ∧
          moment βt i j ≤ ENNReal.ofReal (flowG L βs / flowG L βt) *
            Efin βs (fun A B => U βs βt i A * U βs βt j B) := by
  obtain ⟨Lmark, hmark⟩ := h_stopped_future_volume_marks n δ M c₀ K K' hc₀ hc₀1
  refine ⟨max 1 Lmark, ?_⟩
  intro L hL T H βt hβt hentry hend d h s βs htime Site seedLaw later U E Efin moment i j
  have hLm : Lmark ≤ L := (le_max_right 1 Lmark).trans hL
  obtain ⟨b, hbt, hbentry, hbtime, hchi, hmarks⟩ :=
    hmark L hLm T H βt hβt hentry hend
  have hL1 : 1 ≤ L := (le_max_left 1 Lmark).trans hL
  have hhalf : 0 < entryS0 L / 2 := by
    rw [entryS0]
    have := one_le_entryR hL1
    positivity
  have hnorm_at {v : ℝ≥0} (hv : (v : ℝ≥0∞) < criticalIntensity L) := attachment_normalization_of_inputs
    (fun (Λ : Type) instF instD J hJ g β hβ =>
      @merger_generator_deriv Λ instF instD J hJ g β hβ)
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
    hL1 hv
  have hbcrit := (ENNReal.coe_le_coe.mpr hbt).trans_lt hβt
  have heqtime : flowTime L βs = flowTime L b := by
    calc
      flowTime L βs = s := htime
      _ = flowTime L b := hbtime.symm
  have hspos : 0 < flowTime L βs := heqtime ▸ hhalf.trans_le hbentry
  have hbs : βs = b := Auxiliary64.eq_of_flowTime_eq hL1 (fun _ hv => (hnorm_at hv).2.2.2.1)
    hbcrit hspos heqtime
  subst βs
  have hU0 (A : Finset Site) : U b βt 0 A = seedSpatialMoment L b βt 0 A := by
    exact Auxiliary64.mark_zero_eq_seedSpatialMoment_all L b βt A
  have hU0bound (A : Finset Site) (hA : A.Nonempty) :
      U b βt 0 A ≤ ENNReal.ofReal
        (chiReal L b / chiReal L βt + chiReal L b * ((βt : ℝ) - b)) := by
    rw [hU0]
    have hfin := (Auxiliary64.seed_zero_lt_top hL1 hbt hβt hA).ne
    calc
      seedSpatialMoment L b βt 0 A =
          ENNReal.ofReal (seedSpatialMoment L b βt 0 A).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (Auxiliary64.seed_zero_real_le hL1 hbt hβt hA)
  have hUsquare (A : Finset Site) (k : ℕ) :
      (U b βt k A) ^ 2 ≤ U b βt 0 A * U b βt (2 * k) A := by
    exact Auxiliary64.seed_mark_square L b βt hβt k A
  have hUmeanfinite (k : ℕ) :
      volumeBiased L b (finLift (U b βt k)) < ⊤ := by
    rw [(hmarks k).2]
    exact ENNReal.ofReal_lt_top
  have htuple :=
    (h_future_wired_seed_pair_comparison δ M c₀ K K' hc₀ hc₀1).1
      L hL1 b βt hbt hβt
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
      using (htuple.1 A B hA hB hAB).2 k l u v
  have hnorm := hnorm_at hbcrit
  have hGb : 0 < flowG L b :=
    Auxiliary49.flowG_pos_of_mean_one hbcrit hnorm.2.2.2.1
  have hweightedfinite (k : ℕ) :
      volumeBiased L b (fun A =>
        ENNReal.ofReal (finLift (attachRate L b 1) A) *
          finLift (U b βt k) A) < ⊤ := by
    let C : ℝ≥0∞ := ENNReal.ofReal ((flowG L b)⁻¹)
    have hD (A : Set Site) :
        ENNReal.ofReal (finLift (attachRate L b 1) A) ≤ C :=
      ENNReal.ofReal_le_ofReal
        (Auxiliary49.finLift_attachRate_one_bounds hL1 hbcrit hGb A).2
    have hle := Auxiliary64.volumeBiased_mul_le_const L b
      (finLift (U b βt k))
      (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A))
      (Auxiliary52.meas_finLift _) C hD
    exact lt_of_le_of_lt hle (by
      have hfin := hUmeanfinite k
      have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
      finiteness)
  have hden : ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    exact mul_pos hGb (pow_pos (chiReal_pos (by simpa using hbcrit)) 2)
  have hUshift (k : ℕ) (z : Site) (A : Finset Site) :
      U b βt k (A.map (Equiv.addRight z).toEmbedding) = U b βt k A := by
    exact Auxiliary64.seed_mark_shift L b βt k z A
  let C : ℝ≥0∞ := ENNReal.ofReal
    (chiReal L b / chiReal L βt + chiReal L b * ((βt : ℝ) - b))
  have hU0all (A : Finset Site) : U b βt 0 A ≤ C := by
    by_cases hA : A.Nonempty
    · exact hU0bound A hA
    · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      simp [C, hU0, seedSpatialMoment]
  have hU0set (A : Set Site) : finLift (U b βt 0) A ≤ C := by
    by_cases hA : A.Finite
    · simpa [finLift, hA] using hU0all hA.toFinset
    · simp [finLift, hA]
  -- The doubled mark controls the square, since the order-zero mark is uniformly bounded.
  have hweightedSquarefinite (k : ℕ) :
      volumeBiased L b (fun A =>
        ENNReal.ofReal (finLift (attachRate L b 1) A) *
          finLift (fun B => U b βt k B ^ 2) A) < ⊤ := by
    let F : Set Site → ℝ≥0∞ := fun A =>
      ENNReal.ofReal (finLift (attachRate L b 1) A) * finLift (U b βt (2*k)) A
    have hpoint (A : Set Site) :
        ENNReal.ofReal (finLift (attachRate L b 1) A) *
          finLift (fun B => U b βt k B ^ 2) A ≤ F A * finLift (U b βt 0) A := by
      by_cases hA : A.Finite
      · dsimp [F]
        simp only [finLift, dite_eq_left hA]
        change ENNReal.ofReal (attachRate L b 1 hA.toFinset) *
            U b βt k hA.toFinset ^ 2 ≤
          ENNReal.ofReal (attachRate L b 1 hA.toFinset) *
            U b βt (2*k) hA.toFinset * U b βt 0 hA.toFinset
        calc
          _ ≤ ENNReal.ofReal (attachRate L b 1 hA.toFinset) *
              (U b βt 0 hA.toFinset * U b βt (2*k) hA.toFinset) :=
                mul_le_mul_right (hUsquare hA.toFinset k) _
          _ = _ := by ac_rfl
      · simp [F, finLift, hA]
    have hmono : volumeBiased L b (fun A =>
        ENNReal.ofReal (finLift (attachRate L b 1) A) *
          finLift (fun B => U b βt k B ^ 2) A) ≤
        volumeBiased L b (fun A => F A * finLift (U b βt 0) A) := by
      unfold volumeBiased
      simp only [div_eq_mul_inv]
      apply mul_le_mul_left
      apply lintegral_mono
      intro ω
      exact mul_le_mul_right (hpoint (cluster ω 0)) _
    have hFm : Measurable F :=
      (ENNReal.measurable_ofReal.comp (Auxiliary52.meas_finLift _)).mul (Auxiliary52.meas_finLift _)
    have hbound := Auxiliary64.volumeBiased_mul_le_const L b F (finLift (U b βt 0))
      hFm C hU0set
    have hbound' : volumeBiased L b (fun A => F A * finLift (U b βt 0) A) ≤
        C * volumeBiased L b F := by simpa only [mul_comm] using hbound
    exact lt_of_le_of_lt (hmono.trans hbound') (by
      have hf := hweightedfinite (2*k)
      change volumeBiased L b F < ⊤ at hf
      have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
      exact ENNReal.mul_lt_top (Ne.lt_top hC) hf)
  let D : Finset Site → ℝ≥0∞ := fun A => U b βt i A + U b βt j A
  have hweightedD :
      volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) *
        finLift (fun B => D B ^ 2) A) < ⊤ := by
    let F (k : ℕ) (A : Set Site) := ENNReal.ofReal (finLift (attachRate L b 1) A) *
      finLift (fun B => U b βt k B ^ 2) A
    have hp (A : Set Site) :
        ENNReal.ofReal (finLift (attachRate L b 1) A) * finLift (fun B => D B ^ 2) A ≤
          2 * (F i A + F j A) := by
      by_cases hA : A.Finite
      · simp only [F, D, finLift, dite_eq_left hA]
        calc
          _ ≤ ENNReal.ofReal (attachRate L b 1 hA.toFinset) *
              (2 * (U b βt i hA.toFinset ^ 2 + U b βt j hA.toFinset ^ 2)) :=
                mul_le_mul_right (Auxiliary64.add_square_le _ _) _
          _ = _ := by ring
      · simp [F, finLift, hA]
    have hm : volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) *
        finLift (fun B => D B ^ 2) A) ≤
          volumeBiased L b (fun A => 2 * (F i A + F j A)) := by
      unfold volumeBiased
      simp only [div_eq_mul_inv]
      apply mul_le_mul_left
      apply lintegral_mono
      intro ω
      exact mul_le_mul_right (hp (cluster ω 0)) _
    have hsum : volumeBiased L b (fun A => F i A + F j A) =
        volumeBiased L b (F i) + volumeBiased L b (F j) := by
      simp only [volumeBiased_eq_tsum hbcrit, mul_add, tsum_add, ENNReal.add_div]
    apply lt_of_le_of_lt hm
    rw [volumeBiased_const_mul hbcrit, hsum]
    have hi := hweightedSquarefinite i
    have hj := hweightedSquarefinite j
    change volumeBiased L b (F i) < ⊤ at hi
    change volumeBiased L b (F j) < ⊤ at hj
    finiteness
  have hDshift (z : Site) (A : Finset Site) :
      D (A.map (Equiv.addRight z).toEmbedding) = D A := by
    simp [D, hUshift i z A, hUshift j z A]
  -- Apply the two attachment marginals to the square of the sum of the marks.
  have hDmarg :
      E b (fun A _ => finLift (fun K => D K ^ 2) A) < ⊤ ∧
      E b (fun _ B => finLift (fun K => D K ^ 2) B) < ⊤ := by
    constructor
    · change (rootBracket L b (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) *
              mergeRate L A B * finLift (fun K => D K ^ 2) A)) / _ < ⊤
      rw [hnorm.2.2.2.2.1 (finLift (fun K => D K ^ 2))]
      have hf := hweightedD
      exact ENNReal.div_lt_top
        (ENNReal.mul_lt_top (Ne.lt_top (ENNReal.ofReal_ne_top (r := flowG L b * chiReal L b ^ 2))) hf).ne hden
    · change (rootBracket L b (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) *
              mergeRate L A B * finLift (fun K => D K ^ 2) B)) / _ < ⊤
      rw [hnorm.2.2.2.2.2 (finLift (fun K => D K ^ 2))
        (fun z A => Auxiliary60.lift_shift _ (fun z A => by rw [hDshift z A]) z A)]
      have hf := hweightedD
      exact ENNReal.div_lt_top
        (ENNReal.mul_lt_top (Ne.lt_top (ENNReal.ofReal_ne_top (r := flowG L b * chiReal L b ^ 2))) hf).ne hden
  have hpairfinite : Efin b (fun A B => U b βt i A * U b βt j B) < ⊤ := by
    let N := max (E b (fun A _ => finLift (fun K => D K ^ 2) A))
      (E b (fun _ B => finLift (fun K => D K ^ 2) B))
    have hDD := Auxiliary60.pair_upper L b hbcrit D N (le_max_left _ _) (le_max_right _ _)
    have hle := Auxiliary64.pair_fin_mono L b (fun A B => U b βt i A * U b βt j B)
      (fun A B => D A * D B) (fun A B => by
        calc
          U b βt i A * U b βt j B ≤ D A * U b βt j B :=
            mul_le_mul_left (show U b βt i A ≤ D A by dsimp [D]; exact le_add_of_nonneg_right (zero_le)) _
          _ ≤ D A * D B :=
            mul_le_mul_right (show U b βt j B ≤ D B by dsimp [D]; exact le_add_of_nonneg_left (zero_le)) _)
    exact lt_of_le_of_lt (hle.trans hDD) (max_lt hDmarg.1 hDmarg.2)
  refine ⟨hpairfinite, ?_⟩
  exact Auxiliary64.pair_mark_transport hbt hβt hGb
    (Auxiliary49.flowG_pos_of_mean_one hβt (hnorm_at hβt).2.2.2.1) i j
    (fun A B ha hb hd => hraw A B ha hb hd (i+1) (j+1))

end Z6

end
