module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.SmallClosingClusterShellsAux
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux
import Z6.Proofs.LastVisitExitWeightBounds
import Z6.Proofs.MarkedRowCrudeSquareBound

/-! # Shells of the closing cluster -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6

namespace Auxiliary1297

variable {L : ℕ} {b : ℝ≥0}

private noncomputable def mark (L : ℕ) (b : ℝ≥0) (h : ℝ) (k : ℕ)
    (ω : Ω) (A H : Set X) (x v : X) : ℝ≥0∞ :=
  if normalizedVolume L b H ≤ h then ENNReal.ofReal
    (normalizedVolume L b A * ((pivotalDist ω x v : ℝ) / clockScale L b / scale L b h) ^ k)
  else 0

private theorem marked_point {h p : ℝ} {k m : ℕ}
    (hz : 0 < zetaReal L b) (hG : 0 < flowG L b) (hB : 1/2 ≤ flowB L b)
    (hn : 0 < clockScale L b) (hs : 0 < scale L b h) (hd : 0 < flowLambda L b)
    (hp : 1 ≤ p) (hm : 4*p ≤ m) (ω : Ω) (A H : Set X) (x v : X) :
    Y L b A H * mark L b h k ω A H x v ≤
      ENNReal.ofReal (factor (flowLambda L b) (flowG L b) (flowB L b) p) *
      (Y L b A H + ENNReal.ofReal (flowLambda L b) * cost L b m A H +
        ENNReal.ofReal (flowLambda L b * flowG L b) * W L b h (4*p*k) ω A H x v) := by
  have hb : 0 < flowB L b := by linarith
  have hf : 0 < factor (flowLambda L b) (flowG L b) (flowB L b) p := by unfold factor; positivity
  have hza : 0 ≤ normalizedVolume L b A := by unfold normalizedVolume; positivity
  unfold mark W
  split_ifs
  · by_cases hy : Y L b A H = ⊤
    · rw [hy, top_add, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hf).ne']
      exact le_top
    have hu := ENNReal.ofReal_le_ofReal (young hd hG hB hp hm
      (show 0 ≤ (Y L b A H).toReal from ENNReal.toReal_nonneg) hza
      (s := (pivotalDist ω x v : ℝ) / clockScale L b / scale L b h) (by positivity) (k := k))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul hf.le,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hd.le, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_pow hza,
        ENNReal.ofReal_one, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hy, ENNReal.ofReal_mul (mul_pos hd hG).le] at hu
    exact hu
  · simp

private theorem marked_bound {h p D E : ℝ} {k m : ℕ}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hz : 0 < zetaReal L b)
    (hG : 0 < flowG L b) (hB : 1/2 ≤ flowB L b) (hn : 0 < clockScale L b)
    (hs : 0 < scale L b h) (hd : 0 < flowLambda L b) (hp : 1 ≤ p) (hm : 4*p ≤ m)
    (hD : 0 ≤ D) (hE : 0 < E)
    (hY : Auxiliary415.pairNum L b (Y L b) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal (6 * flowLambda L b))
    (hc : Auxiliary415.pairNum L b (cost L b m) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal D)
    (hw : S L b (W L b h (4*p*k)) ≤ ENNReal.ofReal (E * (flowG L b)⁻¹)) :
    S L b (fun ω A H x v => Y L b A H * mark L b h k ω A H x v) ≤
      ENNReal.ofReal (factor (flowLambda L b) (flowG L b) (flowB L b) p *
        (flowLambda L b * (6 + D + E))) := by
  let d := flowLambda L b
  let G := flowG L b
  let U := factor d G (flowB L b) p
  have hB' : 0 < flowB L b := by linarith
  have hU : 0 < U := by unfold U d G factor; positivity
  let f := fun A H => Y L b A H + ENNReal.ofReal d * cost L b m A H
  let g := fun ω A H x v => ENNReal.ofReal (d*G) * W L b h (4*p*k) ω A H x v
  refine (S_mono (g := fun ω A H x v => ENNReal.ofReal U * (f A H + g ω A H x v))
    (marked_point hz hG hB hn hs hd hp hm)).trans ?_
  rw [S_mul, S_add hb f g]
  unfold f g
  rw [S_mul, Auxiliary415.pairNum_add hb, Auxiliary415.pairNum_const_mul ENNReal.ofReal_ne_top,
    ENNReal.add_div, mul_div_assoc]
  refine (mul_le_mul_right (add_le_add (add_le_add hY (mul_le_mul_right hc _))
    (mul_le_mul_right hw _)) _).trans_eq ?_
  have hd' : 0 < d := hd
  have hG' : 0 < G := hG
  rw [← ENNReal.ofReal_mul hd'.le, ← ENNReal.ofReal_mul (mul_pos hd' hG').le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hU.le]
  congr 1
  unfold U d G
  field_simp

private theorem mark_triangle {h : ℝ} (k : ℕ)
    (hz : 0 < zetaReal L b) (hn : 0 < clockScale L b) (hs : 0 < scale L b h)
    (ω : Ω) (A H : Set X) (hH : H ∈ clusters ω)
    (x : X) (hx : x ∈ H) (v : X) (hv : v ∈ H) (u : X) (hu : u ∈ H) :
    mark L b h k ω A H x v ≤ ENNReal.ofReal ((2 : ℝ) ^ (k-1)) *
      (mark L b h k ω A H x u + mark L b h k ω A H v u) := by
  obtain ⟨w,rfl⟩ := hH
  have hc := cluster_eq_of_mem hx
  have ht : (pivotalDist ω x v : ℝ) ≤ pivotalDist ω x u + (pivotalDist ω v u : ℝ) := by
    exact_mod_cast Auxiliary532.pivotalDist_triangle (ω := ω) (c₁ := x) (c₂ := v) (y := u)
      (by rwa [hc]) (by rwa [hc])
  let f (x v : X) := (pivotalDist ω x v : ℝ) / clockScale L b / scale L b h
  have hf (x v : X) : 0 ≤ f x v := by unfold f; positivity
  have hd : f x v ≤ f x u + f v u := by
    unfold f
    rw [← add_div, ← add_div]
    gcongr
  have hpow := (pow_le_pow_left₀ (hf x v) hd k).trans (add_pow_le (hf x u) (hf v u) k)
  have ha : 0 ≤ normalizedVolume L b A := by unfold normalizedVolume; positivity
  unfold mark
  split_ifs
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hpow ha).trans_eq (by unfold f; ring)
  · simp

private noncomputable abbrev two (L : ℕ) (b : ℝ≥0) (f : Ω → Set X → Set X → X → X → ℝ≥0∞) :=
  rootBracket L b (fun ω A =>
    ∑' H : {H : Set X // H ∈ clusters ω ∧ H ≠ A},
      ∑' (_ : A) (_ : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
          f ω A H (y 0) (y 1)) / ENNReal.ofReal (flowG L b ^ 2 * chiReal L b ^ 3)

private noncomputable abbrev raw (L : ℕ) (b : ℝ≥0) (h : ℝ) (k : ℕ)
    (ω : Ω) (A H : Set X) (x v : X) :=
  if h/2 < normalizedVolume L b H ∧ normalizedVolume L b H ≤ h then
    ((pivotalDist ω x v).choose k : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L b A / normalizedVolume L b H) else 0

private theorem raw_le {h : ℝ} (k : ℕ) (hh : 0 < h) (hz : 0 < zetaReal L b)
    (hn : 0 < clockScale L b) (hs : 0 < scale L b h) (ω : Ω) (A H : Set X) (x v : X) :
    raw L b h k ω A H x v ≤
      ENNReal.ofReal (2/h * (clockScale L b * scale L b h)^k) * mark L b h k ω A H x v := by
  unfold raw mark
  split
  · next hH =>
    rw [ite_eq_left hH.2, ← ENNReal.ofReal_mul (by positivity)]
    have ha : 0 ≤ normalizedVolume L b A := by unfold normalizedVolume; positivity
    have hZ : 0 < normalizedVolume L b H := by linarith [hH.1]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hch : ((pivotalDist ω x v).choose k : ℝ) ≤ (pivotalDist ω x v : ℝ)^k := by
      exact_mod_cast Nat.choose_le_pow _ _
    calc
      _ ≤ (pivotalDist ω x v : ℝ)^k * (normalizedVolume L b A / (h/2)) := by
          gcongr
          exact hH.1.le
      _ = _ := by
        rw [div_div (pivotalDist ω x v : ℝ), div_pow]
        generalize scale L b h = s at hs ⊢
        field_simp
  · exact zero_le

private theorem raw_two_le {h : ℝ} (k : ℕ) (hh : 0 < h) (hz : 0 < zetaReal L b)
    (hn : 0 < clockScale L b) (hs : 0 < scale L b h) :
    two L b (raw L b h k) ≤ ENNReal.ofReal (2/h * (clockScale L b * scale L b h)^k) *
      two L b (mark L b h k) := by
  unfold two
  rw [← mul_div_assoc, ← Auxiliary532.rb_const_mul L b _ ENNReal.ofReal_ne_top]
  apply ENNReal.div_le_div_right
  apply Auxiliary532.rb_mono
  intro ω A
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun H => tsum_le_tsum fun _ => tsum_le_tsum fun _ =>
    tsum_le_tsum fun _ => tsum_le_tsum fun y => ?_
  dsimp only
  rw [mul_left_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right (raw_le k hh hz hn hs ω A H (y 0) (y 1)) _

private noncomputable abbrev coeff (k : ℕ) (p U : ℝ) :=
  2 * ((2 : ℝ)^(k-1) * 2) * 2^(1/p) * U

private theorem shell_le {p U h : ℝ} {r : ℕ} (hr : 6 ≤ r)
    (hh : 0 < h) (hG : 0 < flowG L b) (hχ : 0 < chiReal L b) (hz : 0 < zetaReal L b)
    (hn : 0 < clockScale L b) (hB : 0 < flowB L b) (hd : 0 < flowLambda L b)
    (hm : S L b (fun ω A H x v => Y L b A H * mark L b h (r-2) ω A H x v) ≤
      ENNReal.ofReal (factor (flowLambda L b) (flowG L b) (flowB L b) p *
        (flowLambda L b * U))) :
    two L b (raw L b h (r-2)) / ENNReal.ofReal (flowLambda L b * clockScale L b ^ (r-2)) ≤
      ENNReal.ofReal (coeff (r-2) p U * flowLambda L b ^ (-1 / p) *
        (flowB L b * flowG L b ^ (-1/4 : ℝ)) ^ (1/p) *
        flowB L b ^ (r-2) * h ^ (((r : ℝ)-4)/2)) := by
  have hs : 0 < scale L b h := by unfold scale; positivity
  have ht := Auxiliary532.core L b _ _ hG hχ _ ENNReal.ofReal_ne_top _
    (mark_triangle (r-2) hz hn hs)
  have he : Real.sqrt h ^ (r-2) = h * h ^ (((r : ℝ)-4)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le, mul_comm h, ← Real.rpow_add_one hh.ne',
      Nat.cast_sub (by omega : 2 ≤ r)]
    push_cast
    congr 1
    ring
  refine (ENNReal.div_le_div_right ((raw_two_le (r-2) hh hz hn hs).trans
    (mul_le_mul_right (ht.trans (mul_le_mul_right hm _)) _)) _).trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  unfold factor scale coeff
  rw [mul_pow (clockScale L b), mul_pow (flowB L b), he]
  field_simp

private noncomputable abbrev sumCoeff (C M c p : ℝ) (k : ℕ) :=
  C * (M * c ^ (-1/4 : ℝ)) ^ (1/p) * M ^ k

private theorem tail {C M c p d B G γ : ℝ} {r : ℕ}
    (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hd' : d ≤ 1)
    (hB : 0 < B) (hM : B ≤ M) (hG : c * d ^ (0.287 : ℝ) ≤ G)
    (hr : 6 ≤ r) (hg : 0 < γ) (hp : 8 / γ ≤ p) (hp' : 1 ≤ p)
    (shell : ℝ → ℝ≥0∞)
    (bound : ∀ h > (0 : ℝ), shell h ≤ ENNReal.ofReal (C * d ^ (-1/p) *
      (B * G ^ (-1/4 : ℝ)) ^ (1/p) * B ^ (r-2) * h ^ (((r : ℝ)-4)/2))) :
    (∑' j : ℕ, shell ((2 : ℝ)^(-(j : ℤ)) * d^γ)) ≤
      ENNReal.ofReal (2 * sumCoeff C M c p (r-2) * d ^ (γ/5)) := by
  have hM' := hB.trans_le hM
  have hp0 : 0 < p := by linarith
  have hdc : c * d ≤ G := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hG
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num : (0.287:ℝ) ≤ 1)
  have hG' : 0 < G := (mul_pos hc hd).trans_le hdc
  have he : d ^ (-1/p + (-1/4)*(1/p) + γ) ≤ d ^ (γ/5) := by
    apply Real.rpow_le_rpow_of_exponent_ge hd hd'
    have h8 := (div_le_iff₀ hg).mp hp
    field_simp
    nlinarith
  have hR : 1 ≤ ((r : ℝ)-4)/2 := by
    have : (6 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  let K := sumCoeff C M c p (r-2)
  have hK : 0 < K := by unfold K sumCoeff; positivity
  have term (j : ℕ) : shell ((2 : ℝ)^(-(j : ℤ)) * d^γ) ≤
      ENNReal.ofReal ((K * d^(γ/5)) * (1/2 : ℝ)^j) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    let t := (1/2 : ℝ)^j
    have ht : 0 < t := by unfold t; positivity
    have ht1 : t * d^γ ≤ 1 := by
      have ht' : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact (mul_le_of_le_one_right ht.le (Real.rpow_le_one hd.le hd' hg.le)).trans ht'
    have hq : (t * d^γ) ^ (((r : ℝ)-4)/2) ≤ t * d^γ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) ht1 hR
    refine (bound (t * d^γ) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * d ^ (-1/p) * (M * (c*d) ^ (-1/4 : ℝ)) ^ (1/p) *
          M ^ (r-2) * (t * d^γ) := by
        have hi := Real.rpow_le_rpow_of_nonpos (mul_pos hc hd) hdc
          (by norm_num : (-1/4 : ℝ) ≤ 0)
        gcongr
      _ = K * d ^ (-1/p + (-1/4)*(1/p) + γ) * t := by
        rw [Real.mul_rpow hc.le hd.le, ← mul_assoc M, Real.mul_rpow (by positivity) (by positivity),
          Real.rpow_add hd, Real.rpow_add hd, Real.rpow_mul hd.le]
        unfold K sumCoeff
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK.le) ht.le
  refine (tsum_le_tsum term).trans_eq ?_
  have h0 : (0 : ℝ) ≤ 1/2 := by norm_num
  have h1 : (1/2 : ℝ) < 1 := by norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    ((summable_geometric_of_lt_one h0 h1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one h0 h1]
  change ENNReal.ofReal _ = ENNReal.ofReal (2 * K * d ^ (γ/5))
  congr 1
  ring

end Auxiliary1297
open Auxiliary1297

set_option linter.unusedVariables false in
/-- The first moment resolves a selecting bond. The shell bound accounts for the inverse closing
volume after removal of its mark. -/
theorem small_closing_cluster_shells_of_inputs
    (h_double_mark_cycle_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r) (g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞),
    let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
          rootBracket L β (fun ω K =>
            ∑' q : cycleTuples r ω K, cycleWeight L q.val *
              (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
            ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
    let contacts := fun
            (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A C v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
          (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    cycle (markVector [0, 0])
        (fun q => g (q 0) (⋃ j : {j : Fin r // j ≠ 0}, q j)) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H _ _ _ y =>
        ENNReal.ofReal (nχ ^ (r - 2))⁻¹ * ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
          ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β H) * g A H))
    (h_pivotal_truncated_exponential_bound : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
    ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : clusterOff U ω u,
          ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
            (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_resolved_two_contact_mass_and_marginal : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let mass := contacts (fun _ _ _ _ _ _ _ => 1)
        mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
          mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧
          ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
            contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (r : ℕ) (hr : 6 ≤ r) (he : Even r)
    (q : ℝ) (hq : 0 ≤ q) (γ' p₀ : ℝ) (hγ' : 0 < γ') (hp : 8 / γ' ≤ p₀)
    (hp₁ : 1 ≤ p₀)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let B := flowB L β
        let G := flowG L β
        let shell := fun h : ℝ =>
          contacts (fun ω A H _ _ _ y =>
            let Z := normalizedVolume L β H
            if h / 2 < Z ∧ Z ≤ h then
              ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
                ENNReal.ofReal (normalizedVolume L β A / Z) else 0) /
              ENNReal.ofReal (lam * nχ ^ (r - 2))
        (∀ h > (0 : ℝ),
          rootBracket L β (fun ω A =>
            ∑' H : {H : Set (Fin 6 → ℤ) // H ∈ clusters ω ∧ H ≠ A},
              if normalizedVolume L β H ≤ h then
                (A.encard : ℝ≥0∞) * ∑' (x : A) (y : H.val) (v : H.val),
                  ENNReal.ofReal (interaction L (y.val - x.val) *
                    ((pivotalDist ω y v : ℝ) / nχ) ^ q) else 0) /
              ENNReal.ofReal (G * chiReal L β ^ 2) ≤ ENNReal.ofReal (C * G⁻¹ * (B * Real.sqrt h) ^ q)
          ∧ shell h ≤ ENNReal.ofReal (C * lam ^ (-1 / p₀) * (B * G ^ (-1 / 4 : ℝ)) ^ (1 / p₀) *
              B ^ (r - 2) * h ^ (((r : ℝ) - 4) / 2))) ∧
        (∑' j : ℕ, shell ((2 : ℝ) ^ (-(j : ℤ)) * lam ^ γ')) ≤
          ENNReal.ofReal (C * lam ^ (γ' / 5)) := by
  -- Switching identifies the use of the shell in the cycle formula, but
  -- this statement already gives its contact representation. The stronger
  -- pair tail input needs a smaller tolerance, so use pair_cost instead.
  
  clear h_double_mark_cycle_switching h_joining_pair_moments_and_power_tails h_moment_generator he
  have hp0 : 0 < p₀ := by linarith
  let m := ⌈4*p₀⌉₊
  have hm : 4*p₀ ≤ m := Nat.le_ceil _
  obtain ⟨D,hD,N,hcost⟩ := pair_cost m δ M c₀ K K' hc₀ hc₁
  obtain ⟨Q,hQ,hfirst⟩ := single_bound q hq
  obtain ⟨E,hE,hhigh⟩ := single_bound (4*p₀*((r-2 : ℕ) : ℝ)) (by positivity)
  obtain ⟨c,hc,_,_,_,_,_,_,Nw,window⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₁
  obtain ⟨Ny,contacts_bound⟩ := h_resolved_two_contact_mass_and_marginal δ M c₀ K K' hc₀ hc₁
  let U := coeff (r-2) p₀ (6 + D + E)
  have hU : 0 < U := by unfold U coeff; positivity
  let V := 2 * sumCoeff U M c p₀ (r-2)
  let C := max Q (max U V)
  have hCQ : Q ≤ C := le_max_left _ _
  have hCU : U ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCV : V ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hQ.trans_le hCQ,N+Nw+Ny+⌈c₀⁻¹⌉₊+1,?_⟩
  intro L hL T hist b hb hs ht contacts n d B G shell
  have hL1 : 1 ≤ L := by omega
  have hG : 0 < G := Auxiliary226.flow_pos hL1 hb
  have hχ := Auxiliary214.chiReal_pos' hb
  have hz := Auxiliary214.zetaReal_pos' hb
  obtain ⟨hd,hd'⟩ := Auxiliary242.lambda_le_one hL1 (by omega) hist hb hs ht
  have half : entryS0 L / 2 ≤ flowTime L b := by linarith [Auxiliary269.one_le_entryS0 hL1]
  obtain ⟨hb1,_,_,hg,hv,_⟩ := (window L (by omega) T hist).2.2 b hb half ht
  have hb0 : 0 < (b : ℝ) := by linarith
  have hn : 0 < clockScale L b := div_pos (mul_pos hG hχ) (Auxiliary529.switchingFactor_pos L b hL1 hb0)
  have hB : 1/2 ≤ B := by
    apply hb1.trans
    rw [show B = Real.sqrt (flowV L b) / G from rfl, le_div_iff₀ hG]
    rw [← mul_pow] at hv
    exact Real.le_sqrt_of_sq_le hv
  have hB' : 0 < B := by linarith
  have hM : B ≤ M := (hist.1.2.2.2 b b.coe_nonneg (by simpa) half ht).2.2.2.2
  have hY : Auxiliary415.pairNum L b (Y L b) / ENNReal.ofReal (G * chiReal L b ^ 2) ≤
      ENNReal.ofReal (6 * d) := by
    obtain ⟨_,hmass,hmarg⟩ := contacts_bound L (by omega) T hist b hb hs ht
    have heq := hmarg (fun _ _ => 1)
    simp only [mul_one] at heq hmass
    exact heq.symm.trans_le hmass
  have cond := fun A => h_cluster_conditioning_indep L b A 0
  have pivot := h_pivotal_truncated_exponential_bound L hL1 b (by exact_mod_cast hb0)
  have hcst := hcost L (by omega) T hist b hb hs ht
  have hscale (h : ℝ) (hh : 0 < h) : 0 < scale L b h := mul_pos hB' (Real.sqrt_pos.mpr hh)
  have bound (h : ℝ) (hh : 0 < h) :
      shell h ≤ ENNReal.ofReal (U * d ^ (-1/p₀) * (B * G ^ (-1/4 : ℝ)) ^ (1/p₀) *
        B ^ (r-2) * h ^ (((r : ℝ)-4)/2)) := by
    have hh' := hscale h hh
    have hw := hhigh hL1 hb hb1 cond pivot h hh
    have hu := marked_bound hb hz hG hB hn hh' hd hp₁ hm hD hE hY hcst hw
    exact shell_le hr hh hG hχ hz hn hB' hd hu
  constructor
  · intro h hh
    constructor
    · refine (Auxiliary1297.first (hscale h hh) hn (hfirst hL1 hb hb1 cond pivot h hh)).trans ?_
      change ENNReal.ofReal (Q * G⁻¹ * (B * Real.sqrt h) ^ q) ≤ _
      gcongr
    · refine (bound h hh).trans ?_
      gcongr
  · refine (tail hU hc hd hd' hB' hM hg hr hγ' hp hp₁ shell bound).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCV (by positivity))

end Z6
