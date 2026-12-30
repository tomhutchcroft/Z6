module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec6
public import Z6.Proofs.CycleGeneratorChordBoundAux
public import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
public import Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.FixedPathChordTwoContactReductionAux
import all Z6.Proofs.FixedPathChordTwoContactReduction
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux3
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.FiniteRankPathDeficitCrudeAndWeightedBoundsAux
import Z6.Spatial.PivotalPathSwitchingAux
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import all Z6.Proofs.VolumeWeightedTwoEndDeficitBound
import Z6.Proofs.SecondTwoEndDeficitPairMeanAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux
import Z6.Evolution.FirstSecondAttachRateBounds
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.SwitchingLemma
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import all Z6.Proofs.JoiningPairRateMoment
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux3

/-!
# Chord estimate for the phased path remainder

The pointwise inputs are the first loss bound, the second merger-rate moment and finitely many
normalized volume and pivotal moments.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate BigOperators

namespace Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Chord

noncomputable section
open Auxiliary556 Auxiliary537
variable {L n k : ℕ} {β : ℝ≥0}

@[expose] def tailFactor (r k : ℕ) : ℝ :=
  ((4 : ℝ) ^ r * 2) ^ 2 * 2 ^ k

private theorem tail_poly (r k : ℕ) (u v w x y t : ℝ≥0∞) (a : Bool)
    (h : 1 ≤ x + y) (ht : 1 ≤ (x + y) ^ k * t) :
    let q := 2 * r + 2 + k
    w * ((1 + x + y) ^ r * Auxiliary367.label a u v) ≤
      w ^ 2 + (u ^ q + v ^ q + (y ^ q + x ^ q)) * (ENNReal.ofReal (tailFactor r k) * t) := by
  intro q
  let M := max (max u v) (max y x)
  have hu : u ≤ M := le_max_of_le_left (le_max_left _ _)
  have hv : v ≤ M := le_max_of_le_left (le_max_right _ _)
  have hx : x ≤ M := le_max_of_le_right (le_max_right _ _)
  have hy : y ≤ M := le_max_of_le_right (le_max_left _ _)
  have hs : x + y ≤ M * 2 := by rw [mul_two]; exact add_le_add hx hy
  have ha : Auxiliary367.label a u v ≤ M * 2 := by
    cases a
    · exact h.trans hs
    rw [mul_two]
    exact add_le_add hu hv
  have he : 1 + x + y ≤ M * 4 := by
    rw [add_assoc]
    exact (add_le_add (h.trans hs) hs).trans_eq (by ring)
  have hm : M ^ q ≤ u ^ q + v ^ q + (y ^ q + x ^ q) := by
    have eq (a b : ℝ≥0∞) : max a b ^ q = max (a ^ q) (b ^ q) :=
      (show Monotone (fun a : ℝ≥0∞ => a ^ q) from fun _ _ h => pow_le_pow_left₀ zero_le h q).map_max
    simp only [M, eq, max_le_iff]
    exact ⟨⟨le_self_add.trans le_self_add, le_add_self.trans le_self_add⟩,
      le_self_add.trans le_add_self, le_add_self.trans le_add_self⟩
  refine (Auxiliary416.mul_le_sq_add_sq _ _).trans (add_le_add le_rfl ?_)
  refine (le_mul_of_one_le_right zero_le ht).trans ?_
  refine (mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' (pow_le_pow_left₀ zero_le he r) ha) 2)
    (mul_le_mul_left (pow_le_pow_left₀ zero_le hs k) t)).trans ?_
  have hfactor : ((M * 4) ^ r * (M * 2)) ^ 2 * ((M * 2) ^ k * t) =
      M ^ q * (ENNReal.ofReal (tailFactor r k) * t) := by
    unfold tailFactor
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity : 0 ≤ (4 : ℝ) ^ r * 2),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : 0 ≤ (4 : ℝ)),
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num only [ENNReal.ofReal_ofNat]
    simp only [mul_pow, ← mul_assoc]
    rw [show q = r * 2 + 2 + k by unfold q; omega, pow_add, pow_add, pow_mul]
    ring
  rw [hfactor]
  exact mul_le_mul_left hm _
 
private def pv (L : ℕ) (β : ℝ≥0) (q : ℕ) (ω : Ω) (A B : Set Site) :=
  Auxiliary367.oneRow L A B (fun y w => Auxiliary367.dist (clockScale L β) ω y w ^ q)

-- Mass transport exchanges the two pivotal marginals without an independence assumption.
private theorem swapped (hb : (β : ℝ≥0∞) < criticalIntensity L) (q : ℕ) :
    Auxiliary367.rows L β (fun ω A B => pv L β q ω A B + pv L β q ω B A) =
      Auxiliary367.rows L β (pv L β q) + Auxiliary367.rows L β (pv L β q) := by
  have hm (A B : Set Site) : Measurable fun ω => pv L β q ω A B := by
    refine Measurable.const_mul (Measurable.tsum fun _ => Measurable.tsum fun y =>
      Measurable.const_mul (Measurable.tsum fun w => ?_) _) _
    exact (measurable_of_countable (fun k : ℕ => ENNReal.ofReal ((k : ℝ) / clockScale L β)^q)).comp
      (Auxiliary107.pivotalDist_measurable _ _)
  rw [rows_plus hb _ _ hm]
  refine congrArg (_ + ·) (Auxiliary538.pair_mt hb (pv L β q) ?_ (fun _ _ => hm _ _)).symm
  intro z ω A B
  let e (D : Set Site) := Equiv.Set.image (· + z) D (add_left_injective z)
  have he (D : Set Site) (x : D) : (e D x).val = x.val + z := rfl
  unfold pv Auxiliary367.oneRow Auxiliary367.size
  rw [(add_left_injective z).encard_image,← (e A).tsum_eq]
  congr 1
  refine tsum_congr fun x => ?_
  rw [← (e B).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [← (e B).tsum_eq]
  simp only [he,Auxiliary367.dist,Auxiliary367.J,add_sub_add_right_eq_sub,Auxiliary533.pivotal_shift]

private theorem one_y (L : ℕ) (A B : Set Site) (f : Site → Site → ℝ≥0∞) :
    one L A B (fun _ c _ y => f y c) = Auxiliary367.oneRow L A B f := by
  unfold one Auxiliary367.oneRow Auxiliary367.size
  rw [ENNReal.tsum_set_const,tsum_comm]
  congr 1
  exact tsum_congr fun _ => by rw [tsum_comm]; simp only [ENNReal.tsum_mul_left]

private theorem one_x (L : ℕ) (A B : Set Site) (f : Site → Site → ℝ≥0∞) :
    one L A B (fun b _ x _ => f x b) = Auxiliary367.oneRow L B A f := by
  rw [← one_y]
  unfold one
  rw [tsum_comm]
  refine tsum_congr fun _ => tsum_congr fun _ => ?_
  rw [tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by
    unfold Auxiliary367.J
    rw [← Bridge.interaction_neg L (y.val-x.val), neg_sub]

private def zpair (L : ℕ) (β : ℝ≥0) (q : ℕ) (A B : Set Site) :=
  Auxiliary367.Z (zetaReal L β) A ^ q + Auxiliary367.Z (zetaReal L β) B ^ q

private theorem high_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hz : 0 < zetaReal L β) (hn : 0 < clockScale L β)
    (n k : ℕ) (m : ℕ+) (a : Bool) (hm : m = 1 ∨ m = 2 ∧ a = false)
    {R t : ℝ} (hr : 1 ≤ R) (_ht : 0 < t) (ht' : 1 ≤ R^k*t) :
    let q := 2 * (n - 2) + 2 + k
    two L β (high L β n m a R) ≤
      (Auxiliary367.pairs L β (fun A B => Y L β A B ^ 2) +
        (Auxiliary367.pairs L β (zpair L β q) + (Auxiliary367.singlePow L β q + Auxiliary367.singlePow L β q)) *
          ENNReal.ofReal (tailFactor (n - 2) k * t)) *
        ENNReal.ofReal (flowG L β ^ 2)⁻¹ := by
  intro q
  let p := pv L β q
  let s := ENNReal.ofReal (tailFactor (n - 2) k * t)
  let g := fun A B => zpair L β q A B
  let G := fun A B => Auxiliary367.size A * Auxiliary367.size B * mergeRate L A B * g A B
  let W := fun A B => Auxiliary367.size A * Auxiliary367.size B * mergeRate L A B * Y L β A B ^ 2
  let H := fun ω A B => W A B + (G A B + (p ω A B + p ω B A)) * s
  have hGsum : Auxiliary367.rows L β (fun ω A B => G A B + (p ω A B + p ω B A)) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      Auxiliary367.pairs L β (zpair L β q) + (Auxiliary367.singlePow L β q + Auxiliary367.singlePow L β q) := by
    unfold p
    rw [Auxiliary367.rows_add hb G, swapped hb, ENNReal.add_div, ENNReal.add_div]
    rfl
  have he : Auxiliary367.rows L β H / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      Auxiliary367.pairs L β (fun A B => Y L β A B ^ 2) +
        (Auxiliary367.pairs L β (zpair L β q) + (Auxiliary367.singlePow L β q + Auxiliary367.singlePow L β q)) * s := by
    unfold H
    rw [Auxiliary367.rows_add hb W, Auxiliary367.rows_mul _ ENNReal.ofReal_ne_top, ENNReal.add_div,
      ENNReal.mul_div_right_comm, hGsum]
    rfl
  rw [← he, two_eq hg (chiReal_pos (by simpa using hb))]
  apply avg_le hb _ H ENNReal.ofReal_ne_top
  intro ω A B
  let D := Auxiliary367.dist (clockScale L β) ω
  let T := ENNReal.ofReal (flowG L β ^ 2)⁻¹
  have hsc (f : Site → Site → Site → Site → ℝ≥0∞) (a : ℝ≥0∞) :
      one L A B (fun b c x y => f b c x y * a) = one L A B f * a := by
    simp only [one, ← mul_assoc, ENNReal.tsum_mul_right]
  have hadd (f f' : Site → Site → Site → Site → ℝ≥0∞) :
      one L A B (fun b c x y => f b c x y + f' b c x y) = one L A B f + one L A B f' := by
    simp only [one,mul_add,tsum_add]
  have e : one L A B (fun b c x y => (Y L β A B ^ 2 +
      (g A B + (D y c ^ q + D x b ^ q)) * s) * T) = H ω A B * T := by
    rw [hsc, hadd _ (fun b c x y => (g A B + (D y c ^ q + D x b ^ q)) * s),
      hsc, hadd _ (fun b c x y => D y c ^ q + D x b ^ q),
      hadd (fun _ c _ y => D y c ^ q) (fun b _ x _ => D x b ^ q), one_y _ _ _ (fun _ _ => g A B),
      Auxiliary367.one_const, one_y _ _ _ (fun _ _ => Y L β A B ^ 2), Auxiliary367.one_const,
      one_y _ _ _ (fun y c => D y c ^ q),one_x _ _ _ (fun x b => D x b ^ q)]
    rfl
  refine le_trans ?_ e.le
  refine tsum_le_tsum fun b => tsum_le_tsum fun c => tsum_le_tsum fun x => tsum_le_tsum fun y =>
    mul_le_mul_right ?_ _
  dsimp only [high]
  split
  next h =>
    have hd : 0 ≤ dst L β ω b c x y := by unfold dst; positivity
    have hd' : ENNReal.ofReal (dst L β ω b c x y) = D x b + D y c := by
      unfold dst D Auxiliary367.dist
      rw [Nat.cast_add,add_div,ENNReal.ofReal_add (by positivity) (by positivity)]
    have hr' : ENNReal.ofReal R ≤ D x b + D y c := hd' ▸ ENNReal.ofReal_le_ofReal h.le
    have h1 := (ENNReal.one_le_ofReal.mpr hr).trans hr'
    have h2 : 1 ≤ (D x b + D y c)^k * ENNReal.ofReal t := by
      have h0 : 0 ≤ R := by linarith
      have hh := ENNReal.one_le_ofReal.mpr ht'
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow h0] at hh
      exact hh.trans (mul_le_mul_left (pow_le_pow_left₀ zero_le hr' _) _)
    have hw : 0 ≤ wt L β a A B := by unfold wt normalizedVolume; split <;> positivity
    have hw' : ENNReal.ofReal (wt L β a A B) =
        Auxiliary367.label a (Auxiliary367.Z (zetaReal L β) A) (Auxiliary367.Z (zetaReal L β) B) := by
      cases a <;> simp [wt,Auxiliary367.label, normalizedVolume, Auxiliary367.Z,Auxiliary367.size]
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos hz,
        ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    simp only [density,finLift_coe]
    rw [ENNReal.ofReal_mul' hw, ENNReal.ofReal_mul' (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_add zero_le_one hd,hd',
      ENNReal.ofReal_one,← add_assoc,hw',mul_assoc, mul_left_comm]
    have hpoly := tail_poly (n - 2) k (Auxiliary367.Z (zetaReal L β) A)
      (Auxiliary367.Z (zetaReal L β) B) (Y L β A B) (D x b) (D y c) (ENNReal.ofReal t) a h1 h2
    have hs : ENNReal.ofReal (tailFactor (n - 2) k) * ENNReal.ofReal t = s := by
      rw [← ENNReal.ofReal_mul (by unfold tailFactor; positivity)]
    rw [hs] at hpoly
    have hmon := mul_le_mul'
      (ENNReal.ofReal_le_ofReal (ends_le hL hb m (hm.imp_right And.left) (A ∪ B) b c)) hpoly
    refine le_trans ?_ (hmon.trans_eq ?_)
    · exact le_of_eq (by ac_rfl)
    · unfold g zpair q T
      ac_rfl
  simp

/-- Uniform scalar coefficient after resolving the chord into one retained contact
and the extra contact. The same coefficient applies to each position pair. -/
@[expose] def chordCoeff (n k : ℕ) (c₀ Cp C₀ D : ℝ) : ℝ :=
  (Cp * 2 ^ (n - 2) + (C₀ + (3 * D) * tailFactor (n - 2) k) / c₀ ^ 2) / c₀

private theorem chordCoeff_nonneg (n k : ℕ) {c₀ Cp C₀ D : ℝ} (hc₀ : 0 < c₀)
    (hCp : 0 ≤ Cp) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) :
    0 ≤ chordCoeff n k c₀ Cp C₀ D := by
  unfold chordCoeff tailFactor
  positivity

private theorem chord_at_bound [NeZero n] (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ₀ : 0 < β) (hs : Auxiliary556.Switch L β)
    {c₀ Cp C₀ D j α : ℝ} (hc₀ : 0 < c₀) (hCp : 0 ≤ Cp) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D)
    (hG : c₀ ≤ flowG L β) (hlam : c₀ * j ≤ flowLambda L β)
    (hj : 0 < j) (hj₁ : j ≤ 1) (hα : 0 ≤ α) (ha : α * (n - 2 : ℕ) ≤ 1 / 4000)
    (k : ℕ) (hk : 2 ≤ α * (k : ℝ))
    (hpair : Auxiliary367.pairs L β (Auxiliary536.weightedPair L β) ≤ ENNReal.ofReal (Cp * j ^ (1 + 1 / 1000 : ℝ)))
    (hY : Auxiliary367.pairs L β (fun A B => Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 2) ≤
        ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)))
    (hvol : Auxiliary367.pairs L β (fun A B => Auxiliary367.Z (zetaReal L β) A ^ (2 * (n - 2) + 2 + k) +
        Auxiliary367.Z (zetaReal L β) B ^ (2 * (n - 2) + 2 + k)) ≤ ENNReal.ofReal D)
    (hpiv : Auxiliary367.singlePow L β (2 * (n - 2) + 2 + k) ≤ ENNReal.ofReal D)
    (m : ℕ+) (a : Bool) (hm : m = 1 ∨ m = 2 ∧ a = false) (u v i : Fin n) (huv : u < v) :
    let ζ := zetaReal L β
    let weight := if a then (fun A : Fin n → Finset Site => ((A i).card : ℝ≥0∞)) else fun _ => 1
    let extraVolume := ζ ^ ((m : ℕ) - 1) * if a then ζ else 1
    Auxiliary536.chordAt L β u v m weight ≤ ENNReal.ofReal
      (chordCoeff n k c₀ Cp C₀ D * flowG L β * chiReal L β *
        cycleUnitU L β (n + 1) * j ^ (1 / 4000 : ℝ) * extraVolume) := by
  intro ζ weight extraVolume
  let G := flowG L β
  let χ := chiReal L β
  have hg : 0 < G := hc₀.trans_le hG
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal
    (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L))
  have hsw : 0 < switchingFactor L β :=
    div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (NNReal.coe_pos.mpr hβ₀) (entryJ_pos hL))))
  have hn : 0 < clockScale L β := div_pos (mul_pos hg hχ) hsw
  let R := j ^ (-α)
  have hR : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj₁ (neg_nonpos.mpr hα)
  have ht : 1 ≤ R ^ k * j ^ (2 : ℝ) := by
    unfold R
    rw [← Real.rpow_mul_natCast hj.le, ← Real.rpow_add hj]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj₁ (by linarith)
  have hlo := (low_bound hβ hg hζ hn n m a hm hR).trans (mul_le_mul_left hpair _)
  have hlob : two L β (low L β n m a R) ≤
      ENNReal.ofReal ((Cp * 2 ^ (n - 2)) * j ^ (1 + 1 / 4000 : ℝ)) := by
    refine hlo.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [R]
    rw [mul_pow, ← Real.rpow_mul_natCast hj.le, mul_mul_mul_comm, ← Real.rpow_add hj]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by linarith))
      (by positivity)
  have hhi := high_bound hL hβ hg hζ hn n k m a hm hR (Real.rpow_pos_of_pos hj _) ht
  have hhib : two L β (high L β n m a R) ≤
      ENNReal.ofReal (((C₀ + (3 * D) * tailFactor (n - 2) k) / c₀ ^ 2) *
        j ^ (1 + 1 / 4000 : ℝ)) := by
    refine hhi.trans ((mul_le_mul'
      (add_le_add hY (mul_le_mul_left (add_le_add hvol (add_le_add hpiv hpiv)) _))
      (ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos hc₀ _) (pow_le_pow_left₀ hc₀.le hG _)))).trans ?_)
    have hf : 0 ≤ tailFactor (n - 2) k := by unfold tailFactor; positivity
    rw [← ENNReal.ofReal_add hD hD, ← ENNReal.ofReal_add hD (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := Real.rpow_le_rpow_of_exponent_ge hj hj₁
      (by norm_num : (1 + 1 / 4000 : ℝ) ≤ 1 + 1 / 250)
    have h2 := Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num : (1 + 1 / 4000 : ℝ) ≤ 2)
    calc
      _ ≤ (C₀ * j ^ (1 + 1 / 4000 : ℝ) +
          (D + (D + D)) * (tailFactor (n - 2) k * j ^ (1 + 1 / 4000 : ℝ))) * (c₀ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h1 hC₀)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hf) (by positivity))) (by positivity)
      _ = _ := by ring
  have hf : 0 ≤ tailFactor (n - 2) k := by unfold tailFactor; positivity
  have htest : two L β (density L β n m a) ≤ ENNReal.ofReal
      ((c₀ * chordCoeff n k c₀ Cp C₀ D) * j ^ (1 + 1 / 4000 : ℝ)) := by
    rw [split_two hβ n m a R]
    refine (add_le_add hlob hhib).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold chordCoeff
    field_simp
  have he : Auxiliary537.extra ζ m a = extraVolume := rfl
  have hw : Auxiliary537.tag i a = weight := by cases a <;> rfl
  have h := chord_le hs hβ hg hsw m a u v i huv
  rw [he, hw] at h
  change Auxiliary537.chord L β u v m weight ≤ _ at h
  change Auxiliary537.chord L β u v m weight ≤ _
  refine (h.trans (mul_le_mul_right htest _)).trans ?_
  rw [← ENNReal.ofReal_mul (by unfold N extraVolume; split <;> positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hB := chordCoeff_nonneg n k hc₀ hCp hC₀ hD
  have hE : 0 ≤ extraVolume := by unfold extraVolume; split <;> positivity
  have hN : 0 ≤ N L β n := by unfold N; positivity
  have heq : G * χ * cycleUnitU L β (n + 1) = N L β n * flowLambda L β := by
    unfold cycleUnitU N G χ
    rw [mul_pow, pow_add, pow_add, pow_add, pow_add]
    ring
  change N L β n * extraVolume * ((c₀ * chordCoeff n k c₀ Cp C₀ D) *
    j ^ (1 + 1 / 4000 : ℝ)) ≤ chordCoeff n k c₀ Cp C₀ D * G * χ *
      cycleUnitU L β (n + 1) * j ^ (1 / 4000 : ℝ) * extraVolume
  rw [mul_assoc (chordCoeff n k c₀ Cp C₀ D) G χ, mul_assoc _ (G * χ),
    heq, Real.rpow_add hj, Real.rpow_one]
  calc
    _ = (N L β n * extraVolume * chordCoeff n k c₀ Cp C₀ D * j ^ (1 / 4000 : ℝ)) * (c₀ * j) := by ring
    _ ≤ (N L β n * extraVolume * chordCoeff n k c₀ Cp C₀ D * j ^ (1 / 4000 : ℝ)) * flowLambda L β :=
      mul_le_mul_of_nonneg_left hlam (by positivity)
    _ = _ := by ring

private def eps : ℝ := 1 / 16000

private theorem aux36_md_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hGc : c₀ ≤ flowG L β)
    (m : ℕ+) (hm : m = 1 ∨ m = 2) (A F : Set Site)
    (hdis : Disjoint A F) (hA : A.Nonempty) (hF : F.Nonempty) :
    Auxiliary536.pairDeficit L β m A F ≤ ENNReal.ofReal (c₀⁻¹ ^ 2) := by
  have hG := hc₀.trans_le hGc
  have hsup (A : Finset Site) (r : ℕ+) (hr : r = 1 ∨ r = 2) :
      attachRate L β r A ≤ c₀⁻¹ := by
    by_cases ha : A.Nonempty
    · have h := first_second_attach_rate_bounds_of_inputs
        (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hβ A ha
      refine le_trans ?_ (inv_anti₀ hc₀ hGc)
      rcases hr with rfl | rfl
      · exact h.1
      · exact h.2.2
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
      simp only [attachRate, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, div_zero]
      positivity
  refine Auxiliary1298.lift_le m (fun _ _ => ENNReal.ofReal (c₀⁻¹ ^ 2))
    (fun A F _ _ _ => Auxiliary533.pair_le hL hβ A F m hm) (fun A F => ?_) A F hdis hA hF
  rw [sq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (hsup A 1 (Or.inl rfl)) (hsup F m hm)
    (Auxiliary1298.rate_nonneg hG F _) (by positivity))

private theorem second_mean_bound {L J : ℕ} {β : ℝ≥0} {Cmom Cpiv : ℕ → ℝ}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ P j : ℝ} (hc₀ : 0 < c₀) (hGc : c₀ ≤ flowG L β)
    (hP : 0 ≤ P) (hj : 0 < j) (hj₁ : j ≤ 1)
    (hm : MomentBounds L β J Cmom Cpiv) (k : ℕ) (hk : 1 ≤ eps * (k : ℝ)) (hJ : k + 2 ≤ J)
    (hfirst : pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal (P * j ^ (1 - eps))) :
    pair L β (Auxiliary536.pairDeficit L β 2) ≤
      ENNReal.ofReal ((2 * P + |Cmom (k + 2)| * c₀⁻¹ ^ 2) * j ^ (1 - 2 * eps)) := by
  have hG := hc₀.trans_le hGc
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb)
  let t := j ^ (-eps)
  let V := |Cmom (k + 2)|
  have ht : 0 < t := Real.rpow_pos_of_pos hj _
  have hV : (volumeMoment L β (k + 2)).toReal ≤ V * (chiReal L β * zetaReal L β ^ (k + 1)) := by
    have h := hm.volume (k + 2) (by omega) hJ
    rw [show k + 2 - 1 = k + 1 by omega] at h
    exact ((div_le_iff₀ (mul_pos hχ (pow_pos hζ _))).mp h).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  let B := V * (flowG L β ^ 2)⁻¹ * t ^ (-(k : ℤ))
  have hpt (A F : Set Site) :
      Auxiliary536.pairDeficit L β 2 A F ≤ ENNReal.ofReal (2 * t) * Auxiliary536.pairDeficit L β 1 A F + ENNReal.ofReal B := by
    by_cases ha : A.Finite
    · by_cases hf : F.Finite
      · obtain ⟨A', rfl⟩ := ha.exists_finset_coe
        obtain ⟨F', rfl⟩ := hf.exists_finset_coe
        simp only [Auxiliary536.pairDeficit, finLift_coe]
        by_cases hA : A'.Nonempty
        · by_cases hF : F'.Nonempty
          · refine (ENNReal.ofReal_le_ofReal
              (Auxiliary534.clock_pair_bound hβ hζ A' F' hA hF t ht k V (abs_nonneg _) hV)).trans ?_
            refine ENNReal.ofReal_add_le.trans ?_
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * t)]
          · simp [Finset.not_nonempty_iff_eq_empty.mp hF, clockPairDeficit]
        · simp [Finset.not_nonempty_iff_eq_empty.mp hA, clockPairDeficit]
      · simp [Auxiliary536.pairDeficit, finLift, hf]
    · simp [Auxiliary536.pairDeficit, finLift, ha]
  have hmono : pair L β (Auxiliary536.pairDeficit L β 2) ≤ pair L β (fun A F =>
      ENNReal.ofReal (2 * t) * Auxiliary536.pairDeficit L β 1 A F + ENNReal.ofReal B * 1) := by
    unfold pair
    exact Auxiliary282.pairE_mono_on fun ω F _ _ => by simpa only [mul_one] using hpt (cluster ω 0) F
  have hone : pair L β (fun _ _ => 1) ≤ 1 := Auxiliary2963.pair_one_le hL hβ
  refine hmono.trans ?_
  rw [pair_add hβ, pair_mul _ _ _ ENNReal.ofReal_ne_top, pair_mul _ _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right hfirst _) (mul_le_mul_right hone _)).trans ?_
  rw [mul_one, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * t),
    ← ENNReal.ofReal_add (by positivity) (by unfold B V; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hfirstterm : 2 * t * (P * j ^ (1 - eps)) = 2 * P * j ^ (1 - 2 * eps) := by
    dsimp only [t]
    rw [mul_mul_mul_comm, ← Real.rpow_add hj]
    congr 2
    ring
  rw [hfirstterm, add_mul]
  apply add_le_add_right
  unfold B V t
  rw [← Real.rpow_intCast, ← Real.rpow_mul hj.le,
    show -eps * (↑(-(k : ℤ)) : ℝ) = eps * (k : ℝ) by push_cast; ring,
    ← inv_pow]
  refine mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc₀ hGc) _)
      (abs_nonneg _))
    (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by unfold eps at *; linarith))
    (by positivity) (by positivity)

private theorem capped_pair_cs {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ C₀ D j : ℝ} (hc₀ : 0 < c₀) (hG : c₀ ≤ flowG L β)
    (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hj : 0 < j) (hj₁ : j ≤ 1)
    (hY : pair L β (fun A F => Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A F ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)))
    (m : ℕ+) (hm : m = 1 ∨ m = 2)
    (hmean : pair L β (Auxiliary536.pairDeficit L β m) ≤ ENNReal.ofReal (D * j ^ (1 - 2 * eps))) :
    let Y := Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β))
    let K := (c₀⁻¹ ^ 2 * C₀ * D) ^ (1 / 2 : ℝ)
    ENNReal.ofReal (j ^ (-eps)) * pair L β (fun A F => Y A F * Auxiliary536.pairDeficit L β m A F) ≤
      ENNReal.ofReal (K * j ^ (1 + 1 / 1000 : ℝ)) := by
  intro Y K
  let W := ENNReal.ofReal (c₀⁻¹ ^ 2)
  let d := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  have hX : pair L β (fun A F => Y A F ^ 2 * W) ≤
      ENNReal.ofReal (c₀⁻¹ ^ 2 * (C₀ * j ^ (1 + 1 / 250 : ℝ))) := by
    simp only [mul_comm _ W, pair_mul _ _ W ENNReal.ofReal_ne_top, W,
      ENNReal.ofReal_mul (by positivity : 0 ≤ c₀⁻¹ ^ 2)]
    exact mul_le_mul_right hY _
  have h := Auxiliary1298.weighted_cs hβ d Y (fun _ _ => W) (Auxiliary536.pairDeficit L β m)
      (fun _ _ => ENNReal.ofReal_ne_top) (aux36_md_le hL hβ hc₀ hG m hm)
      (hX.trans_lt ENNReal.ofReal_lt_top).ne (hmean.trans_lt ENNReal.ofReal_lt_top).ne
  refine (mul_le_mul_right (h.trans (ENNReal.rpow_le_rpow (mul_le_mul' hX hmean)
    (by norm_num : (0 : ℝ) ≤ 1 / 2))) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : (c₀⁻¹ ^ 2 * (C₀ * j ^ (1 + 1 / 250 : ℝ)) * (D * j ^ (1 - 2 * eps))) =
      (c₀⁻¹ ^ 2 * C₀ * D) * j ^ ((1 + 1 / 250) + (1 - 2 * eps)) := by
    rw [Real.rpow_add hj (1 + 1 / 250) (1 - 2 * eps)]
    ring
  rw [he, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hj.le, mul_left_comm,
    ← Real.rpow_add hj]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj₁
    (by norm_num [eps])) (by positivity)

private theorem tail_excess_le {j : ℝ} (hj : 0 < j) (k : ℕ)
    (u v y B : ℝ≥0∞) :
    Auxiliary1298.excess (ENNReal.ofReal (j ^ (-eps))) B (u + v) y ≤
      B * (y ^ 2 + ENNReal.ofReal (j ^ (eps * k)) * 2 ^ (k + 2) *
        (u ^ (k + 2) + v ^ (k + 2))) := by
  unfold Auxiliary1298.excess
  split_ifs with h
  · let T := ENNReal.ofReal (j ^ (eps * k))
    have he : ENNReal.ofReal (j ^ (-eps)) ^ k * T = 1 := by
      unfold T
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hj.le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hj,
        show -eps * k + eps * k = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    have h1 : 1 ≤ (u + v) ^ k * T := he ▸
      mul_le_mul_left (pow_le_pow_left₀ zero_le h.le k) T
    have h2 : (u + v) ^ 2 ≤ T * (u + v) ^ (k + 2) := by
      refine (le_mul_of_one_le_right zero_le h1).trans_eq ?_
      rw [pow_add]
      ring
    let M := max u v
    have h3 : u + v ≤ 2 * M := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have h4 : M ^ (k + 2) ≤ u ^ (k + 2) + v ^ (k + 2) := by
      rw [(show Monotone (fun x : ℝ≥0∞ => x ^ (k + 2)) from
        fun _ _ h => pow_le_pow_left₀ zero_le h _).map_max]
      exact max_le le_self_add le_add_self
    rw [mul_comm _ B]
    refine mul_le_mul_right ((Auxiliary416.mul_le_sq_add_sq _ _).trans ?_) _
    rw [add_comm ((u + v) ^ 2)]
    refine add_le_add_right ?_ (y ^ 2)
    exact h2.trans ((mul_le_mul_right (pow_le_pow_left₀ zero_le h3 _) _).trans (by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_right h4 _))
  · exact zero_le

private theorem weighted_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c₀ C₀ D V j : ℝ} (hc₀ : 0 < c₀) (hG : c₀ ≤ flowG L β)
    (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hV : 0 ≤ V) (hj : 0 < j) (hj₁ : j ≤ 1)
    (k : ℕ) (hk : 1 + 1 / 1000 ≤ eps * (k : ℝ))
    (hY : pair L β (fun A F => Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A F ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)))
    (hvol : pair L β (fun A F => vol L β A ^ (k + 2) + vol L β F ^ (k + 2)) ≤ ENNReal.ofReal V)
    (h₁ : pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal (D * j ^ (1 - 2 * eps)))
    (h₂ : pair L β (Auxiliary536.pairDeficit L β 2) ≤ ENNReal.ofReal (D * j ^ (1 - 2 * eps))) :
    let K := (c₀⁻¹ ^ 2 * C₀ * D) ^ (1 / 2 : ℝ)
    pair L β (Auxiliary536.weightedPair L β) ≤
      ENNReal.ofReal ((3 * K + c₀⁻¹ ^ 2 * (C₀ + 2 ^ (k + 2) * V)) * j ^ (1 + 1 / 1000 : ℝ)) := by
  intro K
  let Y := Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β))
  let t := ENNReal.ofReal (j ^ (-eps))
  let B := ENNReal.ofReal (c₀⁻¹ ^ 2)
  let T := ENNReal.ofReal (j ^ (eps * k)) * 2 ^ (k + 2)
  have hT : T ≠ ⊤ := by unfold T; finiteness
  have ht : 1 ≤ t := ENNReal.one_le_ofReal.mpr
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj₁ (by norm_num [eps]))
  let Q := ENNReal.ofReal (K * j ^ (1 + 1 / 1000 : ℝ))
  have hm1 : t * pair L β (fun A F => Y A F * Auxiliary536.pairDeficit L β 1 A F) ≤ Q :=
    capped_pair_cs hL hβ hc₀ hG hC₀ hD hj hj₁ hY 1 (Or.inl rfl) h₁
  have hm2 : t * pair L β (fun A F => Y A F * Auxiliary536.pairDeficit L β 2 A F) ≤ Q :=
    capped_pair_cs hL hβ hc₀ hG hC₀ hD hj hj₁ hY 2 (Or.inr rfl) h₂
  let E (A F : Set Site) := Auxiliary1298.excess t B (vol L β A + vol L β F) (Y A F)
  have hpt : pair L β (Auxiliary536.weightedPair L β) ≤ pair L β (fun A F =>
      t * (Y A F * Auxiliary536.pairDeficit L β 1 A F) + t * (Y A F * Auxiliary536.pairDeficit L β 2 A F) +
      t * (Y A F * Auxiliary536.pairDeficit L β 1 A F) + E A F) := by
    unfold pair
    refine Auxiliary282.pairE_mono_on fun ω F hF hne => ?_
    let A := cluster ω 0
    have hFn : F.Nonempty := by
      obtain ⟨x, rfl⟩ := hF
      exact ⟨x, mem_cluster_self ω x⟩
    have ha := aux36_md_le hL hβ hc₀ hG 1 (Or.inl rfl) A F
      (Auxiliary282.pair_disjoint ω F hF hne) ⟨0, mem_cluster_self ω 0⟩ hFn
    have hz : ENNReal.ofReal (normalizedVolume L β A) + ENNReal.ofReal (normalizedVolume L β F) ≤
        vol L β A + vol L β F := add_le_add (Auxiliary1298.volume_le hβ A) (Auxiliary1298.volume_le hβ F)
    exact Auxiliary1298.cap_point ht hz ha
  have htail : pair L β E ≤ ENNReal.ofReal
      (c₀⁻¹ ^ 2 * (C₀ + 2 ^ (k + 2) * V) * j ^ (1 + 1 / 1000 : ℝ)) := by
    have hmono : pair L β E ≤ pair L β (fun A F => B * (Y A F ^ 2 +
        T * (vol L β A ^ (k + 2) + vol L β F ^ (k + 2)))) := by
      unfold pair
      exact Auxiliary282.pairE_mono_on fun _ F _ _ => tail_excess_le hj k _ _ (Y _ F) B
    refine hmono.trans ?_
    rw [pair_mul _ _ _ ENNReal.ofReal_ne_top, pair_add hβ, pair_mul _ _ _ hT]
    refine (mul_le_mul_right (add_le_add hY (mul_le_mul_right hvol _)) _).trans ?_
    dsimp only [B, T]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ c₀⁻¹ ^ 2 * (C₀ * j ^ (1 + 1 / 1000 : ℝ) +
          j ^ (1 + 1 / 1000 : ℝ) * 2 ^ (k + 2) * V) := by
        have hy := Real.rpow_le_rpow_of_exponent_ge hj hj₁
          (by norm_num : (1 + 1 / 1000 : ℝ) ≤ 1 + 1 / 250)
        have hv := Real.rpow_le_rpow_of_exponent_ge hj hj₁ hk
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hy hC₀)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) hV))
          (sq_nonneg _)
      _ = _ := by ring
  refine hpt.trans ?_
  simp only [pair_add hβ, pair_mul _ _ t ENNReal.ofReal_ne_top]
  refine (add_le_add (add_le_add (add_le_add hm1 hm2) hm1) htail).trans_eq ?_
  have hK : 0 ≤ K := by unfold K; positivity
  unfold Q
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

variable (n : ℕ) [NeZero n] in
private theorem aux36_chord_control (c₀ C₀ M : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ),
    ∀ (L : ℕ) (β : ℝ≥0) (j : ℝ), 1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L →
      0 < j → j ≤ 1 → c₀ * j ≤ flowLambda L β → c₀ ≤ flowG L β →
      flowB L β ≤ M → 1 / 2 ≤ (β : ℝ) →
      ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j →
      MomentBounds L β J Cmom Cpiv →
      pair L β (fun A F => Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A F ^ 2) ≤
        ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) →
      Auxiliary536.chordTotal (n := n) L β 1 (fun _ => 1) ≤
        ENNReal.ofReal (C * flowG L β * chiReal L β * cycleUnitU L β (n + 1) *
          j ^ (1 / 4000 : ℝ)) := by
  let α : ℝ := (1 / 4000) / ((n : ℝ) + 1)
  have hα : 0 < α := by unfold α; positivity
  have ha : α * (n - 2 : ℕ) ≤ 1 / 4000 := by
    rw [mul_comm, show α = (1 / 4000) / ((n : ℝ) + 1) from rfl, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    have hn : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / α)
  have hk' : 2 ≤ α * (k : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hα).mp hk).le
  obtain ⟨r, hr₀⟩ := exists_nat_gt (32000 : ℝ)
  have hr : 1 ≤ eps * (r : ℝ) := by unfold eps; linarith
  have hr' : 1 + 1 / 1000 ≤ eps * (r : ℝ) := by unfold eps; linarith
  let q := 2 * (n - 2) + 2 + k
  let J := max (r + 3) (q + 2)
  let A := |Cpiv (1 + r)| * (2 * |M|) ^ (1 + r) * (1 + Cmom (1 + r + 2)) ^ (1 / 2 : ℝ)
  let P := C₀ + |A| / c₀ ^ 2
  let U := 1 + 2 * P + |Cmom (r + 2)| * c₀⁻¹ ^ 2
  let V := |2 * c₀⁻¹ * Cmom (r + 3)|
  let K := (c₀⁻¹ ^ 2 * C₀ * U) ^ (1 / 2 : ℝ)
  let Cp := 3 * K + c₀⁻¹ ^ 2 * (C₀ + 2 ^ (r + 2) * V)
  let E := |Cpiv q| * (2 * |M|) ^ q * (1 + Cmom (q + 2)) ^ (1 / 2 : ℝ)
  let D := 1 + |2 * c₀⁻¹ * Cmom (q + 1)| + |E| / c₀
  let B := chordCoeff n k c₀ Cp C₀ D
  let C := 1 + Cp + (n : ℝ) ^ 2 * B
  have hP : 0 ≤ P := by unfold P; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := abs_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  have hCp : 0 ≤ Cp := by unfold Cp; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 ≤ B := chordCoeff_nonneg n k hc₀ hCp hC₀.le hD
  have hC : 0 < C := by unfold C; positivity
  refine ⟨J, by unfold J; omega, C, hC, ?_⟩
  intro L β j hL hβ hj hj₁ hlam hG hM hhalf hloss hm hY
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (by linarith)
  have hg : 0 < flowG L β := hc₀.trans_le hG
  have hrJ : r + 3 ≤ J := le_max_left _ _
  have hqJ : q + 2 ≤ J := le_max_right _ _
  have hfirst : pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal (P * j ^ (1 - eps)) := by
    refine (first_mean hL hβ hhalf hc₀ hG hM hj hj₁ (by norm_num [eps]) hr hrJ hC₀.le hloss hm).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right (le_abs_self A) (sq_nonneg c₀)) _) (by positivity))
  have hfirst' : pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal (U * j ^ (1 - 2 * eps)) := by
    refine hfirst.trans (ENNReal.ofReal_le_ofReal ?_)
    have ht : 0 ≤ |Cmom (r + 2)| * c₀⁻¹ ^ 2 := by positivity
    have hPU : P ≤ U := by unfold U; linarith only [ht, hP]
    exact mul_le_mul hPU (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num [eps]))
      (by positivity) hU
  have hsecond : pair L β (Auxiliary536.pairDeficit L β 2) ≤ ENNReal.ofReal (U * j ^ (1 - 2 * eps)) := by
    refine (second_mean_bound hL hβ hc₀ hG hP hj hj₁ hm r hr (by omega) hfirst).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by unfold U; linarith) (by positivity))
  have hV' : pair L β (fun A F => vol L β A ^ (r + 2) + vol L β F ^ (r + 2)) ≤ ENNReal.ofReal V :=
    (pair_volume hL hβ hc₀ hG hm (r + 2) hrJ).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hw : pair L β (Auxiliary536.weightedPair L β) ≤ ENNReal.ofReal (Cp * j ^ (1 + 1 / 1000 : ℝ)) :=
    weighted_bound hL hβ hc₀ hG hC₀.le hU hV hj hj₁ r hr' hY hV' hfirst' hsecond
  have hvolq : Auxiliary367.pairs L β (fun A F => Auxiliary367.Z (zetaReal L β) A ^ q +
      Auxiliary367.Z (zetaReal L β) F ^ q) ≤ ENNReal.ofReal D := by
    refine (pair_volume hL hβ hc₀ hG hm q (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hE : 0 ≤ |E| / c₀ := div_nonneg (abs_nonneg E) hc₀.le
    have hDE : |2 * c₀⁻¹ * Cmom (q + 1)| ≤ D := by unfold D; linarith only [hE]
    exact (le_abs_self _).trans hDE
  have hpivq : Auxiliary367.singlePow L β q ≤ ENNReal.ofReal D := by
    refine (single_pivotal hL hβ hhalf hg hM hm q (by unfold q; omega) hqJ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h : E / flowG L β ≤ |E| / c₀ :=
      (div_le_div_of_nonneg_right (le_abs_self E) hg.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg E) hc₀ hG)
    exact h.trans (by unfold D; linarith [abs_nonneg (2 * c₀⁻¹ * Cmom (q + 1))])
  have hsw := (switching_lemma hL hβ₀ hβ).1
  have hpoint := chord_at_bound (n := n) hL hβ hβ₀ (fun R hR F hF => (hsw R hR F hF).2)
    hc₀ hCp hC₀.le hD hG hlam hj hj₁ hα.le ha k hk' hw hY hvolq hpivq
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hLam := (mul_pos hc₀ hj).trans_le hlam
  let W := flowG L β * chiReal L β * cycleUnitU L β (n + 1) * j ^ (1 / 4000 : ℝ)
  have hW : 0 ≤ W := by unfold W cycleUnitU; positivity
  have hpt (u v : Fin n) (huv : u < v) :
      Auxiliary536.chordAt L β u v 1 (fun _ => 1) ≤ ENNReal.ofReal (B * W) := by
    have h := hpoint 1 false (Or.inl rfl) u v 0 huv
    change Auxiliary536.chordAt L β u v 1 (fun _ => 1) ≤
      ENNReal.ofReal (B * flowG L β * chiReal L β * cycleUnitU L β (n + 1) *
        j ^ (1 / 4000 : ℝ) * (zetaReal L β ^ (0 : ℕ) * 1)) at h
    simpa only [pow_zero, mul_one, W, mul_assoc] using h
  refine (Auxiliary536.chord_total_le L β 1 (fun _ => 1) _ hpt).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hCB : (n : ℝ) ^ 2 * B ≤ C := by
    change (n : ℝ) ^ 2 * B ≤ 1 + Cp + (n : ℝ) ^ 2 * B
    linarith only [hCp]
  calc
    _ = ((n : ℝ) ^ 2 * B) * W := (mul_assoc _ _ _).symm
    _ ≤ C * W := mul_le_mul_of_nonneg_right hCB hW
    _ = _ := by simp only [W, mul_assoc]

end
end Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory.Chord
