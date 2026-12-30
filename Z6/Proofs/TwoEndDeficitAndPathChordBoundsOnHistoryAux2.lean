module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec6
public import Z6.Proofs.CycleGeneratorChordBoundAux
public import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
public import Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.FixedPathChordTwoContactReductionAux
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux3
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.FiniteRankPathDeficitCrudeAndWeightedBoundsAux
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Cutoff estimates for chords on a history

On the tail, Young's inequality uses the second contact moment and higher pivotal and volume
moments.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory
noncomputable section
open Auxiliary556 Auxiliary537
variable {L n k : ℕ} {β : ℝ≥0}

private def mix (L : ℕ) (β : ℝ≥0) (A B : Set Site) :=
  Auxiliary536.pairDeficit L β 1 A B + Auxiliary536.pairDeficit L β 2 A B + (ENNReal.ofReal (normalizedVolume L β A) +
    ENNReal.ofReal (normalizedVolume L β B)) * Auxiliary536.pairDeficit L β 1 A B

private def low (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : ℕ+) (a : Bool) (R : ℝ) : Lab :=
  fun ω A B b c x y => if dst L β ω b c x y ≤ R then density L β n m a ω A B b c x y else 0

private def high (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : ℕ+) (a : Bool) (R : ℝ) : Lab :=
  fun ω A B b c x y => if R < dst L β ω b c x y then density L β n m a ω A B b c x y else 0

private theorem split_two (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (m : ℕ+) (a : Bool) (R : ℝ) :
    two L β (density L β n m a) = two L β (low L β n m a R) + two L β (high L β n m a R) := by
  have hm (A B : Set Site) : Measurable fun ω => row L A B (low L β n m a R ω A B) := by
    refine Measurable.tsum fun b => Measurable.tsum fun c => Measurable.tsum fun x =>
      Measurable.tsum fun y => measurable_const.mul ?_
    exact (measurable_of_countable (fun p : ℕ => if (p : ℝ) / clockScale L β ≤ R then
      ENNReal.ofReal (finLift (fun F => finLift (fun H => ends L β m (F ∪ H) b c) B) A / den L β m *
        (1 + (p : ℝ)/clockScale L β) ^ (n-2) * wt L β a A B) else 0)).comp
      ((Auxiliary107.pivotalDist_measurable (x 0) b).add (Auxiliary107.pivotalDist_measurable (y 0) c))
  unfold two
  rw [← ENNReal.add_div, ← rows_plus hb _ _ hm]
  congr 2
  funext ω A B
  simp only [row, ← tsum_add, ← mul_add]
  exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by
    simp only [low,high,← not_le]; split <;> simp_all only [add_zero,zero_add]

private theorem avg_le (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Lab)
    (G : Ω → Set Site → Set Site → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ ⊤)
    (h : ∀ ω (A B : Shape), one L A B (f ω A B) ≤ G ω A B * t) :
    avg L β f ≤ Auxiliary367.rows L β G / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * t := by
  rw [← ENNReal.mul_div_right_comm, ← Auxiliary367.rows_mul _ ht]
  apply ENNReal.div_le_div_right
  refine lintegral_mono_ae ((Auxiliary538.ae_all_cluster_finite hb).mono fun ω hw =>
    ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _)
  have hf : B.val.Finite := by obtain ⟨x,hx⟩ := B.property.1; rw [← hx]; exact hw x
  obtain ⟨A,eA⟩ := (hw 0).exists_finset_coe
  obtain ⟨D,eD⟩ := hf.exists_finset_coe
  simpa only [eA,eD] using h ω A D

private theorem end_mean (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β)
    (hz : 0 < zetaReal L β) (m : ℕ+) (A B : Shape) :
    (∑' b : (A : Set Site), ∑' c : (B : Set Site),
      ENNReal.ofReal (ends L β m (A ∪ B) b c / den L β m)) =
    Auxiliary367.size A * Auxiliary367.size B * Auxiliary536.pairDeficit L β m A B := by
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hd : 0 < den L β m := by unfold den; positivity
  have h : ENNReal.ofReal (pathEndDeficit L β A B (A ∪ B) 1 m) =
      ∑ b ∈ A, ∑ c ∈ B, ENNReal.ofReal (ends L β m (A ∪ B) b c) := by
    simpa [Auxiliary568.D,Auxiliary533.pathUnion_two,Auxiliary533.rev_zero_two] using end_sum hb m ![A,B]
  simp only [ENNReal.ofReal_div_of_pos hd]
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_right]
  erw [Finset.tsum_subtype A (fun b => ∑' c : (B : Set Site), ENNReal.ofReal (ends L β m (A ∪ B) b c))]
  simp_rw [show ∀ b, (∑' c : (B : Set Site), ENNReal.ofReal (ends L β m (A ∪ B) b c)) =
    ∑ c ∈ B, ENNReal.ofReal (ends L β m (A ∪ B) b c) from fun b => Finset.tsum_subtype B
      (fun c => ENNReal.ofReal (ends L β m (A ∪ B) b c))]
  simp only [Auxiliary367.size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Auxiliary536.pairDeficit, finLift_coe]
  by_cases ha : A.card = 0
  · simp [Finset.card_eq_zero.mp ha]
  by_cases hb' : B.card = 0
  · simp [Finset.card_eq_zero.mp hb']
  rw [← h, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold pathEndDeficit den clockPairDeficit
  field_simp
  rfl

private theorem low_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β)
    (hz : 0 < zetaReal L β) (hn : 0 < clockScale L β) (n : ℕ) (m : ℕ+) (a : Bool)
    (hm : m = 1 ∨ m = 2 ∧ a = false) {R : ℝ} (hr : 1 ≤ R) :
    two L β (low L β n m a R) ≤ Auxiliary367.pairs L β (fun A B => Y L β A B * mix L β A B) *
      ENNReal.ofReal ((2*R)^(n-2)) := by
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  rw [two_eq hg hc]
  apply avg_le hb _ (fun _ A B => Auxiliary367.size A * Auxiliary367.size B * mergeRate L A B *
    (Y L β A B * mix L β A B)) ENNReal.ofReal_ne_top
  intro ω A B
  have hw : 0 ≤ wt L β a A B := by
    unfold wt normalizedVolume; split <;> positivity
  have hw' : ENNReal.ofReal (wt L β a A B) * Auxiliary536.pairDeficit L β m A B ≤ mix L β A B := by
    unfold wt mix
    rcases hm with rfl|⟨rfl,rfl⟩
    · cases a
      · simp only [Bool.false_eq_true,↓reduceIte,ENNReal.ofReal_one,one_mul]
        exact le_self_add.trans le_self_add
      · simp only [↓reduceIte, ENNReal.ofReal_add
          (show 0 ≤ normalizedVolume L β A by unfold normalizedVolume; positivity)
          (show 0 ≤ normalizedVolume L β B by unfold normalizedVolume; positivity)]
        exact le_add_self
    simp only [Bool.false_eq_true,↓reduceIte,ENNReal.ofReal_one,one_mul]
    exact le_add_self.trans le_self_add
  let E (b c : Site) := ENNReal.ofReal (ends L β m (A ∪ B) b c / den L β m)
  let t := ENNReal.ofReal (wt L β a A B) * ENNReal.ofReal ((2*R)^(n-2))
  have h (b c x y : Site) : low L β n m a R ω A B b c x y ≤ E b c * t := by
    unfold low
    split
    next h =>
      have hd : 0 ≤ dst L β ω b c x y := by unfold dst; positivity
      simp only [density,finLift_coe,E,t]
      rw [mul_right_comm,
        ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul' hw, mul_assoc]
      gcongr
      linarith
    exact zero_le
  refine le_trans (b := one L A B (fun b c _ _ => Y L β A B * (E b c * t))) ?_ ?_
  · exact tsum_le_tsum fun b => tsum_le_tsum fun c => tsum_le_tsum fun x => tsum_le_tsum fun y =>
      mul_le_mul_right (mul_le_mul_right (h b c x y) _) _
  have he : (∑' b : (A : Set Site), ∑' c : (B : Set Site), E b c) = _ := end_mean hb hg hz m A B
  simp only [one, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, he]
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right (mul_le_mul_right hw' _) _) _)
  unfold t mergeRate Auxiliary367.J
  exact le_of_eq (by ac_rfl)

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

theorem chordCoeff_nonneg (n k : ℕ) {c₀ Cp C₀ D : ℝ} (hc₀ : 0 < c₀)
    (hCp : 0 ≤ Cp) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) :
    0 ≤ chordCoeff n k c₀ Cp C₀ D := by
  unfold chordCoeff tailFactor
  positivity

theorem chord_at_bound [NeZero n] (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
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

end
end Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory
end Z6
