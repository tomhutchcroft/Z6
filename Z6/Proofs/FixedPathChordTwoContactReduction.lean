module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.CycleGeneratorChordBound
import all Z6.Proofs.CycleGeneratorChordBoundAux
import Z6.Proofs.ClockExteriorVolumeTailByBiasedMoment
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.FixedPathChordTwoContactReductionAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.FiniteRankPathDeficitCrudeAndWeightedBoundsAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux3
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Fixed path chords and two-contact deficits
Switching on both subpaths is proved in the auxiliary module. The small-distance bound uses the
volume-weighted pair estimate. High moments of the separate marginals suffice for the
large-distance estimate.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary537
noncomputable section
open Auxiliary556
variable {L n k : ℕ} {β : ℝ≥0}

private def md (L : ℕ) (β : ℝ≥0) (m : ℕ+) (A B : Set Site) :=
  ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β m F) B) A)

private def mix (L : ℕ) (β : ℝ≥0) (A B : Set Site) :=
  md L β 1 A B + md L β 2 A B + (ENNReal.ofReal (normalizedVolume L β A) +
    ENNReal.ofReal (normalizedVolume L β B)) * md L β 1 A B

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
    Auxiliary367.size A * Auxiliary367.size B * md L β m A B := by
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
  simp only [Auxiliary367.size,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,md,finLift_coe]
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
  have hw' : ENNReal.ofReal (wt L β a A B) * md L β m A B ≤ mix L β A B := by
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

private def cost (n k : ℕ) : ℝ := 4^(n-2)*2*2^k

-- On the tail, the larger of the two pivotal distances is at least half the cutoff.
-- Charge the full polynomial and k more powers to the largest of the five variables.
private theorem tail_poly (n k : ℕ) (u v w x y t : ℝ≥0∞) (a : Bool)
    (h : 1 ≤ x+y) (ht : 1 ≤ (x+y)^k*t) :
    w * ((1+x+y)^(n-2) * Auxiliary367.label a u v) ≤
      (u^(n-2+2+k)+v^(n-2+2+k)+w^(n-2+2+k)+(y^(n-2+2+k)+x^(n-2+2+k))) *
        (ENNReal.ofReal (cost n k) * t) := by
  let M := max (max u v) (max w (max y x))
  have hu : u ≤ M := le_max_of_le_left (le_max_left _ _)
  have hv : v ≤ M := le_max_of_le_left (le_max_right _ _)
  have hw : w ≤ M := le_max_of_le_right (le_max_left _ _)
  have hx : x ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hy : y ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hs : x+y ≤ M*2 := by rw [mul_two]; exact add_le_add hx hy
  have ha : Auxiliary367.label a u v ≤ M*2 := by
    cases a
    · exact h.trans hs
    rw [mul_two]
    exact add_le_add hu hv
  have he : 1+x+y ≤ M*4 := by
    rw [add_assoc]
    exact (add_le_add (h.trans hs) hs).trans_eq (by ring)
  have hm (j : ℕ) : M^j ≤ u^j+v^j+w^j+(y^j+x^j) := by
    have eq (a b : ℝ≥0∞) : max a b ^ j = max (a^j) (b^j) :=
      (show Monotone (fun a : ℝ≥0∞ => a^j) from fun _ _ h => pow_le_pow_left₀ zero_le h j).map_max
    simp only [M,eq,max_le_iff]
    exact ⟨⟨le_self_add.trans (le_self_add.trans le_self_add),le_add_self.trans
      (le_self_add.trans le_self_add)⟩,le_add_self.trans le_self_add,
      le_self_add.trans le_add_self,le_add_self.trans le_add_self⟩
  refine le_trans (le_mul_of_one_le_right zero_le ht) ?_
  refine (mul_le_mul (mul_le_mul hw (mul_le_mul (pow_le_pow_left₀ zero_le he _) ha zero_le zero_le)
    zero_le zero_le) (mul_le_mul_left (pow_le_pow_left₀ zero_le hs _) _) zero_le zero_le).trans ?_
  refine le_trans ?_ (mul_le_mul_left (hm _) _)
  unfold cost
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat,mul_pow,pow_add]
  exact le_of_eq (by ring)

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
    {R t : ℝ} (hr : 1 ≤ R) (ht : 0 < t) (ht' : 1 ≤ R^k*t) :
    let q := n-2+2+k
    two L β (high L β n m a R) ≤
      (Auxiliary367.pairs L β (zpair L β q) + Auxiliary367.pairs L β (fun A B => Y L β A B ^ q) +
       (Auxiliary367.singlePow L β q + Auxiliary367.singlePow L β q)) *
        ENNReal.ofReal (cost n k * t * (flowG L β ^ 2)⁻¹) := by
  intro q
  let p := pv L β q
  let g := fun A B => zpair L β q A B + Y L β A B ^ q
  let G := fun A B => Auxiliary367.size A * Auxiliary367.size B * mergeRate L A B * g A B
  let H := fun ω A B => G A B + (p ω A B + p ω B A)
  have he : Auxiliary367.rows L β H / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      Auxiliary367.pairs L β (zpair L β q) + Auxiliary367.pairs L β (fun A B => Y L β A B ^ q) +
       (Auxiliary367.singlePow L β q + Auxiliary367.singlePow L β q) := by
    unfold H p
    rw [Auxiliary367.rows_add hb G, swapped hb, ENNReal.add_div, ENNReal.add_div]
    congr 1
    rw [show Auxiliary367.rows L β (fun _ => G) / _ = Auxiliary367.pair L β g from (Auxiliary367.pair_eq g).symm,
      Auxiliary367.pair_add hb (zpair L β q), Auxiliary367.pair_eq, Auxiliary367.pair_eq]
    rfl
  rw [← he,two_eq hg (chiReal_pos (by simpa using hb))]
  apply avg_le hb _ H ENNReal.ofReal_ne_top
  intro ω A B
  let D := Auxiliary367.dist (clockScale L β) ω
  let T := ENNReal.ofReal (cost n k * t * (flowG L β ^ 2)⁻¹)
  have e : one L A B (fun b c x y => (g A B + (D y c ^ q + D x b ^ q)) * T) = H ω A B * T := by
    have hsc (f : Site → Site → Site → Site → ℝ≥0∞) :
        one L A B (fun b c x y => f b c x y * T) = one L A B f * T := by
      simp only [one, ← mul_assoc, ENNReal.tsum_mul_right]
    have hadd (f f' : Site → Site → Site → Site → ℝ≥0∞) :
        one L A B (fun b c x y => f b c x y + f' b c x y) = one L A B f + one L A B f' := by
      simp only [one,mul_add,tsum_add]
    rw [hsc, hadd _ (fun b c x y => D y c ^ q + D x b ^ q), hadd (fun _ c _ y => D y c ^ q)
      (fun b _ x _ => D x b ^ q), one_y _ _ _ (fun _ _ => g A B), Auxiliary367.one_const,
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
    have hc : 0 ≤ cost n k := by unfold cost; positivity
    unfold T
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc, mul_comm _ (ENNReal.ofReal (_ ^ 2)⁻¹),
      mul_left_comm (g A B + _)]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (ends_le hL hb m (hm.imp_right And.left) _ _ _))
      (tail_poly n k _ _ _ _ _ _ a h1 h2) zero_le zero_le
  simp

-- Twice this exponent fits inside the gain 5κ/16 of the weighted estimate.
private def eps : ℝ := 1 / 20000
private def tailC (n k : ℕ) (D r : ℝ) := (D+D+(D/r+D/r)) * cost n k / r^2

private theorem smallScalar {d α C : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 < C)
    (ha : α * (n-2 : ℕ) ≤ eps) :
    ENNReal.ofReal (C * d ^ (1 + 5 * ((1 / 250 : ℝ) / 8) / 16)) *
      ENNReal.ofReal ((2*d^(-α))^(n-2)) ≤ ENNReal.ofReal (C * 2^(n-2) * d ^ (1+eps)) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le, mul_mul_mul_comm,← Real.rpow_add hd]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1
    (by unfold eps at *; linarith)) (by positivity)

private theorem bigScalar {d G D r P : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hD : 0 < D)
    (hr : 0 < r) (hg : r*d ≤ G) (n k : ℕ) :
    (ENNReal.ofReal D + ENNReal.ofReal D + (ENNReal.ofReal (D/G) + ENNReal.ofReal (D/G))) *
      ENNReal.ofReal (cost n k * d^(P+5) * (G^2)⁻¹) ≤
      ENNReal.ofReal (tailC n k D r * d^(P+2)) := by
  have hG := (mul_pos hr hd).trans_le hg
  have hc : 0 < cost n k := by unfold cost; positivity
  rw [← ENNReal.ofReal_add hD.le hD.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : D ≤ D/d := (le_div_iff₀ hd).mpr (mul_le_of_le_one_right hD.le hd1)
  have h2 : D/G ≤ D/(r*d) := div_le_div_of_nonneg_left hD.le (by positivity) hg
  refine (mul_le_mul (add_le_add (add_le_add h1 h1) (add_le_add h2 h2))
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity : 0 < (r*d)^2)
      (pow_le_pow_left₀ (by positivity) hg 2)) (by positivity : 0 ≤ cost n k * d^(P+5)))
    (by positivity) (by positivity)).trans_eq ?_
  unfold tailC
  rw [show P+5 = P+2+(3:ℕ) by norm_num; ring,Real.rpow_add hd,Real.rpow_natCast]
  field_simp

private def bound (n k : ℕ) (C D r : ℝ) := 1 + C * 2^(n-2) + tailC n k D r

private theorem control (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {r C D P α : ℝ} (hr : 0 < r) (hC : 0 < C) (hD : 0 < D) (hP : 0 < P) (hα : 0 < α)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1) (hg : r * flowLambda L β ≤ flowG L β)
    (hn : 0 < clockScale L β) (ha : α * (n-2 : ℕ) ≤ eps) (hk : P+5 ≤ α*k)
    (hp : Auxiliary367.pairs L β (fun A B => Y L β A B * mix L β A B) ≤
      ENNReal.ofReal (C * flowLambda L β ^ (1 + 5 * ((1 / 250 : ℝ) / 8) / 16)))
    (hu : Auxiliary367.pairs L β (zpair L β (n-2+2+k)) ≤ ENNReal.ofReal D)
    (hy : Auxiliary367.pairs L β (fun A B => Y L β A B ^ (n-2+2+k)) ≤ ENNReal.ofReal D)
    (hs : Auxiliary367.singlePow L β (n-2+2+k) ≤ ENNReal.ofReal (D/flowG L β))
    (m : ℕ+) (a : Bool) (hm : m = 1 ∨ m = 2 ∧ a = false) :
    let B := bound n k C D r
    let d := flowLambda L β
    (two L β (low L β n m a (d^(-α))) ≤ ENNReal.ofReal (B * d^(1+eps)) ∧
      two L β (high L β n m a (d^(-α))) ≤ ENNReal.ofReal (B * d^P)) ∧
      two L β (density L β n m a) ≤ ENNReal.ofReal (B * d^(1+eps)) := by
  intro B d
  have hG := (mul_pos hr hd).trans_le hg
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have hR : 1 ≤ d^(-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr hα.le)
  have ht : 1 ≤ (d^(-α))^k * d^(P+5) := by
    rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hlo := (low_bound hb hG hz hn n m a hm hR).trans
    ((mul_le_mul_left hp _).trans (smallScalar hd hd1 hC ha))
  have hhi := (high_bound hL hb hG hz hn n k m a hm hR (Real.rpow_pos_of_pos hd _) ht).trans
    ((mul_le_mul_left (add_le_add (add_le_add hu hy) (add_le_add hs hs)) _).trans
      (bigScalar hd hd1 hD hr hg n k))
  have h0 : 0 < tailC n k D r := by unfold tailC cost; positivity
  have h1 : 0 < C * 2^(n-2) := by positivity
  have hhi' (p : ℝ) (h : p ≤ P+2) :
      two L β (high L β n m a (d^(-α))) ≤ ENNReal.ofReal (tailC n k D r * d^p) :=
    hhi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 h) h0.le))
  refine ⟨⟨hlo.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by unfold B bound; linarith) (by positivity))),
    (hhi' P (by linarith)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by unfold B bound; linarith) (by positivity)))⟩, ?_⟩
  rw [split_two hb n m a (d^(-α))]
  refine (add_le_add hlo (hhi' (1+eps) (by unfold eps; linarith))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by unfold B bound; linarith) (by positivity))

private theorem finish [NeZero n] (hs : Switch L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (ht : 0 < switchingFactor L β) (hd : 0 < flowLambda L β)
    {B : ℝ} (hB : 1 ≤ B) (m : ℕ+) (a : Bool) (j l i : Fin n) (hl : j < l)
    (hp : two L β (density L β n m a) ≤ ENNReal.ofReal (B * flowLambda L β ^ (1+eps))) :
    chord L β j l m (tag i a) / ENNReal.ofReal (N L β n * extra (zetaReal L β) m a) ≤
      ENNReal.ofReal B * two L β (density L β n m a) ∧
    chord L β j l m (tag i a) ≤
      ENNReal.ofReal (B * flowG L β * chiReal L β * cycleUnitU L β (n+1) *
        extra (zetaReal L β) m a * flowLambda L β ^ eps) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have h0 : 0 < N L β n * extra (zetaReal L β) m a := by unfold N extra; split <;> positivity
  have h := chord_le hs hb hG ht m a j l i hl
  constructor
  · refine (ENNReal.div_le_div_right h _).trans ?_
    rw [mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hB)
  refine (h.trans (mul_le_mul_right hp _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul h0.le,Real.rpow_add hd,Real.rpow_one]
  unfold N cycleUnitU
  rw [mul_pow,pow_add,pow_add,pow_add,pow_add]
  congr 1
  ring

end
end Auxiliary537

open Auxiliary537 in
set_option linter.unusedVariables false in
theorem fixed_path_chord_two_contact_reduction_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (h_volume_weighted_two_end_deficit_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Md (m : ℕ+) (A F : Set Site) :=
          ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let D := finLift (attachRateSum L β)
        let κ : ℝ := (1 / 250 : ℝ) / 8
        (∀ m : ℕ+, (m = 1 ∨ m = 2) →
          let bound := (pair (fun A F => Y A F ^ 2 * ENNReal.ofReal (D A * D F)) *
            pair (Md m)) ^ (1 / 2 : ℝ)
          pair (fun A F => Y A F * Md m A F) ≤ bound ∧
            bound ≤ ENNReal.ofReal (C * lam ^ (1 + 3 * κ / 8))) ∧
        pair (fun A F => Y A F * (Md 1 A F + Md 2 A F + (Z A + Z F) * Md 1 A F)) ≤
          ENNReal.ofReal (C * lam ^ (1 + 5 * κ / 16)))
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
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (n : ℕ)
    [NeZero n] (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (α P : ℝ), 0 < α → α * (n - 2 : ℕ) ≤ c → 0 < P →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let ζ := zetaReal L β
        let N := G ^ (n + 2) * χ ^ (n + 3)
        let chord (j l : Fin n) (m : ℕ+) (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
          rootBracket L β fun ω K =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              pathWeight L A.val * mark A.val * mergeRate L (A.val j) (A.val l) *
                ENNReal.ofReal (pathEndDeficit L β (A.val 0) (A.val (Fin.rev 0))
                  (pathUnion A.val) 1 m)
        let distance (ω : Bond → Bool) (b c : Site) (x y : Fin 2 → Site) :=
          ((pivotalDist ω (x 0) b + pivotalDist ω (y 0) c : ℕ) : ℝ) / clockScale L β
        let density (m : ℕ+) (mark : Bool) (ω : Bond → Bool) (A F : Set Site)
            (b c : Site) (x y : Fin 2 → Site) :=
          let ends := finLift (fun A' => finLift (fun F' =>
            ∑' u : Site, ∑' v : Site, interaction L (u - b) * interaction L (v - c) *
              offDeficit L β (A' ∪ F') 1 m u v) F) A
          ENNReal.ofReal (ends / ((G * χ) ^ 2 * ζ ^ ((m : ℕ) - 1)) *
            (1 + distance ω b c x y) ^ (n - 2) *
            (if mark then normalizedVolume L β A + normalizedVolume L β F else 1))
        (∀ (m : ℕ+) (mark : Bool), (m = 1 ∨ (m = 2 ∧ mark = false)) →
          two (fun ω A F b c x y => if distance ω b c x y ≤ lam ^ (-α)
            then density m mark ω A F b c x y else 0) ≤ ENNReal.ofReal (C * lam ^ (1 + c)) ∧
          two (fun ω A F b c x y => if lam ^ (-α) < distance ω b c x y
            then density m mark ω A F b c x y else 0) ≤ ENNReal.ofReal (C * lam ^ P)) ∧
        ∀ j l : Fin n, j < l →
          chord j l 1 (fun _ => 1) / ENNReal.ofReal N ≤ ENNReal.ofReal C * two (density 1 false) ∧
          chord j l 2 (fun _ => 1) / ENNReal.ofReal (N * ζ) ≤ ENNReal.ofReal C * two (density 2 false) ∧
          chord j l 1 (fun _ => 1) ≤ ENNReal.ofReal (C * G * χ * cycleUnitU L β (n + 1) * lam ^ c) ∧
          chord j l 2 (fun _ => 1) ≤ ENNReal.ofReal (C * G * χ * cycleUnitU L β (n + 1) * ζ * lam ^ c) ∧
          ∀ i : Fin n,
            chord j l 1 (fun A => (A i).card) / ENNReal.ofReal (N * ζ) ≤
              ENNReal.ofReal C * two (density 1 true) ∧
            chord j l 1 (fun A => (A i).card) ≤
              ENNReal.ofReal (C * G * χ * cycleUnitU L β (n + 1) * ζ * lam ^ c) := by
  refine ⟨eps, by norm_num [eps], ?_⟩
  intro M
  obtain ⟨r,hr,N₀,h₀⟩ := Auxiliary367.stopped δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨C,hC,N₁,h₁⟩ := h_volume_weighted_two_end_deficit_bound δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨1,one_pos,?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst α P hα ha hP
  -- The k extra pivotal powers provide P+5, absorbing three inverse powers of G.
  obtain ⟨k,hk⟩ := exists_nat_gt ((P+5)/α)
  have hk' : P+5 ≤ α*k := by rw [mul_comm]; exact ((div_lt_iff₀ hα).mp hk).le
  obtain ⟨D,hD,hq⟩ := h_joining_pair_moments_and_power_tails ((n-2+2+k : ℕ) : ℝ)
    (by positivity) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_,_,N₂,h₂⟩ := hq 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  have hB : 1 ≤ bound n k C D r := by
    have h : 0 < tailC n k D r := by unfold tailC cost; positivity
    unfold bound
    linarith [show 0 < C*2^(n-2) by positivity]
  refine ⟨bound n k C D r, zero_lt_one.trans_le hB,max N₀ (max N₁ N₂),?_⟩
  intro L hL T H β hβ hs ht
  obtain ⟨hL1,hb,hd,hd1,hg⟩ := h₀ L (by omega) T H.1 β hβ hs ht
  have hG := (mul_pos hr hd).trans_le hg
  have hn := Auxiliary367.clock_pos hL1 hb hG hβ
  have ht' : 0 < switchingFactor L β := by
    have hj := entryJ_pos hL1
    exact div_pos hj (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hb) hj)))
  have hsw : Auxiliary556.Switch L β := fun R hR F hF => ((h_switching_lemma L hL1 β hb hβ).1 R hR F hF).2
  have hp := (h₁ L (by omega) T H.1 β hβ hs ht).2
  obtain ⟨hu,hy,hv,_⟩ := h₂ L (by omega) T H.1 β hβ hs ht
  simp only [ENNReal.rpow_natCast] at hu hy hv
  have h := control hL1 hβ hr hC hD hP hα hd hd1 hg hn ha hk' hp hu hy hv
  intro Site G χ lam two ζ N chord distance density
  refine ⟨fun m a hm => (h m a hm).1, ?_⟩
  intro j l hl
  have hf := fun (m : ℕ+) (a : Bool) (i : Fin n) (hm : m = 1 ∨ m = 2 ∧ a = false) =>
    finish hsw hβ hG ht' hd hB m a j l i hl (h m a hm).2
  have e₁ : extra ζ 1 false = 1 := by norm_num [extra]
  have e₂ : extra ζ 2 false = ζ := by norm_num [extra]
  have e₃ : extra ζ 1 true = ζ := by norm_num [extra]
  have h₁' := hf 1 false 0 (Or.inl rfl)
  have h₂' := hf 2 false 0 (Or.inr ⟨rfl,rfl⟩)
  rw [e₁,mul_one,mul_one] at h₁'
  rw [e₂] at h₂'
  refine ⟨h₁'.1,h₂'.1,h₁'.2,h₂'.2,fun i => ?_⟩
  have h₃ := hf 1 true i (Or.inl rfl)
  rw [e₃] at h₃
  exact h₃

end Z6
