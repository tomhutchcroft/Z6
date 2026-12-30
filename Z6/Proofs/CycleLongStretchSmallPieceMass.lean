module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CycleLongStretchSmallPieceMassAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.OneContactWeightedPolynomialThreshold
import Z6.Proofs.TwoContactPolynomialReductionToOne

/-! # Long pivotal stretches in small cut pieces -/
public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary374
private theorem two_le_one {L : ℕ} {β : ℝ≥0}
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (f g : Test)
    (hg : ∀ ω A, ∀ F ∈ clusters ω, ∀ c ∈ F, ∀ d ∈ F, ∀ y ∈ F,
      f ω A F c d ≤ K * (g ω A F c y + g ω A F d y)) :
    two L β f ≤ K * 2 * one L β (fun ω A F c y => rate L β A F * g ω A F c y) := by
  let G := flowG L β
  let χ := chiReal L β
  have hr0 : ENNReal.ofReal (G * χ) ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos hG hχ)).ne'
  have hs0 : ENNReal.ofReal (G * χ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hG (pow_pos hχ 2))).ne'
  have hden : ENNReal.ofReal (G ^ 2 * χ ^ 3) =
      ENNReal.ofReal (G * χ ^ 2) * ENNReal.ofReal (G * χ) := by
    rw [← ENNReal.ofReal_mul (mul_pos hG (pow_pos hχ 2)).le]
    congr 1
    ring
  unfold two one rate
  rw [hden]
  refine ENNReal.div_le_of_le_mul ?_
  have h1 := Auxiliary532.rb_mono L β (fun ω A => two_pointwise L (ENNReal.ofReal (G * χ)) K hr0 ENNReal.ofReal_ne_top
    ω A f g (fun F hF c hc d hd y hy => hg ω A F hF c hc d hd y hy))
  simp only [← mul_assoc] at h1
  rw [Auxiliary532.rb_const_mul L β _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (by simp))
    ENNReal.ofReal_ne_top)] at h1
  refine h1.trans (le_of_eq ?_)
  have hc : ∀ R : ℝ≥0∞, R / ENNReal.ofReal (G * χ ^ 2) *
      (ENNReal.ofReal (G * χ ^ 2) * ENNReal.ofReal (G * χ)) = ENNReal.ofReal (G * χ) * R :=
    fun R => by
      rw [← mul_assoc, ENNReal.div_mul_cancel hs0 ENNReal.ofReal_ne_top]
      ring
  rw [mul_assoc (K * 2) (_ / _) (_ * _), hc]
  ring

private noncomputable def vol (L : ℕ) (β : ℝ≥0) (A : Set Site) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
private noncomputable def dist (n : ℝ) (ω : Config) (u w : Site) : ℝ≥0∞ :=
  ENNReal.ofReal ((pivotalDist ω u w : ℝ) / n)

private theorem dist_triangle {n : ℝ} (hn : 0 < n) {ω : Config} {u v w : Site}
    (hv : v ∈ cluster ω u) (hw : w ∈ cluster ω u) :
    dist n ω u v ≤ dist n ω u w + dist n ω v w := by
  unfold dist
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (by exact_mod_cast Auxiliary532.pivotalDist_triangle hv hw) hn.le)

private theorem pow_le_add_pow {x : ℝ≥0∞} {a b : ℕ} (h : a ≤ b) : x ^ a ≤ 1 + x ^ b := by
  by_cases hx : x ≤ 1
  · exact (pow_le_one₀ zero_le hx).trans le_self_add
  · exact (pow_le_pow_right₀ (le_of_not_ge hx) h).trans le_add_self

private theorem max_pow_le (x y : ℝ≥0∞) (q : ℕ) :
    max x y ^ q ≤ x ^ q + y ^ q := by
  rcases max_choice x y with h | h
  · rw [h]; exact le_self_add
  · rw [h]; exact le_add_self

private theorem cutoff_pair {j : ℕ} {t X x y V e f W : ℝ≥0∞} (ht : t ≠ 0) (htT : t ≠ ⊤)
    (hX : X ≤ x + y) (hW : W ≤ X ^ j * V) (he : W ≠ 0 → 1 ≤ e + f) :
    W ≤ 2 ^ j * ((t⁻¹ ^ 2 * e + t * (V ^ 3 + x ^ (3 * j))) +
      (t⁻¹ ^ 2 * f + t * (V ^ 3 + y ^ (3 * j)))) := by
  by_cases hz : W = 0
  · rw [hz]; exact zero_le
  let H := max V (max (x ^ j) (y ^ j))
  have hH₁ : V ≤ H := le_max_left _ _
  have hH₂ : max (x ^ j) (y ^ j) ≤ H := le_max_right _ _
  have hbound : X ^ j ≤ 2 ^ j * H := by
    have h : X ≤ 2 * max x y := hX.trans (by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _))
    refine (pow_le_pow_left₀ zero_le h j).trans ?_
    rw [mul_pow]
    refine mul_le_mul_right ?_ _
    rcases max_choice x y with heq | heq
    · exact heq.symm ▸ (le_max_left (x ^ j) (y ^ j)).trans hH₂
    · exact heq.symm ▸ (le_max_right (x ^ j) (y ^ j)).trans hH₂
  have hWW : W ≤ 2 ^ j * H ^ 2 := hW.trans (by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' hbound hH₁)
  by_cases hs : H ≤ t⁻¹
  · have hl : H ^ 2 ≤ t⁻¹ ^ 2 * (e + f) := by
      refine (pow_le_pow_left₀ zero_le hs 2).trans ?_
      simpa only [mul_one] using mul_le_mul_right (he hz) (t⁻¹ ^ 2)
    refine hWW.trans (mul_le_mul_right (hl.trans ?_) _)
    rw [mul_add]
    exact add_le_add le_self_add le_self_add
  · have hmul : 1 ≤ t * H := by
      simpa only [ENNReal.mul_inv_cancel ht htT] using mul_le_mul_right (le_of_not_ge hs) t
    have hlarge : H ^ 2 ≤ t * H ^ 3 := by
      calc
        H ^ 2 = 1 * H ^ 2 := (one_mul _).symm
        _ ≤ (t * H) * H ^ 2 := mul_le_mul_left hmul _
        _ = _ := by ring
    have hpoly : H ^ 3 ≤ V ^ 3 + (x ^ (3 * j) + y ^ (3 * j)) := by
      refine (max_pow_le _ _ _).trans (add_le_add le_rfl ?_)
      simpa only [← pow_mul, Nat.mul_comm j 3] using max_pow_le (x ^ j) (y ^ j) 3
    refine hWW.trans (mul_le_mul_right (hlarge.trans ((mul_le_mul_right hpoly t).trans ?_)) _)
    rw [mul_add, mul_add]
    calc
      _ ≤ (t⁻¹ ^ 2 * e + (t * V ^ 3 + t * x ^ (3 * j))) +
        (t⁻¹ ^ 2 * f + (t * V ^ 3 + t * y ^ (3 * j))) := by
          calc
            _ = (t * V ^ 3 + t * x ^ (3 * j)) + t * y ^ (3 * j) := by ac_rfl
            _ ≤ _ := add_le_add le_add_self (le_add_self.trans le_add_self)
      _ = _ := by ring

private theorem prod_le_squares (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  refine le_trans ?_ (max_pow_le x y 2)
  rw [pow_two]
  exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)

private theorem cutoff_weight {j q : ℕ} {t Y X A B E : ℝ≥0∞}
    (ht : t ≠ 0) (htT : t ≠ ⊤) (hq : 4 ≤ q) (hqv : 6 ≤ q) (hqx : 6 * j ≤ q)
    (hE : E = 0 ∨ E = 1) :
    Y * (t⁻¹ ^ 2 * E + t * ((1 + A + B) ^ 3 + X ^ (3 * j))) ≤
      t⁻¹ ^ 3 * E + (1000 * t) * (1 + Y ^ q + (A ^ q + B ^ q) + X ^ q) := by
  let J := 1 + Y ^ q + (A ^ q + B ^ q) + X ^ q
  have hi : 1 ≤ J := by dsimp [J]; exact le_self_add.trans (le_self_add.trans le_self_add)
  have h₁ : Y * E ≤ t⁻¹ * E + t ^ 3 * Y ^ 4 := by
    rcases hE with rfl | rfl
    · simp
    simp only [mul_one]
    by_cases hs : Y ≤ t⁻¹
    · exact hs.trans le_self_add
    · have htY : 1 ≤ t * Y := by
        simpa only [ENNReal.mul_inv_cancel ht htT] using mul_le_mul_right (le_of_not_ge hs) t
      calc
        Y = 1 ^ 3 * Y := by simp
        _ ≤ (t * Y) ^ 3 * Y := by gcongr
        _ = t ^ 3 * Y ^ 4 := by ring
        _ ≤ _ := le_add_self
  have g4 : Y ^ 4 ≤ J := (pow_le_add_pow hq).trans (by dsimp [J]; exact le_self_add.trans le_self_add)
  have g2 : Y ^ 2 ≤ J := (pow_le_add_pow (by omega : 2 ≤ q)).trans
    (by dsimp [J]; exact le_self_add.trans le_self_add)
  have gx : X ^ (6 * j) ≤ J := (pow_le_add_pow hqx).trans (by
    dsimp [J]; exact add_le_add_left (le_self_add.trans le_self_add) _)
  have gv : (1 + A + B) ^ 6 ≤ (3 : ℝ≥0∞) ^ 6 * J := by
    let U := max 1 (max A B)
    have hu : 1 + A + B ≤ 3 * U := by
      rw [show (3 : ℝ≥0∞) * U = U + U + U by ring]
      exact add_le_add (add_le_add (le_max_left _ _) ((le_max_left A B).trans (le_max_right _ _)))
        ((le_max_right A B).trans (le_max_right _ _))
    refine (pow_le_pow_left₀ zero_le hu 6).trans ?_
    rw [mul_pow]
    refine mul_le_mul_right ?_ _
    rcases max_choice (1 : ℝ≥0∞) (max A B) with heq | heq
    · simpa [U, heq] using hi
    · change max 1 (max A B) ^ 6 ≤ J
      rw [heq]
      rcases max_choice A B with heq | heq
      · rw [heq]
        exact (pow_le_add_pow hqv).trans (by
          dsimp [J]; exact (add_le_add le_self_add le_self_add).trans le_self_add)
      · rw [heq]
        exact (pow_le_add_pow hqv).trans (by
          dsimp [J]; exact (add_le_add le_self_add le_add_self).trans le_self_add)
  have hcancel : t⁻¹ ^ 2 * t ^ 3 = t := by
    rw [show t⁻¹ ^ 2 * t ^ 3 = (t * t⁻¹) ^ 2 * t by ring, ENNReal.mul_inv_cancel ht htT]
    simp
  calc
    _ = t⁻¹ ^ 2 * (Y * E) + t * (Y * (1 + A + B) ^ 3 + Y * X ^ (3 * j)) := by ring
    _ ≤ t⁻¹ ^ 2 * (t⁻¹ * E + t ^ 3 * Y ^ 4) +
        t * ((Y ^ 2 + ((1 + A + B) ^ 3) ^ 2) + (Y ^ 2 + (X ^ (3 * j)) ^ 2)) := by
      exact add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right
        (add_le_add (prod_le_squares _ _) (prod_le_squares _ _)) _)
    _ = t⁻¹ ^ 3 * E + t * (Y ^ 4 + Y ^ 2 + (1 + A + B) ^ 6 + Y ^ 2 + X ^ (6 * j)) := by
      rw [mul_add, ← mul_assoc _ _ (Y ^ 4), hcancel, ← pow_mul, ← pow_mul,
        show (3 * j) * 2 = 6 * j by omega]
      ring
    _ ≤ t⁻¹ ^ 3 * E + t * (J + J + (3 : ℝ≥0∞) ^ 6 * J + J + J) := by gcongr
    _ ≤ _ := by
      change _ ≤ t⁻¹ ^ 3 * E + (1000 * t) * J
      rw [show J + J + (3 : ℝ≥0∞) ^ 6 * J + J + J = (733 : ℝ≥0∞) * J by ring]
      exact add_le_add le_rfl (show t * ((733 : ℝ≥0∞) * J) ≤ (1000 * t) * J from
        calc
          _ ≤ t * ((1000 : ℝ≥0∞) * J) := mul_le_mul_right (mul_le_mul_left (by norm_num) J) t
          _ = _ := by ac_rfl)

private theorem one_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f g : Test)
    (hf : ∀ (A : Set Site) (u w x : Site), Measurable fun ω => f ω A (cluster ω x) u w) :
    one L β (fun ω A B u w => f ω A B u w + g ω A B u w) ≤ one L β f + one L β g :=
  Auxiliary531.one_add L β _ hβ f g hf

private theorem one_pair (L : ℕ) (β : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) :
    one L β (fun _ A B _ _ => f A B) =
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  unfold one
  congr 1
  congr 1
  funext ω A
  refine tsum_congr fun B => ?_
  dsimp only
  simp_rw [ENNReal.tsum_set_const, ← mul_assoc, ENNReal.tsum_mul_right]
  unfold mergeRate
  ring

private theorem one_poly {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (q : ℕ) (n : ℝ) (C : ℝ≥0∞)
    (h₀ : one L β (fun _ _ _ _ _ => 1) ≤ C)
    (hY : one L β (fun _ A B _ _ => rate L β A B ^ q) ≤ C)
    (hZ : one L β (fun _ A B _ _ => vol L β A ^ q + vol L β B ^ q) ≤ C)
    (hN : one L β (fun ω _ _ u w => dist n ω u w ^ q) ≤
      C / ENNReal.ofReal (flowG L β)) :
    one L β (fun ω A B u w => 1 + rate L β A B ^ q +
      (vol L β A ^ q + vol L β B ^ q) + dist n ω u w ^ q) ≤
      3 * C + C / ENNReal.ofReal (flowG L β) := by
  have hmeasY (A : Set Site) (x : Site) : Measurable fun ω => rate L β A (cluster ω x) ^ q :=
    ((Auxiliary531.meas_mergeRate_cluster L A x).div_const _).pow_const _
  have hmeasZ (A : Set Site) (x : Site) :
      Measurable fun ω => vol L β A ^ q + vol L β (cluster ω x) ^ q :=
    measurable_const.add (((Bridge.measurable_coe_encard.comp
      (Bridge.measurable_cluster x)).div_const _).pow_const _)
  refine (one_add hβ _ _ (fun A _ _ x =>
    (measurable_const.add (hmeasY A x)).add (hmeasZ A x))).trans ?_
  refine add_le_add ?_ hN
  refine (one_add hβ _ _ (fun A _ _ x => measurable_const.add (hmeasY A x))).trans ?_
  refine (add_le_add ((one_add hβ _ _ (fun _ _ _ _ => measurable_const)).trans
    (add_le_add h₀ hY)) hZ).trans_eq ?_
  ring

private theorem one_weight {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {j q m : ℕ} {R n : ℝ} {t : ℝ≥0∞}
    (ht : t ≠ 0) (htT : t ≠ ⊤) (hq : 4 ≤ q) (hqv : 6 ≤ q) (hqx : 6 * j ≤ q) :
    one L β (fun ω A B u w => rate L β A B *
      (t⁻¹ ^ 2 * eventWeight m R ω u w +
        t * ((1 + vol L β A + vol L β B) ^ 3 + dist n ω u w ^ (3 * j)))) ≤
      t⁻¹ ^ 3 * one L β (fun ω _ _ u w => eventWeight m R ω u w) +
      (1000 * t) * one L β (fun ω A B u w => 1 + rate L β A B ^ q +
        (vol L β A ^ q + vol L β B ^ q) + dist n ω u w ^ q) := by
  let E : Test := fun ω _ _ u w => eventWeight m R ω u w
  let Q : Test := fun ω A B u w => 1 + rate L β A B ^ q +
    (vol L β A ^ q + vol L β B ^ q) + dist n ω u w ^ q
  let D := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  have hm0 := Auxiliary531.one_mono L β D
    (fun ω A B u w => rate L β A B * (t⁻¹ ^ 2 * E ω A B u w +
      t * ((1 + vol L β A + vol L β B) ^ 3 + dist n ω u w ^ (3 * j))))
    (fun ω A B u w => t⁻¹ ^ 3 * E ω A B u w + (1000 * t) * Q ω A B u w)
    (fun ω A B u w => cutoff_weight ht htT hq hqv hqx (X := dist n ω u w)
      (Y := rate L β A B) (A := vol L β A) (B := vol L β B) (E := E ω A B u w)
      (by dsimp [E, eventWeight]; split_ifs <;> simp))
  refine hm0.trans ?_
  have hm (u w : Site) : Measurable fun ω => t⁻¹ ^ 3 * E ω ∅ ∅ u w :=
    measurable_const.mul (Measurable.ite (measurableSet_shortStretch u w m R)
      measurable_const measurable_const)
  refine (one_add hβ (fun ω A B u w => t⁻¹ ^ 3 * E ω A B u w)
    (fun ω A B u w => (1000 * t) * Q ω A B u w) (fun _ u w _ => hm u w)).trans ?_
  refine add_le_add (Auxiliary531.one_scal L β D _ (ENNReal.pow_ne_top ?_) E)
    (Auxiliary531.one_scal L β D _ (ENNReal.mul_ne_top (by simp) htT) Q)
  exact ENNReal.inv_ne_top.mpr ht

private noncomputable def density (L : ℕ) (β : ℝ≥0) (j m k : ℕ) (ℓ n : ℝ) : Test :=
  fun ω A B u v =>
    (((goodCuts L β j m ℓ ω u v).ncard : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β B) ^ k) /
      ENNReal.ofReal (n ^ j)

private theorem density_bound {L : ℕ} {β : ℝ≥0} {j m k : ℕ} {ℓ n : ℝ}
    (hn : 0 < n) (hm : 2 ≤ m) (hk : k ≤ 1) (hζ : 0 < zetaReal L β)
    (t : ℝ≥0∞) (ht : t ≠ 0) (htT : t ≠ ⊤)
    {ω : Config} (hfin : ∀ x, (cluster ω x).Finite)
    {A B : Set Site} (hA : A.Finite) (hB : B ∈ clusters ω)
    {u v w : Site} (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B) :
    density L β j m k ℓ n ω A B u v ≤
      2 ^ j * ((t⁻¹ ^ 2 * eventWeight m (ℓ * zetaReal L β) ω u w +
        t * ((1 + vol L β A + vol L β B) ^ 3 + dist n ω u w ^ (3 * j))) +
      (t⁻¹ ^ 2 * eventWeight m (ℓ * zetaReal L β) ω v w +
        t * ((1 + vol L β A + vol L β B) ^ 3 + dist n ω v w ^ (3 * j)))) := by
  have hBfin : B.Finite := by obtain ⟨b, rfl⟩ := hB; exact hfin b
  have hcl : B = cluster ω u := by
    obtain ⟨b, rfl⟩ := hB
    exact (cluster_eq_of_mem hu).symm
  have hvol (S : Set Site) (hS : S.Finite) :
      ENNReal.ofReal (normalizedVolume L β S) = vol L β S := by
    unfold normalizedVolume vol
    rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal
      (ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hS))]
  have hvolA : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hζ.le
  have hvolB : 0 ≤ normalizedVolume L β B := div_nonneg ENNReal.toReal_nonneg hζ.le
  have hk' : ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β B) ^ k) ≤
      1 + vol L β A + vol L β B := by
    interval_cases k
    · simp only [pow_zero, ENNReal.ofReal_one]
      exact le_self_add.trans le_self_add
    · simp only [pow_one, ENNReal.ofReal_add hvolA hvolB, hvol A hA, hvol B hBfin]
      rw [add_assoc]
      exact le_add_self
  apply cutoff_pair ht htT (dist_triangle hn (hcl ▸ hv) (hcl ▸ hw))
  · unfold density
    rw [mul_comm
      ((goodCuts L β j m ℓ ω u v).ncard : ℝ≥0∞), mul_div_assoc]
    refine mul_le_mul' hk' ?_ |>.trans_eq (mul_comm _ _)
    have hc : ((goodCuts L β j m ℓ ω u v).ncard : ℝ≥0∞) ≤ (pivotalDist ω u v : ℝ≥0∞) ^ j := by
      exact_mod_cast goodCuts_card_le L β j m ℓ ω (hcl ▸ hv)
    refine (ENNReal.div_le_div_right hc _).trans_eq ?_
    unfold dist
    rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_pow hn.le, ENNReal.ofReal_natCast]
    simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  · intro hd
    have hnon : (goodCuts L β j m ℓ ω u v).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      intro h
      apply hd
      simp [density, h]
    have hrs := (goodCuts_stretch (hcl ▸ hv) (hcl ▸ hw) hm hζ hfin hnon).2
    rcases hrs with hr | hr
    · simp only [eventWeight, hr, ite_true]
      exact le_self_add
    · simp only [eventWeight, hr, ite_true]
      exact le_add_self

private theorem two_ae {L : ℕ} {β : ℝ≥0} (f g : Test)
    (h : ∀ᵐ ω ∂percolationMeasure L β, ∀ B ∈ clusters ω, ∀ u ∈ B, ∀ v ∈ B,
      f ω (cluster ω 0) B u v = g ω (cluster ω 0) B u v) :
    two L β f = two L β g := by
  unfold two rootBracket
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  congr 1
  exact tsum_congr fun B => tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ =>
    tsum_congr fun y => by rw [hω B B.property.1 (y 0) (y 0).property (y 1) (y 1).property]

private theorem two_div (L : ℕ) (β : ℝ≥0) (f : Test) (d : ℝ≥0∞) (hd : d ≠ 0) :
    two L β (fun ω A B u w => f ω A B u w / d) = two L β f / d := by
  unfold two
  simp only [div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right]
  conv_lhs =>
    arg 1
    arg 3
    ext ω A
    rw [mul_comm]
  rw [Auxiliary532.rb_const_mul _ _ _ (ENNReal.inv_ne_top.mpr hd)]
  ac_rfl
private theorem density_mass {L : ℕ} {β : ℝ≥0} {j m k : ℕ} {ℓ n : ℝ}
    (hn : 0 < n) (hm : 2 ≤ m) (hk : k ≤ 1) (hζ : 0 < zetaReal L β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    {t : ℝ≥0∞} (ht : t ≠ 0) (htT : t ≠ ⊤)
    (q : ℕ) (hq : 4 ≤ q) (hqv : 6 ≤ q) (hqx : 6 * j ≤ q) :
    two L β (density L β j m k ℓ n) ≤
      2 ^ (j + 1) * (t⁻¹ ^ 3 * one L β (fun ω _ _ u w =>
        eventWeight m (ℓ * zetaReal L β) ω u w) +
        (1000 * t) * one L β (fun ω A B u w => 1 + rate L β A B ^ q +
          (vol L β A ^ q + vol L β B ^ q) + dist n ω u w ^ q)) := by
  classical
  let f : Test := fun ω A B u v => if A.Finite ∧ ∀ x, (cluster ω x).Finite then
    density L β j m k ℓ n ω A B u v else 0
  have hf : two L β (density L β j m k ℓ n) = two L β f := by
    apply two_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    intro B _ u _ v _
    have hboth : (cluster ω 0).Finite ∧ ∀ x, (cluster ω x).Finite := ⟨hω 0, hω⟩
    simp only [f, ite_eq_left hboth]
  rw [hf, pow_succ]
  let g : Test := fun ω A B u w => t⁻¹ ^ 2 * eventWeight m (ℓ * zetaReal L β) ω u w +
    t * ((1 + vol L β A + vol L β B) ^ 3 + dist n ω u w ^ (3 * j))
  refine (two_le_one hG hχ (2 ^ j) (ENNReal.pow_ne_top (by simp)) f g ?_).trans ?_
  · intro ω A B hB u hu v hv w hw
    dsimp only [f]
    split_ifs with h
    · exact density_bound hn hm hk hζ t ht htT h.2 h.1 hB hu hv hw
    · exact zero_le
  exact mul_le_mul_right (one_weight hβ ht htT hq hqv hqx) _

private theorem zero_mass {L : ℕ} {β : ℝ≥0} {j m k : ℕ} {ℓ n : ℝ}
    (hm : 2 ≤ m) (hζ : 0 < zetaReal L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hR : ¬ 2 ≤ ℓ * zetaReal L β) :
    two L β (density L β j m k ℓ n) = 0 := by
  classical
  rw [two_ae (density L β j m k ℓ n) (fun _ _ _ _ _ => 0) (by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
    intro B hB u hu v hv
    have hcl : B = cluster ω u := by
      obtain ⟨b, rfl⟩ := hB
      exact (cluster_eq_of_mem hu).symm
    have hnone : goodCuts L β j m ℓ ω u v = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hne
      exact hR ((goodCuts_stretch (hcl ▸ hv) (mem_cluster_self ω u) hm hζ hfin hne).1)
    simp [density, hnone])]
  simp [two, rootBracket]

private theorem exp_power_bound {ℓ s a P : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (ha : 0 < a) {N : ℕ} (hN : P + 6 ≤ s * N) :
    (ℓ⁻¹) ^ 6 * Real.exp (-a * ℓ ^ (-s)) ≤ ((N.factorial : ℝ) / a ^ N) * ℓ ^ P := by
  have hx : 0 < a * ℓ ^ (-s) := mul_pos ha (Real.rpow_pos_of_pos hℓ _)
  have hh := Real.pow_div_factorial_le_exp (a * ℓ ^ (-s)) hx.le N
  have hbound : Real.exp (-(a * ℓ ^ (-s))) ≤ (N.factorial : ℝ) / (a * ℓ ^ (-s)) ^ N := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx _)).mpr
    rw [one_mul, mul_comm (N.factorial : ℝ)]
    exact (div_le_iff₀ (show 0 < (N.factorial : ℝ) by positivity)).mp hh
  have hd : (ℓ ^ (-s)) ^ N = (ℓ ^ (s * N))⁻¹ := by
    rw [← Real.rpow_mul_natCast hℓ.le, neg_mul, Real.rpow_neg hℓ.le]
  calc
    _ ≤ (ℓ⁻¹) ^ 6 * ((N.factorial : ℝ) / (a * ℓ ^ (-s)) ^ N) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hbound) (by positivity)
    _ = ((N.factorial : ℝ) / a ^ N) * ℓ ^ (s * N - 6) := by
      rw [mul_pow, hd, inv_pow, ← Real.rpow_natCast ℓ 6, ← Real.rpow_neg hℓ.le,
        div_mul_eq_div_div, div_inv_eq_mul, mul_left_comm, ← Real.rpow_add hℓ]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hℓ hℓ₁ (by linarith)) (by positivity)

set_option linter.unusedVariables false in
/-- A long cut piece gives a short stretch from one contact to the exterior mark. Polynomial moments
absorb the cut count and the volume mark. -/
theorem cycle_long_stretch_small_piece_mass_of_inputs
    (h_pivotal_short_stretch_bound :     ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
            p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
            m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
              ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2)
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
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        ∀ k : ℕ, 1 ≤ k → k ≤ n →
          volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
          volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
            ENNReal.ofReal (z βt k))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (r : ℕ) (hr : 3 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P) (δ c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d ≥ (0 : ℝ), ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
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
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
          {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
          {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
        let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
          {b ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
            normalizedVolume L β (piece ω b x) < lam ^ γ ∧
              4 * m + 8 ≤ length ω u v (piece ω b x)}.ncard
        let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
          (count ω (y 0) (y 1) : ℝ≥0∞) *
            ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
          ENNReal.ofReal (lam * nχ ^ (r - 2))
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let taper := Real.exp (-c * aβ * m / Real.sqrt (lam ^ γ * zetaReal L β))
        taper ≤ Real.exp (-c' * M⁻¹ * lam ^ (-3 * γ / 8)) ∧
        ∀ k : ℕ, k ≤ 1 →
          mass k ≤ ENNReal.ofReal (C * lam ^ (-d) * taper) ∧
          mass k ≤ ENNReal.ofReal (C * lam ^ P) := by
  refine ⟨1 / 128, by norm_num, 1 / 256, by norm_num, 6, by norm_num, ?_⟩
  intro M
  by_cases hM : 2 ≤ M
  · let j := r - 2
    let q : ℕ := 6 * j + 6
    obtain ⟨Cq, hCq, hqdata⟩ := h_joining_pair_moments_and_power_tails q (by positivity)
      δ M c₀ K K' hδ hc₀ hc₁
    obtain ⟨_, _, Lq, hqdata⟩ := hqdata P 1 0 0 hP (by norm_num) (by simp) (by simp) 0
    obtain ⟨Cz, hCz, h0data⟩ := h_joining_pair_moments_and_power_tails 0 (by simp)
      δ M c₀ K K' hδ hc₀ hc₁
    obtain ⟨_, _, Lz, h0data⟩ := h0data 1 1 0 0 (by norm_num) (by norm_num) (by simp) (by simp) 0
    obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hwindow⟩ :=
      h_stopped_scale_window 0 2 (by simp) (by norm_num) δ M c₀ K K' hc₀ hc₁
    obtain ⟨Ls, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀
      (show 0 < min 1 (16 * Ca)⁻¹ by positivity)
    let s := 3 * γ / 8
    let b := (1 / 256 : ℝ) * M⁻¹
    have hs : 0 < s := by dsimp [s]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    obtain ⟨N, hN⟩ := exists_nat_ge ((P + 6) / s)
    have hPN : P + 6 ≤ s * (N : ℝ) := by simpa [mul_comm] using (div_le_iff₀ hs).mp hN
    let D := max Cq Cz
    let D₁ := 512 * Real.exp 1 * c⁻¹ ^ 3
    let D₂ := (3 + c⁻¹) * D
    let C₁ := (2 : ℝ) ^ (j + 1) * (D₁ + 1000 * D₂)
    let C₂ := C₁ * (1 + (N.factorial : ℝ) / b ^ N)
    have hD : 0 < D := hCq.trans_le (le_max_left _ _)
    have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
    have hD₂ : 0 < D₂ := by dsimp [D₂]; positivity
    have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
    have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
    refine ⟨C₂, hC₂, max (max 1 Ls) (max Lw (max Lq Lz)), ?_⟩
    intro L hL T hist β hβ hentry hT contacts n lam m choices piece length count mass a taper
    have hL₁ : 1 ≤ L := by omega
    obtain ⟨hβhalf, hlamup⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hist hβ hentry hT
    obtain ⟨hχ, hlam, _, _⟩ := Auxiliary269.stopped_facts hL₁ hβ hβhalf
    have hlamup := hlamup.trans (hsmall L (by omega) hL₁)
    have hlam₁ : lam ≤ 1 := hlamup.trans (min_le_left _ _)
    have hlams : lam ≤ (16 * Ca)⁻¹ := hlamup.trans (min_le_right _ _)
    have hβr : 0 < (β : ℝ) := by linarith
    have ha : 0 < a := div_pos (entryJ_pos hL₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβr (entryJ_pos hL₁))))
    have hentryₕ : entryS0 L / 2 ≤ flowTime L β := by
      have hs₀ : 0 ≤ entryS0 L := by unfold entryS0; positivity
      linarith
    obtain ⟨_, _, _, hGlow, _, _, hinv⟩ :=
      (hwindow L (by omega) T hist).2.2 β hβ hentryₕ hT
    have hlow : lam ≤ lam ^ (0.287 : ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by norm_num : (0.287 : ℝ) ≤ 1))
    have hGℓ := (mul_le_mul_of_nonneg_left hlow hc.le).trans hGlow
    have hG := (mul_pos hc hlam).trans_le hGℓ
    have hn : 0 < n := div_pos (mul_pos hG hχ) ha
    have hζ : 0 < zetaReal L β :=
      zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
    have hinv' : n⁻¹ ≤ Ca * lam ^ 2 := by
      rw [Real.rpow_two] at hinv
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹)).trans hinv
    obtain ⟨hm, hfloor⟩ : 8 ≤ m ∧ n * lam ^ (γ / 8) / 2 ≤ (m : ℝ) :=
      floor_scale hn hlam hlam₁ hγ₁ hCa hlams hinv'
    have hm₂ : 2 ≤ m := by omega
    have hB := (hist.1.2.2.2 (β : ℝ) β.coe_nonneg (by simpa using hβ) hentryₕ hT).2.2.2.2
    have hB' : Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) ≤ M := by
      simpa only [flowB, flowV, Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le,
        div_div, mul_comm (chiReal L β)] using hB
    let X := a * (m : ℝ) / Real.sqrt (lam ^ γ * zetaReal L β)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have htx : taper = Real.exp (-X / 128) := by dsimp only [taper, X]; congr 1; ring
    have htaper : taper ≤ Real.exp (-b * lam ^ (-s)) := by
      have hh := taper_exponent hG hχ ha hζ hlam (by linarith) hB' hfloor
      rw [htx, Real.exp_le_exp, show -b * lam ^ (-s) =
        -(((M⁻¹ / 2) * lam ^ (-3 * γ / 8)) / 128) by dsimp [b, s]; ring]
      simpa only [neg_div] using neg_le_neg
        (div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 128))
    refine ⟨by simpa only [b, s, neg_mul, neg_div] using htaper, ?_⟩
    intro k hk
    let R := lam ^ γ * zetaReal L β
    let t := ENNReal.ofReal taper
    have htaperpos : 0 < taper := Real.exp_pos _
    have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr htaperpos).ne'
    have htT : t ≠ ⊤ := ENNReal.ofReal_ne_top
    have ht₁ : t ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [htx, Real.exp_le_one_iff]; linarith)
    have hu : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam).mpr hlam₁
    have hGi : (ENNReal.ofReal (flowG L β))⁻¹ ≤ ENNReal.ofReal (c⁻¹ * lam⁻¹) := by
      rw [← ENNReal.ofReal_inv_of_pos hG, ← mul_inv]
      exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ hG (mul_pos hc hlam)).2 hGℓ)
    have hMbound : mass k ≤ ENNReal.ofReal (C₁ * lam⁻¹ ^ 6 * taper) := by
      let f : Test := fun ω A B u v => (count ω u v : ℝ≥0∞) *
        ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β B) ^ k)
      have heq : mass k = two L β (density L β j m k (lam ^ γ) n) / ENNReal.ofReal lam := by
        change two L β f / ENNReal.ofReal (lam * n ^ j) =
          two L β (fun ω A B u v => f ω A B u v / ENNReal.ofReal (n ^ j)) / ENNReal.ofReal lam
        rw [two_div L β f _ (ENNReal.ofReal_pos.mpr (pow_pos hn _)).ne']
        simp only [div_eq_mul_inv, ENNReal.ofReal_mul (show 0 ≤ lam from hlam.le)]
        rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (show 0 < lam from hlam)).ne')
          (Or.inl ENNReal.ofReal_ne_top)]
        ac_rfl
      rw [heq]
      by_cases hR : 2 ≤ R
      · have hpS := hqdata L (by omega) T hist β hβ hentry hT
        have hp0 := h0data L (by omega) T hist β hβ hentry hT
        have h0 : one L β (fun _ _ _ _ _ => 1) ≤ ENNReal.ofReal Cz := by
          rw [one_pair]
          simpa only [ENNReal.rpow_zero] using hp0.2.1
        have hY : one L β (fun _ A B _ _ => rate L β A B ^ q) ≤ ENNReal.ofReal Cq := by
          rw [one_pair]
          simpa only [rate, ENNReal.rpow_natCast] using hpS.2.1
        have hZ : one L β (fun _ A B _ _ => vol L β A ^ q + vol L β B ^ q) ≤ ENNReal.ofReal Cq := by
          rw [one_pair]
          simpa only [vol, ENNReal.rpow_natCast] using hpS.1
        have hdist : one L β (fun ω _ _ u w => dist n ω u w ^ q) ≤
            ENNReal.ofReal Cq / ENNReal.ofReal (flowG L β) := by
          simpa only [one, dist, ENNReal.rpow_natCast, ENNReal.ofReal_div_of_pos hG] using hpS.2.2.1
        have hCqD := ENNReal.ofReal_le_ofReal (show Cq ≤ D from le_max_left _ _)
        have hpoly := one_poly hβ q n (ENNReal.ofReal D)
          (h0.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) (hY.trans hCqD)
          (hZ.trans hCqD) (hdist.trans (ENNReal.div_le_div_right hCqD _))
        have hp : _ ≤ ENNReal.ofReal (D₂ * lam⁻¹ ^ 5) := calc
          _ ≤ 3 * ENNReal.ofReal D + ENNReal.ofReal D * ENNReal.ofReal (c⁻¹ * lam⁻¹) := by
            refine hpoly.trans (add_le_add le_rfl ?_)
            rw [div_eq_mul_inv]
            exact mul_le_mul_right hGi _
          _ = ENNReal.ofReal ((3 + c⁻¹ * lam⁻¹) * D) := by
            rw [← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            have h₁ : 1 ≤ lam⁻¹ ^ 5 := one_le_pow₀ hu
            have h₅ : lam⁻¹ ≤ lam⁻¹ ^ 5 := by
              simpa only [pow_one] using pow_le_pow_right₀ hu (show (1 : ℕ) ≤ 5 by norm_num)
            have hsum : 3 + c⁻¹ * lam⁻¹ ≤ (3 + c⁻¹) * lam⁻¹ ^ 5 := by
              rw [add_mul]
              exact add_le_add (by simpa only [mul_one] using
                mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (3 : ℝ)))
                (mul_le_mul_of_nonneg_left h₅ (inv_nonneg.mpr hc.le))
            simpa only [D₂, mul_right_comm _ D] using mul_le_mul_of_nonneg_right hsum hD.le)
        have hχ' : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
          rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
        have hratio := row_prefactor ha hG hχ hc hlam hlam₁ hγ₁ hGℓ hm hfloor
        have hE := one_event_le hL₁ hβ hG m R
          (ENNReal.ofReal (128 * Real.exp 1) * t ^ 8 *
            (ENNReal.ofReal (2 * c⁻¹ * lam⁻¹ ^ 2)) ^ 2) (fun U u => by
          have hrow := h_pivotal_short_stretch_bound L hL₁ β (NNReal.coe_pos.mp hβr) U u m R hm hR
          refine hrow.trans ?_
          rw [hχ', ← ENNReal.ofReal_div_of_pos (show 0 < a * (m : ℝ) by
            exact mul_pos ha (by exact_mod_cast (show 0 < m by omega)))]
          refine mul_le_mul' ?_ (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hratio) 2)
          rw [← ENNReal.ofReal_pow htaperpos.le, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [htx, ← Real.exp_nat_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [show -((β : ℝ) * a * (m : ℝ) / (8 * Real.sqrt R)) = -(β : ℝ) * X / 8 by dsimp [X, R]; ring]
          nlinarith only [mul_nonneg (sub_nonneg.mpr hβhalf) hX])
        have he : t⁻¹ ^ 3 * one L β (fun ω _ _ u w => eventWeight m R ω u w) ≤
            ENNReal.ofReal (D₁ * lam⁻¹ ^ 5) * t := by
          have h8 : t⁻¹ ^ 3 * t ^ 8 = t ^ 5 := by
            rw [show t⁻¹ ^ 3 * t ^ 8 = (t * t⁻¹) ^ 3 * t ^ 5 by ring,
              ENNReal.mul_inv_cancel ht htT, one_pow, one_mul]
          refine (mul_le_mul_right (hE.trans (mul_le_mul_left hGi _)) _).trans ?_
          rw [show t⁻¹ ^ 3 * (ENNReal.ofReal (c⁻¹ * lam⁻¹) *
              (ENNReal.ofReal (128 * Real.exp 1) * t ^ 8 * ENNReal.ofReal (2 * c⁻¹ * lam⁻¹ ^ 2) ^ 2)) =
              (ENNReal.ofReal (c⁻¹ * lam⁻¹) * ENNReal.ofReal (128 * Real.exp 1) *
                ENNReal.ofReal (2 * c⁻¹ * lam⁻¹ ^ 2) ^ 2) * (t⁻¹ ^ 3 * t ^ 8) by ring,
            h8, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), show c⁻¹ * lam⁻¹ * (128 * Real.exp 1) *
              (2 * c⁻¹ * lam⁻¹ ^ 2) ^ 2 = D₁ * lam⁻¹ ^ 5 by dsimp [D₁]; ring]
          exact mul_le_mul_right (by simpa using
            (pow_le_pow_right_of_le_one' ht₁ (show (1 : ℕ) ≤ 5 by norm_num))) _
        have htwo := density_mass (j := j) (ℓ := lam ^ γ) hn hm₂ hk hζ hβ hG hχ ht htT q
          (by dsimp [q]; omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
        refine (ENNReal.div_le_div_right (htwo.trans (mul_le_mul_right
          (add_le_add he (mul_le_mul_right hp _)) _)) _).trans_eq ?_
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (show 0 < lam from hlam)]
        simp (disch := positivity) only [C₁, t, ENNReal.ofReal_mul, ENNReal.ofReal_add,
          ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
        ring
      · rw [zero_mass hm₂ hζ hβ hR, ENNReal.zero_div]
        exact zero_le
    have hC₁₂ : C₁ ≤ C₂ := by
      have h : (1 : ℝ) ≤ 1 + (N.factorial : ℝ) / b ^ N := le_add_of_nonneg_right (by positivity)
      simpa only [C₂, mul_one] using mul_le_mul_of_nonneg_left h hC₁.le
    constructor
    · refine hMbound.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_neg hlam.le, Real.rpow_ofNat, ← inv_pow]
      gcongr
    · refine hMbound.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ C₁ * (lam⁻¹ ^ 6 * Real.exp (-b * lam ^ (-s))) := by rw [mul_assoc]; gcongr
        _ ≤ C₁ * ((N.factorial : ℝ) / b ^ N * lam ^ P) :=
          mul_le_mul_of_nonneg_left (exp_power_bound hlam hlam₁ hb hPN) hC₁.le
        _ ≤ _ := by rw [← mul_assoc]; dsimp [C₂]; gcongr; linarith
  · refine ⟨1, by norm_num, 0, ?_⟩
    intro L _ T h
    exact (hM h.1.2.2.1).elim

end Z6
end
