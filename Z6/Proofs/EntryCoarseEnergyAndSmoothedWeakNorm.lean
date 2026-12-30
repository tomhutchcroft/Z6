module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Concentration.FirstEdge
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.External.WeakLp
import Z6.Proofs.EntryDyadicKernelNormsAux
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryWalkPathDomination
import Z6.Proofs.LatticeWeakConvolutionAndPositiveMixture
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2

/-!
# Coarse marked energy and the smoothed weak norm

The first-edge inequality is iterated in convolution powers. For the dyadic pieces we test on
finite sets and sum the better of the mass and height bounds.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary1334

open Auxiliary523

abbrev Site := Fin 6 → ℤ

theorem walkTime {L : ℕ} (hL : 1 ≤ L) :
    flowTime L (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal ≤ entryR L := by
  have hj := entryJ_pos hL
  have hj1 : entryJ L ≤ 1 := by
    rw [entryJ, inv_le_one₀ (by exact_mod_cast rangeCount_pos hL)]
    exact_mod_cast rangeCount_pos hL
  let b := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
  have he : (b : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr
      (Real.rpow_le_one hj.le hj1 (by norm_num)))
  have hp : 0 < entryJ L ^ (1 / 100 : ℝ) := by positivity
  have hb : (b : ℝ) < 1 := by linarith
  have hw := entry_walk_path_domination L b (by exact_mod_cast hb)
  have hχ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw.2.1
  rw [← chiReal_coe, ENNReal.toReal_ofReal (by positivity), show 1 - (b : ℝ) = entryJ L ^ (1 / 100 : ℝ) by linarith] at hχ
  have hχp : 0 < chiReal L b := by
    rw [chiReal_coe]
    exact ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L b))) hw.2.2.ne
  refine (Real.log_le_log hχp hχ).trans ?_
  rw [entryR, Real.log_inv, Real.log_rpow hj, Real.log_inv]
  linarith [Real.log_nonpos hj.le hj1]

theorem four_bound (L : ℕ) (β : ℝ≥0) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let τ4 := τ2 ⋆ᵣ₊ τ2
    ∀ z, τ4 z ≤ (if z = 0 then 1 else 0) + 4 * (β : ℝ≥0∞) * (J ⋆ᵣ₊ τ4) z := by
  intro J τ τ2 τ4
  have h0 : τ 0 = 1 := by
    simp [τ, twoPoint, show {ω : Bond → Bool | (0 : Site) ∈ cluster ω 0} = univ from
      Set.eq_univ_of_forall fun _ => Relation.ReflTransGen.refl]
  have ha : ∀ z, atm z ≤ τ z := by intro z; by_cases hz : z = 0 <;> simp [atm, hz, h0]
  have h1 : ∀ z, τ z ≤ atm z + (β : ℝ≥0∞) * (J ⋆ᵣ₊ τ) z := by
    intro z
    by_cases hz : z = 0
    · simp [hz, atm, h0]
    rw [conv_eq, ← ENNReal.tsum_mul_left]
    refine (Auxiliary17.twoPoint_le_firstEdge L β hz).trans (le_add_left ?_)
    exact le_of_eq (tsum_congr fun y => by
      rw [ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc])
  have step (n : ℕ) (z : Site) :
      cp τ (n+1) z ≤ cp τ n z + (β : ℝ≥0∞) * (J ⋆ᵣ₊ cp τ (n+1)) z := by
    rw [cp_succ]
    refine (conv_mono h1 (fun _ => le_rfl) z).trans_eq ?_
    rw [conv_eq, ← conv_assoc, conv_eq (J ⋆ᵣ₊ τ)]
    simp_rw [add_mul, mul_assoc (β : ℝ≥0∞)]
    rw [tsum_add, ENNReal.tsum_mul_left, ← conv_eq, atm_conv]
  have key (n : ℕ) (z : Site) :
      cp τ n z ≤ atm z + (n : ℝ≥0∞) * β * (J ⋆ᵣ₊ cp τ n) z := by
    induction n with
    | zero => simp [cp]
    | succ n ih =>
      have hm (x : Site) : cp τ n x ≤ cp τ (n+1) x := by
        rw [cp_succ]
        exact (congrFun (atm_conv (cp τ n)) x).symm.le.trans (conv_mono ha (fun _ => le_rfl) x)
      refine (step n z).trans ((add_le_add_left ih _).trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, ← add_assoc]
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_right (conv_mono (fun _ => le_rfl) hm z) _)) le_rfl
  have he : τ4 = cp τ 4 := by
    change (cp τ 1 ⋆ᵣ₊ cp τ 1) ⋆ᵣ₊ (cp τ 1 ⋆ᵣ₊ cp τ 1) = _
    rw [cp_add, cp_add]
  rw [he]
  intro z
  simpa only [Nat.cast_ofNat, atm] using key 4 z

theorem marked_compare {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hv : 0 < flowV L β) (hc : 0 < chiReal L β)
    (htree : ∀ z, volumeMarkedTwoPoint L β z ≤ susceptibility L β * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z) :
    let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
    ∀ z, ENNReal.ofReal (markedKernel L β z) ≤ ENNReal.ofReal ((flowV L β)⁻¹) * (μ ⋆ᵣ₊ μ) z ∧
      ENNReal.ofReal ((flowV L β)⁻¹) * (μ ⋆ᵣ₊ μ) z =
        ENNReal.ofReal ((flowV L β)⁻¹ / chiReal L β ^ 2) * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z := by
  intro μ z
  have hm : (volumeMoment L β 2).toReal = chiReal L β * (flowV L β * chiReal L β ^ 2) := by
    rw [volumeMoment_two, volumeSecondMoment_toReal_eq hb, flowV, div_mul_cancel₀ _ (by positivity)]
  have hμ (y : Site) : μ y = ENNReal.ofReal (chiReal L β)⁻¹ * twoPoint L β y := by
    unfold μ normalizedTwoPoint
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (twoPoint_ne_top L β y)]
  have e : (μ ⋆ᵣ₊ μ) z =
      ENNReal.ofReal ((chiReal L β)⁻¹ ^ 2) * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z := by
    rw [conv_eq, conv_eq, ← ENNReal.tsum_mul_left, ENNReal.ofReal_pow (by positivity)]
    exact tsum_congr fun y => by rw [hμ, hμ, sq, mul_mul_mul_comm]
  have he : ENNReal.ofReal ((flowV L β)⁻¹) * (μ ⋆ᵣ₊ μ) z =
      ENNReal.ofReal ((flowV L β)⁻¹ / chiReal L β ^ 2) * (twoPoint L β ⋆ᵣ₊ twoPoint L β) z := by
    rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_pow, div_eq_mul_inv]
  refine ⟨?_, he⟩
  rw [he, markedKernel, hm, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right (ENNReal.ofReal_toReal_le.trans (htree z)) _).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  have hχ : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  rw [hχ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem energy {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {A : ℝ} (ha : 0 ≤ A) {F : Site → ℝ≥0∞}
    (hq : ∀ z, ENNReal.ofReal (markedKernel L β z) ≤ ENNReal.ofReal A * F z)
    (ht : (F ⋆ᵣ₊ F) 0 < ⊤) :
    markedSquareIntegral L β ≤ corrLength L β ^ 6 * A ^ 2 * ((F ⋆ᵣ₊ F) 0).toReal := by
  have h0 (x : Site) : 0 ≤ markedKernel L β x :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum : (∑' x, ENNReal.ofReal (markedKernel L β x ^ 2)) ≤
      ENNReal.ofReal (A ^ 2) * (F ⋆ᵣ₊ F) 0 := by
    rw [conv_eq, ← ENNReal.tsum_mul_left, ENNReal.ofReal_pow ha, sq]
    refine tsum_le_tsum fun x => ?_
    rw [ENNReal.ofReal_pow (h0 x), sq, zero_sub, mul_mul_mul_comm]
    simpa only [Auxiliary426.marked_neg] using mul_le_mul' (hq x) (hq (-x))
  have hI : ENNReal.ofReal (markedSquareIntegral L β) =
      ENNReal.ofReal (corrLength L β ^ 6) * ∑' x, ENNReal.ofReal (markedKernel L β x ^ 2) := by
    rw [markedSquareIntegral, ofReal_integral_eq_lintegral_ofReal (Auxiliary75.marked_fourier hb 0).2
        (Eventually.of_forall fun _ => sq_nonneg _), nuMeasure, lintegral_smul_measure,
      smul_eq_mul, Auxiliary501.parseval_real (Auxiliary75.marked_mass hb).1]
    congr 1
    refine lintegral_congr fun θ => ?_
    change _ = ‖markedKernelHat L β θ‖ₑ ^ 2
    conv_rhs => rw [Auxiliary426.marked_eq_re L β θ]
    exact (Auxiliary426.enorm_ofReal_sq _).symm
  have hI0 : 0 ≤ markedSquareIntegral L β := integral_nonneg fun _ => sq_nonneg _
  have hu := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.ne))
    (hI.le.trans (mul_le_mul_right hsum _))
  rwa [ENNReal.toReal_ofReal hI0, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (by positivity), ← mul_assoc] at hu

-- The dyadic mass/height split telescopes across the scale T, including
-- when the crossing lies outside the available range of indices.
theorem dyadic {D T : ℝ} (hd : 0 < D) (ht : 0 < T) (M : ℕ) (a : ℕ → ℝ≥0∞)
    (hm : ∀ n < M, a n ≤ ENNReal.ofReal (D * 2 ^ n))
    (hh : ∀ n < M, a n ≤ ENNReal.ofReal (D * T ^ 3 / (2 ^ n) ^ 2)) :
    ∑ n ∈ Finset.range M, a n ≤ ENNReal.ofReal (4 * D * T) := by
  let F (y : ℝ) := if y ≤ T then y else 4 * T - 2 * (T ^ 3 / y ^ 2)
  have hlarge (y : ℝ) (hy : T < y) : 2 * T ≤ F y := by
    rw [show F y = _ from ite_eq_right hy.not_ge]
    have : T ^ 3 / y ^ 2 ≤ T := by
      rw [div_le_iff₀ (by have := ht.trans hy; positivity), pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hy.le _) ht.le
    linarith
  have hf (y : ℝ) (hy : 0 < y) : 0 ≤ F y ∧ F y ≤ 4 * T := by
    by_cases h : y ≤ T
    · simp only [F, ite_eq_left h]; constructor <;> linarith
    refine ⟨le_trans (by positivity) (hlarge y (lt_of_not_ge h)), ?_⟩
    simp only [F, ite_eq_right h]
    exact sub_le_self _ (by positivity)

  have bound (m : ℕ) (h : m ≤ M) :
      ∑ n ∈ Finset.range m, a n ≤ ENNReal.ofReal (D * F (2 ^ m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp := mul_nonneg hd.le (hf (2 ^ m) (by positivity)).1
      have hy : (0 : ℝ) < 2 ^ m := by positivity
      by_cases h1 : (2 : ℝ) ^ m ≤ T
      · refine (add_le_add (ih (by omega)) (hm m h)).trans ?_
        rw [← ENNReal.ofReal_add hp (by positivity)]
        have h2 : 2 ^ m * 2 ≤ F (2 ^ m * 2) := by
          rcases le_or_gt ((2 : ℝ) ^ m * 2) T with h2 | h2
          · simp [F, h2]
          exact le_trans (by linarith) (hlarge _ h2)
        apply ENNReal.ofReal_le_ofReal
        rw [show F (2 ^ m) = _ from ite_eq_left h1]
        nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]
      · refine (add_le_add (ih (by omega)) (hh m h)).trans ?_
        rw [← ENNReal.ofReal_add hp (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h2 : ¬ (2 : ℝ) ^ m * 2 ≤ T := by linarith
        simp only [F, ite_eq_right h1, ite_eq_right h2]
        field_simp
        nlinarith [show 0 < D * T ^ 3 by positivity]
  exact (bound M le_rfl).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (hf _ (by positivity : (0 : ℝ) < 2 ^ M)).2 hd.le).trans_eq (by ring)))

theorem finite_test {χ ξ j B H : ℝ} (hc : 0 < χ) (hx : 0 < ξ) (hj : 0 < j)
    (hb : 0 < B) (hH : 0 < H) (hscale : j * ξ ^ 6 ≤ H * χ ^ 3)
    (K : Site → ℝ) (hK : ∀ x, 0 ≤ K x)
    (P : ℕ → Site → ℝ≥0∞)
    (hp : ∀ x, ENNReal.ofReal (χ * K x) ≤ ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, P n x)
    (hm : ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ → (∑' z, P n z) ≤ ENNReal.ofReal (B * 2 ^ n))
    (hh : ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
      (⨆ z, P n z) ≤ ENNReal.ofReal (B * j * 2 ^ n / (2 ^ n) ^ 3)) :
    weakN (ENNReal.ofReal ((ξ ^ 6)⁻¹) • Measure.count) (3/2) (fun x => ξ ^ 6 * K x) ≤
      ENNReal.ofReal (4 * (B * (1 + H))) := by
  apply Auxiliary221.weakN_le_of hx _ hK
  intro E hE
  have hN : 0 < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  -- The crossover scale is χ times the cube root of the scaled size of E.
  let v := (ξ ^ 6)⁻¹ * E.card
  let u := v ^ (1/3 : ℝ)
  let T := χ * u
  let D := B * (1 + H)
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 < u := by unfold u; positivity
  have ht : 0 < T := mul_pos hc hu
  have hd : 0 < D := by unfold D; positivity
  have hu3 : u ^ 3 = v := by
    unfold u
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    norm_num
  have hT : j * E.card ≤ H * T ^ 3 := by
    rw [show T = χ * u from rfl, mul_pow, hu3]
    calc j * E.card = (j * ξ ^ 6) * v := by unfold v; field_simp
      _ ≤ H * χ ^ 3 * v := mul_le_mul_of_nonneg_right hscale hv.le
      _ = _ := mul_assoc ..
  obtain ⟨M, hM, _⟩ := Auxiliary525.exists_M χ
  have hsum : ENNReal.ofReal (χ * ∑ x ∈ E, K x) ≤ ENNReal.ofReal (4 * D * T) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg hc.le (hK x))]
    have hpoint (x : Site) : ENNReal.ofReal (χ * K x) ≤ ∑ n ∈ Finset.range M, P n x :=
      (hp x).trans_eq (Auxiliary525.tsum_sub_range (fun n => P n x) M _ hM)
    refine (Finset.sum_le_sum (fun x _ => hpoint x)).trans ?_
    rw [Finset.sum_comm]
    apply dyadic hd ht
    · intro n hn
      refine ((sum_le_tsum E).trans (hm n ((hM n).mpr hn))).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (show B ≤ D by unfold D; nlinarith) (by positivity)
    · intro n hn
      have he (x : Site) := (le_iSup (P n) x).trans (hh n ((hM n).mpr hn))
      refine (Finset.sum_le_sum (fun x _ => he x)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN.le]
      apply ENNReal.ofReal_le_ofReal
      calc (E.card : ℝ) * (B * j * 2 ^ n / (2 ^ n) ^ 3) =
              B * (j * E.card) / (2 ^ n) ^ 2 := by field_simp
        _ ≤ B * (H * T ^ 3) / (2 ^ n) ^ 2 := by gcongr
        _ ≤ D * T ^ 3 / (2 ^ n) ^ 2 := by
          rw [← mul_assoc]
          have : B * H ≤ D := by unfold D; nlinarith
          gcongr
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * D * T)).mp hsum
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (1 - 1 / (3 / 2) : ℝ) = 1 / 3 by norm_num, Real.rpow_neg hv.le]
  change u⁻¹ * _ ≤ 4 * D
  rw [inv_mul_le_iff₀ hu, ← mul_le_mul_iff_right₀ hc]
  exact hreal.trans_eq (by unfold T; ring)

theorem smooth (L : ℕ) (β : ℝ≥0) (hc : 0 < chiReal L β) (x : Site) :
    ENNReal.ofReal (chiReal L β * ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ≤
      ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ twoPoint L β) x := by
  have eq (y : Site) : chiReal L β * (interaction L y * normalizedTwoPoint L β (x-y)) =
      interaction L y * (twoPoint L β (x-y)).toReal := by
    rw [normalizedTwoPoint, mul_left_comm, mul_div_cancel₀ _ hc.ne']
  rw [← tsum_mul_left, conv_eq]
  simp_rw [eq]
  have hn (y : Site) := mul_nonneg (Bridge.interaction_nonneg L y)
    (ENNReal.toReal_nonneg (a := twoPoint L β (x-y)))
  have hs : Summable fun y => interaction L y * (twoPoint L β (x-y)).toReal :=
    Summable.of_nonneg_of_le hn (fun y => mul_le_of_le_one_right
      (Bridge.interaction_nonneg L y) (by simpa using (ENNReal.toReal_mono
        ENNReal.one_ne_top (twoPoint_le_one L β (x-y)))))
      (Auxiliary17.summable_interaction L)
  rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact tsum_le_tsum fun y => by
    rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L y), ENNReal.ofReal_toReal (twoPoint_ne_top L β _)]

theorem distribution {W C ξ : ℝ} (hw : 0 < W) (hC : W ^ (3/2 : ℝ) ≤ C)
    {K : Site → ℝ}
    (hn : weakN (ENNReal.ofReal ((ξ ^ 6)⁻¹) • Measure.count) (3/2)
      (fun x => ξ ^ 6 * K x) ≤ ENNReal.ofReal W) (ℓ : ℝ) (hl : 0 < ℓ) :
    ENNReal.ofReal (ξ ^ (-6 : ℤ)) * Measure.count {z | ℓ < ξ ^ 6 * K z} ≤
      ENNReal.ofReal (C * ℓ ^ (-(3 / 2) : ℝ)) := by
  let m := Real.toNNReal ((ξ ^ 6)⁻¹) • (Measure.count : Measure Site)
  have : SigmaFinite m := MeasureTheory.SMul.sigmaFinite _
  have hk : weakK m (3 / 2) (fun z => ξ ^ 6 * K z) ≤ ENNReal.ofReal W :=
    (Auxiliary24.weakK_le_weakN (by norm_num) (measurable_of_countable _)).trans hn
  have hkr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal hw.le] at hkr
  have hm := Auxiliary24.meas_lt_le_of_weakK (by norm_num) (hk.trans_lt ENNReal.ofReal_lt_top).ne hl
  rw [zpow_neg, zpow_ofNat]
  change m {z | ℓ < ξ ^ 6 * K z} ≤ _
  refine (measure_mono (fun z hz => lt_of_lt_of_le (show ℓ < ξ ^ 6 * K z from hz) (le_abs_self _))).trans (hm.trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow ENNReal.toReal_nonneg hkr (by norm_num)).trans hC) (by positivity))

theorem scale {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hc : 0 < chiReal L β)
    (ht : 1 * entryR L ≤ flowTime L β)
    {Q : ℝ} (hq : 0 < entryQJ L) (hQ : entryJ L * entryQJ L ^ 3 ≤ Q)
    (hs : |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ 1 / 2) :
    1 / 2 ≤ flowV L β ∧ 0 < corrLength L β ∧ 1 ≤ entryJ L * chiReal L β ∧
      entryJ L * corrLength L β ^ 6 ≤ 8 * Q * chiReal L β ^ 3 := by
  have hj := entryJ_pos hL
  have h : (entryJ L)⁻¹ ≤ chiReal L β := by
    apply (Real.log_le_log_iff (by positivity) hc).mp
    rw [one_mul, entryR, flowTime] at ht
    linarith
  have hs' : |flowS L β / entryQJ L - 1| ≤ 1 / 2 := by
    linarith [abs_nonneg (flowG L β - 1), abs_nonneg (flowV L β - 1)]
  have hs0 := (abs_le.mp hs').1
  have hs1 := (abs_le.mp hs').2
  have hsp := (div_pos_iff_of_pos_right hq).mp
    (show 0 < flowS L β / entryQJ L by linarith)
  have hsu := (div_le_iff₀ hq).mp (show flowS L β / entryQJ L ≤ 2 by linarith)
  have he : corrLength L β ^ 2 = flowS L β * chiReal L β := by
    rw [corrLength_sq, flowS, div_mul_cancel₀ _ hc.ne']
  refine ⟨?_, ?_, by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hj).mp h, ?_⟩
  · linarith [neg_le_abs (flowV L β - 1), abs_nonneg (flowG L β - 1),
      abs_nonneg (flowS L β / entryQJ L - 1)]
  · exact Real.sqrt_pos.mpr ((div_pos_iff_of_pos_right hc).mp hsp)
  calc
    _ = entryJ L * (flowS L β * chiReal L β) ^ 3 := by rw [← he]; ring
    _ ≤ entryJ L * (2 * entryQJ L * chiReal L β) ^ 3 := by gcongr
    _ = 8 * (entryJ L * entryQJ L ^ 3) * chiReal L β ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem fourth_at_zero {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ) ≤ 2)
    {D : ℝ} (hd : 0 < D) (hj : 0 < entryJ L) (hc : 0 < chiReal L β)
    (hs : let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (D * entryJ L * chiReal L β)) :
    let τ2 := twoPoint L β ⋆ᵣ₊ twoPoint L β
    let F := (τ2 ⋆ᵣ₊ τ2) 0
    F < ⊤ ∧ F.toReal ≤ 1 + 8 * D * (entryJ L * chiReal L β) := by
  intro τ2 F
  have he : (β : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    simpa using ENNReal.ofReal_le_ofReal hb
  have h : F ≤ ENNReal.ofReal (1 + 8 * D * (entryJ L * chiReal L β)) := by
    refine (four_bound L β 0).trans ?_
    simp only [ite_true]
    refine (add_le_add le_rfl (mul_le_mul' (mul_le_mul_right he 4)
      ((le_iSup _ 0).trans hs))).trans_eq ?_
    rw [show (1 : ℝ) + 8 * D * (entryJ L * chiReal L β) =
        1 + 4 * 2 * (D * entryJ L * chiReal L β) by ring,
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4 * 2),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, (ENNReal.le_ofReal_iff_toReal_le
    (h.trans_lt ENNReal.ofReal_lt_top).ne (by positivity)).mp h⟩

theorem scalar {j χ ξ V F I H D C : ℝ} (hj : 0 < j) (hc : 0 < χ) (hx : 0 < ξ)
    (hv : 1 / 2 ≤ V) (hf : 0 ≤ F) (hH : 0 < H) (hd : 0 < D)
    (hχ : 1 ≤ j * χ) (hscale : j * ξ ^ 6 ≤ H * χ ^ 3)
    (ht : F ≤ 1 + 8 * D * (j * χ)) (hi : I ≤ ξ ^ 6 * (V⁻¹ / χ ^ 2) ^ 2 * F)
    (hc4 : 4 ≤ C) (hC : 4 * (H * (1 + 8 * D)) ≤ C) :
    I ≤ C ∧ I ≤ C * ξ ^ 6 / χ ^ 4 * F ∧
      C * ξ ^ 6 / χ ^ 4 * F ≤ C ^ 2 * (1 + (j * χ)⁻¹) := by
  have hv0 : 0 < V := by linarith
  have hv2 : V⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hv0]; linarith
  have hcp : 0 < C := by linarith
  have h1 : I ≤ 4 * (ξ ^ 6 / χ ^ 4 * F) := by
    refine hi.trans ?_
    calc ξ ^ 6 * (V⁻¹ / χ ^ 2) ^ 2 * F ≤ ξ ^ 6 * (2 / χ ^ 2) ^ 2 * F := by gcongr
      _ = _ := by ring
  have h2 : ξ ^ 6 / χ ^ 4 * F ≤ H * (1 + 8 * D) := by
    calc
      _ ≤ ξ ^ 6 / χ ^ 4 * ((1 + 8 * D) * (j * χ)) := by gcongr; linarith
      _ = j * ξ ^ 6 * (1 + 8 * D) / χ ^ 3 := by field_simp
      _ ≤ H * χ ^ 3 * (1 + 8 * D) / χ ^ 3 := by gcongr
      _ = _ := by field_simp
  rw [mul_div_assoc, mul_assoc C]
  have h3 : H * (1 + 8 * D) ≤ C := by linarith
  refine ⟨h1.trans (by linarith), h1.trans (by gcongr), ?_⟩
  calc
    _ ≤ C * C := mul_le_mul_of_nonneg_left (h2.trans h3) hcp.le
    _ ≤ _ := by rw [sq]; exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

end Auxiliary1334

open Auxiliary1334 in
/-- The distributional bound uses the same scaled counting measure as the weak norm. -/
theorem entry_coarse_energy_and_smoothed_weak_norm_of_inputs
    (h_entry_marked_two_point_tree_bounds : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let χ := susceptibility L β
    ∀ z, volumeMarkedTwoPoint L β z ≤ χ * τ2 z ∧
      volumeSquaredMarkedTwoPoint L β z ≤ χ ^ 3 * τ2 z + 2 * χ ^ 2 * (τ ⋆ᵣ₊ τ2) z)
    (h_entry_coarse_stopped_intensity_range :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ε₀ Cstar T : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 2 → 0 < Cstar →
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
      te ≤ T → T ≤ entryS0 L →
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L γ → flowTime L γ ≤ T → good γ) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        βe ≤ β ∧ (β : ℝ) - βe ≤ 2 * Real.exp (-te) ∧ (β : ℝ) ≤ 2 ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2)
    (h_entry_coarse_square_stop_closes :
    ∃ εmax Cenv C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < Cenv ∧ 0 < C ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 2 * C < Cstar →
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
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let exits : Set ℝ := {t | te ≤ t ∧ t ≤ entryS0 L ∧
        ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧ flowTime L b = t ∧ ¬ good b}
      let T := sInf (insert (entryS0 L) exits)
      T = entryS0 L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let χ := chiReal L β
        let f (θ : UnitAddTorus (Fin 6)) := ‖Jhat θ‖ / (1 + χ * d θ) ^ 4
        Integrable f ∧
        stop₃ β ≤ ENNReal.ofReal (Cenv * χ ^ 4 * ∫ θ, f θ) ∧
        Cenv * χ ^ 4 * (∫ θ, f θ) ≤ C * j * χ + C * j * entryR L ^ 6 ∧
        stop₃ β < ENNReal.ofReal (Cstar * j * χ))
    (h_entry_stopped_dyadic_history_and_kernel_bounds :
    ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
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
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
      let τ := twoPoint L β
      let χ := chiReal L β
      let j := entryJ L
      let qJ := entryQJ L
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        1 / 2 ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
        stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
      (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
          (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
        ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
          let Y := (2 : ℝ) ^ n
          (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
          (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
          ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
              ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
      (3 < r + s + m →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
          (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
            ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
      (let K1 := J ⋆ᵣ₊ τ
       let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
       let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
       (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
       (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
       (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
       (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
       (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
       0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0))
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
        te ≤ flowTime L β → flowTime L β ≤ T → good β)) :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ4 := τ2 ⋆ᵣ₊ τ2
      let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
      let K := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
      let ξ := corrLength L β
      let χ := chiReal L β
      0 < flowV L β ∧ 0 < ξ ∧ 0 < χ ∧ τ4 0 < ⊤ ∧
      (∀ z, ENNReal.ofReal (markedKernel L β z) ≤ ENNReal.ofReal ((flowV L β)⁻¹) * (μ ⋆ᵣ₊ μ) z) ∧
      (∀ z, τ4 z ≤ (if z = 0 then 1 else 0) + 4 * (β : ℝ≥0∞) * (J ⋆ᵣ₊ τ4) z) ∧
      markedSquareIntegral L β ≤ C * ξ ^ 6 / χ ^ 4 * (τ4 0).toReal ∧
      C * ξ ^ 6 / χ ^ 4 * (τ4 0).toReal ≤ C ^ 2 * (1 + (entryJ L * χ)⁻¹) ∧
      ∀ ℓ > (0 : ℝ), ENNReal.ofReal (ξ ^ (-6 : ℤ)) *
        Measure.count {z | ℓ < ξ ^ 6 * K z} ≤ ENNReal.ofReal (C * ℓ ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨Li, -, hi⟩ := h_entry_coarse_stopped_intensity_range
  obtain ⟨es, _, A, hes, -, -, ha, square⟩ := h_entry_coarse_square_stop_closes
  obtain ⟨ed, _, hed, -, -, dy⟩ := h_entry_stopped_dyadic_history_and_kernel_bounds
  obtain ⟨eb, _, Dmin, heb, heb', -, -, boot⟩ := h_entry_coarse_bootstrap_setup
  obtain ⟨B, hb, pieces⟩ := dy 1 1 1 1 1 le_rfl (by decide) le_rfl (by decide) le_rfl (by decide)
  let ε := min es (min ed eb)
  have he : 0 < ε := lt_min hes (lt_min hed heb)
  have he' : ε ≤ eb := (min_le_right _ _).trans (min_le_right _ _)
  have he2 := he'.trans heb'
  let D := max Dmin (1 + 2 * A)
  have hd1 : 1 ≤ D := (show 1 ≤ 1 + 2 * A by linarith).trans (le_max_right _ _)
  have hd := zero_lt_one.trans_le hd1
  obtain ⟨Ls, -, hs⟩ := square ε D he (min_le_left _ _)
    ((show 2 * A < 1 + 2 * A by linarith).trans_le (le_max_right _ _))
  obtain ⟨Lb, -, hboot⟩ := boot ε he he' D (le_max_left _ _)
  obtain ⟨Ld, -, hdy⟩ := pieces ε D he ((min_le_right _ _).trans (min_le_left _ _)) hd1
  obtain ⟨_, Q, -, hq, param⟩ := entry_parameters.2
  let H := 8 * Q
  have hH : 0 < H := by unfold H; positivity
  let W := 4 * (B * D * (1 + H))
  have hw : 0 < W := by unfold W; positivity
  let C := max (max 4 (4 * (H * (1 + 8 * D)))) (max W (W ^ (3/2 : ℝ)))
  have h4 : 4 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC : 4 * (H * (1 + 8 * D)) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hW : W ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hW' : W ^ (3/2 : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨1, C, one_pos, hw.trans_le hW, max 1 (max Li (max Ls (max Lb Ld))), le_max_left _ _, ?_⟩
  intro L hL
  obtain ⟨hL, hLi, hLs, hLb, hLd⟩ : 1 ≤ L ∧ Li ≤ L ∧ Ls ≤ L ∧ Lb ≤ L ∧ Ld ≤ L := by
    simpa only [max_le_iff] using hL
  obtain ⟨-, -, hte, -, hQ, -, -, -, -, -, -, -, -, -, -, -, good⟩ := hboot L hLb
  -- Square closure identifies the exit in the bootstrap hypothesis with the full endpoint.
  have hclose := (hs L hLs).1
  rw [hclose] at good hte
  have intensity := hi L hLi ε D (entryS0 L) he he2 hd hte.le le_rfl good
  have decomp := hdy L hLd (entryS0 L) hte.le le_rfl good
  have hj := entryJ_pos hL
  have point (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (ht : 1 * entryR L ≤ flowTime L β) (ht' : flowTime L β ≤ entryS0 L) :
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ4 := τ2 ⋆ᵣ₊ τ2
      let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
      let K := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
      let ξ := corrLength L β
      let χ := chiReal L β
      markedSquareIntegral L β ≤ C ∧
      latticeWeakNorm L β (3 / 2) K ≤ ENNReal.ofReal C ∧
      0 < flowV L β ∧ 0 < ξ ∧ 0 < χ ∧ τ4 0 < ⊤ ∧
      (∀ z, ENNReal.ofReal (markedKernel L β z) ≤ ENNReal.ofReal ((flowV L β)⁻¹) * (μ ⋆ᵣ₊ μ) z) ∧
      (∀ z, τ4 z ≤ (if z = 0 then 1 else 0) + 4 * (β : ℝ≥0∞) * (J ⋆ᵣ₊ τ4) z) ∧
      markedSquareIntegral L β ≤ C * ξ ^ 6 / χ ^ 4 * (τ4 0).toReal ∧
      C * ξ ^ 6 / χ ^ 4 * (τ4 0).toReal ≤ C ^ 2 * (1 + (entryJ L * χ)⁻¹) ∧
      ∀ ℓ > (0 : ℝ), ENNReal.ofReal (ξ ^ (-6 : ℤ)) *
        Measure.count {z | ℓ < ξ ^ 6 * K z} ≤ ENNReal.ofReal (C * ℓ ^ (-(3 / 2) : ℝ)) := by
    intro J τ τ2 τ4 μ K ξ χ
    have hc1 : 1 ≤ χ := one_le_chiReal (by simpa using hβ)
    have hc := zero_lt_one.trans_le hc1
    have ht0 := (walkTime hL).trans (show entryR L ≤ flowTime L β by simpa using ht)
    have hg := good β hβ ht0 ht'
    have hβ2 := (intensity β hβ ht0 ht').2.2.1
    obtain ⟨hv, hx, hjc, hscale⟩ := Auxiliary1334.scale hL (β := β) hc ht hQ
      (param L hL).2.2.2 (hg.1.trans he2)
    have hv0 : 0 < flowV L β := lt_of_lt_of_le (by norm_num) hv
    obtain ⟨htop, hf⟩ := fourth_at_zero (β := β) hβ2 hd hj hc hg.2.2
    have hm := marked_compare hβ hv0 hc (fun z => (h_entry_marked_two_point_tree_bounds L β hβ z).1)
    have hI := energy hβ (F := τ2) (A := (flowV L β)⁻¹ / χ ^ 2) (by positivity)
      (fun z => (hm z).1.trans_eq (hm z).2) htop
    obtain ⟨hiC, hi1, hi2⟩ := scalar hj hc hx hv ENNReal.toReal_nonneg hH hd hjc hscale hf hI h4 hC
    obtain ⟨P, hp, hbnd⟩ := (decomp β hβ hc1 ht').2.1
    have hn : latticeWeakNorm L β (3/2) K ≤ ENNReal.ofReal W := by
      apply finite_test hc hx hj (mul_pos hb hd) hH hscale K
        (fun x => tsum_nonneg fun y => mul_nonneg (Bridge.interaction_nonneg L y)
          (normalizedTwoPoint_nonneg L β (x-y))) P
      · intro x
        refine (smooth L β hc x).trans ?_
        simpa only [one_ne_zero, ite_false, zero_add, Function.iterate_zero, id_eq] using hp x
      · intro n h
        simpa only [pow_one] using (hbnd n h).1
      · intro n h
        simpa only [pow_one] using (hbnd n h).2.1
    exact ⟨hiC, hn.trans (ENNReal.ofReal_le_ofReal hW), hv0, hx, hc, htop,
      fun z => (hm z).1, four_bound L β, hi1, hi2, distribution hw hW' hn⟩
  exact ⟨fun β hβ ht ht' => ⟨(Auxiliary75.marked_fourier hβ 0).2, (point β hβ ht ht').1⟩,
    fun β hβ ht ht' => (point β hβ ht ht').2.1, fun β hβ ht ht' => (point β hβ ht ht').2.2⟩

end Z6
