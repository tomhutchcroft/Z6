module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.Brackets
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.Wiring.Collapse

/-!
# Weighted dyadic estimates on the walk interval

The initial bounds give the hypotheses of the positive-scale decomposition. For the finitely many
ranges where the triangle estimate need not be small, the singleton root cluster gives a strictly
positive contribution to the attachment formula.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary518

private theorem flowG_uniform_pos {L : ℕ} {t : ℝ≥0} (hL : 1 ≤ L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    ∃ g > (0 : ℝ), ∀ b : ℝ≥0, b ≤ t → g ≤ flowG L b := by
  classical
  let x : Fin 6 → ℤ := Pi.single 0 1
  have hx : x ≠ 0 := by intro h; simpa [x] using congrFun h 0
  let R := ∑' y : (Fin 6 → ℤ), (Bridge.boxKernel L s(0, y) : ℝ)
  let j := interaction L x
  have hj : 0 < j := Foundations.interaction_single_pos hL
  have hR : 0 ≤ R := tsum_nonneg fun _ => NNReal.coe_nonneg _
  have hχt := chiReal_pos (L := L) (by simpa using ht : ENNReal.ofReal (t : ℝ) < _)
  refine ⟨Real.exp (-(t : ℝ) * R) * j / chiReal L t ^ 2,
    div_pos (mul_pos (Real.exp_pos _) hj) (sq_pos_of_pos hχt), ?_⟩
  intro b hbt
  have hb := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have hχ := chiReal_pos (L := L) (by simpa using hb : ENNReal.ofReal (b : ℝ) < _)
  have hχle : chiReal L b ≤ chiReal L t := by
    rw [chiReal_coe, chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top ht).ne (susceptibility_mono L hbt)
  let A : Finset (Fin 6 → ℤ) := {0}
  have hA : x ∉ A := by simpa [A] using hx
  have h1 : ENNReal.ofReal j ≤ attachMoment L b A 1 := by
    have hOff : 1 ≤ offMoment L b A 1 x := by
      simp only [offMoment, pow_one, clusterOff_of_notMem hA]
      calc
        1 = ∫⁻ _ : Bond → Bool, 1 ∂percolationMeasure L b := by simp
        _ ≤ _ := lintegral_mono fun ω => by
          rw [← ENat.toENNReal_one, ENat.toENNReal_le, ← Set.encard_singleton x]
          exact Set.encard_le_encard (Set.singleton_subset_iff.mpr (mem_cluster_self _ _))
    have hterm := le_tsum (fun y : {y : (Fin 6 → ℤ) // y ∉ A} =>
      ENNReal.ofReal (attachWeight L A y) * offMoment L b A 1 y) ⟨x, hA⟩
    exact (by simpa [j, attachWeight, A] using
      (mul_le_mul_right hOff (ENNReal.ofReal j)) :
        ENNReal.ofReal j ≤ ENNReal.ofReal (attachWeight L A x) * offMoment L b A 1 x).trans hterm
  have hp : ENNReal.ofReal (Real.exp (-(t : ℝ) * R)) ≤
      percolationMeasure L b {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} := by
    open PercLib.Percolation.Bond in
    have he := law_all_closed_exponential (fun y : (Fin 6 → ℤ) => s(0, y))
      (fun _ _ h => Sym2.congr_right.1 h) (Bridge.boxKernel L) b (Bridge.boxKernel_summable L 0)
    rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
      (measurableSet_cluster_eq 0 _)]
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans (he.symm.le.trans (measure_mono ?_))
    · exact mul_le_mul_of_nonneg_right (neg_le_neg (NNReal.coe_le_coe.mpr hbt)) hR
    · intro ω hall
      change cluster (Bridge.toBondConfig ω) 0 = (A : Set (Fin 6 → ℤ))
      simp only [A, Finset.coe_singleton]
      apply le_antisymm _ (Set.singleton_subset_iff.mpr (mem_cluster_self _ _))
      intro y hy
      change Relation.ReflTransGen _ (0 : (Fin 6 → ℤ)) y at hy
      induction hy with
      | refl => exact Set.mem_singleton _
      | @tail u v _ huv ih =>
        obtain rfl : u = 0 := ih
        obtain ⟨hne, hop⟩ := huv
        exact (hall v ((Bridge.toBondConfig_apply ω ⟨s(0, v),
          Sym2.mk_isDiag_iff.not.mpr hne⟩).mp hop)).elim
  obtain ⟨hfin, hd, he, _⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hb
  have hmass : ENNReal.ofReal (Real.exp (-(t : ℝ) * R) * j) ≤
      clusterAverage L b (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L b A 1) := by
    trans percolationMeasure L b {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} * attachMoment L b A 1
    · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul' hp h1
    · rw [clusterAverage, lintegral_comp_cluster_eq_tsum hb
        (fun C => finLift (fun A => (A.card : ℝ≥0∞) * attachMoment L b A 1) C / C.encard)]
      simpa only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, A,
        Finset.card_singleton, Nat.cast_one, ENat.toENNReal_one, one_mul, div_one] using
        (le_tsum (fun C : Finset (Fin 6 → ℤ) =>
        percolationMeasure L b {ω | cluster ω 0 = (C : Set (Fin 6 → ℤ))} *
          (finLift (fun D => (D.card : ℝ≥0∞) * attachMoment L b D 1) C /
            ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞))) A)
  rw [← he] at hmass
  rw [flowG, hd.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)]
  exact (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hj.le)
    (sq_pos_of_pos hχ) (pow_le_pow_left₀ hχ.le hχle 2)).trans
    (div_le_div_of_nonneg_right (by
      simpa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hj.le)] using
        ENNReal.toReal_mono hfin.ne hmass) (sq_nonneg _))

/-- If susceptibility were constant on a nontrivial interval, its derivative
would vanish at an interior point, contradicting positivity of G. -/
private theorem le_of_chi_le {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L)
    (hχ : chiReal L γ ≤ chiReal L β) : γ ≤ β := by
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := exists_between h
  have hp : 0 < (b : ℝ) := β.coe_nonneg.trans_lt (NNReal.coe_lt_coe.mpr hb)
  have hm {x y : ℝ≥0} (hxy : x ≤ y) (hy : y ≤ γ) : chiReal L x ≤ chiReal L y := by
    rw [chiReal_coe, chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top
      ((ENNReal.coe_le_coe.mpr hy).trans_lt hγ)).ne (susceptibility_mono L hxy)
  have he : chiReal L =ᶠ[𝓝 (b : ℝ)] fun _ => chiReal L β := by
    filter_upwards [Ioo_mem_nhds (NNReal.coe_lt_coe.mpr hb) (NNReal.coe_lt_coe.mpr hb')]
      with x hx
    have h₁ : β ≤ x.toNNReal := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hx.1.le
    have h₂ : x.toNNReal ≤ γ := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hx.2.le
    have hx' : 0 ≤ x := β.coe_nonneg.trans hx.1.le
    simpa only [Real.coe_toNNReal x hx'] using
      le_antisymm ((hm h₂ le_rfl).trans hχ) (hm h₁ h₂)
  obtain ⟨g, hg, hgb⟩ := flowG_uniform_pos hL hγ
  have hpos := hg.trans_le (hgb b hb'.le)
  rw [flowG_eq_deriv L hp, he.deriv_eq, deriv_const, zero_div] at hpos
  exact lt_irrefl _ hpos

/-- The walk cutoff absorbs the logarithm at the cost of a small power. -/
private theorem walk_log_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : β ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal) {C : ℝ} (hC : 0 < C) :
    C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ≤
      C * entryJ L ^ (1 - 1 / 100 : ℝ) := by
  have hj := entryJ_pos hL
  have hj₁ : entryJ L ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast rangeCount_pos hL
  have hcut := Real.rpow_le_one hj.le hj₁ (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hβ' := NNReal.coe_le_coe.mpr hβ
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hcut)] at hβ'
  have hd : entryJ L ^ (1 / 100 : ℝ) ≤ 1 - (β : ℝ) := by linarith
  have hp := Real.rpow_pos_of_pos hj (1 / 100 : ℝ)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp.trans_le hd))
  calc
    _ ≤ C * entryJ L * (entryJ L ^ (1 / 100 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left ((by linarith : 1 + Real.log ((1 - (β : ℝ))⁻¹) ≤
        (1 - (β : ℝ))⁻¹).trans (inv_anti₀ hp hd)) (mul_pos hC hj).le
    _ = _ := by rw [Real.rpow_sub hj, Real.rpow_one, mul_assoc, ← div_eq_mul_inv]

/-- The triangle estimate gives a uniform lower bound for all sufficiently
large ranges. Keep the fixed-range bounds for the finite initial segment. -/
private theorem walk_flow_lower {C : ℝ}
    (hsub : ∀ L : ℕ, 1 ≤ L →
      ((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal : ℝ≥0∞) < criticalIntensity L)
    (hloss : ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, β ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal →
      1 - flowG L β ≤ C * entryJ L ^ (1 - 1 / 100 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0,
      β ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal → c ≤ flowG L β := by
  have hcount : Tendsto rangeCount atTop atTop :=
    tendsto_atTop_mono (fun L => (Nat.le_mul_of_pos_left L (by norm_num)).trans
      (two_mul_le_rangeCount L)) tendsto_id
  have hj : Tendsto entryJ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hcount)
  have hlim : Tendsto (fun L => C * entryJ L ^ (1 - 1 / 100 : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 - 1 / 100 : ℝ) ≠ 0), mul_zero] using
      (hj.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100))).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hfin (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L → L ≤ n →
      ∀ β : ℝ≥0, β ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal → c ≤ flowG L β := by
    induction n with
    | zero => exact ⟨1, one_pos, fun L hL hn => by omega⟩
    | succ n ih =>
      obtain ⟨c, hc, hf⟩ := ih
      obtain ⟨g, hg, hg'⟩ := flowG_uniform_pos (Nat.succ_pos n) (hsub _ (Nat.succ_pos n))
      refine ⟨min c g, lt_min hc hg, fun L hL hn β hβ => ?_⟩
      rcases hn.eq_or_lt with rfl | hlt
      · exact (min_le_right _ _).trans (hg' β hβ)
      · exact (min_le_left _ _).trans (hf L hL (Nat.le_of_lt_succ hlt) β hβ)
  obtain ⟨c, hc, hf⟩ := hfin N
  refine ⟨min c (1/2), lt_min hc (by norm_num), fun L hL β hβ => ?_⟩
  rcases le_total L N with h | h
  · exact (min_le_left _ _).trans (hf L hL h β hβ)
  · refine (min_le_right _ _).trans ?_
    have hsmall : C * entryJ L ^ (1 - 1 / 100 : ℝ) < 1 / 2 := hN L h
    linarith [hloss L hL β hβ]

end Auxiliary518

open Auxiliary518

set_option linter.unusedVariables false in
/-- The three dyadic hypotheses hold throughout the walk interval. The display singles out orders 1, 2
and 1. The other dyadic conclusions apply on the same interval, with each set of fixed integer
orders preceding its constants. -/
theorem entry_walk_weighted_dyadic_bound_of_inputs
    (h_entry_positive_scale_decomposition :
      ∀ (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀),
    ∃ Cnorm : ℝ, 0 < Cnorm ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let χ := chiReal L β
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ χ →
      c ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
      (let τγ := twoPoint L γ
       let τγ2 := τγ ⋆ᵣ₊ τγ
       (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
         ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
    (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
        (if a = 0 then atom z else 0) +
          ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
        let Y := (2 : ℝ) ^ n
        (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
        (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
        ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
            ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')) ∧
    (3 < r + s + m →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
        (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3))) ∧
    (let K1 := J ⋆ᵣ₊ τ
     let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
     let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
     (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * entryJ L) ∧
     (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * entryJ L * (1 + Real.log χ)) ∧
     (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
       ENNReal.ofReal (Cnorm * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
     (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ) ∧
     (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ ^ 2)))
    (h_entry_walk_initial_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
        (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K1 := J ⋆ᵣ₊ τ
        let K2 := J ⋆ᵣ₊ τ2
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        (β : ℝ≥0∞) < criticalIntensity L ∧
        c ≤ flowG L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2 ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * K2 z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L * χ) ∧
        (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C * entryJ L) ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal (C * entryJ L * (1 + Real.log χ)) ∧
        (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
          ENNReal.ofReal (C * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
        (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C * entryJ L ^ 2 * χ) ∧
        (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C * entryJ L ^ 2 * χ ^ 2)) ∧
    (∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let χ := chiReal L β
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
          | 0 => atom
          | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
        (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
            (if a = 0 then atom z else 0) +
              ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
          ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
            let Y := (2 : ℝ) ^ n
            (∑' z, pieces n z) ≤ ENNReal.ofReal (C' * Y ^ r) ∧
            (⨆ z, pieces n z) ≤ ENNReal.ofReal (C' * entryJ L * Y ^ r / Y ^ 3) ∧
            ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
              (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
                ENNReal.ofReal (C' * Y ^ r * (entryQJ L * Y) ^ m')) ∧
        (3 < r + s + m →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
            (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
              ENNReal.ofReal (C' * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3)))) := by
  -- The initial bounds give the triangle estimate and the other two hypotheses.
  obtain ⟨C₀, hC₀, hinit⟩ := h_entry_walk_initial_bounds
  have hC₀p := zero_lt_one.trans_le hC₀
  have hloss (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : β ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal) :
      1 - flowG L β ≤ C₀ * entryJ L ^ (1 - 1 / 100 : ℝ) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hG, hK, _⟩ := hinit L hL β hβ
    have h := (le_iSup _ (0 : Fin 6 → ℤ)).trans
      (hK.trans (ENNReal.ofReal_le_ofReal (walk_log_le hL hβ hC₀p)))
    have hj := entryJ_pos hL
    exact hG.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))
  obtain ⟨c, hc, hG⟩ := walk_flow_lower
    (fun L hL => (hinit L hL _ le_rfl).1) hloss
  have hpast (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : β ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal) :
      ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ chiReal L β →
        c ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
        (let J := fun z => ENNReal.ofReal (interaction L z)
         let τ := twoPoint L γ
         let τ2 := τ ⋆ᵣ₊ τ
         (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L γ)) := by
    intro γ hγ _ hχ
    have hle := (le_of_chi_le hL hγ hχ).trans hβ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h4, hs, hm⟩ := hinit L hL γ hle
    exact ⟨hG L hL γ hle, hs, hm, h4⟩
  -- Use the decomposition first at the required orders, then at arbitrary orders.
  obtain ⟨D, hD, hdyadic⟩ := h_entry_positive_scale_decomposition c C₀ hc hC₀p
  obtain ⟨B, hB, hfixed⟩ := hdyadic 0 1 1 2 1 le_rfl (by decide) (by decide)
    (by decide) le_rfl (by decide)
  let C := max C₀ (max B D)
  have h₀ : C₀ ≤ C := le_max_left _ _
  have h₁ : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, C, hc, hC₀p.trans_le h₀, ?_, ?_⟩
  · intro L hL βe β hβ
    have hsub := (hinit L hL β hβ).1
    have hχ : 1 ≤ chiReal L β := one_le_chiReal (by simpa using hsub)
    obtain ⟨hg, hs, hm, h4⟩ := hpast L hL β hβ β hsub hχ le_rfl
    obtain ⟨_, hloop, h12, h3, hnorm, h13, h23⟩ :=
      hfixed L hL β hsub (hpast L hL β hβ)
    have hj := entryJ_pos hL
    have hχp := zero_lt_one.trans_le hχ
    have hlog := Real.log_nonneg hχ
    have hq : 0 ≤ entryQJ L :=
      tsum_nonneg fun z => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Bridge.interaction_nonneg L z)
    refine ⟨hsub, hg, hs, hm.trans ?_, h4.trans ?_, ?_, h12.trans ?_, h3.trans ?_,
      hnorm.trans ?_, h13.trans ?_, h23.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)
    · gcongr
    · specialize hloop (by decide)
      have hatom : (fun z : Fin 6 → ℤ => if z = 0 then (1 : ℝ≥0∞) else 0) ⋆ᵣ₊
          twoPoint L β = twoPoint L β := by
        have he : (fun z : Fin 6 → ℤ => if z = 0 then (1 : ℝ≥0∞) else 0) =
            Pi.single 0 1 := by
          funext z
          simp only [Pi.single_apply]
        rw [he, DiscreteConvolution.single_addRingConvolution]
      change (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) *
        ((fun x : Fin 6 → ℤ => if x = 0 then (1 : ℝ≥0∞) else 0) ⋆ᵣ₊ twoPoint L β) z *
        ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊
          (twoPoint L β ⋆ᵣ₊ twoPoint L β)) z) ≤
            ENNReal.ofReal (B * entryJ L * entryQJ L ^ 1 * chiReal L β ^ 1) at hloop
      rw [hatom, pow_one, pow_one] at hloop
      refine hloop.trans ?_
      gcongr
    · gcongr
    · gcongr
    · gcongr
    · gcongr
    · gcongr
  · intro a b r s m hr hr' hs hs' hm hm'
    obtain ⟨C', hC', hpieces⟩ := hdyadic a b r s m hr hr' hs hs' hm hm'
    refine ⟨C', hC', ?_⟩
    intro L hL βe β hβ
    obtain ⟨hp, hw, _⟩ := hpieces L hL β (hinit L hL β hβ).1 (hpast L hL β hβ)
    exact ⟨hp, hw⟩

end Z6
