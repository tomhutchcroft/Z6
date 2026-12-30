module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw

/-!
# Normability of weak `L^p`

For `p > 1`, a σ-finite measure `m` and measurable `f`, the weak quantity `K_p(f) = sup_(h>0) h
m(|f| > h)^(1/p)` (`Z6.weakK`) and the weak norm `N_p(f) = sup_(0 < m(E) < ∞) m(E)^(-1/p') ∫_E |f|
dm` (`Z6.weakN`) satisfy `K_p ≤ N_p ≤ p' K_p`, and `N_p` is a norm.

* `K_p ≤ N_p`: test `N_p` on `E = ⟨|f| > h⟩ ∩ S_n` for the spanning sets `S_n` of `m`, and use
continuity from below.
* `N_p ≤ p' K_p`: the layer cake formula bounds `∫_E |f|` by `∫_0^∞ min(m(E), K^p t^(-p)) dt`,
which equals `p' K m(E)^(1/p')` after splitting at `t₀ = K m(E)^(-1/p)`.
* Minkowski and homogeneity hold set by set; definiteness follows from the vanishing of every set
integral over a set of finite measure.
-/

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology

public section

namespace Z6

namespace Auxiliary24

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {p : ℝ}

lemma le_weakN {f : X → ℝ} {E : Set X} (hE : MeasurableSet E) (h0 : 0 < m E)
    (htop : m E < ⊤) : m E ^ (-(1 - 1 / p)) * ∫⁻ x in E, ‖f x‖ₑ ∂m ≤ weakN m p f :=
  le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le h0 (le_iSup_of_le htop le_rfl)))

lemma weakN_le {f : X → ℝ} {c : ℝ≥0∞}
    (h : ∀ E : Set X, MeasurableSet E → 0 < m E → m E < ⊤ →
      m E ^ (-(1 - 1 / p)) * ∫⁻ x in E, ‖f x‖ₑ ∂m ≤ c) : weakN m p f ≤ c :=
  iSup_le fun E => iSup_le fun hE => iSup_le fun h0 => iSup_le fun htop => h E hE h0 htop

lemma le_weakK {f : X → ℝ} {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal h * m {x | h < |f x|} ^ (1 / p) ≤ weakK m p f :=
  le_iSup_of_le h (le_iSup_of_le hh le_rfl)

/-- `K_p ≤ N_p` for measurable `f` and σ-finite `m`. -/
lemma weakK_le_weakN [SigmaFinite m] (hp : 1 < p) {f : X → ℝ} (hf : Measurable f) :
    weakK m p f ≤ weakN m p f := by
  have hp0 : 0 < 1 / p := by positivity
  refine iSup_le fun h => iSup_le fun hh => ?_
  set A := {x | h < |f x|} with hA_def
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hmono : Monotone fun n => A ∩ spanningSets m n :=
    fun i j hij => inter_subset_inter_right _ (monotone_spanningSets m hij)
  have hU : m A = ⨆ n, m (A ∩ spanningSets m n) := by
    rw [← hmono.measure_iUnion, ← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [hU, ENNReal.iSup_rpow_of_pos hp0, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  set B := A ∩ spanningSets m n
  have hB : MeasurableSet B := hA.inter (measurableSet_spanningSets m n)
  have hBtop : m B < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top m n)
  rcases eq_or_ne (m B) 0 with hB0 | hB0
  · rw [hB0, ENNReal.zero_rpow_of_pos hp0, mul_zero]
    exact zero_le
  refine le_trans ?_ (le_weakN (f := f) hB (pos_iff_ne_zero.2 hB0) hBtop)
  have hint : ENNReal.ofReal h * m B ≤ ∫⁻ x in B, ‖f x‖ₑ ∂m := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hB fun x hx => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx.1.le
  calc ENNReal.ofReal h * m B ^ (1 / p)
      = m B ^ (-(1 - 1 / p)) * (ENNReal.ofReal h * m B) := by
        rw [mul_left_comm]
        congr 1
        have key := ENNReal.rpow_add (-(1 - 1 / p)) 1 hB0 hBtop.ne
        rw [ENNReal.rpow_one] at key
        rw [← key]
        ring_nf
    _ ≤ m B ^ (-(1 - 1 / p)) * ∫⁻ x in B, ‖f x‖ₑ ∂m := by gcongr

/-- Tail bound from `K_p`: `m(|f| > t) ≤ K^p t^(-p)`. -/
lemma meas_lt_le_of_weakK (hp : 0 < p) {f : X → ℝ} (hK : weakK m p f ≠ ⊤) {t : ℝ}
    (ht : 0 < t) :
    m {x | t < |f x|} ≤ ENNReal.ofReal ((weakK m p f).toReal ^ p * t ^ (-p)) := by
  set M := m {x | t < |f x|}
  set k := (weakK m p f).toReal
  have h1 : ENNReal.ofReal t * M ^ p⁻¹ ≤ ENNReal.ofReal k := by
    rw [ENNReal.ofReal_toReal hK, ← one_div]
    exact le_weakK ht
  have h2 : M ^ p⁻¹ ≤ ENNReal.ofReal (k / t) := by
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  calc M = (M ^ p⁻¹) ^ p := (ENNReal.rpow_inv_rpow hp.ne' M).symm
    _ ≤ ENNReal.ofReal (k / t) ^ p := ENNReal.rpow_le_rpow h2 hp.le
    _ = ENNReal.ofReal (k ^ p * t ^ (-p)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
        Real.div_rpow ENNReal.toReal_nonneg ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]

/-- The real identity behind the constant `p'`. -/
lemma real_identity (hp : 1 < p) {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    α * (k * α ^ (-1 / p)) + k ^ p * (-(k * α ^ (-1 / p)) ^ (-p + 1) / (-p + 1)) =
      p / (p - 1) * k * α ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have e1 : α * (k * α ^ (-1 / p)) = k * α ^ (1 - 1 / p) := by
    rw [sub_eq_add_neg, Real.rpow_add hα, Real.rpow_one, neg_div]
    ring
  have e2 : k ^ p * (k * α ^ (-1 / p)) ^ (-p + 1) = k * α ^ (1 - 1 / p) := by
    rw [Real.mul_rpow hk.le (by positivity), ← Real.rpow_mul hα.le, ← mul_assoc,
      ← Real.rpow_add hk, show p + (-p + 1) = 1 by ring, Real.rpow_one]
    congr 2
    field_simp
    ring
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp1' : -p + 1 ≠ 0 := by linarith
  rw [e1, neg_div, mul_neg, ← mul_div_assoc, e2]
  field_simp
  ring

/-- Layer-cake bound: `∫_E |f| ≤ p' K m(E)^(1/p')`. -/
lemma setLIntegral_le_of_weakK (hp : 1 < p) {f : X → ℝ} (hf : Measurable f)
    (hK : weakK m p f ≠ ⊤) {E : Set X} (h0 : 0 < m E)
    (htop : m E < ⊤) :
    ∫⁻ x in E, ‖f x‖ₑ ∂m ≤
      ENNReal.ofReal (p / (p - 1) * (weakK m p f).toReal * (m E).toReal ^ (1 - 1 / p)) := by
  have hp0 : 0 < p := by linarith
  set k := (weakK m p f).toReal with hk_def
  set α := (m E).toReal with hα_def
  have hα : 0 < α := ENNReal.toReal_pos h0.ne' htop.ne
  have hmE : m E = ENNReal.ofReal α := (ENNReal.ofReal_toReal htop.ne).symm
  have hcake : ∫⁻ x in E, ‖f x‖ₑ ∂m =
      ∫⁻ t in Ioi 0, m.restrict E {x | t < |f x|} := by
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun x => abs_nonneg _)
      (by fun_prop)
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      m.restrict E {x | t < |f x|} ≤ min (m E) (ENNReal.ofReal (k ^ p * t ^ (-p))) :=
    fun t ht => le_min ((measure_mono (subset_univ _)).trans
      (Measure.restrict_apply_univ E).le)
      ((Measure.restrict_apply_le _ _).trans (meas_lt_le_of_weakK hp0 hK ht))
  rw [hcake]
  rcases (ENNReal.toReal_nonneg (a := weakK m p f)).eq_or_lt with hk0 | hk0
  · calc ∫⁻ t in Ioi 0, m.restrict E {x | t < |f x|}
        ≤ ∫⁻ _ in Ioi (0 : ℝ), 0 := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => (hbound t ht).trans ?_
          rw [show k = 0 from hk0.symm, Real.zero_rpow hp0.ne', zero_mul, ENNReal.ofReal_zero]
          exact min_le_right _ _
      _ ≤ _ := by simp
  set t₀ := k * α ^ (-1 / p) with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have hint : IntegrableOn (fun t : ℝ => k ^ p * t ^ (-p)) (Ioi t₀) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ht₀pos).const_mul _
  calc ∫⁻ t in Ioi 0, m.restrict E {x | t < |f x|}
      ≤ ∫⁻ t in Ioi 0, min (m E) (ENNReal.ofReal (k ^ p * t ^ (-p))) :=
        setLIntegral_mono' measurableSet_Ioi hbound
    _ ≤ (∫⁻ t in Ioc 0 t₀, min (m E) (ENNReal.ofReal (k ^ p * t ^ (-p)))) +
        ∫⁻ t in Ioi t₀, min (m E) (ENNReal.ofReal (k ^ p * t ^ (-p))) := by
        rw [← Ioc_union_Ioi_eq_Ioi ht₀pos.le]
        exact lintegral_union_le _ _ _
    _ ≤ (∫⁻ _ in Ioc 0 t₀, m E) + ∫⁻ t in Ioi t₀, ENNReal.ofReal (k ^ p * t ^ (-p)) :=
        add_le_add (lintegral_mono fun _ => min_le_left _ _)
          (lintegral_mono fun _ => min_le_right _ _)
    _ = ENNReal.ofReal (α * t₀) +
        ENNReal.ofReal (k ^ p * (-t₀ ^ (-p + 1) / (-p + 1))) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, hmE,
          ← ENNReal.ofReal_mul hα.le, ← integral_Ioi_rpow_of_lt (by linarith) ht₀pos,
          ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
              mul_nonneg (by positivity) (Real.rpow_nonneg (ht₀pos.trans ht).le _))]
    _ = ENNReal.ofReal (p / (p - 1) * k * α ^ (1 - 1 / p)) := by
        rw [← ENNReal.ofReal_add (by positivity), real_identity hp hk0 hα]
        have : 0 ≤ t₀ ^ (-p + 1) := by positivity
        have : -p + 1 ≤ 0 := by linarith
        exact mul_nonneg (by positivity)
          (div_nonneg_of_nonpos (neg_nonpos.2 (by assumption)) (by assumption))

/-- `N_p ≤ p' K_p`. -/
lemma weakN_le_weakK (hp : 1 < p) {f : X → ℝ} (hf : Measurable f) :
    weakN m p f ≤ ENNReal.ofReal (p / (p - 1)) * weakK m p f := by
  have hp1 : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  rcases eq_or_ne (weakK m p f) ⊤ with hK | hK
  · rw [hK, ENNReal.mul_top (by simpa using hp1)]
    exact le_top
  refine weakN_le fun E hE h0 htop => ?_
  set k := (weakK m p f).toReal
  set α := (m E).toReal
  have hα : 0 < α := ENNReal.toReal_pos h0.ne' htop.ne
  have hmE : m E = ENNReal.ofReal α := (ENNReal.ofReal_toReal htop.ne).symm
  calc m E ^ (-(1 - 1 / p)) * ∫⁻ x in E, ‖f x‖ₑ ∂m
      ≤ ENNReal.ofReal (α ^ (-(1 - 1 / p))) *
          ENNReal.ofReal (p / (p - 1) * k * α ^ (1 - 1 / p)) := by
        rw [hmE, ENNReal.ofReal_rpow_of_pos hα]
        gcongr
        exact setLIntegral_le_of_weakK hp hf hK h0 htop
    _ = ENNReal.ofReal (p / (p - 1) * k) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_neg hα.le]
        field_simp
    _ = ENNReal.ofReal (p / (p - 1)) * weakK m p f := by
        rw [ENNReal.ofReal_mul hp1.le, ENNReal.ofReal_toReal hK]

end Auxiliary24

/-- **Normability of weak `L^p`.** For `p > 1`, `K_p ≤ N_p ≤ p' K_p` with `p' = p/(p-1)`, and `N_p` is
a norm: it is subadditive (Minkowski), absolutely homogeneous, and vanishes only at functions that
are zero almost everywhere. The measure is σ-finite and the functions measurable (without
σ-finiteness `N_p` need not dominate `K_p` nor be definite). -/
theorem weak_lp_normability {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
    {p : ℝ} (hp : 1 < p) :
    (∀ f : X → ℝ, Measurable f →
      weakK m p f ≤ weakN m p f ∧ weakN m p f ≤ ENNReal.ofReal (p / (p - 1)) * weakK m p f) ∧
    (∀ f g : X → ℝ, Measurable f → Measurable g →
      weakN m p (f + g) ≤ weakN m p f + weakN m p g) ∧
    (∀ (c : ℝ) (f : X → ℝ), weakN m p (c • f) = ‖c‖ₑ * weakN m p f) ∧
    (∀ f : X → ℝ, Measurable f → (weakN m p f = 0 ↔ f =ᵐ[m] 0)) := by
  refine ⟨fun f hf => ⟨Auxiliary24.weakK_le_weakN hp hf, Auxiliary24.weakN_le_weakK hp hf⟩, ?_, ?_, ?_⟩
  · intro f g hf _
    refine Auxiliary24.weakN_le fun E hE h0 htop => ?_
    calc m E ^ (-(1 - 1 / p)) * ∫⁻ x in E, ‖(f + g) x‖ₑ ∂m
        ≤ m E ^ (-(1 - 1 / p)) * (∫⁻ x in E, ‖f x‖ₑ ∂m + ∫⁻ x in E, ‖g x‖ₑ ∂m) := by
          gcongr
          rw [← lintegral_add_left (by fun_prop)]
          exact lintegral_mono fun x => eNorm_add_le _ _
      _ = m E ^ (-(1 - 1 / p)) * ∫⁻ x in E, ‖f x‖ₑ ∂m +
          m E ^ (-(1 - 1 / p)) * ∫⁻ x in E, ‖g x‖ₑ ∂m := mul_add _ _ _
      _ ≤ weakN m p f + weakN m p g :=
          add_le_add (Auxiliary24.le_weakN hE h0 htop) (Auxiliary24.le_weakN hE h0 htop)
  · intro c f
    unfold weakN
    simp only [ENNReal.mul_iSup]
    refine iSup_congr fun E => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]
  · intro f hf
    constructor
    · intro h0
      have h : (fun x => ‖f x‖ₑ) =ᵐ[m] fun _ => 0 := by
        refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (by fun_prop) measurable_const
          fun s hs hstop => ?_
        rw [lintegral_zero]
        rcases eq_or_ne (m s) 0 with hs0 | hs0
        · exact setLIntegral_measure_zero _ _ hs0
        have hle := Auxiliary24.le_weakN (f := f) (p := p) hs (pos_iff_ne_zero.2 hs0) hstop
        rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
        refine hle.resolve_left fun hr => ?_
        rw [ENNReal.rpow_eq_zero_iff] at hr
        rcases hr with hr | hr
        · exact hs0 hr.1
        · exact hstop.ne hr.1
      filter_upwards [h] with x hx
      simpa using hx
    · intro h
      refine le_antisymm (Auxiliary24.weakN_le fun E _ _ _ => ?_) zero_le
      rw [lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_of_ae h).mono fun x hx => by
        simp [hx]), lintegral_zero, mul_zero]

end Z6
