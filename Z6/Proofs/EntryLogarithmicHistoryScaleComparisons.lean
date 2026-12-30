module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EntryWalkInitialScalarLimits

/-!
# Logarithmic history comparisons on the entry window

Conditional on the coarse early regime, the drifts `g`, `u` of `log G`, `log S` are at most `C j`
on the window; a Cauchy mean value argument against the time `t = log χ` gives `|log G_y - log
G_x| ≤ C j |t_y - t_x|` (same for `log S`), and `|exp x - 1| ≤ 2 |x|` finishes.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary591

/-- Cauchy mean value bound along the time `t = log χ`. -/
private theorem seg_gen {L : ℕ} (F : ℝ → ℝ) (K : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (hmono : flowTime L a ≤ flowTime L b)
    (hdT : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ (flowTime L) (Ici 0) x)
    (hdF : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ F (Ici 0) x)
    (hG : ∀ x ∈ Ioo a b, 0 < flowG L x)
    (hK : ∀ x ∈ Ioo a b, |derivWithin F (Ici 0) x / derivWithin (flowTime L) (Ici 0) x| ≤ K) :
    |F b - F a| ≤ K * (flowTime L b - flowTime L a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hx0 : ∀ x ∈ Ioo a b, 0 < x := fun x hx => ha.trans_lt hx.1
  have hxc : ∀ x ∈ Ioo a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hb
  have hsub : Icc a b ⊆ Ici 0 := fun x hx => ha.trans hx.1
  have hHD : ∀ (f : ℝ → ℝ), (∀ x ∈ Icc a b, DifferentiableWithinAt ℝ f (Ici 0) x) →
      ∀ x ∈ Ioo a b, HasDerivAt f (derivWithin f (Ici 0) x) x := by
    intro f hf x hx
    have hn : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds (hx0 x hx)
    rw [derivWithin_of_mem_nhds hn]
    exact ((hf x (Ioo_subset_Icc_self hx)).differentiableAt hn).hasDerivAt
  obtain ⟨c, hc, hceq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (flowTime L)
    (fun x => derivWithin (flowTime L) (Ici 0) x) hlt
    (fun x hx => (hdT x hx).continuousWithinAt.mono hsub) (hHD _ hdT)
    F (fun x => derivWithin F (Ici 0) x)
    (fun x hx => (hdF x hx).continuousWithinAt.mono hsub) (hHD _ hdF)
  have hc0 := hx0 c hc
  have hder : derivWithin (flowTime L) (Ici 0) c = flowG L c * chiReal L c :=
    derivWithin_flowTime hc0.le (hxc c hc)
  have hpos : 0 < derivWithin (flowTime L) (Ici 0) c := by
    rw [hder]; exact mul_pos (hG c hc) (chiReal_pos (hxc c hc))
  have hK' := hK c hc
  have heq : F b - F a = (flowTime L b - flowTime L a) *
      (derivWithin F (Ici 0) c / derivWithin (flowTime L) (Ici 0) c) := by
    field_simp
    linarith
  rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.2 hmono), mul_comm]
  exact mul_le_mul_of_nonneg_right hK' (sub_nonneg.2 hmono)

/-- Window facts at a point, as supplied by the coarse early regime. -/
def Win (L : ℕ) (C : ℝ) (b : ℝ≥0) : Prop :=
  0 < flowG L b ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) b ∧
    DifferentiableWithinAt ℝ (fun x => Real.log (flowG L x)) (Set.Ici 0) b ∧
    DifferentiableWithinAt ℝ (fun x => Real.log (flowS L x)) (Set.Ici 0) b ∧
    |gRate L b| ≤ C * entryJ L ∧ |uRate L b| ≤ C * entryJ L

theorem seg {L : ℕ} {Cb C : ℝ}
    (hwin : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L b →
      flowTime L b ≤ entryS0 L → Win L C b)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ha1 : Cb * entryR L ≤ flowTime L a) (hb2 : flowTime L b ≤ entryS0 L) :
    |Real.log (flowG L b) - Real.log (flowG L a)| ≤ C * entryJ L * (flowTime L b - flowTime L a) ∧
    |Real.log (flowS L b) - Real.log (flowS L a)| ≤ C * entryJ L * (flowTime L b - flowTime L a) := by
  have hbr : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hab' : (a : ℝ) ≤ b := hab
  have hx : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ b → Win L C x.toNNReal ∧ (0 ≤ x) := by
    intro x h1 h2
    have hx0 : 0 ≤ x := (a.coe_nonneg).trans h1
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal h2).trans_lt hbr
    have hm1 := Auxiliary269.flowTime_mono_real (L := L) a.coe_nonneg h1 hxc
    have hm2 := Auxiliary269.flowTime_mono_real (L := L) hx0 h2 hbr
    have e := Real.coe_toNNReal x hx0
    have hxc' : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := hxc
    have hl : Cb * entryR L ≤ flowTime L ((x.toNNReal : ℝ≥0) : ℝ) := by
      rw [e]; linarith
    have hu : flowTime L ((x.toNNReal : ℝ≥0) : ℝ) ≤ entryS0 L := by
      rw [e]; linarith
    exact ⟨hwin x.toNNReal hxc' hl hu, hx0⟩
  have hW : ∀ x ∈ Icc (a : ℝ) b, 0 < flowG L x ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) x ∧
      DifferentiableWithinAt ℝ (fun y => Real.log (flowG L y)) (Set.Ici 0) x ∧
      DifferentiableWithinAt ℝ (fun y => Real.log (flowS L y)) (Set.Ici 0) x ∧
      |gRate L x| ≤ C * entryJ L ∧ |uRate L x| ≤ C * entryJ L := by
    intro x hxm
    obtain ⟨h, h0⟩ := hx x hxm.1 hxm.2
    have e := Real.coe_toNNReal x h0
    simp only [Win, e] at h
    exact h
  have hmono := Auxiliary269.flowTime_mono_real (L := L) a.coe_nonneg hab' hbr
  have hGp : ∀ x ∈ Ioo (a : ℝ) b, 0 < flowG L x := fun x hx => (hW x (Ioo_subset_Icc_self hx)).1
  refine ⟨seg_gen (fun y => Real.log (flowG L y)) (C * entryJ L) a.coe_nonneg hab' hbr hmono (fun x hx => (hW x hx).2.1)
    (fun x hx => (hW x hx).2.2.1) hGp (fun x hx => (hW x (Ioo_subset_Icc_self hx)).2.2.2.2.1),
    seg_gen (fun y => Real.log (flowS L y)) (C * entryJ L) a.coe_nonneg hab' hbr hmono (fun x hx => (hW x hx).2.1)
    (fun x hx => (hW x hx).2.2.2.1) hGp (fun x hx => (hW x (Ioo_subset_Icc_self hx)).2.2.2.2.2)⟩

theorem ratio_sub_one {p q e : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : |Real.log p - Real.log q| ≤ e) (he : e ≤ 1) : |p / q - 1| ≤ 2 * e := by
  have hx : p / q = Real.exp (Real.log p - Real.log q) := by
    rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  rw [hx]
  exact (Real.abs_exp_sub_one_le (h.trans he)).trans (by linarith)

theorem xiSq_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    xiSqReal L b = flowS L b * chiReal L b := by
  have := (chiReal_pos hb).ne'
  rw [flowS]
  field_simp

end Auxiliary591

theorem entry_logarithmic_history_scale_comparisons_of_inputs
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ Klook ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let H := Real.log (1 / entryJ L)
      ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
        |flowTime L β - flowTime L γ| ≤ Klook * H →
        let r := chiReal L γ / chiReal L β
        0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
        c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
        |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
        |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H := by
  obtain ⟨Cb, C, c, hCb, hC, hc, L₀, hL₀, hmain, -, -, -⟩ := h_entry_coarse_early_regime
  refine ⟨Cb, c, hCb, hc, ?_⟩
  intro Klook hK
  have hδ : 0 < 1 / (C * (Klook + 1)) := by positivity
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1
    (((Auxiliary521.tendsto_j_log 0).1).eventually (gt_mem_nhds hδ))
  refine ⟨C * (1 + 2 * Klook), mul_pos hC (by linarith), max L₀ (max L₁ 1),
    le_max_of_le_right (le_max_right _ _), ?_⟩
  intro L hL β hβ h1 h2 H γ hγ g1 g2 hd r
  have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hLL₁ : L₁ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hw := (hmain L hLL₀).2.2.2
  have hfull : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → Cb * entryR L ≤ flowTime L b →
      flowTime L b ≤ entryS0 L → Auxiliary591.Win L C b ∧ 0 < flowS L b ∧ 0 < flowG L b ∧
        c * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ C * entryJ L := by
    intro b hb e1 e2
    obtain ⟨hG, -, hS, dT, dG, -, dS, hl1, hl2, hr, -⟩ := hw b hb e1 e2
    refine ⟨⟨hG, dT, dG, dS, ?_, ?_⟩, hS, hG, hl1, hl2⟩
    · linarith [abs_nonneg (vRate L b), abs_nonneg (uRate L b)]
    · linarith [abs_nonneg (vRate L b), abs_nonneg (gRate L b)]
  obtain ⟨hWβ, hSβ, hGβ, -, -⟩ := hfull β hβ h1 h2
  obtain ⟨hWγ, hSγ, hGγ, hlγ1, hlγ2⟩ := hfull γ hγ g1 g2
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hγr : ENNReal.ofReal (γ : ℝ) < criticalIntensity L := by simpa using hγ
  have hcβ := chiReal_pos hβr
  have hcγ := chiReal_pos hγr
  have hJ := entryJ_pos hL1
  have hJ1 := Auxiliary521.entryJ_lt_one hL1
  have hHdef : H = Real.log (entryJ L)⁻¹ := by simp only [H, one_div]
  have hH0 : 0 ≤ H := by
    rw [hHdef]; exact Real.log_nonneg (one_le_inv₀ hJ |>.2 hJ1.le)
  have hlim := hL₁ L hLL₁
  have hR : entryJ L * H < 1 / (C * (Klook + 1)) := by
    have : entryJ L * H ≤ entryJ L * (1 + 0 + Real.log (entryJ L)⁻¹) := by
      rw [hHdef]; nlinarith
    exact this.trans_lt hlim
  have hε : C * Klook * (entryJ L * H) ≤ 1 := by
    have h3 : C * (Klook + 1) * (entryJ L * H) < 1 := by
      rwa [lt_div_iff₀ (by positivity), mul_comm] at hR
    have : 0 ≤ C * (entryJ L * H) := by positivity
    nlinarith
  have hdt : flowTime L γ - flowTime L β ≤ Klook * H := by
    rw [abs_sub_comm] at hd
    exact (le_abs_self _).trans hd
  have hdt' : flowTime L β - flowTime L γ ≤ Klook * H := (le_abs_self _).trans hd
  have hlogs : |Real.log (flowG L γ) - Real.log (flowG L β)| ≤ C * Klook * (entryJ L * H) ∧
      |Real.log (flowS L γ) - Real.log (flowS L β)| ≤ C * Klook * (entryJ L * H) := by
    have hCJ : 0 ≤ C * entryJ L := by positivity
    rcases le_total β γ with hbg | hbg
    · obtain ⟨s1, s2⟩ := Auxiliary591.seg (fun b hb e1 e2 => (hfull b hb e1 e2).1) hbg hγ h1 g2
      constructor
      · calc _ ≤ _ := s1
          _ ≤ C * entryJ L * (Klook * H) := mul_le_mul_of_nonneg_left hdt hCJ
          _ = _ := by ring
      · calc _ ≤ _ := s2
          _ ≤ C * entryJ L * (Klook * H) := mul_le_mul_of_nonneg_left hdt hCJ
          _ = _ := by ring
    · obtain ⟨s1, s2⟩ := Auxiliary591.seg (fun b hb e1 e2 => (hfull b hb e1 e2).1) hbg hβ g1 h2
      rw [abs_sub_comm] at s1 s2
      constructor
      · calc _ ≤ _ := s1
          _ ≤ C * entryJ L * (Klook * H) := mul_le_mul_of_nonneg_left hdt' hCJ
          _ = _ := by ring
      · calc _ ≤ _ := s2
          _ ≤ C * entryJ L * (Klook * H) := mul_le_mul_of_nonneg_left hdt' hCJ
          _ = _ := by ring
  have hbig : 2 * (C * Klook * (entryJ L * H)) ≤ C * (1 + 2 * Klook) * entryJ L * H := by
    have : 0 ≤ C * (entryJ L * H) := by positivity
    nlinarith
  have hxβ := Auxiliary591.xiSq_eq hβr
  have hxγ := Auxiliary591.xiSq_eq hγr
  refine ⟨hGβ, hcβ, hcγ, ?_, hlγ1, ?_, ?_, ?_⟩
  · rw [hxβ]; exact mul_pos hSβ hcβ
  · exact hlγ2.trans (by nlinarith [mul_nonneg (mul_nonneg hC.le hK) hJ.le])
  · have e : (xiSqReal L γ / xiSqReal L β) / r = flowS L γ / flowS L β := by
      simp only [r]
      rw [hxβ, hxγ]
      field_simp
    rw [e]
    exact (Auxiliary591.ratio_sub_one hSγ hSβ hlogs.2 hε).trans hbig
  · exact (Auxiliary591.ratio_sub_one hGγ hGβ hlogs.1 hε).trans hbig

end Z6
