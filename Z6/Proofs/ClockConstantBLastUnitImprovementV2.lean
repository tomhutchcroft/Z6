module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockConstantBLastUnitImprovementAux

/-!
# Last-unit improvement of the constant bound on B

Conditional on the bulk improvement and the stopped scale consequences. The final window starts at
the later of entry and T - 1; the logarithmic growth of B is compared with the time through the
Cauchy mean value theorem, and the coupling is monotone along the flow.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped NNReal ENNReal Topology

namespace Z6

/-- The last interval starts from clock_constant_B_bulk_improvement on the same full history. -/
theorem clock_constant_B_last_unit_improvement_of_inputs_v2
    (h_clock_constant_B_bulk_improvement :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
        (rankMax : ℕ) (K K' : ℕ → ℝ)
        (q : ℕ) (_hq : IsClockCutOrder q) (_hrank : clockMaxRank q ≤ rankMax)
        (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Bbar : ℝ) (_hBbar : 0 < Bbar),
        ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
        ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
        ∀ (h r N : ℕ)
        (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
        1 ≤ profileOrder →

        ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
        ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
          let M_B := 4 * Bbar
          EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
            flowB L β₀ ≤ Bbar) →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
            flowB L β ≤ (3 / 2) * Bbar)
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
        ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
          ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryHistory L δ (max 2 M_B) c₀ K K' T →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let lam := flowLambda L β
              let dlam := timeDeriv L (flowLambda L) β
              DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
              0 < lam ∧ 0 < clockScale L β ∧
              0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
              |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
              10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
              cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
              (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
                C_A * lam ^ A)
    (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
    (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Bbar : ℝ) (hBbar : 0 < Bbar) :
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
    ∀ (h r N : ℕ)
    (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
    (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →

    ∃ C > (0 : ℝ), ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      let M_B := 4 * Bbar
      EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
      flowB L β₀ ≤ Bbar →
      let lamStar := flowLambda L β₀
      0 < lamStar ∧ Real.exp (C * lamStar) ≤ 4 / 3 ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        max (entryS0 L) (T - 1) ≤ flowTime L β → flowTime L β ≤ T →
        let logB : ℝ → ℝ := fun b => Real.log (flowB L b)
        0 < flowB L β ∧ DifferentiableWithinAt ℝ logB (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L logB β = vRate L β / 2 - gRate L β ∧
        |timeDeriv L logB β| ≤ C * lamStar ∧ flowB L β ≤ M_B / 2 := by
  obtain ⟨τe₀, hτe, hbulk0⟩ := h_clock_constant_B_bulk_improvement δ c₀ Ce Cboundary Cb CopAbs ε ς W
    P wide rankMax K K' q hq hrank hδ hc₀ hc₀₁ Bbar hBbar
  refine ⟨τe₀, hτe, fun τ hτ hττ γ ce Cfixed hγ hce hCf h r N Klook profileOrder Cσ Cop Cprofile
    Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs
    hprofile => ?_⟩
  obtain ⟨C₁, cₑ, hC₁, -, hsc⟩ :=
    h_clock_stopped_scale_consequences δ (4 * Bbar) c₀ K K' hc₀ hc₀₁
  refine ⟨C₁, hC₁, fun a ha1 ha2 => ?_⟩
  obtain ⟨m₀, hm₀, hbulk⟩ := hbulk0 τ hτ hττ γ ce Cfixed hγ hce hCf h r N Klook profileOrder Cσ Cop
    Cprofile Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit
    Cenv Chs hprofile a ha1 ha2
  refine ⟨m₀, hm₀, fun mBase hmB => ?_⟩
  obtain ⟨L₁, hL₁, hLbulk⟩ := hbulk mBase hmB
  obtain ⟨C_A, -, L₂, hL₂⟩ := hsc 0
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  obtain ⟨L₃, hL₃1, hL₃⟩ := Auxiliary755.exists_L_entryJ_le
    (show 0 < Real.log (4 / 3) * c₀ / C₁ by positivity)
  refine ⟨max (max L₁ L₂) L₃, le_max_of_le_right hL₃1, fun L hL T => ?_⟩
  have hLa : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLb : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLc : L₃ ≤ L := le_trans (le_max_right _ _) hL
  have hL1 : 1 ≤ L := le_trans hL₃1 hLc
  intro M_B hE hB β₀ hβ₀ hτ₀ hB₀ lamStar
  -- basic constants
  have hR := one_le_entryR hL1
  have hS1 : 1 ≤ entryS0 L := by
    unfold entryS0; nlinarith
  have hS0 : 0 ≤ entryS0 L := by linarith
  -- entry data
  have hentry : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L → flowTime L x = entryS0 L →
      1 / 2 ≤ flowG L x ∧ c₀ * entryJ L ≤ flowLambda L x ∧
        flowLambda L x ≤ c₀⁻¹ * entryJ L ∧ 1 / 2 ≤ (x : ℝ) := by
    intro x hx hxτ
    obtain ⟨h1, h2, h3, h4, -⟩ := hE.1.2 x hx (by linarith) hxτ.le
    exact ⟨h1, h2, h3, h4⟩
  have hcarR : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L →
      ENNReal.ofReal (x : ℝ) < criticalIntensity L := fun x hx => by
    rwa [ENNReal.ofReal_coe_nnreal]
  obtain ⟨hG₀, -, hlam₀up, hβ₀half⟩ := hentry β₀ hβ₀ hτ₀
  have hβ₀pos : (0 : ℝ) < β₀ := by linarith
  have hβ₀c := hcarR β₀ hβ₀
  have hlam₀ : 0 < lamStar := flowLambda_pos hL1 hβ₀pos hβ₀c
  have hexp : Real.exp (C₁ * lamStar) ≤ 4 / 3 := by
    refine (Real.le_log_iff_exp_le (by norm_num)).1 ?_
    have hJ := hL₃ L hLc
    have h1 : lamStar ≤ c₀⁻¹ * entryJ L := hlam₀up
    have h2 : c₀⁻¹ * entryJ L ≤ c₀⁻¹ * (Real.log (4 / 3) * c₀ / C₁) :=
      mul_le_mul_of_nonneg_left hJ (inv_nonneg.2 hc₀.le)
    calc C₁ * lamStar ≤ C₁ * (c₀⁻¹ * (Real.log (4 / 3) * c₀ / C₁)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hC₁.le
      _ = Real.log (4 / 3) := by field_simp
  refine ⟨hlam₀, hexp, fun β hβ hlo hhi => ?_⟩
  have hβc := hcarR β hβ
  have hsT : entryS0 L ≤ T := (le_max_left _ _).trans (hlo.trans hhi)
  have hτβ : entryS0 L ≤ flowTime L β := (le_max_left _ _).trans hlo
  have hβpos : (0 : ℝ) < β := Auxiliary755.pos_of_flowTime_pos β.coe_nonneg (by linarith)
  -- good points
  have hS : ∀ x : ℝ, 0 < x → ENNReal.ofReal x < criticalIntensity L →
      entryS0 L ≤ flowTime L x → flowTime L x ≤ T →
      DifferentiableAt ℝ (fun b => Real.log (flowG L b)) x ∧
      DifferentiableAt ℝ (fun b => Real.log (flowV L b)) x ∧
      DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
      |gRate L x| + |vRate L x| + |uRate L x| ≤ C₁ * flowLambda L x ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    intro x hx0 hx hs hT
    have hxx : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0.le
    have hxc : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := hx
    obtain ⟨d1, d2, -, d4, d5, -, d7, d8, d9, -, -, -⟩ :=
      hL₂ L hLb T hE.1 hB x.toNNReal hxc (by rw [hxx]; exact hs) (by rw [hxx]; exact hT)
    rw [hxx] at d1 d2 d4 d5 d7 d8 d9
    have hrange : (0 : ℝ) < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL1
    have hχ := chiReal_pos hx
    have hG : 0 < flowG L x := by
      have h1 : 0 < (rangeCount L : ℝ) * flowG L x := (mul_pos_iff_of_pos_right hχ).1 d7
      exact (mul_pos_iff_of_pos_left hrange).1 h1
    exact ⟨d1, d2, d4, d5, hG, d8, d9⟩
  have huniq : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → flowTime L b = entryS0 L →
      flowB L b ≤ Bbar := by
    intro b hb hbτ
    obtain ⟨hGb, -, -, hbhalf⟩ := hentry b hb hbτ
    have hbc := hcarR b hb
    have hbeq : b = β₀ := by
      apply NNReal.coe_injective
      rcases lt_trichotomy (b : ℝ) β₀ with h | h | h
      · have := Auxiliary755.flowTime_lt_of_flowG_pos (by linarith) h hβ₀c (by linarith)
        rw [hbτ, hτ₀] at this
        exact absurd this (lt_irrefl _)
      · exact h
      · have := Auxiliary755.flowTime_lt_of_flowG_pos hβ₀pos h hbc (by linarith)
        rw [hbτ, hτ₀] at this
        exact absurd this (lt_irrefl _)
    rw [hbeq]
    exact hB₀
  obtain ⟨Good, hGood⟩ : ∃ Good : ℝ → Prop, ∀ x, Good x ↔
      (0 < x ∧ ENNReal.ofReal x < criticalIntensity L ∧ entryS0 L ≤ flowTime L x ∧
        flowTime L x ≤ T) := ⟨_, fun _ => Iff.rfl⟩
  have hGoodIcc : ∀ a b, Good a → Good b → a ≤ b → ∀ c ∈ Set.Icc a b, Good c := by
    intro a b ha hb hab c hc
    rw [hGood] at ha hb ⊢
    obtain ⟨ha0, haC, haS, haT⟩ := ha
    obtain ⟨hb0, hbC, hbS, hbT⟩ := hb
    exact ⟨lt_of_lt_of_le ha0 hc.1, Auxiliary755.carrier_mono hc.2 hbC,
      haS.trans (Auxiliary755.flowTime_mono ha0.le hc.1 (Auxiliary755.carrier_mono hc.2 hbC)),
      (Auxiliary755.flowTime_mono (ha0.le.trans hc.1) hc.2 hbC).trans hbT⟩
  have hS' : ∀ x, Good x →
      DifferentiableAt ℝ (fun b => Real.log (flowG L b)) x ∧
      DifferentiableAt ℝ (fun b => Real.log (flowV L b)) x ∧
      DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
      |gRate L x| + |vRate L x| + |uRate L x| ≤ C₁ * flowLambda L x ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := fun x hx => by
    rw [hGood] at hx
    exact hS x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  have hmvt : ∀ (f : ℝ → ℝ) (a b : ℝ), Good a → Good b → a < b →
      (∀ c ∈ Set.Icc a b, DifferentiableAt ℝ f c) →
      ∃ c ∈ Set.Ioo a b, f b - f a = (flowTime L b - flowTime L a) * timeDeriv L f c ∧ Good c := by
    intro f a b ha hb hab hd
    have ha' := (hGood a).1 ha
    have hb' := (hGood b).1 hb
    have hGI := hGoodIcc a b ha hb hab.le
    obtain ⟨c, hc, h⟩ := Auxiliary755.exists_mvt (f := f) ha'.1 hab hb'.2.1
      (fun c hc => (hd c hc).continuousAt.continuousWithinAt) (fun c hc => hd c ⟨hc.1.le, hc.2.le⟩)
      (fun c hc => (hS' c (hGI c ⟨hc.1.le, hc.2.le⟩)).2.2.2.2.1)
    exact ⟨c, hc, h, hGI c ⟨hc.1.le, hc.2.le⟩⟩
  have hβ₀good : Good (β₀ : ℝ) := (hGood _).2 ⟨hβ₀pos, hβ₀c, hτ₀.ge, hτ₀.le.trans hsT⟩
  have hlam : ∀ x, Good x → flowLambda L x ≤ lamStar := by
    intro x hx
    have hx' := (hGood x).1 hx
    have hlsdef : lamStar = flowLambda L β₀ := rfl
    rcases lt_trichotomy x (β₀ : ℝ) with h | h | h
    · obtain ⟨c, -, hc, -⟩ := hmvt (flowLambda L) x β₀ hx hβ₀good h
        (fun c hc' => (hS' c (hGoodIcc _ _ hx hβ₀good h.le c hc')).2.2.1)
      have hle := Auxiliary755.flowTime_mono hx'.1.le h.le hβ₀c
      have h0 : flowTime L β₀ - flowTime L x = 0 := by
        have := hx'.2.2.1
        rw [hτ₀] at hle ⊢
        linarith
      rw [h0, zero_mul] at hc
      linarith
    · rw [h, hlsdef]
    · obtain ⟨c, -, hc, hgc⟩ := hmvt (flowLambda L) β₀ x hβ₀good hx h
        (fun c hc' => (hS' c (hGoodIcc _ _ hβ₀good hx h.le c hc')).2.2.1)
      have hΔ : 0 ≤ flowTime L x - flowTime L β₀ := by
        have := Auxiliary755.flowTime_mono hβ₀pos.le h.le hx'.2.1
        linarith
      have hnp : timeDeriv L (flowLambda L) c ≤ 0 := by
        have := (hS' c hgc).2.2.2.2.2.2
        nlinarith [sq_nonneg (flowLambda L c)]
      have := mul_nonpos_of_nonneg_of_nonpos hΔ hnp
      rw [hlsdef]
      linarith
  have hbd : ∀ x, Good x →
      |timeDeriv L (fun b => Real.log (flowB L b)) x| ≤ C₁ * lamStar := by
    intro x hx
    have hx' := (hGood x).1 hx
    obtain ⟨d1, d2, -, -, hGx, hsum, -⟩ := hS' x hx
    have e := Auxiliary755.timeDeriv_logB hx'.1 hx'.2.1 hGx d1 d2
    have hl := hlam x hx
    have hv : timeDeriv L (fun b => Real.log (flowV L b)) x = vRate L x := rfl
    have hg : timeDeriv L (fun b => Real.log (flowG L b)) x = gRate L x := rfl
    rw [e, hv, hg]
    have hC := mul_le_mul_of_nonneg_left hl hC₁.le
    rw [abs_le]
    constructor <;> linarith [le_abs_self (vRate L x), neg_abs_le (vRate L x),
      le_abs_self (gRate L x), neg_abs_le (gRate L x), abs_nonneg (uRate L x),
      abs_nonneg (vRate L x), abs_nonneg (gRate L x)]
  have hlogcmp : ∀ a b : ℝ, Good a → Good b → a ≤ b →
      |Real.log (flowB L b) - Real.log (flowB L a)| ≤
        (flowTime L b - flowTime L a) * (C₁ * lamStar) := by
    intro a b ha hb hab
    have ha' := (hGood a).1 ha
    have hb' := (hGood b).1 hb
    rcases hab.lt_or_eq with h | h
    · obtain ⟨c, -, hc, hgc⟩ := hmvt (fun x => Real.log (flowB L x)) a b ha hb h
        (fun c hc' => by
          have hgc := (hGood c).1 (hGoodIcc a b ha hb h.le c hc')
          exact Auxiliary755.differentiableAt_logB hgc.1 hgc.2.1
            (hS' c (hGoodIcc a b ha hb h.le c hc')).2.2.2.2.1)
      have hΔ : 0 ≤ flowTime L b - flowTime L a := by
        have := Auxiliary755.flowTime_mono ha'.1.le h.le hb'.2.1
        linarith
      rw [hc, abs_mul, abs_of_nonneg hΔ]
      exact mul_le_mul_of_nonneg_left (hbd c hgc) hΔ
    · subst h
      simp
  -- the anchor point at the start of the final window
  obtain ⟨β', hβ'0, hβ'c, hβ'τ, hβ'B⟩ : ∃ β' : ℝ, 0 < β' ∧
      ENNReal.ofReal β' < criticalIntensity L ∧
      flowTime L β' = max (entryS0 L) (T - 1) ∧ flowB L β' ≤ 3 / 2 * Bbar := by
    by_cases hcase : T - 1 ≤ entryS0 L
    · refine ⟨β₀, hβ₀pos, hβ₀c, ?_, ?_⟩
      · rw [hτ₀]
        exact (max_eq_left hcase).symm
      · linarith
    · have hcase := not_le.1 hcase
      have hβ₀le : (β₀ : ℝ) ≤ β := by
        by_contra hlt
        have hlt := not_le.1 hlt
        have h1 := Auxiliary755.flowTime_mono β.coe_nonneg hlt.le hβ₀c
        rw [hτ₀] at h1
        have h2 := (le_max_right (entryS0 L) (T - 1)).trans hlo
        linarith
      have hcont : ContinuousOn (flowTime L) (Set.Icc (β₀ : ℝ) β) := fun c hc =>
        (Auxiliary755.differentiableAt_flowTime (lt_of_lt_of_le hβ₀pos hc.1)
          (Auxiliary755.carrier_mono hc.2 hβc)).continuousAt.continuousWithinAt
      have hmem : T - 1 ∈ Set.Icc (flowTime L β₀) (flowTime L β) :=
        ⟨by rw [hτ₀]; exact hcase.le, (le_max_right _ _).trans hlo⟩
      obtain ⟨β', hβ'mem, hβ'eq⟩ := intermediate_value_Icc hβ₀le hcont hmem
      have hβ'0 : 0 < β' := lt_of_lt_of_le hβ₀pos hβ'mem.1
      have hβ'c := Auxiliary755.carrier_mono hβ'mem.2 hβc
      have hnn : ((β'.toNNReal : ℝ≥0) : ℝ) = β' := Real.coe_toNNReal β' hβ'0.le
      refine ⟨β', hβ'0, hβ'c, by rw [hβ'eq, max_eq_right hcase.le], ?_⟩
      have := hLbulk L hLa T hE hB huniq β'.toNNReal hβ'c (by rw [hnn]; linarith)
        (by rw [hnn, hβ'eq])
      rwa [hnn] at this
  have hGoodβ : Good β := (hGood β).2 ⟨hβpos, hβc, hτβ, hhi⟩
  have hGoodβ' : Good β' := (hGood β').2 ⟨hβ'0, hβ'c, by rw [hβ'τ]; exact le_max_left _ _,
    by rw [hβ'τ]; exact max_le hsT (by linarith)⟩
  obtain ⟨hdG, hdV, -, -, hGβ, -, -⟩ := hS' β hGoodβ
  obtain ⟨-, -, -, -, hGβ', -, -⟩ := hS' β' hGoodβ'
  intro logB
  refine ⟨Auxiliary755.flowB_pos hβc hGβ,
    (Auxiliary755.differentiableAt_logB hβpos hβc hGβ).differentiableWithinAt,
    (Auxiliary755.differentiableAt_flowTime hβpos hβc).differentiableWithinAt, ?_,
    Auxiliary755.timeDeriv_logB hβpos hβc hGβ hdG hdV, hbd β hGoodβ, ?_⟩
  · rw [derivWithin_flowTime hβpos.le hβc]
    exact mul_pos hGβ (chiReal_pos hβc)
  · have hbound : 0 ≤ C₁ * lamStar := mul_nonneg hC₁.le hlam₀.le
    have hlogle : Real.log (flowB L β) ≤ Real.log (flowB L β') + C₁ * lamStar := by
      rcases le_total β' β with h | h
      · have h1 := (abs_le.1 (hlogcmp β' β hGoodβ' hGoodβ h)).2
        have hΔ1 : flowTime L β - flowTime L β' ≤ 1 := by
          rw [hβ'τ]
          have := le_max_right (entryS0 L) (T - 1)
          linarith
        have h2 : (flowTime L β - flowTime L β') * (C₁ * lamStar) ≤ C₁ * lamStar :=
          mul_le_of_le_one_left hbound hΔ1
        linarith
      · have h1 := hlogcmp β β' hGoodβ hGoodβ' h
        have hΔ0 : flowTime L β' - flowTime L β ≤ 0 := by
          rw [hβ'τ]
          linarith
        have h2 := mul_nonpos_of_nonpos_of_nonneg hΔ0 hbound
        have h3 := abs_nonpos_iff.1 (h1.trans h2)
        linarith
    have hBpos := Auxiliary755.flowB_pos hβc hGβ
    have hB'pos := Auxiliary755.flowB_pos hβ'c hGβ'
    calc flowB L β = Real.exp (Real.log (flowB L β)) := (Real.exp_log hBpos).symm
      _ ≤ Real.exp (Real.log (flowB L β') + C₁ * lamStar) := Real.exp_le_exp.2 hlogle
      _ = flowB L β' * Real.exp (C₁ * lamStar) := by rw [Real.exp_add, Real.exp_log hB'pos]
      _ ≤ (3 / 2 * Bbar) * (4 / 3) :=
          mul_le_mul hβ'B hexp (Real.exp_pos _).le (by positivity)
      _ = M_B / 2 := by
          show _ = 4 * Bbar / 2
          ring

end Z6
