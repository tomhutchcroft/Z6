module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux
public import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2

/-! # Stopped Fourier envelope from the logistic inequality -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary616

private theorem cross_arith {phi chiβ chib d cg ρ zb eA X : ℝ} (hcg : 0 < cg) (hρ : 0 < ρ)
    (hphi : 0 < phi) (hχβ : 0 < chiβ) (hχb : 0 < chib) (hd0 : 0 ≤ d) (hχbd : chib * d ≤ 4)
    (heA : 0 < eA) (heA2 : eA ≤ 2) (hX : X = chiβ / chib / eA)
    (c2 : cg / 2 * ρ ≤ zb - eA) (c3 : X * (zb - eA) ≤ phi⁻¹) :
    phi * (chiβ * d) ≤ 16 / (cg * ρ) := by
  have hr0 : 0 < chiβ / chib := div_pos hχβ hχb
  have e2 : chiβ / chib / 2 ≤ X := by
    rw [hX]
    exact div_le_div_of_nonneg_left hr0.le heA heA2
  have hcgρ2 : 0 ≤ cg / 2 * ρ := by positivity
  have e3 : chiβ / chib / 2 * (cg / 2 * ρ) ≤ phi⁻¹ :=
    le_trans (mul_le_mul e2 c2 hcgρ2 (by rw [hX]; positivity)) c3
  have e4 : phi * (chiβ / chib / 2 * (cg / 2 * ρ)) ≤ 1 := by
    calc _ ≤ phi * phi⁻¹ := mul_le_mul_of_nonneg_left e3 hphi.le
      _ = 1 := mul_inv_cancel₀ hphi.ne'
  have e5 : phi * chiβ * (cg * ρ) ≤ 4 * chib := by
    have h := mul_le_mul_of_nonneg_right e4 (by positivity : 0 ≤ 4 * chib)
    have h2 : phi * (chiβ / chib / 2 * (cg / 2 * ρ)) * (4 * chib) = phi * chiβ * (cg * ρ) := by
      field_simp
      ring
    linarith only [h, h2]
  have e6 : phi * (chiβ * d) * (cg * ρ) ≤ 16 := by
    have h := mul_le_mul_of_nonneg_right e5 hd0
    have h2 : phi * (chiβ * d) * (cg * ρ) = phi * chiβ * (cg * ρ) * d := by ring
    have h3 : 4 * chib * d = 4 * (chib * d) := by ring
    linarith only [h, h2, h3, hχbd]
  rw [le_div_iff₀ (mul_pos hcg hρ)]
  exact e6

private theorem envelope_bound {phi chiβ d cg ρ : ℝ} (hcg : 0 < cg) (hρ1 : ρ ≤ 1) (hρ : 0 < ρ)
    (hphi1 : phi ≤ 1) (hχβ : 0 < chiβ) (hd0 : 0 ≤ d)
    (hcross : ρ ≤ chiβ * d → phi * (chiβ * d) ≤ 16 / (cg * ρ)) :
    phi ≤ (2 + 16 / (cg * ρ)) / (1 + chiβ * d) := by
  have hχd : 0 ≤ chiβ * d := mul_nonneg hχβ.le hd0
  have h16 : 0 ≤ 16 / (cg * ρ) := by positivity
  rw [le_div_iff₀ (by linarith only [hχd])]
  by_cases hρβ : ρ ≤ chiβ * d
  · have := hcross hρβ
    nlinarith only [this, hphi1, h16]
  · have hρβ' := not_le.1 hρβ
    have h2 := mul_le_mul_of_nonneg_right hphi1 (by linarith only [hχd] : (0 : ℝ) ≤ 1 + chiβ * d)
    nlinarith only [h2, hρβ', hρ1, h16]

end Auxiliary616

theorem entry_stopped_fourier_envelope_from_logistic_of_inputs
    (h_entry_fourier_logistic_inequality :
        ∃ εmax : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧
        ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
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
          let βstar : ℝ≥0 := 1 / 2
          let E (b : ℝ≥0) :=
            let τ := twoPoint L b
            let τ2 := τ ⋆ᵣ₊ τ
            let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
            let U := stop₃ b / susceptibility L b
            (flowG L b)⁻¹ - 1 + (H + 2 * U).toReal / flowG L b
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            βstar ≤ β → flowTime L β ≤ T →
            let pull (b : ℝ) := E b.toNNReal * (flowG L b * chiReal L b)
            0 ≤ E β ∧ E β ≤ C * entryJ L * (1 + flowTime L β) ∧
            IntervalIntegrable pull volume (βstar : ℝ) (β : ℝ) ∧
            (∫ b in (βstar : ℝ)..(β : ℝ), pull b) ≤ C * entryJ L * entryR L ^ 4 ∧
            ∀ θ : UnitAddTorus (Fin 6),
              let f (b : ℝ) := Real.log (phi L b.toNNReal θ)
              0 < phi L β θ ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
              susceptibility L β < ⊤ ∧
              (⨆ z, (J ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) < ⊤ ∧
              stop₃ β < ⊤ ∧
              DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
              timeDeriv L f β = (markRayleigh L β θ).re - 1 ∧
              (markRayleigh L β θ).re - 1 ≤ -1 + phi L β θ + E β)
    (h_entry_fourier_gap_at_initial_time_or_crossing :
        ∃ εmax ρmax c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < ρmax ∧ 0 < c ∧
        ∀ ρ ε₀ Cstar : ℝ, 0 < ρ → ρ ≤ ρmax → 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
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
          let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
          let d := fun θ => 1 - (Jhat θ).re
          let βstar : ℝ≥0 := 1 / 2
          let j := entryJ L
          (βstar : ℝ≥0∞) < criticalIntensity L ∧ chiReal L βstar ≤ 2 ∧
          (∀ x : Fin 6 → ℤ, 0 < interaction L x →
            percolationMeasure L βstar {ω | cluster ω 0 = {0, x}} =
              ENNReal.ofReal ((1 - Real.exp (-(βstar : ℝ) * j)) *
                Real.exp (-(βstar : ℝ) * (2 - 2 * j))) ∧
            ENNReal.ofReal (c * j) ≤ percolationMeasure L βstar {ω | cluster ω 0 = {0, x}}) ∧
          (∀ θ, c * d θ ≤ 1 - phi L βstar θ) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → βstar ≤ β → flowTime L β ≤ T →
            ∀ θ, ρ ≤ chiReal L β * d θ →
              ∃ b ∈ Set.Icc βstar β, phi L b θ ≤ 1 - c * ρ ∧
                (if ρ ≤ chiReal L βstar * d θ then b = βstar else
                  chiReal L b * d θ = ρ ∧ ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < ρ))
    :
    ∃ εmax ρ C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < ρ ∧ 0 < C ∧ 0 < c ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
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
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let E (b : ℝ≥0) :=
        let τ := twoPoint L b
        let τ2 := τ ⋆ᵣ₊ τ
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
        let U := stop₃ b / susceptibility L b
        (flowG L b)⁻¹ - 1 + (H + 2 * U).toReal / flowG L b
      let βstar : ℝ≥0 := 1 / 2
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → βstar ≤ β → flowTime L β ≤ T →
        ∀ θ,
          let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹
          0 < phi L β θ ∧ 0 ≤ d θ ∧ phi L β θ ≤ C / (1 + chiReal L β * d θ) ∧
          DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
          (1 - E β) * reciprocal β - 1 ≤ timeDeriv L reciprocal β ∧
          (∀ b ∈ Set.Icc βstar β,
            (if ρ ≤ chiReal L βstar * d θ then b = βstar else
              chiReal L b * d θ = ρ ∧ ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < ρ) →
            let pull (a : ℝ) := E a.toNNReal * (flowG L a * chiReal L a)
            let A := ∫ a in (b : ℝ)..(β : ℝ), pull a
            let z (a : ℝ≥0) := (phi L a θ)⁻¹
            IntervalIntegrable pull volume (b : ℝ) (β : ℝ) ∧
            c * ρ ≤ z b - Real.exp A ∧
            Real.exp (flowTime L β - flowTime L b - A) * (z b - Real.exp A) ≤ z β) := by
  obtain ⟨ε1, hε1, hε1', hlog⟩ := h_entry_fourier_logistic_inequality
  obtain ⟨ε2, ρmax, cg, hε2, hε2', hρmax, hcg, hgap⟩ :=
    h_entry_fourier_gap_at_initial_time_or_crossing
  have hρ : 0 < min ρmax 1 := lt_min hρmax one_pos
  have hcgρ : 0 < cg * min ρmax 1 := mul_pos hcg hρ
  refine ⟨min ε1 ε2, min ρmax 1, 2 + 16 / (cg * min ρmax 1), cg / 2, lt_min hε1 hε2,
    (min_le_left _ _).trans hε1', hρ, by positivity, by positivity, ?_⟩
  intro ε₀ Cstar hε₀ hεle hCs
  obtain ⟨C1, hC1, L1, hL1, hlogL'⟩ :=
    hlog ε₀ Cstar hε₀ (hεle.trans (min_le_left _ _)) hCs
  obtain ⟨L2, hL2, hgapL'⟩ := hgap (min ρmax 1) ε₀ Cstar hρ (min_le_left _ _) hε₀
    (hεle.trans (min_le_right _ _)) hCs
  have hη0 : 0 < min (cg * min ρmax 1 / 2) 1 := lt_min (by positivity) one_pos
  have hsmall : ∀ᶠ L : ℕ in atTop, Real.exp (C1 * (entryJ L * entryR L ^ 4)) <
      1 + min (cg * min ρmax 1 / 2) 1 := by
    have := (Real.continuous_exp.tendsto 0).comp
      (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four C1)
    simp only [Function.comp_def, Real.exp_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨L3, hL3⟩ := eventually_atTop.1 hsmall
  refine ⟨max (max L1 L2) L3, le_max_of_le_left (le_max_of_le_left hL1), ?_⟩
  intro L hL
  have hLL1 : L1 ≤ L := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hL
  have hLL2 : L2 ≤ L := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hL
  have hLL3 : L3 ≤ L := (le_max_right _ _).trans hL
  have hLpos : 1 ≤ L := hL1.trans hLL1
  have hlogL := hlogL' L hLL1
  have hgapL := hgapL' L hLL2
  have hsmallL := hL3 L hLL3
  intro βe te J K4 stop₁ stop₂ stop₃ good T hTe hTS hgood Jhat d E βstar β hβ hβs hβT θ
  have hlogT := hlogL T hTe hTS hgood
  have hgapT := hgapL T hTe hTS hgood
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hstar : ((βstar : ℝ≥0) : ℝ) = 1 / 2 := by norm_num [βstar]
  have hβ0 : (1 / 2 : ℝ) ≤ β := by
    have := NNReal.coe_le_coe.2 hβs
    rwa [hstar] at this
  have hd0 : 0 ≤ d θ := by
    have := Auxiliary616.re_Jhat_le_one hLpos θ
    simp only [d]
    linarith
  have hd2 : d θ ≤ 2 := by
    have := Auxiliary616.neg_one_le_re_Jhat hLpos θ
    simp only [d]
    linarith
  -- the pointwise inputs at every intensity between `βstar` and `β`
  have hbr : ∀ x : ℝ≥0, βstar ≤ x → x ≤ β →
      0 < phi L x θ ∧ 0 < flowG L x ∧ 0 < chiReal L x ∧ 0 ≤ E x ∧
      DifferentiableAt ℝ (fun y : ℝ => (phi L y.toNNReal θ)⁻¹) (x : ℝ) ∧
      (flowG L x * chiReal L x) * ((1 - E x) * (phi L x θ)⁻¹ - 1) ≤
        deriv (fun y : ℝ => (phi L y.toNNReal θ)⁻¹) (x : ℝ) := by
    intro x hx1 hx2
    have hx1' : (1 / 2 : ℝ) ≤ x := by
      have := NNReal.coe_le_coe.2 hx1
      rwa [hstar] at this
    have hx0 : (0 : ℝ) < x := by linarith
    have hxc : (x : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hx2) hβ
    have hxc' : ENNReal.ofReal (x : ℝ) < criticalIntensity L := by simpa using hxc
    have hxT : flowTime L x ≤ T :=
      le_trans (Auxiliary269.flowTime_mono_real x.2 (by exact_mod_cast hx2) hβ') hβT
    obtain ⟨hE0, hEb, hint, hI, hθ⟩ := hlogT x hxc hx1 hxT
    obtain ⟨hphi, hG, hchi, h1, h2, h3, hdiff, hTD, hineq⟩ := hθ θ
    have hdiffAt : DifferentiableAt ℝ (fun y : ℝ => Real.log (phi L y.toNNReal θ)) (x : ℝ) :=
      hdiff.differentiableAt (Ici_mem_nhds hx0)
    have hq : 0 < flowG L x * chiReal L x := mul_pos hG hchi
    have hTD' : deriv (fun y : ℝ => Real.log (phi L y.toNNReal θ)) (x : ℝ) =
        (flowG L x * chiReal L x) * ((markRayleigh L x θ).re - 1) := by
      rw [← hTD, timeDeriv_eq _ hx0.le hxc', derivWithin_of_mem_nhds (Ici_mem_nhds hx0)]
      field_simp
    have hpos : ∀ᶠ y in 𝓝 (x : ℝ), 0 < phi L y.toNNReal θ := by
      filter_upwards [(ENNReal.continuous_ofReal.tendsto (x : ℝ)).eventually
        (gt_mem_nhds hxc')] with y hy
      have hb := phi_bounds hLpos (β := y.toNNReal) hy θ
      exact lt_of_lt_of_le hb.2.2.1 hb.2.2.2
    have hder := Auxiliary616.hasDerivAt_inv_of_log hpos hdiffAt
    refine ⟨hphi, hG, hchi, hE0, hder.differentiableAt, ?_⟩
    rw [hder.deriv, hTD', Real.toNNReal_coe]
    have hz : phi L x θ * (phi L x θ)⁻¹ = 1 := mul_inv_cancel₀ hphi.ne'
    have hz0 : 0 < (phi L x θ)⁻¹ := inv_pos.2 hphi
    have hkey : 0 ≤ (flowG L x * chiReal L x) * (phi L x θ)⁻¹ *
        (-((markRayleigh L x θ).re - 1) - 1 + E x + phi L x θ) :=
      mul_nonneg (mul_nonneg hq.le hz0.le) (by linarith)
    have e : (flowG L x * chiReal L x) * (phi L x θ)⁻¹ * phi L x θ = flowG L x * chiReal L x := by
      rw [mul_assoc, mul_comm _ (phi L x θ), hz, mul_one]
    nlinarith [hkey, e]
  obtain ⟨hcritβ, hchi2, -, -, hmain⟩ := hgapT
  obtain ⟨-, -, hintβ, hIβ, -⟩ := hlogT β hβ hβs hβT
  set pull : ℝ → ℝ := fun a => E a.toNNReal * (flowG L a * chiReal L a) with hpull
  have hstarβ : IntervalIntegrable pull volume ((βstar : ℝ≥0) : ℝ) (β : ℝ) := hintβ
  have hIβ' : ∫ a in ((βstar : ℝ≥0) : ℝ)..(β : ℝ), pull a ≤
      C1 * (entryJ L * entryR L ^ 4) := by
    calc _ ≤ C1 * entryJ L * entryR L ^ 4 := hIβ
      _ = _ := by ring
  have hlift : ∀ u : ℝ, (1 / 2 : ℝ) ≤ u → u ≤ β →
      ∃ x : ℝ≥0, (x : ℝ) = u ∧ βstar ≤ x ∧ x ≤ β := by
    intro u hu1 hu2
    have hu0 : 0 ≤ u := by linarith
    refine ⟨u.toNNReal, Real.coe_toNNReal _ hu0, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0, hstar]; exact hu1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu2
  have hchimono : ∀ a b : ℝ≥0, a ≤ b → b ≤ β → chiReal L a ≤ chiReal L b := by
    intro a b hab hbβ
    have hbc : ENNReal.ofReal (b : ℝ) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by exact_mod_cast hbβ)) hβ'
    have hac : ENNReal.ofReal (a : ℝ) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by exact_mod_cast hab.trans hbβ)) hβ'
    calc chiReal L a = Real.exp (flowTime L a) := (exp_flowTime hac).symm
      _ ≤ Real.exp (flowTime L b) :=
        Real.exp_le_exp.2 (Auxiliary269.flowTime_mono_real a.2 (by exact_mod_cast hab) hbc)
      _ = chiReal L b := exp_flowTime hbc
  have core : ∀ b : ℝ≥0, βstar ≤ b → b ≤ β → phi L b θ ≤ 1 - cg * min ρmax 1 →
      IntervalIntegrable pull volume (b : ℝ) (β : ℝ) ∧
      cg / 2 * min ρmax 1 ≤ (phi L b θ)⁻¹ - Real.exp (∫ a in (b : ℝ)..(β : ℝ), pull a) ∧
      Real.exp (flowTime L β - flowTime L b - ∫ a in (b : ℝ)..(β : ℝ), pull a) *
        ((phi L b θ)⁻¹ - Real.exp (∫ a in (b : ℝ)..(β : ℝ), pull a)) ≤ (phi L β θ)⁻¹ ∧
      Real.exp (∫ a in (b : ℝ)..(β : ℝ), pull a) ≤ 2 := by
    intro b hb1 hb2 hphib
    have hb1' : (1 / 2 : ℝ) ≤ b := by
      have := NNReal.coe_le_coe.2 hb1
      rwa [hstar] at this
    have hbβ : (b : ℝ) ≤ β := by exact_mod_cast hb2
    have hpullnn : ∀ u ∈ Set.Icc (b : ℝ) β, 0 ≤ pull u := by
      intro u hu
      obtain ⟨x, rfl, h1, h2⟩ := hlift u (hb1'.trans hu.1) hu.2
      obtain ⟨-, hG, hchi, hE, -⟩ := hbr x h1 h2
      simp only [hpull, Real.toNNReal_coe]
      exact mul_nonneg hE (mul_nonneg hG.le hchi.le)
    have hint_b : IntervalIntegrable pull volume (b : ℝ) (β : ℝ) := by
      refine hstarβ.mono_set (uIcc_subset_uIcc ?_ ?_)
      · rw [uIcc_of_le (by rw [hstar]; linarith)]
        exact ⟨by rw [hstar]; linarith, hbβ⟩
      · rw [uIcc_of_le (by rw [hstar]; linarith)]
        exact ⟨by rw [hstar]; linarith, le_rfl⟩
    have hAle : ∫ a in (b : ℝ)..(β : ℝ), pull a ≤ C1 * (entryJ L * entryR L ^ 4) := by
      have h1 : IntervalIntegrable pull volume ((βstar : ℝ≥0) : ℝ) (b : ℝ) := by
        refine hstarβ.mono_set (uIcc_subset_uIcc ?_ ?_)
        · rw [uIcc_of_le (by rw [hstar]; linarith)]
          exact ⟨le_rfl, by rw [hstar]; linarith⟩
        · rw [uIcc_of_le (by rw [hstar]; linarith)]
          exact ⟨by rw [hstar]; linarith, hbβ⟩
      have h3 := intervalIntegral.integral_add_adjacent_intervals h1 hint_b
      have h4 : 0 ≤ ∫ a in ((βstar : ℝ≥0) : ℝ)..(b : ℝ), pull a := by
        refine intervalIntegral.integral_nonneg (by exact_mod_cast hb1) (fun u hu => ?_)
        obtain ⟨x, rfl, h1, h2⟩ := hlift u (by rw [← hstar]; exact hu.1) (hu.2.trans hbβ)
        obtain ⟨-, hG, hchi, hE, -⟩ := hbr x h1 h2
        simp only [hpull, Real.toNNReal_coe]
        exact mul_nonneg hE (mul_nonneg hG.le hchi.le)
      linarith
    have hexpA : Real.exp (∫ a in (b : ℝ)..(β : ℝ), pull a) <
        1 + min (cg * min ρmax 1 / 2) 1 :=
      lt_of_le_of_lt (Real.exp_le_exp.2 hAle) hsmallL
    have hm1 := min_le_left (cg * min ρmax 1 / 2) 1
    have hm2 := min_le_right (cg * min ρmax 1 / 2) 1
    have hz : ∀ x ∈ Set.Icc (b : ℝ) β, HasDerivAt (fun y : ℝ => (phi L y.toNNReal θ)⁻¹)
        (deriv (fun y : ℝ => (phi L y.toNNReal θ)⁻¹) x) x := by
      intro x hx
      obtain ⟨xn, rfl, h1, h2⟩ := hlift x (hb1'.trans hx.1) hx.2
      exact (hbr xn h1 h2).2.2.2.2.1.hasDerivAt
    have ht : ∀ x ∈ Set.Icc (b : ℝ) β, HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
      intro x hx
      exact Auxiliary616.hasDerivAt_flowTime (by linarith [hx.1])
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx.2) hβ')
    have hq : ∀ x ∈ Set.Icc (b : ℝ) β, 0 ≤ flowG L x * chiReal L x := by
      intro x hx
      obtain ⟨xn, rfl, h1, h2⟩ := hlift x (hb1'.trans hx.1) hx.2
      obtain ⟨-, hG, hchi, -⟩ := hbr xn h1 h2
      exact (mul_pos hG hchi).le
    have hode : ∀ x ∈ Set.Icc (b : ℝ) β,
        (flowG L x * chiReal L x) * (phi L x.toNNReal θ)⁻¹ - pull x * (phi L x.toNNReal θ)⁻¹ -
          flowG L x * chiReal L x ≤ deriv (fun y : ℝ => (phi L y.toNNReal θ)⁻¹) x := by
      intro x hx
      obtain ⟨xn, rfl, h1, h2⟩ := hlift x (hb1'.trans hx.1) hx.2
      have h := (hbr xn h1 h2).2.2.2.2.2
      simp only [hpull, Real.toNNReal_coe]
      calc _ = (flowG L xn * chiReal L xn) * ((1 - E xn) * (phi L xn θ)⁻¹ - 1) := by ring
        _ ≤ _ := h
    have hgr := Auxiliary616.gronwall_lower (a := (b : ℝ)) (b := (β : ℝ)) hbβ
      (z := fun y : ℝ => (phi L y.toNNReal θ)⁻¹)
      (z' := deriv (fun y : ℝ => (phi L y.toNNReal θ)⁻¹)) (t := flowTime L)
      (q := fun x => flowG L x * chiReal L x) (p := pull) hz ht hq hpullnn hint_b hode
    simp only [Real.toNNReal_coe] at hgr
    have hpb : 0 < phi L b θ := (hbr b hb1 hb2).1
    have hu : 0 < 1 - cg * min ρmax 1 := lt_of_lt_of_le hpb hphib
    have hzb : 1 + cg * min ρmax 1 ≤ (phi L b θ)⁻¹ := by
      calc 1 + cg * min ρmax 1 ≤ (1 - cg * min ρmax 1)⁻¹ := by
            rw [← one_div, le_div_iff₀ hu]
            nlinarith [sq_nonneg (cg * min ρmax 1)]
        _ ≤ (phi L b θ)⁻¹ := inv_anti₀ hpb hphib
    refine ⟨hint_b, ?_, hgr, ?_⟩
    · have : cg / 2 * min ρmax 1 = cg * min ρmax 1 / 2 := by ring
      linarith
    · linarith
  have huniq : ∀ b b₀ : ℝ≥0, βstar ≤ b → βstar ≤ b₀ →
      (if min ρmax 1 ≤ chiReal L βstar * d θ then b = βstar else
        chiReal L b * d θ = min ρmax 1 ∧
          ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < min ρmax 1) →
      (if min ρmax 1 ≤ chiReal L βstar * d θ then b₀ = βstar else
        chiReal L b₀ * d θ = min ρmax 1 ∧
          ∀ a ∈ Set.Ico βstar b₀, chiReal L a * d θ < min ρmax 1) → b = b₀ := by
    intro b b₀ hb hb₀ h h₀
    by_cases hc : min ρmax 1 ≤ chiReal L βstar * d θ
    · simp only [hc, ↓reduceIte] at h h₀
      rw [h, h₀]
    · simp only [hc, ↓reduceIte] at h h₀
      rcases lt_trichotomy b b₀ with hlt | heq | hgt
      · have := h₀.2 b ⟨hb, hlt⟩
        linarith [h.1]
      · exact heq
      · have := h.2 b₀ ⟨hb₀, hgt⟩
        linarith [h₀.1]
  have hphiβ : 0 < phi L β θ := (hbr β hβs le_rfl).1
  have hchiβ : 0 < chiReal L β := (hbr β hβs le_rfl).2.2.1
  have hbound : phi L β θ ≤ (2 + 16 / (cg * min ρmax 1)) / (1 + chiReal L β * d θ) := by
    refine Auxiliary616.envelope_bound hcg (min_le_right _ _) hρ (phi_bounds hLpos hβ θ).2.1
      hchiβ hd0 ?_
    intro hρβ
    obtain ⟨b, hb, hphib, hcondb⟩ := hmain β hβ hβs hβT θ hρβ
    obtain ⟨-, c2, c3, c4⟩ := core b hb.1 hb.2 hphib
    have hcondb' : (if min ρmax 1 ≤ chiReal L βstar * d θ then b = βstar else
        chiReal L b * d θ = min ρmax 1 ∧
          ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < min ρmax 1) := hcondb
    have hχb : chiReal L b * d θ ≤ 4 := by
      by_cases hc : min ρmax 1 ≤ chiReal L βstar * d θ
      · simp only [hc, ↓reduceIte] at hcondb'
        rw [hcondb']
        nlinarith only [mul_le_mul hchi2 hd2 hd0 (by norm_num)]
      · simp only [hc, ↓reduceIte] at hcondb'
        rw [hcondb'.1]
        linarith only [min_le_right ρmax 1]
    have hbc : ENNReal.ofReal (b : ℝ) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by exact_mod_cast hb.2)) hβ'
    have e1 : Real.exp (flowTime L β - flowTime L b - ∫ a in (b : ℝ)..(β : ℝ), pull a) =
        chiReal L β / chiReal L b / Real.exp (∫ a in (b : ℝ)..(β : ℝ), pull a) := by
      rw [Real.exp_sub, Real.exp_sub, exp_flowTime hβ', exp_flowTime hbc]
    exact Auxiliary616.cross_arith hcg hρ hphiβ hchiβ (hbr b hb.1 hb.2).2.2.1 hd0 hχb
      (Real.exp_pos _) c4 e1 c2 c3
  refine ⟨hphiβ, hd0, hbound, (hbr β hβs le_rfl).2.2.2.2.1.differentiableWithinAt, ?_, ?_⟩
  · have hβ0' : (0 : ℝ) < β := by linarith
    have hq : 0 < flowG L β * chiReal L β := mul_pos (hbr β hβs le_rfl).2.1 hchiβ
    show (1 - E β) * (phi L (β : ℝ).toNNReal θ)⁻¹ - 1 ≤
      timeDeriv L (fun b : ℝ => (phi L b.toNNReal θ)⁻¹) β
    rw [Real.toNNReal_coe, timeDeriv_eq _ hβ0'.le hβ', derivWithin_of_mem_nhds (Ici_mem_nhds hβ0'),
      le_div_iff₀ hq]
    exact le_of_eq_of_le (mul_comm _ _) (hbr β hβs le_rfl).2.2.2.2.2
  · intro b hb hcond
    have hρβ : min ρmax 1 ≤ chiReal L β * d θ := by
      by_cases hc : min ρmax 1 ≤ chiReal L βstar * d θ
      · exact hc.trans (mul_le_mul_of_nonneg_right (hchimono βstar β hβs le_rfl) hd0)
      · simp only [hc, ↓reduceIte] at hcond
        rw [← hcond.1]
        exact mul_le_mul_of_nonneg_right (hchimono b β hb.2 le_rfl) hd0
    obtain ⟨b₀, hb₀, hphi₀, hcond₀⟩ := hmain β hβ hβs hβT θ hρβ
    have hbb : b = b₀ := huniq b b₀ hb.1 hb₀.1 hcond hcond₀
    subst hbb
    obtain ⟨c1, c2, c3, -⟩ := core b hb.1 hb.2 hphi₀
    exact ⟨c1, c2, c3⟩

end Z6

end
