module

public import Z6.TwoPoint.Defs

/-!
# The stopped library estimates, specialized
`energy` supplies the two hypotheses of the marked energy estimate. `ledger` makes the choices of `tp:stops`,
once and for all, so that no history hypothesis is left.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Inputs

/-- Source: `tp:stops`. -/
theorem energy
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ Cᵢ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      markedSquareIntegral L β ≤ Cᵢ ∧
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤
            ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4) := by
    have h_two_point_fourier_envelope_of_contraction :=
      @Z6.two_point_fourier_envelope_of_contraction
    have h_marked_fourier_envelope_of_contraction := @Z6.marked_fourier_envelope_of_contraction
    have h_mark_contraction_at_three_fifths := @Z6.mark_contraction_at_three_fifths
    have h_even_kernel_four_vertex_test := @Z6.even_kernel_four_vertex_test
    have h_two_point_fourier_energy_feedback := @Z6.two_point_fourier_energy_feedback
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_scale_exponent_lower_bound := @Z6.scale_exponent_lower_bound
    have h_marked_row_crude_square_bound := @Z6.marked_row_crude_square_bound
    have h_marked_energy_multiplier_flow := @Z6.marked_energy_multiplier_flow
    have h_endpoint_and_fourier_energy_feedback := @Z6.endpoint_and_fourier_energy_feedback
    have h_marked_and_two_point_fourier_envelopes :=
      @Z6.marked_and_two_point_fourier_envelopes_of_inputs
        (@h_two_point_fourier_envelope_of_contraction) (@h_marked_fourier_envelope_of_contraction)
        (@h_mark_contraction_at_three_fifths)
    have h_marked_energy_cutoff_reduction := @Z6.marked_energy_cutoff_reduction_of_inputs
        (@h_marked_and_two_point_fourier_envelopes)
    have h_marked_energy_centered_forcing := @Z6.marked_energy_centered_forcing_of_inputs_v4
        (@h_even_kernel_four_vertex_test) (@h_two_point_fourier_energy_feedback)
        (@h_stopped_scale_window) (@h_marked_energy_cutoff_reduction)
        (@h_scale_exponent_lower_bound)
    have h_marked_energy_forcing := @Z6.marked_energy_forcing_of_inputs_v2
        (@h_marked_row_crude_square_bound) (@h_two_point_fourier_energy_feedback)
        (@h_marked_energy_cutoff_reduction) (@h_scale_exponent_lower_bound)
    have h_stopped_marked_energy_barrier := @Z6.stopped_marked_energy_barrier_of_inputs
        (@h_marked_energy_multiplier_flow) (@h_marked_energy_cutoff_reduction)
        (@h_marked_energy_centered_forcing) (@h_marked_energy_forcing)
    have h_stopped_late_fourier_bounds := @Z6.stopped_late_fourier_bounds_of_inputs
        (@h_stopped_marked_energy_barrier) (@h_endpoint_and_fourier_energy_feedback)
    have h_stopped_marked_energy_and_late_fourier :=
      @Z6.stopped_marked_energy_and_late_fourier_of_inputs
        (@h_stopped_marked_energy_barrier) (@h_stopped_late_fourier_bounds)
    exact @h_stopped_marked_energy_and_late_fourier Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth

/-- The estimates (a)–(f) of `tp:stops` at every subcritical time after entry, with constants
independent of the range and of time. -/
theorem ledger : ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∃ (CS CQ CF CC CE CW Cmom κ : ℝ), 0 < κ ∧ 0 < CS ∧ ∀ L ≥ L₀,
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
    let d := flowLambda L β
    -- (a), provisional bounds at β
    (|vRate L β / d + 6| ≤ 1e-8 ∧ |timeDeriv L (flowLambda L) β / d ^ 2 + 21 / 2| ≤ 1e-8 ∧
      eta1 L β + eta2 L β + ⨆ θ, markVariance L β θ ≤ ENNReal.ofReal d) ∧
    -- (b)
    (∀ θ : UnitAddTorus (Fin 6), max 1 (torusFreqNorm θ * corrLength L β) ≤ 4 *
      d ^ (-(1 / 128 : ℝ)) →
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| ≤
        CS * (max 1 (torusFreqNorm θ * corrLength L β)) ^ 4 * Real.sqrt d ∧
      |(∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re / phi L β θ ^ 2 - 1| ≤
        CS * (max 1 (torusFreqNorm θ * corrLength L β)) ^ 4 * d * Real.log (1 / d) ∧
      profileAt L β θ / CS ≤ phi L β θ) ∧
    -- (c)
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 1000000 : ℝ)) →
      |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| ≤ CQ * d ^ (1 / 32 : ℝ)) ∧
    -- (d)
    (∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
      torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
      ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → max ‖f A‖ ‖g A‖ ≤ 1 + normalizedVolume L β A ^ 1) →
      ‖clusterInner L β f (contactOperator L β g) -
        (((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re / phi L β θ ^ 2 : ℝ) : ℂ) *
          clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g‖ ≤
        CF / c * d ^ (1 / 600 : ℝ)) ∧
    -- (e), rank two, marks 0 and 1, constant one
    |normalizedCycleSum L β 2 (markVector [0, 1]) - 1| ≤ CC * d ^ κ ∧
    -- (f)
    markedSquareIntegral L β ≤ CE ∧
    (latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤
        ENNReal.ofReal (CW * (1 + (Real.log (1 / d)) ^ 4)) ∧
    -- (a), moments
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 → volumeMoment L β k < ⊤ ∧
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom := by
  have hδ : (1e-8 : ℝ) ≤ 1e-8 := le_rfl
  obtain ⟨c₀, Ce, Cbd, Cb, Cop', hc, hc1, -, -, K, K', hA⟩ :=
    augmented_provisional_bounds_at_all_subcritical_times 1e-8 2 (by norm_num) hδ (by norm_num)
      1e-12 (by norm_num) (by norm_num) 2700
  obtain ⟨t1, ht1, hF⟩ :=
    polynomially_bounded_attachment_form 1 Cb Cop' 1e-8 (4 * 2) c₀ K K' hδ hc hc1 1 1 1 1 1
  obtain ⟨t2, ht2, hE⟩ := energy Cb Cop' 1e-8 (4 * 2) c₀ K K' hδ hc hc1 1 1 1 1 1
  obtain ⟨cf, hcf, hC⟩ :=
    fixed_rank_scalar_cycle_laws 2 le_rfl 2700 (by norm_num) (by decide) Cb Cop'
    1e-8 c₀ K K' hδ hc hc1 1 1 1 1 1
  obtain ⟨t3, ht3, hC⟩ := hC (4 * 2)
  let τ := min t1 (min t2 t3)
  have hτ : 0 < τ := lt_min ht1 (lt_min ht2 ht3)
  obtain ⟨rk, -, hrk, -, γ, ce, -, hce, hA⟩ :=
    hA 1 1 τ 1 1 1 one_pos one_pos hτ one_pos one_pos one_pos
  obtain ⟨R1, a1, R2, a2, -, -, -, -, hA⟩ := hA 3 1 1 1 1 le_rfl 1 zero_le_one
  obtain ⟨Cσ, Cop, Cpf, Cmk, Cfm, CI, Cwk, cut, Cc, Cpr, Ct, Cpv, Cs, Crw, Csp, Cen, Chs, Cfx, hCfx,
    Cmom, -, L1, hL1, hA⟩ := hA R1 a1 R2 a2 le_rfl le_rfl le_rfl le_rfl
  obtain ⟨CF, -, L2, hF⟩ :=
    hF τ hτ (min_le_left _ _) 1 1 1 1 1 R1 a1 R2 a2 cut CI Cwk Cop Cpf Cmk Cfm
    Cc Cpr Ct Cpv Cs Crw Csp Cen
  obtain ⟨CE, -, CW, -, hE⟩ :=
    hE τ hτ ((min_le_right _ _).trans (min_le_left _ _)) 1 1 1 1 1 R1 a1 R2 a2
    cut CI Cwk Cop Cpf Cmk Cfm Cc Cpr Ct Cpv Cs Crw Csp Cen
  obtain ⟨_, -, L3, hE⟩ := hE 4 (by norm_num)
  obtain ⟨CC, -, L4, hC⟩ :=
    hC τ hτ ((min_le_right _ _).trans (min_le_right _ _)) 1 1 1 1 1 R1 a1 R2 a2
    cut CI Cwk Cop Cpf Cmk Cfm Cc Cpr Ct Cpv Cs Crw Csp Cen le_rfl ce Cfx hce hCfx
  obtain ⟨CS, hCS, L5, hS⟩ := scalar_fourier_profile_comparison 1e-8 (4 * 2) c₀ K K' hδ hc hc1 Cσ
  obtain ⟨CQ, -, L6, hQ⟩ :=
    marked_kernel_ratio_profile 1e-8 (4 * 2) c₀ K K' hδ hc hc1 Cb Cop' 1 Cop Cpf Cmk Cfm
  refine ⟨L1 + L2 + L3 + L4 + L5 +
    L6, by omega, CS, CQ, CF, CC, CE, CW, Cmom, cf ce, hcf ce hce, hCS, ?_⟩
  intro L hL β hβ hs
  obtain ⟨-, hA⟩ := hA L (by omega)
  obtain ⟨hfull, -, hmom⟩ := hA (flowTime L β) hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, h12, h13⟩ := hfull
  have hst := And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h6 (And.intro h7
    (And.intro h8 h12))))))
  have hs2 : entryS0 L / 2 ≤ flowTime L β := by
    have : 0 ≤ entryS0 L := sq_nonneg _
    linarith
  have hpb := h1.1.2.2.2 β β.2 (by simpa using hβ) hs2 le_rfl
  have hs' := hS L (by omega) _ h1 h5 β hβ hs le_rfl
  have hq0 : EntryCycleProfiles 1 0 Cpf Cmk Cfm L := by
    intro b hb hb1 hb2
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := h12 b hb hb1 hb2
    exact ⟨p1, p2, p3, p4, p5, p6, p7, fun m hm => p8 m (hm.trans (by norm_num))⟩
  have hq' := hQ L (by omega) _ h1 h6 hq0 β hβ hs le_rfl
  have hf' := hF L (by omega) _ hst β hβ hs le_rfl
  have he' := hE L (by omega) _ hst β hβ hs le_rfl
  have hc' := hC L (by omega) _ hst (fun b hb hb1 hb2 => by
    obtain ⟨-, hsys, -⟩ := h13.2.2.2.2 b hb hb1 hb2
    exact ⟨hsys.1, fun r _ h2r hr => hsys.2 r h2r (hr.trans hrk)⟩) β hβ hs le_rfl
  refine ⟨⟨hpb.2.1, hpb.2.2.1, by simpa using hpb.2.2.2.1⟩, fun θ hθ => ?_, fun θ hθ => ?_, ?_, ?_,
    he'.1, he'.2.1, fun k hk hk3 => ?_⟩
  · obtain ⟨-, q1, q2, q3, -, -⟩ := hs' θ hθ
    refine ⟨q1, by simpa using q2, ?_⟩
    convert q3 using 2
    simp [profileAt, profilePsi, mul_pow]
  · simpa using (hq' θ hθ).2.2
  · intro θ c h0 hle hw f g hf hg hb
    simpa using ((hf' θ c h0 hle hw).2 f g hf hg hb).2.2.2
  · have h := hc'.1 1 (by decide) ![0, 1, 0] (by decide)
    have h2 := (le_add_of_nonneg_right (abs_nonneg _)).trans h
    have hk : cycleConst 2 = 1 := by norm_num [cycleConst]
    simpa [hk] using h2
  · exact (hmom β hβ ⟨hs, le_rfl⟩).2 k hk hk3

end Z6.TwoPoint.Inputs
end
