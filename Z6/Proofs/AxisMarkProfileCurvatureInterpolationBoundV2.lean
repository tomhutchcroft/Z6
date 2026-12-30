module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
import Z6.Analysis.Interpolation
import Z6.Assembly.PhiBounds
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Interpolation of the axis mark profile

The variance bound gives the small profile amplitude. Spatial moments and the scale comparison
then give the curvature estimate from the interpolation lemma.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The variance bound controls the mark profile at every axis frequency. -/
private theorem profile_le_of_variance {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {A : ℝ} (hA : 0 ≤ A)
    (hvar : eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal A)
    (w : ℝ) : |markProfileF L β w| ≤ A := by
  let θ := axisFrequency L β w
  have hv : (markVariance L β θ).toReal ≤ A :=
    ENNReal.toReal_le_of_le_ofReal hA
      ((le_iSup (markVariance L β) θ).trans (le_add_self.trans hvar))
  obtain ⟨hp, hp₁, _, _⟩ := phi_bounds hL hβ θ
  change |phi L β θ * (markVariance L β θ).toReal| ≤ A
  rw [abs_of_nonneg (mul_nonneg hp ENNReal.toReal_nonneg)]
  exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hp₁).trans hv

/-- Apply the interval interpolation lemma to a globally smooth profile. -/
private theorem profile_interpolation {m : ℕ} (hm : 2 ≤ m) :
    ∃ I > (0 : ℝ), ∀ (F : ℝ → ℝ) (ε H : ℝ),
      ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) F →
      (∀ w ∈ Set.Icc (-1 : ℝ) 1, |F w| ≤ ε) →
      (∀ w ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv (2 * m) F w| ≤ H) →
      |iteratedDeriv 2 F 0| ≤ I * (ε + ε ^ (1 - 1 / (m : ℝ)) * H ^ (1 / (m : ℝ))) := by
  obtain ⟨I, hI⟩ := interpolation_bound.{0} hm
  refine ⟨|I| + 1, by positivity, fun F ε H hF hε hH => ?_⟩
  have hU : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by exact_mod_cast (show 2 ≤ 2 * m by omega))
  have h := hI ℝ F ε H hF.contDiffOn
    (fun w hw => by simpa only [Real.norm_eq_abs] using hε w hw)
    (fun w hw => by
      rw [iteratedDerivWithin_eq_iteratedDeriv hU hF.contDiffAt hw, Real.norm_eq_abs]
      exact hH w hw)
  rw [iteratedDerivWithin_eq_iteratedDeriv hU hF₂.contDiffAt h0, Real.norm_eq_abs] at h
  have hε₀ := (abs_nonneg _).trans (hε 0 h0)
  have hH₀ := (abs_nonneg _).trans (hH 0 h0)
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self I).trans (le_add_of_nonneg_right zero_le_one))
    (add_nonneg hε₀ (mul_nonneg (Real.rpow_nonneg hε₀ _) (Real.rpow_nonneg hH₀ _))))

/-- The small profile and inverse growth bounds combine by adding their powers of λ. -/
private theorem interp_le_of_scale {ca θ q A c lam G ε : ℝ}
    (hca : 0 ≤ ca) (hq : 0 ≤ q) (hp : 0 ≤ 1 - q)
    (hgain : 1 + ca / 2 ≤ (1 + ca) * (1 - q) + θ * (-q))
    (hA : 0 < A) (hc : 0 < c) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hε : 0 ≤ ε)
    (hamp : ε ≤ A * lam ^ (1 + ca)) (hscale : c * lam ^ θ ≤ G) :
    ε ^ (1 - q) * G ^ (-q) ≤ (A ^ (1 - q) * c ^ (-q)) * lam ^ (1 + ca / 2) ∧
      ε ≤ A * lam ^ (1 + ca / 2) := by
  have hbase : 0 < c * lam ^ θ := mul_pos hc (Real.rpow_pos_of_pos hlam _)
  have hG := hbase.trans_le hscale
  refine ⟨?_, hamp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by linarith)) hA.le)⟩
  calc
    ε ^ (1 - q) * G ^ (-q) ≤ (A * lam ^ (1 + ca)) ^ (1 - q) * (c * lam ^ θ) ^ (-q) :=
      mul_le_mul (Real.rpow_le_rpow hε hamp hp)
        (Real.rpow_le_rpow_of_nonpos hbase hscale (neg_nonpos.mpr hq))
        (Real.rpow_nonneg hG.le _) (Real.rpow_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hlam.le _)) _)
    _ = (A ^ (1 - q) * c ^ (-q)) * lam ^ ((1 + ca) * (1 - q) + θ * (-q)) := by
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hlam.le _),
        Real.mul_rpow hc.le (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
        ← Real.rpow_mul hlam.le, Real.rpow_add hlam]
      ring
    _ ≤ (A ^ (1 - q) * c ^ (-q)) * lam ^ (1 + ca / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ hgain)
        (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hc.le _))

/-- The suprema are on the unit interval used by base:interpolation. -/
theorem axis_mark_profile_curvature_interpolation_bound_of_inputs_v2
    (h_uniform_spatial_moments : ∀ (n : ℕ) (_hn : 1 ≤ n)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
              C * corrLength L βt ^ (2 * n) ∧
            volumeBiased L βt (finLift fun A => ENNReal.ofReal
                ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                  ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
            ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
            ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
              |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_integrated_active_variance_bound :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ K₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let a (b : ℝ) :=
            ⨆ θ : UnitAddTorus (Fin 6),
              max ((markVariance L b.toNNReal θ).toReal - K₀ * flowLambda L b ^ 2) 0
          (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
            markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
          a β ≤ C * lam ^ (1 + ca) ∧
          eta1 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
            ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_scale_exponent_lower_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
        (_hδ : δ ≤ 1e-8),
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (j : ℕ) (hj : Even j) (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
    4 * (1 + ca + (2 / 7 + 8 * δ)) / ca < (j : ℝ) →
    ∃ C > (0 : ℝ), ∃ Cj > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let F := markProfileF L β
          let U := Set.Icc (-1 : ℝ) 1
          let supF := ⨆ w : U, |F w|
          let supDeriv := ⨆ w : U, |iteratedDeriv j F w|
          let interp := Cj * supF ^ (1 - 2 / (j : ℝ)) * flowG L β ^ (-(2 / (j : ℝ))) + Cj * supF
          ContDiffOn ℝ j F U ∧ supF ≤ C * lam ^ (1 + ca) ∧
          supDeriv ≤ Cj * (flowG L β)⁻¹ ∧
          |iteratedDeriv 2 F 0| ≤ interp ∧ interp ≤ C * lam ^ (1 + ca / 2) := by
  obtain ⟨τv, hτv, hvarτ⟩ :=
    h_integrated_active_variance_bound Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τv, hτv, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    ca hlarge
  by_cases hδle : δ ≤ 0
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 0, ?_⟩
    intro L _ T hstand
    exact (not_lt_of_ge hδle hstand.1.1.1).elim
  have hδpos := lt_of_not_ge hδle
  let θ : ℝ := 2 / 7 + 8 * δ
  have hca : 0 < ca := by dsimp [ca]; norm_num
  have hlarge' : 4 * (1 + ca + θ) < (j : ℝ) * ca := (div_lt_iff₀ hca).mp hlarge
  have hj₄ : 4 ≤ j := by
    have : (4 : ℝ) ≤ j := by dsimp [ca, θ] at hlarge'; linarith
    exact_mod_cast this
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  let q : ℝ := 2 / (j : ℝ)
  have hq : 0 ≤ q := div_nonneg (by norm_num) hjpos.le
  have hp : 0 ≤ 1 - q := sub_nonneg.mpr
    ((div_le_one hjpos).2 (by exact_mod_cast (show 2 ≤ j by omega)))
  have hgain : 1 + ca / 2 ≤ (1 + ca) * (1 - q) + θ * (-q) := by
    have hqbound : q * (1 + ca + θ) < ca / 2 := by
      dsimp [q]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hjpos).2
      convert mul_lt_mul_of_pos_left hlarge' (show (0 : ℝ) < 1 / 2 by norm_num) using 1 <;> ring
    calc
      1 + ca / 2 ≤ 1 + ca - q * (1 + ca + θ) := by linarith only [hqbound]
      _ = _ := by ring
  obtain ⟨m, hmj⟩ := hj
  have hjm : j = 2 * m := by simpa only [two_mul] using hmj
  have hm : 2 ≤ m := by omega
  have hq_eq : 1 / (m : ℝ) = q := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hcast : (j : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hjm
    dsimp [q]
    rw [hcast]
    field_simp
  obtain ⟨D₀, Lmom, hmom⟩ := h_uniform_spatial_moments m (by omega) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, A, hA, Lvar, hvar⟩ := hvarτ τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨c, hc, Lscale, hscale⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Lsmall, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨I, hI, hinterp⟩ := profile_interpolation hm
  let D := |D₀| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₀ : D₀ ≤ D := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  let Cj := I * (D ^ q + 1) + D
  have hCj : 0 < Cj := by dsimp [Cj]; positivity
  have hDCj : D ≤ Cj := le_add_of_nonneg_left (by positivity)
  have hICj : I ≤ Cj := by
    calc
      I = I * 1 := (mul_one _).symm
      _ ≤ I * (D ^ q + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hD.le _)) hI.le
      _ ≤ Cj := le_add_of_nonneg_right hD.le
  have hIDCj : I * D ^ q ≤ Cj :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hI.le).trans
      (le_add_of_nonneg_right hD.le)
  let C := A + Cj * (A ^ (1 - q) * c ^ (-q) + A)
  have hAC : A ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hA.trans_le hAC, Cj, hCj, max 1 (max Lsmall (max Lmom (max Lvar Lscale))), ?_⟩
  intro L hL T hstand hstrict β hβ hs hT lam _ F U ε supDeriv interp
  have history := hstand.1
  simp only [max_le_iff] at hL
  obtain ⟨hLpos, hLsmall, hLmom, hLvar, hLscale⟩ := hL
  obtain ⟨hβhalf, hlamentry⟩ := Auxiliary269.lambda_le_of_stopped hLpos history hβ hs hT
  have hlam : 0 < lam :=
    flowLambda_pos hLpos (by linarith only [hβhalf]) (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hlam₁ : lam ≤ 1 := hlamentry.trans (hsmall L hLsmall hLpos)
  let G := flowG L β
  have hscaleβ : c * lam ^ θ ≤ G := hscale L hLscale T history β hβ hs hT
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hlam _)).trans_le hscaleβ
  obtain ⟨_, _, hcont, hderiv⟩ := hmom L hLmom T history β hβ hs hT
  have hF (w : ℝ) : |F w| ≤ A * lam ^ (1 + ca) :=
    profile_le_of_variance hLpos hβ (by positivity) (hvar L hLvar T hstand hstrict β hβ hs hT).2.2 w
  have hU₀ : (0 : ℝ) ∈ U := by dsimp [U]; norm_num
  let : Nonempty U := ⟨⟨0, hU₀⟩⟩
  have hFsup : ∀ w ∈ U, |F w| ≤ ε := fun w hw =>
    le_ciSup ⟨A * lam ^ (1 + ca), Set.forall_mem_range.mpr fun x : U => hF x⟩ ⟨w, hw⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hFsup 0 hU₀)
  have hamp : ε ≤ A * lam ^ (1 + ca) := ciSup_le fun w : U => hF w
  have htop (w : ℝ) : |iteratedDeriv (2 * m) F w| ≤ D * G⁻¹ :=
    (hderiv _ le_rfl w).trans (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right hD₀ hG.le)
  have htopSup : supDeriv ≤ Cj * G⁻¹ := by
    apply ciSup_le
    intro w
    rw [hjm]
    exact (htop w).trans (mul_le_mul_of_nonneg_right hDCj (inv_nonneg.mpr hG.le))
  have hcurv := hinterp F ε (D * G⁻¹) hcont hFsup (fun w _ => htop w)
  rw [hq_eq, Real.mul_rpow hD.le (inv_nonneg.mpr hG.le), ← Real.rpow_neg_eq_inv_rpow G q] at hcurv
  have hcurv' : |iteratedDeriv 2 F 0| ≤ interp := by
    refine hcurv.trans ?_
    change _ ≤ Cj * ε ^ (1 - q) * G ^ (-q) + Cj * ε
    have ht : 0 ≤ ε ^ (1 - q) * G ^ (-q) :=
      mul_nonneg (Real.rpow_nonneg hε _) (Real.rpow_nonneg hG.le _)
    calc
      _ = (I * D ^ q) * (ε ^ (1 - q) * G ^ (-q)) + I * ε := by ring
      _ ≤ Cj * (ε ^ (1 - q) * G ^ (-q)) + Cj * ε :=
        add_le_add (mul_le_mul_of_nonneg_right hIDCj ht) (mul_le_mul_of_nonneg_right hICj hε)
      _ = _ := by rw [mul_assoc]
  obtain ⟨hmix, hlin⟩ := interp_le_of_scale hca.le hq hp hgain hA hc hlam hlam₁ hε hamp hscaleβ
  have hdecay : interp ≤ C * lam ^ (1 + ca / 2) := by
    change Cj * ε ^ (1 - q) * G ^ (-q) + Cj * ε ≤ _
    calc
      _ = Cj * (ε ^ (1 - q) * G ^ (-q) + ε) := by ring
      _ ≤ Cj * ((A ^ (1 - q) * c ^ (-q)) * lam ^ (1 + ca / 2) + A * lam ^ (1 + ca / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hmix hlin) hCj.le
      _ = (Cj * (A ^ (1 - q) * c ^ (-q) + A)) * lam ^ (1 + ca / 2) := by ring
      _ ≤ C * lam ^ (1 + ca / 2) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (Real.rpow_nonneg hlam.le _)
  exact ⟨by simpa only [hjm] using hcont.contDiffOn,
    hamp.trans (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hlam.le _)), htopSup, hcurv', hdecay⟩

end Z6

end
