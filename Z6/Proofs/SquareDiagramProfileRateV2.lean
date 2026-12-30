module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.SquareDiagramProfileRateAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Assembly.PrimitiveBoundaryMassEstimates
import Z6.Assembly.StoppedScaleWindow
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private theorem operator_stops {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (happrox : ∀ k, F22.operatorProfileError L β k ≤ ENNReal.ofReal (1 / 200) ∨
      F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1)) ≤
        ENNReal.ofReal (1 / 200)) :
    (⨆ k, F22.clusterOperatorNorm L β k
      (fun f => Auxiliary386.perp (⟨β, hb, hβ⟩, k)
        (markedBlock L β (fun _ _ _ _ => 1) (Auxiliary386.perp (⟨β, hb, hβ⟩, k) f)))) ≤ 1 / 16 ∧
    (⨆ k, ⨆ (_ : (30 : ℝ) ≤ torusFreqNorm k * corrLength L β),
      F22.clusterOperatorNorm L β k (markedBlock L β (fun _ _ _ _ => 1))) ≤ 1 / 100 := by
  have hq (q : Auxiliary386.Point L) : ‖Auxiliary386.perpOp hL q‖ ≤ 2 := by
    have hp : ‖Auxiliary386.projOp hL q‖ = 1 := by simp [Auxiliary386.projOp, Auxiliary386.uVec_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [hp]
    linarith only [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Auxiliary386.H Auxiliary77.Shape)]
  have compressed (q : Auxiliary386.Point L) (B : Auxiliary386.H Auxiliary77.Shape →L[ℂ] Auxiliary386.H Auxiliary77.Shape) :
      ‖(Auxiliary386.perpOp hL q).comp (B.comp (Auxiliary386.perpOp hL q))‖ ≤ 4 * ‖B‖ := by
    calc
      _ ≤ ‖Auxiliary386.perpOp hL q‖ * (‖B‖ * ‖Auxiliary386.perpOp hL q‖) :=
        ((Auxiliary386.perpOp hL q).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (B.opNorm_comp_le _) (norm_nonneg _))
      _ ≤ 2 * (‖B‖ * 2) := by gcongr <;> exact hq q
      _ = _ := by ring
  have rank_killed (q : Auxiliary386.Point L) (a : ℝ) :
      (Auxiliary386.perpOp hL q).comp ((Auxiliary386.blockOp hL q - a • Auxiliary386.projOp hL q).comp (Auxiliary386.perpOp hL q)) =
      (Auxiliary386.perpOp hL q).comp ((Auxiliary386.blockOp hL q).comp (Auxiliary386.perpOp hL q)) := by
    have hi : (Auxiliary386.projOp hL q).comp (Auxiliary386.projOp hL q) = Auxiliary386.projOp hL q := by
      simp [Auxiliary386.projOp, InnerProductSpace.rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, Auxiliary386.uVec_norm]
    have hzero : (Auxiliary386.projOp hL q).comp (Auxiliary386.perpOp hL q) = 0 := by
      rw [Auxiliary386.perpOp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hi, sub_self]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, hzero, smul_zero, sub_zero]
  have hbnd (k : UnitAddTorus (Fin 6)) :
      let q : Auxiliary386.Point L := (⟨β, hb, hβ⟩, k)
      ‖Auxiliary386.blockOp hL q - (F22.psiAtFrequency L β k ^ 2) • Auxiliary386.projOp hL q‖ ≤ 1 / 200 ∨
        ‖Auxiliary386.blockOp hL q‖ ≤ 1 / 200 := by
    intro q
    rcases happrox k with he | he
    · left
      unfold F22.operatorProfileError at he
      rw [Auxiliary386.norm_error hL q, ← ofReal_norm] at he
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp he
    · right
      rw [Auxiliary386.norm_block hL q, ← ofReal_norm] at he
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp he
  have cut (n : ℕ) (hn : 0 < n) : (1 / (n : ℝ≥0∞)) = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  constructor
  · rw [show (16 : ℝ≥0∞) = (↑(16 : ℕ) : ℝ≥0∞) from rfl, cut _ (by norm_num)]
    refine iSup_le fun k => ?_
    let q : Auxiliary386.Point L := (⟨β, hb, hβ⟩, k)
    rw [Auxiliary386.norm_both hL q, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases hbnd k with ha | ha
    · rw [← rank_killed q (F22.psiAtFrequency L β k ^ 2)]
      exact (compressed _ _).trans (by linarith)
    · exact (compressed _ _).trans (by linarith)
  · rw [show (100 : ℝ≥0∞) = (↑(100 : ℕ) : ℝ≥0∞) from rfl, cut _ (by norm_num)]
    refine iSup_le fun k => iSup_le fun hk => ?_
    let q : Auxiliary386.Point L := (⟨β, hb, hβ⟩, k)
    rw [Auxiliary386.norm_block hL q, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases hbnd k with ha | ha
    · let a := F22.psiAtFrequency L β k ^ 2
      have hn : ‖a • Auxiliary386.projOp hL q‖ ≤ a :=
        (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by
          simp [a, Auxiliary386.projOp, Auxiliary386.uVec_norm, Real.norm_of_nonneg (sq_nonneg _)])
      have he := norm_le_norm_sub_add (Auxiliary386.blockOp hL q) (a • Auxiliary386.projOp hL q)
      have hψ := Auxiliary386.profile_le q (by norm_num : (0 : ℝ) < 30) hk
      norm_num at hψ
      linarith only [he, hn, ha, hψ]
    · linarith

private theorem entryTime_tendsto : Tendsto entryS0 atTop atTop := by
  refine tendsto_atTop_mono (fun L => ?_)
    (tendsto_log_rangeCount.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  rw [entryS0_eq]
  nlinarith [sq_nonneg (Real.log (rangeCount L) - 1)]

private theorem coupling_scales {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L) (hb : (1 / 2 : ℝ) ≤ β)
    {d t c₀ c A m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hc₀ : 0 < c₀) (hc : 0 < c)
    (hdβ : d = flowLambda L β) (htβ : t = flowTime L β)
    (ht : entryS0 L ≤ t) (hrecip : d⁻¹ ≤ c₀⁻¹ * (rangeCount L : ℝ) + 11 * t)
    (hA : A = c₀⁻¹ + 44) (hm : m = min 1 (continuumC4 * (c ^ 2 / 4) ^ 2))
    (hlarge : A ^ 2 / m ≤ t / 2)
    (hg : c * d ^ (0.287 : ℝ) ≤ flowG L β) (hv : (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β) :
    Real.exp (entryS0 L / 2) / chiReal L β ≤ A * d ∧
    0 < corrLength L β ∧ d ^ (-(1 / 1000000 : ℝ)) ≤ Real.pi * corrLength L β := by
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hm0 : 0 < m := by rw [hm]; positivity
  have hA0 : 0 < A := by rw [hA]; positivity
  have hcR : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL
  have hRange : (rangeCount L : ℝ) ≤ Real.exp (t / 4) := by
    rw [← Real.exp_log hcR, Real.exp_le_exp]
    rw [entryS0_eq] at ht
    nlinarith [sq_nonneg (Real.log (rangeCount L) - 1)]
  have htE : t ≤ 4 * Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
  have hinv : d⁻¹ ≤ A * Real.exp (t / 4) := by
    refine hrecip.trans ?_
    rw [hA, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hRange (by positivity))
      (by linarith only [htE])
  have ht0 : 0 ≤ t := le_trans (by rw [entryS0_eq]; positivity) ht
  have hχ : chiReal L β = Real.exp t := by rw [htβ, exp_flowTime hβ]
  have hentry : Real.exp (entryS0 L / 2) / chiReal L β ≤ A * d := by
    rw [hχ, ← Real.exp_sub]
    have h := (inv_le_iff_one_le_mul₀ hd).1 hinv
    have h' : Real.exp (-(t / 4)) ≤ A * d := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      convert h using 1
      ring
    exact (Real.exp_le_exp.2 (by linarith)).trans h'
  have hG : c * Real.sqrt d ≤ flowG L β := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) hc.le).trans hg
  have hV : c ^ 2 / 4 * d ≤ flowV L β := calc
    _ = (1 / 2 : ℝ) ^ 2 * (c * Real.sqrt d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd.le]; ring
    _ ≤ _ := (by gcongr)
    _ ≤ _ := hv
  have hSpos : 0 < flowS L β := flowS_pos hL (by linarith) hβ
  have hS3 : continuumC4 * (c ^ 2 / 4) ^ 2 * d ≤ flowS L β ^ 3 := by
    have he : d * flowS L β ^ 3 = continuumC4 * flowV L β ^ 2 := by
      rw [hdβ, flowLambda]
      field_simp
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ c ^ 2 / 4 * d) hV 2
    rw [mul_pow] at hh
    apply le_of_mul_le_mul_left (a := d) _ hd
    rw [he]
    convert mul_le_mul_of_nonneg_left hh hC4.le using 1
    ring
  have hS : m * d ≤ flowS L β := by
    have hm1 : m ≤ 1 := hm ▸ min_le_left _ _
    have hmC : m ≤ continuumC4 * (c ^ 2 / 4) ^ 2 := hm ▸ min_le_right _ _
    have hbase : 0 ≤ m * d := by positivity
    have hmd : m * d ≤ 1 := (mul_le_mul hm1 hd1 hd.le zero_le_one).trans_eq (one_mul _)
    have hcube : (m * d) ^ 3 ≤ flowS L β ^ 3 := calc
      _ = (m * d) ^ 2 * (m * d) := by ring
      _ ≤ 1 * (m * d) := by gcongr; simpa using pow_le_pow_left₀ hbase hmd 2
      _ ≤ _ := by rw [one_mul]; exact (mul_le_mul_of_nonneg_right hmC hd.le).trans hS3
    exact (pow_le_pow_iff_left₀ hbase hSpos.le (by decide : 3 ≠ 0)).1 hcube
  have hχd : d⁻¹ ^ 2 ≤ m * chiReal L β := by
    have hExp : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have hE : A ^ 2 ≤ m * Real.exp (t / 2) :=
      ((div_le_iff₀ hm0).1 (hlarge.trans hExp)).trans_eq (mul_comm _ _)
    calc
      _ ≤ (A * Real.exp (t / 4)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hinv 2
      _ = A ^ 2 * Real.exp (t / 4) ^ 2 := by ring
      _ ≤ (m * Real.exp (t / 2)) * Real.exp (t / 4) ^ 2 := by gcongr
      _ = _ := by
        rw [hχ, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
  have hξ2 : d⁻¹ ≤ corrLength L β ^ 2 := by
    rw [corrLength_sq, show xiSqReal L β = flowS L β * chiReal L β by
      rw [flowS]; exact (div_mul_cancel₀ _ (chiReal_pos hβ).ne').symm]
    calc
      _ = d * d⁻¹ ^ 2 := by field_simp
      _ ≤ d * (m * chiReal L β) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm d m]
        exact mul_le_mul_of_nonneg_right hS (chiReal_pos hβ).le
  have hξ0 := corrLength_nonneg L β
  have hξ : 0 < corrLength L β := by
    by_contra! hn
    rw [le_antisymm hn hξ0, zero_pow (by decide : 2 ≠ 0)] at hξ2
    exact (inv_pos.mpr hd).not_ge hξ2
  refine ⟨hentry, hξ, ?_⟩
  have hpow : d ^ (-(1 / 1000000 : ℝ)) ≤ corrLength L β := by
    apply (pow_le_pow_iff_left₀ (by positivity) hξ0 (by decide : 2 ≠ 0)).1
    rw [← Real.rpow_mul_natCast hd.le]
    refine le_trans ?_ hξ2
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  exact hpow.trans (by nlinarith [Real.pi_gt_three])

-- The polynomial order only limits the tests in the last entry clause.
private theorem cycleProfiles_of_le {Klook Cprofile Cmark : ℝ} {Cform : ℕ → ℝ}
    {L m n : ℕ} (hmn : m ≤ n)
    (h : EntryCycleProfiles Klook n Cprofile Cmark Cform L) :
    EntryCycleProfiles Klook m Cprofile Cmark Cform L := by
  intro β hβ hstart hstop
  obtain ⟨hlook, hfin, hint, hrate, hone, hthree, herr, hforms⟩ := h β hβ hstart hstop
  exact ⟨hlook, hfin, hint, hrate, hone, hthree, herr, fun k hk => hforms k (hk.trans hmn)⟩

set_option linter.unusedVariables false in
/-- The stopped unmarked profile used in the square integral requires `EntryStanding` with τe fixed
before the entry constants, and every profileOrder supplies the order-zero entry data. -/
theorem square_diagram_profile_rate_of_inputs_v2
    (h_stopped_fourier_square_tail : ∀ (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryOperatorProfiles Cb CopAbs Klook Cop L →
      ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L βs → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      open Classical in
      let Mark := Set (Fin 6 → ℤ) → ℂ
      let op := F22.clusterOperatorNorm L
      let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
      let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
      let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
      let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
      let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
      let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
      let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
      let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
      let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
      let h := flowTime L β - flowTime L βs
      let ε := ⨆ b : Set.Icc βs β, boundaryMass L b
      ε < ⊤ ∧ (∫⁻ k in {k | R₀ * Real.exp (h / 2) ≤ torusFreqNorm k * corrLength L β},
        ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal
          (C * (Real.exp (-h / 3) + Real.exp (entryS0 L / 2) / chiReal L β + ε.toReal / flowG L β)))
    (h_unmarked_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))))
    (h_stopped_coarse_operator_profile : ∀ (τ : ℝ) (hτ : 0 < τ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryOperatorProfiles Cb CopAbs Klook Cop L →
      EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      open Classical in
      let err := F22.operatorProfileError L
      let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
      let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
      square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
      |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * flowLambda L β ^ (1 / 4000000 : ℝ) := by
  obtain ⟨τe₀, hτe₀, hprofile⟩ := h_unmarked_cycle_attachment_profiles Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cp, hCp, Lp, profile⟩ := hprofile τe hτe hτele Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Ct, hCt, Lt, tail⟩ := h_stopped_fourier_square_tail (1 / 200) 30
    (by norm_num) (by norm_num) (by norm_num) δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨Cbnd, hCbnd, Lb, boundary⟩ := primitive_boundary_mass_estimates
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨Lc, coarse⟩ := h_stopped_coarse_operator_profile (1 / 200) (by norm_num)
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨c, hc, Ctime, hCtime, Cw, hCw, Ca, hCa, Lw, window⟩ :=
    stopped_scale_window (1 / 1000000) 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let A := c₀⁻¹ + 44
  let m := min 1 (continuumC4 * (c ^ 2 / 4) ^ 2)
  let η := Real.exp (-(2000000 * Real.log 30))
  have hη : 0 < η := Real.exp_pos _
  have hη1 : η < 1 := Real.exp_lt_one_iff.mpr (by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 30)])
  have hηpow : η ^ (1 / 2000000 : ℝ) = 1 / 30 := by
    rw [show η = Real.exp (-(2000000 * Real.log 30)) from rfl, ← Real.exp_mul,
      show -(2000000 * Real.log 30) * (1 / 2000000 : ℝ) = -Real.log 30 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hJlim : Tendsto entryJ atTop (𝓝 0) := Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds
  have hsmall {r : ℝ} (hr : 0 < r) (D : ℝ) :
      ∀ᶠ L in atTop, D * entryJ L ^ r < 1 / 200 := by
    have hlim := (hJlim.rpow_const (Or.inr hr.le)).const_mul D
    rw [Real.zero_rpow hr.ne', mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨L₁, hlargeL⟩ := eventually_atTop.1 (entryTime_tendsto.eventually_ge_atTop
    (max (1 + Ctime / η) (2 * (A ^ 2 / m))))
  obtain ⟨L₂, hsmallL⟩ := eventually_atTop.1
    ((hsmall (by norm_num : (0 : ℝ) < 1 / 288) Cop).and
      (hsmall (by norm_num : (0 : ℝ) < 1 / 4000000) Cprofile))
  let D := ∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ)
  have hD : 0 ≤ D := integral_nonneg fun w => by dsimp [profilePsi]; positivity
  let B := Ct * (1 + A + 2 * Cbnd * (1 + Cw))
  let C := ((4 * (Real.pi ^ 3 / 6) * Cp + 4 * D) / (2 * Real.pi) ^ 6 + B) / continuumC4
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  refine ⟨C, by dsimp [C]; positivity, max (max (max Lt Lp) (max Lb Lc)) (max Lw (max L₁ (max L₂ 1))), ?_⟩
  intro L hL T hstand β hβ ht hT square Δ
  obtain ⟨hist, -, -, -, op, -, -, cyc'⟩ := id hstand
  have cyc := cycleProfiles_of_le (Nat.zero_le profileOrder) cyc'
  have hL1 : 1 ≤ L := by omega
  have hL₁ : L₁ ≤ L := by omega
  have hL₂ : L₂ ≤ L := by omega
  have hbcrit : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs₀ : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨recip, win, basic⟩ := window L (by omega) T hist
  obtain ⟨hb, -, htime, hg, hv, -⟩ := basic β hβ hhalf hT
  have βpos : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith)
  let d := flowLambda L β
  let Ω := d ^ (-(1 / 1000000 : ℝ))
  have hd : 0 < d := flowLambda_pos hL1 (by exact_mod_cast βpos) hbcrit
  have hdη : d < η := by
    have hlate := (le_max_left _ _).trans ((hlargeL L hL₁).trans ht)
    by_contra! hn
    have hw := div_le_div_of_nonneg_left hCtime.le hη hn
    change flowTime L β ≤ Ctime / d at htime
    linarith
  have hd1 : d ≤ 1 := (hdη.trans hη1).le
  have hpows (r : ℝ) (hr : (1 / 4000000 : ℝ) ≤ r) :
      d ^ r ≤ d ^ (1 / 4000000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 hr
  obtain ⟨x, hx, hxTime⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ β from β.coe_nonneg)
    (Auxiliary774.flowTime_contOn hL1 (a := 0) (by norm_num) hbcrit)
    (show entryS0 L ∈ Icc (flowTime L 0) (flowTime L β) by
      rw [Auxiliary774.flowTime_zero]; exact ⟨hs₀, ht⟩)
  let β₀ := x.toNNReal
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by
      rw [show (β₀ : ℝ) = x from Real.coe_toNNReal _ hx.1]; exact hx.2))).trans_lt hβ
  have hβ₀time : flowTime L β₀ = entryS0 L := by
    rw [show (β₀ : ℝ) = x from Real.coe_toNNReal _ hx.1]; exact hxTime
  have hlower := (hist.2 β₀ hβ₀ (by rw [hβ₀time]; linarith) hβ₀time.le).2.1
  have hinv := (recip β₀ hβ₀ hβ₀time β hβ ht hT).1.2
  have hinv' : d⁻¹ ≤ c₀⁻¹ * (rangeCount L : ℝ) + 11 * flowTime L β := by
    have hj := entryJ_pos hL1
    have hcoup := (inv_le_inv₀ ((mul_pos hc₀ hj).trans_le hlower) (mul_pos hc₀ hj)).2 hlower
    rw [mul_inv, show (entryJ L)⁻¹ = (rangeCount L : ℝ) by simp [entryJ]] at hcoup
    have hslope := mul_le_mul_of_nonneg_right (show 21 / 2 + δ ≤ (11 : ℝ) by linarith)
      (sub_nonneg.mpr ht)
    have hle := mul_le_mul_of_nonneg_left (sub_le_self (flowTime L β) hs₀) (by norm_num : (0 : ℝ) ≤ 11)
    change d⁻¹ ≤ _ + _ at hinv
    exact hinv.trans (add_le_add hcoup (hslope.trans hle))
  have hlarge : A ^ 2 / m ≤ flowTime L β / 2 := by
    linarith [(le_max_right _ _).trans ((hlargeL L hL₁).trans ht)]
  obtain ⟨hentry, hξ, hΩξ⟩ := coupling_scales hL1 hbcrit hb hd hd1 hc₀ hc rfl rfl ht hinv'
    (A := A) (m := m) rfl rfl hlarge hg hv
  obtain ⟨-, -, -, compare, βs, hsb, hsTime, hsEq⟩ := win β hβ ht hT
  have hlog : Real.log (1 / d) = -Real.log d := by rw [one_div, Real.log_inv]
  have hlogpos : 0 < Real.log (1 / d) := Real.log_pos ((lt_div_iff₀ hd).2 (by linarith))
  have hslt : βs < β := hsb.lt_of_ne (by
    intro he; rw [he] at hsEq; linarith)
  have hstops := tail L (by omega) T hist op βs β hslt hβ hsTime ht hT
  have htβ := coarse L (by omega) T hist op cyc β hβ ht hT
  refine ⟨htβ.1, ?_⟩
  have htBound := hstops (by
    intro b hb' hbhalf hbt
    have hbT := hbt.trans hT
    have hbpos : 0 < b := by
      have hf := (basic b hb' hbhalf hbT).1
      exact_mod_cast (show (0 : ℝ) < b by linarith)
    rcases le_or_gt (entryS0 L) (flowTime L b) with hpost | hearly
    · have hpost' := coarse L (by omega) T hist op cyc b hb' hpost hbT
      exact ⟨hpost'.2.2.1, operator_stops hL1 hbpos hb' (fun k => Or.inl (hpost'.2.2.2 k))⟩
    · have hop := op b hb' (by linarith) hearly.le
      have hcyc := cyc b hb' hbhalf hearly.le
      refine ⟨hcyc.2.2.2.1.trans (hsmallL L hL₂).2.le, operator_stops hL1 hbpos hb' (fun k => ?_)⟩
      rcases le_or_gt (torusFreqNorm k * corrLength L b) (2 * entryJ L ^ (-(1 / 128 : ℝ))) with hk | hk
      · exact Or.inl ((hop.2.2.2.1 k hk).trans (ENNReal.ofReal_le_ofReal (hsmallL L hL₂).1.le))
      · have hrad := Real.rpow_nonneg (entryJ_pos hL1).le (-(1 / 128 : ℝ))
        exact Or.inr ((hop.2.2.2.2.1 k (by linarith)).trans
          (ENNReal.ofReal_le_ofReal (hsmallL L hL₂).1.le)))
  let h := flowTime L β - flowTime L βs
  let ε := ⨆ b : Icc βs β, boundaryMass L b
  have hh : h = (1 / 1000000 : ℝ) * Real.log (1 / d) := by dsimp [h]; linarith
  have hdecay : Real.exp (-h / 3) = d ^ (1 / 3000000 : ℝ) := by
    rw [hh, hlog, Real.rpow_def_of_pos hd]; congr 1; ring
  have hcutoff : 30 * Real.exp (h / 2) ≤ Ω := by
    have hη' := (Real.rpow_le_rpow hd.le hdη.le (by norm_num : (0 : ℝ) ≤ 1 / 2000000)).trans_eq hηpow
    have hp : 30 ≤ d ^ (-(1 / 2000000 : ℝ)) := by
      rw [Real.rpow_neg hd.le, le_inv_comm₀ (by norm_num) (by positivity)]
      simpa [one_div] using hη'
    have he : Real.exp (h / 2) = d ^ (-(1 / 2000000 : ℝ)) := by
      rw [hh, hlog, Real.rpow_def_of_pos hd]; congr 1; ring
    rw [he, show Ω = d ^ (-(1 / 2000000 : ℝ) + -(1 / 2000000 : ℝ)) by
      dsimp only [Ω]; congr 1; norm_num, Real.rpow_add hd]
    gcongr
  have hdlog : d * Real.log (1 / d) ≤ 1 := by
    have hv := (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / d)) hd.le)
    have he : d * (1 / d - 1) = 1 - d := by field_simp
    linarith
  have hgpos : 0 < flowG L β := (mul_pos hc (by positivity)).trans_le hg
  have hε : ε.toReal / flowG L β ≤ 2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ) := by
    apply (div_le_iff₀ hgpos).2
    have he : ε ≤ ENNReal.ofReal ((2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ)) * flowG L β) := by
      refine iSup_le fun b => ?_
      have hbc := (ENNReal.coe_le_coe.2 b.2.2).trans_lt hβ
      have hbcr : ENNReal.ofReal (b.1 : ℝ) < criticalIntensity L := by simpa using hbc
      have hbelow := Auxiliary774.flowTime_le_of_le hL1 b.1.coe_nonneg (by exact_mod_cast b.2.2) hbcrit
      have habove := Auxiliary774.flowTime_le_of_le hL1 βs.coe_nonneg (by exact_mod_cast b.2.1) hbcr
      have hwind := compare b.1 b.2.2 (by linarith only [habove, hsEq])
      have hGb : flowG L b.1 ≤ (1 + Cw) * flowG L β := by
        have ht' := (abs_le.mp hwind.2.1).2
        have hle := mul_le_mul_of_nonneg_left hdlog hCw.le
        have hle' : flowG L b.1 / flowG L β ≤ 1 + Cw := by
          change flowG L b.1 / flowG L β - 1 ≤ Cw * d * Real.log (1 / d) at ht'
          rw [mul_assoc] at ht'
          linarith only [ht', hle]
        exact (div_le_iff₀ hgpos).1 hle'
      have bhalf := hsTime.trans habove
      obtain ⟨hb₁, -⟩ := basic b.1 hbc bhalf (hbelow.trans hT)
      have hdb := flowLambda_pos hL1 (by linarith only [hb₁]) hbcr
      have hDb : flowLambda L b.1 ^ (1 / 8 : ℝ) ≤ 2 * d ^ (1 / 8 : ℝ) := calc
        _ ≤ (2 * d) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hdb.le hwind.1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 8 : ℝ) * d ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hd.le
        _ ≤ _ := by
          gcongr
          calc
            (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
      refine (boundary L (by omega) T hist op b.1 hbc (hsTime.trans habove) (hbelow.trans hT)).2.trans
        (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ Cbnd * ((1 + Cw) * flowG L β) * (2 * d ^ (1 / 8 : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hGb hCbnd.le) hDb
            (Real.rpow_nonneg hdb.le _) (mul_nonneg hCbnd.le (by positivity))
        _ = _ := by ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  have htail : (∫⁻ k in {k | Ω ≤ torusFreqNorm k * corrLength L β},
      ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (B * d ^ (1 / 4000000 : ℝ)) := by
    refine (lintegral_mono_set (fun k hk => hcutoff.trans hk)).trans
      (htBound.2.trans (ENNReal.ofReal_le_ofReal ?_))
    change Ct * (Real.exp (-h / 3) + Real.exp (entryS0 L / 2) / chiReal L β +
      ε.toReal / flowG L β) ≤ _
    rw [hdecay]
    have hsum := add_le_add (add_le_add (hpows (1 / 3000000) (by norm_num)) hentry) hε
    have hd' : d ≤ d ^ (1 / 4000000 : ℝ) := by simpa using hpows 1 (by norm_num)
    calc
      _ ≤ Ct * (d ^ (1 / 4000000 : ℝ) + A * d +
        2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hsum hCt.le
      _ ≤ Ct * (d ^ (1 / 4000000 : ℝ) + A * d ^ (1 / 4000000 : ℝ) +
        2 * Cbnd * (1 + Cw) * d ^ (1 / 4000000 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' hA.le))
            (mul_le_mul_of_nonneg_left (hpows (1 / 8) (by norm_num)) (by positivity))) hCt.le
      _ = _ := by unfold B; ring
  have hΩ : 0 < Ω := by dsimp [Ω]; positivity
  have hinterior (k : UnitAddTorus (Fin 6)) (hk : torusFreqNorm k * corrLength L β < Ω) :
      |(phi L β k)⁻¹ - 1 - (torusFreqNorm k * corrLength L β) ^ 2 / 12| ≤ Cp * d ^ (2 / 100000 : ℝ) := by
    have hk' := profile L (by omega) T hstand β hβ ht hT k (by change _ ≤ 2 * Ω; linarith)
    have he := hk'.2.2.1
    refine le_trans ?_ he
    exact le_add_of_nonneg_right (abs_nonneg _) |>.trans
      (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have htotal := Auxiliary434.fourier_integral_error hβ hL1 hξ hΩ hΩξ hinterior htail (by positivity)
  have he1 : Ω ^ 6 * d ^ (2 / 100000 : ℝ) ≤ d ^ (1 / 4000000 : ℝ) := by
    dsimp [Ω]
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
    exact hpows _ (by norm_num)
  have he2 : 1 / Ω ≤ d ^ (1 / 4000000 : ℝ) := by
    change 1 / (d ^ (-(1 / 1000000 : ℝ))) ≤ _
    rw [Real.rpow_neg hd.le, one_div, inv_inv]
    exact hpows _ (by norm_num)
  have htotal' : |(∫ k, phi L β k ^ 4 ∂nuMeasure L β) - continuumC4| ≤
      ((4 * (Real.pi ^ 3 / 6) * Cp + 4 * D) / (2 * Real.pi) ^ 6 + B) * d ^ (1 / 4000000 : ℝ) :=
    htotal.trans (by
      have h₁ := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 4 * (Real.pi ^ 3 / 6) * Cp by positivity)
      have h₂ := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 4 * D by positivity)
      have h₃ := div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by positivity : 0 ≤ (2 * Real.pi) ^ 6)
      change (4 * (Real.pi ^ 3 / 6) * Ω ^ 6 * (Cp * d ^ (2 / 100000 : ℝ)) +
        4 / Ω * D) / (2 * Real.pi) ^ 6 + B * d ^ (1 / 4000000 : ℝ) ≤ _
      convert add_le_add_right h₃ (B * d ^ (1 / 4000000 : ℝ)) using 1 <;> ring)
  change |(flowV L β ^ 2 * (square β).toReal / chiReal L β) / d - 1| ≤ _
  rw [show flowV L β ^ 2 * (square β).toReal / chiReal L β =
    d / continuumC4 * ∫ k, phi L β k ^ 4 ∂nuMeasure L β from square_diagram_normalization hL1 βpos hβ]
  rw [show ∀ x : ℝ, (d / continuumC4 * x) / d - 1 = (x - continuumC4) / continuumC4 by
    intro x; field_simp]
  rw [abs_div, abs_of_pos hC4]
  exact (div_le_div_of_nonneg_right htotal' hC4.le).trans_eq (by unfold C; ring)

end Z6
