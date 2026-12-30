module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.VarianceEvolutionContDiffOn

/-! # Damped comparison for the second attachment variance (standing entry bundle) -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977
namespace IntegratedSecondAttachmentVarianceBound

/-- Convert a bound on right quotients in log-time to a slope bound in intensity. -/
private theorem slope_bound {f t : ℝ → ℝ} {x D v : ℝ} (hv : 0 < v)
    (ht : HasDerivAt t v x)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] x, (f y - f x) / (t y - t x) ≤ D + ε)
    (r : ℝ) (hr : D * v < r) : ∃ᶠ y in 𝓝[>] x, slope f x y < r := by
  obtain ⟨q, hq, hqr⟩ := exists_between ((lt_div_iff₀ hv).2 hr)
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp ht).2
  have hlt := (hs.const_mul q).eventually (gt_mem_nhds ((lt_div_iff₀ hv).1 hqr))
  apply Eventually.frequently
  filter_upwards [hd (q - D) (sub_pos.mpr hq), hs.eventually (lt_mem_nhds hv), hlt]
    with y hy hyv hyr
  have hne : t y - t x ≠ 0 := by
    intro he
    simp [slope_def_field, he] at hyv
  rw [show D + (q - D) = q by ring] at hy
  calc
    slope f x y = (f y - f x) / (t y - t x) * slope t x y := by
      rw [slope_def_field, slope_def_field, ← mul_div_assoc, div_mul_cancel₀ _ hne]
    _ ≤ q * slope t x y := mul_le_mul_of_nonneg_right hy hyv.le
    _ < r := hyr

/-- At a contact, the damping exceeds both the forcing and the loss
from differentiating the moving bound. -/
private theorem contact_lt {A C d p l u v : ℝ} (hA : 0 < A) (hC : 2 * C < d * A)
    (hp : 0 < p) (hp' : p ≤ 2) (hl : 0 < l) (hs : l ≤ d / 44)
    (hu : -11 * l ^ 2 ≤ u) (hv : 0 < v) :
    (C * l ^ p - d * (A * l ^ p)) * v < A * (u * v * p * l ^ (p - 1)) := by
  have h1 : 11 * l * p ≤ d / 2 := by
    linarith only [hs, mul_le_mul_of_nonneg_left hp' hl.le]
  have h2 : C - d * A < A * (-11 * l * p) := by
    linarith only [hC, mul_le_mul_of_nonneg_left h1 hA.le]
  calc
    _ = (C - d * A) * (l ^ p * v) := by ring
    _ < A * (-11 * l * p) * (l ^ p * v) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    _ = A * (-11 * l ^ 2 * v * p * l ^ (p - 1)) := by
      rw [Real.rpow_sub_one hl.ne']
      field_simp
    _ ≤ _ := by gcongr

/-- Damped comparison on an intensity interval. Here v is the intensity derivative
of time, while u is the time derivative of the coupling. -/
private theorem comparison {a b A C d p : ℝ} {f t l u v : ℝ → ℝ}
    (hab : a ≤ b) (hA : 0 < A) (hC : 2 * C < d * A) (hp : 0 < p) (hp' : p ≤ 2)
    (ha : f a ≤ A * l a ^ p) (hf : ContinuousOn f (Set.Icc a b))
    (hflow : ∀ x ∈ Set.Icc a b,
      0 < l x ∧ l x ≤ d / 44 ∧ -11 * l x ^ 2 ≤ u x ∧ 0 < v x ∧
      HasDerivAt t (v x) x ∧ HasDerivAt l (u x * v x) x)
    (hdini : ∀ x ∈ Set.Ico a b, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] x,
      (f y - f x) / (t y - t x) + d * f x ≤ C * l x ^ p + ε) :
    f b ≤ A * l b ^ p := by
  let B := fun y => A * l y ^ p
  let B' := fun x => A * (u x * v x * p * l x ^ (p - 1))
  have hB : ∀ x ∈ Set.Icc a b, HasDerivAt B (B' x) x := by
    intro x hx
    obtain ⟨hl, _, _, _, _, hder⟩ := hflow x hx
    exact (hder.rpow_const (Or.inl hl.ne')).const_mul A
  refine image_le_of_liminf_slope_right_lt_deriv_boundary'
    (f' := fun x => (C * l x ^ p - d * f x) * v x) (B := B) (B' := B')
    hf ?_ ha (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hB x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    ?_ (Set.right_mem_Icc.mpr hab)
  · intro x hx
    obtain ⟨_, _, _, hv, ht, _⟩ := hflow x (Set.Ico_subset_Icc_self hx)
    apply slope_bound hv ht
    intro ε hε
    filter_upwards [hdini x hx ε hε] with y hy
    linarith only [hy]
  · intro x hx he
    obtain ⟨hl, hs, hu, hv, _, _⟩ := hflow x (Set.Ico_subset_Icc_self hx)
    rw [he]
    exact contact_lt hA hC hp hp' hl hs hu hv

/-- Squaring the entry estimate reduces the logarithmic loss to j R⁴. -/
private theorem entry_power {j R p : ℝ} (hj : 0 < j) (hj' : j ≤ 1)
    (hsmall : j * R ^ 4 ≤ 1) (hp : p ≤ 3 / 2) :
    j ^ 2 * R ^ 2 ≤ j ^ p := by
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hj hj' hp)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← Real.rpow_mul_natCast hj.le, show (3 / 2 : ℝ) * (↑(2 : ℕ)) = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast]
  calc
    _ = j ^ 3 * (j * R ^ 4) := by ring
    _ ≤ j ^ 3 := mul_le_of_le_one_right (by positivity) hsmall

private theorem entry_bound {L : ℕ} {x c₀ A Ce p : ℝ} (hL : 1 ≤ L)
    (hx : 0 ≤ x) (hc : ENNReal.ofReal x < criticalIntensity L)
    (ht : flowTime L x = entryS0 L) (he : EntryStrictVariance Ce L)
    (hc₀ : 0 < c₀) (hl : c₀ * entryJ L ≤ flowLambda L x)
    (hsmall : entryJ L * entryR L ^ 4 ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 3 / 2) (hA : 0 < A) (hCe : |Ce| ≤ A * c₀ ^ p) :
    (eta2 L x.toNNReal).toReal ≤ A * flowLambda L x ^ p := by
  have hj := entryJ_pos hL
  have hj' : entryJ L ≤ 1 := by
    rw [entryJ]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL)
  have ht' : flowTime L x.toNNReal = entryS0 L := by rwa [Real.coe_toNNReal _ hx]
  have hsum := he x.toNNReal hc (by linarith only [ht', Auxiliary269.one_le_entryS0 hL]) ht'.le
  have hη : eta2 L x.toNNReal ≤ ENNReal.ofReal (Ce * entryJ L ^ 2 * entryR L ^ 2) :=
    (le_add_right (le_add_left le_rfl)).trans hsum
  have hpos := lt_of_lt_of_le (mul_pos hc₀ hj) hl
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine hη.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = Ce * (entryJ L ^ 2 * entryR L ^ 2) := by ring
    _ ≤ A * c₀ ^ p * (entryJ L ^ 2 * entryR L ^ 2) :=
      mul_le_mul_of_nonneg_right ((le_abs_self Ce).trans hCe) (by positivity)
    _ ≤ A * c₀ ^ p * entryJ L ^ p :=
      mul_le_mul_of_nonneg_left (entry_power hj hj' hsmall hp') (by positivity)
    _ = A * (c₀ * entryJ L) ^ p := by rw [Real.mul_rpow hc₀.le hj.le, mul_assoc]
    _ ≤ _ := by gcongr

/-- The provisional bound makes the time derivative strictly negative, so the
totalized derivative in the definition is an actual derivative. -/
private theorem coupling_deriv {L : ℕ} {x δ : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L)
    (hl : 0 < flowLambda L x) (hv : 0 < flowG L x * chiReal L x)
    (hδ : δ ≤ 1e-8)
    (hpb : |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ) :
    -11 * flowLambda L x ^ 2 ≤ timeDeriv L (flowLambda L) x ∧
    HasDerivAt (flowLambda L)
      (timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x)) x := by
  have hsq := sq_pos_of_pos hl
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hpb
  have hu : timeDeriv L (flowLambda L) x < 0 := by
    have hh : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 < 0 := by
      linarith only [hhigh, hδ]
    simpa using (div_lt_iff₀ hsq).mp hh
  refine ⟨(le_div_iff₀ hsq).mp (by linarith only [hlow, hδ]), ?_⟩
  have hd : deriv (flowLambda L) x =
      timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) := by
    rw [timeDeriv_eq _ hx.le hc, derivWithin_of_mem_nhds (Ici_mem_nhds hx),
      div_mul_cancel₀ _ hv.ne']
  rw [← hd]
  exact (differentiableAt_of_deriv_ne_zero
    (hd.trans_lt (mul_neg_of_neg_of_pos hu hv)).ne).hasDerivAt

/-- Apply comparison from the first entry intensity to the requested endpoint. -/
private theorem integrate {L : ℕ} {δ M c₀ Ce T A C d p : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (hc₀ : 0 < c₀) (hδ : δ ≤ 1e-8)
    (hp : 0 < p) (hp' : p ≤ 3 / 2) (hA : 0 < A) (hC : 2 * C < d * A)
    (hCe : |Ce| ≤ A * c₀ ^ p)
    (hsmall : entryJ L * entryR L ^ 4 ≤ 1) (hcut : c₀⁻¹ * entryJ L ≤ d / 44)
    (H : EntryHistory L δ M c₀ K K' T) (he : EntryStrictVariance Ce L)
    (hw : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L b → flowTime L b ≤ T →
      0 < flowG L b ∧ ∀ a : ℝ≥0, a ≤ b → entryS0 L ≤ flowTime L a →
        flowLambda L b ≤ flowLambda L a)
    (hdini : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L b → flowTime L b ≤ T →
      let f := fun x : ℝ => (eta2 L x.toNNReal).toReal
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] (b : ℝ),
        (f y - f b) / (flowTime L y - flowTime L b) + d * f b ≤ C * flowLambda L b ^ p + ε)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T) :
    eta2 L β ≤ ENNReal.ofReal (A * flowLambda L β ^ p) := by
  obtain ⟨a, ha, hab, hat⟩ := Auxiliary269.exists_entry_time hL hβ hs
  have ha0 : 0 < a := by linarith only [ha]
  have hbc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hac := (ENNReal.ofReal_le_ofReal hab).trans_lt hbc
  have hs0 : 1 ≤ entryS0 L := Auxiliary269.one_le_entryS0 hL
  have hcoe (x : ℝ≥0) (hx : ENNReal.ofReal (x : ℝ) < criticalIntensity L) :
      (x : ℝ≥0∞) < criticalIntensity L := ENNReal.ofReal_coe_nnreal.symm.trans_lt hx
  have hentry := H.2 ⟨a, ha0.le⟩ (hcoe _ hac)
    (show entryS0 L / 2 ≤ flowTime L a by linarith only [hat, hs0]) hat.le
  have hstart := entry_bound hL ha0.le hac hat he hc₀ hentry.2.1 hsmall hp hp' hA hCe
  have hsub (x : ℝ) (hx : x ∈ Set.Icc a (β : ℝ)) :
      0 < x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      entryS0 L ≤ flowTime L x ∧ flowTime L x ≤ T := by
    have hx0 := ha0.trans_le hx.1
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hbc
    exact ⟨hx0, hxc, hat.ge.trans (Auxiliary269.flowTime_mono_real ha0.le hx.1 hxc),
      (Auxiliary269.flowTime_mono_real hx0.le hx.2 hbc).trans ht⟩
  let f := fun x : ℝ => (eta2 L x.toNNReal).toReal
  have hcont : ContinuousOn f (Set.Icc a (β : ℝ)) := by
    refine (second_attachment_variance_evolution_c1 hL hβ).continuousOn.mono ?_
    intro x hx
    exact ⟨(hsub x hx).1.le, (hsub x hx).2.1⟩
  have hfin : eta2 L β ≠ ⊤ := by
    have hsum := (H.1.2.2.2 β β.coe_nonneg hbc (by linarith only [hs, hs0]) ht).2.2.2.1
    rw [Real.toNNReal_coe] at hsum
    exact ((le_add_right (le_add_left le_rfl)).trans_lt
      (hsum.trans_lt ENNReal.ofReal_lt_top)).ne
  have hbpos := flowLambda_pos hL (ha0.trans_le hab) hbc
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)]
  conv_lhs => rw [← Real.toNNReal_coe (r := β)]
  change f β ≤ A * flowLambda L β ^ p
  refine comparison (u := timeDeriv L (flowLambda L)) (t := flowTime L)
    (v := fun x => flowG L x * chiReal L x) hab hA hC hp (by linarith only [hp'])
    hstart hcont ?_ ?_
  · intro x hx
    obtain ⟨hx0, hxc, hxs, hxt⟩ := hsub x hx
    obtain ⟨hg, hmono⟩ := hw ⟨x, hx0.le⟩ (hcoe _ hxc) hxs hxt
    have hl := flowLambda_pos hL hx0 hxc
    have hv : 0 < flowG L x * chiReal L x := mul_pos hg (chiReal_pos hxc)
    have hpb := (H.1.2.2.2 x hx0.le hxc (by linarith only [hs0, hxs]) hxt).2.2.1
    obtain ⟨hu, hd⟩ := coupling_deriv hx0 hxc hl hv hδ hpb
    have hle : flowLambda L x ≤ flowLambda L a := hmono ⟨a, ha0.le⟩ hx.1 hat.ge
    exact ⟨hl, hle.trans (hentry.2.2.1.trans hcut), hu, hv,
      Auxiliary616.hasDerivAt_flowTime hx0 hxc, hd⟩
  · intro x hx
    obtain ⟨hx0, hxc, hxs, hxt⟩ := hsub x (Set.Ico_subset_Icc_self hx)
    exact hdini ⟨x, hx0.le⟩ (hcoe _ hxc) hxs hxt

end IntegratedSecondAttachmentVarianceBound
end Auxiliary2977

/-- The entry value uses the strict H4 variance estimate on the quarter-entry interval. The Dini
premise supplies damping and forcing. The stopped window premise supplies monotonicity of the
coupling and positivity of the clock speed. -/
theorem integrated_second_attachment_variance_bound_of_inputs
    (h_second_attachment_variance_upper_dini_bound :
    ∃ d > (0 : ℝ),
    ∀ (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ),
      0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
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
          let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
          ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (β : ℝ),
            (eta b - eta β) / (flowTime L b - flowTime L β) + d * eta β ≤
              C * lam ^ (1 + ca / 2) + ε)
    (h_stopped_scale_window : ∀
    (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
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
          eta2 L β ≤ ENNReal.ofReal (C * lam ^ (1 + ca / 2)) := by
  obtain ⟨d, hd, hD⟩ := h_second_attachment_variance_upper_dini_bound
  obtain ⟨τe₀, hτ, hD2⟩ := hD δ M c₀ Ce K K' hc₀ hc₀₁ hδ Cb CopAbs rowLoss rowDecay rowWindow
    rowPower rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe h0 h1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, Nd, hdini⟩ := hD2 τe h0 h1 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨c, hc, _, _, _, _, _, _, Nw, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  let p := 1 + (((1 / 250 : ℝ) / 8) / 4) / 2
  have hp : 0 < p := by norm_num [p]
  have hp' : p ≤ 3 / 2 := by norm_num [p]
  let A := max (2 * C / d + 1) (|Ce| / c₀ ^ p)
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < 2 * C / d + 1) (le_max_left _ _)
  have hCA : 2 * C < d * A := by
    rw [mul_comm d A, ← div_lt_iff₀ hd]
    exact (lt_add_one _).trans_le (le_max_left _ _)
  have hCe : |Ce| ≤ A * c₀ ^ p := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  obtain ⟨Ns, hcut⟩ := Auxiliary269.exists_entryJ_small hc₀ (by positivity : 0 < d / 44)
  obtain ⟨Nr, hr⟩ := eventually_atTop.1
    ((Auxiliary616.tendsto_mul_entryJ_entryR_pow_four 1).eventually (gt_mem_nhds zero_lt_one))
  refine ⟨A, hA, max 1 (max Nd (max Nw (max Ns Nr))), ?_⟩
  intro L hN T hS he β hβ hs ht
  have H := hS.1
  obtain ⟨hL, hNd, hNw, hNs, hNr⟩ := by
    simpa only [max_le_iff] using hN
  have hsmall : entryJ L * entryR L ^ 4 ≤ 1 := by
    simpa only [one_mul] using (hr L hNr).le
  obtain ⟨_, hmono, hpos⟩ := hwin L hNw T H
  refine Auxiliary2977.IntegratedSecondAttachmentVarianceBound.integrate hL hc₀ hδ hp hp' hA hCA hCe
    hsmall (hcut L hNs hL) H he ?_ (hdini L hNd T hS he) β hβ hs ht
  intro b hb hbs hbt
  have hhalf : entryS0 L / 2 ≤ flowTime L b := by
    linarith only [hbs, Auxiliary269.one_le_entryS0 hL]
  obtain ⟨hb0, _, _, hg, _⟩ := hpos b hb hhalf hbt
  have hl := flowLambda_pos hL (β := (b : ℝ)) (by linarith only [hb0]) (by simpa using hb)
  refine ⟨lt_of_lt_of_le (by positivity) hg, ?_⟩
  intro a ha hat
  exact ((hmono b hb hbs hbt).2.2.1 a ha hat).2.2.2

end Z6
