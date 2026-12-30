module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Proofs.DiniSupViaTorusMaximizersAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Upper Dini inequality for the maximum over the torus

Compare each frequency with a common differentiable upper bound. Compactness makes the strict
derivative test at contact uniform.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1354

-- One point is the endpoint of the increment and the other is the point
-- supplied by the mean value theorem for its frequency.
private theorem comparison {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {x : ℝ} {A D : ℝ → Y → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (hc : ∀ y, ContinuousAt (fun z : ℝ × Y => A z.1 z.2) (x, y))
    (hd : ∀ y, ContinuousAt (fun z : ℝ × Y => D z.1 z.2) (x, y))
    (hder : ∀ᶠ t in 𝓝 x, ∀ y, HasDerivAt (fun s => A s y) (D t y) t)
    (hg : HasDerivAt g v x) (hle : ∀ y, A x y ≤ g x)
    (hlt : ∀ y, A x y = g x → D x y < v) :
    ∀ᶠ t in 𝓝[>] x, ∀ y, A t y ≤ g t := by
  have hu : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, x), ∀ y ∈ (univ : Set Y),
      A p.1 y < g p.1 ∨ D p.2 y < dslope g x p.1 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have hf : ContinuousAt (fun z : (ℝ × ℝ) × Y => z.1.1) ((x, x), y) :=
      continuousAt_fst.fst
    rcases (hle y).lt_or_eq with h | h
    · have ha : ContinuousAt (fun z : (ℝ × ℝ) × Y => A z.1.1 z.2) ((x, x), y) :=
        (hc y).comp (x := ((x, x), y)) (g := fun z : ℝ × Y => A z.1 z.2)
          (f := fun z : (ℝ × ℝ) × Y => (z.1.1, z.2)) (hf.prodMk continuousAt_snd)
      exact ((ha.eventually_lt (hg.continuousAt.comp hf)) h).mono fun _ h => Or.inl h
    · have ha : ContinuousAt (fun z : (ℝ × ℝ) × Y => D z.1.2 z.2) ((x, x), y) :=
        (hd y).comp (x := ((x, x), y)) (g := fun z : ℝ × Y => D z.1 z.2)
          (f := fun z : (ℝ × ℝ) × Y => (z.1.2, z.2)) (continuousAt_fst.snd.prodMk continuousAt_snd)
      have hs := continuousAt_dslope_same.mpr hg.differentiableAt
      have he : D x y < dslope g x x := by rw [dslope_same, hg.deriv]; exact hlt y h
      exact ((ha.eventually_lt (hs.comp hf)) he).mono fun _ h => Or.inr h
  rw [nhds_prod_eq] at hu
  obtain ⟨U, hU, V, hV, huv⟩ := mem_prod_iff.mp hu
  obtain ⟨l, r, hxr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV hder)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hU,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hxr.2)] with t hxt ht htr y
  have hI : Icc x t ⊆ Ioo l r := Icc_subset_Ioo hxr.1 htr
  have hh (s : ℝ) (hs : s ∈ Icc x t) : HasDerivAt (fun u => A u y) (D s y) s :=
    (hsub (hI hs)).2 y
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun u => A u y) (fun u => D u y)
    hxt (fun u hu => (hh u hu).continuousAt.continuousWithinAt)
    (fun u hu => hh u (Ioo_subset_Icc_self hu))
  rcases huv (show (t, s) ∈ U ×ˢ V from ⟨ht, (hsub (hI (Ioo_subset_Icc_self hs))).1⟩)
      y trivial with h | h
  · exact h.le
  · change D s y < dslope g x t at h
    have hp : 0 < t - x := sub_pos.mpr hxt
    rw [he, dslope_of_ne _ (ne_of_gt hxt), slope_def_field] at h
    linarith [(div_lt_div_iff_of_pos_right hp).mp h, hle y]

private noncomputable abbrev p : ℝ := 1 + ((1 / 250 : ℝ) / 8) / 4

-- At contact the provisional estimate forces λ ≤ 1. Its cubic cost can
-- therefore be included in the forcing term without a window estimate.
private theorem contact_bound {k C l a A D u v ε : ℝ}
    (hk : 1 ≤ k) (hl : 0 < l) (ha : 0 ≤ a) (hA : A ≤ l)
    (he : A = k * l ^ 2 + a) (hv : 0 < v)
    (hu : -11 * l ^ 2 ≤ u / v)
    (hd : D / v + A / 2 ≤ C * l ^ p) (hε : 0 < ε) :
    D < k * (2 * l * u) + ((C + 22 * k) * l ^ p + ε - a / 2) * v := by
  have hl1 : l ≤ 1 := by
    have hh : l ^ 2 ≤ k * l ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hk
    nlinarith
  have hs : l ^ 3 ≤ l ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num [p])
  have hk' : 0 ≤ k := zero_le_one.trans hk
  have hu' : -(22 * k * l ^ p) ≤ k * (2 * l * (u / v)) := by
    calc
      _ ≤ -(22 * k * l ^ 3) := neg_le_neg (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = k * (2 * l * (-11 * l ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) hk'
  apply (div_lt_div_iff_of_pos_right hv).mp
  rw [add_div, mul_div_cancel_right₀ _ hv.ne', mul_div_assoc, mul_div_assoc]
  have hka : a ≤ A := by rw [he]; exact le_add_of_nonneg_left (by positivity)
  linarith only [hd, hu', hka, hε]

private theorem sup_dini {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {A D : ℝ → Y → ℝ} {q T : ℝ → ℝ} {x u v k C : ℝ}
    (hk : 1 ≤ k) (hC : 0 < C) (hl : 0 < q x)
    (hq : HasDerivAt q u x) (hT : HasDerivAt T v x) (hv : 0 < v)
    (hu : -11 * q x ^ 2 ≤ u / v)
    (hinc : ∀ᶠ t in 𝓝[>] x, T x < T t)
    (hc : ∀ y, ContinuousAt (fun z : ℝ × Y => A z.1 z.2) (x, y))
    (hd : ∀ y, ContinuousAt (fun z : ℝ × Y => D z.1 z.2) (x, y))
    (hder : ∀ᶠ t in 𝓝 x, ∀ y, HasDerivAt (fun s => A s y) (D t y) t)
    (hA : ∀ y, A x y ≤ q x)
    (hact : ∀ y, k * q x ^ 2 ≤ A x y → D x y / v + A x y / 2 ≤ C * q x ^ p) :
    let a (t : ℝ) := ⨆ y, max (A t y - k * q t ^ 2) 0
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] x,
      (a t - a x) / (T t - T x) + 1 / 2 * a x ≤ (C + 22 * k) * q x ^ p + ε := by
  intro a ε hε
  have hk' := zero_le_one.trans hk
  have hb : BddAbove (range (fun y => max (A x y - k * q x ^ 2) 0)) := by
    refine ⟨q x, forall_mem_range.mpr fun y => max_le ?_ hl.le⟩
    exact (sub_le_self _ (mul_nonneg hk' (sq_nonneg _))).trans (hA y)
  have ha : 0 ≤ a x := (le_max_right _ _).trans (le_ciSup hb (Classical.arbitrary Y))
  let r := (C + 22 * k) * q x ^ p + ε - a x / 2
  let B := fun t => a x + r * (T t - T x)
  have hB : HasDerivAt B (r * v) x :=
    ((hT.sub_const (T x)).const_mul r).const_add (a x)
  have hB0 : B x = a x := by simp [B]
  have hnn : ∀ᶠ t in 𝓝[>] x, 0 ≤ B t := by
    rcases ha.eq_or_lt with h | h
    · have hr : 0 ≤ r := by unfold r; rw [← h, zero_div, sub_zero]; positivity
      filter_upwards [hinc] with t ht using add_nonneg ha (mul_nonneg hr (sub_nonneg.mpr ht.le))
    · have hh : 0 < B x := hB0.symm ▸ h
      exact eventually_nhdsWithin_of_eventually_nhds
        ((hB.continuousAt.eventually (lt_mem_nhds hh)).mono fun _ he => le_of_lt he)
  let g := fun t => k * q t ^ 2 + B t
  have hg : HasDerivAt g (k * (2 * q x * u) + r * v) x := by
    simpa only [g, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      (((hq.pow 2).const_mul k).add hB)
  have hle (y : Y) : A x y ≤ g x := by
    unfold g
    rw [hB0, add_comm]
    exact sub_le_iff_le_add.mp ((le_max_left _ _).trans (le_ciSup hb y))
  have hlt (y : Y) (he : A x y = g x) : D x y < k * (2 * q x * u) + r * v := by
    unfold g at he
    rw [hB0] at he
    exact contact_bound hk hl ha (hA y) he hv hu
      (hact y (he.symm ▸ le_add_of_nonneg_right ha)) hε
  filter_upwards [comparison hc hd hder hg hle hlt, hnn, hinc] with t ht hn hi
  have he : a t ≤ B t := by
    refine ciSup_le fun y => max_le ?_ hn
    exact sub_le_iff_le_add.mpr ((ht y).trans (add_comm _ _).le)
  have he' : (a t - a x) / (T t - T x) ≤ r :=
    (div_le_iff₀ (sub_pos.mpr hi)).mpr (sub_le_iff_le_add'.mpr he)
  unfold r at he'
  linarith only [he']

private theorem lambda_deriv {L : ℕ} {x δ v : ℝ} (hx : 0 < x)
    (ht : HasDerivAt (flowTime L) v x) (hl : 0 < flowLambda L x)
    (hδ : δ ≤ 1e-5)
    (h : |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ) :
    ∃ u, HasDerivAt (flowLambda L) u x ∧ -11 * flowLambda L x ^ 2 ≤ u / v := by
  unfold timeDeriv at h
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx), derivWithin_of_mem_nhds (Ici_mem_nhds hx),
    ht.deriv] at h
  have hn : deriv (flowLambda L) x ≠ 0 := by
    intro he
    rw [he, zero_div, zero_div] at h
    linarith [(le_abs_self ((0 : ℝ) + 21 / 2)).trans h]
  refine ⟨_, (differentiableAt_of_deriv_ne_zero hn).hasDerivAt, ?_⟩
  have he : -11 ≤ deriv (flowLambda L) x / v / flowLambda L x ^ 2 := by
    linarith [(abs_le.mp h).1]
  exact (le_div_iff₀ (sq_pos_of_pos hl)).mp he

private theorem stopped {L : ℕ} (hL : 1 ≤ L) {δ M T : ℝ}
    (H : ProvisionalBounds L δ M (entryS0 L / 2) T)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T)
    {k C : ℝ} (hk : 1 ≤ k) (hC : 0 < C)
    (hin : ∀ θ, phi L β θ < flowLambda L β ^ 2 →
      markVariance L β θ ≤ ENNReal.ofReal (k / 2 * flowLambda L β ^ 2))
    (hact : ∀ θ, flowLambda L β ^ 2 ≤ phi L β θ →
      timeDeriv L (fun t => (markVariance L t.toNNReal θ).toReal) β +
        (markVariance L (β : ℝ).toNNReal θ).toReal / 2 ≤ C * flowLambda L β ^ p) :
    let a (t : ℝ) := ⨆ θ : UnitAddTorus (Fin 6),
      max ((markVariance L t.toNNReal θ).toReal - k * flowLambda L t ^ 2) 0
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (β : ℝ),
      (a t - a β) / (flowTime L t - flowTime L β) + 1 / 2 * a β ≤
        (C + 22 * k) * flowLambda L β ^ p + ε := by
  have he : 0 < entryS0 L := sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL))
  have hx : 0 < (β : ℝ) := by
    apply lt_of_le_of_ne β.coe_nonneg
    intro h
    rw [← h, Auxiliary774.flowTime_zero] at hs
    exact he.not_ge hs
  have hsc : ENNReal.ofReal β < criticalIntensity L := by simpa using hβ
  have hl := flowLambda_pos hL hx hsc
  have htime := Auxiliary616.hasDerivAt_flowTime hx hsc
  have hv := mul_pos (Auxiliary774.flowG_pos' hL hx.le hsc) (chiReal_pos hsc)
  have hp := H.2.2.2 _ hx.le hsc ((half_le_self he.le).trans hs) ht
  obtain ⟨u, hq, hu⟩ := lambda_deriv hx htime hl H.2.1 hp.2.2.1
  obtain ⟨D, hc, hd, hder⟩ := mark_interior hL hβ hx
  refine sup_dini hk hC hl hq htime hv hu ?_ hc hd hder ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hsc))] with t hxt hsub
    exact Auxiliary774.flowTime_lt_of_lt hL hx.le hxt hsub
  · intro θ
    exact ENNReal.toReal_le_of_le_ofReal hl.le
      ((le_iSup _ θ).trans (le_add_self.trans hp.2.2.2.1))
  · intro θ hA
    have hφ : flowLambda L β ^ 2 ≤ phi L β θ := by
      by_contra! hlt
      rw [Real.toNNReal_coe] at hA
      have hk' := zero_lt_one.trans_le hk
      have hlow := ENNReal.toReal_le_of_le_ofReal
        (show 0 ≤ k / 2 * flowLambda L β ^ 2 by positivity) (hin θ hlt)
      exact (mul_lt_mul_of_pos_right (half_lt_self hk') (sq_pos_of_pos hl)).not_ge
        (hA.trans hlow)
    have h := hact θ hφ
    unfold timeDeriv at h
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx), (hder.self_of_nhds θ).deriv,
      derivWithin_of_mem_nhds (Ici_mem_nhds hx), htime.deriv] at h
    exact h

end Auxiliary1354
open Auxiliary1354

/-- Compact subcritical time intervals are represented by their intensity intervals. As in ana:Dini-a,
K₀ is twice a sufficient inactive bound and the right upper Dini bound is expressed by eventual
difference-quotient inequalities in flow-time units. -/
theorem dini_sup_via_torus_maximizers_of_inputs_v2
    (h_active_fourier_variance_damped_inequality :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder
            rowTailOrder rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst
            rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
            ∀ θ : UnitAddTorus (Fin 6), lam ^ 2 ≤ phi L β θ →
              let N := markResidual L β θ
              let prodK := fun A => conj (N A) * contactOperator L β N A
              let Q := volumeBiasedComplex L β (fun _ A => prodK A)
              let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
              let damping := 3 + 2 * gRate L β - 2 * (markRayleigh L β θ).re
              Integrable (fun ω =>
                let A := cluster ω 0
                (((A.encard : ℝ≥0∞).toReal : ℂ) * prodK A)) (percolationMeasure L β) ∧
              9 / 10 ≤ damping ∧
              3 * ‖Q‖ ≤ Avar β / 8 + C * lam ^ (1 + (1 / 40 : ℝ)) ∧
              timeDeriv L Avar β + Avar β / 2 ≤ C * lam ^ (1 + ca))
    (h_final_fourier_envelopes_and_contraction :
      ∀ (ς R : ℝ) (_hς : 0 < ς) (_hR : 0 < R) (τ C₀ : ℝ) (_hτ : 0 < τ) (_hC₀ : 0 < C₀)
        (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
        (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder
            rowTailOrder rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst
            rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let d := flowLambda L β
          ∀ θ : UnitAddTorus (Fin 6),
          let w := torusFreqNorm θ * corrLength L β
          let q := (markedKernelHat L β θ).re
          let φ := phi L β θ
          (q ≤ C * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς))) ∧
          (φ ≤ C * ((1 + min w (d ^ (-(1/4) : ℝ))) ^ (-2 + ς) + d ^ 2)) ∧
          (w ≤ R * d ^ (-(9/40) : ℝ) →
            q ≤ C * (1 + w) ^ (-4 + ς) ∧ φ ≤ C * (1 + w) ^ (-2 + ς)) ∧
          (d ^ 2 ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ 1 + δ) ∧
          (phi L β θ < d ^ 2 → markVariance L β θ ≤ ENNReal.ofReal (C * d ^ 2)) ∧
          ∀ N : Set (Fin 6 → ℤ) → ℂ,
            IsCovariant θ N →
            eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N p.1) ⊤
              (rootedLaw L β) ≤ ENNReal.ofReal (C₀ / flowG L β) →
            clusterInner L β (fourierMark θ) N = 0 →
            let A := volumeBiased L β (fun B => (‖N B‖₊ : ℝ≥0∞) ^ 2)
            A ≤ ENNReal.ofReal d →
            volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2) ≤
              ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ))) :
    ∃ d > (0 : ℝ),
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
      0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let A (b : ℝ) (θ : UnitAddTorus (Fin 6)) := (markVariance L b.toNNReal θ).toReal
        (∀ βlo βhi : ℝ≥0, (βhi : ℝ≥0∞) < criticalIntensity L →
          ∀ β ∈ Set.Icc βlo βhi,
            (∀ θ, markVariance L β θ < ⊤ ∧
              DifferentiableWithinAt ℝ (fun b => A b θ) (Set.Ici 0) (β : ℝ)) ∧
            Continuous (A β) ∧
            Continuous (fun θ => timeDeriv L (fun b => A b θ) β)) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let a (b : ℝ) :=
            ⨆ θ : UnitAddTorus (Fin 6), max (A b θ - K₀ * flowLambda L b ^ 2) 0
          (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
            markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (β : ℝ),
            (a b - a β) / (flowTime L b - flowTime L β) + d * a β ≤
              C * lam ^ (1 + ca) + ε := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro δ M c₀ K K' hc₀ hc₀₁ hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₁, hτ₁, hN⟩ :=
    h_active_fourier_variance_damped_inequality Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, hN'⟩ := h_final_fourier_envelopes_and_contraction
    1 1 zero_lt_one zero_lt_one 1 1 zero_lt_one zero_lt_one Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, N, hN1⟩ := hN τe hτe (hτe'.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, N', hN'1⟩ := hN' τe hτe (hτe'.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  let k := 2 * B + 1
  have hk : 1 ≤ k := by unfold k; linarith
  have hk' := zero_lt_one.trans_le hk
  refine ⟨k, hk', C + 22 * k, by positivity, max 1 (max N N'), ?_⟩
  intro L hL T H A
  obtain ⟨hL1, hL'⟩ := max_le_iff.mp hL
  obtain ⟨hn, hn'⟩ := max_le_iff.mp hL'
  refine ⟨regularity hL1, ?_⟩
  intro β hβ hs ht lam ca a
  -- The envelope supplies the inactive estimate, with spare room in k.
  have hin (θ : UnitAddTorus (Fin 6)) (hθ : phi L β θ < lam ^ 2) :
      markVariance L β θ ≤ ENNReal.ofReal (k / 2 * lam ^ 2) := by
    refine ((hN'1 L hn' T H β hβ hs ht θ).2.2.2.2.1 hθ).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by unfold k; linarith only) (sq_nonneg _)
  refine ⟨hin, stopped hL1 H.1.1 hβ hs ht hk hC hin ?_⟩
  -- The active estimate is required only where the comparison touches.
  exact fun θ hθ => (hN1 L hn T H β hβ hs ht θ hθ).2.2.2

end Z6
end
