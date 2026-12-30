module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Proofs.EntryPivotalPointwiseInequalities
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.AlternatingClusterKernel
import Z6.Model.Monotonicity
import Z6.External.BK

/-!
# The pivotal tree bound off a deleted set

Use Russo in finite boxes off the deleted set. A closed pivotal bond gives two disjoint
connections even after restoring the deleted bonds. BK bounds the two orientations by products of
full-space two-point functions. The mean value theorem transfers this estimate to right difference
quotients, which pass to the infinite-volume limit using only convergence of the connection
probabilities.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1211

open Auxiliary817 Auxiliary527

private abbrev Config := Bond → Bool

-- Use the two distinct ordered pairs in each bond fiber exactly once.
private theorem sum_majorant_le (L : ℕ) (γ : ℝ≥0) (z : Site) :
    (∑' e, Mfun L γ z e) ≤ derivativeBound L γ z := by
  classical
  let F (p : Site × Site) := connectionProduct L γ z p.1 p.2
  let q (p : Site × Site) := s(p.1, p.2)
  let G (e : Sym2 Site) := ∑' p : q ⁻¹' {e}, F p
  calc
    _ ≤ ∑' e : Bond, G e.val := by
      apply tsum_le_tsum
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        let p : q ⁻¹' {s(a, b)} := ⟨(a, b), rfl⟩
        let r : q ⁻¹' {s(a, b)} := ⟨(b, a), Sym2.eq_swap⟩
        have hne : p ≠ r := fun h => he (Sym2.mk_isDiag_iff.mpr
          (congrArg (fun w => w.val.1) h))
        have h := sum_le_tsum (f := fun t : q ⁻¹' {s(a, b)} => F t.val) {p, r}
        rw [Finset.sum_pair hne] at h
        refine le_trans (le_of_eq ?_) h
        change _ = connectionProduct L γ z a b + connectionProduct L γ z b a
        rw [Mfun_mk]
        have hr : interaction L (a - b) = interaction L (b - a) := by
          rw [← neg_sub b a, Bridge.interaction_neg]
        unfold connectionProduct Auxiliary2965.rate
        rw [hr, mul_add]
    _ ≤ ∑' e, G e := tsum_comp_le_tsum_of_injective Subtype.val_injective G
    _ = ∑' p, F p := tsum_fiberwise F q
    _ = _ := by rw [tsum_prod']; rfl

private theorem bound_eq (L : ℕ) (b : ℝ) (z : Site) :
    derivativeBound L b.toNNReal z = ((jE L ⋆ᵣ₊ tauE L b) ⋆ᵣ₊ tauE L b) z := by
  unfold derivativeBound
  rw [tsum_comm, conv_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [conv_eq_tsum', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  change jE L (x - a) * (tauE L b a * tauE L b (z - x)) = _
  rw [mul_assoc]

private def event (U : Finset Site) (z : Site) (n : ℕ) : Set Config :=
  {ω | 0 ∉ U ∧ z ∈ cluster (tr n (closeAt U ω)) 0}

private abbrev piv (U : Finset Site) (z : Site) (n : ℕ) (e : Bond) :=
  PivotalEvent (event U z n) e ∩ {ω | ω e = false}

private theorem piv_sub (U : Finset Site) (z : Site) (n : ℕ)
    (a b : Site) (hab : ¬ (s(a, b)).IsDiag) :
    piv U z n ⟨s(a, b), hab⟩ ⊆ D z a b ∪ D z b a := by
  classical
  let e : Bond := ⟨s(a, b), hab⟩
  rintro ω ⟨⟨⟨hroot, h1⟩, h0⟩, he⟩
  change ω e = false at he
  change z ∈ cluster (tr n (closeAt U (Function.update ω e true))) 0 at h1
  have h2 : z ∉ cluster (tr n (closeAt U (Function.update ω e false))) 0 :=
    fun hz => h0 ⟨hroot, hz⟩
  by_cases h : ∃ x ∈ U, x ∈ e.val
  · have hh : closeAt U (Function.update ω e true) = closeAt U (Function.update ω e false) := by
      funext f
      by_cases hf : f = e
      · subst f; simp [closeAt, h]
      · simp [closeAt, Function.update_of_ne hf]
    exact (h2 (hh ▸ h1)).elim
  have upd (c : Bool) :
      closeAt U (Function.update ω e c) = Function.update (closeAt U ω) e c := by
    funext f
    by_cases hf : f = e
    · subst f; simp [closeAt, h]
    · simp [closeAt, Function.update_of_ne hf]
  rw [upd] at h1 h2
  have hp : closeAt U ω ∈ Pn n z e := ⟨⟨h1, h2⟩, by
    change closeAt U ω e = false
    simp [closeAt, he]⟩
  exact (pn_sub_D n z a b hab hp).imp (D_mono (Auxiliary13.closeAt_le U ω)) (D_mono (Auxiliary13.closeAt_le U ω))

private noncomputable def prob (L : ℕ) (U : Finset Site) (z : Site) (n : ℕ) (b : ℝ) : ℝ :=
  (percolationMeasure L b.toNNReal).real (event U z n)

private noncomputable def rateSum (L : ℕ) (U : Finset Site) (z : Site) (n : ℕ) (b : ℝ) : ℝ :=
  ∑ e ∈ (inBox_finite n).toFinset,
    bondRate L e * (percolationMeasure L b.toNNReal).real (piv U z n e)

private theorem russo (L : ℕ) (U : Finset Site) (z : Site) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    HasDerivWithinAt (prob L U z n) (rateSum L U z n b) (Ici 0) b := by
  classical
  apply percolationMeasure_russo L (inBox_finite n).toFinset hb (A := event U z n)
  · rintro ω η h ⟨hr, hz⟩
    have hc : closeAt U ω ≤ closeAt U η := by
      intro e
      simp only [closeAt]
      split_ifs
      · exact le_rfl
      · exact h e
    exact ⟨hr, cluster_mono (tr_mono n hc) 0 hz⟩
  · intro ω η h
    have ht : tr n (closeAt U ω) = tr n (closeAt U η) := by
      funext e
      by_cases he : InBox n e
      · simp only [tr, he, ite_true, closeAt, h e ((inBox_finite n).mem_toFinset.2 he)]
      · simp [tr, he]
    simp only [event, Set.mem_ofPred_eq, ht]

private theorem tendsto_prob (L : ℕ) (U : Finset Site) (z : Site) (b : ℝ) :
    Tendsto (fun n => prob L U z n b) atTop (𝓝 (twoPointOff L b.toNNReal U 0 z).toReal) := by
  have hm : Monotone (event U z) := by
    intro m n h ω hω
    exact ⟨hω.1, cluster_mono (tr_mono_nat h (closeAt U ω)) 0 hω.2⟩
  have hu : (⋃ n, event U z n) = {ω | z ∈ clusterOff U ω 0} := by
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hr, hz⟩
      exact ⟨hr, cluster_mono (tr_le n (closeAt U ω)) 0 hz⟩
    · rintro ⟨hr, hz⟩
      obtain ⟨n, hn⟩ := exists_tr_of_mem hz
      exact ⟨n, hr, hn⟩
  have ht := tendsto_measure_iUnion_atTop (μ := percolationMeasure L b.toNNReal) hm
  rw [hu] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

private noncomputable def upper (L : ℕ) (z : Site) (b : ℝ) : ℝ :=
  let τ := fun w => (twoPoint L b.toNNReal w).toReal
  (interaction L ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z

private theorem upper_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L)
    (z : Site) : upper L z b = (derivativeBound L b.toNNReal z).toReal := by
  have hτ := tsum_tauE_ne_top hb
  have ht : (fun w => ((tauE L b ⋆ᵣ₊ tauE L b) w).toReal) =
      ((fun w => (tauE L b w).toReal) ⋆ᵣ₊ (fun w => (tauE L b w).toReal)) :=
    funext (conv_toReal (tauE_ne_top L b) (tauE_ne_top L b))
  rw [bound_eq, Auxiliary527.conv_assoc, conv_toReal (ne_top_of_tsum (tsum_jE_ne_top L))
    (conv_ne_top hτ hτ), toReal_jE, ht]
  rfl

private theorem rateSum_le {L : ℕ} {b c : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L)
    (hcb : c ≤ b) (U : Finset Site) (z : Site) (n : ℕ) :
    rateSum L U z n c ≤ upper L z b := by
  have hf : derivativeBound L b.toNNReal z ≠ ⊤ := by
    rw [bound_eq]
    have hτ := tsum_tauE_ne_top hb
    exact conv_ne_top (tsum_conv_ne_top (tsum_jE_ne_top L) hτ) hτ z
  rw [upper_eq hb]
  calc
    _ ≤ ∑ e ∈ (inBox_finite n).toFinset, (Mfun L b.toNNReal z e).toReal :=
      Finset.sum_le_sum fun e _ => term_le L (Real.toNNReal_le_toNNReal hcb)
        z (piv U z n) (piv_sub U z n) e
    _ ≤ _ := by
      rw [← ENNReal.toReal_sum (fun e _ => Mfun_ne_top L b.toNNReal z e)]
      exact ENNReal.toReal_mono hf ((sum_le_tsum _).trans (sum_majorant_le L b.toNNReal z))

private theorem off_slope_le {L : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (U : Finset Site) (z : Site) :
    slope (fun t : ℝ => (twoPointOff L t.toNNReal U 0 z).toReal) a b ≤ upper L z b := by
  rw [slope_def_field]
  refine le_of_tendsto (((tendsto_prob L U z b).sub (tendsto_prob L U z a)).div_const (b - a))
    (Eventually.of_forall fun n => ?_)
  have hc : ContinuousOn (prob L U z n) (Icc a b) := by
    intro t ht
    exact (russo L U z n (ha.trans ht.1)).continuousWithinAt.mono (fun _ hx => ha.trans hx.1)
  have hd (t) (ht : t ∈ Ioo a b) : HasDerivAt (prob L U z n) (rateSum L U z n t) t :=
    (russo L U z n (ha.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt ht.1))
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope _ _ hab hc hd
  exact he ▸ rateSum_le hb hc'.2.le U z n

private theorem off_deriv_le {L : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (ha' : ENNReal.ofReal a < criticalIntensity L) (U : Finset Site) (u v : Site)
    (hc : ContinuousWithinAt (upper L (v - u)) (Ici 0) a) :
    derivWithin (fun t : ℝ => (twoPointOff L t.toNNReal U u v).toReal) (Ici 0) a ≤
      upper L (v - u) a := by
  let V := U.map (Equiv.addRight (-u)).toEmbedding
  have shift (t : ℝ) : twoPointOff L t.toNNReal U u v = twoPointOff L t.toNNReal V 0 (v - u) := by
    simpa only [V, sub_eq_add_neg, add_neg_cancel] using (Auxiliary77.off_shift L t.toNNReal U u v (-u)).symm
  simp_rw [shift]
  let f := fun t : ℝ => (twoPointOff L t.toNNReal V 0 (v - u)).toReal
  by_cases hd : DifferentiableWithinAt ℝ f (Ici 0) a
  · have hsub : Ioi a ⊆ Ici (0 : ℝ) := fun _ hx => ha.trans (le_of_lt hx)
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hd.hasDerivWithinAt.mono hsub)
    refine le_of_tendsto_of_tendsto hs (hc.mono hsub) ?_
    obtain ⟨d, had, hd'⟩ := exists_gt_crit ha'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds had)] with b hb hbd
    exact off_slope_le ha hb ((ENNReal.ofReal_le_ofReal (le_of_lt hbd)).trans_lt hd') V (v - u)
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd, upper_eq ha']
    exact ENNReal.toReal_nonneg

private theorem normalized_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (z : Site) :
    HasSum (fun x => (∑' y, interaction L y * normalizedTwoPoint L β (x - y)) *
      normalizedTwoPoint L β (z - x)) (upper L z β / chiReal L β ^ 2) := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have ht := tsum_tauE_ne_top hb
  have hj := tsum_jE_ne_top L
  have hs := (summable_conv_term (tsum_conv_ne_top hj ht) ht z).hasSum
  rw [← conv_toReal_tsum (conv_ne_top hj ht) (tauE_ne_top L β),
    ← bound_eq, ← upper_eq hb] at hs
  refine (hs.div_const (chiReal L β ^ 2)).congr_fun fun x => ?_
  have hinner : ((jE L ⋆ᵣ₊ tauE L β) x).toReal =
      ∑' y, interaction L y * (twoPoint L β (x - y)).toReal := by
    rw [conv_toReal (ne_top_of_tsum hj) (tauE_ne_top L β), toReal_jE, conv_eq_tsum]
    simp only [tauE, Real.toNNReal_coe]
  rw [hinner]
  simp only [tauE, Real.toNNReal_coe, normalizedTwoPoint, ← mul_div_assoc, tsum_div_const]
  ring

end Auxiliary1211

open Auxiliary1211

set_option linter.unusedVariables false in
theorem sigmaOff_le_interaction_mu_convolution_of_inputs
    (h_entry_pivotal_pointwise_inequalities : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let J := interaction L
    let χ := chiReal L β
    let G := flowG L β
    let atom : (Fin 6 → ℤ) → ℝ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ) : ℕ → (Fin 6 → ℤ) → ℝ
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    let τ (b : ℝ) z := (twoPoint L b.toNNReal z).toReal
    let μ := normalizedTwoPoint L β
    0 < G ∧
    DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
    (∀ n : ℕ, Summable (convPow J n) ∧ Summable (convPow (τ β) n)) ∧
    (∀ z, let f := fun b => τ b z
      let fμ := fun b : ℝ => normalizedTwoPoint L b.toNNReal z
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ fμ (Set.Ici 0) β ∧
      Summable (fun w => τ β w * τ β (z - w)) ∧
      Summable (fun w => μ w * μ (z - w)) ∧
      Summable (fun w => J w * (τ β ⋆ᵣ₊ τ β) (z - w)) ∧
      Summable (fun w => J w * (μ ⋆ᵣ₊ μ) (z - w)) ∧
      derivWithin f (Set.Ici 0) β ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z ∧
      sigmaLaw L β z ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z ∧
      timeDeriv L fμ β ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z - μ z) ∧
    (∀ a r : ℕ, 1 ≤ r → ∀ z,
      let f := fun b => (convPow J a ⋆ᵣ₊ convPow (τ b) r) z
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
      Summable (fun w => convPow J (a + 1) w * convPow (τ β) (r + 1) (z - w)) ∧
      derivWithin f (Set.Ici 0) β / (G * χ ^ 2) ≤
        ((r : ℝ) / G) * (χ ^ 2)⁻¹ * (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (r + 1)) z))
    (h_twoPoint_deriv_pivotal : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Fin 6 → ℤ),
    Summable (fun e : Bond => bondRate L e *
      (percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) ∧
    HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
      (∑' e : Bond, bondRate L e *
        (percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)
      (Set.Ici 0) β)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) :
    Summable (fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)) ∧
    sigmaOff L β U u v ≤ (flowG L β)⁻¹ *
      (∑' x : (Fin 6 → ℤ), (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)) := by
  -- Finite Russo and BK give the bound without a full-space derivative
  -- identity or conditioning on the deleted cluster.
  clear h_twoPoint_deriv_pivotal h_cluster_conditioning_indep
  have he := h_entry_pivotal_pointwise_inequalities L hL β hβ
  have hg : 0 < flowG L β := he.1
  have hc : ContinuousWithinAt (upper L (v - u)) (Ici 0) β :=
    (he.2.2.2.2.2 1 2 (by decide) (v - u)).1.continuousWithinAt
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hd := off_deriv_le β.coe_nonneg hb U u v hc
  have hs := normalized_sum hβ (v - u)
  refine ⟨hs.summable, ?_⟩
  rw [sigmaOff, hs.tsum_eq]
  refine (div_le_div_of_nonneg_right hd (mul_nonneg hg.le (sq_nonneg (chiReal L β)))).trans ?_
  rw [div_mul_eq_div_div, div_eq_inv_mul (upper L (v - u) β) (flowG L β), mul_div_assoc]

end Z6
