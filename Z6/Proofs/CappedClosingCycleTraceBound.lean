module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Foundations.Brackets

/-!
# Capped closing-cycle trace evaluation

Sum the two vertex labels at position zero and apply the dominated even mark estimate to the
capped weight divided by the cap parameter.
-/

public section

open Classical MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2986.CappedClosingCycleTraceBound

open Auxiliary574 (Site Shape)

private theorem psi_integral {m : ℕ} (hm : 2700 ≤ 2 * m) :
    Integrable (fun z => profilePsi z ^ (2 * m - 1)) omegaMeasure ∧
    (∫ z, profilePsi z ^ (2 * m - 1) ∂omegaMeasure) = cycleConst (2 * m - 3) := by
  obtain ⟨hi, he⟩ := Auxiliary861.psi_pow_integral (n := 2 * m - 1) (by omega)
  refine ⟨hi, he.trans ?_⟩
  unfold cycleConst
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_sub (by omega : 3 ≤ 2 * m)]
  norm_num
  ring

private theorem scaled_finite {L : ℕ} {β : ℝ≥0}
    (F G : Shape → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤) (he : ∀ A, F A = c * G A)
    (hg : (∫⁻ ω, finLift (fun A => G A * (A.card : ℝ≥0∞) ^ 1)
      (cluster ω 0) ∂percolationMeasure L β) < ⊤) :
    volumeBiased L β (finLift F) < ⊤ := by
  refine ENNReal.div_lt_top ?_ (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hg.ne) ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun ω => ?_
  by_cases h : (cluster ω 0).Finite
  · rw [← h.coe_toFinset, finLift_coe, finLift_coe, he, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, pow_one]
    exact le_of_eq (by ac_rfl)
  · simp [finLift, h]

private theorem vol_finite {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (p : ℕ) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (normalizedVolume L β A ^ p)) < ⊤ := by
  refine scaled_finite _ _ (ENNReal.ofReal ((zetaReal L β)⁻¹ ^ p)) ENNReal.ofReal_ne_top
    ?_ (Auxiliary574.card_moments hb p 1)
  intro A
  rw [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, div_eq_mul_inv, mul_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]

private theorem spatial_finite {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal
      (normalizedVolume L β A ^ 2 * shapeSpread L β A)) < ⊤ := by
  refine scaled_finite _ Auxiliary574.spread (ENNReal.ofReal ((zetaReal L β ^ 2 * xiSqReal L β)⁻¹))
    ENNReal.ofReal_ne_top ?_ (Auxiliary574.spread_moments hb 1)
  intro A
  have hx := xiSqReal_nonneg L β
  rw [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, shapeSpread, Auxiliary574.spread, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  by_cases ha : A.card = 0
  · simp [Finset.card_eq_zero.mp ha]
  have ha' : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha
  rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  field_simp

private theorem shift (L : ℕ) (β : ℝ≥0) (A : Shape) (t : Site) :
    normalizedVolume L β (t +ᵥ A : Finset Site) = normalizedVolume L β A ∧
    shapeSpread L β (t +ᵥ A) = shapeSpread L β A := by
  simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, shapeSpread,
    Finset.card_vadd_finset, true_and]
  rw [Finset.vadd_finset_def, Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
  simp [vadd_eq_add]

-- The nonempty shapes in the trace carry the volume-biased law.
private theorem prob_eval {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Shape → ℝ≥0∞) :
    (∑' A : {A : Shape // A.Nonempty}, ((A.val.card : ℝ≥0∞) *
      percolationMeasure L β {ω | cluster ω 0 = (A.val : Set Site)}) /
        susceptibility L β * f A.val) = volumeBiased L β (finLift f) := by
  erw [tsum_subtype {A : Shape | A.Nonempty} (fun A => ((A.card : ℝ≥0∞) *
    percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)}) / susceptibility L β * f A)]
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum hb (fun A => (A.encard : ℝ≥0∞) * finLift f A),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  by_cases ha : A.Nonempty
  · simp [ha, finLift_coe, Set.encard_coe_eq_coe_finsetCard, div_eq_mul_inv]; ac_rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

-- Count the independent vertex labels before integrating over configurations.
private theorem labels {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Shape) :
    (∑' v : (i : Fin n) → Fin (a i) → Site,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) =
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i := by
  rw [Auxiliary170.prod_tsum_weights (fun i (v : Fin (a i) → Site) =>
    ∏ s, if v s ∈ A i then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Auxiliary170.prod_tsum_weights (fun (_ : Fin (a i)) (x : Site) =>
    if x ∈ A i then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_sum (s := A i) (fun x hx => ite_eq_right hx)]
  simp

private theorem labelled_root (L : ℕ) (g : ContactGraph) (r : Fin g.n)
    (A : Fin g.n → Shape) (η : Fin g.n → Bond → Bool) (u v : Shape → ℝ≥0∞) (c : ℝ≥0∞)
    (he : ((A r).card : ℝ≥0∞) ^ 2 * u (A r) = c * v (A r)) :
    labelledWeight L g (markVector [r, r]) (fun _ B _ _ => u (B r)) η A =
    c * labelledWeight L g (fun _ => 0) (fun _ B _ _ => v (B r)) η A := by
  have hp : (∏ i, ((A i).card : ℝ≥0∞) ^ markVector [r, r] i) =
      ((A r).card : ℝ≥0∞) ^ 2 := by
    rw [Finset.prod_eq_single r]
    · simp [markVector]
    · intro j _ hj
      rw [markVector, List.count_eq_zero.mpr (by simp [hj]), pow_zero]
    · simp
  unfold labelledWeight
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, labels, hp, pow_zero,
    Finset.prod_const_one, mul_assoc, he]
  ac_rfl

private theorem label_scale {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {Λ : ℝ} (hΛ : 0 < Λ) (A : Shape) (ha : 0 ∈ A) (x : ℝ) :
    (A.card : ℝ≥0∞) ^ 2 * ENNReal.ofReal (x / normalizedVolume L β A ^ 2) =
    ENNReal.ofReal (Λ * zetaReal L β ^ 2) * ENNReal.ofReal (x / Λ) := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, ha⟩
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hc.le,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  congr 1
  field_simp

private theorem exposure_scale {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (r : Fin g.n) {Λ : ℝ} (hΛ : 0 < Λ) (cap : Shape → ℝ) :
    exposureIe L β g r (markVector [r, r]) (fun _ A _ _ =>
      ENNReal.ofReal (cap (A r) / normalizedVolume L β (A r) ^ 2)) =
    Λ * (exposureSum L β g r
      (fun ω A => ∀ i, if g.odd i then (A i : Set Site) ∈
        clustersOff (g.evenNeighbourUnion A i) (ω (some i))
        else (A i : Set Site) ∈ clusters (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
        else ω (some i)) (fun _ => 0) (fun _ A _ _ => ENNReal.ofReal (cap (A r) / Λ)) /
      ENNReal.ofReal (exposureUnit L β g (fun _ => 0))).toReal := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hd : 0 ≤ exposureUnit L β g (fun _ => 0) := by
    have hG : 0 ≤ flowG L β := flowG_nonneg (by simpa using hb)
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
    have hl : 0 ≤ flowLambda L β := by
      have := flowS_nonneg L β
      unfold flowLambda continuumC4
      positivity
    unfold exposureUnit cycleUnitU cycleUnitT
    split <;> positivity
  let η := fun (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Shape) i =>
    if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i)) else ω (some i)
  let law := fun (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Shape) =>
    ∀ i, if g.odd i then (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))
         else (A i : Set Site) ∈ clusters (ω (some i))
  let raw := exposureSum L β g r law η (fun _ => 0)
    (fun _ A _ _ => ENNReal.ofReal (cap (A r) / Λ))
  suffices he : exposureSum L β g r
      (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true →
          (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
      η (markVector [r, r]) (fun _ A _ _ =>
        ENNReal.ofReal (cap (A r) / normalizedVolume L β (A r) ^ 2)) =
      ENNReal.ofReal (Λ * zetaReal L β ^ 2) * raw by
    unfold exposureIe
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_div,
      ENNReal.toReal_ofReal hd]
    change _ = Λ * (raw.toReal / _)
    simp only [exposureUnit, sum_markVector, List.length_cons, List.length_nil,
      Finset.sum_const_zero, Nat.cast_zero, zero_sub, zpow_neg, zpow_ofNat]
    split <;> norm_num [div_eq_mul_inv, mul_inv] <;> ring
  unfold raw exposureSum
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  have hlaw : ((∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
      ∀ i, g.odd i = true →
        (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i))) ↔ law ω A := by
    unfold law
    grind
  simp only [hlaw]
  split_ifs with h
  · rw [labelled_root L g r A (η ω A) (fun B => ENNReal.ofReal (cap B / normalizedVolume L β B ^ 2))
      (fun B => ENNReal.ofReal (cap B / Λ)) _ (label_scale hb hΛ _ h.2 (cap (A r))), mul_div_assoc]
  · rw [mul_zero]

private theorem cap_mean {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {Λ : ℝ} (hΛ : 0 < Λ) (Φ cap : Shape → ℝ) (hle : ∀ A, cap A ≤ Φ A) :
    (∑' A : {A : Shape // A.Nonempty}, ((A.val.card : ℝ≥0∞) *
      percolationMeasure L β {ω | cluster ω 0 = (A.val : Set Site)}) /
        susceptibility L β * ENNReal.ofReal (cap A.val / Λ)) ≤
    volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A)) / ENNReal.ofReal Λ := by
  rw [← prob_eval hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => ?_
  rw [ENNReal.ofReal_div_of_pos hΛ, div_eq_mul_inv _ (ENNReal.ofReal Λ), ← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hle _)) _) _

private theorem profile_integral {m : ℕ} (hm : 2700 ≤ 2 * m)
    {Λ : ℝ} (hΛ : 0 < Λ) {E q : ℝ≥0∞} (hE : E < ⊤) (hq : q ≤ E / ENNReal.ofReal Λ)
    (Ω : ℝ) (pf : EuclideanSpace ℝ (Fin 6) → ℝ≥0∞)
    (hi : IntegrableOn (fun z => profilePsi z ^ (2 * m) * (pf z).toReal)
      {z | ‖z‖ ≤ Ω} omegaMeasure)
    (hp : ∀ z, ‖z‖ ≤ Ω → pf z ≤ (2 * q) / ENNReal.ofReal (profilePsi z)) :
    Λ * (∫ z in {z | ‖z‖ ≤ Ω}, profilePsi z ^ (2 * m) * (pf z).toReal ∂omegaMeasure) ≤
      2 * E.toReal * cycleConst (2 * m - 3) := by
  obtain ⟨hint, he⟩ := psi_integral hm
  let c := 2 * (E.toReal / Λ)
  have hmaj := hint.const_mul c
  have hqf := ENNReal.div_ne_top hE.ne (ENNReal.ofReal_pos.mpr hΛ).ne'
  have hbound (z : EuclideanSpace ℝ (Fin 6)) (hz : ‖z‖ ≤ Ω) :
      profilePsi z ^ (2 * m) * (pf z).toReal ≤ c * profilePsi z ^ (2 * m - 1) := by
    have hψ := Auxiliary861.psi_pos z
    have h := ENNReal.toReal_mono (ENNReal.div_ne_top
      (ENNReal.mul_ne_top (by norm_num) hqf) (ENNReal.ofReal_pos.mpr hψ).ne')
      ((hp z hz).trans (ENNReal.div_le_div_right (mul_le_mul_right hq _) _))
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_div, ENNReal.toReal_ofReal hΛ.le, ENNReal.toReal_ofReal hψ.le] at h
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hψ.le (2 * m))).trans_eq ?_
    change _ * (c / _) = _
    rw [show profilePsi z ^ (2 * m) = profilePsi z ^ (2 * m - 1) * profilePsi z by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp
  have h := (setIntegral_mono_on hi hmaj.integrableOn
    (measurableSet_le measurable_norm measurable_const) hbound).trans
    (setIntegral_le_integral hmaj (ae_of_all _ fun z => by
      have := Auxiliary861.psi_pos z
      dsimp [c]
      positivity))
  rw [integral_const_mul, he] at h
  refine (mul_le_mul_of_nonneg_left h hΛ.le).trans_eq ?_
  unfold c
  field_simp

-- With no odd tests or other volume marks the product has one nontrivial factor.
private theorem root_prod {m : ℕ} [NeZero m] (f : Shape → ℝ≥0∞) (A : Fin (2 * m) → Shape) :
    (∏ i : Fin (2 * m), if (ContactGraph.cycle m).odd i then (1 : ℝ≥0∞)
      else if Auxiliary170.half i = 0 then f (A i) else 1) = f (A 0) := by
  rw [Finset.prod_eq_single (0 : Fin (2 * m))]
  · simp [ContactGraph.cycle, Auxiliary170.half]
  · intro i _ hi
    have hi' : i.val ≠ 0 := fun e => hi (Fin.ext e)
    simp only [ContactGraph.cycle, beq_iff_eq, Auxiliary170.half, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | rfl | omega
  · simp

end Auxiliary2986.CappedClosingCycleTraceBound

open Auxiliary2986.CappedClosingCycleTraceBound

/-- The capped shape at position zero uses the dominated-mark clause of
alternating_marked_trace_profiles. -/
theorem capped_closing_cycle_trace_bound_of_inputs
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
          (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
            UnitAddTorus (Fin 6))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
        (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let model := fun z => profilePsi z ^ (2 * m) *
              (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
              ∏ j ∈ J, profile j z
            let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
            (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            Integrable model omegaMeasure ∧ I < ⊤ ∧
            |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
        (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
          (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
          let test := fun j => if j = l then f else fun _ => 1
          let bound := ENNReal.ofReal C₀ * ((∑' A, prob A * f A) + ENNReal.ofReal
            (flowLambda L β ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound))
    (h_capped_closing_cycle_parity_bound : ∀ (m : ℕ) (inst : NeZero m) (hm : 2700 ≤ 2 * m) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ Λ ≥ (1 : ℝ),
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let g := ContactGraph.cycle m
        let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let marks := markVector [root, root]
        ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
            (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
          let cap := fun A => min (Φ A) (Λ * Z A ^ 2)
          let F : LabelledTest g marks := fun _ A _ _ =>
            ENNReal.ofReal (cap (A root) / Z (A root) ^ 2)
          let S := closingCycleFunctional L β (2 * m) (fun A => ENNReal.ofReal (cap A))
          let Ie := exposureIe L β g root marks F
          Monotone cap ∧
          exposureG L β g root marks (withCutoff L β g marks γ F) ≤ Ie +
            exposureJo L β g root marks (withCutoff L β g marks γ fun η A ℓ v =>
              F η A ℓ v * ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))) ∧
          S < ⊤ ∧ S.toReal / cycleUnitU L β (2 * m) ≤ Ie + C * Λ * flowLambda L β ^ c)
    (m : ℕ) [NeZero m] (hm : 2700 ≤ 2 * m) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ d > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ Λ ≥ (1 : ℝ),
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let g := ContactGraph.cycle m
        let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let marks := markVector [root, root]
        ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
            (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
          let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
          let F : LabelledTest g marks := fun _ A _ _ =>
            ENNReal.ofReal (min (Φ (A root)) (Λ * Z (A root) ^ 2) / Z (A root) ^ 2)
          let p := fun k => profilePsi k ^ (2 * m - 1)
          E < ⊤ ∧ Integrable p omegaMeasure ∧
          ∫ k, p k ∂omegaMeasure = cycleConst (2 * m - 3) ∧
          exposureIe L β g root marks F ≤
            2 * E.toReal * cycleConst (2 * m - 3) + C * Λ * flowLambda L β ^ d := by
  have _hpar := h_capped_closing_cycle_parity_bound
  clear _hpar h_capped_closing_cycle_parity_bound
  refine ⟨0.000002, by norm_num, ?_⟩
  intro M
  obtain ⟨τe₀, hτ₀, trace⟩ :=
    h_alternating_marked_trace_profiles m inferInstance Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτ₀, ?_⟩
  intro τe hτ hτe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hProfileOrder
  obtain ⟨C, hC, L₀, trace⟩ := trace τe hτ hτe Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hProfileOrder
  refine ⟨C, hC, L₀, ?_⟩
  intro L hL T hT β hb h₀ ht Λ hΛ Z g root marks Φ hΦ E F p
  have hΛ' := zero_lt_one.trans_le hΛ
  have hE : E < ⊤ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hΦ
    unfold E
    rcases hΦ with rfl | rfl | rfl
    · exact vol_finite hb 2
    · exact vol_finite hb 3
    · exact spatial_finite hb
  obtain ⟨hpi, hpv⟩ := psi_integral hm
  refine ⟨hE, hpi, hpv, ?_⟩
  let cap := fun A => min (Φ A) (Λ * Z A ^ 2)
  let f := fun A => ENNReal.ofReal (cap A / Λ)
  have hf (A) : f A ≤ ENNReal.ofReal (Z A ^ 2) := by
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hΛ', mul_comm]
    exact min_le_right _ _
  have hshift (A) (t : Fin 6 → ℤ) : f (t +ᵥ A) = f A := by
    obtain ⟨hz, hs⟩ := shift L β A t
    have hz' : Z (t +ᵥ A) = Z A := hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hΦ
    rcases hΦ with rfl | rfl | rfl <;> simp only [f, cap, hz', hs]
  let a := fun j : Fin m => if j = 0 then 2 else (0 : ℕ)
  have hn : (∑ j, (a j + 0)) = 2 := by simp [a]
  have htr := (trace L hL T hT β hb h₀ ht).1 a (fun _ => 0) ∅ (fun _ _ => 1)
    (by intro j; by_cases h : j = 0 <;> simp [a, h]) (by rw [hn]; decide) (by rw [hn]; omega)
    (by simp) (by simp) (by simp) (by simp) 0 (fun _ _ => 1) le_rfl (by simp) (by simp)
  obtain ⟨hi, _, herr, hpf⟩ := htr.2.2.2.2 0 f (by simp [a]) (by simpa [a] using hf) hshift
  have hv (x : ℝ) : (∏ j ∈ Finset.univ.erase (0 : Fin m),
      if a j = 0 then (1 : ℝ) else if a j = 1 then x else x + 2 * x ^ 2) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp [a, (Finset.mem_erase.mp hj).1]
  simp only [hv, ite_true, Finset.prod_const_one, mul_one, zero_add] at hi herr
  have hq := cap_mean hb hΛ' Φ cap (fun _ => min_le_left _ _)
  have hmain := profile_integral hm hΛ' hE hq _ _ hi hpf
  have hprod (A : Fin (2 * m) → Finset (Fin 6 → ℤ)) :
      (∏ i : Fin (2 * m), if g.odd i then (1 : ℝ≥0∞)
        else (if Auxiliary170.half i = 0 then f else
          fun B => ENNReal.ofReal (Z B ^ a (Auxiliary170.half i))) (A i)) = f (A root) := by
    refine Eq.trans ?_ (root_prod f A)
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hj : Auxiliary170.half i = 0 <;> simp [hj, a, g]
  simp only [pow_zero, ENNReal.ofReal_one, ENNReal.coe_one, mul_one] at herr
  refine (exposure_scale hb g root hΛ' cap).trans_le ?_
  have hupper := sub_le_iff_le_add'.mp (le_trans (le_abs_self _) herr)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hupper hΛ'.le).trans ?_)
  · congr 5
    funext _ A _ _
    exact (hprod A).symm
  rw [mul_add, mul_left_comm Λ C, ← mul_assoc C Λ]
  exact add_le_add_left hmain _

end Z6
