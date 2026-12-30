module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Library
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Assembly.ContactOperatorSelfAdjoint

/-!
# The pair bracket as a countable measure
Below criticality the ordered pairs (root cluster, other cluster) are finite shapes, so the
bracket over pairs is integration against a discrete measure `pairMeasure`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- Ordered pairs of finite shapes, with the discrete measurable structure. -/
def FPair : Type := Finset Pt × Finset Pt

instance : MeasurableSpace FPair := ⊤
instance : Countable FPair := inferInstanceAs (Countable (Finset Pt × Finset Pt))
instance : DiscreteMeasurableSpace FPair := ⟨fun _ => trivial⟩

/-- The event that the root cluster is `p.1` and `p.2` is another cluster. -/
def ev (p : FPair) : Set Config :=
  {ω | cluster ω 0 = (p.1 : Shape) ∧ (p.2 : Shape) ∈ clusters ω ∧ (p.2 : Shape) ≠ (p.1 : Shape)}

/-- The pair measure: the bracket `⟨∑_{B ≠ A} δ_{(A,B)}⟩`. -/
def pairMeasure (L : ℕ) (β : ℝ≥0) : Measure FPair :=
  Measure.sum fun p => (percolationMeasure L β (ev p) / (p.1.card : ℝ≥0∞)) • Measure.dirac p

theorem measurableSet_ev (p : FPair) : MeasurableSet (ev p) := by
  have h2 : MeasurableSet {ω : Config | (p.2 : Shape) ∈ clusters ω} := by
    have : {ω : Config | (p.2 : Shape) ∈ clusters ω} =
        ⋃ x : Pt, {ω : Config | cluster ω x = (p.2 : Shape)} := by
      ext ω; simp [clusters]
    rw [this]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
  exact (measurableSet_cluster_eq 0 _).inter (h2.inter (MeasurableSet.const _))

/-- Summation over the other clusters is summation over pairs of finite shapes. -/
theorem tsum_ev {R : Type*} [AddCommMonoid R] [TopologicalSpace R] [T2Space R] {ω : Config}
    (hω : ∀ x, (cluster ω x).Finite) (F : FPair → R) (G : Shape → R)
    (hG : ∀ A B : Finset Pt, cluster ω 0 = (A : Shape) → G B = F (A, B)) :
    (∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0}, G B.1) =
      ∑' p, (ev p).indicator (fun _ => F p) ω := by
  have hfin : ∀ B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0}, B.1.Finite := by
    rintro ⟨B, ⟨x, rfl⟩, -⟩
    exact hω x
  let g : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0} → FPair :=
    fun B => ((hω 0).toFinset, (hfin B).toFinset)
  have hg : Function.Injective g := by
    intro B C h
    have h2 : (hfin B).toFinset = (hfin C).toFinset := congrArg Prod.snd h
    have h3 := congrArg (fun s : Finset Pt => (s : Shape)) h2
    simp only [Set.Finite.coe_toFinset] at h3
    exact Subtype.ext h3
  have hsupp : Function.support (fun p => (ev p).indicator (fun _ => F p) ω) ⊆ Set.range g := by
    intro p hp
    have hp' : ω ∈ ev p := Set.mem_of_indicator_ne_zero hp
    obtain ⟨h1, h2, h3⟩ := hp'
    refine ⟨⟨(p.2 : Shape), h2, by rw [h1]; exact h3⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · apply Finset.coe_injective; simp [g, h1]
    · apply Finset.coe_injective; simp [g]
  rw [← hg.tsum_eq hsupp]
  refine tsum_congr fun B => ?_
  have hm : ω ∈ ev (g B) := by
    refine ⟨by simp [g], ?_, ?_⟩
    · simpa [g] using B.2.1
    · simpa [g] using B.2.2
  rw [Set.indicator_of_mem hm, ← hG (hω 0).toFinset (hfin B).toFinset (by simp)]
  simp

theorem lintegral_kap_eq (L : ℕ) (β : ℝ≥0) (f : FPair → ℝ≥0∞) :
    ∫⁻ p, f p ∂pairMeasure L β =
      ∑' p : FPair, percolationMeasure L β (ev p) / (p.1.card : ℝ≥0∞) * f p := by
  rw [pairMeasure, lintegral_sum_measure]
  refine tsum_congr fun p => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem encard_coe (A : Finset Pt) : (((A : Shape).encard : ℝ≥0∞)) = (A.card : ℝ≥0∞) := by
  simp

/-- The bracket over ordered pairs is integration against `pairMeasure`. -/
theorem pairMass_eq {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (f : Shape → Shape → ℝ≥0∞) :
    pairMass L β f = ∫⁻ p, f p.1 p.2 ∂pairMeasure L β := by
  rw [lintegral_kap_eq, pairMass, rootBracket]
  have h1 : (fun ω : Config => (∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      f (cluster ω 0) B) / ((cluster ω 0).encard : ℝ≥0∞)) =ᵐ[percolationMeasure L β]
      fun ω => ∑' p : FPair, (ev p).indicator (fun _ => f p.1 p.2 / (p.1.card : ℝ≥0∞)) ω := by
    filter_upwards [ae_all_clusters_finite hb] with ω hω
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_ev hω (fun p : FPair => f p.1 p.2 / (p.1.card : ℝ≥0∞))
      (fun B => f (cluster ω 0) B * ((cluster ω 0).encard : ℝ≥0∞)⁻¹) ?_
    intro A B hA
    simp only [hA, encard_coe, div_eq_mul_inv]
  rw [lintegral_congr_ae h1, lintegral_tsum fun p =>
    (measurable_const.indicator (measurableSet_ev p)).aemeasurable]
  refine tsum_congr fun p => ?_
  rw [lintegral_indicator_const (measurableSet_ev p), div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem pairBracket_eq {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (f : Shape → Shape → ℝ) :
    pairBracket L β f = ∫⁻ p, ENNReal.ofReal (f p.1 p.2) ∂pairMeasure L β :=
  pairMass_eq hb fun A B => ENNReal.ofReal (f A B)

/-- The pair measure is a countable sum of point masses, so it is s-finite. -/
instance (L : ℕ) (β : ℝ≥0) : SFinite (pairMeasure L β) := by
  unfold pairMeasure
  have : ∀ p : FPair, IsFiniteMeasure
      ((percolationMeasure L β (ev p) / (p.1.card : ℝ≥0∞)) • Measure.dirac p) := by
    intro p
    refine ⟨?_⟩
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    by_cases h : p.1.card = 0
    · have : ev p = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, -⟩
        have h0 := mem_cluster_self ω 0
        rw [h1, Finset.card_eq_zero.mp h] at h0
        simp at h0
      simp [this]
    · exact ENNReal.div_lt_top (measure_ne_top _ _) (by exact_mod_cast h)
  infer_instance

/-- The complex bracket over ordered pairs. -/
theorem rootBracketComplex_eq {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (F : Shape → Shape → ℂ)
    (hF : ∫⁻ p : FPair, ‖F p.1 p.2‖ₑ ∂pairMeasure L β < ⊤) :
    rootBracketComplex L β (fun ω A =>
      ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A}, F A B) = ∫ p : FPair,
        F p.1 p.2 ∂pairMeasure L β := by
  have hint : Integrable (fun p : FPair => F p.1 p.2) (pairMeasure L β) :=
    ⟨Measurable.of_discrete.aestronglyMeasurable, hF⟩
  rw [rootBracketComplex]
  have h1 : (fun ω : Config => (∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      F (cluster ω 0) B) / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)) =ᵐ[percolationMeasure L β]
      fun ω => ∑' p : FPair, (ev p).indicator (fun _ => F p.1 p.2 / (p.1.card : ℂ)) ω := by
    filter_upwards [ae_all_clusters_finite hb] with ω hω
    rw [← tsum_div_const]
    refine tsum_ev hω (fun p : FPair => F p.1 p.2 / (p.1.card : ℂ))
      (fun B => F (cluster ω 0) B / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)) ?_
    intro A B hA
    simp only [hA, encard_coe, ENNReal.toReal_natCast, Complex.ofReal_natCast]
  have hcard : ∀ p : FPair, ‖F p.1 p.2 / (p.1.card : ℂ)‖ₑ * percolationMeasure L β (ev p) =
      percolationMeasure L β (ev p) / (p.1.card : ℝ≥0∞) * ‖F p.1 p.2‖ₑ := by
    intro p
    by_cases h : p.1.card = 0
    · have : ev p = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, -⟩
        have h0 := mem_cluster_self ω 0
        rw [h1, Finset.card_eq_zero.mp h] at h0
        simp at h0
      simp [this]
    · rw [div_eq_mul_inv, eNorm_mul, eNorm_inv (by exact_mod_cast h), div_eq_mul_inv]
      have : ‖(p.1.card : ℂ)‖ₑ = (p.1.card : ℝ≥0∞) := by
        rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
      rw [this]; ring
  rw [integral_congr_ae h1, integral_tsum (fun p =>
      (measurable_const.indicator (measurableSet_ev p)).aestronglyMeasurable)]
  · rw [pairMeasure, integral_sum_measure (by simpa [pairMeasure] using hint)]
    refine tsum_congr fun p => ?_
    rw [integral_indicator_const _ (measurableSet_ev p), integral_smul_measure, integral_dirac,
      ENNReal.toReal_div, ENNReal.toReal_natCast, Complex.real_smul, Complex.real_smul,
      measureReal_def]
    push_cast
    ring
  · have : ∀ p : FPair, (∫⁻ ω, ‖(ev p).indicator (fun _ => F p.1 p.2 / (p.1.card : ℂ)) ω‖ₑ
        ∂percolationMeasure L β) =
        percolationMeasure L β (ev p) / (p.1.card : ℝ≥0∞) * ‖F p.1 p.2‖ₑ := by
      intro p
      simp_rw [eNorm_indicator_eq_indicator_eNorm]
      rw [lintegral_indicator_const (measurableSet_ev p), hcard]
    simp_rw [this]
    rw [← lintegral_kap_eq L β fun p => ‖F p.1 p.2‖ₑ]
    exact hF.ne

end Z6.TwoPoint.Contact
end
