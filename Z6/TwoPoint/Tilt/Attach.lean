module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Library
import Z6.Evolution.FourierResidualEstimatesAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds

/-!
# The contact operator as an exterior sum
`T f (A) = (G χ |A|)⁻¹ ∑_y s_A(y) h(y)` when `|B| f(B) = ∑_{y ∈ B} h(y)`.
-/

public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical

namespace Z6.TwoPoint.Tilt

theorem off_ne_top (L : ℕ) (β : ℝ≥0) (A : Finset Pt) (x y : Pt) :
    twoPointOff L β A x y ≠ ⊤ := by
  unfold twoPointOff; exact measure_ne_top _ _

/-- The exterior attachment measure with deleted roots included (they contribute zero). -/
noncomputable def ext (L : ℕ) (β : ℝ≥0) (A : Finset Pt) (y : Pt) : ℝ≥0∞ :=
  ∑ x ∈ Auxiliary77.attachCandidates L A,
    ENNReal.ofReal (attachWeight L A x) * twoPointOff L β A x y

private theorem offRow {L : ℕ} {β : ℝ≥0} (hβ : Subcritical L β) (A : Finset Pt) (x : Pt)
    (h : Pt → ℂ)
    (f : Shape → ℂ) (hf : ∀ B : Finset Pt, ((B.card : ℝ) : ℂ) * f B = ∑ y ∈ B, h y)
    (hx : (∑' y, twoPointOff L β A x y * ‖h y‖ₑ) ≠ ⊤) :
    let F : Shape → ℂ := fun B => ((B.encard : ℝ≥0∞).toReal : ℂ) * f B
    Integrable (fun ω => F (clusterOff A ω x)) (percolationMeasure L β) ∧
    (∫ ω, F (clusterOff A ω x) ∂percolationMeasure L β) =
      ∑' y, ((twoPointOff L β A x y).toReal : ℂ) * h y := by
  intro F
  let μ := percolationMeasure L β
  let K := fun ω => clusterOff A ω x
  let I := fun (z : Pt) => {ω | z ∈ K ω}
  let u := fun z => (I z).indicator (fun _ => h z)
  have hmK' : Measurable K := Auxiliary2966.off_measurable A x
  have hm z : MeasurableSet (I z) := hmK' (measurableSet_mem z)
  have hum z : Measurable (u z) := measurable_const.indicator (hm z)
  have hmK : Measurable (fun ω => ((K ω).encard : ℝ≥0∞)) :=
    Bridge.measurable_coe_encard.comp hmK'
  have hmass : (∫⁻ ω, ((K ω).encard : ℝ≥0∞) ∂μ) < ⊤ := by
    have : offMoment L β A 1 x < ⊤ := by
      by_cases hx : x ∈ A
      · simp [offMoment_of_mem L β hx one_ne_zero]
      · exact (offMoment_one_le_susceptibility L β A x hx).trans_lt
          (susceptibility_lt_top hβ)
    simpa only [offMoment, pow_one] using this
  have he : (fun ω => F (K ω)) =ᵐ[μ] fun ω => ∑' z, u z ω := by
    filter_upwards [ae_lt_top' hmK.aemeasurable hmass.ne] with ω hw
    have hK := Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hw.ne)
    obtain ⟨B, hB⟩ := hK.exists_finset_coe
    have h1 : F (K ω) = ∑ y ∈ B, h y := by
      rw [← hB, ← hf B]
      simp [F]
    rw [h1, tsum_eq_sum (s := B)]
    · exact Finset.sum_congr rfl fun z hz =>
        (Set.indicator_of_mem (s := I z) (show z ∈ K ω from hB ▸ hz) (fun _ => h z)).symm
    · intro z hz
      exact Set.indicator_of_notMem (s := I z) (show z ∉ K ω from hB ▸ hz) _
  have hn (z : Pt) : (∫⁻ ω, ‖u z ω‖ₑ ∂μ) = twoPointOff L β A x z * ‖h z‖ₑ := by
    have heq (ω) : ‖u z ω‖ₑ = (I z).indicator (fun _ => ‖h z‖ₑ) ω := by
      by_cases hw : ω ∈ I z <;> simp [u, hw]
    simp_rw [heq]
    rw [lintegral_indicator_const (hm z), mul_comm]
    rfl
  have htot : (∑' z, ∫⁻ ω, ‖u z ω‖ₑ ∂μ) ≠ ⊤ := by simpa only [hn] using hx
  constructor
  · refine Integrable.congr ?_ he.symm
    refine ⟨(Measurable.tsum hum).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_)
      (lt_of_eq_of_lt (lintegral_tsum fun z => (hum z).eNorm.aemeasurable) htot.lt_top)
    exact eNorm_tsum_le_tsum_eNorm
  · rw [integral_congr_ae he, integral_tsum (fun z => (hum z).aestronglyMeasurable) htot]
    refine tsum_congr fun z => ?_
    rw [integral_indicator_const _ (hm z)]
    rfl

theorem ext_ne_top (L : ℕ) (β : ℝ≥0) (A : Finset Pt) (y : Pt) : ext L β A y ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (off_ne_top L β A _ _)

/-- The contact operator on a function given by site sums. -/
theorem contactOperator_apply {L : ℕ} {β : ℝ≥0} (hβ : Subcritical L β) (A : Finset Pt) (h : Pt → ℂ)
    (f : Shape → ℂ) (hf : ∀ B : Finset Pt, ((B.card : ℝ) : ℂ) * f B = ∑ y ∈ B, h y)
    (hfin : (∑' y, ext L β A y * ‖h y‖ₑ) ≠ ⊤) :
    contactOperator L β f A = ((flowG L β * chiReal L β * A.card : ℝ) : ℂ)⁻¹ *
      ∑' y, ((ext L β A y).toReal : ℂ) * h y := by
  let S := Auxiliary77.attachCandidates L A
  let F : Shape → ℂ := fun B => ((B.encard : ℝ≥0∞).toReal : ℂ) * f B
  have hrow (x : Pt) (hx : x ∈ S) (h0 : attachWeight L A x ≠ 0) :
      (∑' y, twoPointOff L β A x y * ‖h y‖ₑ) ≠ ⊤ := by
    have hpos : 0 < attachWeight L A x := (attachWeight_nonneg L A x).lt_of_ne' h0
    have h1 : ENNReal.ofReal (attachWeight L A x) * (∑' y, twoPointOff L β A x y * ‖h y‖ₑ) ≤
        ∑' y, ext L β A y * ‖h y‖ₑ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y => ?_
      rw [← mul_assoc]
      gcongr
      exact Finset.single_le_sum (f := fun x =>
        ENNReal.ofReal (attachWeight L A x) * twoPointOff L β A x y) (fun _ _ => zero_le) hx
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne'] at h1
    exact hfin (top_le_iff.1 h1)
  have he (ω : Config) :
      (∑' B : clustersOff A ω, (((B : Shape).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * f B) =
      ∑ x ∈ S, (attachWeight L A x : ℂ) * F (clusterOff A ω x) := by
    have e := Auxiliary875.off_rows L A ω F
    simp only [Complex.real_smul] at e
    rw [tsum_subtype ((A : Set Pt)ᶜ)
      (fun x => (attachWeight L A x : ℂ) * F (cluster (closeAt A ω) x)), tsum_eq_sum (s := S)] at e
    · refine Eq.trans (tsum_congr fun B => ?_) (e.trans ?_)
      · simp only [F]; ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ A
        · simp [hx, clusterOff_of_mem, F]
        · simp [hx, clusterOff_of_notMem hx]
    · intro x hx
      simp [Auxiliary77.attachWeight_zero_of_notMem L A x hx, Set.indicator]
  rw [contactOperator, finLift_coe]
  congr 1
  simp_rw [he]
  have hsumm (x : Pt) (hx : x ∈ S) (h0 : attachWeight L A x ≠ 0) :
      Summable fun y => ((twoPointOff L β A x y).toReal : ℂ) * h y := by
    refine Summable.of_eNorm (ne_of_eq_of_ne (tsum_congr fun y => ?_) (hrow x hx h0))
    rw [eNorm_mul]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (off_ne_top L β A x y)]
  have hint (x : Pt) (hx : x ∈ S) :
      Integrable (fun ω => (attachWeight L A x : ℂ) * F (clusterOff A ω x))
        (percolationMeasure L β) := by
    by_cases h0 : attachWeight L A x = 0
    · simp [h0]
    · exact (offRow hβ A x h f hf (hrow x hx h0)).1.const_mul _
  rw [integral_finsetSum _ hint]
  have h1 (x : Pt) (hx : x ∈ S) :
      (∫ ω, (attachWeight L A x : ℂ) * F (clusterOff A ω x) ∂percolationMeasure L β) =
        ∑' y, (attachWeight L A x : ℂ) * (((twoPointOff L β A x y).toReal : ℂ) * h y) := by
    by_cases h0 : attachWeight L A x = 0
    · simp [h0]
    · rw [integral_const_mul, (offRow hβ A x h f hf (hrow x hx h0)).2, tsum_mul_left]
  rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum]
  · refine tsum_congr fun y => ?_
    have h2 : (ext L β A y).toReal =
        ∑ x ∈ S, (ENNReal.ofReal (attachWeight L A x) * twoPointOff L β A x y).toReal :=
      ENNReal.toReal_sum fun x _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (off_ne_top L β A x y)
    rw [h2, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A x)]
    push_cast
    ring
  · intro x hx
    by_cases h0 : attachWeight L A x = 0
    · simp [h0]
    · exact (hsumm x hx h0).mul_left _

/-- Restoring the deleted seed in the exterior sum, for a submultiplicative weight. -/
theorem ext_bound {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Pt) (E : Pt → ℝ≥0∞)
    (hE : ∀ x y, E (x + y) ≤ E x * E y) (s : ℝ≥0∞) (hs : ∀ v, interaction L v ≠ 0 → E v ≤ s)
    (u : Pt) :
    (∑' y, ext L β A y * E (y - u)) ≤
      s * (∑' x, twoPoint L β x * E x) * ∑ a ∈ A, E (a - u) := by
  set M := ∑' x, twoPoint L β x * E x
  have hoff (x y : Pt) : twoPointOff L β A x y ≤ twoPoint L β (y - x) := by
    rw [← Auxiliary13.percolationMeasure_mem_cluster]
    exact measure_mono fun ω h => Auxiliary13.mem_cluster_of_closeAt h.2
  have h1 (x : Pt) : (∑' y, twoPointOff L β A x y * E (y - u)) ≤ M * E (x - u) := by
    calc _ ≤ ∑' y, twoPoint L β (y - x) * E (y - x) * E (x - u) := by
          refine tsum_le_tsum fun y => ?_
          rw [mul_assoc]
          refine mul_le_mul' (hoff x y) ?_
          have := hE (y - x) (x - u)
          rwa [sub_add_sub_cancel] at this
      _ = _ := by
          rw [ENNReal.tsum_mul_right]
          congr 1
          exact (Equiv.subRight x).tsum_eq fun z => twoPoint L β z * E z
  have h2 (a : Pt) : (∑' x, ENNReal.ofReal (interaction L (x - a)) * E (x - u)) ≤
      s * E (a - u) := by
    calc _ ≤ ∑' x, ENNReal.ofReal (interaction L (x - a)) * (s * E (a - u)) := by
          refine tsum_le_tsum fun x => ?_
          by_cases h0 : interaction L (x - a) = 0
          · simp [h0]
          refine mul_le_mul' le_rfl ?_
          have := hE (x - a) (a - u)
          rw [sub_add_sub_cancel] at this
          exact this.trans (mul_le_mul' (hs _ h0) le_rfl)
      _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary2965.rate_row L a hL, one_mul]
  calc (∑' y, ext L β A y * E (y - u))
      = ∑ x ∈ Auxiliary77.attachCandidates L A, ENNReal.ofReal (attachWeight L A x) *
          ∑' y, twoPointOff L β A x y * E (y - u) := by
        simp_rw [ext, Finset.sum_mul]
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => mul_assoc _ _ _
    _ ≤ ∑ x ∈ Auxiliary77.attachCandidates L A, ENNReal.ofReal (attachWeight L A x) *
          (M * E (x - u)) := by gcongr with x _; exact h1 x
    _ ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) * (M * E (x - u)) := sum_le_tsum _
    _ = M * ∑ a ∈ A, ∑' x, ENNReal.ofReal (interaction L (x - a)) * E (x - u) := by
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        rw [attachWeight, ENNReal.ofReal_sum_of_nonneg fun _ _ => Bridge.interaction_nonneg L _,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ M * ∑ a ∈ A, s * E (a - u) := by gcongr with a _; exact h2 a
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Rerooting a pair of uniform sites of the volume-biased cluster. -/
theorem reroot_pair {L : ℕ} {β : ℝ≥0} (hβ : Subcritical L β) (E : Pt → ℝ≥0∞) :
    volumeBiased L β (fun A => (A.encard : ℝ≥0∞)⁻¹ *
      ∑' u : A, (A.encard : ℝ≥0∞)⁻¹ * ∑' w : A, E ((w : Pt) - u)) =
      (∑' x, twoPoint L β x * E x) / susceptibility L β := by
  let F : Shape × Pt → ℝ≥0∞ := fun p => (p.1.encard : ℝ≥0∞)⁻¹ * ∑' w : p.1, E ((w : Pt) - p.2)
  have hF : ∀ A w x, F ((· + x) '' A, w + x) = F (A, w) := by
    intro A w x
    simp only [F]
    rw [(add_left_injective x).encard_image]
    congr 1
    rw [← (Equiv.Set.image (· + x) A (add_left_injective x)).tsum_eq]
    exact tsum_congr fun y => by simp
  have h1 := lintegral_rootedLaw_eq_volumeBiased hβ F
  rw [lintegral_rootedLaw_of_invariant hβ F hF] at h1
  rw [← h1]
  congr 1
  have h2 : ∀ᵐ ω ∂percolationMeasure L β, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0, 0) =
      ∑' x, {ω | x ∈ cluster ω 0}.indicator (fun _ => E x) ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    simp only [F, sub_zero]
    rw [← mul_assoc, ENNReal.mul_inv_cancel
      (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω, one_mul, tsum_subtype]
    exact tsum_congr fun x => by simp [Set.indicator]
  rw [lintegral_congr_ae h2, lintegral_tsum fun x =>
    (measurable_const.indicator (measurableSet_mem_cluster x)).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_indicator_const (measurableSet_mem_cluster x), mul_comm]
  rfl

end Z6.TwoPoint.Tilt
end
