module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.FourierAttachmentSecondEvolutionAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.AttachmentNormalization
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Spatial.AttachmentSquareCurvatureAux
import Z6.Evolution.GeneratorAux
import Z6.Evolution.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Second evolution of the Fourier attachment

Box limits and Fourier derivatives.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1217

open PercLib.Probability PercLib.Probability.FiniteProfile

theorem eventually_subcritical {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᶠ b : ℝ in 𝓝[Ici 0] (β : ℝ), (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
  mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
    continuous_const).mem_nhds (by simpa using hβ))

noncomputable def markedTwoPoint (L : ℕ) (g : Site → ℝ) (b : ℝ) : ℝ :=
  ∑' z, (twoPoint L b.toNNReal z).toReal * g z

theorem chi_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (chiReal L) (flowG L β * chiReal L β ^ 2) (Ici 0) (β : ℝ) := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hd : derivWithin (chiReal L) (Ici 0) (β : ℝ) ≠ 0 := by
    intro hd
    simp [flowG, hd] at hG
  convert (differentiableWithinAt_of_derivWithin_ne_zero hd).hasDerivWithinAt using 1
  rw [flowG, div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]

private theorem integral_cutoff {ι : Type*} (p : ι → unitInterval) (S : Finset ι)
    (g : Set ι → ℝ) : (∫ ω, g (ω ∩ S) ∂prodBernoulli p) =
      ∫ η : Set S, g (Subtype.val '' η) ∂prodBernoulli (fun e : S => p e) := by
  classical
  rw [← prodBernoulli_map_restrict, integral_map (measurable_preimage_set _).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
  rfl

private theorem cutoff_generator (L : ℕ) (S : Finset (Sym2 Site)) (g : Set (Sym2 Site) → ℝ)
    (β : ℝ≥0) :
    let J := Bridge.boxKernel L
    let law := fun t : ℝ => prodBernoulli (PercLib.Percolation.Bond.intensityProfile J t.toNNReal)
    HasDerivWithinAt (fun t => ∫ ω, g (ω ∩ S) ∂law t)
      (∫ ω, ∑ e ∈ S, (J e : ℝ) * (g (insert e (ω ∩ S)) - g (ω ∩ S)) ∂law β)
      (Ici 0) (β : ℝ) := by
  classical
  intro J law
  let G := fun η : Set S => g (Subtype.val '' η)
  let W := fun t : ℝ => fun e : S => 1 - Real.exp (-t * J e)
  let p := fun t : ℝ => PercLib.Percolation.Bond.intensityProfile J t.toNNReal
  have he (t : ℝ) (ht : 0 ≤ t) (e : S) : (p t e : ℝ) = W t e := by
    simp only [p, PercLib.Percolation.Bond.intensityProfile, W, Real.coe_toNNReal _ ht, neg_mul]
  have hx (t : ℝ) (ht : 0 ≤ t) (h : Set (Sym2 Site) → ℝ) :
      (∫ ω, h (ω ∩ S) ∂law t) = expectation (W t) (fun ω => h (Subtype.val '' toSet ω)) := by
    rw [integral_cutoff, integral_prodBernoulli_eq_expectation]
    exact congrArg (fun q => expectation q _) (funext (he t ht))
  have h := (Auxiliary27.expectation_opening_deriv (fun e : S => (J e : ℝ)) β (fun ω => G (toSet ω)))
    |>.hasDerivWithinAt (s := Ici 0)
  apply (h.congr (fun t ht => hx t ht g) (hx β β.coe_nonneg g)).congr_deriv
  rw [hx β β.coe_nonneg (fun η => ∑ e ∈ S, (J e : ℝ) * (g (insert e η) - g η))]
  apply congrArg (expectation _)
  funext ω
  simp only [G, toSet_force_true, Set.image_insert_eq]
  exact Finset.sum_attach S (fun e => (J e : ℝ) * (g (insert e (Subtype.val '' toSet ω)) - g (Subtype.val '' toSet ω)))

/-- A cofinal family of finite-volume derivatives tending jointly to the target slope
gives the derivative of the pointwise limit, also at the left endpoint. -/
private theorem derivative_limit {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.NeBot] (S : Set ℝ) (hS : Convex ℝ S) (b : ℝ) (hb : b ∈ S)
    (f df : ι → ℝ → E) (F : ℝ → E) (d : E)
    (hf : ∀ i t, t ∈ S → HasDerivWithinAt (f i) (df i t) S t)
    (hlim : ∀ t ∈ S, Tendsto (fun i => f i t) l (𝓝 (F t)))
    (hdf : Tendsto (fun p : ι × ℝ => df p.1 p.2) (l ×ˢ 𝓝[S] b) (𝓝 d)) :
    HasDerivWithinAt F d S b := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he := Metric.tendsto_nhds.mp hdf ε hε
  obtain ⟨I, hI, U, hU, hIU⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let V := Metric.ball b δ ∩ S
  have hbV : b ∈ V := ⟨Metric.mem_ball_self hδ,hb⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ))
    self_mem_nhdsWithin] with t ht
  have hl := (((hlim t ht.2).sub (hlim b hb)).sub_const ((t - b) • d)).norm
  apply le_of_tendsto hl
  filter_upwards [hI] with i hi
  have hder (x) (hx : x ∈ V) :
      HasDerivWithinAt (fun y => f i y - y • d) (df i x - d) V x := by
    exact (hf i x hx.2 |>.mono inter_subset_right).sub
      (by simpa using (hasDerivWithinAt_id x V).smul_const d)
  have hbound (x) (hx : x ∈ V) : ‖df i x - d‖ ≤ ε := by
    have := hIU (show (i,x) ∈ I ×ˢ U from ⟨hi,hsub hx⟩)
    simpa only [dist_eq_norm] using (show dist (df i x) d < ε from this).le
  have hh := ((convex_ball b δ).inter hS).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound hbV ht
  simpa only [sub_smul, sub_sub_sub_comm] using hh

theorem integrable_moment_of_uniform_integrability {L : ℕ} {c : ℝ≥0} (k : ℕ)
    (hUI : Tendsto (fun M : ℕ => ⨆ (b : ℝ≥0) (_ : b ≤ c),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L b) atTop (𝓝 0)) :
    (∫⁻ ω, (cluster ω 0).encard ^ k ∂percolationMeasure L c) < ⊤ := by
  let f (ω : Bond → Bool) : ℝ≥0∞ := (cluster ω 0).encard ^ k
  obtain ⟨M, hM⟩ := (hUI.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).exists
  let A := {ω | (M : ℝ≥0∞) ≤ f ω}
  have hmeas : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_encard_cluster.pow_const k)
  have htail : (∫⁻ ω in A, f ω ∂percolationMeasure L c) < 1 := by
    apply lt_of_le_of_lt _ hM
    refine le_iSup_of_le c (le_iSup_of_le (show c ≤ c from le_rfl) ?_)
    rfl
  have hsmall : (∫⁻ ω in Aᶜ, f ω ∂percolationMeasure L c) ≤ M := by
    calc
      _ ≤ ∫⁻ _ in Aᶜ, (M : ℝ≥0∞) ∂percolationMeasure L c :=
        setLIntegral_mono' hmeas.compl fun _ hω => le_of_not_ge hω
      _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_of_le_one_right zero_le prob_le_one
  rw [← lintegral_add_compl f hmeas]
  exact ENNReal.add_lt_top.mpr ⟨htail.trans_le le_top, hsmall.trans_lt (by simp)⟩

private noncomputable def singleOpening (L : ℕ) (p : MarkIndex 1) (v : Set Edge) : ℝ :=
  (Bridge.boxKernel L (p.2 0) : ℝ) * (connectionTest p.1 (insert (p.2 0) v) - connectionTest p.1 v)

private theorem connectionTest_norm_le (z : Site) (v : Set Edge) : ‖connectionTest z v‖ ≤ 1 := by
  unfold connectionTest
  split_ifs <;> norm_num

private theorem markEdges_one (p : MarkIndex 1) : markEdges p = {p.2 0} := by
  classical
  ext e
  simp [markEdges]

theorem markEdges_two (p : MarkIndex 2) : markEdges p = {p.2 0, p.2 1} := by
  classical
  ext e
  simp [markEdges, Fin.exists_fin_two, eq_comm]

private theorem singleOpening_zero_off {L : ℕ} (p : MarkIndex 1) (v : Set Edge)
    (hp : v ∪ (markEdges p : Set Edge) ∉ allConnected (exploredSites p)) :
    singleOpening L p v = 0 := by
  classical
  let P := insert (p.2 0) v
  have heq : v ∪ (markEdges p : Set Edge) = P := by
    ext e
    simp [P, markEdges_one]
  rw [heq] at hp
  by_cases hz : p.1 ∈ Cl P 0
  · have h : ¬ ∀ a ∈ p.2 0, a ∈ Cl P 0 := by
      intro h
      exact hp ((exploredSites_subset p _).2 ⟨hz, fun i => by fin_cases i; exact h⟩)
    have he := open_irrelevant (subset_insert (p.2 0) v) (mem_insert (p.2 0) v) h
    simp [singleOpening, connectionTest, he]
  · have hn : p.1 ∉ Cl v 0 := fun hn =>
      hz (PercLib.Percolation.Bond.cluster_mono (subset_insert (p.2 0) v) 0 hn)
    simp [singleOpening, connectionTest, P, hz, hn]

private theorem integrable_forced_test (z : Site) {μ : Measure (Set Edge)}
    [IsProbabilityMeasure μ] {v : Set Edge → Set Edge} (hv : Measurable v) :
    Integrable (fun ω => connectionTest z (v ω)) μ :=
  (integrable_const (1 : ℝ)).mono' ((measurable_connectionTest z).comp hv).aestronglyMeasurable
    (ae_of_all _ fun ω => connectionTest_norm_le z (v ω))

private theorem measurable_insert_edge {ι : Type*} [MeasurableSpace ι]
    {v : ι → Set Edge} (hv : Measurable v) (e : Edge) :
    Measurable (fun a => insert e (v a)) := by
  simpa only [Set.singleton_union] using
    (measurable_const (a := ({e} : Set Edge))).union hv

private theorem union_single_edge (v : Set Edge) (e : Edge) :
    v ∪ (↑({e} : Finset Edge) : Set Edge) = insert e v := by
  ext a
  simp

private theorem union_two_edges (v : Set Edge) (e f : Edge) :
    v ∪ (↑({e,f} : Finset Edge) : Set Edge) = insert e (insert f v) := by
  classical
  ext a
  simp

private theorem opening_test_rewrite (L : ℕ) (p : MarkIndex 1) (E : Set Edge)
    (μ : Measure (Set Edge)) [IsProbabilityMeasure μ] :
    (∫ v, singleOpening L p (v ∩ E) ∂μ) =
      (Bridge.boxKernel L (p.2 0) : ℝ) *
        ((∫ v, connectionTest p.1 ((v ∩ E) ∪ ({p.2 0} : Finset Edge)) ∂μ) -
          ∫ v, connectionTest p.1 ((v ∩ E) ∪ (∅ : Finset Edge)) ∂μ) := by
  classical
  have hE : Measurable (fun v : Set Edge => v ∩ E) := measurable_id.inter measurable_const
  simp only [singleOpening, union_single_edge, Finset.coe_empty, union_empty, integral_const_mul,
    integral_sub (integrable_forced_test _ (measurable_insert_edge hE _))
      (integrable_forced_test _ hE)]

private theorem doubleOpening_test_rewrite (L : ℕ) (p : MarkIndex 2) (E : Set Edge)
    (μ : Measure (Set Edge)) [IsProbabilityMeasure μ] :
    (∫ v, doubleOpening L p (v ∩ E) ∂μ) =
      (Bridge.boxKernel L (p.2 0) : ℝ) * (Bridge.boxKernel L (p.2 1) : ℝ) *
        ((∫ v, connectionTest p.1 ((v ∩ E) ∪ ({p.2 0, p.2 1} : Finset Edge)) ∂μ) -
          (∫ v, connectionTest p.1 ((v ∩ E) ∪ ({p.2 0} : Finset Edge)) ∂μ) -
          (∫ v, connectionTest p.1 ((v ∩ E) ∪ ({p.2 1} : Finset Edge)) ∂μ) +
          ∫ v, connectionTest p.1 ((v ∩ E) ∪ (∅ : Finset Edge)) ∂μ) := by
  classical
  have hE : Measurable (fun v : Set Edge => v ∩ E) := measurable_id.inter measurable_const
  have h₀ := integrable_forced_test p.1 hE (μ := μ)
  have h₁ (e : Edge) := integrable_forced_test p.1 (measurable_insert_edge hE e) (μ := μ)
  have h₂ := integrable_forced_test p.1
    (measurable_insert_edge (measurable_insert_edge hE (p.2 1)) (p.2 0)) (μ := μ)
  simp only [doubleOpening, union_single_edge, union_two_edges, Finset.coe_empty, union_empty,
    integral_const_mul]
  congr 1
  let u₀ (v : Set Edge) := connectionTest p.1 (v ∩ E)
  let u₁ (e : Edge) (v : Set Edge) := connectionTest p.1 (insert e (v ∩ E))
  let u₂ (v : Set Edge) := connectionTest p.1 (insert (p.2 0) (insert (p.2 1) (v ∩ E)))
  change (∫ v, (u₂ - u₁ (p.2 0) - u₁ (p.2 1) + u₀) v ∂μ) =
    (∫ v, u₂ v ∂μ) - (∫ v, u₁ (p.2 0) v ∂μ) - (∫ v, u₁ (p.2 1) v ∂μ) + ∫ v, u₀ v ∂μ
  have i₀ : Integrable u₀ μ := h₀
  have i₁ (e : Edge) : Integrable (u₁ e) μ := h₁ e
  have i₂ : Integrable u₂ μ := h₂
  calc
    _ = (∫ v, (u₂ - u₁ (p.2 0) - u₁ (p.2 1)) v ∂μ) + ∫ v, u₀ v ∂μ :=
      integral_add ((i₂.sub (i₁ (p.2 0))).sub (i₁ (p.2 1))) i₀
    _ = ((∫ v, (u₂ - u₁ (p.2 0)) v ∂μ) - ∫ v, u₁ (p.2 1) v ∂μ) + ∫ v, u₀ v ∂μ :=
      congrArg (fun y : ℝ => y + ∫ v, u₀ v ∂μ)
        (integral_sub (i₂.sub (i₁ (p.2 0))) (i₁ (p.2 1)))
    _ = _ := congrArg (fun y : ℝ => y - (∫ v, u₁ (p.2 1) v ∂μ) + ∫ v, u₀ v ∂μ)
      (integral_sub i₂ (i₁ (p.2 0)))

private theorem box_second_opening_limit {L : ℕ} {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (hbox : ∀ (n R : ℕ) (x : Site) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (boxConfig n ω) x = cluster ω x)
    (p : MarkIndex 2) :
    Tendsto (fun x : ℕ × ℝ => ∫ v, doubleOpening L p (v ∩ boxEdges x.1)
      ∂prodBernoulli (profile L x.2)) (atTop ×ˢ 𝓝 (b : ℝ))
      (𝓝 (∫ v, doubleOpening L p v ∂prodBernoulli (profile L b))) := by
  classical
  have h (F : Finset Edge) := box_connection_limit hbc hc hbox F p.1
  have he : (∫ v, doubleOpening L p v ∂prodBernoulli (profile L b)) =
      ∫ v, doubleOpening L p (v ∩ univ) ∂prodBernoulli (profile L b) :=
    by simp
  rw [he, doubleOpening_test_rewrite]
  simp_rw [doubleOpening_test_rewrite]
  simpa only [inter_univ] using
    ((((h {p.2 0,p.2 1}).sub (h {p.2 0})).sub (h {p.2 1})).add (h ∅)).const_mul
      ((Bridge.boxKernel L (p.2 0) : ℝ) * (Bridge.boxKernel L (p.2 1) : ℝ))

noncomputable def openingCoefficient (L : ℕ) (z : Site) :
    (m : ℕ) → (Fin m → Edge) → Set Edge → ℝ
  | 0, _, v => connectionTest z v
  | m + 1, es, v =>
    (Bridge.boxKernel L (es 0) : ℝ) *
      (openingCoefficient L z m (Fin.tail es) (insert (es 0) v) -
        openingCoefficient L z m (Fin.tail es) v)

theorem openingCoefficient_two (L : ℕ) (p : MarkIndex 2) (v : Set Edge) :
    openingCoefficient L p.1 2 p.2 v = doubleOpening L p v := by
  simp only [openingCoefficient, doubleOpening, Fin.tail, Fin.succ_zero_eq_one]
  rw [insert_comm (p.2 1) (p.2 0)]
  ring

private theorem measurable_openingCoefficient (L : ℕ) (z : Site) (m : ℕ) (es : Fin m → Edge) :
    Measurable (openingCoefficient L z m es) := by
  induction m with
  | zero => exact measurable_connectionTest z
  | succ m ih =>
    exact measurable_const.mul (((ih _).comp (measurable_insert_edge measurable_id _)).sub (ih _))

private theorem openingCoefficient_bound {L : ℕ} (hL : 1 ≤ L) (z : Site) (m : ℕ)
    (es : Fin m → Edge) (v : Set Edge) :
    ‖openingCoefficient L z m es v‖ ≤ (2 * entryJ L) ^ m := by
  have hJ := (entryJ_pos hL).le
  induction m generalizing v with
  | zero => simpa only [openingCoefficient, pow_zero] using connectionTest_norm_le z v
  | succ m ih =>
    have hr : ‖(Bridge.boxKernel L (es 0) : ℝ)‖ ≤ entryJ L := by
      rcases kernel_zero_or_eq L (es 0) with h | h <;> simp [h, Real.norm_of_nonneg hJ, hJ]
    rw [openingCoefficient, norm_mul, pow_succ']
    calc
      _ ≤ entryJ L * ((2 * entryJ L) ^ m + (2 * entryJ L) ^ m) :=
        mul_le_mul hr ((norm_sub_le _ _).trans (add_le_add (ih _ _) (ih _ _)))
          (norm_nonneg _) hJ
      _ = _ := by ring

private noncomputable def boxedValue (L : ℕ) (g : Site → ℝ) (m n : ℕ) (b : ℝ) : ℝ :=
  ∫ v, ∑ z ∈ boxSites n, ∑ es ∈ Fintype.piFinset (fun _ : Fin m => boxEdges n),
    g z * openingCoefficient L z m es (v ∩ boxEdges n) ∂prodBernoulli (profile L b)

private theorem boxedValue_derivative (L : ℕ) (g : Site → ℝ) (m n : ℕ) (b : ℝ≥0) :
    HasDerivWithinAt (boxedValue L g m n) (boxedValue L g (m + 1) n b) (Ici 0) (b : ℝ) := by
  classical
  let E := boxEdges n
  let S := boxSites n
  let G (v : Set Edge) := ∑ z ∈ S, ∑ es ∈ Fintype.piFinset (fun _ : Fin m => E),
    g z * openingCoefficient L z m es v
  have h := cutoff_generator L E G b
  apply h.congr_deriv
  change (∫ v, ∑ e ∈ E, (Bridge.boxKernel L e : ℝ) * (G (insert e (v ∩ E)) - G (v ∩ E))
    ∂prodBernoulli (profile L b)) = _
  apply integral_congr_ae
  filter_upwards with v
  have hπ : Fintype.piFinset (fun _ : Fin (m+1) => E) =
      (E ×ˢ Fintype.piFinset (fun _ : Fin m => E)).map
        (Fin.consEquiv (fun _ => Edge)).toEmbedding := by
    have ht : Fin.tail (fun _ : Fin (m+1) => E) = (fun _ : Fin m => E) := rfl
    simpa only [ht, Finset.filter_true] using Finset.filter_piFinset_eq_map_consEquiv
      (fun _ : Fin (m+1) => E) (fun _ => True)
  change _ = ∑ z ∈ S, ∑ es ∈ Fintype.piFinset (fun _ : Fin (m+1) => E),
    g z * openingCoefficient L z (m+1) es (v ∩ E)
  rw [hπ]
  simp only [Finset.sum_map, Finset.sum_product, Equiv.toEmbedding_apply, Fin.consEquiv_apply,
    openingCoefficient, Fin.cons_zero, Fin.tail_cons, G]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun es hes => ?_
  ring

open Classical in
private theorem boxedValue_eq_tsum {L : ℕ} (hL : 1 ≤ L) (g : Site → ℝ) (m n : ℕ) (b : ℝ) :
    boxedValue L g m n b = ∑' p : MarkIndex m, if inBox n p then g p.1 *
      (∫ v, openingCoefficient L p.1 m p.2 (v ∩ boxEdges n) ∂prodBernoulli (profile L b)) else 0 := by
  classical
  let T := boxSites n ×ˢ Fintype.piFinset (fun _ : Fin m => boxEdges n)
  have hT (p : MarkIndex m) : p ∈ T ↔ inBox n p := by simp [T, inBox, Fintype.mem_piFinset]
  rw [tsum_eq_sum (s := T) (fun p hp => ite_eq_right ((hT p).not.mp hp))]
  rw [Finset.sum_congr rfl fun p hp => ite_eq_left ((hT p).mp hp)]
  unfold boxedValue
  have hep (v : Set Edge) : (∑ z ∈ boxSites n, ∑ es ∈ Fintype.piFinset (fun _ : Fin m => boxEdges n),
      g z * openingCoefficient L z m es (v ∩ boxEdges n)) =
      ∑ p ∈ T, g p.1 * openingCoefficient L p.1 m p.2 (v ∩ boxEdges n) :=
    (Finset.sum_product (boxSites n) (Fintype.piFinset (fun _ : Fin m => boxEdges n))
      (fun p : MarkIndex m => g p.1 * openingCoefficient L p.1 m p.2 (v ∩ boxEdges n))).symm
  simp_rw [hep]
  rw [integral_finsetSum _ (fun p _ => ?_)]
  · simp only [integral_const_mul]
  · apply (integrable_const (‖g p.1‖ * (2 * entryJ L) ^ m)).mono'
      (measurable_const.mul ((measurable_openingCoefficient L p.1 m p.2).comp
        (measurable_id.inter measurable_const))).aestronglyMeasurable
    refine ae_of_all _ fun v => ?_
    change ‖g p.1 * openingCoefficient L p.1 m p.2 (v ∩ boxEdges n)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (openingCoefficient_bound hL _ _ _ _) (norm_nonneg _)

private theorem omega_normalization {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (heq : ∀ c : ℝ≥0, (c : ℝ≥0∞) < criticalIntensity L →
      (∑' z, (sigmaLaw L c z : ℂ) • mFourier z θ).re =
        derivWithin (markedTwoPoint L (fun z => (mFourier z θ).re)) (Ici 0) c /
          (flowG L c * chiReal L c ^ 2))
    (hGd : DifferentiableWithinAt ℝ (flowG L) (Ici 0) (β : ℝ)) {D : ℝ}
    (hD : HasDerivWithinAt
      (derivWithin (markedTwoPoint L (fun z => (mFourier z θ).re)) (Ici 0))
      D (Ici 0) (β : ℝ)) :
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    DifferentiableWithinAt ℝ ω (Ici 0) β ∧
    timeDeriv L ω β =
      D / (flowG L β ^ 2 * chiReal L β ^ 3) - (2 + gRate L β) * ω β := by
  intro ω
  let F := markedTwoPoint L (fun z => (mFourier z θ).re)
  let G := flowG L
  let χ := chiReal L
  let x : ℝ := β
  have hx : x ∈ Ici 0 := β.coe_nonneg
  have hsub : ENNReal.ofReal x < criticalIntensity L := by simpa [x] using hβ
  have hG : 0 < G x := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < χ x := chiReal_pos hsub
  have hden : G x * χ x ^ 2 ≠ 0 := mul_ne_zero hG.ne' (pow_ne_zero _ hχ.ne')
  have hg := (hGd.hasDerivWithinAt.log hG.ne').derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hgr : gRate L x = derivWithin G (Ici 0) x / G x / (G x * χ x) := by
    rw [gRate, timeDeriv_eq _ hx hsub, hg]
  have hχd := (chi_derivative hL hβ).pow 2
  have hd := hD.div (hGd.hasDerivWithinAt.mul hχd) hden
  have hloc : ω =ᶠ[𝓝[Ici 0] x] (fun b => derivWithin F (Ici 0) b / (G b * χ b ^ 2)) := by
    filter_upwards [eventually_subcritical hβ, self_mem_nhdsWithin] with b hb hb0
    simpa only [Real.coe_toNNReal b hb0] using heq b.toNNReal hb
  have hat : ω x = derivWithin F (Ici 0) x / (G x * χ x ^ 2) :=
    heq β hβ
  have hd' := hd.congr_of_eventuallyEq hloc hat
  have hF : derivWithin F (Ici 0) x = ω x * (G x * χ x ^ 2) :=
    ((eq_div_iff hden).mp hat).symm
  refine ⟨hd'.differentiableWithinAt, ?_⟩
  rw [timeDeriv_eq _ hx hsub, hd'.derivWithin (uniqueDiffOn_Ici 0 x hx), hgr]
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  change
    (D * (G x * χ x ^ 2) -
        derivWithin F (Ici 0) x *
          (derivWithin G (Ici 0) x * χ x ^ 2 + G x * (2 * χ x * (G x * χ x ^ 2)))) /
      (G x * χ x ^ 2) ^ 2 / (G x * χ x) = D / (G x ^ 2 * χ x ^ 3) -
        (2 + derivWithin G (Ici 0) x / G x / (G x * χ x)) * ω x
  rw [hF]
  field_simp [hG.ne', hχ.ne']
  ring

abbrev BoxAgreement (L : ℕ) :=
  ∀ (n R : ℕ) (x : Site) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
    (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (boxConfig n ω) x = cluster ω x

@[expose] noncomputable def latticeValue (L : ℕ) (g : Site → ℝ) (m : ℕ) (b : ℝ) : ℝ :=
  ∑' p : MarkIndex m, g p.1 * ∫ v, openingCoefficient L p.1 m p.2 v ∂prodBernoulli (profile L b)

private theorem boxed_value_limit {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (hbox : BoxAgreement L)
    (hM : ∀ k : ℕ, ∫⁻ ω, (cluster ω 0).encard ^ k ∂percolationMeasure L c < ⊤)
    {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) (m : ℕ) (hm : m ≤ 2) :
    Summable (fun p : MarkIndex m => g p.1 * ∫ v, openingCoefficient L p.1 m p.2 v
      ∂prodBernoulli (profile L b)) ∧
    Tendsto (fun x : ℕ × ℝ => boxedValue L g m x.1 x.2) (atTop ×ˢ 𝓝 (b : ℝ))
      (𝓝 (latticeValue L g m b)) := by
  classical
  let H (p : MarkIndex m) := openingCoefficient L p.1 m p.2
  rw [show (fun x : ℕ × ℝ => boxedValue L g m x.1 x.2) =
    fun x => ∑' p : MarkIndex m, if inBox x.1 p then g p.1 *
      (∫ v, H p (v ∩ boxEdges x.1) ∂prodBernoulli (profile L x.2)) else 0 from
        funext fun x => boxedValue_eq_tsum hL g m x.1 x.2]
  apply boxed_sum_limit hL hbc hc hm (hM (2 * m + 1)) hg H
    (pow_nonneg (mul_nonneg (by norm_num) (entryJ_pos hL).le) m) (fun p v => openingCoefficient_bound hL _ _ _ _)
  · intro p v hp
    interval_cases m
    · simp [markEdges] at hp
    · obtain ⟨e, he, hz⟩ := hp
      have h : e = p.2 0 := by simpa [markEdges_one] using he
      simp [H, openingCoefficient, h ▸ hz]
    · obtain ⟨e, he, hz⟩ := hp
      rw [show H p v = doubleOpening L p v from openingCoefficient_two _ _ _]
      rw [markEdges_two, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [doubleOpening, hz]
  · intro p v hp
    interval_cases m
    · have hz : p.1 ∉ Cl v 0 := fun hz =>
        hp ((exploredSites_subset p _).2 ⟨(PercLib.Percolation.Bond.cluster_mono
          Set.subset_union_left 0 hz), fun i => Fin.elim0 i⟩)
      simp [H, openingCoefficient, connectionTest, hz]
    · exact singleOpening_zero_off p v hp
    · rw [show H p v = doubleOpening L p v from openingCoefficient_two _ _ _]
      exact doubleOpening_zero_off p v (by simpa only [markEdges_two] using hp)
  · intro p
    interval_cases m
    · simpa only [H, openingCoefficient, Finset.coe_empty, union_empty] using
        box_connection_limit hbc hc hbox ∅ p.1
    · have he : (∫ v, H p v ∂prodBernoulli (profile L b)) =
          ∫ v, singleOpening L p (v ∩ univ) ∂prodBernoulli (profile L b) := by
        simp [H, openingCoefficient, singleOpening]
      rw [he, opening_test_rewrite]
      simp_rw [show ∀ v, H p v = singleOpening L p v from fun _ => rfl, opening_test_rewrite]
      simpa only [inter_univ] using
        ((box_connection_limit hbc hc hbox {p.2 0} p.1).sub
          (box_connection_limit hbc hc hbox ∅ p.1)).const_mul (Bridge.boxKernel L (p.2 0) : ℝ)
    · simp_rw [H, openingCoefficient_two L p]
      exact box_second_opening_limit hbc hc hbox p

private theorem latticeValue_zero {L : ℕ} (β : ℝ≥0) (g : Site → ℝ) :
    latticeValue L g 0 β = markedTwoPoint L g β := by
  have hmap : Measure.map Bridge.toBondConfig (prodBernoulli (profile L β)) =
      percolationMeasure L β := by
    simpa only [profile, Real.toNNReal_coe, PercLib.Percolation.Bond.law] using
      (Bridge.percolationMeasure_eq_map L β).symm
  classical
  unfold latticeValue markedTwoPoint
  rw [← (Equiv.prodUnique Site (Fin 0 → Edge)).symm.tsum_eq]
  refine tsum_congr fun z => ?_
  have he : (∫ v, connectionTest z v ∂prodBernoulli (profile L β)) =
      (twoPoint L β z).toReal := by
    change _ = (percolationMeasure L β).real {ω | z ∈ cluster ω 0}
    let f := {ω : Bond → Bool | z ∈ cluster ω 0}.indicator (fun _ => (1 : ℝ))
    have hm : Measurable f := measurable_const.indicator (measurableSet_mem_cluster z)
    rw [← hmap, ← integral_indicator_one (measurableSet_mem_cluster z)]
    change _ = ∫ ω, f ω ∂Measure.map Bridge.toBondConfig (prodBernoulli (profile L β))
    rw [integral_map Bridge.measurable_toBondConfig.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [f, connectionTest, Set.indicator_apply, Set.mem_ofPred_eq, Bridge.cluster_toBondConfig]
  rw [show ((Equiv.prodUnique Site (Fin 0 → Edge)).symm z).1 = z from rfl]
  simp only [openingCoefficient, he, mul_comm, Real.toNNReal_coe]

/-- Root-anchored free-box transfer for the first two intensity derivatives of a bounded marked
two-point sum. -/
private theorem markedTwoPoint_box_transfer {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hbox : BoxAgreement L)
    (hM : ∀ c : ℝ≥0, (c : ℝ≥0∞) < criticalIntensity L →
      ∀ k : ℕ, ∫⁻ ω, (cluster ω 0).encard ^ k ∂percolationMeasure L c < ⊤)
    {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) :
    HasDerivWithinAt (markedTwoPoint L g) (latticeValue L g 1 β) (Ici 0) (β : ℝ) ∧
    HasDerivWithinAt (latticeValue L g 1) (latticeValue L g 2 β) (Ici 0) (β : ℝ) := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hbc' : β < c := ENNReal.coe_lt_coe.mp hbc
  let S := Ico (0 : ℝ) c
  have hbS : (β : ℝ) ∈ S := ⟨β.coe_nonneg, hbc'⟩
  have hs : S =ᶠ[𝓝 (β : ℝ)] Ici 0 := by
    filter_upwards [Iio_mem_nhds (show (β : ℝ) < c from hbc')] with x hx
    exact and_iff_left hx
  have hlim (m : ℕ) (hm : m ≤ 2) (x : ℝ) (hx : x ∈ S) :
      Tendsto (fun n : ℕ => boxedValue L g m n x) atTop (𝓝 (latticeValue L g m x)) := by
    have hxc : x.toNNReal < c := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx.1]
      exact hx.2
    have ht := (boxed_value_limit hL hxc hc hbox (hM c hc) hg m hm).2
    rw [Real.coe_toNNReal _ hx.1] at ht
    have he : Tendsto (fun n : ℕ => (n,x)) atTop (atTop ×ˢ 𝓝 x) :=
      tendsto_id.prodMk tendsto_const_nhds
    have hh := ht.comp he
    exact hh
  have hfinite (m n : ℕ) (x : ℝ) (hx : x ∈ S) :
      HasDerivWithinAt (boxedValue L g m n) (boxedValue L g (m+1) n x) S x := by
    have h := boxedValue_derivative L g m n x.toNNReal
    rw [Real.coe_toNNReal _ hx.1] at h
    exact h.mono Ico_subset_Ici_self
  have hdiff (m : ℕ) (hm : m+1 ≤ 2) :
      HasDerivWithinAt (latticeValue L g m) (latticeValue L g (m+1) β) (Ici 0) (β : ℝ) := by
    have h := derivative_limit S (convex_Ico _ _) β hbS (fun n => boxedValue L g m n)
      (fun n => boxedValue L g (m+1) n) (latticeValue L g m) _
      (hfinite m) (hlim m (by omega))
      ((boxed_value_limit hL hbc' hc hbox (hM c hc) hg _ hm).2.mono_left
        (Filter.prod_mono le_rfl nhdsWithin_le_nhds))
    exact h.congr_set hs
  refine ⟨(hdiff 0 (by omega)).congr_of_eventuallyEq ?_
    (latticeValue_zero β g).symm, hdiff 1 (by omega)⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simpa only [Real.coe_toNNReal _ hx] using (latticeValue_zero x.toNNReal g).symm

abbrev MomentBounds (L : ℕ) :=
  ∀ c : ℝ≥0, (c : ℝ≥0∞) < criticalIntensity L →
    ∀ k : ℕ, ∫⁻ ω, (cluster ω 0).encard ^ k ∂percolationMeasure L c < ⊤

theorem first_fourier_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hbox : BoxAgreement L)
    (hM : MomentBounds L) (θ : UnitAddTorus (Fin 6)) :
    let ω := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    HasDerivWithinAt (markedTwoPoint L (fun z => (mFourier z θ).re))
      (ω * (flowG L β * chiReal L β ^ 2)) (Ici 0) (β : ℝ) := by
  classical
  intro ω
  let a (p : MarkIndex 1) := ∫ v, openingCoefficient L p.1 1 p.2 v ∂prodBernoulli (profile L β)
  let k (z : Site) := ∑' es, a (z,es)
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have ha : Summable a := by
    simpa only [a, one_mul] using (boxed_value_limit hL (ENNReal.coe_lt_coe.mp hbc) hc hbox
      (hM c hc) (g := fun _ => 1) (fun _ => norm_one.le) 1 (by omega)).1
  have hk : Summable k := ha.prod
  have hsum {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) :
      latticeValue L g 1 β = ∑' z, k z * g z := by
    have hp : Summable (fun p : MarkIndex 1 => g p.1 * a p) :=
      Summable.of_norm_bounded ha.norm fun p => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hg _)
    unfold latticeValue
    rw [hp.tsum_prod]
    exact tsum_congr fun z => by simp only [k, a, tsum_mul_left, mul_comm]
  let d := flowG L β * chiReal L β ^ 2
  have hd : 0 < d := mul_pos (Auxiliary243.flowG_pos hL hβ)
    (sq_pos_of_pos (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)))
  have hpoint (z : Site) : sigmaLaw L β z = k z / d := by
    let g : Site → ℝ := fun x => if x = z then 1 else 0
    have hg (x : Site) : ‖g x‖ ≤ 1 := by by_cases h : x = z <;> simp [g, h]
    have h := (markedTwoPoint_box_transfer hL hβ hbox hM hg).1.derivWithin
      (uniqueDiffOn_Ici 0 _ β.coe_nonneg)
    rw [hsum hg] at h
    have hg' (f : Site → ℝ) : ∑' x, f x * g x = f z := by simp [g, mul_ite]
    have he : markedTwoPoint L g = fun b : ℝ => (twoPoint L b.toNNReal z).toReal :=
      funext fun b => hg' _
    rw [he, hg'] at h
    unfold sigmaLaw d
    rw [h]
  have hω : Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) := by
    refine Summable.of_norm_bounded (hk.norm.div_const d) fun z => ?_
    rw [smul_eq_mul, norm_mul, Complex.norm_real, hpoint, norm_div, Real.norm_of_nonneg hd.le]
    exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hd.le) (Auxiliary23.norm_mFourier_apply_le θ z)
  refine ⟨hω, ?_⟩
  have hg (z : Site) : ‖(mFourier z θ).re‖ ≤ 1 := Auxiliary23.abs_re_mFourier_le θ z
  have h := (markedTwoPoint_box_transfer hL hβ hbox hM hg).1
  change HasDerivWithinAt _ (ω * d) _ _
  rw [hsum hg] at h
  convert h using 1
  dsimp only [ω]
  rw [Complex.re_tsum hω]
  simp_rw [smul_eq_mul, Complex.re_ofReal_mul, hpoint, div_mul_eq_mul_div]
  rw [tsum_div_const, div_mul_cancel₀ _ hd.ne']

theorem phi_first_evolution {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hbox : BoxAgreement L) (hM : MomentBounds L)
    (θ : UnitAddTorus (Fin 6)) :
    DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Ici 0) (β : ℝ) ∧
    timeDeriv L (fun b : ℝ => phi L b.toNNReal θ) β =
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re - phi L β θ := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  let ω := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re
  let F := markedTwoPoint L (fun z => (mFourier z θ).re)
  have hd := (first_fourier_derivative hL hβ hbox hM θ).2.div (chi_derivative hL hβ) hχ.ne'
  have he (b : ℝ) (hbs : (b.toNNReal : ℝ≥0∞) < criticalIntensity L) :
      phi L b.toNNReal θ = F b / chiReal L b := by
    rw [Auxiliary23.phi_eq_tsum hbs, chiReal_coe, chiReal]
    rfl
  have hAt : phi L β θ = F β / chiReal L β := by
    simpa only [Real.toNNReal_coe] using he β (by simpa using hβ)
  have hval : F β = phi L β θ * chiReal L β := (div_eq_iff hχ.ne').mp hAt.symm
  have hd' : HasDerivWithinAt (fun b : ℝ => phi L b.toNNReal θ) _ (Ici 0) (β : ℝ) :=
    hd.congr_of_eventuallyEq ((eventually_subcritical hβ).mono he)
      ((congrArg (fun q : ℝ≥0 => phi L q θ) Real.toNNReal_coe).trans hAt)
  refine ⟨hd'.differentiableWithinAt, ?_⟩
  rw [timeDeriv_eq _ β.coe_nonneg hb, hd'.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
  change ((ω * (flowG L β * chiReal L β ^ 2)) * chiReal L β -
    F β * (flowG L β * chiReal L β ^ 2)) / chiReal L β ^ 2 /
      (flowG L β * chiReal L β) = ω - phi L β θ
  rw [hval]
  field_simp

open Classical in
theorem second_opening_pair (L : ℕ) (z a b c d : Site) (v : Set Edge) :
    let A := Cl v a
    let B := Cl v b
    let C := Cl v c
    let D := Cl v d
    let K := Cl v 0
    let Z := Cl v z
    doubleOpening L (z, ![s(a,b),s(c,d)]) v =
      (interaction L (b-a) * interaction L (d-c)) *
        (if K = Z then 0 else
          ((if ((A = K ∧ B = C ∧ D = Z ∧ B ≠ K ∧ B ≠ Z) ∨ (A = K ∧ B = D ∧ C = Z ∧ B ≠ K ∧ B ≠ Z) ∨ (B = K ∧ A = C ∧ D = Z ∧ A ≠ K ∧ A ≠ Z) ∨ (B = K ∧ A = D ∧ C = Z ∧ A ≠ K ∧ A ≠ Z)) then 1 else 0) + (if ((C = K ∧ D = A ∧ B = Z ∧ D ≠ K ∧ D ≠ Z) ∨ (C = K ∧ D = B ∧ A = Z ∧ D ≠ K ∧ D ≠ Z) ∨ (D = K ∧ C = A ∧ B = Z ∧ C ≠ K ∧ C ≠ Z) ∨ (D = K ∧ C = B ∧ A = Z ∧ C ≠ K ∧ C ≠ Z)) then 1 else 0) -
            (if ((K = A ∧ Z = B) ∨ (K = B ∧ Z = A)) ∧ ((K = C ∧ Z = D) ∨ (K = D ∧ Z = C)) then 1 else 0))) := by
  dsimp only
  simp only [doubleOpening, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bridge.coe_boxKernel_mk]
  have htest (w : Set Edge) {P : Prop} (hP : z ∈ Cl w 0 ↔ P) :
      connectionTest z w = (if P then (1 : ℝ) else 0) := if_congr hP rfl rfl
  by_cases h : Cl v 0 = Cl v z
  · have hz : z ∈ Cl v 0 := (cluster_label_iff v 0 z).2 h
    have h₁ := PercLib.Percolation.Bond.cluster_mono (subset_insert s(a,b) v) 0 hz
    have h₂ := PercLib.Percolation.Bond.cluster_mono (subset_insert s(c,d) v) 0 hz
    have h₃ := PercLib.Percolation.Bond.cluster_mono (subset_insert s(a,b) (insert s(c,d) v)) 0 h₂
    rw [htest _ (iff_true_intro hz), htest _ (iff_true_intro h₁),
      htest _ (iff_true_intro h₂), htest _ (iff_true_intro h₃)]
    norm_num [h]
  · have hb : z ∈ Cl (insert s(a,b) (insert s(c,d) v)) 0 ↔
        ((Cl v 0) = (Cl v z) ∨ (((Cl v 0) = (Cl v a) ∧ (Cl v z) = (Cl v b)) ∨ ((Cl v 0) = (Cl v b) ∧ (Cl v z) = (Cl v a)))) ∨
        (((Cl v 0) = (Cl v c) ∨ (((Cl v 0) = (Cl v a) ∧ (Cl v c) = (Cl v b)) ∨ ((Cl v 0) = (Cl v b) ∧ (Cl v c) = (Cl v a)))) ∧
          ((Cl v z) = (Cl v d) ∨ (((Cl v z) = (Cl v a) ∧ (Cl v d) = (Cl v b)) ∨ ((Cl v z) = (Cl v b) ∧ (Cl v d) = (Cl v a))))) ∨
        (((Cl v 0) = (Cl v d) ∨ (((Cl v 0) = (Cl v a) ∧ (Cl v d) = (Cl v b)) ∨ ((Cl v 0) = (Cl v b) ∧ (Cl v d) = (Cl v a)))) ∧
          ((Cl v z) = (Cl v c) ∨ (((Cl v z) = (Cl v a) ∧ (Cl v c) = (Cl v b)) ∨ ((Cl v z) = (Cl v b) ∧ (Cl v c) = (Cl v a))))) := by
      rw [insert_comm s(a,b) s(c,d) v, cluster_after_open_iff]
      simp only [← cluster_label_iff (insert s(a,b) v),
        cluster_after_open_iff]
    rw [htest _ hb, htest _ (cluster_after_open_iff v 0 z a b),
      htest _ (cluster_after_open_iff v 0 z c d), htest _ (cluster_label_iff v 0 z)]
    simp only [ite_eq_right h, add_zero]
    congr 1
    have he := second_label_increment (a := Cl v a) (b := Cl v b) (c := Cl v c) (d := Cl v d) h
    convert he using 5

theorem omega_flow_from_box {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hbox : BoxAgreement L) (hM : MomentBounds L)
    (θ : UnitAddTorus (Fin 6))
    (hGd : DifferentiableWithinAt ℝ (flowG L) (Ici 0) (β : ℝ)) :
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    DifferentiableWithinAt ℝ ω (Ici 0) β ∧
    timeDeriv L ω β =
      latticeValue L (fun z => (mFourier z θ).re) 2 β /
        (flowG L β ^ 2 * chiReal L β ^ 3) - (2 + gRate L β) * ω β := by
  have he (c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L) :
      (∑' z, (sigmaLaw L c z : ℂ) • mFourier z θ).re =
        derivWithin (markedTwoPoint L (fun z => (mFourier z θ).re)) (Ici 0) c /
          (flowG L c * chiReal L c ^ 2) := by
    have hG := Auxiliary243.flowG_pos hL hc
    have hχ : 0 < chiReal L c := chiReal_pos (by simpa using hc)
    rw [(first_fourier_derivative hL hc hbox hM θ).2.derivWithin
      (uniqueDiffOn_Ici 0 _ c.coe_nonneg), mul_div_cancel_right₀ _
        (mul_ne_zero hG.ne' (pow_ne_zero _ hχ.ne'))]
  have hg (z : Site) : ‖(mFourier z θ).re‖ ≤ 1 := Auxiliary23.abs_re_mFourier_le θ z
  have h := (markedTwoPoint_box_transfer hL hβ hbox hM hg).2
  apply omega_normalization hL hβ θ he hGd
  refine h.congr_of_eventuallyEq ?_ ((markedTwoPoint_box_transfer hL hβ hbox hM hg).1.derivWithin
    (uniqueDiffOn_Ici 0 _ β.coe_nonneg))
  filter_upwards [eventually_subcritical hβ, self_mem_nhdsWithin] with x hx hx0
  simpa only [Real.coe_toNNReal x hx0] using
    (markedTwoPoint_box_transfer hL hx hbox hM hg).1.derivWithin
      (uniqueDiffOn_Ici 0 _ x.toNNReal.coe_nonneg)

theorem marked_mass_eq_chi (L : ℕ) (x : ℝ) :
    markedTwoPoint L (fun _ => 1) x = chiReal L x := by
  unfold markedTwoPoint chiReal
  simp only [mul_one]
  rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L x.toNNReal), tsum_twoPoint]

theorem differentiable_flowG_from_box {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hbox : BoxAgreement L) (hM : MomentBounds L) :
    DifferentiableWithinAt ℝ (flowG L) (Ici 0) (β : ℝ) := by
  let g : Site → ℝ := fun _ => 1
  have hg (z : Site) : ‖g z‖ ≤ 1 := norm_one.le
  have he (c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L) :
      flowG L c = latticeValue L g 1 c / chiReal L c ^ 2 := by
    have h := (markedTwoPoint_box_transfer hL hc hbox hM hg).1.congr_of_eventuallyEq
      (Eventually.of_forall fun x => (marked_mass_eq_chi L x).symm)
      (marked_mass_eq_chi L c).symm
    rw [flowG, h.derivWithin (uniqueDiffOn_Ici 0 _ c.coe_nonneg)]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hd := (markedTwoPoint_box_transfer hL hβ hbox hM hg).2.div
    (chi_derivative hL hβ |>.pow 2) (pow_ne_zero _ hχ.ne')
  apply (hd.congr_of_eventuallyEq ?_ (he β hβ)).differentiableWithinAt
  filter_upwards [eventually_subcritical hβ, self_mem_nhdsWithin] with x hx hx0
  change flowG L x = latticeValue L g 1 x / chiReal L x ^ 2
  simpa only [Real.coe_toNNReal x hx0] using he x.toNNReal hx

end Z6.Auxiliary1217
