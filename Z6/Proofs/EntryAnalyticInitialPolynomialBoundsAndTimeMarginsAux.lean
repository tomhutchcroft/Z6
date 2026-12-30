module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.PeelingActualContactPathsAux
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
import Z6.External.YoungConvolution
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Foundations.RootedLaw
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.Rerooting
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Evolution.DeficitPositivityAux
import Z6.Bridge.Law
import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-!
# Resolving the contacts in a marked cycle

We control the Fourier sum and its derivatives by positive tests on the incoming and outgoing
contact of each vertex. Successive exploration bounds each test by a convolution kernel. The
remaining loop needs three factors of the two-point function for Young's inequality.
-/

@[expose] public section
open Classical MeasureTheory Filter UnitAddTorus Set
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
namespace Z6.Auxiliary1055
abbrev Site := Fin 6 → ℤ
abbrev Space := EuclideanSpace ℝ (Fin 6)
abbrev Config := Bond → Bool
abbrev Shape := Finset Site
abbrev Tuple (n : ℕ) := Fin n → Shape
variable {L : ℕ} {β : ℝ≥0}
abbrev Kernel := Site → ℝ≥0∞
abbrev Pair := Site × Site
abbrev Test := Site → Site → Set Site → ℝ≥0∞
/-- An extended-real majorant for the first three derivative norms. -/
private def Controls (f : Space → ℂ) (a : ℝ≥0∞) : Prop :=
  a ≠ ⊤ → ContDiff ℝ 2 f ∧ ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k f x‖ₑ ≤ a

variable {f : Space → ℂ} {a b : ℝ≥0∞}

private theorem Controls.mono (hf : Controls f a) (hab : a ≤ b) : Controls f b := by
  intro hb
  obtain ⟨h, h'⟩ := hf (ne_top_of_le_ne_top hb hab)
  exact ⟨h, fun k hk x => (h' k hk x).trans hab⟩

private theorem Controls.val (hf : Controls f a) (x : Space) : ‖f x‖ₑ ≤ a := by
  by_cases ha : a = ⊤
  · simp [ha]
  simpa only [← ofReal_norm, norm_iteratedFDeriv_zero] using (hf ha).2 0 (by decide) x

private theorem Controls.scale (hf : Controls f a) (z : ℂ) :
    Controls (fun x => z * f x) (‖z‖ₑ * a) := by
  intro h
  by_cases hz : z = 0
  · simp only [hz, zero_mul]
    refine ⟨contDiff_const, fun k hk x => ?_⟩
    simp
  have ha : a ≠ ⊤ := by
    rintro rfl
    exact h (ENNReal.mul_top (by simpa using hz))
  obtain ⟨hd, hm⟩ := hf ha
  refine ⟨contDiff_const.mul hd, fun k hk x => ?_⟩
  change ‖iteratedFDeriv ℝ k (z • f) x‖ₑ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hd.contDiffAt.of_le (by exact_mod_cast hk)), eNorm_smul]
  exact mul_le_mul_right (hm k hk x) _

private theorem controls_tsum {ι : Type*} {F : ι → Space → ℂ} {m : ι → ℝ≥0∞}
    (h : ∀ i, Controls (F i) (m i)) :
    Controls (fun x => ∑' i, F i x) (∑' i, m i) := by
  intro ht
  have hi (i) := h i (ENNReal.lt_top_of_tsum_ne_top ht i).ne
  have hd (i) : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (F i) := (hi i).1
  have hs (_ : ℕ) (_ : True) := ENNReal.summable_toReal ht
  have hm (k : ℕ) (i : ι) (x : Space) (hk : (k : ℕ∞) ≤ 2) :
      ‖iteratedFDeriv ℝ k (F i) x‖ ≤ (m i).toReal := by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono (ENNReal.lt_top_of_tsum_ne_top ht i).ne
      ((hi i).2 k (by exact_mod_cast hk) x)
  refine ⟨contDiff_tsum hd (fun k _ => hs k trivial) hm, fun k hk x => ?_⟩
  rw [iteratedFDeriv_tsum_apply hd (fun j _ => hs j trivial) hm (by exact_mod_cast hk)]
  exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i => (hi i).2 k hk x)

noncomputable def cost (z : Site) : ℝ≥0∞ := 1 + ‖latticeEuclid z‖ₑ ^ 2

private theorem phase (z : Site) : Controls (fun x => F16.latticePhase x z) (cost z) := by
  let v := latticeEuclid z
  let l : Space →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM.comp (innerSL ℝ v)
  let g := fun x => Complex.exp (l x)
  have he : (fun x => F16.latticePhase x z) = g := by
    funext x
    simp [g, l, v, F16.latticePhase, real_inner_comm x]
  have hl : ‖l‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa [l] using norm_inner_le_norm (𝕜 := ℝ) v x
  have hg (x) : ‖g x‖ = 1 := by simp [g, l, Complex.norm_exp]
  have hd (x) : HasFDerivAt g (g x • l) x := (l.hasFDerivAt).cexp
  have hd' : fderiv ℝ g = fun x => g x • l := funext fun x => (hd x).fderiv
  rw [he]
  intro _
  refine ⟨l.contDiff.cexp, fun k hk x => ?_⟩
  rw [← ofReal_norm, cost, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ 1 + ‖v‖ ^ 2
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, hg]; simp
  · rw [norm_iteratedFDeriv_one, hd', norm_smul, hg]; nlinarith [sq_nonneg (‖v‖ - 1)]
  · rw [← norm_iteratedFDeriv_fderiv, hd', norm_iteratedFDeriv_one,
      ((hd x).smul_const l).fderiv]
    apply le_trans (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ ‖v‖ ^ 2 by positivity) ?_)
      (by simp)
    intro y
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, smul_apply,
      norm_smul, hg, one_mul, sq, mul_right_comm]
    exact mul_le_mul ((l.le_opNorm y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
      hl (norm_nonneg _) (by positivity)

private theorem Controls.curvature (hf : Controls f a) (ha : a ≠ ⊤) :
    |(Laplacian.laplacian f 0).re| ≤ 6 * a.toReal := by
  let e := EuclideanSpace.basisFun (Fin 6) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have h := ENNReal.toReal_mono ha ((hf ha).2 2 le_rfl 0)
  rw [toReal_eNorm] at h
  apply le_trans (b := ∑ _i : Fin 6, a.toReal) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  exact ((iteratedFDeriv ℝ 2 f 0).le_opNorm ![e i, e i]).trans
    (by simpa [Fin.prod_univ_two] using h)

variable {n : ℕ} [NeZero n]

private def shapes (A : Tuple n) : Fin n → Set Site := fun j => A j

private def event (A : Tuple n) : Set Config := {ω | shapes A ∈ cycleTuples n ω (cluster ω 0)}

private theorem event_meas (A : Tuple n) : MeasurableSet (event A) := by
  have he : event A = (⋂ j, ⋃ x : Site, {ω | cluster ω x = shapes A j}) ∩
      ({_ω : Config | Function.Injective (shapes A)} ∩ {ω | cluster ω 0 = shapes A 0}) := by
    ext ω
    simp [event, cycleTuples, clusters, eq_comm]
  rw [he]
  exact (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun x =>
    measurableSet_cluster_eq x _).inter ((MeasurableSet.const _).inter (measurableSet_cluster_eq 0 _))

private abbrev tuples (n : ℕ) [NeZero n] (ω : Config) :=
  {A : Tuple n // shapes A ∈ cycleTuples n ω (cluster ω 0)}

private noncomputable def positive (L : ℕ) (β : ℝ≥0) (w : Tuple n → ℝ≥0∞) :=
  ∫⁻ ω, (∑' A : tuples n ω, w A.val) / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β

private theorem positive_eq (L : ℕ) (β : ℝ≥0) (w : Tuple n → ℝ≥0∞) :
    positive L β w = ∑' A, percolationMeasure L β (event A) * (w A / (A 0).card) := by
  let g := fun (A : Tuple n) => (event A).indicator (fun _ => w A / (A 0).card)
  have h (ω : Config) : (∑' A : tuples n ω, w A.val) / ((cluster ω 0).encard : ℝ≥0∞) =
      ∑' A, g A ω := by
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    change (∑' A : {A : Tuple n | ω ∈ event A}, w A.val * _) = _
    rw [tsum_subtype _ (fun A => w A * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)]
    apply tsum_congr
    intro A
    by_cases hm : ω ∈ event A
    · have he : (A 0 : Set Site) = cluster ω 0 := hm.2.2
      simp [g, hm, ← he, div_eq_mul_inv]
    · simp [g, hm]
  unfold positive
  simp_rw [h]
  rw [lintegral_tsum fun A => (measurable_const.indicator (event_meas A)).aemeasurable]
  exact tsum_congr fun A => by rw [lintegral_indicator_const (event_meas A), mul_comm]

private theorem scalar_norm (t : ℝ≥0∞) : ‖(t.toReal : ℂ)‖ₑ ≤ t := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private theorem Controls.scaleReal (hf : Controls f a) (t : ℝ≥0∞) :
    Controls (fun x => (t.toReal : ℂ) * f x) (t * a) :=
  (hf.scale _).mono (mul_le_mul_left (scalar_norm _) _)

private noncomputable def average (L : ℕ) (β : ℝ≥0) (F : Tuple n → Space → ℂ) (x : Space) :=
  ∫ ω, (∑' A : tuples n ω, F A.val x) / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)
    ∂percolationMeasure L β

private theorem controls_average (L : ℕ) (β : ℝ≥0) {F : Tuple n → Space → ℂ}
    {m : Tuple n → ℝ≥0∞} (h : ∀ A, Controls (F A) (m A)) :
    Controls (average L β F) (positive L β m) := by
  let μ := percolationMeasure L β
  let c := fun A : Tuple n => ((A 0).card : ℝ≥0∞)⁻¹
  let g := fun (A : Tuple n) x => ((c A).toReal : ℂ) * F A x
  let p := fun A : Tuple n => μ (event A)
  have hg (A) : Controls (g A) (c A * m A) := (h A).scaleReal _
  rw [positive_eq]
  simp_rw [show ∀ u v : ℝ≥0∞, u / v = v⁻¹ * u from fun u v => by rw [div_eq_mul_inv, mul_comm]]
  intro ht
  have he : average L β F = fun x => ∑' A, ((p A).toReal : ℂ) * g A x := by
    funext x
    let G := fun A : Tuple n => (event A).indicator (fun _ => g A x)
    have ee (ω : Config) : (∑' A : tuples n ω, F A.val x) /
        (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) = ∑' A, G A ω := by
      rw [← tsum_div_const]
      change (∑' A : {A : Tuple n | ω ∈ event A}, F A.val x / _) = _
      rw [tsum_subtype _ (fun A => F A x / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ))]
      apply tsum_congr
      intro A
      by_cases hm : ω ∈ event A
      · have he' : (A 0 : Set Site) = cluster ω 0 := hm.2.2
        simp [G, hm, ← he', g, c, div_eq_inv_mul]
      · simp [G, hm]
    have hfin : ∑' A, ∫⁻ ω, ‖G A ω‖ₑ ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ht (tsum_le_tsum fun A => ?_)
      simp only [G, eNorm_indicator_eq_indicator_eNorm, lintegral_indicator_const (event_meas A)]
      rw [mul_comm]
      exact mul_le_mul_right ((hg A).val x) _
    unfold average
    simp_rw [ee]
    rw [integral_tsum (f := G) (fun A =>
      (measurable_const.indicator (event_meas A)).aestronglyMeasurable) hfin]
    exact tsum_congr fun A => by
      rw [integral_indicator_const _ (event_meas A), Complex.real_smul]
      rfl
  rw [he]
  exact controls_tsum (fun A => (hg A).scaleReal (p A)) ht

private noncomputable def asTuple {ω : Config} (A : tuples n ω) : cycleTuples n ω (cluster ω 0) :=
  ⟨shapes A.val, A.property⟩

private theorem tuple_equiv {ω : Config} (hω : ∀ x, (cluster ω x).Finite) :
    Function.Bijective (asTuple (n := n) (ω := ω)) := by
  refine ⟨fun A B h => Subtype.ext <| funext fun i =>
    Finset.coe_injective (congrFun (congrArg Subtype.val h) i), fun A => ?_⟩
  have ha (i) : (A.val i).Finite := by
    obtain ⟨x, hx⟩ := A.property.1 i
    exact hx ▸ hω x
  let B := fun i => (ha i).toFinset
  have he : shapes B = A.val := funext fun i => (ha i).coe_toFinset
  exact ⟨⟨B, he.symm ▸ A.property⟩, Subtype.ext he⟩
private theorem touches (A : Tuple n) (ω η : Config) (h : ∀ e : Bond,
    (∃ x ∈ pathUnion A, x ∈ e.val) → ω e = η e) (hω : ω ∈ event A) : η ∈ event A := by
  have eq (i : Fin n) (x : Site) (hx : cluster ω x = shapes A i) :
      cluster η x = shapes A i := by
    have hx' : x ∈ shapes A i := hx ▸ mem_cluster_self ω x
    exact (Auxiliary59.cluster_eq_of_agree_touching (A i) x hx' ω η fun e ⟨a, ha, he⟩ =>
      h e ⟨a, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩, he⟩).mp hx
  refine ⟨fun i => ?_, hω.2.1, (eq 0 0 hω.2.2.symm).symm⟩
  obtain ⟨x, hx⟩ := hω.1 i
  exact ⟨x, eq i x hx⟩

private theorem last_event {m : ℕ} {A : Tuple (m+1)} {B : Shape} {ω : Config}
    (h : ω ∈ event (Fin.snoc A B)) {u : Site} (hu : u ∈ B) :
    ω ∈ event A ∧ cluster (closeAt (pathUnion A) ω) u = (B : Set Site) := by
  have ha (i : Fin (m+1)) : shapes A i ∈ clusters ω := by
    simpa [shapes] using h.1 i.castSucc
  have hb : (B : Set Site) ∈ clusters ω := by
    simpa [shapes] using h.1 (Fin.last _)
  have hz : shapes A 0 = cluster ω 0 := by
    have he := h.2.2
    rw [← Fin.castSucc_zero] at he
    simpa [shapes] using he
  refine ⟨⟨ha, fun i j hij => Fin.castSucc_injective _ (h.2.1
    (show shapes (Fin.snoc A B) i.castSucc = shapes (Fin.snoc A B) j.castSucc by
      simpa [shapes] using hij)), hz⟩, ?_⟩
  have hd : Disjoint B (pathUnion A) := by
    refine Finset.disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy'
    obtain ⟨x, hx⟩ := ha i
    obtain ⟨z, hz'⟩ := hb
    have he : shapes A i = B := hx.symm.trans (((cluster_eq_of_mem
      (show y ∈ cluster ω x from hx ▸ hi)).symm.trans
      (cluster_eq_of_mem (show y ∈ cluster ω z from hz' ▸ hy))).trans hz')
    exact Fin.castSucc_ne_last i (h.2.1 (by simpa [shapes] using he))
  obtain ⟨x,hx⟩ := hb
  have he : cluster ω u = B := (cluster_eq_of_mem (show u ∈ cluster ω x from hx ▸ hu)).trans hx
  apply le_antisymm ((cluster_mono (Auxiliary13.closeAt_le _ _) u).trans he.le)
  rw [← he]
  intro y hy
  change Relation.ReflTransGen _ u y at hy ⊢
  induction hy with
  | refl => exact .refl
  | @tail a b h₁ hab ih =>
    obtain ⟨hne, he'⟩ := hab
    refine ih.tail ⟨hne, ?_⟩
    rw [closeAt, ite_eq_right]
    · exact he'
    rintro ⟨c, hc, hc'⟩
    apply Finset.disjoint_left.mp hd _ hc
    change c ∈ (B : Set Site)
    rw [← he]
    rcases Sym2.mem_iff.mp hc' with rfl | rfl
    · exact h₁
    · exact h₁.tail ⟨hne, he'⟩

noncomputable def links (A B : Set Site) (f : Kernel) :=
  ∑' x : A, ∑' y : B, f (y.val - x.val)

private theorem cycle_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin n → ℕ) :
    cycleSum L β n a = positive L β (fun A =>
      cycleWeight L (shapes A) * ∏ i, ((A i).card : ℝ≥0∞) ^ a i) := by
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  rw [← (Equiv.ofBijective _ (tuple_equiv (n := n) hω)).tsum_eq]
  simp only [Equiv.ofBijective_apply, asTuple, shapes, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe]

private noncomputable def cycleCost (L : ℕ) (β : ℝ≥0) (i : Fin n) :=
  positive L β fun A : Tuple n => cycleWeight L (shapes A) * links (A 0) (A i) cost

private theorem cycle_control (hb : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin n) :
    Controls (phasedCycleSum L β n i) (cycleCost L β i) := by
  let F (A : Tuple n) (k : Space) :=
    ((cycleWeight L (shapes A)).toReal : ℂ) * ∑' x : (A 0 : Set Site), ∑' y : (A i : Set Site),
      F16.latticePhase k (y.val - x.val)
  have he : phasedCycleSum L β n i = average L β F := by
    funext k
    unfold phasedCycleSum rootBracketComplex average
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    rw [← (Equiv.ofBijective _ (tuple_equiv (n := n) hω)).tsum_eq]
    rfl
  rw [he]
  refine controls_average L β (F := F) (m := fun A => cycleWeight L (shapes A) *
    links (A 0) (A i) cost) fun A => ?_
  have h (x : Site) := controls_tsum (ι := (A i : Set Site))
    (fun y => phase (y.val - x))
  exact (controls_tsum fun x : (A 0 : Set Site) => h x.val).scaleReal _

noncomputable def evalT (v : Test) (K : Set Site) (p : Pair) :=
  if p.1 ∈ K ∧ p.2 ∈ K then v p.1 p.2 K else 0
noncomputable def mean (L : ℕ) (β : ℝ≥0) (v : Test) (z : Site) :=
  ∫⁻ ω, evalT v (cluster ω 0) (0,z) ∂percolationMeasure L β
def Valid (v : Test) : Prop :=
  (∀ x y, Monotone (v x y)) ∧ ∀ x y z K, v (x+z) (y+z) ((· + z) '' K) = v x y K
private theorem eval_shift {v : Test} (hv : Valid v) (x y z : Site) (K : Set Site) :
    evalT v ((· + z) '' K) (x+z,y+z) = evalT v K (x,y) := by
  simp only [evalT, hv.2, (add_left_injective z).mem_set_image]

private theorem peel (L : ℕ) (β : ℝ≥0) {v : Test} (hv : Valid v) {m : ℕ} (A : Tuple (m+1)) (u y : Site) :
    ∑' B : Shape, percolationMeasure L β (event (Fin.snoc A B)) * evalT v B (u,y) ≤
      percolationMeasure L β (event A) * mean L β v (y-u) := by
  let μ := percolationMeasure L β
  let c := fun ω => cluster (closeAt (pathUnion A) ω) u
  let D := {e : Bond | ∃ x ∈ pathUnion A, x ∈ e.val}
  let V (B : Shape) := {ω | c ω = (B : Set Site)}
  have hm (B : Shape) : MeasurableSet (V B) := (measurable_clusterOff (pathUnion A) u)
    (measurableSet_singleton (B : Set Site))
  have hp (B : Shape) : μ (event (Fin.snoc A B)) * evalT v B (u,y) ≤
      μ (event A) * (μ (V B) * evalT v B (u,y)) := by
    rw [← mul_assoc]; unfold evalT; split_ifs with h
    · apply mul_le_mul_left
      refine (measure_mono (show event (Fin.snoc A B) ⊆ event A ∩ V B from
        fun _ hw => last_event hw h.1)).trans_eq ?_
      apply Auxiliary218.indep_percolation L β (disjoint_compl_right (a := D)) (event_meas A) (hm B)
      · exact fun ω η h => ⟨touches A ω η h, touches A η ω fun e he => (h e he).symm⟩
      · intro ω η h
        have hcl : closeAt (pathUnion A) ω = closeAt (pathUnion A) η := by
          funext e; simp only [closeAt]; split_ifs with ht
          · rfl
          exact h e ht
        simp only [V, c, mem_ofPred_eq, hcl]
    simp
  refine (tsum_le_tsum hp).trans ?_
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  have he : mean L β v (y-u) = ∫⁻ ω, evalT v (cluster ω u) (u,y) ∂μ := by
    have hh := lintegral_cluster_add L β 0 u (fun K => evalT v K (u,y))
    rw [zero_add] at hh
    rw [hh]
    apply lintegral_congr; intro ω
    simpa using (eval_shift hv 0 (y-u) u (cluster ω 0)).symm
  rw [he]
  let F (B : Shape) := (V B).indicator (fun _ => evalT v B (u,y))
  have hf (B : Shape) : μ (V B) * evalT v B (u,y) = ∫⁻ ω, F B ω ∂μ := by
    rw [lintegral_indicator_const (hm B), mul_comm]
  simp_rw [hf]
  rw [← lintegral_tsum (fun B => (measurable_const.indicator (hm B)).aemeasurable)]
  apply lintegral_mono; intro ω
  dsimp only
  by_cases h : ∃ B, ω ∈ V B
  · obtain ⟨B,hB⟩ := h
    rw [tsum_eq_single B (fun C hc => indicator_of_notMem (s := V C) (a := ω) (fun hC => hc
      (Finset.coe_injective (Eq.trans (Eq.symm hC) hB))) _), indicator_of_mem hB]
    have hs : (B : Set Site) ⊆ cluster ω u := (show c ω = B from hB) ▸ cluster_mono (Auxiliary13.closeAt_le _ _) u
    unfold evalT; split_ifs with hx hy
    · exact hv.1 _ _ hs
    · exact (hy ⟨hs hx.1, hs hx.2⟩).elim
    all_goals exact zero_le
  push Not at h
  simp [h]

open Auxiliary523 DiscreteConvolution
private theorem triangle (t : Kernel) (z : Site) :
    cp t 3 z ≤ (∑' x, t x ^ (3/2:ℝ)) ^ 2 := by
  let p : ℝ := 3/2
  have ht := young_tsum_le (p := p) (q := p) (r := 3) (by unfold p; norm_num)
    (by unfold p; norm_num) (by norm_num) (by unfold p; norm_num) t t
  have h := tsum_mul_rpow_three_le (fun x => t x ^ p) (fun x => ((t ⋆ᵣ₊ t) (z-x)) ^ (3:ℝ))
    (fun _ => 0) (α := 1/p) (β := 1/3) (γ := 0) (by unfold p; norm_num)
    (by norm_num) le_rfl (by unfold p; norm_num)
  have e := (Equiv.subLeft z).tsum_eq (fun x => (t ⋆ᵣ₊ t) x ^ (3:ℝ))
  simp only [Equiv.subLeft_apply] at e
  simp only [← ENNReal.rpow_mul, show p * (1/p) = 1 by unfold p; norm_num,
    show (3:ℝ) * (1/3) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one, e] at h
  rw [cp_succ, cp_succ, cp_one, conv_eq]
  simp only [conv_eq] at h ⊢
  refine h.trans ((mul_le_mul_right ht _).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by unfold p; norm_num) (by unfold p; norm_num),
    ← ENNReal.rpow_add_of_nonneg _ _ (by unfold p; norm_num) (by unfold p; norm_num)]
  norm_num [p, ENNReal.rpow_two]

private theorem tau_norm {C D : ℝ} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : D = (entryJ L)⁻¹) (hd' : 10 ≤ D) (he : Real.exp 2 ≤ D) (hc : 2*C ≤ D)
    (ht : flowTime L β ≤ D) (hx : chiReal L β / 2 ≤ xiSqReal L β)
    (hw : latticeWeakNorm L β (3/2) (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x-y))
        ≤ ENNReal.ofReal C) (hC : 0 < C) :
    (∑' x, twoPoint L β x ^ (3/2:ℝ)) ≤ ENNReal.ofReal (D ^ 7) := by
  let F := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x-y)
  let X := chiReal L β
  have hX : 0 < X := chiReal_pos (by simpa using hb)
  have hξ : 0 < corrLength L β := Real.sqrt_pos.2 (lt_of_lt_of_le (by exact half_pos hX) hx)
  have hD : 1 ≤ D := by linarith
  have hdp : 0 < D := by linarith
  obtain ⟨hF,hs,hm⟩ := Auxiliary336.conv_props hb
  have weak (E : Finset Site) : ∑ x ∈ E, F x ≤ D / X * (E.card:ℝ) ^ (1/3:ℝ) := by
    refine (Auxiliary336.finset_sum_le_weak hξ F hF (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) E).trans ?_
    rw [corrLength_sq]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (b := C / (X/2))
    · exact div_le_div₀ hC.le (ENNReal.toReal_le_of_le_ofReal hC.le hw) (half_pos hX) hx
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hX.le
  let r : ℝ := 3/2 - 1/D
  have hr : 1/4 ≤ r - 1 := by
    have : 1/D ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    unfold r; linarith
  have hr' : r < 3/2 := sub_lt_self _ (by positivity)
  have hr0 : 0 ≤ r := by linarith
  have hsum := Auxiliary336.rpow_tsum_le F hF hs hm (by positivity : 0 < D/X) weak (r := r) (by linarith) hr'
  let u : Site := fun _ => 1
  have hu : interaction L u = entryJ L := by
    rw [interaction_eq_ite, ite_eq_left]
    exact ⟨fun h => by simpa [u] using congrFun h 0, fun _ => by simpa [u] using (show (1:ℤ) ≤ L by omega)⟩
  have hpt (x : Site) : twoPoint L β x ≤ ENNReal.ofReal (D * X) * ENNReal.ofReal (F (u+x)) := by
    have hl : interaction L u * normalizedTwoPoint L β (u+x-u) ≤ F (u+x) := by
      refine Summable.le_tsum (f := fun j => interaction L j * normalizedTwoPoint L β (u+x-j)) ?_ u (fun j _ => mul_nonneg (Bridge.interaction_nonneg L j) (show 0 ≤ normalizedTwoPoint L β (u+x-j) by unfold normalizedTwoPoint chiReal; positivity))
      exact summable_of_ne_finset_zero (s := Finset.Icc (fun _ => -(L:ℤ)) (fun _ => (L:ℤ))) fun j hj =>
        by rw [Bridge.interaction_eq_zero_of_notMem L j hj, zero_mul]
    rw [hu, add_sub_cancel_left, normalizedTwoPoint] at hl
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal (twoPoint_ne_top L β x)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ D*X)))
    have := entryJ_pos hL
    change _ ≤ D * X * (entryJ L * (_ / X))
    rw [hd]; apply le_of_eq; field_simp
  refine le_trans (b := ∑' x, ENNReal.ofReal (D*X) ^ r * ENNReal.ofReal (F (u+x)) ^ r)
    (tsum_le_tsum fun x => (ENNReal.rpow_le_rpow_of_exponent_ge (twoPoint_le_one L β x) hr'.le).trans
      ((ENNReal.rpow_le_rpow (hpt x) hr0).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hr0))) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0]
  have e := (Equiv.addLeft u).tsum_eq (fun x => ENNReal.ofReal (F x ^ r))
  have hF' : ∀ x, 0 ≤ F x := hF
  simp only [Equiv.coe_addLeft] at e
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (hF' _) hr0, e]
  refine (mul_le_mul_right hsum _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hx' : X ^ (r - 3*(r-1)) ≤ D := by
    rw [Real.rpow_def_of_pos hX]
    refine le_trans (Real.exp_le_exp.mpr ?_) he
    rw [show r - 3*(r-1) = 2/D by unfold r; ring, ← mul_div_assoc, div_le_iff₀ hdp]
    change Real.log X ≤ D at ht
    linarith
  have ha : r * (1/(r-1) + 1/(3/2-r)) ≤ D^2 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/4) hr
    rw [show 3/2-r = 1/D by unfold r; ring, one_div_one_div]
    nlinarith [mul_le_mul_of_nonneg_left h1 hr0]
  rw [Real.mul_rpow hdp.le hX.le, Real.div_rpow hdp.le hX.le]
  calc
    _ = D ^ r * D ^ (3*(r-1)) * X ^ (r - 3*(r-1)) * (r * (1/(r-1) + 1/(3/2-r))) := by
      rw [Real.rpow_sub hX r]; ring
    _ ≤ D ^ (2:ℝ) * D ^ (2:ℝ) * D * D^2 := by
      have hp : 0 < r-1 := by linarith
      have hp' : 0 < 3/2-r := by linarith
      gcongr <;> linarith
    _ = _ := by norm_num; ring

def Good (t f : Kernel) (k : ℕ) (a : ℝ≥0∞) : Prop :=
  ∀ (g : Kernel) z, (f ⋆ᵣ₊ g) z ≤ a * ⨆ x, (cp t k ⋆ᵣ₊ g) x

theorem Good.conv {t u v : Kernel} {k l : ℕ} (hu : Good t u k a) (hv : Good t v l b) :
    Good t (u ⋆ᵣ₊ v) (k+l) (a*b) := by
  intro g z
  rw [conv_assoc, mul_assoc]
  refine (hu _ _).trans (mul_le_mul_right (iSup_le fun x => ?_) _)
  rw [← conv_assoc, addRingConvolution_comm (cp t k), conv_assoc, ← cp_add,
    addRingConvolution_comm (cp t k) (cp t l), conv_assoc]
  exact hv _ _

theorem Good.mass {t u : Kernel} (h : ∑' x, u x ≤ a) : Good t u 0 a := by
  intro g z
  rw [show cp t 0 = atm from rfl, atm_conv]
  exact (iSup_conv_le u g z).trans (mul_le_mul_left h _)

private theorem snocSum {X : Type} {m : ℕ} (f : (Fin (m+1) → X) → ℝ≥0∞) :
    ∑' p, f p = ∑' p : Fin m → X, ∑' x, f (Fin.snoc p x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => X)).tsum_eq, tsum_prod', tsum_comm]
  rfl

private theorem piSum {m : ℕ} (w : Fin m → Pair → ℝ≥0∞) :
    (∏ j, ∑' p, w j p) = ∑' p : Fin m → Pair, ∏ j, w j (p j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [snocSum, Fin.prod_univ_castSucc, ih (fun i => w i.castSucc), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by rw [Fin.prod_univ_castSucc]; simp

private noncomputable def path (L : ℕ) {m : ℕ} (p : Fin (m+1) → Pair) :=
  ∏ j : Fin m, JE L ((p j.succ).1 - (p j.castSucc).2)

private noncomputable def loop (L : ℕ) (β : ℝ≥0) {m : ℕ} (v : Fin (m+1) → Test) (f : Kernel) :=
  positive L β fun A : Tuple (m+1) => ∑' p : Fin (m+1) → Pair,
    path L p * (∏ j, evalT (v j) (A j) (p j)) * f ((p 0).1 - (p (Fin.last m)).2)

private theorem base (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (v : Fin 1 → Test) (hv : Valid (v 0)) (f : Kernel) :
    loop L β v f = (mean L β (v 0) ⋆ᵣ₊ f) 0 := by
  let F := fun p : Set Site × Site =>
    (∑' y, evalT (v 0) p.1 (p.2,y) * f (p.2-y)) / (p.1.encard : ℝ≥0∞)
  have hf (A : Set Site) (w x : Site) : F ((· + x) '' A, w+x) = F (A,w) := by
    dsimp only [F]
    rw [(add_left_injective x).encard_image, ← (Equiv.addRight x).tsum_eq]
    simp only [Equiv.coe_addRight, eval_shift hv, add_sub_add_right_eq_sub]
  refine Eq.trans ?_ ((lintegral_tsum_cluster_of_invariant hb F hf).trans ?_)
  · refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hb).mono fun ω hω => ?_)
    let A : Shape := (hω 0).toFinset
    have hA : (A : Set Site) = cluster ω 0 := (hω 0).coe_toFinset
    let t : tuples 1 ω := ⟨fun _ => A, fun _ => ⟨0, hA.symm⟩,
      fun _ _ _ => Subsingleton.elim _ _, hA⟩
    have ht (s : tuples 1 ω) : s = t := Subtype.ext (funext fun i => by
      rw [Subsingleton.elim i 0]
      exact Finset.coe_injective (s.property.2.2.trans hA.symm))
    dsimp only
    rw [tsum_eq_single t (fun s hs => (hs (ht s)).elim), ← (Equiv.funUnique (Fin 1) Pair).symm.tsum_eq]
    simp only [t, path, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_succ,
      Equiv.funUnique_symm_apply, hA, tsum_prod', F, div_eq_mul_inv, ENNReal.tsum_mul_right]
    congr 1
    rw [tsum_subtype (cluster ω 0) (fun w => (∑' y, evalT (v 0) (cluster ω 0) (w,y) *
      f (w-y)))]
    change (∑' w, ∑' y, evalT (v 0) (cluster ω 0) (w,y) * 1 * f (w-y)) = _
    exact tsum_congr fun w => by by_cases h : w ∈ cluster ω 0 <;> simp [h,evalT]
  · rw [conv_eq]
    trans ∫⁻ ω, ∑' y, evalT (v 0) (cluster ω 0) (0,y) * f (0-y) ∂percolationMeasure L β
    · refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
      dsimp only [F]
      rw [ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω]
    rw [lintegral_tsum fun y => aemeasurable_comp_cluster' hb
      (fun A => evalT (v 0) A (0,y) * f (0-y))]
    exact tsum_congr fun y => lintegral_mul_const'' _ (aemeasurable_comp_cluster' hb
      (fun A => evalT (v 0) A (0,y)))

private theorem compose (f g h : Kernel) (x y : Site) :
    (f ⋆ᵣ₊ (g ⋆ᵣ₊ h)) (y-x) = ∑' p : Pair, f (p.1-x) * (g (p.2-p.1) * h (y-p.2)) := by
  rw [tsum_prod', conv_eq, ← (Equiv.subRight x).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [conv_eq, ← (Equiv.subRight u).tsum_eq, ← ENNReal.tsum_mul_left]
  simp [sub_sub_sub_cancel_right]

private theorem step {m : ℕ} (v : Fin (m+2) → Test) (f : Kernel)
    (hv : Valid (v (Fin.last _))) :
    loop L β v f ≤ loop L β (fun i : Fin (m+1) => v i.castSucc)
      (JE L ⋆ᵣ₊ (mean L β (v (Fin.last _)) ⋆ᵣ₊ f)) := by
  simp only [loop, positive_eq, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [snocSum]
  refine tsum_le_tsum fun A => ?_
  simp_rw [snocSum (X := Pair) (m := m+1)]
  rw [tsum_comm]
  refine tsum_le_tsum fun p => ?_
  rw [tsum_comm, compose, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => ?_
  have hz {X : Type} (s : Fin (m+1) → X) (x : X) :
      (Fin.snoc s x : Fin (m+2) → X) 0 = s 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  have h := mul_le_mul_left (peel L β hv A q.1 q.2)
    (path L p * JE L (q.1 - (p (Fin.last m)).2) *
      (∏ j, evalT (v j.castSucc) (A j) (p j)) * f ((p 0).1 - q.2) * ((A 0).card : ℝ≥0∞)⁻¹)
  rw [← ENNReal.tsum_mul_right] at h
  refine le_trans ?_ (h.trans_eq (by ac_rfl))
  refine tsum_le_tsum fun B => le_of_eq ?_
  simp only [path, Fin.prod_univ_castSucc (n := m+1), Fin.prod_univ_castSucc (n := m),
    ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hz]
  ac_rfl

private theorem loop_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ}
    (v : Fin (m+1) → Test) (k : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ≥0∞)
    (hv : ∀ j, Valid (v j)) (hg : ∀ j, Good (twoPoint L β) (mean L β (v j)) (k j) (a j))
    (f : Kernel) :
    loop L β v f ≤ (∏ j, a j) * ⨆ x, (cp (twoPoint L β) (∑ j, k j) ⋆ᵣ₊ f) x := by
  induction m generalizing f with
  | zero =>
    rw [base hb v (hv 0), Fin.sum_univ_one, Fin.prod_univ_one]
    exact hg 0 f _
  | succ m ih =>
    let t := twoPoint L β
    let r := Fin.last (m+1)
    have hj : Good t (JE L) 0 1 := Good.mass (tsum_JE hL).le
    have he := hj.conv (hg r)
    rw [zero_add, one_mul] at he
    refine (step v f (hv r)).trans ((ih _ (fun j => k j.castSucc) (fun j => a j.castSucc)
      (fun j => hv _) (fun j => hg _) _).trans ?_)
    rw [Fin.prod_univ_castSucc a, Fin.sum_univ_castSucc k, mul_assoc]
    apply mul_le_mul_right
    refine iSup_le fun x => ?_
    rw [← conv_assoc (JE L), ← conv_assoc, addRingConvolution_comm (cp _ _), conv_assoc,
      ← cp_add, addRingConvolution_comm (cp _ _) (cp _ _), conv_assoc]
    simpa only [conv_assoc] using he (cp t (∑ j : Fin (m+1), k j.castSucc) ⋆ᵣ₊ f) x

private noncomputable def edges (L : ℕ) (p : Fin n → Pair) :=
  ∏ j, JE L ((p (finRotate n j)).1 - (p j).2)

omit [NeZero n] in
private theorem resolve (L : ℕ) (A : Tuple n) :
    cycleWeight L (shapes A) = ∑' p : Fin n → Pair,
      edges L p * ∏ j, evalT (fun _ _ _ => 1) (A j) (p j) := by
  let r := finRotate n
  let e : (Fin n → Pair) ≃ (Fin n → Pair) :=
    { toFun := fun p j => ((p j).2, (p (r j)).1)
      invFun := fun p j => ((p (r.symm j)).2, (p j).1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  let I := fun (j : Fin n) (x : Site) => if x ∈ A j then (1 : ℝ≥0∞) else 0
  let w := fun (j : Fin n) (p : Pair) => JE L (p.2-p.1) * (I j p.1 * I (r j) p.2)
  have he (j) : mergeRate L (shapes A j) (shapes A (r j)) = ∑' p, w j p := by
    change (∑' a : shapes A j, ∑' b : shapes A (r j), JE L (b.val-a.val)) = _
    rw [tsum_prod', tsum_subtype (shapes A j)
      (fun a => ∑' b : shapes A (r j), JE L (b.val-a))]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ A j
    · rw [indicator_of_mem (show a ∈ shapes A j from ha), tsum_subtype _ (fun b => JE L (b-a))]
      exact tsum_congr fun b => by by_cases h : b ∈ A (r j) <;> simp [h,w,I,ha,shapes]
    simp [w,I,ha,shapes]
  rw [cycleWeight, show finRotate n = r from rfl]
  simp_rw [he]
  rw [piSum, ← e.tsum_eq]
  refine tsum_congr fun p => ?_
  have H (j) : evalT (fun _ _ _ => 1) (A j) (p j) = I j (p j).2 * I j (p j).1 := by
    simp only [evalT,I,Finset.mem_coe]; split_ifs <;> simp_all
  simp only [w,e,H,Finset.prod_mul_distrib,edges]
  exact congrArg (fun u => edges L p * ((∏ x, I x (p x).2) * u)) (Equiv.prod_comp r (fun j => I j (p j).1))

private theorem majorize {m : ℕ} (L : ℕ) (β : ℝ≥0) (g : Tuple (m+1) → ℝ≥0∞)
    (v : Fin (m+1) → Fin (m+1) → Test) (B : ℝ≥0∞)
    (h : ∀ (A : Tuple (m+1)) (p : Fin (m+1) → Pair),
      (∀ j, JE L ((p (finRotate _ j)).1 - (p j).2) ≠ 0) →
      g A ≤ B * ∑ c, ∏ j, v c j (p j).1 (p j).2 (A j)) :
    positive L β (fun A => cycleWeight L (shapes A) * g A) ≤
      B * ∑ c, loop L β (v c) (JE L) := by
  simp only [loop, positive_eq, div_eq_mul_inv, resolve, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun A => tsum_le_tsum fun p => ?_
  by_cases he : edges L p = 0
  · simp [he]
  by_cases hp : ∀ j, (p j).1 ∈ (A j : Set Site) ∧ (p j).2 ∈ (A j : Set Site)
  · have h' := h A p (fun j hj => he (Finset.prod_eq_zero (Finset.mem_univ j) hj))
    have e : edges L p = path L p * JE L ((p 0).1 - (p (Fin.last m)).2) := by
      rw [edges, Fin.prod_univ_castSucc, finRotate_last]
      simp only [path, show ∀ i : Fin m, finRotate (m+1) i.castSucc = i.succ from
        fun i => finRotate_of_lt i.isLt]
    simp only [show ∀ (u : Test) j, evalT u (A j) (p j) = u (p j).1 (p j).2 (A j) from fun u j => ite_eq_left (hp j),Finset.prod_const_one,mul_one,e,← Finset.mul_sum,← Finset.sum_mul]
    exact (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right h' _) _) _).trans_eq (by ac_rfl)
  push Not at hp
  obtain ⟨j,hj⟩ := hp
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (show evalT (fun _ _ _ => 1) (A j) (p j) = 0 from
    ite_eq_right fun h => hj h.1 h.2)]
  simp

omit [NeZero n] in
theorem height {C D : ℝ} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : D = (entryJ L)⁻¹) (hd' : 10 ≤ D) (he : Real.exp 2 ≤ D) (hc : 2*C ≤ D)
    (ht : flowTime L β ≤ D) (hx : chiReal L β / 2 ≤ xiSqReal L β)
    (hw : latticeWeakNorm L β (3/2) (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x-y))
        ≤ ENNReal.ofReal C) (hC : 0 < C) (hn : 2 ≤ n) :
    (⨆ x, (cp (twoPoint L β) (n+1) ⋆ᵣ₊ JE L) x) ≤
      susceptibility L β ^ (n-2) * ENNReal.ofReal (D^7) ^ 2 := by
  let t := twoPoint L β
  have H := tau_norm hL hb hd hd' he hc ht hx hw hC
  rw [show n+1 = n-2+3 by omega, ← cp_add, addRingConvolution_comm, ← conv_assoc]
  refine iSup_le fun x => (iSup_conv_le _ _ _).trans ?_
  rw [tsum_conv, tsum_JE hL, one_mul, tsum_cp, tsum_twoPoint]
  exact mul_le_mul_right (iSup_le fun y => (triangle t y).trans (pow_le_pow_left' H 2)) _

private theorem marks (a : Fin n → ℝ≥0∞) (i : Fin n) :
    (∏ j, a j ^ markVector [0,i] j) = a 0 * a i := by
  have he (j : Fin n) : a j ^ markVector [0,i] j =
      (if j = 0 then a j else 1) * (if j = i then a j else 1) := by
    simp only [markVector,List.count_cons,beq_iff_eq,List.count_nil]
    split_ifs <;> first | ring1 | solve | exfalso; grind
  simp only [he, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) (R : Kernel) (X B M H : ℝ≥0∞) (hx : X ≠ 0)
    (hR : ∀ z, X ≤ R z ∧ cost z ≤ R z)
    (v : Fin n → Fin n → Test) (k : Fin n → Fin n → ℕ) (a : Fin n → Fin n → ℝ≥0∞)
    (hv : ∀ c j, Valid (v c j))
    (hg : ∀ c j, Good (twoPoint L β) (mean L β (v c j)) (k c j) (a c j))
    (hk : ∀ c, ∑ j, k c j = n+1) (ha : ∀ c, ∏ j, a c j ≤ M)
    (hh : (⨆ x, (cp (twoPoint L β) (n+1) ⋆ᵣ₊ JE L) x) ≤ H)
    (h : ∀ (A : Tuple n) (p : Fin n → Pair),
      (∀ j, JE L ((p (finRotate _ j)).1 - (p j).2) ≠ 0) →
      links (A 0) (A i) R ≤ B * ∑ c, ∏ j, v c j (p j).1 (p j).2 (A j))
    (hf : B * (n * (M * H)) ≠ ⊤) :
    cycleSum L β n (markVector [0,i]) < ⊤ ∧ ContDiffAt ℝ 2 (phasedCycleSum L β n i) 0 ∧
    X * cycleSum L β n (markVector [0,i]) ≤ B * (n * (M * H)) ∧
    |(Laplacian.laplacian (phasedCycleSum L β n i) 0).re| ≤ 6 * (B * (n * (M * H))).toReal := by
  have H₁ : positive L β (fun A : Tuple n => cycleWeight L (shapes A) * links (A 0) (A i) R) ≤
      B * (n * (M * H)) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      refine (majorize L β _ v B h).trans (mul_le_mul_right ?_ _)
      refine (Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
        (loop_le hL hb (v c) (k c) (a c) (hv c) (hg c) (JE L)).trans
          (mul_le_mul' (ha c) (show _ ≤ H by rw [hk c]; exact hh)))).trans_eq ?_
      simp
  have H₂ : X * cycleSum L β n (markVector [0,i]) ≤ B * (n * (M * H)) := by
    refine le_trans ?_ H₁
    rw [cycle_eq hb, positive_eq, positive_eq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    have he : (A 0).card * ((A i).card : ℝ≥0∞) * X ≤ links (A 0) (A i) R := by
      refine le_trans (b := links (A 0) (A i) (fun _ => X)) ?_
        (tsum_le_tsum fun _ => tsum_le_tsum fun _ => (hR _).1)
      simp [links,mul_assoc]
    rw [marks]
    simp only [div_eq_mul_inv]
    exact le_trans (le_of_eq (by ac_rfl)) (mul_le_mul_right
      (mul_le_mul_left (mul_le_mul_right he (cycleWeight L (shapes A))) ((A 0).card : ℝ≥0∞)⁻¹)
      (percolationMeasure L β (event A)))
  have hc := (cycle_control hb i).mono (le_trans (by
    rw [cycleCost, positive_eq, positive_eq]
    exact tsum_le_tsum fun A => mul_le_mul_right (ENNReal.div_le_div_right
      (mul_le_mul_right (tsum_le_tsum fun _ => tsum_le_tsum fun _ => (hR _).2) _) _) _) H₁)
  refine ⟨lt_top_iff_ne_top.mpr fun ht => hf (top_unique ?_),
    (hc hf).1.contDiffAt, H₂, hc.curvature hf⟩
  rwa [ht, ENNReal.mul_top hx] at H₂

end Z6.Auxiliary1055
