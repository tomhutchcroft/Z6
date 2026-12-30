module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import Z6.Proofs.PeelingActualContactPathsAux
import Z6.Proofs.PathDeficitFamiliesNonnegAndReflectionAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.LastVisitExitWeightBounds
import Z6.Evolution.DeficitPositivityAux
import Z6.Bridge.Law
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Foundations.RootedLaw

/-! # Contact paths and differentiable Fourier sums at entry -/

public section

open Classical
open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary896

private abbrev Site := Fin 6 → ℤ
private abbrev Space := EuclideanSpace ℝ (Fin 6)
private abbrev Config := Bond → Bool
private abbrev Shape := Finset Site
private abbrev Tuple (n : ℕ) := Fin n → Shape
variable {L : ℕ} {β : ℝ≥0}

open Auxiliary151 in
private theorem marginal (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (F : Set Site → ℝ≥0∞)
    (hs : ∀ z A, F ((· + z) '' A) = F A) (n : ℕ) (i : Fin (n+1)) :
    mass L β n (fun p => F (p i)) ≤
      ENNReal.ofReal (flowG L β)⁻¹ ^ n * volumeBiased L β F := by
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  induction n with
  | zero => simpa [show i = 0 by omega] using (mass_zero hb F).le
  | succ n ih =>
    have step (j : Fin (n+1)) (k : Fin (n+1)) :
        mass L β n (fun p => ENNReal.ofReal (D L β (p k)) * F (p j)) ≤
          ENNReal.ofReal (flowG L β)⁻¹ ^ (n+1) * volumeBiased L β F := by
      rw [pow_succ', mul_assoc]
      refine le_trans (b := mass L β n (fun p => ENNReal.ofReal (flowG L β)⁻¹ * F (p j)))
        (mass_mono fun p => mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (Auxiliary49.finLift_attachRate_one_bounds hL hb hG (p k)).2) _) ?_
      rw [mass_const_mul hb _ (fun p => F (p j))]
      exact mul_le_mul_right (ih j) _
    cases i using Fin.cases with
    | zero => exact (peel_right hL hb hG hχ n (fun p => F (p 0))).trans (step 0 _)
    | succ j => exact (peel_left hL hb hG hχ n (fun p => F (p j)) (fun z p => hs z _)).trans (step j _)

/-- An extended-real majorant for the first three derivative norms. -/
private def Controls (f : Space → ℂ) (a : ℝ≥0∞) : Prop :=
  a ≠ ⊤ → ContDiff ℝ 2 f ∧ ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k f x‖ₑ ≤ a

variable {f : EuclideanSpace ℝ (Fin 6) → ℂ} {a b : ℝ≥0∞}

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

private noncomputable def cost (z : Site) : ℝ≥0∞ := 1 + ‖latticeEuclid z‖ₑ ^ 2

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

private noncomputable def pathMass (L : ℕ) (β : ℝ≥0) (F : (Fin n → Set Site) → ℝ≥0∞) :=
  positive L β fun A : Tuple n =>
    (A 0).card * ((A (Fin.rev 0)).card : ℝ≥0∞) * pathWeight L A * F (shapes A)

private theorem mass_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ}
    (F : (Fin (m+1) → Set Site) → ℝ≥0∞) :
    Auxiliary151.mass L β m F = pathMass L β F / ENNReal.ofReal (cycleUnitT L β m) := by
  unfold Auxiliary151.mass pathMass positive rootBracket
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  rw [← (Equiv.ofBijective _ (tuple_equiv (n := m+1) hω)).tsum_eq]
  congr 1
  apply tsum_congr
  intro A
  have he : (A.val 0 : Set Site) = cluster ω 0 := A.property.2.2
  simp only [Equiv.ofBijective_apply, asTuple, shapes, ← he, Fin.rev_zero, Auxiliary554.weight_succ,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

private theorem path_marginal (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (F : Set Site → ℝ≥0∞)
    (hs : ∀ z A, F ((· + z) '' A) = F A) (i : Fin n) :
    pathMass L β (fun p : Fin n → Set Site => F (p i)) ≤
      susceptibility L β ^ n * volumeBiased L β F := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
    have hu : 0 < cycleUnitT L β m := by unfold cycleUnitT; positivity
    have h := marginal hL hb hG F hs m i
    rw [mass_eq hb, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hu).ne'
      ENNReal.ofReal_ne_top, mul_right_comm, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h
    have he : (flowG L β)⁻¹ ^ m * cycleUnitT L β m = chiReal L β ^ (m+1) := by
      rw [cycleUnitT, mul_pow, inv_pow, pow_succ]
      field_simp
    rwa [he, ENNReal.ofReal_pow hχ.le, chiReal_coe,
      ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne] at h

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

private theorem terminal {m : ℕ} (L : ℕ) (β : ℝ≥0) (A : Tuple (m+1)) (u y : Site) :
    ∑' B : Shape, (if u ∈ B ∧ y ∈ B then percolationMeasure L β (event (Fin.snoc A B)) else 0)
      ≤ percolationMeasure L β (event A) * twoPoint L β (y-u) := by
  let μ := percolationMeasure L β
  let V := {ω : Config | y ∈ cluster (closeAt (pathUnion A) ω) u}
  let D := {e : Bond | ∃ x ∈ pathUnion A, x ∈ e.val}
  have hm : MeasurableSet V := (measurable_clusterOff (pathUnion A) u) (measurableSet_mem y)
  have he : μ (event A ∩ V) = μ (event A) * μ V := by
    apply Auxiliary218.indep_percolation L β (disjoint_compl_right (a := D)) (event_meas A) hm
    · exact fun ω η h => ⟨touches A ω η h, touches A η ω fun e he => (h e he).symm⟩
    · intro ω η h
      have hcl : closeAt (pathUnion A) ω = closeAt (pathUnion A) η := by
        funext e
        simp only [closeAt]
        split_ifs with ht
        · rfl
        exact h e ht
      simp only [V, mem_ofPred_eq, hcl]
  let E (B : Shape) := if u ∈ B ∧ y ∈ B then event (Fin.snoc A B) else ∅
  have hE (B : Shape) {ω : Config} (hω : ω ∈ E B) :
      ω ∈ event A ∩ V ∧ cluster (closeAt (pathUnion A) ω) u = (B : Set Site) := by
    unfold E at hω
    split_ifs at hω with hB
    · obtain ⟨h,h'⟩ := last_event hω hB.1
      exact ⟨⟨h, show y ∈ cluster (closeAt (pathUnion A) ω) u from h' ▸ hB.2⟩,h'⟩
    contradiction
  refine le_trans (b := μ (event A ∩ V)) ?_ (he.le.trans (mul_le_mul_right ?_ _))
  · have hd : Pairwise (Function.onFun Disjoint E) := fun i j hij =>
      Set.disjoint_left.mpr fun _ hi hj =>
        hij (Finset.coe_injective ((hE i hi).2.symm.trans (hE j hj).2))
    refine le_trans (b := μ (⋃ B, E B)) ?_ (measure_mono (iUnion_subset fun B _ h => (hE B h).1))
    rw [measure_iUnion hd (fun B => by unfold E; split_ifs; exact event_meas _; exact MeasurableSet.empty)]
    exact le_of_eq (tsum_congr fun B => by unfold E; split_ifs <;> simp [μ])
  · rw [← Auxiliary13.percolationMeasure_mem_cluster]
    exact measure_mono fun _ h => Auxiliary13.mem_cluster_of_closeAt h

private abbrev Kernel := Site → ℝ≥0∞
private noncomputable def links (A B : Set Site) (f : Kernel) :=
  ∑' x : A, ∑' y : B, f (y.val - x.val)

private noncomputable def propagate (L : ℕ) (β : ℝ≥0) (f : Kernel) (z : Site) :=
  ∑' u, ∑' y, ENNReal.ofReal (interaction L u) * twoPoint L β y * f (z + u + y)

private theorem terminal_test {m : ℕ} (L : ℕ) (β : ℝ≥0) (A : Tuple (m+1)) (G : Site → Site → ℝ≥0∞) :
    ∑' B : Shape, percolationMeasure L β (event (Fin.snoc A B)) *
      ∑' u : B, ∑' y : B, G u y ≤
    percolationMeasure L β (event A) * ∑' u, ∑' y, twoPoint L β (y-u) * G u y := by
  let p B := percolationMeasure L β (event (Fin.snoc A B))
  have he (B : Shape) : p B * (∑' u : B, ∑' y : B, G u y) =
      ∑' u, ∑' y, (if u ∈ B ∧ y ∈ B then p B else 0) * G u y := by
    change p B * (∑' u : (B : Set Site), ∑' y : (B : Set Site), G u y) = _
    rw [tsum_subtype _ (fun u => ∑' y : (B : Set Site), G u y), ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ B
    · rw [indicator_of_mem (show u ∈ (B : Set Site) from hu), tsum_subtype _ (G u),
        ← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by simp [indicator_apply, hu, mul_ite]
    · simp [hu]
  refine (tsum_congr he).trans_le ?_
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u => ?_
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  rw [ENNReal.tsum_mul_right, ← mul_assoc]
  exact mul_le_mul_left (terminal L β A u y) _

private theorem terminal_links {m : ℕ} (L : ℕ) (β : ℝ≥0) (A : Tuple (m+1)) (C D : Shape) (f : Kernel) :
    ∑' B : Shape, percolationMeasure L β (event (Fin.snoc A B)) *
      (mergeRate L D B * links C B f) ≤
    percolationMeasure L β (event A) * links C D (propagate L β f) := by
  let J := fun u => ENNReal.ofReal (interaction L u)
  have reorg (B : Shape) :
      mergeRate L D B * links C B f =
      ∑' x : C, ∑' b : D, ∑' u : B, ∑' y : B, J (u.val-b.val) * f (y.val-x.val) := by
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rfl
  simp_rw [reorg, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  unfold links
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  simp only [ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun b => ?_
  have ht := terminal_test L β A (fun u y => J (u-b.val) * f (y-x.val))
  simp only [ENNReal.tsum_mul_left] at ht
  refine ht.trans_eq ?_
  congr 1
  rw [← (Equiv.addLeft b.val).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← (Equiv.addLeft (b.val+u)).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [show b.val + u + y - x.val = b.val - x.val + u + y by abel]
  unfold J
  ac_rfl

private noncomputable def chain (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (f : Kernel) :=
  positive L β (fun A : Tuple r => pathWeight L A * links (A 0) (A (Fin.rev 0)) f)

private theorem chain_step (L : ℕ) (β : ℝ≥0) (m : ℕ) (f : Kernel) :
    chain L β (m+2) f ≤ chain L β (m+1) (propagate L β f) := by
  simp only [chain, positive_eq]
  rw [← (Fin.snocEquiv (fun _ : Fin (m+2) => Shape)).tsum_eq, tsum_prod', tsum_comm]
  refine tsum_le_tsum fun A => ?_
  have hz (B : Shape) : (Fin.snoc A B : Tuple (m+2)) 0 = A 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [Fin.snocEquiv_apply, Fin.rev_zero, Fin.snoc_last, hz, Auxiliary554.weight_succ]
  simp only [Fin.prod_univ_castSucc (n := m), ← Fin.castSucc_succ, Fin.snoc_castSucc,
    Fin.succ_last, Fin.snoc_last, div_eq_mul_inv]
  have h := mul_le_mul_left (terminal_links L β A (A 0) (A (Fin.last m)) f)
    (pathWeight L A * ((A 0).card : ℝ≥0∞)⁻¹)
  rw [← ENNReal.tsum_mul_right, Auxiliary554.weight_succ] at h
  apply le_trans _ (h.trans_eq (by ac_rfl))
  exact tsum_le_tsum fun B => le_of_eq (by ac_rfl)

private theorem chain_one (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Kernel) :
    chain L β 1 f = ∑' z, f z * twoPoint L β z := by
  let F := fun p : Set Site × Site => (∑' y : p.1, f (y.val-p.2)) / (p.1.encard : ℝ≥0∞)
  have hf (A : Set Site) (w x : Site) : F ((· + x) '' A, w+x) = F (A,w) := by
    dsimp only [F]
    rw [(add_left_injective x).encard_image,
      ← (Equiv.Set.image (· + x) A (add_left_injective x)).tsum_eq]
    congr 1
    exact tsum_congr fun y => show f (y.val+x-(w+x)) = _ by rw [add_sub_add_right_eq_sub]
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
    rw [tsum_eq_single t (fun s hs => (hs (ht s)).elim), pathWeight_one, one_mul]
    change links (A : Set Site) A f / _ = _
    rw [hA]
    simp only [links, F, div_eq_mul_inv, ENNReal.tsum_mul_right]
  · let g := fun z : Site => {ω : Config | z ∈ cluster ω 0}.indicator (fun _ => f z)
    trans ∫⁻ ω, ∑' z, g z ω ∂percolationMeasure L β
    · refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
      dsimp only [F]
      rw [ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω]
      simp only [sub_zero]
      exact tsum_subtype (cluster ω 0) f
    · rw [lintegral_tsum fun z => (measurable_const.indicator (measurableSet_mem_cluster z)).aemeasurable]
      exact tsum_congr fun z => lintegral_indicator_const (measurableSet_mem_cluster z) _

private noncomputable def radius (L : ℕ) (β : ℝ≥0) :=
  1 + ENNReal.ofReal (entryQJ L) + ENNReal.ofReal (xiSqReal L β)

private noncomputable def W (L : ℕ) (β : ℝ≥0) (z : Site) :=
  radius L β + ‖latticeEuclid z‖ₑ ^ 2

private theorem W_neg (z : Site) : W L β (-z) = W L β z := by
  have he : latticeEuclid (-z) = -latticeEuclid z := by ext i; simp [latticeEuclid]
  simp [W, he]

private theorem W_add (z y : Site) : W L β (z+y) ≤ 2 * (W L β z + W L β y) := by
  have he : latticeEuclid (z + y) = latticeEuclid z + latticeEuclid y := by
    ext i; simp [latticeEuclid]
  have h : ‖latticeEuclid (z+y)‖ₑ ^ 2 ≤ 2 * (‖latticeEuclid z‖ₑ ^ 2 + ‖latticeEuclid y‖ₑ ^ 2) := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    conv_rhs => lhs; rw [← ENNReal.ofReal_ofNat (n := 2)]
    rw [← ENNReal.ofReal_mul (by norm_num), he]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖latticeEuclid z‖ - ‖latticeEuclid y‖)]))
  unfold W
  rw [add_add_add_comm, mul_add]
  exact add_le_add (by rw [two_mul]; exact le_add_right le_self_add) h

private theorem W_tau (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ∑' y, W L β y * twoPoint L β y ≤ 2 * radius L β * susceptibility L β := by
  have he : spatialSecondMoment L β = ENNReal.ofReal (xiSqReal L β) * susceptibility L β := by
    rw [xiSqReal, Real.toNNReal_coe, chiReal_coe, ← ENNReal.toReal_div,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top (spatialSecondMoment_lt_top hb).ne
        (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'),
      ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
        (susceptibility_lt_top hb).ne]
  simp only [W, add_mul, tsum_add, ENNReal.tsum_mul_left, tsum_twoPoint,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← Auxiliary519.spatial_moment_series]
  rw [he, two_mul, add_mul]
  exact add_le_add le_rfl (mul_le_mul_left (le_add_self) _)

private theorem W_prop (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    propagate L β (W L β) z ≤ 36 * susceptibility L β * W L β z := by
  let J := fun u => ENNReal.ofReal (interaction L u)
  let χ := susceptibility L β
  have hm : ∑' u, J u = 1 := by
    simpa only [sub_zero] using Auxiliary226.row_sum hL (0 : Site)
  have hw (x) : radius L β ≤ W L β x := le_self_add
  have hj : ∑' u, W L β u * J u ≤ 2 * radius L β := by
    simp only [W, add_mul, tsum_add, ENNReal.tsum_mul_left, hm, mul_one, two_mul]
    refine add_le_add le_rfl (le_trans (b := ENNReal.ofReal (entryQJ L)) ?_ (le_add_right le_add_self))
    rw [entryQJ, ENNReal.ofReal_tsum_of_nonneg (fun x =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Bridge.interaction_nonneg L x))]
    · exact tsum_le_tsum fun x => le_of_eq (by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Auxiliary519.wsq,
          ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)])
    · exact summable_of_ne_finset_zero (s := Finset.Icc (fun _ : Fin 6 => -(L : ℤ))
        (fun _ => (L : ℤ))) fun x hx => by
          rw [Bridge.interaction_eq_zero_of_notMem L x hx, mul_zero]
  have ht (x) : ∑' y, W L β (x+y) * twoPoint L β y ≤ 6 * W L β x * χ := by
    refine (tsum_le_tsum fun y => mul_le_mul_left (W_add (L := L) (β := β) x y)
      (twoPoint L β y)).trans ?_
    simp only [mul_assoc, add_mul, ENNReal.tsum_mul_left, tsum_add, tsum_twoPoint]
    apply le_trans (mul_le_mul_right (add_le_add le_rfl
      ((W_tau hb).trans (mul_le_mul_left (mul_le_mul_right (hw x) _) _))) _)
    unfold χ
    exact le_of_eq (by ring)
  calc
    _ = ∑' u, (∑' y, W L β (z+u+y) * twoPoint L β y) * J u := by
      simp only [propagate, ← ENNReal.tsum_mul_right, J]
      exact tsum_congr fun u => tsum_congr fun y => by ac_rfl
    _ ≤ ∑' u, (6 * (2 * (W L β z + W L β u)) * χ) * J u :=
      tsum_le_tsum fun u => mul_le_mul_left ((ht _).trans
        (mul_le_mul_left (mul_le_mul_right (W_add z u) _) _)) _
    _ ≤ _ := by
      simp only [mul_assoc, add_mul, ENNReal.tsum_mul_left, tsum_add, hm, mul_one]
      simp_rw [mul_left_comm (W L β _) χ, ENNReal.tsum_mul_left]
      apply le_trans (mul_le_mul_right (mul_le_mul_right (add_le_add le_rfl
        (mul_le_mul_right (hj.trans (mul_le_mul_right (hw z) _)) _)) _) _)
      unfold χ
      exact le_of_eq (by ring)

private theorem positive_le {w v : Tuple n → ℝ≥0∞} (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞)
    (h : ∀ A, w A ≤ a * v A) : positive L β w ≤ a * positive L β v := by
  rw [positive_eq, positive_eq, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun A => (mul_le_mul_right (ENNReal.div_le_div_right (h A) _) _).trans_eq
    (by rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl)

private theorem links_le {f g : Kernel} (h : ∀ x, f x ≤ a * g x) (A B : Set Site) :
    links A B f ≤ a * links A B g := by
  simp only [links, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun x => tsum_le_tsum fun y => h _

private theorem chain_W (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    chain L β (m+1) (W L β) ≤ (36 * susceptibility L β) ^ m *
      (2 * radius L β * susceptibility L β) := by
  induction m with
  | zero => rw [chain_one hb, pow_zero, one_mul]; exact W_tau hb
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    refine (chain_step L β m _).trans (le_trans ?_ (mul_le_mul_right ih _))
    exact positive_le _ _ _ fun A =>
      (mul_le_mul_right (links_le (W_prop hL hb) _ _) _).trans_eq (mul_left_comm _ _ _)

private theorem sum_extend (L : ℕ) (β : ℝ≥0) (A : Shape) (x : Site) (f : Kernel) :
    (∑' u, ∑' z, ENNReal.ofReal (attachWeight L A u) * twoPoint L β (z-u) * f (z-x)) =
      ∑' a : A, propagate L β f (a.val-x) := by
  have ha (u) : ENNReal.ofReal (attachWeight L A u) =
      ∑' a : A, ENNReal.ofReal (interaction L (u-a)) := by
    rw [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
      tsum_fintype]
    exact (Finset.sum_attach A (fun i => ENNReal.ofReal (interaction L (u-i)))).symm
  simp only [ha, ← ENNReal.tsum_mul_right]
  simp_rw [tsum_comm (f := fun z (a : A) =>
    ENNReal.ofReal (interaction L (_ - a.val)) * twoPoint L β (z-_) * f (z-x))]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← (Equiv.addLeft a.val).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← (Equiv.addLeft (a.val+u)).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [show a.val+u+y-x = a.val-x+u+y by abel]
private theorem end_control (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B U : Shape) :
    Controls (phasedPathEndDeficit L β A B U)
      ((36 * susceptibility L β) ^ 2 * links A B (W L β)) := by
  let t := twoPoint L β
  let p := fun (C : Shape) u z => ENNReal.ofReal (attachWeight L C u) * t (z-u)
  let D := fun u v z y => vertexDeficit L β U u z v y
  have hd (u v z y) : ‖(D u v z y : ℂ)‖ₑ ≤ t (z-u) * t (y-v) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Auxiliary47.vertexDeficit_nonneg _ _ _ _ _ _ _)]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      (ENNReal.ofReal_toReal_le.trans ?_)
    unfold t
    rw [← Auxiliary13.percolationMeasure_mem_cluster, ← Auxiliary13.percolationMeasure_mem_cluster]
    exact mul_le_mul' (measure_mono fun ω h => Auxiliary47.clusterOff_subset_cluster U ω u h)
      (measure_mono fun ω h => Auxiliary47.clusterOff_subset_cluster U ω v h)
  let R := W L β
  let H := 36 * susceptibility L β
  have hp (C : Shape) (x : Site) : (∑' u, ∑' z, p C u z * R (z-x)) ≤
      ∑' c : C, H * R (c.val-x) := by
    rw [sum_extend L β C x R]
    exact tsum_le_tsum fun c => W_prop hL hb _
  have hg (u v z y : Site) : Controls (fun k => F16.latticePhase k (y-z) * (D u v z y : ℂ))
      (t (z-u) * t (y-v) * R (y-z)) := by
    simp_rw [mul_comm _ (D u v z y : ℂ)]
    exact ((phase _).scale _).mono (mul_le_mul' (hd u v z y)
      (add_le_add (le_add_right le_self_add) le_rfl))

  have h (u v) : Controls (fun k => ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) *
      ∑' z, ∑' y, F16.latticePhase k (y-z) * (D u v z y : ℂ))
      (∑' z, ∑' y, p A u z * (p B v y * R (y-z))) := by
    refine ((controls_tsum (fun z => controls_tsum (hg u v z))).scale _).mono ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (attachWeight_nonneg _ _ _) (attachWeight_nonneg _ _ _)),
      ENNReal.ofReal_mul (attachWeight_nonneg _ _ _)]
    simp only [← ENNReal.tsum_mul_left, p]
    exact tsum_le_tsum fun z => tsum_le_tsum fun y => le_of_eq (by ac_rfl)
  refine (controls_tsum fun u => controls_tsum (h u)).mono ?_
  calc
    _ ≤ ∑' u, ∑' z, p A u z * ∑' b : B, H * R (b.val-z) := by
      refine tsum_le_tsum fun u => ?_
      rw [tsum_comm]
      refine tsum_le_tsum fun z => ?_
      simp only [ENNReal.tsum_mul_left]
      simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (hp B z) (p A u z)
    _ = ∑' b : B, H * ∑' u, ∑' z, p A u z * R (z-b.val) := by
      simp only [← ENNReal.tsum_mul_left]
      conv_lhs => enter [1,u]; rw [tsum_comm]
      rw [tsum_comm]
      refine tsum_congr fun b => ?_
      refine tsum_congr fun u => tsum_congr fun z => ?_
      unfold R
      rw [← W_neg, neg_sub, mul_left_comm]
    _ ≤ ∑' b : B, H * ∑' a : A, H * R (a.val-b.val) :=
      tsum_le_tsum fun b => mul_le_mul_right (hp A b) _
    _ = _ := by
      unfold links
      rw [tsum_comm (f := fun a : (A : Set Site) => fun b : (B : Set Site) => W L β (b.val-a.val))]
      simp only [← ENNReal.tsum_mul_left, sq, mul_assoc, H, R]
      exact tsum_congr fun b => tsum_congr fun a => by rw [← W_neg, neg_sub]

private theorem path_control (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    Controls (phasedPathDeficit L β (m+1))
      (2 * 36 ^ (m+2) * susceptibility L β ^ (m+3) * radius L β) := by
  let F := fun (A : Tuple (m+1)) k => ((pathWeight L A).toReal : ℂ) *
    phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) k
  have he : phasedPathDeficit L β (m+1) = average L β F := by
    funext k
    unfold phasedPathDeficit rootBracketComplex average
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    obtain ⟨A, ha⟩ := (hω 0).exists_finset_coe
    simp only [← ha, F16.pathSum, finLift_coe, Complex.real_smul, F, tuples]
    rw [ha]
    rfl
  rw [he]
  refine (controls_average L β (F := F) (fun A =>
    (end_control hL hb (A 0) (A (Fin.rev 0)) (pathUnion A)).scaleReal (pathWeight L A))).mono ?_
  refine le_trans (b := (36 * susceptibility L β) ^ 2 * chain L β (m+1) (W L β))
    (positive_le _ _ _ fun A => le_of_eq (mul_left_comm _ _ _)) ?_
  exact (mul_le_mul_right (chain_W hL hb m) _).trans_eq (by ring)

private theorem path_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Tuple n → E)
    (m : Tuple n → ℝ≥0∞) (h : ∀ A, ‖F A‖ₑ ≤ m A) :
    ‖∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ •
      F16.pathSum L n F ω (cluster ω 0) ∂percolationMeasure L β‖ₑ ≤
      positive L β (fun A => pathWeight L A * m A) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  obtain ⟨K,hK⟩ := (hω 0).exists_finset_coe
  simp only [← hK, F16.pathSum, finLift_coe, eNorm_smul, tuples]
  rw [hK, div_eq_mul_inv, mul_comm _ (_ : ℝ≥0∞)⁻¹]
  refine mul_le_mul' ?_ (eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun A => ?_))
  · rw [← ENNReal.toReal_inv, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · rw [eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul' ENNReal.ofReal_toReal_le (h A.val)

/-- Integrate a path test dominated by a translation-invariant test of one member. -/
theorem pathIntegralNormLe {L n : ℕ} {β : ℝ≥0} [NeZero n]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (i : Fin n) (F : (Fin n → Finset (Fin 6 → ℤ)) → E)
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) (hf : ∀ z A, f ((· + z) '' A) = f A)
    (a : ℝ≥0∞)
    (h : ∀ A, ‖F A‖ₑ ≤ a * ((A 0).card * ((A (Fin.rev 0)).card : ℝ≥0∞)) * f (A i)) :
    ‖∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ •
      F16.pathSum L n F ω (cluster ω 0) ∂percolationMeasure L β‖ₑ ≤
      a * (susceptibility L β ^ n * volumeBiased L β f) := by
  refine (path_norm hb F _ h).trans ((positive_le L β a ?_).trans
    (mul_le_mul_right (path_marginal hL hb hG f hf i) a))
  intro A
  apply le_of_eq
  simp only [shapes]
  ac_rfl

/-- Bound the curvature by the weighted contact-path estimate. -/
theorem phasedPathCurvature {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    ContDiffAt ℝ 2 (phasedPathDeficit L β (m+1)) 0 ∧
    |(Laplacian.laplacian (phasedPathDeficit L β (m+1)) 0).re| ≤
      6 * (2 * 36 ^ (m+2) * chiReal L β ^ (m+3) *
        (1 + ENNReal.ofReal (entryQJ L) + ENNReal.ofReal (xiSqReal L β)).toReal) := by
  have h := path_control hL hb m
  have ht := (susceptibility_lt_top hb).ne
  have hfinite : 2 * 36 ^ (m+2) * susceptibility L β ^ (m+3) * radius L β ≠ ⊤ := by
    unfold radius
    finiteness
  refine ⟨(h hfinite).1.contDiffAt, ?_⟩
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ← chiReal_coe, radius] using
    Controls.curvature h hfinite

end Auxiliary896
end Z6
