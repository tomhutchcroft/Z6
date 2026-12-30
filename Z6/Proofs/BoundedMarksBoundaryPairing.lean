module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm

/-! # The common-boundary pairing for bounded marks -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary142

open scoped Pointwise

private abbrev Site := Fin 6 → ℤ
private abbrev Mark := Set Site → ℂ
private abbrev Config := Bond → Bool

private noncomputable abbrev T := contactOperator
private noncomputable abbrev B (L : ℕ) (β : ℝ≥0) := markedBlock L β (fun _ _ _ _ => 1)
private noncomputable abbrev D (L : ℕ) (β : ℝ≥0) (g : Mark) := T L β (T L β g) - B L β g

private noncomputable def weighted (u : Mark) (ω : Config) : ℂ :=
  (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * u (cluster ω 0)

private noncomputable def weight (L : ℕ) (β : ℝ≥0) (q : Auxiliary93.Boundary) : ℝ :=
  1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))

private noncomputable def boundaryPair (L : ℕ) (β : ℝ≥0) (f g : Mark)
    (q : Auxiliary93.Boundary) : ℂ :=
  (weight L β q : ℂ) * (conj (f q.2.1) * g q.2.2)

private noncomputable def contactTerm (L : ℕ) (f : Mark) (A : Finset Site) (ω : Config)
    (C : clustersOff A ω) : ℂ :=
  (((C : Set Site).encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A C).toReal : ℂ) * f C

private def ContactRows (L : ℕ) (β : ℝ≥0) (f : Mark) : Prop :=
  ∀ A : Finset Site, (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm L f A ω)) ∧
    Integrable (fun ω => ∑' C, contactTerm L f A ω C) (percolationMeasure L β)

private noncomputable def blockTerm (L : ℕ) (β : ℝ≥0) (f : Mark) (A C : Finset Site)
    (z : Site) : ℂ :=
  markedContactKernel L β (fun _ _ _ _ => 1) A (z +ᵥ C) *
    f ((z +ᵥ C : Finset Site) : Set Site)

private noncomputable def blockRow (L : ℕ) (β : ℝ≥0) (f : Mark) (A C : Finset Site) : ℂ :=
  (∑' z, blockTerm L β f A C z) / ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)

private def BlockRows (L : ℕ) (β : ℝ≥0) (f : Mark) : Prop :=
  (∀ A C, Summable (blockTerm L β f A C)) ∧
    ∀ A, Integrable (weighted (finLift (blockRow L β f A))) (percolationMeasure L β)

private theorem blockTerm_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (f : Mark)
    (hcov : ∀ (z : Site) (A : Set Site), f ((· + z) '' A) = mFourier z θ * f A)
    (A C : Finset Site) (z : Site) :
    blockTerm L β f A C z =
      ((Auxiliary93.kernel L β A (C.image (· + z))).toReal : ℂ) * mFourier z θ * f (C : Set Site) := by
  rw [blockTerm, Auxiliary257.finset_vadd_eq_image, Auxiliary257.markedContactKernel_one, Finset.coe_image,
    hcov, mul_assoc]
  rfl

private theorem tsum_add_mul {ι : Type*} (c : ℂ) {f g : ι → ℂ}
    (hf : Summable f) (hg : Summable g) :
    (∑' x, (f x + c * g x)) = (∑' x, f x) + c * (∑' x, g x) := by
  rw [hf.tsum_add (hg.mul_left c), tsum_mul_left]

private theorem integral_add_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℂ) {f g : α → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + c * g x ∂μ) = (∫ x, f x ∂μ) + c * ∫ x, g x ∂μ := by
  rw [integral_add hf (hg.const_mul c), integral_const_mul]

private theorem finLift_add_mul (f g : Finset Site → ℂ) (c : ℂ) :
    finLift (fun A => f A + c * g A) = fun A => finLift f A + c * finLift g A := by
  funext A
  by_cases hA : A.Finite <;> simp [finLift, hA]

private theorem contact_add_mul {L : ℕ} {β : ℝ≥0} {f g : Mark}
    (hf : ContactRows L β f) (hg : ContactRows L β g) (c : ℂ) :
    T L β (fun A => f A + c * g A) = fun A => T L β f A + c * T L β g A := by
  unfold T contactOperator
  rw [← finLift_add_mul]
  apply congrArg finLift
  funext A
  obtain ⟨hfs, hfi⟩ := hf A
  obtain ⟨hgs, hgi⟩ := hg A
  have h : ∀ᵐ ω ∂percolationMeasure L β,
      (∑' C, contactTerm L (fun K => f K + c * g K) A ω C) =
        (∑' C, contactTerm L f A ω C) + c * ∑' C, contactTerm L g A ω C := by
    filter_upwards [hfs, hgs] with ω hs ht
    rw [← tsum_add_mul c hs ht]
    apply tsum_congr
    intro C
    unfold contactTerm
    ring
  change _ * (∫ ω, ∑' C, contactTerm L (fun K => f K + c * g K) A ω C
    ∂percolationMeasure L β) = _
  rw [integral_congr_ae h, integral_add_mul c hfi hgi]
  simp only [contactTerm]
  ring

private theorem block_add_mul {L : ℕ} {β : ℝ≥0} {f g : Mark}
    (hf : BlockRows L β f) (hg : BlockRows L β g) (c : ℂ) :
    B L β (fun A => f A + c * g A) = fun A => B L β f A + c * B L β g A := by
  have hrow (A C : Finset Site) :
      blockRow L β (fun K => f K + c * g K) A C =
        blockRow L β f A C + c * blockRow L β g A C := by
    have ht (z : Site) : blockTerm L β (fun K => f K + c * g K) A C z =
        blockTerm L β f A C z + c * blockTerm L β g A C z := by
      unfold blockTerm
      ring
    unfold blockRow
    simp_rw [ht]
    rw [tsum_add_mul c (hf.1 A C) (hg.1 A C)]
    simp only [div_eq_mul_inv]
    ring
  unfold B markedBlock
  rw [← finLift_add_mul]
  apply congrArg finLift
  funext A
  change volumeBiasedComplex L β (fun _ => finLift (blockRow L β (fun K => f K + c * g K) A)) =
    volumeBiasedComplex L β (fun _ => finLift (blockRow L β f A)) +
      c * volumeBiasedComplex L β (fun _ => finLift (blockRow L β g A))
  have heq : finLift (blockRow L β (fun K => f K + c * g K) A) =
      fun K => finLift (blockRow L β f A) K + c * finLift (blockRow L β g A) K := by
    rw [← finLift_add_mul]
    exact congrArg finLift (funext (hrow A))
  rw [heq]
  unfold volumeBiasedComplex
  have h (ω : Config) :
      weighted (fun K => finLift (blockRow L β f A) K + c * finLift (blockRow L β g A) K) ω =
        weighted (finLift (blockRow L β f A)) ω + c * weighted (finLift (blockRow L β g A)) ω := by
    unfold weighted
    ring
  change (∫ ω, weighted (fun K => finLift (blockRow L β f A) K +
    c * finLift (blockRow L β g A) K) ω ∂percolationMeasure L β) / _ =
    (∫ ω, weighted (finLift (blockRow L β f A)) ω ∂percolationMeasure L β) / _ +
      c * ((∫ ω, weighted (finLift (blockRow L β g A)) ω ∂percolationMeasure L β) / _)
  simp_rw [h]
  rw [integral_add_mul c (hf.2 A) (hg.2 A)]
  simp only [div_eq_mul_inv]
  ring

private theorem residual_add_mul {L : ℕ} {β : ℝ≥0} {f g : Mark}
    (hf : ContactRows L β f) (hg : ContactRows L β g)
    (htf : ContactRows L β (T L β f)) (htg : ContactRows L β (T L β g))
    (hbf : BlockRows L β f) (hbg : BlockRows L β g) (c : ℂ) (A : Set Site) :
    D L β (fun K => f K + c * g K) A = D L β f A + c * D L β g A := by
  simp only [D, Pi.sub_apply, contact_add_mul hf hg c, contact_add_mul htf htg c,
    block_add_mul hbf hbg c]
  ring

private noncomputable def polar (a b s t : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * ((s - a - b) - Complex.I * (t - a - b))

private theorem polar_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b s t : α → ℂ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hs : Integrable s μ) (ht : Integrable t μ) :
    Integrable (fun x => polar (a x) (b x) (s x) (t x)) μ ∧
    (∫ x, polar (a x) (b x) (s x) (t x) ∂μ) =
      polar (∫ x, a x ∂μ) (∫ x, b x ∂μ) (∫ x, s x ∂μ) (∫ x, t x ∂μ) := by
  have hsa : Integrable (fun x => s x - a x - b x) μ := (hs.sub ha).sub hb
  have hta : Integrable (fun x => t x - a x - b x) μ := (ht.sub ha).sub hb
  have hsa' : Integrable (fun x => s x - a x) μ := hs.sub ha
  have hta' : Integrable (fun x => t x - a x) μ := ht.sub ha
  refine ⟨(hsa.sub (hta.const_mul Complex.I)).const_mul _, ?_⟩
  unfold polar
  rw [integral_const_mul, integral_sub hsa (hta.const_mul Complex.I), integral_const_mul,
    integral_sub hsa' hb, integral_sub hs ha, integral_sub hta' hb, integral_sub ht ha]

private theorem polar_pair (w a b p q : ℂ) :
    polar (w * (conj a * p)) (w * (conj b * q))
      (w * (conj (a + b) * (p + q)))
      (w * (conj (a + Complex.I * b) * (p + Complex.I * q))) =
        w * (conj a * q) := by
  simp only [polar, map_add, map_mul, Complex.conj_I]
  have hI := Complex.I_mul_I
  linear_combination (w * (conj b * (p + Complex.I * q) - conj a * q)) / 2 * hI

private theorem vb_sq_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Mark) (F : ℝ≥0) (hf : ∀ A : Finset Site, A.Nonempty → ‖f A‖ ≤ F) :
    volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  let K : ℝ≥0∞ := (F : ℝ≥0∞) ^ 2
  rw [Auxiliary257.volumeBiased_congr hβ (F₂ := fun A => min ((‖f A‖₊ : ℝ≥0∞) ^ 2) K) (by
    intro A hA hne
    rw [eq_comm, min_eq_left]
    have hbound := hf hA.toFinset (by simpa using hne)
    rw [hA.coe_toFinset] at hbound
    exact pow_le_pow_left' (by exact_mod_cast hbound) 2)]
  exact Auxiliary257.vb_lt_top hβ _ K (by simp [K]) fun _ => min_le_right _ _

private theorem integrable_rootedLaw {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {u : Mark}
    (hu : Integrable (weighted u) (percolationMeasure L β)) :
    Integrable (fun p => u p.1) (rootedLaw L β) := by
  refine ⟨(Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable, ?_⟩
  change (∫⁻ p, ‖u p.1‖ₑ ∂rootedLaw L β) < ⊤
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => ‖u A‖ₑ), volumeBiased]
  have heq : ∀ᵐ ω ∂percolationMeasure L β, ‖weighted u ω‖ₑ =
      ((cluster ω 0).encard : ℝ≥0∞) * ‖u (cluster ω 0)‖ₑ := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    rw [weighted, eNorm_mul, Auxiliary93.enorm_real _ hω]
  rw [← lintegral_congr_ae heq]
  exact (ENNReal.div_ne_top hu.2.ne
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne').lt_top

private theorem ae_boundary_nonempty {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ q ∂boundaryMeasure L β,
      (q.2.1.Finite ∧ q.2.1.Nonempty) ∧ (q.2.2.Finite ∧ q.2.2.Nonempty) := by
  rw [Auxiliary93.boundary_atoms hβ, Measure.ae_sum_iff]
  rintro ⟨C, A, B'⟩
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [Auxiliary93.raw, Auxiliary93.edge]
  obtain rfl | hB := B'.eq_empty_or_nonempty
  · simp [Auxiliary93.raw, Auxiliary93.edge]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact ⟨⟨Finset.finite_toSet A, hA.to_set⟩, ⟨Finset.finite_toSet B', hB.to_set⟩⟩

private theorem boundary_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hmass : boundaryMass L β < ⊤)
    (f g : Mark) (F G : ℝ≥0)
    (hf : ∀ A : Finset Site, A.Nonempty → ‖f A‖ ≤ F)
    (hg : ∀ A : Finset Site, A.Nonempty → ‖g A‖ ≤ G) :
    ‖∫ q, boundaryPair L β f g q ∂boundaryMeasure L β‖ ≤ (boundaryMass L β).toReal * F * G := by
  have hle : (∫⁻ q, ‖boundaryPair L β f g q‖ₑ ∂boundaryMeasure L β) ≤
      ((F : ℝ≥0∞) * (G : ℝ≥0∞)) * boundaryMass L β := by
    rw [boundaryMass, ← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [ae_boundary_nonempty hβ] with q hq
    obtain ⟨⟨hA, hAn⟩, hB, hBn⟩ := hq
    have hfq := hf hA.toFinset (by simpa using hAn)
    have hgq := hg hB.toFinset (by simpa using hBn)
    rw [hA.coe_toFinset] at hfq
    rw [hB.coe_toFinset] at hgq
    rw [boundaryPair, eNorm_mul, eNorm_mul, ← ofReal_norm (conj (f q.2.1)),
      Complex.norm_conj, ← ofReal_norm (g q.2.2), ← ofReal_norm ((weight L β q : ℝ) : ℂ),
      Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ weight L β q from Auxiliary257.bw_nonneg L β _ _ _)]
    change ENNReal.ofReal (weight L β q) * _ ≤ _ * ENNReal.ofReal (weight L β q)
    rw [mul_comm (ENNReal.ofReal (weight L β q))]
    have hfq' : ENNReal.ofReal ‖f q.2.1‖ ≤ (F : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hfq
    have hgq' : ENNReal.ofReal ‖g q.2.2‖ ≤ (G : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hgq
    exact mul_le_mul_left (mul_le_mul' hfq' hgq') _
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp_rw [ofReal_norm]
  have hfin : ((F : ℝ≥0∞) * (G : ℝ≥0∞)) * boundaryMass L β ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hmass.ne
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, mul_comm, mul_left_comm, mul_assoc] using
    ENNReal.toReal_mono hfin hle

private theorem finish_pairing {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Mark) (F G : ℝ≥0) (hfCov : IsCovariant θ f) (hgCov : IsCovariant θ g)
    (hf : ∀ A : Finset Site, A.Nonempty → ‖f A‖ ≤ F)
    (hg : ∀ A : Finset Site, A.Nonempty → ‖g A‖ ≤ G)
    (hmass : boundaryMass L β < ⊤)
    (diag : ∀ (u : Mark),
      (∀ (z : Site) (A : Set Site), u ((· + z) '' A) = mFourier z θ * u A) →
      ∀ (K : ℝ≥0), (∀ A : Finset Site, A.Nonempty → ‖u A‖ ≤ K) →
        ContactRows L β u ∧ ContactRows L β (T L β u) ∧ BlockRows L β u ∧
        Integrable (weighted (fun A => conj (u A) * D L β u A)) (percolationMeasure L β) ∧
        Integrable (boundaryPair L β u u) (boundaryMeasure L β) ∧
        clusterInner L β u (D L β u) = ∫ q, boundaryPair L β u u q ∂boundaryMeasure L β) :
    Integrable (fun q => conj (f q.1) * D L β g q.1) (rootedLaw L β) ∧
    boundaryMass L β < ⊤ ∧
    ‖clusterInner L β f (D L β g)‖ ≤ (boundaryMass L β).toReal * F * G := by
  let delta := D L β g
  change Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧
    boundaryMass L β < ⊤ ∧ ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G
  let f' := Auxiliary257.fFin f
  let g' := Auxiliary257.fFin g
  have hfc (z : Site) (A : Set Site) : f' ((· + z) '' A) = mFourier z θ * f' A :=
    Auxiliary257.fFin_cov hfCov z A
  have hgc (z : Site) (A : Set Site) : g' ((· + z) '' A) = mFourier z θ * g' A :=
    Auxiliary257.fFin_cov hgCov z A
  have hfb (A : Finset Site) (hA : A.Nonempty) : ‖f' A‖ ≤ F := by
    simpa only [f', Auxiliary257.fFin_of_finite (Finset.finite_toSet A)] using hf A hA
  have hgb (A : Finset Site) (hA : A.Nonempty) : ‖g' A‖ ≤ G := by
    simpa only [g', Auxiliary257.fFin_of_finite (Finset.finite_toSet A)] using hg A hA
  let plus (c : ℂ) : Mark := fun A => f' A + c * g' A
  have hplus (c : ℂ) (z : Site) (A : Set Site) :
      plus c ((· + z) '' A) = mFourier z θ * plus c A := by
    change f' ((· + z) '' A) + c * g' ((· + z) '' A) =
      mFourier z θ * (f' A + c * g' A)
    rw [hfc z A, hgc z A]
    ring
  have hbplus (c : ℂ) (A : Finset Site) (hA : A.Nonempty) :
      ‖plus c A‖ ≤ (↑(F + ‖c‖₊ * G) : ℝ) := by
    push_cast
    calc
      _ ≤ ‖f' A‖ + ‖c * g' A‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        exact add_le_add (hfb A hA) (mul_le_mul_of_nonneg_left (hgb A hA) (norm_nonneg c))

  obtain ⟨hfT, hfTT, hfB, hfi, hfbnd, hfe⟩ := diag f' hfc F hfb
  obtain ⟨hgT, hgTT, hgB, hgi, hgbnd, hge⟩ := diag g' hgc G hgb
  obtain ⟨-, -, -, hsi, hsbnd, hse⟩ := diag (plus 1) (hplus 1) _ (hbplus 1)
  obtain ⟨-, -, -, hti, htbnd, hte⟩ := diag (plus Complex.I) (hplus Complex.I) _ (hbplus Complex.I)

  let mixed : Mark := fun A => conj (f' A) * D L β g' A
  have hres (c : ℂ) (A : Set Site) :
      D L β (plus c) A = D L β f' A + c * D L β g' A :=
    residual_add_mul hfT hgT hfTT hgTT hfB hgB c A
  have hw (ω : Config) :
      polar (weighted (fun A => conj (f' A) * D L β f' A) ω)
        (weighted (fun A => conj (g' A) * D L β g' A) ω)
        (weighted (fun A => conj (plus 1 A) * D L β (plus 1) A) ω)
        (weighted (fun A => conj (plus Complex.I A) * D L β (plus Complex.I) A) ω) =
      weighted mixed ω := by
    unfold weighted mixed
    beta_reduce
    rw [hres 1, hres Complex.I]
    simp only [plus, one_mul]
    exact polar_pair _ _ _ _ _
  obtain ⟨hmi, hme⟩ := polar_integral hfi hgi hsi hti
  simp_rw [hw] at hmi hme
  have hbnd (q : Auxiliary93.Boundary) :
      polar (boundaryPair L β f' f' q) (boundaryPair L β g' g' q)
        (boundaryPair L β (plus 1) (plus 1) q)
        (boundaryPair L β (plus Complex.I) (plus Complex.I) q) =
      boundaryPair L β f' g' q := by
    simp only [boundaryPair, plus, one_mul]
    exact polar_pair _ _ _ _ _
  obtain ⟨-, hbnde⟩ := polar_integral hfbnd hgbnd hsbnd htbnd
  simp_rw [hbnd] at hbnde
  have hpair : clusterInner L β f' (D L β g') =
      ∫ q, boundaryPair L β f' g' q ∂boundaryMeasure L β := by
    have hvol :
        clusterInner L β f' (D L β g') =
          polar (clusterInner L β f' (D L β f')) (clusterInner L β g' (D L β g'))
            (clusterInner L β (plus 1) (D L β (plus 1)))
            (clusterInner L β (plus Complex.I) (D L β (plus Complex.I))) := by
      unfold clusterInner volumeBiasedComplex
      change ((∫ ω, weighted mixed ω ∂percolationMeasure L β) / _) = _
      rw [hme]
      unfold polar weighted
      simp only [div_eq_mul_inv]
      ring
    rw [hvol, hfe, hge, hse, hte, ← hbnde]

  have hD : delta = D L β g' :=
    congrArg₂ (· - ·) (congrArg (T L β) (Auxiliary257.contactOperator_fFin L β g))
      (Auxiliary257.markedBlock_fFin L β (fun _ _ _ _ => 1) g)
  have hcomp (A : Set Site) (hA : A.Finite) : mixed A = conj (f A) * delta A := by
    simp only [mixed, f', Auxiliary257.fFin_of_finite hA, hD]
  have hroot := integrable_rootedLaw hβ hmi
  refine ⟨hroot.congr ((Auxiliary257.ae_rootedLaw_finite L β).mono fun q hq => hcomp q.1 hq), hmass, ?_⟩
  have heq : clusterInner L β f' (D L β g') = clusterInner L β f delta := by
    unfold clusterInner volumeBiasedComplex
    congr 1
    refine integral_congr_ae ((Auxiliary257.ae_cluster_finite hβ).mono fun ω hω => ?_)
    exact congrArg (fun x : ℂ => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * x)
      (hcomp (cluster ω 0) hω)
  rw [← heq, hpair]
  exact boundary_bound hβ hmass f' g' F G hfb hgb

end Auxiliary142

open Auxiliary142 in

set_option linter.unusedVariables false in
theorem bounded_marks_boundary_pairing_of_inputs
    (h_contact_operator_boundary_form :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
        (f : Set (Fin 6 → ℤ) → ℂ)
        (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
          f ((· + z) '' A) = mFourier z θ * f A)
        (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤),
      let G := flowG L β
      let χ := chiReal L β
      let kernel (A B : Finset (Fin 6 → ℤ)) :=
        ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
          ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
            ENNReal.ofReal (attachWeight L B v)
      let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
        ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
      let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
        (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
      let 𝓑 := finLift fun A =>
        volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
      let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
        1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
      let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
        conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
      let diff (A : Set (Fin 6 → ℤ)) :=
        conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
      let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
        (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
      let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
          (ω : Bond → Bool) (B : clustersOff A ω) :=
        (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
          ((mergeRate L A B).toReal : ℂ) * g B
      (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
      (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
        ∀ A : Finset (Fin 6 → ℤ),
          (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
          Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
      (∀ A : Finset (Fin 6 → ℤ),
        Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
      Integrable (weighted diff) (percolationMeasure L β) ∧
      Integrable integrand (boundaryMeasure L β) ∧
      (volumeBiasedComplex L β (fun _ A => diff A) =
        ∫ q, integrand q ∂boundaryMeasure L β) ∧
      boundaryMass L β =
        ∫⁻ q, ENNReal.ofReal (boundaryWeight q) ∂boundaryMeasure L β)
    (h_alternating_cluster_kernel :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      open Classical in
      let Site := Fin 6 → ℤ
      let Shape := {A : Finset Site // A.Nonempty}
      let shift : Shape → Site → Shape := fun A z =>
        ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
      let covariant := fun a : Shape → Site => ∀ A z, a (shift A z) = a A + z
      let rep := fun (a : Shape → Site) A => shift A (-a A)
      let weight := fun (a : Shape → Site) (A : Shape) =>
        (volumeBiased L β (finLift fun C =>
          if h : C.Nonempty then if rep a ⟨C, h⟩ = A then 1 else 0 else 0)).toReal
      let contact := fun (A C : Shape) =>
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u *
          (twoPointOff L β (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v
      let kernel := fun (A C : Shape) =>
        ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ *
          ∑' z : Site, mFourier z θ * (contact A (shift C z) : ℂ)
      let l2 := fun a (f : Shape → ℂ) => Summable (fun A => weight a A * ‖f A‖ ^ 2)
      let inner := fun a (f g : Shape → ℂ) => ∑' A, (weight a A : ℂ) * conj (f A) * g A
      let B := fun a (f : Shape → ℂ) A => ∑' C, (weight a C : ℂ) * kernel A C * f C
      let X := fun A : Shape => fourierMark θ (A.1 : Set Site)
      let u := fun A => X A / (Real.sqrt (phi L β θ) : ℂ)
      let project := fun a f A => u A * inner a u f
      (∀ A C, (∀ x : Site, Summable (fun y => attachWeight L A.1 x *
          (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y)) ∧
        Summable (fun x : Site => ∑' y : Site, attachWeight L A.1 x *
          (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) ∧
        Summable (fun z : Site => mFourier z θ * (contact A (shift C z) : ℂ))) ∧
      (∀ a, covariant a →
        Summable (weight a) ∧ (∑' A, weight a A) = 1 ∧ l2 a u ∧ inner a u u = 1 ∧
        (∀ f, l2 a f → l2 a (B a f) ∧
          ∀ A, Summable (fun C => (weight a C : ℂ) * kernel A C * f C)) ∧
        (∃ M > (0 : ℝ), ∀ f, l2 a f →
          (∑' A, weight a A * ‖B a f A‖ ^ 2) ≤ M * ∑' A, weight a A * ‖f A‖ ^ 2) ∧
        (∀ f g, l2 a f → l2 a g →
          Summable (fun A => (weight a A : ℂ) * conj (f A) * B a g A) ∧
          Summable (fun A => (weight a A : ℂ) * conj (B a f A) * g A) ∧
          inner a f (B a g) = inner a (B a f) g) ∧
        ∀ f, l2 a f →
          Summable (fun A => (weight a A : ℂ) * conj (u A) * f A) ∧
          l2 a (project a f) ∧ inner a u (f - project a f) = 0) ∧
      ∀ a b, covariant a → covariant b →
        let U := fun (f : Shape → ℂ) A => mFourier (a A) θ * f (rep a A)
        let V := fun (g : Shape → ℂ) A => mFourier (b A) θ * g (rep b A)
        (∀ A, rep a A = A → weight b (rep b A) = weight a A) ∧
        (∀ f A, rep a A = A → V (U f) A = f A) ∧
        (∀ g A, rep b A = A → U (V g) A = g A) ∧
        ∀ f, l2 a f → l2 b (U f) ∧ inner b (U f) (U f) = inner a f f ∧
          (∀ A, rep b A = A → B b (U f) A = U (B a f) A))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
    (hfCov : IsCovariant θ f) (hgCov : IsCovariant θ g)
    (hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
    (hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G) :
    let B := markedBlock L β (fun _ _ _ _ => 1)
    let delta := contactOperator L β (contactOperator L β g) - B g
    (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
      markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) * g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
    Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G := by
  intro block delta
  constructor
  · intro A C
    have heq (z : Site) :
        markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) *
          g ((· + z) '' (C : Set Site)) =
        ((Auxiliary93.kernel L β A (C.image (· + z))).toReal : ℂ) * mFourier z θ * g C := by
      have hgz := Auxiliary257.fFin_cov hgCov z (C : Set Site)
      rw [Auxiliary257.fFin_of_finite ((Finset.finite_toSet C).image (· + z)),
        Auxiliary257.fFin_of_finite (Finset.finite_toSet C)] at hgz
      rw [Auxiliary257.markedContactKernel_one, hgz, mul_assoc]
      rfl
    simp_rw [heq]
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp [Auxiliary93.kernel, attachWeight]
    obtain rfl | hC := C.eq_empty_or_nonempty
    · simp [Auxiliary93.kernel, attachWeight]
    let term (z : Site) : ℝ :=
      ∑' u : Site, ∑' v : Site, attachWeight L A u *
        (twoPointOff L β (A ∪ C.image (· + z)) u v).toReal *
          attachWeight L (C.image (· + z)) v
    have hs : Summable (fun z : Site => mFourier z θ * (term z : ℂ)) := by
      have hs := ((h_alternating_cluster_kernel L hL β hβ θ).1 ⟨A, hA⟩ ⟨C, hC⟩).2.2
      beta_reduce at hs
      simpa only [term, Finset.map_eq_image, Equiv.coe_toEmbedding, Equiv.coe_addRight] using hs
    refine (hs.mul_right (g C)).congr fun z => ?_
    rw [Auxiliary93.kernel_real L β A (C.image (· + z)) hA (hC.image _)]
    simp only [term, mul_comm (mFourier z θ)]
  -- Testing with the constant mark at zero frequency gives the finiteness of the mass.
  have hone := h_contact_operator_boundary_form L hL β hβ 0 (fun _ => (1 : ℂ))
    (fun z A => by simp [mFourier])
    (Auxiliary257.vb_lt_top hβ _ 1 ENNReal.one_ne_top fun A => by simp)
  have hmass : boundaryMass L β < ⊤ := by
    have hi := hone.2.2.2.2.1.2
    rw [boundaryMass]
    simpa only [HasFiniteIntegral, Auxiliary257.enorm_integrand_one, overlapFactor] using hi

  have diag (u : Mark)
      (hu : ∀ (z : Site) (A : Set Site), u ((· + z) '' A) = mFourier z θ * u A)
      (K : ℝ≥0) (hK : ∀ A : Finset Site, A.Nonempty → ‖u A‖ ≤ K) :
      ContactRows L β u ∧ ContactRows L β (T L β u) ∧ BlockRows L β u ∧
        Integrable (weighted (fun A => conj (u A) * D L β u A)) (percolationMeasure L β) ∧
        Integrable (boundaryPair L β u u) (boundaryMeasure L β) ∧
        clusterInner L β u (D L β u) = ∫ q, boundaryPair L β u u q ∂boundaryMeasure L β := by
    obtain ⟨hs, ht, hk, hd, hi, he, -⟩ :=
      h_contact_operator_boundary_form L hL β hβ θ u hu (vb_sq_lt_top hβ u K hK)
    beta_reduce at hs hk hd hi he
    rw [Auxiliary257.block_eq L β θ u hu] at hd he
    refine ⟨ht u (Or.inl rfl), ht (T L β u) (Or.inr rfl), ⟨?_, ?_⟩, hd, ?_, ?_⟩
    · intro A C
      exact (hs A C).congr fun z => (blockTerm_eq L β θ u hu A C z).symm
    · intro A
      refine (hk A).congr (Eventually.of_forall fun ω => ?_)
      apply congrArg (fun r : Finset Site → ℂ => weighted (finLift r) ω)
      funext C
      unfold blockRow
      congr 1
      exact tsum_congr fun z => (blockTerm_eq L β θ u hu A C z).symm
    · exact hi.congr (Eventually.of_forall fun q => mul_comm _ (weight L β q : ℂ))
    · exact he.trans (integral_congr_ae (Eventually.of_forall fun q => mul_comm _ (weight L β q : ℂ)))

  exact finish_pairing hβ θ f g F G hfCov hgCov hf hg hmass diag

end Z6

end
