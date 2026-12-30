module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.ExactPositiveDeficitPathHierarchy
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import all Z6.Proofs.MixedWindowEarlierRateExceptionAux
import all Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FlowVariables
/-!
# The exterior law along a distinct cluster path

In the auxiliary module, `q` weights each exterior cluster shape by its attachment rate and `T`
sums a test function against those weights. Root exposure writes the deficit as `F`, a difference
of attachment means tested against the other endpoint. The shape derivative `dQ` follows from the
lattice generator at initial time zero and the deletion factor. Differentiating that factor in
`dpair` subtracts one cycle. Truncating both shape sums and passing to the limit gives `deriveF`.

Here `m` is the mass of a tuple rooted at a specified index. Appending a cluster multiplies it by
`q`. Rerooting and reversal identify the two path insertions after summation. The two generator
terms in `splitGen` each produce a cycle, so exactly one remains. The derivative and all the
identified path and cycle terms are absolutely summable, which gives integrability of the residual
via `bracket`.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary545
noncomputable section
open Auxiliary93
variable {L n : ℕ} {b : ℝ≥0}

private theorem weight_succ (L : ℕ) (A : Tuple (n+1)) :
    pathWeight L A = ∏ i : Fin n, mergeRate L (A i.castSucc) (A i.succ) := by
  symm
  unfold pathWeight
  rw [Fin.rev_zero]
  refine Finset.prod_bij (fun i _ => i.castSucc) (fun i _ =>
    Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Fin.castSucc_injective _ h) ?_ ?_
  · intro j hj
    exact ⟨j.castPred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, by simp⟩
  · intro i _
    rw [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]

private theorem weight_snoc (L : ℕ) [NeZero n] (A : Tuple n) (B : Block) :
    pathWeight L (Fin.snoc A B : Tuple (n+1)) =
      pathWeight L A * mergeRate L (A (Fin.rev 0)) B := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [weight_succ, Fin.prod_univ_castSucc, weight_succ, Fin.rev_zero]
    simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, ← Fin.castSucc_succ]

private theorem union_snoc (A : Tuple n) (B : Block) :
    pathUnion (Fin.snoc A B : Tuple (n+1)) = pathUnion A ∪ B := by
  ext x
  simp [pathUnion, Fin.exists_fin_succ', or_comm]

open Auxiliary155 (tupleEvent siteWeight shiftTuple measurable_tupleEvent)
private abbrev last [NeZero n] (A : Tuple n) := A (Fin.rev 0)
private def m (L : ℕ) (b : ℝ≥0) [NeZero n] (i : Fin n) (A : Tuple n) :=
  (percolationMeasure L b).real (tupleEvent A) * (siteWeight (A i) 0).toReal * (pathWeight L A).toReal
private theorem mn (L : ℕ) (b : ℝ≥0) [NeZero n] (i : Fin n) (A : Tuple n) : 0 ≤ m L b i A :=
  mul_nonneg (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
private theorem ne {A : Tuple n} {ω : Config} (h : ω ∈ tupleEvent A) (i : Fin n) : (A i).Nonempty := by
  obtain ⟨x,hx⟩ := h.1 i;exact ⟨x,Finset.mem_coe.mp (hx.symm ▸ mem_cluster_self ω x)⟩
private theorem occ {X : Block} {ω : Config} (h : (X : Set Site) ∈ clusters ω) {u} (hu : u ∈ X) :
    cluster ω u = (X : Set Site) := by
  obtain ⟨x,hx⟩ := h;exact (cluster_eq_of_mem (show u ∈ cluster ω x by rw [hx];exact hu)).trans hx
private theorem atom0 (X : Auxiliary150.Shape) (ω : Config) : ω ∈ Auxiliary150.atom ∅ X ↔ (X.1 : Set Site) ∈ clusters ω := by
  obtain ⟨x,hx⟩ := X.2; rw [Auxiliary150.atom_empty_iff]
  exact ⟨fun ⟨u,_,hu⟩ => ⟨u,hu⟩, fun h => ⟨x,hx,occ h hx⟩⟩
private theorem snoc_ev (A : Tuple n) (B : Auxiliary150.Shape) :
    tupleEvent (Fin.snoc A B.1 : Tuple (n+1)) = tupleEvent A ∩ Auxiliary150.atom (pathUnion A) B := by
  ext ω
  have he : (fun j => ((Fin.snoc A B.1 : Tuple (n+1)) j : Set Site)) =
      (Fin.snoc (fun j => (A j : Set Site)) (B.1 : Set Site) : Fin (n+1) → Set Site) :=
    (Fin.comp_snoc (fun X : Block => (X : Set Site)) A B.1)
  simp only [tupleEvent, mem_ofPred_eq,mem_inter_iff,he,Fin.snoc_injective_iff,
    Fin.forall_fin_succ',Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hA,hB⟩,hi,hn⟩
    have hd : Disjoint B.1 (∅ ∪ pathUnion A) := by
      refine Finset.disjoint_left.mpr fun x hx hx' => hn ?_
      simp [pathUnion] at hx';obtain ⟨i,hi⟩ := hx'
      exact ⟨i,(occ (hA i) hi).symm.trans (occ hB hx)⟩
    refine ⟨⟨hA,hi⟩,?_⟩
    simpa using ((Auxiliary150.atom_delete hd (Finset.disjoint_empty_right _) (ω := ω)).mp ((atom0 B ω).mpr hB)).1
  · rintro ⟨⟨hA,hi⟩,hB⟩
    have hd := Auxiliary150.atom_disjoint hB
    have hs (i) : A i ⊆ pathUnion A := Finset.subset_biUnion_of_mem A (Finset.mem_univ i)
    refine ⟨⟨hA,(atom0 B ω).mp ?_⟩,hi,?_⟩
    · apply (Auxiliary150.atom_delete (A := B) (U := ∅) (V := pathUnion A) (by simpa using hd) (Finset.disjoint_empty_right _)).mpr
      refine ⟨by simpa using hB,?_⟩
      rw [← Auxiliary150.hit_iff_contact]
      rintro ⟨x,hx,y,hy,hxy,hbit⟩;simp [pathUnion] at hy;obtain ⟨i,hy⟩ := hy
      have hx' : y ∈ cluster ω x := (mem_cluster_self ω x).tail ⟨hxy,hbit⟩
      exact Finset.disjoint_left.mp hd hx (hs i (by
        have he' := (cluster_eq_of_mem hx').symm.trans (occ (hA i) hy)
        rw [← Finset.mem_coe,← he'];exact mem_cluster_self _ _))
    · rintro ⟨i,hi⟩;obtain ⟨x,hx⟩ := B.2
      exact Finset.disjoint_left.mp hd hx (hs i (by rwa [Finset.coe_inj.mp hi]))
private theorem msnoc [NeZero n] (L : ℕ) (b : ℝ≥0) (A : Tuple n) (B : Block) :
    m L b 0 (Fin.snoc A B : Tuple (n+1)) = m L b 0 A * q L b (pathUnion A) (last A) B := by
  have hd : Auxiliary150.determined (Auxiliary150.touching (pathUnion A)) (tupleEvent A) := by
    intro ω η h
    have aux (i) : (A i : Set Site) ∈ clusters ω ↔ (A i : Set Site) ∈ clusters η := by
      obtain he|hn := (A i).eq_empty_or_nonempty
      · have hz (q : Config) : (A i : Set Site) ∉ clusters q := by
          rintro ⟨x,hx⟩;have hm := mem_cluster_self q x;rw [hx,he,Finset.coe_empty] at hm; exact hm
        simp [hz]
      simp only [← atom0 ⟨A i,hn⟩]
      exact Auxiliary150.atom_determined _ _ ω η fun e he => h e
        (Auxiliary150.touch_mono (Finset.subset_biUnion_of_mem A (Finset.mem_univ i)) he.1)
    simp only [tupleEvent,mem_ofPred_eq,aux]
  have h : percolationMeasure L b (tupleEvent (Fin.snoc A B : Tuple (n+1))) =
      percolationMeasure L b (tupleEvent A) * shapeProb L b (pathUnion A) B := by
    obtain rfl|hn := B.eq_empty_or_nonempty
    · have he : tupleEvent (Fin.snoc A ∅ : Tuple (n+1)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => by simpa using ne h (Fin.last n)
      simp [he]
    rw [snoc_ev A ⟨B,hn⟩,shapeProb,percolationMeasure_eq_bernoulliPi]
    exact Auxiliary150.bernoulli_inter _ (S := Auxiliary150.touching (pathUnion A)) (T := Auxiliary150.touching B \ Auxiliary150.touching (pathUnion A)) (Set.disjoint_left.mpr fun _ h h' => h'.2 h)
      (measurable_tupleEvent A) (Auxiliary150.atom_measurable _ _) hd (Auxiliary150.atom_determined (pathUnion A) ⟨B,hn⟩)
  simp only [m,measureReal_def,h,weight_snoc,Fin.snoc_apply_zero,ENNReal.toReal_mul,q,p,w,last];ring

private def extE (n : ℕ) : Tuple n × Block ≃ Tuple (n+1) :=
  (Equiv.prodComm ..).trans (Fin.snocEquiv (fun _ => Block))
private theorem spm {ι κ : Type} {a : ι → ℝ} {c : ι → κ → ℝ} {d : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i j, 0 ≤ c i j) (hd : Summable d)
    (hs : ∀ i, Summable (c i) ∧ a i * (∑' j, c i j) ≤ d i) :
    Summable (fun p : ι × κ => a p.1 * c p.1 p.2) := by
  apply (summable_prod_of_nonneg (f := fun p : ι × κ => a p.1 * c p.1 p.2)
    (fun p => mul_nonneg (ha p.1) (hc p.1 p.2))).mpr
  refine ⟨fun i => (hs i).1.mul_left (a i), ?_⟩
  simp only [tsum_mul_left]
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (tsum_nonneg (hc i))) (fun i => (hs i).2) hd
private theorem momSucc (n : ℕ) (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    Summable fun A : Tuple (n+1) => m L b 0 A * sz (A 0) * sz (last A) ^ k := by
    induction n generalizing k with
    | zero =>
      let S (X : Block) := {ω | cluster ω 0 = (X : Set Site)}
      have hd : Pairwise (Function.onFun Disjoint S) := fun _ _ hn =>
        Set.disjoint_left.mpr fun _ h h' => hn (Finset.coe_inj.mp (Eq.trans (Eq.symm h) h'))
      have hs := hasSum_integral_iUnion (fun X : Block => measurableSet_cluster_eq 0 X) hd (moment hb 0 k).1.integrableOn
      rw [← (Equiv.funUnique (Fin 1) Block).symm.summable_iff]
      apply hs.summable.congr; intro X
      rw [setIntegral_congr_fun (measurableSet_cluster_eq 0 X) (g := fun _ => sz X ^ k)
        (by intro ω h; simp [Auxiliary78.Domain.size,show cluster ω 0 = _ from h,sz]),setIntegral_const,smul_eq_mul]
      change _ = m L b 0 (fun _ : Fin 1 => X) * sz X * sz X ^ k
      by_cases hx : 0 ∈ X
      · have he : tupleEvent (fun _ : Fin 1 => X) = S X := by
          ext ω; exact ⟨fun h => occ (h.1 0) hx,fun h => ⟨fun _ => ⟨0,h⟩,Function.injective_of_subsingleton _⟩⟩
        have hn : (X.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨0,hx⟩)
        simp [m,siteWeight,hx,he,S,sz,pathWeight_one];field_simp;simp
      simp [m,siteWeight,hx,measureReal_def,rootProb_eq]
    | succ r ih =>
      rw [← (extE (r+1)).summable_iff]
      have hs := (ih 1).mul_right (M L b k)
      have h := spm (a := fun A : Tuple (r+1) => m L b 0 A * sz (A 0))
        (c := fun A X => q L b (pathUnion A) (last A) X * sz X ^ k)
        (fun _ => mul_nonneg (mn ..) (Nat.cast_nonneg _)) (fun _ _ => mul_nonneg (qp ..) (by unfold sz;positivity)) hs
        (fun A => ⟨(qm hL hb le_rfl _ _ _).1, (mul_le_mul_of_nonneg_left (qm hL hb le_rfl _ _ _).2
          (mul_nonneg (mn ..) (Nat.cast_nonneg _))).trans_eq (by ring)⟩)
      refine h.congr fun ⟨A,X⟩ => ?_
      simp only [Function.comp,extE,Equiv.trans_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,Fin.snocEquiv_apply,msnoc,
        Fin.snoc_apply_zero,last,Fin.rev_zero,Fin.snoc_last];ring

variable [NeZero n]
private abbrev term (L : ℕ) (b : ℝ≥0) (i : Fin n) (f : Tuple n → ℂ) (A : Tuple n) :=
  (m L b i A : ℂ) * f A
private theorem mom (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    Summable fun A : Tuple n => m L b 0 A * sz (A 0) * sz (last A) ^ k := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact momSucc n hL hb k
private theorem bound (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {f : Tuple n → ℂ} {C : ℝ} (h : ∀ A, ‖f A‖ ≤ C * sz (A 0) * sz (last A)) :
    Summable (term L b 0 f) := by
  refine Summable.of_norm_bounded ((mom (n := n) hL hb 1).mul_left C) fun A => ?_
  rw [term,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mn ..),pow_one]
  exact (mul_le_mul_of_nonneg_left (h A) (mn ..)).trans_eq (by ring)
private theorem bracket {f : Tuple n → ℂ} (h : Summable (term L b 0 f)) :
    Integrable (Auxiliary547.obs L f) (percolationMeasure L b) ∧
      HasSum (term L b 0 f) (rootBracketComplex L b (F16.pathSum L n f)) := by
  let μ := percolationMeasure L b
  let K A := ((siteWeight (A (0 : Fin n)) 0).toReal : ℂ) * ((pathWeight L A).toReal : ℂ) * f A
  let H A := (tupleEvent A).indicator fun _ => K A
  have he : Auxiliary547.obs L f = fun ω => ∑' A, H A ω := by
    funext ω;rw [Auxiliary547.obs,Auxiliary547.sum_eq,← tsum_div_const];apply tsum_congr;intro A
    by_cases hA : ω ∈ tupleEvent A
    · have hh : ω ∈ Auxiliary547.occurs A ↔ 0 ∈ A 0 :=
        ⟨fun ho => by rw [← Finset.mem_coe,show (A 0 : Set Site) = _ from ho.2.2];exact mem_cluster_self _ _,
        fun hx => ⟨hA.1,hA.2,(occ (hA.1 0) hx).symm⟩⟩
      by_cases hx : 0 ∈ A 0
      · simp [H,K,hA,hh,hx,siteWeight,occ (hA.1 0) hx,Complex.real_smul,div_eq_mul_inv];ring
      simp [H,K,hA,hh,hx,siteWeight]
    have hn : ω ∉ Auxiliary547.occurs A := fun ho => hA ⟨ho.1,ho.2.1⟩
    simp [H,hn,hA]
  have hi A : Integrable (H A) μ := (integrable_const _).indicator (measurable_tupleEvent A)
  have hv A : (∫ ω, H A ω ∂μ) = term L b 0 f A := by
    rw [show H A = _ from rfl,integral_indicator (measurable_tupleEvent A),setIntegral_const,Complex.real_smul]
    simp only [term,m,K,μ,Complex.ofReal_mul];ring
  have hs : Summable fun A => ∫ ω, ‖H A ω‖ ∂μ := by
    apply h.norm.congr;intro A;rw [← hv]
    have hu : (fun ω => ‖H A ω‖) = (tupleEvent A).indicator (fun _ => ‖K A‖) := by ext; simp [H,indicator_apply,apply_ite norm]
    rw [hu,integral_indicator (measurable_tupleEvent A),setIntegral_const]
    rw [integral_indicator (measurable_tupleEvent A),setIntegral_const,norm_smul,Real.norm_of_nonneg measureReal_nonneg,smul_eq_mul]
  change _ ∧ HasSum _ (∫ ω, Auxiliary547.obs L f ω ∂μ)
  rw [he]
  refine ⟨⟨(Measurable.tsum fun A => measurable_const.indicator (measurable_tupleEvent A)).aestronglyMeasurable,?_⟩,
    (hasSum_integral_of_summable_integral_norm hi hs).congr_fun fun A => (hv A).symm⟩
  apply lt_of_le_of_lt (lintegral_mono (fun ω => eNorm_tsum_le_tsum_eNorm (f := fun A => H A ω)))
  rw [lintegral_tsum fun A => (hi A).1.eNorm]
  simp_rw [← ofReal_norm,← ofReal_integral_eq_lintegral_ofReal (hi _).norm (ae_of_all _ fun _ => norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs];exact ENNReal.ofReal_lt_top

private theorem wr (L : ℕ) (A : Tuple n) (z : Site) :
    pathWeight L (shiftTuple z A) = pathWeight L A := by
  simp only [pathWeight,Auxiliary155.shiftTuple_apply,Finset.coe_image,Auxiliary45.mergeRate_shift]
private theorem reroot {i j : Fin n} {f : Tuple n → ℂ} {a : ℂ}
    (hf : ∀ z A, f (shiftTuple z A) = f A) (h : HasSum (term L b i f) a) : HasSum (term L b j f) a := by
  let r (B : Block) (x : Site) := (siteWeight B x).toReal
  let H (i j : Fin n) (p : Tuple n × Site) := term L b i f p.1 * (r (p.1 j) p.2 : ℂ)
  have hr (B : Block) : Summable (r B) ∧ (∑' x, r B x) ≤ 1 ∧ (B.Nonempty → ∑' x, r B x = 1) := by
    obtain rfl|hB := B.eq_empty_or_nonempty
    · simp [r,siteWeight]
    have he := Auxiliary155.tsum_siteWeight B hB
    have hu := ENNReal.summable_toReal (he.trans_ne ENNReal.one_ne_top)
    have hh : ∑' x, r B x = 1 := by
      unfold r; rw [← ENNReal.tsum_toReal_eq (fun x => ?_),he,ENNReal.toReal_one]
      simp [siteWeight];split <;> simp [hB.ne_empty]
    exact ⟨hu,hh.le,fun _ => hh⟩
  have ht (i j : Fin n) (A : Tuple n) : HasSum (fun x => H i j (A,x)) (term L b i f A) := by
    have he : term L b i f A * ((∑' x, r (A j) x : ℝ) : ℂ) = term L b i f A := by
      by_cases hn : (A j).Nonempty
      · simp [(hr _).2.2 hn]
      have hz : tupleEvent A = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hn (ne h j)
      simp [term,m,hz]
    exact he ▸ (Complex.ofRealCLM.hasSum (hr (A j)).1.hasSum).mul_left (term L b i f A)
  have hs : Summable (H i j) := by
    refine Summable.of_norm_bounded (spm (a := fun A => ‖term L b i f A‖) (c := fun A => r (A j))
      (fun _ => norm_nonneg _) (fun _ _ => ENNReal.toReal_nonneg) h.summable.norm
      (fun A => ⟨(hr _).1,mul_le_of_le_one_right (norm_nonneg _) (hr _).2.1⟩)) ?_
    intro p; simp [H,r,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hp : HasSum (H i j) a := hs.hasSum_iff.mpr (by rw [hs.tsum_prod];exact (h.congr_fun fun A => (ht i j A).tsum_eq).tsum_eq)
  refine HasSum.prod_fiberwise (f := H j i) ?_ (ht j i)
  let e : Tuple n × Site ≃ Tuple n × Site :=
    (Equiv.prodCongrLeft fun x => shiftTuple (-x)).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.neg _))
  apply (e.hasSum_iff).mp
  refine hp.congr_fun fun ⟨A,x⟩ => ?_
  have he : (percolationMeasure L b).real (tupleEvent (shiftTuple (-x) A)) =
      (percolationMeasure L b).real (tupleEvent A) := by
    rw [← (measurePreserving_shiftConfig L b (-x)).measureReal_preimage (measurable_tupleEvent _).nullMeasurableSet]
    congr 1;ext;exact Auxiliary155.mem_tupleEvent_shift ..
  have h₁ := Auxiliary155.siteWeight_shift (A i) 0 (-x)
  have h₂ := Auxiliary155.siteWeight_shift (A j) x (-x)
  rw [zero_add] at h₁;rw [add_neg_cancel] at h₂
  change term L b j f (shiftTuple (-x) A) * (r (shiftTuple (-x) A i) (-x) : ℂ) = _
  simp only [H,term,m,he,wr,hf,r,Auxiliary155.shiftTuple_apply,h₁,h₂,Complex.ofReal_mul];ring

private def revE (n : ℕ) : Equiv.Perm (Tuple n) :=
  ⟨(· ∘ Fin.rev),(· ∘ Fin.rev),fun _ => by ext;simp,fun _ => by ext;simp⟩
private theorem mrev (L : ℕ) (b : ℝ≥0) (A : Tuple n) :
    m L b (Fin.rev 0) (revE n A) = m L b 0 A := by
  have he : tupleEvent (revE n A) = tupleEvent A := by
    ext ω
    have hi := (Fin.revPerm (n := n)).injective
    simp only [tupleEvent,revE,Equiv.coe_fn_mk,Function.comp_apply,mem_ofPred_eq]
    exact ⟨fun h => ⟨fun i => by simpa using h.1 i.rev,
      fun i j h' => hi (h.2 (a₁ := i.rev) (a₂ := j.rev) (by simpa using h'))⟩,
      fun h => ⟨fun i => h.1 _,fun _ _ h' => hi (h.2 h')⟩⟩
  have hw : pathWeight L (revE n A) = pathWeight L A := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      rw [weight_succ, weight_succ,← Equiv.prod_comp (Fin.revPerm (n := n)) (fun i => mergeRate L (A i.castSucc) (A i.succ))]
      exact Finset.prod_congr rfl fun i _ => by
        simp only [revE,Equiv.coe_fn_mk,Function.comp_apply,Fin.rev_castSucc,Fin.rev_succ,Fin.revPerm_apply]
        exact Auxiliary45.mergeRate_symm ..
  rw [m,m,he,hw];simp [revE]
private theorem reverse {f : Tuple n → ℂ} {a : ℂ} (hf : ∀ z A, f (shiftTuple z A) = f A)
    (h : HasSum (term L b 0 f) a) : HasSum (term L b 0 (f ∘ revE n)) a := by
  refine ((revE n).hasSum_iff.mpr (reroot (j := Fin.rev 0) hf h)).congr_fun fun A => ?_
  simp only [Function.comp_apply,term,mrev]
private theorem snocSum {f : Tuple (n+1) → ℂ} {a : ℂ} (h : HasSum (term L b 0 f) a) :
    HasSum (term L b 0 fun A : Tuple n => T L b (pathUnion A) (last A) fun X => f (Fin.snoc A X)) a := by
  have hp := (extE n).hasSum_iff.mpr h
  refine hp.prod_fiberwise fun A => ?_
  refine (hp.summable.prod_factor A).hasSum_iff.mpr ?_
  rw [term,T,← tsum_mul_left];exact tsum_congr fun X => by
    change term L b 0 f (Fin.snoc A X) = _
    rw [term,msnoc,Complex.ofReal_mul,mul_assoc]
private abbrev V := fourierVolume
private def H (L : ℕ) (b : ℝ≥0) (k : Space) (A : Tuple n) := F L b (pathUnion A) (A 0) (last A) (V (-k)) (V k)
private theorem flip (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space) (A : Tuple n) :
    H L b k (revE n A) = H L b (-k) A := by
  have he : pathUnion (revE n A) = pathUnion A := by
    ext; simp [pathUnion,revE];exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩,fun ⟨i,hi⟩ => ⟨i.rev,by simpa⟩⟩
  rw [H,he,H,neg_neg,flipF hL hb _ _ _ (vs _) (vs _)];simp [last,revE]
private theorem vshift (k : Space) (z : Site) (X : Block) :
    V k (Auxiliary93.translate z X) = F16.latticePhase k z * V k X := by
  unfold V; rw [Auxiliary93.translate_apply,fourierVolume,fourierVolume,Finset.sum_image (add_left_injective z).injOn,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_comm,← Auxiliary543.phase,← Auxiliary543.phase,← Auxiliary543.phase,mFourier_add]
private theorem tshift (L : ℕ) (b : ℝ≥0) (U A : Block) (z : Site) (f : Test) :
    T L b (Auxiliary93.translate z U) (Auxiliary93.translate z A) f = T L b U A (fun X => f (Auxiliary93.translate z X)) := by
  rw [T,← (Auxiliary93.translate z).tsum_eq,T]
  simp only [q,p,w,Auxiliary93.translate_apply,shapeProb_shift,Finset.coe_image,Auxiliary45.mergeRate_shift]
private theorem hshift (L : ℕ) (b : ℝ≥0) (k : Space) (z : Site) (A : Tuple n) :
    H L b k (shiftTuple z A) = H L b k A := by
  have hU : pathUnion (shiftTuple z A) = Auxiliary93.translate z (pathUnion A) := by
    ext x;simp only [pathUnion,Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply,Finset.mem_biUnion,Finset.mem_image];grind
  have he (X Y : Block) : Auxiliary93.translate z X ∪ Auxiliary93.translate z Y = Auxiliary93.translate z (X ∪ Y) := by
    simp only [Auxiliary93.translate_apply,Finset.image_union]
  have h (i) : shiftTuple z A i = Auxiliary93.translate z (A i) := by rw [Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply]
  rw [H,hU,last,h,h,F,tshift,H,F,last]
  refine tsum_congr fun X => ?_
  have hv : F16.latticePhase (-k) z * F16.latticePhase k z = 1 := by
    rw [← phase_sub,sub_self,F16.latticePhase,show latticeEuclid 0 = 0 by ext;simp [latticeEuclid]];simp
  simp only [test,inc,he,tshift,vshift]
  simp only [T, mul_left_comm _ (F16.latticePhase k z),tsum_mul_left,← mul_sub]
  rw [mul_comm (F16.latticePhase (-k) z)] at hv
  rw [mul_left_comm,← mul_assoc (F16.latticePhase k z),← mul_assoc (F16.latticePhase k z),hv,one_mul]

private def close (L : ℕ) (k : Space) (A : Tuple (n+2)) :=
  (w L (last A) (A 0) : ℂ) * (V (-k) (A 0) * V k (A 1))
omit [NeZero n] in
private theorem cshift (L : ℕ) (k : Space) (z : Site) (A : Tuple (n+2)) :
    close L k (shiftTuple z A) = close L k A := by
  have h (i) : shiftTuple z A i = Auxiliary93.translate z (A i) := by rw [Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply]
  have hv : F16.latticePhase (-k) z * F16.latticePhase k z = 1 := by
    rw [← phase_sub,sub_self,F16.latticePhase,show latticeEuclid 0 = 0 by ext;simp [latticeEuclid]];simp
  simp only [close,last,h,vshift]
  rw [mul_mul_mul_comm (F16.latticePhase (-k) z),hv,one_mul]
  simp only [w,Auxiliary93.translate_apply,Finset.coe_image,Auxiliary45.mergeRate_shift]
omit [NeZero n] in
private theorem cr (L : ℕ) (k : Space) (A : Tuple (n+1)) (X : Block) :
    close L k (revE (n+2) (Fin.snoc A X)) = (w L (A 0) X : ℂ) * (V (-k) X * V k (last A)) := by
  rw [close,last]
  simp only [revE,Equiv.coe_fn_mk,Function.comp_apply,Fin.rev_last,Fin.snoc_apply_zero,
    show (1 : Fin (n+2)) = (0 : Fin (n+1)).succ from rfl,Fin.rev_succ,Fin.snoc_castSucc,last,Fin.rev_zero,Fin.snoc_last]
omit [NeZero n] in
private theorem closeSum (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space) :
    Summable (term L b 0 (close (n := n) L k)) := by
  let f := close (n := n) L k ∘ revE (n+2)
  have hs : Summable (term L b 0 f) := by
    rw [← (extE (n+1)).summable_iff]
    have h := spm (a := fun A : Tuple (n+1) => m L b 0 A * sz (A 0) * sz (last A))
      (c := fun A X => q L b (pathUnion A) (last A) X * sz X ^ 1)
      (fun _ => mul_nonneg (mul_nonneg (mn ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (fun _ _ => mul_nonneg (qp ..) (by unfold sz; positivity)) ((mom (n := n+1) hL hb 2).mul_right (M L b 1))
      (fun A => ⟨(qm hL hb le_rfl _ _ _).1,(mul_le_mul_of_nonneg_left (qm hL hb le_rfl _ _ _).2
        (mul_nonneg (mul_nonneg (mn ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))).trans_eq (by ring)⟩)
    refine Summable.of_norm_bounded h ?_
    rintro ⟨A,X⟩;change ‖term L b 0 f (Fin.snoc A X)‖ ≤ _
    rw [term,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mn ..),msnoc,show f (Fin.snoc A X) = _ from cr L k A X,
      norm_mul,norm_mul,pow_one]
    have := mn L b 0 A; have := qp L b (pathUnion A) (last A) X
    calc
      _ ≤ _ * (sz (A 0) * (sz X * sz (last A))) := by
        gcongr;exact wl hL _ _;exact vs _ _;exact vs _ _
      _ = _ := by ring
  have he : ∀ z A, f (shiftTuple z A) = f A := fun z A => cshift L k z (revE _ A)
  exact (reverse he hs.hasSum).summable.congr fun A => by simp [term,f,revE,Function.comp_def]

omit [NeZero n] in
private theorem cbr (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space) :
    rootBracketComplex L b (F16.pathSum L (n+2) (close L k)) = phasedCycleSum L b (n+2) 1 k := by
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  unfold F16.pathSum finLift;simp only [dite_eq_left (hw 0)];rw [(hw 0).coe_toFinset]
  let S := {A : Tuple (n+2) // (fun i => (A i : Set Site)) ∈ cycleTuples (n+2) ω (cluster ω 0)}
  let e : S → cycleTuples (n+2) ω (cluster ω 0) := fun A => ⟨fun i => (A.1 i : Set Site),A.2⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (funext fun i => Finset.coe_inj.mp (congrFun (congrArg Subtype.val h) i)),?_⟩
    rintro ⟨A,hA⟩
    have hf (i) : (A i).Finite := by obtain ⟨x,hx⟩ := hA.1 i;rw [← hx]; exact hw x
    choose X hX using fun i => (hf i).exists_finset_coe
    exact ⟨⟨X,by rw [funext hX];exact hA⟩,Subtype.ext (funext hX)⟩
  congr 1
  rw [← (Equiv.ofBijective e he).tsum_eq]
  apply tsum_congr; rintro ⟨A,hA⟩
  have hvol (X Y : Block) : (∑' x : (X : Set Site), ∑' y : (Y : Set Site), F16.latticePhase k (y.val-x.val)) =
      V (-k) X * V k Y := by
    simp only [phase_sub,tsum_mul_left,tsum_mul_right]
    exact congrArg₂ (· * ·) (Finset.tsum_subtype X (F16.latticePhase (-k))) (Finset.tsum_subtype Y (F16.latticePhase k))
  change (pathWeight L A).toReal • close L k A = ((cycleWeight L (fun i => (A i : Set Site))).toReal : ℂ) *
    ∑' x : (A 0 : Set Site), ∑' y : (A 1 : Set Site), F16.latticePhase k (y.val-x.val)
  rw [hvol,Complex.real_smul,close,w,last,cycleWeight,← Finset.prod_erase_mul _ _ (Finset.mem_univ (Fin.rev (0 : Fin (n+2)))),
    pathWeight,Fin.rev_zero,finRotate_last,ENNReal.toReal_mul,Complex.ofReal_mul,mul_assoc]
private theorem cycle (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space) :
    HasSum (term L b 0 (fun A : Tuple n => cyc L b (pathUnion A) (last A) (A 0) (V k) (V (-k))))
      (phasedCycleSum L b (n+2) 1 k) := by
  rw [← cbr hb]
  have h := (bracket (closeSum (n := n) hL hb k)).2
  refine (snocSum (snocSum (reverse (cshift L k) h))).congr_fun fun A => ?_
  simp only [term,cyc,T,Function.comp_apply,cr,union_snoc,Fin.snoc_apply_zero]
  have hl (X) : last (Fin.snoc A X : Tuple (n+1)) = X := by simp [last]
  simp only [hl, ← tsum_mul_left]
  apply tsum_congr;intro X;apply tsum_congr;intro Y
  simp only [q,Complex.ofReal_mul,ws L X Y];ring

private def app (L : ℕ) (b : ℝ≥0) (k : Space) (A : Tuple n) :=
  T L b (pathUnion A) (A 0) (fun X => F L b (pathUnion A ∪ X) X (last A) (V (-k)) (V k))
private def back (L : ℕ) (b : ℝ≥0) (k : Space) (A : Tuple n) :=
  T L b (pathUnion A) (last A) (fun X => F L b (pathUnion A ∪ X) X (A 0) (V k) (V (-k)))
private theorem append (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space)
    {a : ℂ} (h : HasSum (term L b 0 (H (n := n+1) L b k)) a) :
    HasSum (term L b 0 (app (n := n) L b k)) a ∧ HasSum (term L b 0 (back (n := n) L b k)) a := by
  have hh (k : Space) {z} (h : HasSum (term L b 0 (H (n := n+1) L b k)) z) :
      HasSum (term L b 0 (back (n := n) L b k)) z := by
    refine (snocSum h).congr_fun fun A => ?_
    simp only [term,back,H,union_snoc,Fin.snoc_apply_zero]
    congr 2; funext X
    rw [flipF hL hb _ _ _ (vs _) (vs _)];simp [last]
  have hs : HasSum (term L b 0 (H (n := n+1) L b (-k))) a := by
    simpa only [Function.comp_def, flip hL hb] using reverse (hshift L b k) h
  refine ⟨?_,hh k h⟩
  have he : ∀ z A, back L b (-k) (shiftTuple z A : Tuple n) = back L b (-k) A := by
    have aux (A : Tuple n) : back L b (-k) A =
        T L b (pathUnion A) (last A) (fun X => H L b (-k) (Fin.snoc A X : Tuple (n+1))) := by
      unfold back;congr 1;funext X;rw [H,union_snoc,Fin.snoc_apply_zero,flipF hL hb _ _ _ (vs _) (vs _)];simp [last]
    intro z A;rw [aux,aux]
    have hu : pathUnion (shiftTuple z A) = Auxiliary93.translate z (pathUnion A) := by
      ext x;simp only [pathUnion,Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply,Finset.mem_biUnion,Finset.mem_image];grind
    rw [hu,show last (shiftTuple z A) = Auxiliary93.translate z (last A) by rw [last,last,Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply],tshift]
    congr 1;funext X
    have hv : (Fin.snoc (shiftTuple z A) (Auxiliary93.translate z X) : Tuple (n+1)) = shiftTuple z (Fin.snoc A X) := by
      funext i; cases i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply]
    rw [hv,hshift]
  refine (reverse he (hh _ hs)).congr_fun fun A => ?_
  have hu : pathUnion (revE n A) = pathUnion A := by
    ext; simp [pathUnion,revE];exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩,fun ⟨i,hi⟩ => ⟨i.rev,by simpa⟩⟩
  simp only [term,Function.comp_apply,app,back,hu,neg_neg];simp [last,revE]

private def endF (L : ℕ) (b : ℝ≥0) (k : Space) (A : Tuple n) :=
  phasedPathEndDeficit L b (A 0) (last A) (pathUnion A) k
private theorem reveal (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space)
    (he : ∀ U u v, Auxiliary547.kernel L b k U u v = ∫ ω, I L b U k (V (-k)) u v ω ∂percolationMeasure L b) :
    endF (n := n) L b k = H L b k := by
  funext A
  let U := pathUnion A
  change (∑' u, ∑' v, ((attachWeight L (A 0) u * attachWeight L (last A) v : ℝ) : ℂ) *
    Auxiliary547.kernel L b k U u v) = F L b U (A 0) (last A) (V (-k)) (V k)
  rw [expose hb _ _ _ k zero_le_one (fun X => by simpa using vs (-k) X)]
  simp_rw [he]
  rw [tsum_eq_sum (s := sites L U (A 0))]
  · refine Finset.sum_congr rfl fun u _ => tsum_eq_sum (s := sites L U (last A)) ?_
    intro v hv; by_cases h : v ∈ U
    · simp [I,delZero hb k h,finLift]
    simp [Auxiliary47.attachWeight_zero_of_notMem L (last A) v (by simpa [sites,h] using hv)]
  intro u hu;by_cases h : u ∈ U
  · simp [I,clusterOff_of_mem h,finLift,V,fourierVolume]
  simp [Auxiliary47.attachWeight_zero_of_notMem L (A 0) u (by simpa [sites,h] using hu)]
private theorem hsum (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space)
    (a : ℝ≥0) (ha : (a : ℝ≥0∞) < criticalIntensity L) :
    HasSum (term L b 0 (H (n := n) L a k)) (rootBracketComplex L b (F16.pathSum L n (H L a k))) := by
  refine (bracket (bound hL hb (C := 2 * M L a 1 ^ 2) (fun A => ?_))).2
  exact (Fb hL ha _ _ _ (vs _) (vs _)).trans_eq (by ring)
private def dH (L : ℕ) (b : ℝ≥0) (k : Space) (A : Tuple n) :=
  dF L b (pathUnion A) (A 0) (last A) (V (-k)) (V k)
-- A common subcritical upper intensity controls the slopes of all tuple terms.
private theorem differentiate (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space) :
    Summable (term L b 0 (dH (n := n) L b k)) ∧
    HasDerivWithinAt (fun x : ℝ => rootBracketComplex L b (F16.pathSum L n (H L x.toNNReal k)))
      (∑' A : Tuple n, term L b 0 (dH L b k) A) (Ici 0) b := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbt' : (b : ℝ) < t := by exact_mod_cast hbt
  let C := (12 * M L t 1 + 1) * M L t 1 * M L t 2
  let S := Icc (0:ℝ) (t:ℝ)
  have le (x : ℝ) (hx : x ∈ S) : x.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hx.2
  have hx : (b:ℝ) ∈ S := ⟨b.coe_nonneg,hbt'.le⟩
  refine ⟨bound hL hb (C := C) (fun A => dF_b hL ht (by exact_mod_cast hbt.le) _ _ _ (vs _) (vs _)), ?_⟩
  have hd A x (h : x ∈ S) : HasDerivWithinAt (fun y : ℝ => term L b 0 (H L y.toNNReal k) (A : Tuple n))
      (term L b 0 (dH L x.toNNReal k) A) S x := by
    have h' := (deriveF hL (subcrit (le x h) ht) (pathUnion A) (A 0) (last A) (vs (-k)) (vs k)).const_mul (m L b 0 A : ℂ)
    rw [Real.coe_toNNReal x h.1] at h';exact h'.mono Icc_subset_Ici_self
  have hs := (mom (n := n) hL hb 1).mul_left C
  let G (x : ℝ) (A : Tuple n) := term L b 0 (H L x.toNNReal k) A
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin (t := S) ?_ (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hbt')))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Tendsto.congr' (f₁ := fun x => ∑' A, slope (fun y => G y A) (b:ℝ) x) ?_
    (tendsto_tsum_of_dominated_convergence hs ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx'
    have h a ha := hsum (n := n) hL hb k a.toNNReal (subcrit (le a ha) ht)
    exact (((h x hx'.1).sub (h b hx)).const_smul ((x - (b:ℝ))⁻¹)).tsum_eq
  · intro A;have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hd A b hx))
    rw [Real.toNNReal_coe] at h;exact h
  · filter_upwards [self_mem_nhdsWithin] with x hx'
    intro A
    have h := (convex_Icc (0:ℝ) (t:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (hd A)
      (C := C * (m L b 0 A * sz (A 0) * sz (last A)^1)) (by
        intro y hy;rw [term,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mn ..)]
        exact (mul_le_mul_of_nonneg_left (dF_b hL ht (le y hy) _ _ _ (vs _) (vs _)) (mn ..)).trans_eq
          (by unfold C;ring)) hx hx'.1
    rw [slope,vsub_eq_sub,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx'.2))]
    exact h.trans_eq (mul_comm ..)

private def amp (L : ℕ) (b : ℝ≥0) (U : Block) (k : Space) (X : Block) :=
  (X.card : ℂ) * (markResidual L b (Auxiliary543.freq (-k)) X -
    (∑' x, (attachWeight L X x : ℂ) * phasedDeletionIncrement L b X U x (-k)) /
      (flowG L b * chiReal L b * X.card : ℝ))
-- At the opposite endpoint the mark itself has frequency k, so the original
-- contact mean gives the required Rayleigh coefficient directly.
private theorem other (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U X : Block) (hn : X.Nonempty) (k : Space) :
    remTest L b U (((flowG L b * chiReal L b : ℝ) : ℂ) * markRayleigh L b (Auxiliary543.freq k)) (V k) X =
    ((flowG L b * chiReal L b : ℝ) : ℂ) * amp L b U (-k) X := by
  have hp : 0 < flowG L b * chiReal L b * X.card :=
    mul_pos (mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos (by simpa using hb))) (Nat.cast_pos.mpr hn.card_pos)
  have hd := Auxiliary543.mean_difference X U k (om hb X) (om hb _)
  dsimp only at hd
  rw [Auxiliary543.original_mean X k hp,Finset.union_comm X U,(Auxiliary543.attachment_mean X (U ∪ X) k (om hb _)).2,← tmean hb] at hd
  have hv := Auxiliary543.volume_mark k (X : Set Site)
  rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Complex.ofReal_natCast] at hv
  unfold remTest amp V
  rw [neg_neg,markResidual,hv,← hd]
  conv_rhs => rw [← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,mul_sub,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  push_cast;ring

private theorem remI (U : Block) (k : Space) (f : Test) (g : ℂ)
    (hf : ∀ X, Disjoint X U → X.Nonempty → f X = g * amp L b U k X)
    {u : Site} (hu : u ∉ U) (v : Site) (ω : Bond → Bool) :
    I L b U k f u v ω = g * I L b U k (amp L b U k) u v ω := by
  unfold I finLift
  split
  · next ht =>
      have hn : ht.toFinset.Nonempty := ⟨u,ht.mem_toFinset.mpr (by
        rw [clusterOff_of_notMem hu];exact mem_cluster_self ..)⟩
      have hd : ω ∈ Auxiliary150.atom U ⟨ht.toFinset,hn⟩ :=
        ⟨u,hu,ht.coe_toFinset.trans (clusterOff_of_notMem hu ω)⟩
      dsimp only;rw [hf ht.toFinset (Auxiliary150.atom_disjoint hd) hn,mul_assoc]
  · simp
private theorem outside (L : ℕ) (U A : Block) (f : Site → ℂ)
    (hf : ∀ x, attachWeight L A x = 0 → f x = 0) :
    (∑' x : {x : Site // x ∉ U}, f x) = ∑ x ∈ sites L U A, f x := by
  refine (tsum_subtype {x | x ∉ U} f).trans ?_
  rw [tsum_eq_sum (s := sites L U A)]
  · exact Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (Finset.mem_filter.mp hx).2 _
  intro x hx;by_cases h : x ∈ U
  · simp [h]
  simp [hf _ (Auxiliary47.attachWeight_zero_of_notMem L A x (by simpa [sites,h] using hx))]

private theorem res (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U A B : Block) (k : Space) (c g : ℂ)
    (hf : ∀ X, Disjoint X U → X.Nonempty → remTest L b U c (V (-k)) X = g * amp L b U k X)
    (hr : ∀ X, Disjoint X U → X.Nonempty → remTest L b U c (V k) X = g * amp L b U (-k) X) :
    (g * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
      ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) *
        (∫ ω, I L b U k (amp L b U k) u v ω + I L b U (-k) (amp L b U (-k)) v u ω ∂percolationMeasure L b)) =
    F L b U A B (remTest L b U c (V (-k))) (V k) + F L b U B A (remTest L b U c (V k)) (V (-k)) := by
  have hp := add_nonneg (mp L b 1) (norm_nonneg c)
  have hm := rem_b hL hb U c (vs (-k))
  have hn := rem_b hL hb U c (vs k)
  let z (u v : Site) := ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) *
    (∫ ω, I L b U k (amp L b U k) u v ω + I L b U (-k) (amp L b U (-k)) v u ω ∂percolationMeasure L b)
  rw [outside L U A (fun u => ∑' v : {x : Site // x ∉ U}, z u v) (fun x h => by simp [z,h]),
    expose hb U A B k hp hm,expose hb U B A (-k) hp hn,Finset.sum_comm (s := sites L U B),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [outside L U B (z u) (fun x h => by simp [z,h]),Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold z
  rw [mul_comm (attachWeight L B v),← mul_add,← integral_add (intI hb U k hp hm u v) (intI hb U (-k) hp hn v u),
    mul_left_comm g,← integral_const_mul]
  congr 1
  apply integral_congr_ae;refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [remI U k _ g hf (Finset.mem_filter.mp hu).2,remI U (-k) _ g hr (Finset.mem_filter.mp hv).2,mul_add]

private theorem separate (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : Space)
    (c : ℂ) (A : Tuple n) :
    dH L b k A - ((cyc L b (pathUnion A) (last A) (A 0) (V k) (V (-k)) +
      (app L b k A + back L b k A)) + 2*c * H L b k A) =
      F L b (pathUnion A) (A 0) (last A) (remTest L b (pathUnion A) c (V (-k))) (V k) +
      F L b (pathUnion A) (last A) (A 0) (remTest L b (pathUnion A) c (V k)) (V (-k)) := by
  have ha (t : Space) (X Y : Block) (hd : Disjoint X Y) : V t (X ∪ Y) = V t X + V t Y :=
    Finset.sum_union hd
  unfold dH dF app back H V
  rw [splitGen hL hb _ _ _ c (vs _) (vs _) (ha _),splitGen hL hb _ _ _ c (vs _) (vs _) (ha _),
    flipF hL hb (pathUnion A) (last A) (A 0) (vs k) (vs (-k))]
  ring

end
end Auxiliary545
open Auxiliary545

set_option linter.unusedVariables false in
/-- Freeze the outer law and vary the exterior deficit. The two end insertions give the two appended
paths. The remainder is the sum of the two directed residuals. -/
theorem phased_deficit_path_inner_derivative_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_exterior_deficit_by_root_exposure : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (m : ℕ+)
    (k : EuclideanSpace ℝ (Fin 6)),
    let μ := percolationMeasure L β
    let orderTest := fun ω => finLift
      (fun C => (C.card : ℝ) * momentDeletionIncrement L β U C m v) (clusterOff U ω u)
    let phaseTest := fun ω => finLift
      (fun C => fourierVolume (-k) C * phasedDeletionIncrement L β U C v k) (clusterOff U ω u)
    let series := fun (z y : Fin 6 → ℤ) =>
      F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
    offMoment L β U m v < ⊤ ∧ Integrable orderTest μ ∧ Integrable phaseTest μ ∧
    Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => series p.1 p.2) ∧
    offDeficit L β U 1 m u v = (∫ ω, orderTest ω ∂μ) ∧
    (∑' z, ∑' y, series z y) = ∫ ω, phaseTest ω ∂μ)
    (h_deleted_mean_phased_attachment_volume : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (B U : Finset (Fin 6 → ℤ)) (hBU : Disjoint B U) (hB : B.Nonempty)
    (k : EuclideanSpace ℝ (Fin 6)),
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (w : Space) : UnitAddTorus (Fin 6) := fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del := (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
      (gx * B.card : ℝ)
    let terms (ω : Bond → Bool) := fun C : clustersOff (U ∪ B) ω =>
      ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume (-k)) C
    (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' C, terms ω C) μ ∧
    (∫ ω, ∑' C, terms ω C ∂μ) =
      (gx : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) B +
        (B.card : ℂ) * (markResidual L β (θ (-k)) B - del)))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del (k : Space) (B U : Finset Site) :=
      (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
        (gx * B.card : ℝ)
    let rh (k : Space) (U : Finset Site) (u v : Site) := fun ω =>
      finLift (fun B => (B.card : ℂ) * (markResidual L β (θ (-k)) B - del k B U) *
        phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
    let Res (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      (gx : ℂ) * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
          (∫ ω, rh k U u v ω + rh (-k) U v u ω ∂μ)
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let inner (b : ℝ) := rootBracketComplex L β (F16.pathSum L n (fun A =>
      phasedPathEndDeficit L b.toNNReal (A 0) (A (Fin.rev 0)) (pathUnion A) k))
    integH (Res k) ∧
    HasDerivWithinAt inner
      (phasedCycleSum L β (n + 2) 1 k + 2 * phasedPathDeficit L β (n + 1) k +
        (2 * gx : ℝ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
        brH (Res k)) (Ici 0) (β : ℝ) := by
  -- The shape derivative in the auxiliary module uses the lattice generator directly.
  clear h_merger_generator_deriv
  intro Site Space μ gx θ del rh Res branchH brH integH inner
  let c := (gx : ℂ) * markRayleigh L β (θ k)
  have rev (a : ℝ≥0) (ha : (a : ℝ≥0∞) < criticalIntensity L) (r : ℕ) [NeZero r] :
      endF (n := r) L a k = H L a k :=
    reveal ha k fun U u v => (h_exterior_deficit_by_root_exposure L a ha U u v 1 k).2.2.2.2.2
  have hh (r : ℕ) [NeZero r] : HasSum (term L β 0 (H (n := r) L β k)) (phasedPathDeficit L β r k) := by
    change HasSum _ (rootBracketComplex L β (F16.pathSum L r (endF L β k)))
    rw [rev β hβ r]
    exact hsum hL hβ k β hβ
  have hm (U X : Block) (hd : Disjoint X U) (hn : X.Nonempty) :
      remTest L β U c (V (-k)) X = (gx : ℂ) * amp L β U k X := by
    have he : T L β (U ∪ X) X (fourierVolume (-k)) =
        (gx : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) X + amp L β U k X) := by
      rw [tmean hβ,← (Auxiliary543.attachment_mean X (U ∪ X) (-k) (om hβ _)).2]
      exact (h_deleted_mean_phased_attachment_volume L hL β hβ X U hd hn k).2.2
    unfold remTest V c
    rw [he];ring
  obtain ⟨ha,hb⟩ := Auxiliary545.append (n := n) hL hβ k (hh (n+1))
  have hc := cycle (n := n) hL hβ k
  have main := (hc.add (ha.add hb)).add ((hh n).mul_left (2*c))
  obtain ⟨hd,der⟩ := differentiate (n := n) hL hβ k
  have hs := (hd.hasSum.sub main).congr_fun (g := term L β 0 (Res k)) (by
    intro A
    have hr : Res k A = dH L β k A - ((cyc L β (pathUnion A) (last A) (A 0) (V k) (V (-k)) +
        (app L β k A + back L β k A)) + 2*c * H L β k A) := by
      rw [separate hL hβ]
      exact res hL hβ (pathUnion A) (A 0) (last A) k c gx (hm _) (fun X _ hn => other hL hβ _ X hn k)
    simp only [term,hr];ring)
  obtain ⟨hint,hr⟩ := bracket hs.summable
  refine ⟨hint,?_⟩
  have he (x : ℝ) (hx : (x.toNNReal : ℝ≥0∞) < criticalIntensity L) :
      inner x = rootBracketComplex L β (F16.pathSum L n (H L x.toNNReal k)) := by
    rw [← rev _ hx n];rfl
  have hnear : ∀ᶠ x : ℝ in 𝓝 (β : ℝ), (x.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.eventually (gt_mem_nhds (by simpa using hβ))
  refine (der.congr_of_eventuallyEq (f₁ := inner)
    ((hnear.filter_mono nhdsWithin_le_nhds).mono he) (he _ (by simpa using hβ))).congr_deriv ?_
  have hbr := hs.unique hr
  change _ = brH (Res k) at hbr
  rw [← hbr,Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold c
  ring

end Z6
