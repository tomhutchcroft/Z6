module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Proofs.VolumeBiasedClusterLawsAndMeansTight

/-!
# Fourier profile of the genuine cycle at the top rank

Resolve both volume labels, compare each positive part and its complement by the catalogue, then
apply the untested specialization of the two-frequency trace.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace GenuineCycleTopRankFourierProfileV2
noncomputable section

abbrev X := Fin 6 → ℤ
abbrev E := EuclideanSpace ℝ (Fin 6)
abbrev Part := ℂ → ℝ
abbrev Bdd (p : Part) := ∀ z : ℂ, ‖z‖ ≤ 1 → p z ≤ 1

/-- Reconstruct the two signed coordinates from their four nonnegative tests. -/
def pack (f : Part → ℝ) : ℂ :=
  ((f Complex.re - f (fun z => -z.re) : ℝ) : ℂ) +
    Complex.I * ((f Complex.im - f (fun z => -z.im) : ℝ) : ℂ)

lemma br : Bdd Complex.re := fun z h => (Complex.re_le_norm z).trans h
lemma bi : Bdd Complex.im := fun z h => (Complex.im_le_norm z).trans h
lemma bnr : Bdd (fun z => -z.re) := fun z h =>
  (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans h)
lemma bni : Bdd (fun z => -z.im) := fun z h =>
  (neg_le_abs _).trans ((Complex.abs_im_le_norm z).trans h)

lemma pack_mul (a : ℝ) (f : Part → ℝ) :
    pack (fun p => a * f p) = a * pack f := by
  simp only [pack, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

lemma pack_sum {ι : Type} (s : Finset ι) (f : Part → ι → ℝ) :
    pack (fun p => ∑ x ∈ s, f p x) = ∑ x ∈ s, pack (fun p => f p x) := by
  simp only [pack, Complex.ofReal_sub, Complex.ofReal_sum, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]

lemma pack_ofReal (z : ℂ) : pack (fun p => (ENNReal.ofReal (p z)).toReal) = z := by
  have hh (r : ℝ) : (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
    simp only [ENNReal.toReal_ofReal', max_def]; split_ifs <;> linarith
  rw [pack, hh, hh, mul_comm, Complex.re_add_im]

lemma pack_tsum {ι : Type} (f : Part → ι → ℝ≥0∞)
    (hf : ∀ p, Bdd p → ∑' j, f p j ≠ ⊤) :
    pack (fun p => (∑' j, f p j).toReal) =
      ∑' j, pack (fun p => (f p j).toReal) := by
  have h (p) (hp : Bdd p) : HasSum (fun j => (f p j).toReal) (∑' j, f p j).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun j => ne_top_of_le_ne_top (hf p hp)
      (le_tsum (f p) j))]
    exact (ENNReal.summable_toReal (hf p hp)).hasSum
  exact ((Complex.hasSum_ofReal.mpr ((h _ br).sub (h _ bnr))).add
    ((Complex.hasSum_ofReal.mpr ((h _ bi).sub (h _ bni))).mul_left Complex.I)).tsum_eq.symm

lemma pack_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Part → Ω → ℝ≥0∞) (hm : ∀ p, Measurable (f p))
    (hf : ∀ p, Bdd p → (∫⁻ ω, f p ω ∂μ) ≠ ⊤) :
    pack (fun p => (∫⁻ ω, f p ω ∂μ).toReal) =
      ∫ ω, pack (fun p => (f p ω).toReal) ∂μ := by
  have h (p) (hp : Bdd p) := integrable_toReal_of_lintegral_ne_top
    (hm p).aemeasurable (hf p hp)
  have he (p) (hp : Bdd p) := integral_toReal (hm p).aemeasurable
    (ae_lt_top (hm p) (hf p hp))
  unfold pack
  rw [integral_add ((h _ br).sub (h _ bnr)).ofReal
      (((h _ bi).sub (h _ bni)).ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, integral_sub (h _ br) (h _ bnr),
    integral_sub (h _ bi) (h _ bni), he _ br, he _ bnr, he _ bi, he _ bni]

variable {m : ℕ} [NeZero m] {i : Fin (2*m)} {L : ℕ} {β : ℝ≥0}

abbrev marks (i : Fin (2*m)) := markVector [0,i]
abbrev Labels (i : Fin (2*m)) := (j : Fin (2*m)) → Fin (marks i j) → X
abbrev Tuple (m : ℕ) := Fin (2*m) → Finset X

lemma mark0 (hi : i ≠ 0) : marks i 0 = 1 := by
  simp [marks, markVector, Ne.symm hi]

lemma marki (hi : i ≠ 0) : marks i i = 1 := by
  simp [marks, markVector, hi, Ne.symm hi]

def disp (hi : i ≠ 0) (v : Labels i) : X :=
  v i ⟨0, by rw [marki hi]; decide⟩ - v 0 ⟨0, by rw [mark0 hi]; decide⟩

def test (hi : i ≠ 0) (b : X → ℝ≥0∞) : LabelledTest (ContactGraph.cycle m) (marks i) :=
  fun _ _ _ v => b (disp hi v)

/-- The two occupied mark slots parametrize precisely the pairs of vertices. -/
lemma vertex_sum (hi : i ≠ 0) (A : Tuple m) (b : X → ℝ≥0∞) :
    (∑' v : Labels i, (∏ j, ∏ s, if v j s ∈ A j then (1 : ℝ≥0∞) else 0) * b (disp hi v)) =
      ∑ x ∈ A 0, ∑ y ∈ A i, b (y - x) := by
  let V := Fintype.piFinset fun j => Fintype.piFinset fun _ : Fin (marks i j) => A j
  have hend (j) (s : Fin (marks i j)) : j = 0 ∨ j = i := by
    by_contra! hn
    have h := s.isLt
    simp [marks, markVector, Ne.symm hn.1, Ne.symm hn.2] at h
  let mk (q : X × X) : Labels i := fun j _ => if j = 0 then q.1 else q.2
  let get (v : Labels i) :=
    (v 0 ⟨0, by rw [mark0 hi]; decide⟩, v i ⟨0, by rw [marki hi]; decide⟩)
  rw [tsum_eq_sum (s := V), ← Finset.sum_product']
  · refine Finset.sum_bij' (fun v _ => get v) (fun q _ => mk q) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [V, Fintype.mem_piFinset] at hv
      exact Finset.mem_product.mpr ⟨hv _ _, hv _ _⟩
    · intro q hq
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hq
      simp only [V, Fintype.mem_piFinset]
      intro j s
      rcases hend j s with rfl | rfl <;> simp [mk, hi, hx, hy]
    · intro v _
      funext j s
      rcases hend j s with h | h
      · subst j; simp only [mk, get, ite_true]
        congr 1; apply Fin.ext; have := mark0 hi; simp; omega
      · subst j; simp only [mk, get, ite_eq_right hi]
        congr 1; apply Fin.ext; have := marki hi; simp; omega
    · intro q _; simp [get, mk, hi]
    · intro v hv
      simp only [V, Fintype.mem_piFinset] at hv
      simp [hv, get, disp]
  · intro v hv
    simp only [V, Fintype.mem_piFinset, not_forall] at hv
    obtain ⟨j, s, hs⟩ := hv
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)), zero_mul]

lemma weight (L : ℕ) (hi : i ≠ 0) (A : Tuple m) (b : X → ℝ≥0∞) (η) :
    labelledWeight L (.cycle m) (marks i) (test hi b) η A =
    cycleWeight L (fun j => (A j : Set X)) * ∑ x ∈ A 0, ∑ y ∈ A i, b (y - x) := by
  have h := Auxiliary164.label_identity L (.cycle m) (fun _ => 0) η A (fun _ => 1)
  simp only [labelledWeight, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one,
    mul_one, tsum_fintype, Fintype.sum_unique, pow_zero, ContactGraph.cycle] at h
  unfold labelledWeight test
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  exact congrArg₂ (· * ·) h (vertex_sum hi A b)

def occ (A : Tuple m) : Set (Bond → Bool) :=
  {ω | ((∀ j, (A j : Set X) ∈ clusters ω) ∧ Function.Injective A) ∧ (0 : X) ∈ A 0}

lemma meas_occ (A : Tuple m) : MeasurableSet (occ A) := by
  have hm (B : Set X) : MeasurableSet {ω : Bond → Bool | B ∈ clusters ω} := by
    change MeasurableSet {ω : Bond → Bool | ∃ x, cluster ω x = B}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x B
  unfold occ
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  exact ((MeasurableSet.iInter fun j => hm _).inter (MeasurableSet.const _)).inter
    (MeasurableSet.const _)

def atom (L : ℕ) (i : Fin (2*m)) (b : X → ℝ≥0∞) (A : Tuple m) : ℝ≥0∞ :=
  cycleWeight L (fun j => (A j : Set X)) * (∑ x ∈ A 0, ∑ y ∈ A i, b (y - x)) / (A 0).card

def density (L : ℕ) (i : Fin (2*m)) (b : X → ℝ≥0∞) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' A : Tuple m, (occ A).indicator (fun _ => atom L i b A) ω

lemma measurable_density (L : ℕ) (i : Fin (2*m)) (b : X → ℝ≥0∞) :
    Measurable (density L i b) :=
  Measurable.tsum fun A => measurable_const.indicator (meas_occ A)

lemma raw_eq (L : ℕ) (β : ℝ≥0) (hi : i ≠ 0) (b : X → ℝ≥0∞) :
    exposureSum L β (.cycle m) (0 : Fin (2*m))
      (fun ω A => (∀ j, (A j : Set X) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) (marks i) (test hi b) =
    ∫⁻ ω, density L i b ω ∂percolationMeasure L β := by
  rw [← (measurePreserving_eval (fun _ : Option (Fin (2*m)) => percolationMeasure L β)
    none).lintegral_comp (measurable_density L i b)]
  refine lintegral_congr fun ω => tsum_congr fun A => ?_
  rw [weight L hi A b, Set.indicator_apply]
  congr 1

lemma density_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : i ≠ 0)
    {b : X → ℝ≥0∞} (hb : ∀ z, b z ≤ 1) :
    (∫⁻ ω, density L i b ω ∂percolationMeasure L β) ≠ ⊤ := by
  rw [← raw_eq L β hi]
  refine ne_top_of_le_ne_top ?_ (Auxiliary164.exposure_mono L β (.cycle m) _ _ _ _ _
    (fun _ _ _ _ => 1) (fun _ _ _ _ => hb _))
  refine (Auxiliary164.raw_finite hβ _ _ _ (Auxiliary164.conn_of_hg _ (.inl ⟨m, rfl⟩)) _ _ .univ ?_).ne
  exact fun _ _ h => ⟨fun j _ => h.1 j, fun j hj => (hj (Finset.mem_univ j)).elim⟩

lemma genuine (L : ℕ) (β : ℝ≥0) (hi : i ≠ 0) (b : X → ℝ≥0∞) :
    exposureG L β (.cycle m) (0 : Fin (2*m)) (marks i) (test hi b) =
      (∫⁻ ω, density L i b ω ∂percolationMeasure L β).toReal / cycleUnitU L β (2*m) := by
  unfold exposureG
  rw [raw_eq L β hi]
  unfold exposureUnit
  erw [sum_markVector [0,i]]
  simp [ContactGraph.cycle]

abbrev S (m : ℕ) [NeZero m] (ω : Bond → Bool) := {A : Tuple m // ω ∈ occ A}

lemma density_eq (L : ℕ) (i : Fin (2*m)) (b : X → ℝ≥0∞) (ω : Bond → Bool) :
    density L i b ω = ∑' A : S m ω, atom L i b A.val := by
  erw [tsum_subtype {A : Tuple m | ω ∈ occ A} (atom L i b)]
  refine tsum_congr fun A => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

lemma occ_iff (ω : Bond → Bool) (A : Tuple m) :
    ω ∈ occ A ↔ (fun j => (A j : Set X)) ∈ cycleTuples (2*m) ω (cluster ω 0) := by
  constructor
  · rintro ⟨⟨h,hinj⟩,h0⟩
    obtain ⟨x, hx⟩ := h 0
    have h0' : (0 : X) ∈ cluster ω x := hx ▸ (Finset.mem_coe.mpr h0)
    exact ⟨h, fun _ _ e => hinj (Finset.coe_inj.mp e), hx.symm.trans (cluster_eq_of_mem h0').symm⟩
  · rintro ⟨h, hinj, h0⟩
    change (A 0 : Set X) = cluster ω 0 at h0
    exact ⟨⟨h, fun _ _ e => hinj (congrArg (fun s : Finset X => (s : Set X)) e)⟩,
      Finset.mem_coe.mp (h0.symm ▸ mem_cluster_self ω 0)⟩

-- The same finite-cluster change of variables as in PhasedDeficitPathInnerDerivative.cbr.
def castTuple (m : ℕ) [NeZero m] (ω : Bond → Bool) (hw : ∀ x, (cluster ω x).Finite) :
    S m ω ≃ cycleTuples (2*m) ω (cluster ω 0) :=
  Equiv.ofBijective (fun A => ⟨fun j => (A.val j : Set X), (occ_iff ω A.val).mp A.2⟩) (by
    refine ⟨fun _ _ h => Subtype.ext (funext fun j =>
      Finset.coe_inj.mp (congrFun (congrArg Subtype.val h) j)), ?_⟩
    rintro ⟨A,hA⟩
    have hf (j) : (A j).Finite := by obtain ⟨x,hx⟩ := hA.1 j; rw [← hx]; exact hw x
    choose B hB using fun j => (hf j).exists_finset_coe
    exact ⟨⟨B, (occ_iff ω B).mpr (by rw [funext hB]; exact hA)⟩, Subtype.ext (funext hB)⟩)

def pos (k : UnitAddTorus (Fin 6)) (p : Part) (z : X) := ENNReal.ofReal (p (mFourier z k))

lemma pos_le (k : UnitAddTorus (Fin 6)) {p : Part} (hp : Bdd p) (z : X) : pos k p z ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (hp _ ((ContinuousMap.norm_coe_le_norm _ _).trans_eq mFourier_norm))

lemma pack_div (a : ℝ) (f : Part → ℝ) : pack (fun p => f p / a) = pack f / a := by
  simp only [pack, Complex.ofReal_sub, Complex.ofReal_div]
  ring

lemma pack_atom (L : ℕ) (i : Fin (2*m)) (A : Tuple m) (k : UnitAddTorus (Fin 6)) :
    pack (fun p => (atom L i (pos k p) A).toReal) =
      (↑(cycleWeight L (fun j => (A j : Set X))).toReal : ℂ) *
        (∑ x ∈ A 0, ∑ y ∈ A i, mFourier (y - x) k) / (A 0).card := by
  simp only [atom, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [pack_div, pack_mul, Complex.ofReal_natCast]
  have h (p : Part) (x : X) :
      (∑ y ∈ A i, pos k p (y - x)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  simp_rw [ENNReal.toReal_sum (fun x _ => h _ x), pos,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  rw [pack_sum]
  simp_rw [pack_sum, pack_ofReal]

lemma pack_density (L : ℕ) (i : Fin (2*m)) (ω : Bond → Bool)
    (hω : density L i (fun _ => 1) ω < ⊤) (k : UnitAddTorus (Fin 6)) :
    pack (fun p => (density L i (pos k p) ω).toReal) =
      ∑' A : S m ω, (↑(cycleWeight L (fun j => (A.val j : Set X))).toReal : ℂ) *
        (∑ x ∈ A.val 0, ∑ y ∈ A.val i, mFourier (y - x) k) / (A.val 0).card := by
  simp only [density_eq] at hω ⊢
  rw [pack_tsum]
  · exact tsum_congr fun A => pack_atom L i A.val k
  · intro p hp
    refine ne_top_of_le_ne_top hω.ne (tsum_le_tsum fun A => ?_)
    unfold atom
    apply ENNReal.div_le_div_right
    refine mul_le_mul_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) _
    exact pos_le k hp _

/-- The normalized sum uses the same root factor and the same two labels as the exposure. -/
lemma phase_bridge (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : i ≠ 0) (q : E) :
    let k := F19.rescaledTorusFrequency 1 q
    pack (fun p => exposureG L β (.cycle m) (0 : Fin (2*m)) (marks i) (test hi (pos k p))) =
      phasedCycleSum L β (2*m) i q / (cycleUnitU L β (2*m) : ℂ) := by
  intro k
  simp_rw [genuine L β hi]
  rw [pack_div, pack_integral _ (fun p => measurable_density L i (pos k p))
    (fun _ hp => density_finite hβ hi (pos_le k hp))]
  congr 1
  unfold phasedCycleSum rootBracketComplex
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_lt_top (measurable_density L i (fun _ => 1))
    (density_finite hβ hi (fun _ => le_rfl))] with ω hw hω
  rw [pack_density L i ω hω k, ← (castTuple m ω hw).tsum_eq, ← tsum_div_const]
  apply tsum_congr
  intro A
  have h0 : (A.val 0 : Set X) = cluster ω 0 := ((occ_iff ω A.val).mp A.2).2.2
  change _ = (↑(cycleWeight L (fun j => (A.val j : Set X))).toReal : ℂ) *
    (∑' x : (A.val 0 : Set X), ∑' y : (A.val i : Set X),
      Complex.exp (Complex.I * (inner ℝ q (latticeEuclid (y.val - x.val)) : ℝ))) / _
  rw [← h0, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    Complex.ofReal_natCast]
  congr 2
  simp_rw [← Auxiliary855.phase_eq]
  rw [Finset.tsum_subtype' (A.val 0) (fun x => ∑' y : (A.val i : Set X), mFourier (y.val - x) k)]
  exact Finset.sum_congr rfl fun x _ => (Finset.tsum_subtype' (A.val i)
    (fun y => mFourier (y - x) k)).symm

lemma genuine_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : i ≠ 0)
    (b d : X → ℝ≥0∞) (h : ∀ x, b x + d x = 1) :
    let G := fun f => exposureG L β (.cycle m) (0 : Fin (2*m)) (marks i) (test hi f)
    G b + G d = G (fun _ => 1) := by
  have he (ω) : density L i b ω + density L i d ω = density L i (fun _ => 1) ω := by
    simp only [density_eq, ← tsum_add]
    refine tsum_congr fun A => ?_
    simp only [atom, ← ENNReal.add_div, ← mul_add, ← Finset.sum_add_distrib, h]
  have hb (x) : b x ≤ 1 := le_add_right le_rfl |>.trans_eq (h x)
  have hd (x) : d x ≤ 1 := le_add_left le_rfl |>.trans_eq (h x)
  dsimp only
  simp_rw [genuine L β hi]
  rw [← add_div, ← ENNReal.toReal_add (density_finite hβ hi hb) (density_finite hβ hi hd),
    ← lintegral_add_left (measurable_density L i b)]
  simp_rw [he]

-- Superadditivity of the lower integral suffices on the alternating side.
lemma exposure_add_le (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (law η) (F H : LabelledTest g a) (h : ∀ e A l v, F e A l v + H e A l v = 1) :
    exposureSum L β g r law η a F + exposureSum L β g r law η a H ≤
      exposureSum L β g r law η a (fun _ _ _ _ => 1) := by
  unfold exposureSum
  refine (le_lintegral_add _ _).trans (lintegral_mono fun ω => ?_)
  rw [← tsum_add]
  apply le_of_eq
  refine tsum_congr fun A => ?_
  split_ifs
  · rw [← ENNReal.add_div]
    simp only [labelledWeight, ← tsum_add, ← mul_add, h]
  · simp

lemma alt_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : i ≠ 0)
    (b d : X → ℝ≥0∞) (h : ∀ x, b x + d x = 1) :
    let I := fun f => exposureIe L β (.cycle m) (0 : Fin (2*m)) (marks i) (test hi f)
    I (fun _ => 1) ≠ 0 → I b + I d ≤ I (fun _ => 1) := by
  dsimp only
  unfold exposureIe
  intro hn
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Auxiliary164.exposureUnit_nonneg hβ _ _)
  have aux {x y z : ℝ≥0∞} {u : ℝ} (hn : z.toReal / u ≠ 0) (he : x + y ≤ z) :
      x.toReal + y.toReal ≤ z.toReal := by
    have hz : z ≠ ⊤ := fun hz => hn (by simp [hz])
    have hxy := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hz he)
    rw [← ENNReal.toReal_add hxy.1 hxy.2]
    exact ENNReal.toReal_mono hz he
  exact aux hn (exposure_add_le L β _ _ _ _ _ (test hi b) (test hi d) (fun _ _ _ v => h _))

lemma pack_dist (f g : Part → ℝ) {e : ℝ}
    (h : ∀ p, Bdd p → g p - 2*e ≤ f p ∧ f p ≤ g p + e) :
    ‖pack f - pack g‖ ≤ 6 * e := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [pack, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im, neg_zero, add_zero,
    zero_add]
  rw [show 6 * e = 3*e + 3*e by ring]
  exact add_le_add (abs_le.mpr (by constructor <;> linarith [h _ br, h _ bnr]))
    (abs_le.mpr (by constructor <;> linarith [h _ bi, h _ bni]))

lemma compare (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : i ≠ 0) (q : E) {e : ℝ} :
    let G := fun f => exposureG L β (.cycle m) (0 : Fin (2*m)) (marks i) (test hi f)
    let I := fun f => exposureIe L β (.cycle m) (0 : Fin (2*m)) (marks i) (test hi f)
    let one := fun _ : X => (1 : ℝ≥0∞)
    I one ≠ 0 → I one - e ≤ G one → (∀ b, (∀ z, b z ≤ 1) → G b ≤ I b + e) →
    ‖phasedCycleSum L β (2*m) i q / (cycleUnitU L β (2*m) : ℂ) -
      pack (fun p => I (pos (F19.rescaledTorusFrequency 1 q) p))‖ ≤ 6 * e := by
  intro G I one hn hlo hup
  rw [← phase_bridge hβ hi q]
  apply pack_dist
  intro p hp
  let b := pos (F19.rescaledTorusFrequency 1 q) p
  let d := fun z => 1 - b z
  have hb : ∀ z, b z ≤ 1 := pos_le _ hp
  have hd (z) : d z ≤ 1 := tsub_le_self
  have h (z) : b z + d z = 1 := add_tsub_cancel_of_le (hb z)
  have hg : G b + G d = G one := genuine_add hβ hi b d h
  have ha : I b + I d ≤ I one := alt_add hβ hi b d h hn
  change I b - 2*e ≤ G b ∧ G b ≤ I b + e
  exact ⟨by linarith only [hg, ha, hlo, hup d hd], hup b hb⟩

lemma frequency {ξ : ℝ} (hξ : 1/2 ≤ ξ) (w : E) (hw : ‖w‖ ≤ 1) :
    let k := F19.rescaledTorusFrequency 1 (ξ⁻¹ • w)
    torusFreqNorm k * ξ ≤ 1 ∧
    WithLp.toLp 2 (fun j => 2 * Real.pi * ξ *
      (AddCircle.equivIoc (1 : ℝ) (-(1/2)) (k j)).val) = w := by
  intro k
  have hx : 0 < ξ := by linarith
  have hq : ‖ξ⁻¹ • w‖ * ξ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hx.ne', one_mul]
    exact hw
  refine ⟨(mul_le_mul_of_nonneg_right (Auxiliary855.torusFreqNorm_le _) hx.le).trans hq, ?_⟩
  ext j
  let x := (ξ⁻¹ • w) j / (2 * Real.pi * 1)
  have hlt : |x| < 1/2 := by
    have hcoord : |(ξ⁻¹ • w) j| ≤ ‖ξ⁻¹ • w‖ := PiLp.norm_apply_le (ξ⁻¹ • w) j
    have hh : ‖ξ⁻¹ • w‖ ≤ 2 := by nlinarith [norm_nonneg (ξ⁻¹ • w)]
    unfold x
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * 1),
      div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  have hmem : x ∈ Ioc (-(1/2)) (-(1/2) + 1) :=
    ⟨(abs_lt.mp hlt).1, by linarith [(abs_lt.mp hlt).2]⟩
  change 2 * Real.pi * ξ * (AddCircle.equivIoc 1 (-(1/2 : ℝ)) (x : UnitAddCircle)).val = w j
  rw [AddCircle.equivIoc_coe_eq hmem]
  simp only [x, PiLp.smul_apply, smul_eq_mul]
  have := Real.pi_pos
  field_simp

lemma labels_phase (hi : i ≠ 0) (v : Labels i) (k : UnitAddTorus (Fin 6)) :
    (∑ s : Fin (marks i 0), ∑ t : Fin (marks i i), mFourier (v i t - v 0 s) k) =
      mFourier (disp hi v) k := by
  have single {n : ℕ} (hn : n = 1) (f : Fin n → ℂ) :
      ∑ j, f j = f ⟨0, by omega⟩ := by
    subst n; exact Fintype.sum_unique _
  rw [single (mark0 hi), single (marki hi)]
  rfl

def limitMass (m : ℕ) := ∫ p, profilePsi p ^ (2*m + 2) ∂omegaMeasure

lemma mass_pos (m : ℕ) [NeZero m] : 0 < limitMass m := by
  have := NeZero.pos m
  have ht : (3 : ℝ) < ↑(2*m + 2 : ℕ) := by exact_mod_cast (by omega : 3 < 2*m + 2)
  rw [limitMass, (Auxiliary861.psi_pow_integral (by omega : 4 ≤ 2*m + 2)).2]
  exact div_pos (by norm_num) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))

-- At frequency zero the positive trace estimate rules out infinite raw mass,
-- since its real value would then vanish.
lemma alt_ne (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : i ≠ 0)
    (ξ e : ℝ) (he : e < limitMass m) :
    let I := fun b => exposureIe L β (.cycle m) (0 : Fin (2*m)) (marks i) (test hi b)
    let k := F19.rescaledTorusFrequency 1 (ξ⁻¹ • (0 : E))
    ‖pack (fun p => I (pos k p)) -
      ((profilePsi 0 ^ 2 * ∫ p, profilePsi p ^ (2*m - i.val + 1) *
        profilePsi (p + 0) ^ (i.val + 1) ∂omegaMeasure : ℝ) : ℂ)‖ ≤ e →
    I (fun _ => 1) ≠ 0 := by
  intro I k h hz
  have hk : k = 0 := by ext; simp [k, F19.rescaledTorusFrequency]
  have hr : pos k Complex.re = fun _ => 1 := by
    funext z; simp [pos, hk, mFourier]
  have hp : profilePsi 0 = 1 := by simp [profilePsi]
  have hn : 2*m - i.val + 1 + (i.val + 1) = 2*m + 2 := by omega
  rw [norm_sub_rev] at h
  have hh := (Complex.re_le_norm _).trans h
  simp only [pack, Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, add_zero, hr, hz, hp, one_pow, one_mul, ← pow_add, hn] at hh
  have hp' : 0 ≤ I (pos k (fun z => -z.re)) :=
    div_nonneg ENNReal.toReal_nonneg (Auxiliary164.exposureUnit_nonneg hβ _ _)
  unfold limitMass at he
  linarith

lemma small_error (m : ℕ) [NeZero m] (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
      d ≤ 1 ∧ C * d ^ (0.000002 : ℝ) < limitMass m := by
  have h := ((Real.continuous_rpow_const
    (by norm_num : (0 : ℝ) ≤ 0.000002)).tendsto 0).const_mul C
  have he := h.eventually (gt_mem_nhds (show C * (0 : ℝ) ^ (0.000002 : ℝ) < limitMass m by
    rw [Real.zero_rpow (by norm_num), mul_zero]; exact mass_pos m))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min 1 (r/2), by positivity, fun d hd hd' => ⟨(le_min_iff.mp hd').1, hr' ?_⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hd]
  linarith [(le_min_iff.mp hd').2]

lemma combine {x y z : ℂ} {d C D c : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 < C) (hD : 0 < D)
    (h : ‖x - y‖ ≤ 6 * (C * d ^ c)) (h' : ‖y - z‖ ≤ D * d ^ (0.000002 : ℝ)) :
    ‖x - z‖ ≤ (6 * C + D) * d ^ min c (0.000002 : ℝ) := by
  have ht := dist_triangle x y z
  simp only [dist_eq_norm] at ht
  refine ht.trans ((add_le_add h h').trans ?_)
  rw [add_mul, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd hd1 (min_le_left _ _)) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (min_le_right _ _)) hD.le)

end
end GenuineCycleTopRankFourierProfileV2

open GenuineCycleTopRankFourierProfileV2

/-- The catalogue gives the comparison on label tests and the lower mass bound. The two-frequency
trace gives the alternating profile including its value at zero. -/
theorem genuine_cycle_top_rank_fourier_profile_of_inputs_v2
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (h_two_frequency_marked_cycle_profile : ∀ (m : ℕ) (_ : NeZero m) (hr : 1424 ≤ 2 * m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        ∀ (i : Fin (2 * m)) (k : UnitAddTorus (Fin 6)), 0 < i.val →
          torusFreqNorm k * corrLength L β ≤ 1 →
          ∀ (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0), J.card ≤ 1 →
          (∀ j ∈ J, i.val < 2 * j.val + 1 ∧ 2 * j.val ≠ i.val ∧
            2 * (j + 1).val ≠ i.val ∧ j ≠ 0 ∧ j + 1 ≠ 0) →
          (∀ j n, test j n ≤ 1) → (∀ j ∉ J, ∀ n, test j n = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let graph := ContactGraph.cycle m
            let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
            let a := markVector [root, i]
            let component := fun (part : ℂ → ℝ) => exposureIe L β graph root a
              (fun η _ ℓ v =>
                ENNReal.ofReal (part (∑ s : Fin (a root), ∑ t : Fin (a i),
                  mFourier (v i t - v root s) k)) *
                  ∏ j : Fin (2 * m), if graph.odd j then
                    (test ⟨j.val / 2, by omega⟩
                      (pivotalDist (η j) (ℓ ((finRotate (2 * m)).symm j)).2 (ℓ j).1) : ℝ≥0∞) else 1)
            let phased := ((component Complex.re - component (fun z => -z.re) : ℝ) : ℂ) +
              Complex.I * ((component Complex.im - component (fun z => -z.im) : ℝ) : ℂ)
            let model := fun p => profilePsi p ^ (2 * m - i.val + 1) *
              profilePsi (p + w k) ^ (i.val + 1) * ∏ j ∈ J, profile j p
            Integrable model omegaMeasure ∧
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ → Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            ‖phased - ((profilePsi (w k) ^ 2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)‖ ≤
              C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ)))
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let ξ := corrLength L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        ∀ i : Fin R, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
          Integrable (fun p => profilePsi p ^ (R - i.val + 1) *
            profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
          ‖phasedCycleSum L β R i (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) -
              (profile R i.val w : ℂ)‖ ≤ C * lam ^ c := by
  obtain ⟨m, hm⟩ := hReven
  rw [← two_mul] at hm
  subst R
  have : NeZero m := ⟨by omega⟩
  have hr : ∀ k ∈ ({m} : Finset ℕ), 2700 ≤ 2*k := by simpa using hR
  obtain ⟨γ, hγ, _, H⟩ := h_finite_decorated_cycle_catalogue_bounds {m} hr Cb CopAbs
    δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c, hc, H⟩ := H γ hγ le_rfl
  refine ⟨min c 0.000002, lt_min hc (by norm_num), fun M => ?_⟩
  obtain ⟨τ, hτ, H⟩ := H M
  obtain ⟨τ', hτ', F0⟩ := h_two_frequency_marked_cycle_profile m inferInstance (by omega) Cb CopAbs
    δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ τ', lt_min hτ hτ', ?_⟩
  intro t ht ht' look p r s n R a radius threshold cut CI Cw Co Cp Cm Cf b d e f g h j u hp
  obtain ⟨C, hC, N, H⟩ := H t ht (ht'.trans (min_le_left _ _)) look p r s n R a radius threshold
    cut CI Cw Co Cp Cm Cf b d e f g h j u hp
  obtain ⟨D, hD, N', F⟩ := F0 t ht (ht'.trans (min_le_right _ _)) look p r s n R a radius
    threshold cut CI Cw Co Cp Cm Cf b d e f g h j u
  obtain ⟨ε, hε, hsmall⟩ := small_error m D
  refine ⟨6*C + D, by positivity, max (max N N') (max 1 ⌈c₀⁻¹ / ε⌉₊), ?_⟩
  intro L hL T hist β hβ hs hT lam ξ profile i hi
  simp only [max_le_iff] at hL
  obtain ⟨hl,hlε⟩ := Auxiliary154.small_coupling hL.2.1 hist.1 hε hL.2.2 hβ hs hT
  obtain ⟨hl1, he⟩ := hsmall lam hl hlε
  have hξ : 1/2 ≤ ξ := by
    apply Auxiliary789.corrLength_ge_half hβ
    apply Auxiliary789.chi_ge_two hβ
    refine le_trans ?_ hs
    unfold entryS0
    nlinarith [one_le_entryR hL.2.1, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let I := fun b => exposureIe L β (.cycle m) (0 : Fin (2*m)) (marks i) (test hi b)
  -- Use the trace without any pivotal tests, at both w and zero.
  have trace (w : E) (hw : ‖w‖ ≤ 1) :
      Integrable (fun p => profilePsi p ^ (2*m - i.val + 1) *
        profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
      ‖pack (fun part => I (pos (F19.rescaledTorusFrequency 1 (ξ⁻¹ • w)) part)) -
        (profile (2*m) i.val w : ℂ)‖ ≤ D * lam ^ (0.000002 : ℝ) := by
    let k := F19.rescaledTorusFrequency 1 (ξ⁻¹ • w)
    obtain ⟨hk, hwk⟩ := frequency hξ w hw
    have fi : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    obtain ⟨hint, _, htrace⟩ := F L hL.1.2 T hist β hβ hs hT i k fi hk
      ∅ (fun _ _ => 1) (by simp) (by simp) (fun _ _ => le_rfl) (by simp)
      0 (fun _ _ => 1) le_rfl (by simp) (by simp)
    dsimp only [k, ξ] at hint htrace hwk
    simp only [hwk, mul_one, ENNReal.coe_one, ite_self, Finset.prod_const_one, zero_add]
      at hint htrace
    let A := fun (z : Labels i → ℂ) => pack (fun part =>
      exposureIe L β (.cycle m) (0 : Fin (2*m)) (marks i)
        (fun _ _ _ v => ENNReal.ofReal (part (z v))))
    have heq : (fun v : Labels i => mFourier (disp hi v) k) =
        (fun v => ∑ s, ∑ t, mFourier (v i t - v 0 s) k) :=
      funext fun v => (labels_phase hi v k).symm
    refine ⟨hint, ?_⟩
    change ‖A (fun v => mFourier (disp hi v) k) - _‖ ≤ _
    rw [heq]
    exact htrace
  have hn : I (fun _ => 1) ≠ 0 :=
    alt_ne hβ hi ξ _ he (trace 0 (by simp)).2
  have ha (j) : marks i j ≤ 2 := List.count_le_length
  have hs' : ∑ j, marks i j = 2 := sum_markVector _
  obtain ⟨_, _, _, _, _, hlo, hup⟩ := H L hL.1.1 T hist β hβ hs hT m (by simp)
    (marks i) ha hs'.ge (hs'.trans_le (by decide))
  intro w hw
  obtain ⟨hint, htrace⟩ := trace w hw
  refine ⟨hint, combine hl hl1 hC hD (GenuineCycleTopRankFourierProfileV2.compare hβ hi (ξ⁻¹ • w) hn hlo ?_) htrace⟩
  intro b hb
  -- The empty embedding leaves only the arbitrary label test.
  have hu := hup 0 ⟨Fin.elim0, fun j => Fin.elim0 j⟩ (by decide) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun _ => 1) (fun _ _ _ => le_rfl)
    (fun _ => le_rfl) (fun _ v => b (disp hi v)) (fun _ v => hb _)
  simp only [mul_one] at hu
  exact hu

end Z6
