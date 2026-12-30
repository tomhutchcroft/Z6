module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.DeficitPathGeneratorCompactSubcriticalExhaustionAux
import Z6.Proofs.DeficitPathGeneratorCompactSubcriticalExhaustionAux2
import Z6.Proofs.DeficitPathGeneratorCompactSubcriticalExhaustionAux3

/-!
# Compact subcritical exhaustion for the deficit path bracket

We couple every intensity in the compact interval to a larger subcritical intensity by independent
thinning. The integrand is a finite Bernoulli polynomial on each good cluster window. Bounds on
that polynomial and its derivative allow the same boundary estimate to transfer both the brackets
and their right derivatives.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary843

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Auxiliary839 (Site Config cube moved edges)

private theorem cut_cluster_subset (D : Set Site) (ω : Config) (x : Site) : Kcut D ω x ⊆ D := by
  intro y hy
  exact cutCluster_subset hy.1 hy.2

private theorem volDef_zero (L : ℕ) (b : ℝ≥0) {p : ℕ} (hp : p ≠ 0) (D : Set Site)
    {u v : Site} (h : u ∉ D ∨ v ∉ D) : volDef L b p D u v = 0 := by
  rcases h with h | h <;> simp [volDef, volumeAt, Kcut, h, hp]

private theorem vertexDef_zero (L : ℕ) (b : ℝ≥0) (D : Set Site)
    {u z v y : Site} (h : u ∉ D ∨ v ∉ D ∨ z ∉ D ∨ y ∉ D) :
    vertexDef L b D u z v y = 0 := by
  rcases h with h | h | h | h
  · simp [vertexDef, Kcut, h]
  · simp [vertexDef, Kcut, h]
  · have hz (ω) : z ∉ Kcut D ω u := fun hz => h (cut_cluster_subset D ω u hz)
    simp [vertexDef, hz]
  · have hy (ω) : y ∉ Kcut D ω v := fun hy => h (cut_cluster_subset D ω v hy)
    simp [vertexDef, hy]

private theorem phasedDef_zero (L : ℕ) (b : ℝ≥0) (D : Set Site) (k : EuclideanSpace ℝ (Fin 6))
    {u v : Site} (h : u ∉ D ∨ v ∉ D) : phasedDef L b D k u v = 0 := by
  simp only [phasedDef, vertexDef_zero _ _ _ (h.imp_right Or.inl), Complex.ofReal_zero, mul_zero, tsum_zero]

private theorem endpoint_ungate {n : ℕ} [NeZero n] (L : ℕ) (D : Set Site) (A : Path n)
    (g : Site → Site → E)
    (hg : ∀ u v, u ∉ D \ (pathUnion A : Set Site) ∨ v ∉ D \ (pathUnion A : Set Site) → g u v = 0) :
    endpoint L D A g =
      ∑' u, ∑' v, (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v) • g u v := by
  exact tsum_congr fun u => tsum_congr fun v => by
    split
    · rfl
    · rw [hg _ _ (not_and_or.mp ‹¬ _›), smul_zero]

omit [NormedSpace ℝ E] in
private theorem finite_double {α : Type*} (S : Finset α) (g : α → α → E)
    (h : ∀ u v, u ∉ S ∨ v ∉ S → g u v = 0) :
    ∑' u, ∑' v, g u v = ∑ u ∈ S, ∑ v ∈ S, g u v := by
  rw [tsum_eq_sum fun u hu => by simp only [h u _ (.inl hu), tsum_zero]]
  exact Finset.sum_congr rfl fun u _ => tsum_eq_sum fun v hv => h u v (.inr hv)

private def finiteRestrict (S : Finset Site) (ω : Config) (e : Bond) :=
  if ∀ x ∈ e.val, x ∈ S then ω e else false

private theorem cut_fin (S : Finset Site) : Auxiliary839.cut (S : Set Site) = finiteRestrict S := by
  funext ω e
  by_cases h : ∀ x ∈ e.val, x ∈ S
  · have h' : ∀ x ∈ e.val, x ∈ (S : Set Site) := h
    unfold Auxiliary839.cut finiteRestrict
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ ∀ x ∈ e.val, x ∈ (S : Set Site) := h
    unfold Auxiliary839.cut finiteRestrict
    rw [ite_eq_right h', ite_eq_right h]

private def bracketWith {n : ℕ} [NeZero n] (L : ℕ) (S : Finset Site)
    (cut : Config → Config) (b : ℝ) (f : Path n → E) :=
  let K (ω : Config) (x : Site) := {y | x ∈ S ∧ y ∈ cluster (cut ω) x}
  (S.card : ℝ)⁻¹ • ∑ x ∈ S, ∫ ω, (size (K ω x))⁻¹ •
    ∑' A : {A : Path n // (fun j => (A j : Set Site)) ∈ cycleTuples n (cut ω) (K ω x) ∧
        ∀ j, A j ⊆ S}, (pathWeight L A.1).toReal • f A.1 ∂percolationMeasure L b.toNNReal

private abbrev finiteBracket {n : ℕ} [NeZero n] (L : ℕ) (S : Finset Site) (b : ℝ)
    (f : Path n → E) := bracketWith L S (finiteRestrict S) b f

private theorem finiteBracket_rows {n : ℕ} [NeZero n] (L : ℕ) (S : Finset Site) (b : ℝ)
    (f : Path n → E) :
    finiteBracket L S b f =
      (S.card : ℝ)⁻¹ • ∑ x ∈ S, ∫ ω, outerRow L S x f ω ∂percolationMeasure L b.toNNReal := by
  unfold finiteBracket
  rw [← cut_fin]
  unfold bracketWith
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun x hx => integral_congr_ae (ae_of_all _ fun ω => ?_)
  unfold outerRow
  have hr : {y | x ∈ S ∧ y ∈ cluster (Auxiliary839.cut S ω) x} = cluster (Auxiliary839.cut S ω) x := by
    simp [hx]
  simp only [ite_eq_left (show x ∈ (S : Set Site) from hx), hr]
  apply congrArg ((size (cluster (Auxiliary839.cut S ω) x))⁻¹ • ·)
  let T : Set (Path n) := {A | (fun j => (A j : Set Site)) ∈
    cycleTuples n (Auxiliary839.cut S ω) {y | x ∈ S ∧ y ∈ cluster (Auxiliary839.cut S ω) x} ∧ ∀ j, A j ⊆ S}
  change (∑' A : T, (pathWeight L A.1).toReal • f A.1) = _
  rw [tsum_subtype T (fun A => (pathWeight L A).toReal • f A)]
  exact tsum_congr fun A => by
    simp only [T, Set.indicator_apply, Set.mem_ofPred_eq, valid, hr, Finset.coe_subset]

private theorem lattice_row {n : ℕ} [NeZero n] (L : ℕ) (f : Path n → E) (ω : Config) :
    outerRow L univ 0 f ω = (size (cluster ω 0))⁻¹ • F16.pathSum L n f ω (cluster ω 0) := by
  have hcut : Auxiliary839.cut univ ω = ω := by funext e; simp [Auxiliary839.cut]
  unfold outerRow
  rw [ite_eq_left (Set.mem_univ 0), hcut]
  unfold F16.pathSum finLift
  by_cases hf : (cluster ω 0).Finite
  · simp only [dite_eq_left hf]
    congr 1
    let T : Set (Path n) := {A | (fun j => (A j : Set Site)) ∈ cycleTuples n ω (hf.toFinset : Set Site)}
    change _ = ∑' A : T, (pathWeight L A.1).toReal • f A.1
    rw [tsum_subtype T (fun A => (pathWeight L A).toReal • f A)]
    refine tsum_congr fun A => ?_
    have he : A ∈ T ↔ valid univ ω 0 A := by
      change (fun j => (A j : Set Site)) ∈ cycleTuples n ω (hf.toFinset : Set Site) ↔ _
      simp only [hf.coe_toFinset, valid, hcut, Set.subset_univ, implies_true, and_true]
    simp only [Set.indicator_apply, he]
  · simp only [Set.encard_eq_top hf, size, ENat.toENNReal_top, ENNReal.toReal_top, inv_zero, zero_smul]

private abbrev Kfin (S : Finset Site) (ω : Config) (u : Site) :=
  {y | u ∈ S ∧ y ∈ cluster (finiteRestrict S ω) u}

private theorem Kfin_eq (S : Finset Site) (ω : Config) (u : Site) :
    Kfin S ω u = Kcut S ω u := by
  unfold Kfin
  rw [← cut_fin]
  rfl

private def vertexFin (L : ℕ) (b : ℝ≥0) (D : Finset Site) (u z v y : Site) : ℝ :=
  let μ := percolationMeasure L b
  (μ {ω | z ∈ Kfin D ω u} * μ {ω | y ∈ Kfin D ω v}).toReal -
      (μ {ω | z ∈ Kfin D ω u ∧ y ∈ Kfin D ω v ∧ v ∉ Kfin D ω u}).toReal

private def volDefFin (L : ℕ) (b : ℝ≥0) (p : ℕ) (D : Finset Site) (u v : Site) : ℝ :=
  (∫⁻ ω, ((Kfin D ω u).encard : ℝ≥0∞) ∂percolationMeasure L b).toReal *
    (∫⁻ ω, ((Kfin D ω v).encard : ℝ≥0∞)^p ∂percolationMeasure L b).toReal -
    (∫⁻ ω in {ω | Kfin D ω u ≠ Kfin D ω v},
      ((Kfin D ω u).encard : ℝ≥0∞) * ((Kfin D ω v).encard : ℝ≥0∞)^p
      ∂percolationMeasure L b).toReal

private def phaseFinite {n : ℕ} [NeZero n] (L : ℕ) (k : EuclideanSpace ℝ (Fin 6))
    (S : Finset Site) (b : ℝ) (A : Path n) :=
  let D := S \ pathUnion A
  ∑ u ∈ D, ∑ v ∈ D, ((attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) : ℂ) *
    ∑ z ∈ D, ∑ y ∈ D, F16.latticePhase k (y-z) * (vertexFin L b.toNNReal D u z v y : ℂ)

private def volFinite {n : ℕ} [NeZero n] (L : ℕ) (i : Fin n) (p j : ℕ)
    (S : Finset Site) (b : ℝ) (A : Path n) :=
  let D := S \ pathUnion A
  ((A i).card : ℝ)^j * ∑ u ∈ D, ∑ v ∈ D, attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v *
    volDefFin L b.toNNReal p D u v

private theorem vertexFin_eq (L : ℕ) (b : ℝ≥0) (D : Finset Site) (u z v y : Site) :
    vertexFin L b D u z v y = vertexDef L b D u z v y := by
  simp only [vertexFin, vertexDef, Kfin_eq]

private theorem volDefFin_eq (L : ℕ) (b : ℝ≥0) (p : ℕ) (D : Finset Site) (u v : Site) :
    volDefFin L b p D u v = volDef L b p D u v := by
  simp only [volDefFin, volDef, volumeAt, pow_one, Kfin_eq]

private theorem phase_eval_finite {n : ℕ} [NeZero n] (L : ℕ) (k : EuclideanSpace ℝ (Fin 6))
    (S : Finset Site) (b : ℝ) (A : Path n) :
    endpoint L S A (phasedDef L b.toNNReal ((S \ pathUnion A : Finset Site) : Set Site) k) =
    phaseFinite L k S b A := by
  let D := S \ pathUnion A
  rw [endpoint_ungate _ _ _ _ (fun _ _ h => phasedDef_zero _ _ _ _ (by simpa [D] using h))]
  unfold phaseFinite
  simp only [Complex.real_smul, vertexFin_eq]
  rw [finite_double D _]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    unfold phasedDef
    rw [finite_double D _]
    exact fun z y h => by rw [vertexDef_zero _ _ _ (Or.inr (Or.inr h)), Complex.ofReal_zero, mul_zero]
  · exact fun u v h => by rw [phasedDef_zero _ _ _ _ h, mul_zero]

private theorem vol_eval_finite {n : ℕ} [NeZero n] (L : ℕ) (i : Fin n) (p j : ℕ)
    (hp : p ≠ 0) (S : Finset Site) (b : ℝ) (A : Path n) :
    endpoint L S A (fun u v => ((A i).card : ℝ)^j *
      volDef L b.toNNReal p (S \ pathUnion A : Finset Site) u v) = volFinite L i p j S b A := by
  let D := S \ pathUnion A
  rw [endpoint_ungate _ _ _ _ (fun u v h => by rw [volDef_zero _ _ hp _ (by simpa [D] using h), mul_zero])]
  unfold volFinite
  simp only [smul_eq_mul, volDefFin_eq]
  rw [finite_double D _]
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  · exact fun u v h => by rw [volDef_zero _ _ hp _ h, mul_zero, mul_zero]

private theorem phase_eval_lattice {n : ℕ} [NeZero n] (L : ℕ) (k : EuclideanSpace ℝ (Fin 6))
    (b : ℝ) (A : Path n) :
    endpoint L univ A (phasedDef L b.toNNReal ((pathUnion A : Set Site)ᶜ) k) =
      phasedPathEndDeficit L b.toNNReal (A 0) (A (Fin.rev 0)) (pathUnion A) k := by
  rw [endpoint_ungate _ _ _ _ (fun _ _ h => phasedDef_zero _ _ _ _ (by simpa using h))]
  unfold phasedPathEndDeficit phasedDef
  simp only [Complex.real_smul, vertexDef, Kcut_compl, vertexDeficit, twoPointOff]

private theorem vol_eval_lattice {n : ℕ} [NeZero n] (L : ℕ) (i : Fin n) (p : ℕ+) (j : ℕ)
    (b : ℝ) (A : Path n) :
    endpoint L univ A (fun u v => ((A i).card : ℝ)^j *
      volDef L b.toNNReal p ((pathUnion A : Set Site)ᶜ) u v) =
      ((A i).card : ℝ)^j * pathEndDeficit L b.toNNReal (A 0) (A (Fin.rev 0)) (pathUnion A) 1 p := by
  rw [endpoint_ungate _ _ _ _ (fun _ _ h => by rw [volDef_zero _ _ p.ne_zero _ (by simpa using h), mul_zero])]
  simp only [pathEndDeficit, ← tsum_mul_left, volDef, volumeAt, Kcut_compl, offDeficit, offMoment,
    PNat.val_ofNat, pow_one, smul_eq_mul]
  exact tsum_congr fun u => tsum_congr fun v => by ring

private abbrev CompactLimit (bMax : ℝ≥0) (f : ℕ → ℝ → E) (g : ℝ → E) :=
  (∀ b ∈ Icc (0 : ℝ) (bMax : ℝ), DifferentiableWithinAt ℝ g (Ici 0) b ∧
      ∀ N, DifferentiableWithinAt ℝ (f N) (Ici 0) b) ∧
    TendstoUniformlyOn f g atTop (Icc (0 : ℝ) (bMax : ℝ)) ∧
    TendstoUniformlyOn (fun N b => derivWithin (f N) (Ici 0) b)
      (fun b => derivWithin g (Ici 0) b) atTop (Icc (0 : ℝ) (bMax : ℝ))

private theorem compact_congr {bMax c : ℝ≥0} (hc : bMax < c)
    {f f' : ℕ → ℝ → E} {g g' : ℝ → E}
    (hf : ∀ N, EqOn (f N) (f' N) (Icc 0 (c : ℝ))) (hg : EqOn g g' (Icc 0 (c : ℝ)))
    (h : CompactLimit bMax f g) : CompactLimit bMax f' g' := by
  have ht {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (bMax : ℝ)) {r r' : ℝ → E}
      (he : EqOn r r' (Icc 0 (c : ℝ))) : r =ᶠ[𝓝[Ici 0] b] r' := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] b, x ∈ Ici 0),
      (gt_mem_nhds (hb.2.trans_lt (show (bMax : ℝ) < c from hc))).filter_mono nhdsWithin_le_nhds] with x hx hx'
    exact he ⟨hx, hx'.le⟩
  refine ⟨fun b hb => ⟨?_, fun N => ?_⟩, ?_, ?_⟩
  · exact (h.1 b hb).1.congr_of_eventuallyEq (ht hb hg).symm (hg ⟨hb.1, hb.2.trans hc.le⟩).symm
  · exact ((h.1 b hb).2 N).congr_of_eventuallyEq (ht hb (hf N)).symm (hf N ⟨hb.1, hb.2.trans hc.le⟩).symm
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.2.1 ε hε] with N hN b hb
    have hb' : b ∈ Icc (0 : ℝ) (c : ℝ) := ⟨hb.1, hb.2.trans hc.le⟩
    rw [← hf N hb', ← hg hb']
    exact hN b hb
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.2.2 ε hε] with N hN b hb
    have hf' := (ht hb (hf N)).derivWithin_eq (hf N ⟨hb.1, hb.2.trans hc.le⟩)
    have hg' := (ht hb hg).derivWithin_eq (hg ⟨hb.1, hb.2.trans hc.le⟩)
    rw [← hf', ← hg']
    exact hN b hb

private theorem phase_family {n : ℕ} [NeZero n] {L : ℕ} (hL : 1 ≤ L) (hface : Faces L)
    {bMax c : ℝ≥0} (hc : bMax < c) (hc' : (c : ℝ≥0∞) < criticalIntensity L)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (ht : ∀ b ≤ c, TailBound L b a C)
    (k : EuclideanSpace ℝ (Fin 6)) :
    CompactLimit bMax (fun N b => finiteBracket L (cube N) b (phaseFinite (n := n) L k (cube N) b))
      (fun b => phasedPathDeficit L b.toNNReal n k) := by
  have hm := phaseMark_meas (n := n) k
  have hmark Q A (_ : ∀ j, A j ⊆ Q) U V := phaseMark_bound (n := n) k Q A U V
  have hroot := transfer L hL hface hc ha hC (ht c le_rfl) (phaseMark (n := n) k) hm 2 hmark
  have hr (D : Set Site) (x : Site) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) (c : ℝ)) :
      rootMean L (phaseMark (n := n) k) D x b =
        ∫ ω, outerRow L D x (fun A : Path n => endpoint L D A
          (phasedDef L b.toNNReal (D \ (pathUnion A : Set Site)) k)) ω ∂percolationMeasure L b.toNNReal := by
    have hb' : b.toNNReal ≤ c := by simpa only [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb.1] using hb.2
    exact root_formula hL b ha hC (ht _ hb') _ hm (phaseMark_shift k) 2 hmark D x _
      (fun A u v hu hv => phase_pair_data (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hb') hc') k A _ hu hv)
  apply compact_congr hc _ _ hroot
  · intro N b hb
    dsimp only
    rw [finiteBracket_rows]
    unfold average
    congr 1
    exact Finset.sum_congr rfl fun x _ => by
      dsimp only
      rw [← root_center L _ hm (phaseMark_shift k) N x b, hr _ _ _ hb]
      simp_rw [← Finset.coe_sdiff, phase_eval_finite]
  · intro b hb
    rw [hr _ _ _ hb]
    simp_rw [← Set.compl_eq_univ_sdiff, phase_eval_lattice, lattice_row]
    unfold phasedPathDeficit rootBracketComplex
    exact integral_congr_ae (ae_of_all _ fun ω => by
      dsimp only
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm])

private def volLattice {n : ℕ} [NeZero n] (L : ℕ) (i : Fin n) (p : ℕ+) (j : ℕ) (b : ℝ) :=
  rootBracketReal L b.toNNReal (F16.pathSum L n fun A =>
    ((A i).card : ℝ)^j * pathEndDeficit L b.toNNReal (A 0) (A (Fin.rev 0)) (pathUnion A) 1 p)

private theorem vol_family {n : ℕ} [NeZero n] {L : ℕ} (hL : 1 ≤ L) (hface : Faces L)
    {bMax c : ℝ≥0} (hc : bMax < c) (hc' : (c : ℝ≥0∞) < criticalIntensity L)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (ht : ∀ b ≤ c, TailBound L b a C)
    (i : Fin n) (p : ℕ+) (j : ℕ) :
    CompactLimit bMax (fun N b => finiteBracket L (cube N) b (volFinite L i p j (cube N) b))
      (volLattice L i p j) := by
  let m := volMark i (p : ℕ) j
  have hm := volMark_meas i (p : ℕ) j
  have hmark := volMark_bound i (p : ℕ) j
  have hroot := transfer L hL hface hc ha hC (ht c le_rfl) m hm _ hmark
  have hr (D : Set Site) (x : Site) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) (c : ℝ)) :
      rootMean L m D x b = ∫ ω, outerRow L D x (fun A => endpoint L D A
        (fun u v => ((A i).card : ℝ)^j * volDef L b.toNNReal p (D \ (pathUnion A : Set Site)) u v))
        ω ∂percolationMeasure L b.toNNReal := by
    have hb' : b.toNNReal ≤ c := by simpa only [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb.1] using hb.2
    exact root_formula hL b ha hC (ht _ hb') _ hm (volMark_shift i p j) _ hmark D x _
      (fun A u v hu hv => volume_pair_data (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hb') hc')
        i p j p.ne_zero A _ hu hv)
  apply compact_congr hc _ _ hroot
  · intro N b hb
    dsimp only
    rw [finiteBracket_rows]
    unfold average
    congr 1
    exact Finset.sum_congr rfl fun x _ => by
      dsimp only
      rw [← root_center L _ hm (volMark_shift i p j) N x b, hr _ _ _ hb]
      simp_rw [← Finset.coe_sdiff, vol_eval_finite _ _ _ _ p.ne_zero]
  · intro b hb
    rw [hr _ _ _ hb]
    simp_rw [← Set.compl_eq_univ_sdiff, vol_eval_lattice, lattice_row]
    unfold volLattice rootBracketReal
    exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [smul_eq_mul, div_eq_mul_inv, mul_comm])

end

end Auxiliary843

set_option linter.unusedVariables false in
/-- Exhaustion uses free boxes with the per-vertex bracket averaged over the box. The intensity
derivatives converge on compact subcritical intervals, with the right derivative at zero. -/
theorem deficit_path_generator_compact_subcritical_exhaustion_of_inputs
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
      (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    (L : ℕ) (hL : 1 ≤ L) (bMax : ℝ≥0) (hMax : (bMax : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (i : Fin n) (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let box (N : ℕ) := Finset.Icc (fun _ : Fin 6 => -(N : ℤ)) (fun _ => (N : ℤ))
    let restrict (S : Finset Site) (ω : Bond → Bool) :=
      fun e : Bond => if ∀ x ∈ e.val, x ∈ S then ω e else false
    let K (S : Finset Site) (ω : Bond → Bool) (u : Site) : Set Site :=
      {x | u ∈ S ∧ x ∈ cluster (restrict S ω) u}
    let moment (p : ℕ+) (S : Finset Site) (b : ℝ) (u : Site) :=
      (∫⁻ ω, ((K S ω u).encard : ℝ≥0∞) ^ (p : ℕ) ∂percolationMeasure L b.toNNReal).toReal
    let deficit (p : ℕ+) (S : Finset Site) (b : ℝ) (u v : Site) :=
      moment 1 S b u * moment p S b v -
        (∫⁻ ω in {ω | K S ω u ≠ K S ω v},
          ((K S ω u).encard : ℝ≥0∞) * ((K S ω v).encard : ℝ≥0∞) ^ (p : ℕ)
            ∂percolationMeasure L b.toNNReal).toReal
    let phased (S : Finset Site) (b : ℝ) (u v : Site) :=
      let μ := percolationMeasure L b.toNNReal
      ∑ z ∈ S, ∑ y ∈ S, F16.latticePhase k (y - z) *
        ((μ {ω | z ∈ K S ω u} * μ {ω | y ∈ K S ω v}).toReal -
          (μ {ω | z ∈ K S ω u ∧ y ∈ K S ω v ∧ v ∉ K S ω u}).toReal : ℝ)
    let bracket {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : Finset Site) (b : ℝ) (f : (Fin n → Finset Site) → E) :=
      (S.card : ℝ)⁻¹ • ∑ x ∈ S,
        ∫ ω, (((K S ω x).encard : ℝ≥0∞).toReal)⁻¹ •
          ∑' A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n (restrict S ω) (K S ω x) ∧
              ∀ j, A j ⊆ S},
            (pathWeight L A.val).toReal • f A.val ∂percolationMeasure L b.toNNReal
    let volumeTerm (m : ℕ+) (S : Finset Site) (b : ℝ) (A : Fin n → Finset Site) :=
      let D := S \ pathUnion A
      ∑ u ∈ D, ∑ v ∈ D, attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v *
        deficit m D b u v
    let H (N : ℕ) (b : ℝ) := bracket (box N) b (fun A =>
      let D := box N \ pathUnion A
      ∑ u ∈ D, ∑ v ∈ D, (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
        phased D b u v)
    let A (N : ℕ) (b : ℝ) := bracket (box N) b (fun a => ((a i).card : ℝ) * volumeTerm 1 (box N) b a)
    let K₂ (N : ℕ) (b : ℝ) := bracket (box N) b (volumeTerm 2 (box N) b)
    let converges {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (f : ℕ → ℝ → E) (g : ℝ → E) :=
      (∀ b ∈ Icc (0 : ℝ) (bMax : ℝ), DifferentiableWithinAt ℝ g (Ici 0) b ∧
        ∀ N, DifferentiableWithinAt ℝ (f N) (Ici 0) b) ∧
      TendstoUniformlyOn f g atTop (Icc (0 : ℝ) (bMax : ℝ)) ∧
      TendstoUniformlyOn (fun N b => derivWithin (f N) (Ici 0) b)
        (fun b => derivWithin g (Ici 0) b) atTop (Icc (0 : ℝ) (bMax : ℝ))
    converges H (fun b => phasedPathDeficit L b.toNNReal n k) ∧
    converges A (fun b => markedPathDeficit L b.toNNReal n i) ∧
    converges K₂ (fun b => secondMomentPathDeficit L b.toNNReal n) := by
  classical
  intro Site box restrict K moment deficit phased bracket volumeTerm H A K₂ converges
  obtain ⟨c', hbc', hc'⟩ := exists_between hMax
  let c := c'.toNNReal
  have hc : bMax < c := ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal (hc'.trans_le le_top).ne])
  have hsub : (c : ℝ≥0∞) < criticalIntensity L := by
    simpa only [c, ENNReal.coe_toNNReal (hc'.trans_le le_top).ne] using hc'
  obtain ⟨a, ha, C, hC⟩ := (h_subcritical_uniform_integrability L hL c hsub).1
  have ht (b : ℝ≥0) (hb : b ≤ c) : Auxiliary843.TailBound L b a (max C 0) := fun r =>
    ((hC b hb).2.2 r).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
  have hf : Auxiliary843.Faces L := (h_box_truncation L).2.1
  have hH := Auxiliary843.phase_family (n := n) hL hf hc hsub ha (le_max_right C 0) ht k
  have hA := Auxiliary843.vol_family hL hf hc hsub ha (le_max_right C 0) ht i 1 1
  have hK := Auxiliary843.vol_family hL hf hc hsub ha (le_max_right C 0) ht i 2 0
  change Auxiliary843.CompactLimit bMax H (fun b => phasedPathDeficit L b.toNNReal n k) ∧
    Auxiliary843.CompactLimit bMax A (fun b => markedPathDeficit L b.toNNReal n i) ∧
    Auxiliary843.CompactLimit bMax K₂ (fun b => secondMomentPathDeficit L b.toNNReal n)
  have hm : Auxiliary843.volLattice L i 1 1 = (fun b => markedPathDeficit L b.toNNReal n i) := by
    funext b
    simp only [Auxiliary843.volLattice, markedPathDeficit, pow_one]
  have hk : Auxiliary843.volLattice L i 2 0 = (fun b => secondMomentPathDeficit L b.toNNReal n) := by
    funext b
    simp only [Auxiliary843.volLattice, secondMomentPathDeficit, pow_zero, one_mul]
  have hbox (N : ℕ) : Auxiliary839.cube N = box N := rfl
  have hKfin (D : Finset Site) (ω : Bond → Bool) (u : Site) : Auxiliary843.Kfin D ω u = K D ω u := rfl
  have hA' (N : ℕ) (b : ℝ) : Auxiliary843.volFinite L i ((1 : ℕ+) : ℕ) 1 (Auxiliary839.cube N) b =
      (fun a => ((a i).card : ℝ) * volumeTerm 1 (box N) b a) := by
    funext a
    simp only [Auxiliary843.volFinite, Auxiliary843.volDefFin, volumeTerm, deficit, moment, PNat.val_ofNat,
      pow_one, hbox, hKfin]
    rfl
  have hK' (N : ℕ) (b : ℝ) : Auxiliary843.volFinite L i ((2 : ℕ+) : ℕ) 0 (Auxiliary839.cube N) b =
      volumeTerm 2 (box N) b := by
    funext a
    simp only [Auxiliary843.volFinite, Auxiliary843.volDefFin, volumeTerm, deficit, moment, PNat.val_ofNat,
      pow_zero, one_mul, pow_one, hbox, hKfin]
    rfl
  simp only [hA', hm] at hA
  simp only [hK', hk] at hK
  exact ⟨hH, hA, hK⟩

end Z6
