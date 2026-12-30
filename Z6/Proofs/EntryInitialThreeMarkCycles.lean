module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Foundations.RootedLaw
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.Rerooting
import Z6.Foundations.CovarianceSign
import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-!
# Three marks at the initial time

Resolve the contacts around the cycle and use the marked tree bounds. At least four two-point
factors remain, allowing the coarse fourth convolution estimate at the initial time.
-/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary898

open Auxiliary523 DiscreteConvolution

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Shape := Finset Site
private abbrev Tuple (n : ℕ) := Fin n → Shape
variable {L : ℕ} {β : ℝ≥0}
private abbrev Kernel := Site → ℝ≥0∞
private abbrev Pair := Site × Site
private abbrev Test := Site → Site → Set Site → ℝ≥0∞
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

private theorem cycle_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin n → ℕ) :
    cycleSum L β n a = positive L β (fun A =>
      cycleWeight L (shapes A) * ∏ i, ((A i).card : ℝ≥0∞) ^ a i) := by
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  rw [← (Equiv.ofBijective _ (tuple_equiv (n := n) hω)).tsum_eq]
  simp only [Equiv.ofBijective_apply, asTuple, shapes, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe]

private noncomputable def evalT (v : Test) (K : Set Site) (p : Pair) :=
  if p.1 ∈ K ∧ p.2 ∈ K then v p.1 p.2 K else 0
private noncomputable def mean (L : ℕ) (β : ℝ≥0) (v : Test) (z : Site) :=
  ∫⁻ ω, evalT v (cluster ω 0) (0,z) ∂percolationMeasure L β
private def Valid (v : Test) : Prop :=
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

private noncomputable def mark (a : ℕ) : Test := fun _ _ K => (K.encard : ℝ≥0∞) ^ a

private theorem mark_valid (a : ℕ) : Valid (mark a) := by
  refine ⟨fun _ _ A B h => pow_le_pow_left' ?_ a, fun _ _ z _ => ?_⟩
  · exact ENat.toENNReal_mono (encard_mono h)
  · simp only [mark, (add_left_injective z).encard_image]

private theorem terminal_test {m : ℕ} (L : ℕ) (β : ℝ≥0) (A : Tuple (m+1)) (a : ℕ)
    (G : Site → Site → ℝ≥0∞) :
    ∑' B : Shape, percolationMeasure L β (event (Fin.snoc A B)) *
      (((B.card : ℝ≥0∞) ^ a) * ∑' u : B, ∑' y : B, G u y) ≤
    percolationMeasure L β (event A) * ∑' u, ∑' y, mean L β (mark a) (y-u) * G u y := by
  let p B := percolationMeasure L β (event (Fin.snoc A B))
  have he (B : Shape) : p B * (((B.card : ℝ≥0∞) ^ a) * ∑' u : B, ∑' y : B, G u y) =
      ∑' u, ∑' y, p B * evalT (mark a) B (u,y) * G u y := by
    change p B * (_ * (∑' u : (B : Set Site), ∑' y : (B : Set Site), G u y)) = _
    rw [← mul_assoc, tsum_subtype _ (fun u => ∑' y : (B : Set Site), G u y),
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ B
    · rw [indicator_of_mem (show u ∈ (B : Set Site) from hu), tsum_subtype _ (G u),
        ← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by by_cases hy : y ∈ B <;> simp [evalT, mark, hu, hy]
    · simp [hu, evalT]
  refine (tsum_congr he).trans_le ?_
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u => ?_
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  rw [ENNReal.tsum_mul_right, ← mul_assoc]
  exact mul_le_mul_left (peel L β (mark_valid a) A u y) _

private noncomputable def links (A B : Set Site) (f : Kernel) :=
  ∑' x : A, ∑' y : B, f (x.val - y.val)

private theorem terminal_links {m : ℕ} (L : ℕ) (β : ℝ≥0) (A : Tuple (m+1))
    (C D : Shape) (a : ℕ) (f : Kernel) :
    ∑' B : Shape, percolationMeasure L β (event (Fin.snoc A B)) *
      ((B.card : ℝ≥0∞) ^ a * (mergeRate L D B * links C B f)) ≤
    percolationMeasure L β (event A) * links C D (JE L ⋆ᵣ₊ (mean L β (mark a) ⋆ᵣ₊ f)) := by
  have reorg (B : Shape) :
      mergeRate L D B * links C B f =
      ∑' x : C, ∑' b : D, ∑' u : B, ∑' y : B, JE L (u.val-b.val) * f (x.val-y.val) := by
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rfl
  simp_rw [reorg, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  unfold links
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun b => ?_
  simp only [ENNReal.tsum_mul_left]
  have ht := terminal_test L β A a (fun u y => JE L (u-b.val) * f (x.val-y))
  simp only [ENNReal.tsum_mul_left] at ht
  refine ht.trans_eq ?_
  congr 1
  symm
  rw [conv_eq, ← (Equiv.subRight b.val).tsum_eq]
  refine tsum_congr fun u => ?_
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right, conv_eq]
  rw [← (Equiv.subRight u).tsum_eq, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]; ac_rfl

private theorem path_prod {m : ℕ} (L : ℕ) (A : Tuple (m+1)) :
    pathWeight L A = ∏ i : Fin m, mergeRate L (A i.castSucc) (A i.succ) := by
  rw [pathWeight, Fin.rev_zero]
  symm
  refine Finset.prod_bij (fun i _ => i.castSucc) (fun i _ => by simp)
    (fun i _ j _ h => Fin.castSucc_injective _ h) ?_ (fun i _ => by
      rw [show finRotate (m+1) i.castSucc = i.succ from finRotate_of_lt i.isLt])
  intro j hj
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hj).1
  exact ⟨i, Finset.mem_univ _, rfl⟩

private theorem cycle_split (L : ℕ) (A : Tuple n) :
    cycleWeight L (shapes A) = pathWeight L A * mergeRate L (A (Fin.rev 0)) (A 0) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [cycleWeight, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (Fin.rev (0 : Fin (m+1)))),
      Fin.rev_zero, finRotate_last]
    simp only [pathWeight, shapes, Fin.rev_zero]

private noncomputable def chain (L : ℕ) (β : ℝ≥0) (a : Fin n → ℕ) (f : Kernel) :=
  positive L β (fun A : Tuple n => pathWeight L A * links (A 0) (A (Fin.rev 0)) f *
    ∏ i, ((A i).card : ℝ≥0∞) ^ a i)

private theorem chain_closes (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin n → ℕ) :
    cycleSum L β n a = chain L β a (JE L) := by
  rw [cycle_eq hb, chain]
  congr 1
  funext A
  rw [cycle_split, mergeRate, tsum_comm]
  rfl

private theorem chain_step {m : ℕ} (L : ℕ) (β : ℝ≥0) (a : Fin (m+2) → ℕ) (f : Kernel) :
    chain L β a f ≤ chain L β (fun i : Fin (m+1) => a i.castSucc)
      (JE L ⋆ᵣ₊ (mean L β (mark (a (Fin.last _))) ⋆ᵣ₊ f)) := by
  simp only [chain, positive_eq]
  rw [← (Fin.snocEquiv (fun _ : Fin (m+2) => Shape)).tsum_eq, tsum_prod', tsum_comm]
  refine tsum_le_tsum fun A => ?_
  have hz (B : Shape) : (Fin.snoc A B : Tuple (m+2)) 0 = A 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [Fin.snocEquiv_apply, Fin.rev_zero, Fin.snoc_last, hz, path_prod]
  simp only [Fin.prod_univ_castSucc (n := m+1), Fin.prod_univ_castSucc (n := m),
    ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, div_eq_mul_inv]
  have h := mul_le_mul_left (terminal_links L β A (A 0) (A (Fin.last m)) (a (Fin.last _)) f)
    (pathWeight L A * ((A 0).card : ℝ≥0∞)⁻¹ *
      ∏ i : Fin (m+1), ((A i).card : ℝ≥0∞) ^ a i.castSucc)
  rw [← ENNReal.tsum_mul_right, path_prod] at h
  simp only [Fin.prod_univ_castSucc (n := m)] at h
  apply le_trans _ (h.trans_eq (by ac_rfl))
  exact tsum_le_tsum fun B => le_of_eq (by ac_rfl)

private theorem chain_one (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin 1 → ℕ)
    (f : Kernel) : chain L β a f = (mean L β (mark (a 0)) ⋆ᵣ₊ f) 0 := by
  let F := fun p : Set Site × Site =>
    ((∑' y : p.1, f (p.2-y.val)) * (p.1.encard : ℝ≥0∞) ^ a 0) / (p.1.encard : ℝ≥0∞)
  have hf (A : Set Site) (w x : Site) : F ((· + x) '' A, w+x) = F (A,w) := by
    dsimp only [F]
    rw [(add_left_injective x).encard_image,
      ← (Equiv.Set.image (· + x) A (add_left_injective x)).tsum_eq]
    simp only [Equiv.Set.image_apply, add_sub_add_right_eq_sub]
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
    rw [tsum_eq_single t (fun s hs => (hs (ht s)).elim), pathWeight_one, one_mul,
      Fin.prod_univ_one]
    change links (A : Set Site) A f * (A.card : ℝ≥0∞) ^ a 0 / _ = _
    rw [← ENat.toENNReal_coe, ← Set.encard_coe_eq_coe_finsetCard, hA]
    simp only [links, F, div_eq_mul_inv, ENNReal.tsum_mul_right]
  · rw [conv_eq]
    trans ∫⁻ ω, ∑' y, evalT (mark (a 0)) (cluster ω 0) (0,y) * f (0-y) ∂percolationMeasure L β
    · refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
      dsimp only [F]
      rw [ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω,
        tsum_subtype (cluster ω 0) (fun y => f (0-y)), ← ENNReal.tsum_mul_right]
      exact tsum_congr fun y => by
        by_cases hy : y ∈ cluster ω 0 <;> simp [evalT, mark, hy, mem_cluster_self, mul_comm]
    rw [lintegral_tsum fun y => aemeasurable_comp_cluster' hb
      (fun A => evalT (mark (a 0)) A (0,y) * f (0-y))]
    exact tsum_congr fun y => lintegral_mul_const'' _ (aemeasurable_comp_cluster' hb
      (fun A => evalT (mark (a 0)) A (0,y)))

private theorem mean_eq (L : ℕ) (β : ℝ≥0) (a : ℕ) (z : Site) :
    mean L β (mark a) z =
      ∫⁻ ω in {ω | z ∈ cluster ω 0}, ((cluster ω 0).encard : ℝ≥0∞) ^ a ∂percolationMeasure L β := by
  rw [← lintegral_indicator (measurableSet_mem_cluster z)]
  apply lintegral_congr
  intro ω
  simp [evalT, mark, mem_cluster_self, indicator_apply]

-- The degree counts factors remaining on the cycle. The cost counts powers
-- of susceptibility after integrating the other branches of the marked tree.
private def degree (a : ℕ) := 1 + min a 1
private def cost (a : ℕ) := 2 * a - min a 1

private theorem mean_conv (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (a : ℕ) (ha : a ≤ 2) (f : Kernel) (z : Site) :
    (mean L β (mark a) ⋆ᵣ₊ f) z ≤ 3 * susceptibility L β ^ cost a *
      ⨆ x, (cp (twoPoint L β) (degree a) ⋆ᵣ₊ f) x := by
  let t := twoPoint L β
  let X := susceptibility L β
  let u := t ⋆ᵣ₊ t
  let b := ⨆ x, (u ⋆ᵣ₊ f) x
  have h₁ : (u ⋆ᵣ₊ f) z ≤ b := le_iSup _ z
  have h₂ : ((t ⋆ᵣ₊ u) ⋆ᵣ₊ f) z ≤ X * b := by
    rw [conv_assoc]
    exact (iSup_conv_le t _ _).trans_eq (by rw [show ∑' x, t x = X from tsum_twoPoint L β])
  have h := entry_marked_two_point_tree_bounds hb
  interval_cases a
  · have he : mean L β (mark 0) = t := by
      funext y
      rw [mean_eq]
      simp [t, twoPoint]
    rw [he]
    change (t ⋆ᵣ₊ f) z ≤ 3 * X ^ 0 * ⨆ x, (t ⋆ᵣ₊ f) x
    exact (le_iSup _ z).trans (le_mul_of_one_le_left' (by norm_num))
  · have he (y) : mean L β (mark 1) y ≤ X * u y := by
      simp only [mean_eq, pow_one]
      exact (h y).1
    change _ ≤ 3 * X ^ 1 * b
    refine (conv_mono he (fun _ => le_rfl) z).trans ?_
    rw [conv_eq]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    rw [← conv_eq, pow_one]
    exact (mul_le_mul_right h₁ X).trans (le_mul_of_one_le_left' (by norm_num))
  · have he (y) : mean L β (mark 2) y ≤ X ^ 3 * u y + 2 * X ^ 2 * (t ⋆ᵣ₊ u) y := by
      rw [mean_eq]
      exact (h y).2
    change _ ≤ 3 * X ^ 3 * b
    refine (conv_mono he (fun _ => le_rfl) z).trans ?_
    rw [conv_eq]
    simp only [add_mul, mul_assoc, tsum_add, ENNReal.tsum_mul_left]
    rw [← conv_eq, ← conv_eq]
    exact (add_le_add (mul_le_mul_right h₁ (X ^ 3))
      (mul_le_mul_right (mul_le_mul_right h₂ (X ^ 2)) 2)).trans_eq (by ring)

private theorem height_step (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k a : ℕ) (ha : a ≤ 2) (f : Kernel) :
    (⨆ z, (cp (twoPoint L β) k ⋆ᵣ₊ (JE L ⋆ᵣ₊ (mean L β (mark a) ⋆ᵣ₊ f))) z) ≤
      3 * susceptibility L β ^ cost a *
        ⨆ x, (cp (twoPoint L β) (k + degree a) ⋆ᵣ₊ f) x := by
  rw [← conv_assoc, addRingConvolution_comm _ (JE L), conv_assoc]
  refine iSup_le fun z => (iSup_conv_le _ _ z).trans ?_
  rw [tsum_JE hL, one_mul, ← conv_assoc, addRingConvolution_comm _ (mean L β (mark a)),
    conv_assoc, ← cp_add, addRingConvolution_comm (cp _ k) (cp _ (degree a)), conv_assoc]
  exact iSup_le (mean_conv hb a ha _)

private theorem chain_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {m : ℕ} (a : Fin (m+1) → ℕ) (ha : ∀ i, a i ≤ 2) (f : Kernel) :
    chain L β a f ≤ 3 ^ (m+1) * susceptibility L β ^ (∑ i, cost (a i)) *
      ⨆ x, (cp (twoPoint L β) (∑ i, degree (a i)) ⋆ᵣ₊ f) x := by
  induction m generalizing f with
  | zero =>
    rw [chain_one hb]
    simp only [Nat.zero_add, pow_one]
    exact mean_conv hb _ (ha 0) _ _
  | succ m ih =>
    refine (chain_step L β a f).trans ((ih (fun i => a i.castSucc)
      (fun i => ha i.castSucc) _).trans ?_)
    refine (mul_le_mul_right (height_step hL hb _ _ (ha (Fin.last _)) f) _).trans_eq ?_
    rw [Fin.sum_univ_castSucc (n := m+1), Fin.sum_univ_castSucc (n := m+1),
      pow_succ (3 : ℝ≥0∞) (m+1), pow_add (susceptibility L β)]
    ac_rfl

-- Retain one interaction and exactly four two-point factors for the coarse estimate.
private theorem height_final (L : ℕ) (β : ℝ≥0) {k : ℕ} (hk : 4 ≤ k) :
    (⨆ x, (cp (twoPoint L β) k ⋆ᵣ₊ JE L) x) ≤ susceptibility L β ^ (k-4) *
      ⨆ x, (JE L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
        (twoPoint L β ⋆ᵣ₊ twoPoint L β))) x := by
  let t := twoPoint L β
  have he : cp t k = cp t (k-4) ⋆ᵣ₊ ((t ⋆ᵣ₊ t) ⋆ᵣ₊ (t ⋆ᵣ₊ t)) := by
    change cp t k = cp t (k-4) ⋆ᵣ₊ (cp t 2 ⋆ᵣ₊ cp t 2)
    rw [cp_add t 2, cp_add, Nat.sub_add_cancel hk]
  rw [he, conv_assoc, addRingConvolution_comm _ (JE L)]
  refine iSup_le fun z => (iSup_conv_le _ _ z).trans_eq ?_
  rw [tsum_cp, show ∑' x, t x = susceptibility L β from tsum_twoPoint L β]

omit [NeZero n] in
private theorem marks_le_two (m : Fin 3 → Fin n) (hm : 2 ≤ (Finset.univ.image m).card)
    (i : Fin n) : markVector (List.ofFn m) i ≤ 2 := by
  have hn : ¬(m 0 = i ∧ m 1 = i ∧ m 2 = i) := by
    rintro ⟨h₀, h₁, h₂⟩
    have he : Finset.univ.image m ⊆ {i} := by
      intro j hj
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_singleton]
      fin_cases k
      · exact h₀
      · exact h₁
      · exact h₂
    have := hm.trans (Finset.card_le_card he)
    simp at this
  have e : List.ofFn m = [m 0, m 1, m 2] := by simp [List.ofFn_succ]
  simp only [markVector, e, List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

omit [NeZero n] in
private theorem exponents (a : Fin n → ℕ) (hn : 2 ≤ n) (ha : ∀ i, a i ≤ 2)
    (hs : ∑ i, a i = 3) :
    4 ≤ ∑ i, degree (a i) ∧ (∑ i, cost (a i)) + ((∑ i, degree (a i)) - 4) = n+2 := by
  have h : (∑ i, cost (a i)) + (∑ i, degree (a i)) = n+6 := by
    rw [← Finset.sum_add_distrib]
    have he (i) : cost (a i) + degree (a i) = 1 + 2 * a i := by
      unfold cost degree; omega
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp
  have hd : 4 ≤ ∑ i, degree (a i) := by
    have he : ∑ i, a i ≤ ∑ i, 2 * min (a i) 1 :=
      Finset.sum_le_sum fun i _ => by have := ha i; omega
    rw [← Finset.mul_sum, hs] at he
    simp only [degree, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  exact ⟨hd, by omega⟩

private theorem raw_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {r : ℝ≥0∞} (hr : (⨆ x, (JE L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
        (twoPoint L β ⋆ᵣ₊ twoPoint L β))) x) ≤ r)
    (hn : 2 ≤ n) (a : Fin n → ℕ) (ha : ∀ i, a i ≤ 2) (hs : ∑ i, a i = 3) :
    cycleSum L β n a ≤ 3 ^ n * susceptibility L β ^ (n+2) * r := by
  obtain ⟨hk, he⟩ := exponents a hn ha hs
  rw [chain_closes hb]
  cases n with
  | zero => omega
  | succ m =>
    refine (chain_bound hL hb a ha (JE L)).trans ?_
    refine (mul_le_mul_right ((height_final L β hk).trans (mul_le_mul_right hr _)) _).trans_eq ?_
    rw [← he, pow_add (susceptibility L β)]
    ac_rfl

private theorem normalize {G X V Λ j c C : ℝ} (hj : 0 < j) (hc : 0 < c) (hC : 0 < C)
    (hX : 0 < X) (hG : 1 / 2 ≤ G) (hV : 1 / 2 ≤ V / X ^ 2) (hΛ : c * j ≤ Λ)
    {q k : ℕ} (hq : q ≤ k) :
    3 ^ q * X ^ (q+2) * (C * j * X) ≤
      (2 * 6 ^ k * C / c) * (X * (G * X) ^ q * Λ * V) := by
  have hg : 0 < G := lt_of_lt_of_le (by norm_num) hG
  have hl : 0 < Λ := (mul_pos hc hj).trans_le hΛ
  have hv := (le_div_iff₀ (sq_pos_of_pos hX)).mp hV
  have hp : 3 ^ q ≤ 6 ^ k * G ^ q := by
    refine le_trans (b := (6 * G) ^ q) (by gcongr; linarith) ?_
    rw [mul_pow]
    gcongr
    norm_num
  calc
    _ ≤ (6 ^ k * G ^ q) * X ^ (q+2) * (C * j * X) := by gcongr
    _ = (2 * 6 ^ k * C / c) * (X * (G * X) ^ q * (c * j) * (1/2 * X^2)) := by
      rw [mul_pow, pow_add]
      field_simp
    _ ≤ _ := by gcongr

private theorem result (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hg : 1/2 ≤ flowG L β) (hv : 1/2 ≤ flowV L β) (hl : c * entryJ L ≤ flowLambda L β)
    (hr : (⨆ x, (JE L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
        (twoPoint L β ⋆ᵣ₊ twoPoint L β))) x) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β))
    {k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) (m : Fin 3 → Fin n) (hm : 2 ≤ (Finset.univ.image m).card) :
    cycleSum L β n (markVector (List.ofFn m)) < ⊤ ∧
      |normalizedCycleSum L β n (markVector (List.ofFn m))| ≤ 2 * 6 ^ k * C / c := by
  have hs : ∑ i, markVector (List.ofFn m) i = 3 := by rw [sum_markVector, List.length_ofFn]
  have h := raw_bound hL hb hr hn _ (marks_le_two m hm) hs
  have ht := (susceptibility_lt_top hb).ne
  have hj := entryJ_pos hL
  have hx := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hv' : 0 < zetaReal L β := lt_of_lt_of_le (by positivity : 0 < 1/2 * chiReal L β ^ 2)
    ((le_div_iff₀ (sq_pos_of_pos hx)).mp hv)
  have hg' : 0 < flowG L β := lt_of_lt_of_le (by norm_num) hg
  have hl' := (mul_pos hc hj).trans_le hl
  have hu : 0 < cycleUnitU L β n * zetaReal L β := by unfold cycleUnitU; positivity
  refine ⟨h.trans_lt (by finiteness), ?_⟩
  rw [normalizedCycleSum, hs, show ((3 : ℕ) : ℤ) - 2 = 1 by decide, zpow_one,
    abs_div, abs_of_pos hu, abs_of_nonneg ENNReal.toReal_nonneg, div_le_iff₀ hu]
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ← chiReal_coe, ENNReal.toReal_ofReal (by positivity)] at h'
  norm_num only [ENNReal.toReal_ofNat] at h'
  exact h'.trans (normalize hj hc hC hx hg hv hl hk)

end Auxiliary898

set_option linter.unusedVariables false in
theorem entry_analytic_initial_polynomial_bounds_and_time_margins_c6_3_2_of_inputs
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ (rankMax : ℕ) (Klook f₁ f₂ : ℝ), 0 ≤ Klook → 0 ≤ f₁ → f₁ < f₂ → f₂ ≤ 1 →
    ∃ A > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - Cb * entryR L
      let fractionGap := f₂ * entryS0 L - f₁ * entryS0 L
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L / 32 →
      let bound := entryJ L ^ (-A)
      (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
        ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
          cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) := by
  obtain ⟨Cb, C, c, hCb, hC, hc, L₀, hL₀, coarse, near, -⟩ := h_entry_coarse_early_regime
  obtain ⟨N, hN, closeness⟩ := near (1/2) (by norm_num)
  refine ⟨Cb, c, hCb, hc, ?_⟩
  intro rankMax Klook f₁ f₂ _ _ _ _
  let B := 2 * (6 : ℝ) ^ rankMax * C / c
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (tendsto_log_rangeCount.eventually_ge_atTop (max (32 * Cb) B))
  refine ⟨1, zero_lt_one, max N M, by omega, ?_⟩
  intro L hL H gap fractionGap β hb ht bound q _ hq hq' m hm
  have h₁ : 1 ≤ L := by omega
  obtain ⟨hR, hB⟩ := max_le_iff.mp (hM L (by omega))
  have low : Cb * entryR L ≤ flowTime L β := by
    have hR' : 32 * Cb ≤ entryR L := by rw [entryR_eq]; linarith only [hR]
    rw [ht, entryS0]
    nlinarith only [mul_le_mul_of_nonneg_right hR' (zero_le_one.trans (one_le_entryR h₁))]
  have high : flowTime L β ≤ entryS0 L := by
    rw [ht, entryS0]
    linarith only [sq_nonneg (entryR L)]
  -- The fourth convolution and the lower bound for lambda are at this same time.
  obtain ⟨-, -, -, -, -, -, -, hl, -, -, -, -, -, hr⟩ :=
    (coarse L (by omega)).2.2.2 β hb low high
  have hclose := closeness L (by omega) β hb low high
  have hg : 1/2 ≤ flowG L β := by
    linarith only [hclose, neg_le_abs (flowG L β - 1), abs_nonneg (flowV L β - 1),
      abs_nonneg (flowS L β / entryQJ L - 1)]
  have hv : 1/2 ≤ flowV L β := by
    linarith only [hclose, abs_nonneg (flowG L β - 1), neg_le_abs (flowV L β - 1),
      abs_nonneg (flowS L β / entryQJ L - 1)]
  obtain ⟨hf, hn⟩ := Auxiliary898.result h₁ hb hc hC hg hv hl hr hq hq' m hm
  refine ⟨hf, hn.trans ?_⟩
  dsimp only [bound]
  rw [Real.rpow_neg (entryJ_pos h₁).le, Real.rpow_one, entryJ, inv_inv]
  exact hB.trans (Real.log_le_self (Nat.cast_nonneg _))

end Z6
