module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Combinatorics.PivotalOrder
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Bridge.Sharpness

/-!
# Switching genuine open paths

Resolve endpoint marks, then switch each chain of contacts, retaining the volume of the cluster
obtained by opening the contacts.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary159

open Auxiliary107 TreeWitnesses

variable {n L : ℕ} {β : ℝ≥0}

private abbrev Labels (n : ℕ) := (Fin n → Site) × (Fin n → Site)
private abbrev Tuple (n : ℕ) := Fin (n + 1) → Finset Site
private abbrev Pos (n : ℕ) := Option (Fin (n + 1))

private def marks (j : Pos n) : Fin (n + 1) → ℕ :=
  j.elim (markVector [0, Fin.last n]) (fun i => markVector [0, Fin.last n, i])

private noncomputable def raw (L : ℕ) (β : ℝ≥0) (j : Pos n) : ℝ≥0∞ :=
  exposureSum L β (ContactGraph.path n false) ⟨0, Nat.zero_lt_succ n⟩
    (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) (marks j) (fun _ _ _ _ => 1)

private noncomputable def rate (L : ℕ) (p : Labels n) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (interaction L (p.2 i - p.1 i))

private def valid (ω : Config) (A : Tuple n) : Prop :=
  ((∀ i, (A i : Set Site) ∈ clusters ω) ∧ Function.Injective A) ∧ (0 : Site) ∈ A 0

private def fits (A : Tuple n) (p : Labels n) : Prop :=
  ∀ i : Fin n, p.1 i ∈ A i.castSucc ∧ p.2 i ∈ A i.succ

private noncomputable def extra (j : Pos n) (A : Tuple n) : ℝ≥0∞ :=
  j.elim 1 fun i => (A i).card

-- Count vertex assignments for each fixed tuple, including repeated marks.
private theorem label_count (a : Fin (n + 1) → ℕ) (A : Tuple n) :
    (∑' v : (i : Fin (n + 1)) → Fin (a i) → Site,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) =
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i := by
  let V := Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (a i) => A i
  have hm (v : (i : Fin (n + 1)) → Fin (a i) → Site) :
      v ∈ V ↔ ∀ i s, v i s ∈ A i := by simp only [V, Fintype.mem_piFinset]
  have hw (v : (i : Fin (n + 1)) → Fin (a i) → Site) :
      (∏ i, ∏ t, if v i t ∈ A i then (1 : ℝ≥0∞) else 0) = if v ∈ V then 1 else 0 := by
    by_cases h : v ∈ V
    · simp [(hm v).mp h, h]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp (mt (hm v).mpr h)
      obtain ⟨t, ht⟩ := not_forall.mp hi
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht))
  simp_rw [hw]
  rw [tsum_eq_sum (s := V) (fun v hv => ite_eq_right hv)]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun v hv => ite_eq_left hv)]
  simp [V]

private theorem mark_count (j : Pos n) (A : Tuple n) :
    (∏ i, ((A i).card : ℝ≥0∞) ^ marks j i) =
      (A 0).card * ((A (Fin.last n)).card * extra j A) := by
  have aux (l : List (Fin (n + 1))) :
      (∏ i, ((A i).card : ℝ≥0∞) ^ markVector l i) =
        (l.map fun i => ((A i).card : ℝ≥0∞)).prod := by
    rw [Finset.prod_list_map_count]
    exact (Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
      rw [markVector, List.count_eq_zero.mpr (by simpa using hi), pow_zero])).symm
  cases j <;> simp [marks, extra, aux]

private theorem labelled (L : ℕ) (ω : Config) (j : Pos n) (A : Tuple n)
    (h : valid ω A) :
    labelledWeight L (ContactGraph.path n false) (marks j) (fun _ _ _ _ => 1)
        (fun _ => ω) A / ((A 0).card : ℝ≥0∞) =
      ∑' p : Labels n, ∑' v : Site,
        if fits A p ∧ v ∈ A (Fin.last n) then rate L p * extra j A else 0 := by
  have h0 : ((A 0).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨_, h.2⟩).ne'
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Site) (fun _ => Site)
  unfold labelledWeight
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← e.tsum_eq]
  refine tsum_congr fun ℓ => ?_
  simp only [mul_one, ENNReal.tsum_mul_left]
  erw [label_count (marks j) A, mark_count]
  have hc : (∏ i : Fin n, if (ℓ i).1 ∈ A i.castSucc ∧ (ℓ i).2 ∈ A i.succ
      then ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1)) else 0) =
        if fits A (e ℓ) then rate L (e ℓ) else 0 := by
    rw [Fintype.prod_ite_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  change (∏ i : Fin n, if (ℓ i).1 ∈ A i.castSucc ∧ (ℓ i).2 ∈ A i.succ
      then ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1)) else 0) *
    ((A 0).card * ((A (Fin.last n)).card * extra j A)) * ((A 0).card : ℝ≥0∞)⁻¹ = _
  rw [hc]
  by_cases hf : fits A (e ℓ)
  · simp only [hf, ite_true, true_and]
    rw [tsum_eq_sum (s := A (Fin.last n)) (fun v hv => ite_eq_right hv),
      Finset.sum_congr rfl (g := fun _ => rate L (e ℓ) * extra j A) (fun v hv => ite_eq_left hv),
      Finset.sum_const, nsmul_eq_mul]
    calc
      _ = ((A 0).card : ℝ≥0∞) * ((A 0).card : ℝ≥0∞)⁻¹ *
          ((A (Fin.last n)).card * (rate L (e ℓ) * extra j A)) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul]
  · simp [hf]

private abbrev closed (p : Labels n) (v : Site) := chainEvent ∅ 0 v p.1 p.2
private abbrev opened (p : Labels n) (v : Site) := openChainEvent ∅ 0 v p.1 p.2
private abbrev piece (p : Labels n) (ω : Config) (i : Fin (n + 1)) :=
  cluster ω (chainRoot 0 p.2 i)
private noncomputable def weight (j : Pos n) (p : Labels n) (ω : Config) : ℝ≥0∞ :=
  j.elim 1 fun i => (piece p ω i).encard

private theorem empty_close (ω : Config) : closeAt ∅ ω = ω := by
  funext e
  simp [closeAt]

private theorem empty_off (ω : Config) (x : Site) : clusterOff ∅ ω x = cluster ω x := by
  ext z
  simp [clusterOff, empty_close]

private theorem closed_iff (p : Labels n) (v : Site) (ω : Config) :
    ω ∈ closed p v ↔ (∀ i, chainTarget p.1 v i ∈ piece p ω i) ∧
      Function.Injective (piece p ω) := by
  simp only [closed, chainEvent, Set.mem_ofPred_eq, empty_off]
  exact and_congr_right fun _ =>
    ⟨fun h i k he => by_contra fun hne => h i k hne he, fun h _ _ hne => h.ne hne⟩

-- The contact labels force every cluster through its incoming endpoint.
private theorem tuple_iff (ω : Config) (p : Labels n) (v : Site) (A : Tuple n) :
    valid ω A ∧ fits A p ∧ v ∈ A (Fin.last n) ↔
      ω ∈ closed p v ∧ ∀ i, (A i : Set Site) = piece p ω i := by
  constructor
  · rintro ⟨⟨⟨hA, hinj⟩, h0⟩, hf, hv⟩
    have he (i) : (A i : Set Site) = piece p ω i := by
      have hm : chainRoot 0 p.2 i ∈ (A i : Set Site) := by
        cases i using Fin.cases with
        | zero => exact h0
        | succ k => exact (hf k).2
      obtain ⟨x, hx⟩ := hA i
      rw [← hx] at hm ⊢
      exact (cluster_eq_of_mem hm).symm
    refine ⟨(closed_iff _ _ _).mpr ⟨fun i => ?_, fun i k h => ?_⟩, he⟩
    · rw [← he]
      cases i using Fin.lastCases with
      | last => simpa using hv
      | cast k => simpa using (hf k).1
    · exact hinj (Finset.coe_injective ((he i).trans (h.trans (he k).symm)))
  · rintro ⟨hc, he⟩
    obtain ⟨hm, hi⟩ := (closed_iff _ _ _).mp hc
    have hr (i) : chainRoot 0 p.2 i ∈ A i := by
      rw [← Finset.mem_coe, he]
      exact mem_cluster_self _ _
    have ht (i) : chainTarget p.1 v i ∈ A i := by
      rw [← Finset.mem_coe, he]
      exact hm i
    refine ⟨⟨⟨fun i => ⟨_, (he i).symm⟩, fun i k h => hi ?_⟩, hr 0⟩,
      fun i => ⟨?_, hr i.succ⟩, ?_⟩
    · rw [← he, ← he, h]
    · simpa using ht i.castSucc
    · simpa using ht (Fin.last n)

private theorem collapse (ω : Config) (hω : ∀ x, (cluster ω x).Finite)
    (L : ℕ) (j : Pos n) (p : Labels n) (v : Site) :
    (∑' A : Tuple n, if valid ω A ∧ fits A p ∧ v ∈ A (Fin.last n) then
        rate L p * extra j A else 0) =
      rate L p * (closed p v).indicator (weight j p) ω := by
  let B : Tuple n := fun i => (hω (chainRoot 0 p.2 i)).toFinset
  have he (i) : (B i : Set Site) = piece p ω i := Set.Finite.coe_toFinset _
  rw [tsum_eq_single B]
  · have hw : extra j B = weight j p ω := by
      cases j with
      | none => rfl
      | some i =>
        change ((B i).card : ℝ≥0∞) = ((piece p ω i).encard : ℝ≥0∞)
        rw [← he, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    simp only [tuple_iff, he, implies_true, and_true, hw, indicator_apply, mul_ite, mul_zero]
  · intro A hA
    exact ite_eq_right fun h => hA (funext fun i => Finset.coe_injective
      (((tuple_iff _ _ _ _).mp h).2 i |>.trans (he i).symm))

private noncomputable def paths (L : ℕ) (n : ℕ) (w : Labels n → Config → ℝ≥0∞)
    (ω : Config) : ℝ≥0∞ :=
  ∑' p : Labels n, ∑' v : Site, rate L p * (closed p v).indicator (w p) ω

private theorem resolve (L : ℕ) (j : Pos n) (ω : Config) (hω : ∀ x, (cluster ω x).Finite) :
    (∑' A : Tuple n, if valid ω A then
      labelledWeight L (ContactGraph.path n false) (marks j) (fun _ _ _ _ => 1)
        (fun _ => ω) A / ((A 0).card : ℝ≥0∞) else 0) = paths L n (weight j) ω := by
  calc
    _ = ∑' A : Tuple n, ∑' p : Labels n, ∑' v : Site,
        if valid ω A ∧ fits A p ∧ v ∈ A (Fin.last n) then rate L p * extra j A else 0 := by
      refine tsum_congr fun A => ?_
      by_cases h : valid ω A
      · simp only [h, ite_true, true_and, labelled L ω j A h]
      · simp [h]
    _ = _ := by
      rw [tsum_comm]
      refine tsum_congr fun p => ?_
      rw [tsum_comm]
      exact tsum_congr fun v => collapse ω hω L j p v

private noncomputable abbrev joinPieces (p : Labels n) := setBonds (contacts p.1 p.2) true

private theorem measurable_join (p : Labels n) : Measurable (joinPieces p) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ contacts p.1 p.2
  · simp only [joinPieces, setBonds, h, ite_true]
    exact measurable_const
  · simpa only [joinPieces, setBonds, h, ite_false] using
      (measurable_pi_apply (X := fun _ : Bond => Bool) e)

private theorem measurable_closed (p : Labels n) (v : Site) : MeasurableSet (closed p v) := by
  have he : closed p v = {ω : Config | ∀ e ∈ contacts p.1 p.2, ω e = false} ∩
      joinPieces p ⁻¹' opened p v := Set.ext fun _ => closedChain_iff
  rw [he]
  refine MeasurableSet.inter ?_ ((measurable_openChainEvent _ _ _ _ _).preimage (measurable_join p))
  convert Finset.measurableSet_biInter (contacts p.1 p.2) (fun e _ =>
    (measurable_pi_apply e) (measurableSet_singleton false)) using 1
  ext ω
  simp

private theorem measurable_weight (j : Pos n) (p : Labels n) : Measurable (weight j p) := by
  cases j with
  | none => exact measurable_const
  | some i => exact Auxiliary2965.measurable_size (chainRoot 0 p.2 i)

private theorem measurable_paths (L : ℕ) {w : Labels n → Config → ℝ≥0∞}
    (hw : ∀ p, Measurable (w p)) : Measurable (paths L n w) := by
  exact Measurable.tsum fun p => Measurable.tsum fun v =>
    measurable_const.mul ((hw p).indicator (measurable_closed p v))

private theorem raw_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : Pos n) :
    raw L β j = ∫⁻ ω, paths L n (weight j) ω ∂percolationMeasure L β := by
  have hp := measurePreserving_eval (fun _ : Pos n => percolationMeasure L β) none
  rw [← hp.lintegral_comp (measurable_paths L (measurable_weight j))]
  apply lintegral_congr_ae
  filter_upwards [hp.quasiMeasurePreserving.ae (Auxiliary2965.ae_finite_clusters hβ)] with ω hω
  apply Eq.trans _ (resolve L j (ω none) hω)
  apply tsum_congr
  intro A
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

-- In the opened configuration the pieces exhaust the root cluster.
private theorem partition (p : Labels n) (v : Site) (ω : Config) (hc : ω ∈ closed p v) :
    cluster (joinPieces p ω) 0 = ⋃ i, piece p ω i := by
  have hm := ((closed_iff _ _ _).mp hc).1
  have hx (i : Fin n) : p.1 i ∈ piece p ω i.castSucc := by simpa using hm i.castSucc
  have hy (i : Fin n) : p.2 i ∈ piece p ω i.succ := mem_cluster_self _ _
  have hn := (chainEvent_contacts hc).2
  have hle : ω ≤ joinPieces p ω := by
    intro e
    simp only [joinPieces, setBonds]
    split <;> simp
  ext z
  constructor
  · intro hz
    induction hz with
    | refl => exact mem_iUnion.mpr ⟨0, mem_cluster_self _ _⟩
    | @tail a b _ hab ih =>
      obtain ⟨hne, ho⟩ := hab
      let e : Bond := ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩
      by_cases he : e ∈ contacts p.1 p.2
      · obtain ⟨i, hi⟩ := mem_contacts.mp he
        have h : s(a,b) = s(p.1 i, p.2 i) := by
          change e.val = _
          rw [← hi, contact_val (hn i)]
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact mem_iUnion.mpr ⟨i.succ, hy i⟩
        · exact mem_iUnion.mpr ⟨i.castSucc, hx i⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ih
        have hopen : ω e = true := by
          change joinPieces p ω e = true at ho
          simpa [joinPieces, setBonds, he] using ho
        exact mem_iUnion.mpr ⟨i, Relation.ReflTransGen.tail hi ⟨hne, hopen⟩⟩
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hr : chainRoot 0 p.2 i ∈ cluster (joinPieces p ω) 0 := by
      clear hi
      induction i using Fin.induction with
      | zero => exact mem_cluster_self _ _
      | succ k ih =>
        have ha : p.1 k ∈ cluster (joinPieces p ω) 0 := by
          rw [← cluster_eq_of_mem ih]
          exact cluster_mono hle _ (hx k)
        refine Relation.ReflTransGen.tail ha ⟨hn k, ?_⟩
        have he : (⟨s(p.1 k, p.2 k), Sym2.mk_isDiag_iff.not.mpr (hn k)⟩ : Bond) ∈
            contacts p.1 p.2 := mem_contacts.mpr ⟨k, Subtype.ext (contact_val (hn k))⟩
        exact ite_eq_left he
    rw [← cluster_eq_of_mem hr]
    exact cluster_mono hle _ hi

private noncomputable abbrev vol (ω : Config) : ℝ≥0∞ := (cluster ω 0).encard

private theorem add_pieces (p : Labels n) (v : Site) (ω : Config) (hc : ω ∈ closed p v) :
    (∑' i, weight (some i) p ω) = vol (joinPieces p ω) := by
  have hd : Pairwise (Function.onFun Disjoint (piece p ω)) := by
    intro i k hik
    exact Set.disjoint_left.mpr fun _ hi hk => hik (((closed_iff _ _ _).mp hc).2
      ((cluster_eq_of_mem hi).symm.trans (cluster_eq_of_mem hk)))
  rw [tsum_fintype, vol, partition p v ω hc, Set.encard_iUnion_of_finite hd,
    finsum_eq_sum_of_fintype]
  exact (map_sum ENat.toENNRealRingHom (fun i => (piece p ω i).encard) Finset.univ).symm

private theorem raw_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    (∑ i : Fin (n + 1), raw L β (some i)) =
      ∫⁻ ω, paths L n (fun p => vol ∘ joinPieces p) ω ∂percolationMeasure L β := by
  simp_rw [raw_eq hβ]
  rw [← tsum_fintype (L := .unconditional _), ← lintegral_tsum (fun i =>
    (measurable_paths L (measurable_weight (some i))).aemeasurable)]
  refine lintegral_congr fun ω => ?_
  unfold paths
  rw [tsum_comm]
  refine tsum_congr fun p => ?_
  rw [tsum_comm]
  refine tsum_congr fun v => ?_
  by_cases h : ω ∈ closed p v
  · simp only [indicator_of_mem h, ENNReal.tsum_mul_left, add_pieces p v ω h, Function.comp_apply]
  · simp [h]

private noncomputable def coeff (L : ℕ) (β : ℝ≥0) :=
  entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)

private noncomputable abbrev counts (n : ℕ) (ω : Config) :=
  ∑' x : cluster ω 0, (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)

private theorem count_open (n : ℕ) (ω : Config) (f : Config → ℝ≥0∞) :
    (∑' p : Labels n, ∑' v : Site, (opened p v).indicator f ω) = f ω * counts n ω := by
  rw [tsum_comm, counts, tsum_subtype (cluster ω 0)
    (fun x : Site => (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  have h := chain_count ∅ 0 v n ω (fun _ p _ _ he => Auxiliary21.mem_edges p he)
  simp only [empty_off, empty_close] at h
  rw [indicator_apply, ← h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases hp : ω ∈ opened p v <;> simp [hp]

-- The finite-set switching formula used below is the second identity of the first
-- conjunct of the supplied switching lemma.
private def Switch (L : ℕ) (β : ℝ≥0) : Prop :=
  ∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = entryJ L) →
    ∀ G : Config → ℝ≥0∞, Measurable G →
      ENNReal.ofReal (entryJ L ^ R.card) *
          (∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (setBonds R true ω) else 0)
              ∂percolationMeasure L β) =
        ENNReal.ofReal (coeff L β ^ R.card) *
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β

-- Positive-rate chains use switching. A zero-rate contact has null open event.
private theorem switch_one (hs : Switch L β) (p : Labels n) (v : Site)
    (f : Config → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, rate L p * (closed p v).indicator (f ∘ joinPieces p) ω ∂percolationMeasure L β) =
      ENNReal.ofReal (coeff L β ^ n) *
        ∫⁻ ω, (opened p v).indicator f ω ∂percolationMeasure L β := by
  let R := contacts p.1 p.2
  have hm : Measurable ((opened p v).indicator f) :=
    hf.indicator (measurable_openChainEvent _ _ _ _ _)
  by_cases hc : (closed p v).Nonempty
  · obtain ⟨η, hη⟩ := hc
    obtain ⟨hcard, hn⟩ := chainEvent_contacts hη
    have hr (i : Fin n) : bondRate L (contact (p.1 i) (p.2 i)) =
        interaction L (p.2 i - p.1 i) := by
      rw [bondRate_eq, contact_val (hn i)]
      rfl
    by_cases h : ∀ e ∈ R, bondRate L e = entryJ L
    · have he : rate L p = ENNReal.ofReal (entryJ L ^ n) := by
        have hrate (i : Fin n) : interaction L (p.2 i - p.1 i) = entryJ L :=
          (hr i).symm.trans (h _ (mem_contacts.mpr ⟨i, rfl⟩))
        simp [rate, hrate, ENNReal.ofReal_pow (Auxiliary218.entryJ_nonneg' L)]
      rw [lintegral_const_mul _ ((hf.comp (measurable_join p)).indicator (measurable_closed p v)), he]
      have hs' := hs R h _ hm
      rw [show R.card = n from hcard] at hs'
      refine Eq.trans ?_ (hs'.trans ?_)
      · apply congrArg (_ * ·)
        refine lintegral_congr fun ω => ?_
        simp only [indicator_apply, closed, closedChain_iff, opened, Function.comp_apply, joinPieces,
          R, ite_and]
      · apply congrArg (_ * ·)
        refine lintegral_congr fun ω => ?_
        split <;> rename_i ho
        · rfl
        · exact (indicator_of_notMem (fun hw : ω ∈ opened p v => ho hw.1) f).symm
    · obtain ⟨e, he, hne⟩ := not_forall₂.mp h
      have hz := (Auxiliary218.bondRate_cases L e).resolve_right hne
      have hzero : rate L p = 0 := by
        obtain ⟨i, rfl⟩ := mem_contacts.mp he
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [← hr, hz, ENNReal.ofReal_zero]
      have hnull : percolationMeasure L β {ω | ω e = true} = 0 := by
        rw [Auxiliary218.percolation_eval_true, hz]
        simp
      have hvan : (opened p v).indicator f =ᵐ[percolationMeasure L β] 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hw
        exact indicator_of_notMem (fun hω : ω ∈ opened p v => hw (hω.1 e he)) f
      rw [lintegral_congr_ae hvan]
      simp [hzero]
  · have ho : ¬ (opened p v).Nonempty := fun ⟨_, h⟩ => hc ⟨_, h.2⟩
    simp [Set.not_nonempty_iff_eq_empty.mp hc, Set.not_nonempty_iff_eq_empty.mp ho]

private theorem switch_paths (hs : Switch L β) (n : ℕ) (f : Config → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, paths L n (fun p => f ∘ joinPieces p) ω ∂percolationMeasure L β) =
      ENNReal.ofReal (coeff L β ^ n) * ∫⁻ ω, f ω * counts n ω ∂percolationMeasure L β := by
  have hc (p : Labels n) (v : Site) :
      Measurable (fun ω => rate L p * (closed p v).indicator (f ∘ joinPieces p) ω) :=
    measurable_const.mul ((hf.comp (measurable_join p)).indicator (measurable_closed p v))
  have ho (p : Labels n) (v : Site) : Measurable ((opened p v).indicator f) :=
    hf.indicator (measurable_openChainEvent _ _ _ _ _)
  simp_rw [paths, ← count_open n _ f]
  rw [lintegral_tsum (fun p => (Measurable.tsum (hc p)).aemeasurable),
    lintegral_tsum (fun p => (Measurable.tsum (ho p)).aemeasurable),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [lintegral_tsum (fun v => (hc p v).aemeasurable),
    lintegral_tsum (fun v => (ho p v).aemeasurable), ← ENNReal.tsum_mul_left]
  exact tsum_congr fun v => switch_one hs p v f hf

private theorem pivotal_bound {ω : Config} (hfin : (cluster ω 0).Finite)
    (v : cluster ω 0) : pivotalDist ω 0 v ≤ (cluster ω 0).ncard := by
  obtain ⟨p, hp⟩ := ((SimpleGraph.reachable_iff_reflTransGen
    (G := openGraph ω) 0 v).2 v.2).exists_isPath
  have hed := Set.ncard_le_ncard_of_injOn (s := pivotalBonds ω 0 v)
    (t := (p.edges.toFinset : Set (Sym2 Site))) Subtype.val
    (fun e he => List.mem_toFinset.mpr (Auxiliary21.mem_edges p he)) Subtype.val_injective.injOn
    p.edges.toFinset.finite_toSet
  have hsub : (p.support.toFinset : Set Site) ⊆ cluster ω 0 := by
    intro z hz
    exact (SimpleGraph.reachable_iff_reflTransGen (G := openGraph ω) 0 z).1
      ⟨p.takeUntil z (List.mem_toFinset.mp hz)⟩
  have hlen := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at hlen
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    p.length_edges] at hed
  exact hed.trans ((Nat.le_succ _).trans hlen)

private theorem finite_counts (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    (∫⁻ ω, counts n ω ∂percolationMeasure L β) < ⊤ ∧
    (∫⁻ ω, vol ω * counts n ω ∂percolationMeasure L β) < ⊤ := by
  have h : ∀ᵐ ω ∂percolationMeasure L β, counts n ω ≤ vol ω ^ (n + 1) := by
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    rw [pow_succ', vol, ← ENNReal.tsum_set_one, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun v => ?_
    rw [one_mul, ENNReal.tsum_set_one, ← (hω 0).cast_ncard_eq, ENat.toENNReal_coe]
    exact_mod_cast (Nat.choose_le_pow (pivotalDist ω 0 v) n).trans
      (Nat.pow_le_pow_left (pivotal_bound (hω 0) v) n)
  refine ⟨(lintegral_mono_ae h).trans_lt (lintegral_encard_pow_lt_top hβ _),
    lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_encard_pow_lt_top hβ (n + 2))⟩
  filter_upwards [h] with ω hw
  rw [pow_succ']
  exact mul_le_mul_right hw _

private theorem normalized_counts (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) * counts n ω
      ∂percolationMeasure L β) =
    (∫⁻ ω, vol ω * counts n ω ∂percolationMeasure L β) / ENNReal.ofReal (zetaReal L β) := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hz).ne')]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  rw [normalizedVolume, ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_toReal hω, div_eq_mul_inv]
  exact mul_right_comm _ _ _

private abbrev path (n : ℕ) := ContactGraph.path n false

private theorem mass_base (hs : Switch L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ha : 0 < coeff L β) (n : ℕ) :
    exposureG L β (path n) ⟨0, Nat.zero_lt_succ n⟩ (marks none) (fun _ _ _ _ => 1) =
      (flowG L β * chiReal L β / coeff L β)⁻¹ ^ n *
        (∫⁻ ω, counts n ω ∂percolationMeasure L β).toReal / chiReal L β := by
  have he : raw L β (n := n) none = ENNReal.ofReal (coeff L β ^ n) *
      ∫⁻ ω, counts n ω ∂percolationMeasure L β := by
    rw [raw_eq hβ]
    rw [show weight (n := n) none = fun p => (fun _ => 1) ∘ joinPieces p from rfl]
    simpa only [one_mul] using switch_paths hs n (fun _ => 1) measurable_const
  change (raw L β (n := n) none).toReal / exposureUnit L β (path n) (marks none) = _
  have hu : exposureUnit L β (path n) (marks none) = cycleUnitT L β n := by
    unfold exposureUnit
    erw [sum_markVector [0, Fin.last n]]
    simp [path, ContactGraph.path]
  rw [hu, he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos ha _).le, cycleUnitT,
    inv_div, div_pow]
  ring

private theorem mass_sum (hs : Switch L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ha : 0 < coeff L β) (n : ℕ) :
    (∑ i : Fin (n + 1), exposureG L β (path n) ⟨0, Nat.zero_lt_succ n⟩ (marks (some i))
      (fun _ _ _ _ => 1)) =
      (flowG L β * chiReal L β / coeff L β)⁻¹ ^ n *
        (∫⁻ ω, ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) * counts n ω
          ∂percolationMeasure L β).toReal / chiReal L β := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have he := (raw_sum hβ n).trans (switch_paths hs n vol measurable_encard_cluster)
  have hfinite : (∑ i : Fin (n + 1), raw L β (some i)) ≠ ⊤ := by
    rw [he]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_counts hβ n).2).ne
  have hu (i : Fin (n + 1)) : exposureUnit L β (path n) (marks (some i)) =
      cycleUnitT L β n * zetaReal L β := by
    unfold exposureUnit
    erw [sum_markVector [0, Fin.last n, i]]
    simp [path, ContactGraph.path]
  change (∑ i : Fin (n + 1), (raw L β (some i)).toReal /
    exposureUnit L β (path n) (marks (some i))) = _
  simp_rw [hu]
  rw [← Finset.sum_div, ← ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hfinite), he,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos ha _).le, normalized_counts hβ,
    ENNReal.toReal_div, ENNReal.toReal_ofReal hz.le, cycleUnitT, inv_div, div_pow]
  ring

private theorem positive_beta (hL : 1 ≤ L) (ht : entryS0 L ≤ flowTime L β) : 0 < β := by
  by_contra! h
  have hz : β = 0 := le_antisymm h zero_le
  have htzero : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hentry : 0 < entryS0 L := pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) 2
  exact hentry.not_ge (by simpa only [hz, NNReal.coe_zero, htzero] using ht)

end Auxiliary159

open Auxiliary159

set_option linter.unusedVariables false in
theorem genuine_open_path_switching_counts_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let j : ℝ := entryJ L
      let aβ : ℝ := j / (Real.exp (β * j) - 1)
      (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
        ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β ∧
            ENNReal.ofReal (j ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (aβ ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
      (∀ x : Fin 6 → ℤ,
        ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
          (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
            ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
      ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
          chiReal L β = flowG L β * chiReal L β / aβ)
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
     ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * chiReal L β / aβ
        let binom := fun (ω : Bond → Bool) =>
          ∑' x : cluster ω 0, (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)
        let wbinom := fun (ω : Bond → Bool) =>
          ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) * binom ω
        let μ := percolationMeasure L β
        (∫⁻ ω, binom ω ∂μ) < ⊤ ∧ (∫⁻ ω, wbinom ω ∂μ) < ⊤ ∧
        mass none = nχ⁻¹ ^ n * (∫⁻ ω, binom ω ∂μ).toReal / chiReal L β ∧
        (∑ j : Fin g.n, mass (some j)) =
          nχ⁻¹ ^ n * (∫⁻ ω, wbinom ω ∂μ).toReal / chiReal L β := by
  refine ⟨1, fun L hL _ _ β hβ ht _ => ?_⟩
  have hb := positive_beta hL ht
  have hs : Switch L β := fun R hR G hG =>
    ((h_switching_lemma L hL β hb hβ).1 R hR G hG).2
  have ha : 0 < coeff L β := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hb) (entryJ_pos hL))))
  refine ⟨(finite_counts hβ n).1, ?_, mass_base hs hβ ha n, mass_sum hs hβ ha n⟩
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  rw [normalized_counts hβ n]
  exact ENNReal.div_lt_top (finite_counts hβ n).2.ne (ENNReal.ofReal_pos.mpr hz).ne'

end Z6
