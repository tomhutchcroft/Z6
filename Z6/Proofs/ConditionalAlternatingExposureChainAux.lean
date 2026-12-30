module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4

/-!
# Domination of odd domains in the alternating exposure laws

The odd positions of the exposure laws `I^all`, `I^e` are independent clusters off a set `D A i`
that depends on the even clusters only. Shrinking that set enlarges each odd cluster pointwise;
for a test that is increasing in the odd clusters and their internal configurations, and a root
whose cluster is unchanged, the exposure sum increases.
-/

@[expose] public section

open MeasureTheory Filter Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2410

/-- The law with even full clusters and odd clusters off `D A i`, all in own configurations. -/
def lawD (g : ContactGraph)
    (D : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ)) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop :=
  fun ω A => (∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
    ∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (D A i) (ω (some i))

/-- The effective configurations of `lawD`. -/
noncomputable def etaD (g : ContactGraph)
    (D : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ)) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Bond → Bool :=
  fun ω A i => if g.odd i then closeAt (D A i) (ω (some i)) else ω (some i)

theorem closeAt_anti {U V : Finset (Fin 6 → ℤ)} (h : V ⊆ U) (σ : Bond → Bool) :
    closeAt U σ ≤ closeAt V σ := by
  intro e
  unfold closeAt
  by_cases hU : ∃ a ∈ U, a ∈ e.1
  · simp [hU]
  · have hV : ¬ ∃ a ∈ V, a ∈ e.1 := fun ⟨a, ha, hae⟩ => hU ⟨a, h ha, hae⟩
    simp [hU, hV]

theorem closeAt_le (U : Finset (Fin 6 → ℤ)) (σ : Bond → Bool) : closeAt U σ ≤ σ := by
  have h : closeAt ∅ σ = σ := by funext e; simp [closeAt]
  calc closeAt U σ ≤ closeAt ∅ σ := closeAt_anti (Finset.empty_subset U) σ
    _ = σ := h

/-- The label weight of a contact assignment. -/
noncomputable def wJ (L : ℕ) (g : ContactGraph) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
    ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0

/-- The volume label indicator. -/
noncomputable def wV (g : ContactGraph) (a : Fin g.n → ℕ)
    (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0

/-- The summand of an exposure sum, resolved in the labels. -/
noncomputable def term (L : ℕ) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (H : LabelledTest g a) (ω : Option (Fin g.n) → Bond → Bool)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
    (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) : ℝ≥0∞ :=
  if law ω A ∧ (0 : Fin 6 → ℤ) ∈ A root then
    wJ L g ℓ A * wV g a v A * H (η ω A) A ℓ v * ((A root).card : ℝ≥0∞)⁻¹ else 0

theorem exposureSum_eq_term (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (a : Fin g.n → ℕ)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (H : LabelledTest g a) :
    exposureSum L β g root law η a H =
      ∫⁻ ω, ∑' ℓ, ∑' v, ∑' A, term L g root a law η H ω A ℓ v
        ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β := by
  unfold exposureSum
  refine lintegral_congr fun ω => ?_
  refine (tsum_congr fun A => ?_).trans
    (tsum_comm.trans (tsum_congr fun ℓ => tsum_comm))
  unfold term labelledWeight
  split_ifs with h
  · rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    rw [← ENNReal.tsum_mul_right]
    rfl
  · simp

theorem wJ_mono (L : ℕ) (g : ContactGraph) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
    {A B : Fin g.n → Finset (Fin 6 → ℤ)} (h : ∀ i, A i ⊆ B i) : wJ L g ℓ A ≤ wJ L g ℓ B := by
  unfold wJ
  refine Finset.prod_le_prod fun e _ => ?_
  by_cases hA : (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2
  · rw [ite_eq_left hA, ite_eq_left ⟨h _ hA.1, h _ hA.2⟩]
  · rw [ite_eq_right hA]
    exact zero_le

theorem wV_mono (g : ContactGraph) (a : Fin g.n → ℕ) (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    {A B : Fin g.n → Finset (Fin 6 → ℤ)} (h : ∀ i, A i ⊆ B i) : wV g a v A ≤ wV g a v B := by
  unfold wV
  refine Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun s _ => ?_
  by_cases hA : v i s ∈ A i
  · rw [ite_eq_left hA, ite_eq_left (h i hA)]
  · rw [ite_eq_right hA]
    exact zero_le

/-- The contact chosen at an incident position. -/
noncomputable def pt {g : ContactGraph} (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) (i : Fin g.n)
    (h : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) : Fin 6 → ℤ :=
  if (g.ends (Classical.choose h)).1 = i then (ℓ (Classical.choose h)).1
  else (ℓ (Classical.choose h)).2

theorem pt_mem (L : ℕ) {g : ContactGraph} (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (i : Fin g.n)
    (h : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) (hJ : wJ L g ℓ A ≠ 0) : pt ℓ i h ∈ A i := by
  set e := Classical.choose h with he
  have hs : (g.ends e).1 = i ∨ (g.ends e).2 = i := Classical.choose_spec h
  have hc : (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 := by
    by_contra hn
    apply hJ
    unfold wJ
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right hn)
  unfold pt
  rw [← he]
  by_cases h1 : (g.ends e).1 = i
  · rw [ite_eq_left h1]
    exact h1 ▸ hc.1
  · rw [ite_eq_right h1]
    have h2 : (g.ends e).2 = i := hs.resolve_left h1
    exact h2 ▸ hc.2

section Dom

variable {g : ContactGraph}
  (D D' : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ))
  (hinc : ∀ i, g.odd i = true → ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i)
  (ω : Option (Fin g.n) → Bond → Bool) (hω : ∀ j x, (cluster (ω j) x).Finite)
  (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))

/-- The enlarged tuple: each odd cluster is replaced by the cluster of its label off `D'`. -/
noncomputable def kap (A : Fin g.n → Finset (Fin 6 → ℤ)) : Fin g.n → Finset (Fin 6 → ℤ) :=
  fun i => if h : g.odd i = true then
    ((hω (some i) (pt ℓ i (hinc i h))).subset
      (cluster_mono (closeAt_le (D' A i) (ω (some i))) _)).toFinset
  else A i

theorem kap_even (A : Fin g.n → Finset (Fin 6 → ℤ)) (i : Fin g.n) (h : g.odd i = false) :
    kap D' hinc ω hω ℓ A i = A i := by
  unfold kap
  rw [dite_eq_right (by simp [h])]

theorem kap_odd (A : Fin g.n → Finset (Fin 6 → ℤ)) (i : Fin g.n) (h : g.odd i = true) :
    (kap D' hinc ω hω ℓ A i : Set (Fin 6 → ℤ)) =
      cluster (closeAt (D' A i) (ω (some i))) (pt ℓ i (hinc i h)) := by
  unfold kap
  rw [dite_eq_left h, Set.Finite.coe_toFinset]

theorem support_facts (L : ℕ) (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    (hT : term L g root a (lawD g D) (etaD g D) H ω A ℓ v ≠ 0) :
    lawD g D ω A ∧ (0 : Fin 6 → ℤ) ∈ A root ∧
      ∀ i (h : g.odd i = true), (A i : Set (Fin 6 → ℤ)) =
        cluster (closeAt (D A i) (ω (some i))) (pt ℓ i (hinc i h)) ∧
        pt ℓ i (hinc i h) ∉ D A i := by
  unfold term at hT
  by_cases hc : lawD g D ω A ∧ (0 : Fin 6 → ℤ) ∈ A root
  · rw [ite_eq_left hc] at hT
    have hJ : wJ L g ℓ A ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hT))
    refine ⟨hc.1, hc.2, fun i h => ?_⟩
    have hp := pt_mem L ℓ A i (hinc i h) hJ
    obtain ⟨x, hx, hAx⟩ := hc.1.2 i h
    have hp' : pt ℓ i (hinc i h) ∈ cluster (closeAt (D A i) (ω (some i))) x := by
      rw [← hAx]; exact hp
    refine ⟨hAx.trans (cluster_eq_of_mem hp').symm, fun hpD => ?_⟩
    exact Set.disjoint_left.mp (Auxiliary57.cluster_closeAt_disjoint_seed (D A i) (ω (some i)) hx) hp' hpD
  · rw [ite_eq_right hc] at hT
    exact absurd rfl hT

variable (hDD : ∀ A i, D' A i ⊆ D A i)
  (hDe : ∀ A B, (∀ i, g.odd i = false → A i = B i) → D A = D B)
  (hDe' : ∀ A B, (∀ i, g.odd i = false → A i = B i) → D' A = D' B)

include hDe' in
theorem D'_kap (A : Fin g.n → Finset (Fin 6 → ℤ)) : D' (kap D' hinc ω hω ℓ A) = D' A :=
  hDe' _ _ fun i h => kap_even D' hinc ω hω ℓ A i h

include hDD in
theorem sub_kap (L : ℕ) (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    (hT : term L g root a (lawD g D) (etaD g D) H ω A ℓ v ≠ 0) (i : Fin g.n) :
    A i ⊆ kap D' hinc ω hω ℓ A i := by
  by_cases h : g.odd i = true
  · have hf := (support_facts D hinc ω ℓ L root a H A v hT).2.2 i h
    intro x hx
    have hx' : x ∈ (A i : Set (Fin 6 → ℤ)) := hx
    rw [hf.1] at hx'
    have : x ∈ (kap D' hinc ω hω ℓ A i : Set (Fin 6 → ℤ)) := by
      rw [kap_odd D' hinc ω hω ℓ A i h]
      exact cluster_mono (closeAt_anti (hDD A i) _) _ hx'
    exact this
  · rw [kap_even D' hinc ω hω ℓ A i (by simpa using h)]

include hDD hDe' in
theorem term_le_kap (L : ℕ) (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (hroot : g.odd root = false ∨ ∀ A, D' A root = D A root)
    (hH : ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) → H η A ℓ v ≤ H η' A' ℓ v)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    (hT : term L g root a (lawD g D) (etaD g D) H ω A ℓ v ≠ 0) :
    term L g root a (lawD g D) (etaD g D) H ω A ℓ v ≤
      term L g root a (lawD g D') (etaD g D') H ω (kap D' hinc ω hω ℓ A) ℓ v := by
  obtain ⟨hlaw, h0, hodd⟩ := support_facts D hinc ω ℓ L root a H A v hT
  have hsub := sub_kap D D' hinc ω hω ℓ hDD L root a H A v hT
  have hK := D'_kap D' hinc ω hω ℓ hDe' A
  have hlaw' : lawD g D' ω (kap D' hinc ω hω ℓ A) := by
    refine ⟨fun i h => ?_, fun i h => ?_⟩
    · rw [kap_even D' hinc ω hω ℓ A i h]; exact hlaw.1 i h
    · refine ⟨pt ℓ i (hinc i h), ?_, ?_⟩
      · rw [hK]; exact fun hp => (hodd i h).2 (hDD A i hp)
      · rw [kap_odd D' hinc ω hω ℓ A i h, hK]
  have hroot' : kap D' hinc ω hω ℓ A root = A root := by
    rcases hroot with hr | hr
    · exact kap_even D' hinc ω hω ℓ A root hr
    · by_cases h : g.odd root = true
      · apply Finset.coe_injective
        rw [kap_odd D' hinc ω hω ℓ A root h, hr A, (hodd root h).1]
      · exact kap_even D' hinc ω hω ℓ A root (by simpa using h)
  unfold term
  rw [ite_eq_left ⟨hlaw, h0⟩, ite_eq_left ⟨hlaw', hsub root h0⟩, hroot']
  have h3 : H (etaD g D ω A) A ℓ v ≤
      H (etaD g D' ω (kap D' hinc ω hω ℓ A)) (kap D' hinc ω hω ℓ A) ℓ v := by
    refine hH _ _ _ _ ℓ v (fun i h => ⟨kap_even D' hinc ω hω ℓ A i h, ?_⟩)
      (fun i h => ⟨hsub i, ?_⟩)
    · simp [etaD, h]
    · simp only [etaD, h, ite_true]
      rw [hK]
      exact closeAt_anti (hDD A i) _
  have h1 := wJ_mono L g ℓ hsub
  have h2 := wV_mono g a v hsub
  gcongr

include hDe in
theorem kap_inj (L : ℕ) (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) (A B : Fin g.n → Finset (Fin 6 → ℤ))
    (hA : term L g root a (lawD g D) (etaD g D) H ω A ℓ v ≠ 0)
    (hB : term L g root a (lawD g D) (etaD g D) H ω B ℓ v ≠ 0)
    (h : kap D' hinc ω hω ℓ A = kap D' hinc ω hω ℓ B) : A = B := by
  have hev : ∀ i, g.odd i = false → A i = B i := fun i hi => by
    have := congrFun h i
    rwa [kap_even D' hinc ω hω ℓ A i hi, kap_even D' hinc ω hω ℓ B i hi] at this
  have hD := hDe A B hev
  funext i
  by_cases hi : g.odd i = true
  · apply Finset.coe_injective
    rw [((support_facts D hinc ω ℓ L root a H A v hA).2.2 i hi).1,
      ((support_facts D hinc ω ℓ L root a H B v hB).2.2 i hi).1, hD]
  · exact hev i (by simpa using hi)

include hinc hω hDD hDe hDe' in
theorem tsum_term_le (L : ℕ) (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (hroot : g.odd root = false ∨ ∀ A, D' A root = D A root)
    (hH : ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) → H η A ℓ v ≤ H η' A' ℓ v)
    (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) :
    ∑' A, term L g root a (lawD g D) (etaD g D) H ω A ℓ v ≤
      ∑' A, term L g root a (lawD g D') (etaD g D') H ω A ℓ v := by
  set T := fun A => term L g root a (lawD g D) (etaD g D) H ω A ℓ v with hTdef
  set T' := fun A => term L g root a (lawD g D') (etaD g D') H ω A ℓ v with hT'def
  have hinj : Function.Injective fun A : Function.support T => kap D' hinc ω hω ℓ A.1 :=
    fun A B h => Subtype.ext (kap_inj D D' hinc ω hω ℓ hDe L root a H v A.1 B.1 A.2 B.2 h)
  calc ∑' A, T A = ∑' A : Function.support T, T A :=
        (tsum_subtype_eq_of_support_subset subset_rfl).symm
    _ ≤ ∑' A : Function.support T, T' (kap D' hinc ω hω ℓ A.1) :=
        tsum_le_tsum fun A =>
          term_le_kap D D' hinc ω hω ℓ hDD hDe' L root a H hroot hH A.1 v A.2
    _ ≤ ∑' A, T' A := tsum_comp_le_tsum_of_injective hinj T'

end Dom

/-- Domination of odd domains: shrinking each odd deleted set increases the exposure sum. -/
theorem exposureSum_dom (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (D D' : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ))
    (hinc : ∀ i, g.odd i = true → ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i)
    (hDD : ∀ A i, D' A i ⊆ D A i)
    (hDe : ∀ A B, (∀ i, g.odd i = false → A i = B i) → D A = D B)
    (hDe' : ∀ A B, (∀ i, g.odd i = false → A i = B i) → D' A = D' B)
    (H : LabelledTest g a)
    (hroot : g.odd root = false ∨ ∀ A, D' A root = D A root)
    (hH : ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) → H η A ℓ v ≤ H η' A' ℓ v) :
    exposureSum L β g root (lawD g D) (etaD g D) a H ≤
      exposureSum L β g root (lawD g D') (etaD g D') a H := by
  rw [exposureSum_eq_term, exposureSum_eq_term]
  refine lintegral_mono_ae ?_
  have hfin : ∀ᵐ ω ∂Measure.pi (fun _ : Option (Fin g.n) => percolationMeasure L β),
      ∀ j x, (cluster (ω j) x).Finite :=
    ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (i := j)
      (μ := fun _ : Option (Fin g.n) => percolationMeasure L β)).eventually
        (Auxiliary2965.ae_finite_clusters hβ)
  filter_upwards [hfin] with ω hω
  exact tsum_le_tsum fun ℓ => tsum_le_tsum fun v =>
    tsum_term_le D D' hinc ω hω ℓ hDD hDe hDe' L root a H hroot hH v

/-! ### Measurability and covariance of the domain laws -/

theorem finite_internal (A : Finset (Fin 6 → ℤ)) :
    {e : Bond | ∀ x ∈ e.1, x ∈ A}.Finite := by
  refine ((A.sym2 : Set (Sym2 (Fin 6 → ℤ))).toFinite.preimage
    Subtype.val_injective.injOn).subset fun e he =>
      Finset.mem_coe.2 (Finset.mem_sym2_iff.2 he)

/-- A function of a finite shape and its internal open bonds is measurable. -/
theorem measurable_state (A : Finset (Fin 6 → ℤ)) (G : Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞) :
    Measurable fun σ : Bond → Bool => G (A, {e | σ e = true ∧ ∀ x ∈ e.1, x ∈ A}) := by
  let T := {e : Bond | ∀ x ∈ e.1, x ∈ A}
  have : Finite T := (finite_internal A).to_subtype
  let r : (Bond → Bool) → (T → Bool) := fun σ e => σ e.1
  have hr : Measurable r := measurable_pi_iff.2 fun e => measurable_pi_apply e.1
  let G' : (T → Bool) → ℝ≥0∞ := fun τ =>
    G (A, {e | ∃ h : (∀ x ∈ e.1, x ∈ A), τ ⟨e, h⟩ = true})
  have hG' : Measurable G' := measurable_of_finite G'
  have : (fun σ : Bond → Bool => G (A, {e | σ e = true ∧ ∀ x ∈ e.1, x ∈ A})) = G' ∘ r := by
    funext σ
    simp only [Function.comp, G', r]
    congr 2
    ext e
    exact ⟨fun h => ⟨h.2, h.1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [this]
  exact hG'.comp hr

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
theorem lawD_shift (g : ContactGraph)
    (D : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ))
    (hD : ∀ z A i, D (shA z A) i = (D A i).image (· + z)) (z : Fin 6 → ℤ)
    (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    lawD g D (shW z ω) (shA z A) ↔ lawD g D ω A := by
  unfold lawD
  refine and_congr (forall_congr' fun i => imp_congr_right fun _ => ?_)
    (forall_congr' fun i => imp_congr_right fun _ => ?_)
  · exact mem_clusters_shift (A i) z (ω (some i))
  · rw [hD]
    exact mem_clustersOff_shift _ (A i) z (ω (some i))

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
theorem etaD_shift (g : ContactGraph)
    (D : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ))
    (hD : ∀ z A i, D (shA z A) i = (D A i).image (· + z)) (z : Fin 6 → ℤ)
    (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    etaD g D (shW z ω) (shA z A) = shW z (etaD g D ω A) := by
  funext i
  unfold etaD shW
  by_cases h : g.odd i = true
  · simp only [h, ite_true]
    rw [hD, closeAt_shift]
  · have h' : g.odd i = false := by simpa using h
    simp only [h', Bool.false_eq_true, ite_false]

theorem measurable_etaD (g : ContactGraph)
    (D : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ))
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : Measurable fun ω => etaD g D ω A := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold etaD
  by_cases h : g.odd i = true
  · simp only [h, ite_true]
    exact (measurable_closeAt _).comp (measurable_pi_apply (some i))
  · have h' : g.odd i = false := by simpa using h
    simp only [h', Bool.false_eq_true, ite_false]
    exact measurable_pi_apply (some i)

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
theorem measurableSet_lawD (g : ContactGraph)
    (D : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ))
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : MeasurableSet {ω | lawD g D ω A} := by
  have h1 : ∀ i, MeasurableSet {ω : Option (Fin g.n) → Bond → Bool |
      g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))} := by
    intro i
    by_cases h : g.odd i = false
    · simp only [h, true_implies]
      have := (Auxiliary45.measurableSet_mem_clustersOff (∅ : Finset (Fin 6 → ℤ))
        (A i : Set (Fin 6 → ℤ))).preimage (measurable_pi_apply (some i) :
          Measurable fun ω : Option (Fin g.n) → Bond → Bool => ω (some i))
      simpa only [clustersOff_empty', Set.preimage_ofPred_eq] using this
    · simp [h]
  have h2 : ∀ i, MeasurableSet {ω : Option (Fin g.n) → Bond → Bool |
      g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (D A i) (ω (some i))} := by
    intro i
    by_cases h : g.odd i = true
    · simp only [h, true_implies]
      exact (Auxiliary45.measurableSet_mem_clustersOff (D A i)
        (A i : Set (Fin 6 → ℤ))).preimage (measurable_pi_apply (some i) :
          Measurable fun ω : Option (Fin g.n) → Bond → Bool => ω (some i))
    · simp [h]
  have : {ω | lawD g D ω A} = (⋂ i, {ω : Option (Fin g.n) → Bond → Bool |
      g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))}) ∩
      ⋂ i, {ω : Option (Fin g.n) → Bond → Bool | g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈
        clustersOff (D A i) (ω (some i))} := by
    ext ω
    simp [lawD]
  rw [this]
  exact (MeasurableSet.iInter h1).inter (MeasurableSet.iInter h2)

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
/-- Re-rooting of a domain law by mass transport. -/
theorem exposureSum_lawD_reroot (L : ℕ) (β : ℝ≥0) (g : ContactGraph)
    (hinc : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) (i₀ i₁ : Fin g.n)
    (a : Fin g.n → ℕ)
    (D : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ))
    (hD : ∀ z A i, D (shA z A) i = (D A i).image (· + z)) (H : LabelledTest g a)
    (hH : ∀ z η A ℓ v, H (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = H η A ℓ v)
    (hHm : ∀ A ℓ v, Measurable fun η => H η A ℓ v) :
    exposureSum L β g i₀ (lawD g D) (etaD g D) a H =
      exposureSum L β g i₁ (lawD g D) (etaD g D) a H := by
  refine exposureSum_reroot L β g i₀ i₁ (lawD g D) (etaD g D) a H (lawD_shift g D hD)
    (etaD_shift g D hD) hH (measurableSet_lawD g D) (fun A => ?_)
    (fun i η' A hA => labelledWeight_eq_zero L g a H hinc i η' A hA)
  unfold labelledWeight
  refine Measurable.tsum fun ℓ => Measurable.tsum fun v => ?_
  exact measurable_const.mul ((hHm A ℓ v).comp (measurable_etaD g D A))

/-! ### The domains of `I^all` and `I^e` -/

/-- The odd domain of `I^all`. -/
def DIall (g : ContactGraph) : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ) :=
  fun A _ => g.evenUnion A

/-- The odd domain of `I^e`. -/
noncomputable def DIe (g : ContactGraph) :
    (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ) :=
  fun A i => g.evenNeighbourUnion A i

/-- The empty odd domain. -/
def Dnil (g : ContactGraph) : (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Finset (Fin 6 → ℤ) :=
  fun _ _ => ∅

theorem DIe_sub (g : ContactGraph) (A : Fin g.n → Finset (Fin 6 → ℤ)) (i : Fin g.n) :
    DIe g A i ⊆ DIall g A i := by
  unfold DIe DIall ContactGraph.evenNeighbourUnion ContactGraph.evenUnion
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨j, hj, hx⟩ := hx
  exact ⟨j, hj.1, hx⟩

theorem DIall_even (g : ContactGraph) (A B : Fin g.n → Finset (Fin 6 → ℤ))
    (h : ∀ i, g.odd i = false → A i = B i) : DIall g A = DIall g B := by
  funext i
  unfold DIall ContactGraph.evenUnion
  refine Finset.biUnion_congr rfl fun j hj => h j ?_
  simpa using hj

theorem DIe_even (g : ContactGraph) (A B : Fin g.n → Finset (Fin 6 → ℤ))
    (h : ∀ i, g.odd i = false → A i = B i) : DIe g A = DIe g B := by
  funext i
  unfold DIe ContactGraph.evenNeighbourUnion
  refine Finset.biUnion_congr rfl fun j hj => h j ?_
  simp only [Finset.mem_filter] at hj
  exact hj.2.1

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
theorem DIall_shA (g : ContactGraph) (z : Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (i : Fin g.n) : DIall g (shA z A) i = (DIall g A i).image (· + z) := by
  unfold DIall ContactGraph.evenUnion
  ext x
  simp only [shA, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, y, hy, rfl⟩
    exact ⟨y, ⟨j, hj, hy⟩, rfl⟩
  · rintro ⟨y, ⟨j, hj, hy⟩, rfl⟩
    exact ⟨j, hj, y, hy, rfl⟩

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
theorem DIe_shA (g : ContactGraph) (z : Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (i : Fin g.n) : DIe g (shA z A) i = (DIe g A i).image (· + z) :=
  evenNeighbourUnion_shA g z A i

theorem DIe_eq_DIall_of_no_even (g : ContactGraph) (h : ∀ j, g.odd j = true) :
    DIe g = DIall g := by
  funext A i
  have hf : (Finset.univ.filter fun j => g.odd j = false) = ∅ :=
    Finset.filter_false_of_mem fun j _ => by simp [h j]
  have hf' : (Finset.univ.filter fun j => g.odd j = false ∧
      ∃ e, g.ends e = (i, j) ∨ g.ends e = (j, i)) = ∅ :=
    Finset.filter_false_of_mem fun j _ => by simp [h j]
  unfold DIe DIall ContactGraph.evenNeighbourUnion ContactGraph.evenUnion
  rw [hf, hf']

theorem DIe_eq_Dnil_of_no_even (g : ContactGraph) (h : ∀ j, g.odd j = true) :
    DIe g = Dnil g := by
  funext A i
  have hf' : (Finset.univ.filter fun j => g.odd j = false ∧
      ∃ e, g.ends e = (i, j) ∨ g.ends e = (j, i)) = ∅ :=
    Finset.filter_false_of_mem fun j _ => by simp [h j]
  unfold DIe Dnil ContactGraph.evenNeighbourUnion
  rw [hf']
  rfl

/-- On a path or cycle with at least two positions every position is incident to a contact. -/
theorem hinc_all (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (h2 : 2 ≤ g.n) : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i := by
  rcases hg with ⟨k, rfl⟩ | ⟨r, c, rfl⟩
  · intro i
    exact ⟨i, Or.inl rfl⟩
  · intro i
    have hr : 1 ≤ r := by
      have : (ContactGraph.path r c).n = r + 1 := rfl
      omega
    by_cases hi : i.val < r
    · exact ⟨⟨i.val, hi⟩, Or.inl (Fin.ext rfl)⟩
    · refine ⟨⟨r - 1, by have : (ContactGraph.path r c).m = r := rfl; omega⟩, Or.inr (Fin.ext ?_)⟩
      have hi' : i.val < r + 1 := i.isLt
      change r - 1 + 1 = i.val
      omega

theorem two_le_of_parities (g : ContactGraph) {i j : Fin g.n} (hi : g.odd i = true)
    (hj : g.odd j = false) : 2 ≤ g.n := by
  have hne : i ≠ j := fun h => by rw [h, hj] at hi; exact Bool.false_ne_true hi
  have h1 := i.isLt
  have h2 := j.isLt
  have : i.val ≠ j.val := fun h => hne (Fin.ext h)
  omega

/-- Finiteness of the untested `I^e` sum. -/
theorem ie_one_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    exposureSum L β g root (lawD g (DIe g)) (etaD g (DIe g)) a (fun _ _ _ _ => 1) < ⊤ := by
  have hnil : ∀ r : Fin g.n,
      exposureSum L β g r (lawD g (Dnil g)) (etaD g (Dnil g)) a (fun _ _ _ _ => 1) < ⊤ := by
    intro r
    refine Auxiliary164.raw_finite hβ g r a (Auxiliary164.conn_of_hg g hg) _ _ ∅ fun ω A hA => ⟨by simp, ?_⟩
    intro i _
    rw [Finset.biUnion_empty]
    by_cases h : g.odd i = true
    · exact hA.2 i h
    · rw [Auxiliary2976.AlternatingCycleLocalPathTestBound.clustersOff_empty']
      exact hA.1 i (by simpa using h)
  have hmono : ∀ (η η' : Fin g.n → Bond → Bool) (A A' : Fin g.n → Finset (Fin 6 → ℤ))
      (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) →
      (fun _ _ _ _ => (1 : ℝ≥0∞) : LabelledTest g a) η A ℓ v ≤
        (fun _ _ _ _ => (1 : ℝ≥0∞) : LabelledTest g a) η' A' ℓ v :=
    fun _ _ _ _ _ _ _ _ => le_rfl
  by_cases hev : ∃ j, g.odd j = false
  · obtain ⟨j, hj⟩ := hev
    have hinc : ∀ i, g.odd i = true → ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i :=
      fun i hi => hinc_all g hg (two_le_of_parities g hi hj) i
    have hdom : ∀ r : Fin g.n, g.odd r = false →
        exposureSum L β g r (lawD g (DIe g)) (etaD g (DIe g)) a (fun _ _ _ _ => 1) < ⊤ :=
      fun r hr => lt_of_le_of_lt (exposureSum_dom L β hβ g r a (DIe g) (Dnil g) hinc
        (fun _ _ => Finset.empty_subset _) (DIe_even g) (fun _ _ _ => rfl) _ (Or.inl hr) hmono)
        (hnil r)
    by_cases hr : g.odd root = true
    · rw [exposureSum_lawD_reroot L β g (hinc_all g hg (two_le_of_parities g hr hj)) root j a
        (DIe g) (DIe_shA g) _ (fun _ _ _ _ _ => rfl) (fun _ _ _ => measurable_const)]
      exact hdom j hj
    · exact hdom root (by simpa using hr)
  · push Not at hev
    rw [DIe_eq_Dnil_of_no_even g (fun j => by simpa using hev j)]
    exact hnil root

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
/-- Enlarging each odd domain: `I^all ≤ I^e` for a test increasing in the odd clusters, at an even
root or for a translation invariant measurable test. -/
theorem iall_le_ie {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a)
    (hH1 : ∀ η A ℓ v, H η A ℓ v ≤ 1)
    (hmono : ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) → H η A ℓ v ≤ H η' A' ℓ v)
    (hguard : g.odd root = false ∨
      ((∀ z η A ℓ v, H (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
        (fun i s => v i s + z) = H η A ℓ v) ∧ ∀ A ℓ v, Measurable fun η => H η A ℓ v)) :
    exposureIall L β g root a H ≤ exposureIe L β g root a H := by
  have hS : exposureSum L β g root (lawD g (DIall g)) (etaD g (DIall g)) a H ≤
      exposureSum L β g root (lawD g (DIe g)) (etaD g (DIe g)) a H := by
    by_cases hev : ∃ j, g.odd j = false
    · obtain ⟨j, hj⟩ := hev
      have hinc : ∀ i, g.odd i = true → ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i :=
        fun i hi => hinc_all g hg (two_le_of_parities g hi hj) i
      have hdom : ∀ r : Fin g.n, g.odd r = false →
          exposureSum L β g r (lawD g (DIall g)) (etaD g (DIall g)) a H ≤
            exposureSum L β g r (lawD g (DIe g)) (etaD g (DIe g)) a H :=
        fun r hr => exposureSum_dom L β hβ g r a (DIall g) (DIe g) hinc (DIe_sub g)
          (DIall_even g) (DIe_even g) H (Or.inl hr) hmono
      by_cases hr : g.odd root = true
      · obtain ⟨hinv, hm⟩ := hguard.resolve_left (by simp [hr])
        have hall := hinc_all g hg (two_le_of_parities g hr hj)
        rw [exposureSum_lawD_reroot L β g hall root j a (DIall g) (DIall_shA g) H hinv hm,
          exposureSum_lawD_reroot L β g hall root j a (DIe g) (DIe_shA g) H hinv hm]
        exact hdom j hj
      · exact hdom root (by simpa using hr)
    · push Not at hev
      rw [DIe_eq_DIall_of_no_even g (fun j => by simpa using hev j)]
  have hfin : exposureSum L β g root (lawD g (DIe g)) (etaD g (DIe g)) a H < ⊤ :=
    lt_of_le_of_lt (Auxiliary164.exposure_mono L β g root _ _ a H (fun _ _ _ _ => 1) hH1)
      (ie_one_finite hβ g hg root a)
  unfold exposureIall exposureIe
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne hS)
    (Auxiliary164.exposureUnit_nonneg hβ g a)

end Auxiliary2410
end Z6
