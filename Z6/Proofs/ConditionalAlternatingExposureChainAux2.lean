module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.ConditionalAlternatingExposureChainAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

/-!
# The cutoff product tests of the alternating exposure chain

The cutoff product test `γ`-cut of `b ∏ f_i(state_i)` is bounded by one, increasing in the odd
clusters and their internal configurations, measurable in the configurations, and translation
invariant when the product test is. Hence `I^all ≤ I^e` for it at an even root or under
translation invariance.
-/

@[expose] public section

open MeasureTheory Filter Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2410

theorem zeta_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 ≤ zetaReal L β := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  unfold zetaReal
  exact div_nonneg ENNReal.toReal_nonneg hχ.le

theorem normalizedVolume_mono {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {A B : Finset (Fin 6 → ℤ)} (h : A ⊆ B) :
    normalizedVolume L β (A : Set (Fin 6 → ℤ)) ≤ normalizedVolume L β (B : Set (Fin 6 → ℤ)) := by
  unfold normalizedVolume
  refine div_le_div_of_nonneg_right ?_ (zeta_nonneg hβ)
  refine ENNReal.toReal_mono ?_ ?_
  · simp
  · exact_mod_cast Set.encard_le_encard (Finset.coe_subset.mpr h)

theorem cutoffWeight_mono {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (γ : ℝ) {A B : Fin g.n → Finset (Fin 6 → ℤ)} (h : ∀ i, A i ⊆ B i) :
    cutoffWeight L β g γ A ≤ cutoffWeight L β g γ B := by
  unfold cutoffWeight
  refine Finset.prod_le_prod fun i _ => ?_
  by_cases hA : flowLambda L β ^ γ ≤ normalizedVolume L β (A i : Set (Fin 6 → ℤ))
  · rw [ite_eq_left hA, ite_eq_left (hA.trans (normalizedVolume_mono hβ (h i)))]
  · rw [ite_eq_right hA]
    exact zero_le

theorem normalizedVolume_shift (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    normalizedVolume L β ((A.image (· + z) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) =
      normalizedVolume L β (A : Set (Fin 6 → ℤ)) := by
  unfold normalizedVolume
  rw [Finset.coe_image, (add_left_injective z).injOn.encard_image]

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
theorem cutoffWeight_shift (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (γ : ℝ) (z : Fin 6 → ℤ)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    cutoffWeight L β g γ (shA z A) = cutoffWeight L β g γ A := by
  unfold cutoffWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [shA, normalizedVolume_shift]

/-- The internal state of a position. -/
abbrev stt {g : ContactGraph} (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ))
    (i : Fin g.n) : Finset (Fin 6 → ℤ) × Set Bond :=
  (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})

theorem stt_mono {g : ContactGraph} {η η' : Fin g.n → Bond → Bool}
    {A A' : Fin g.n → Finset (Fin 6 → ℤ)} {i : Fin g.n} (hA : A i ⊆ A' i) (hη : η i ≤ η' i) :
    stt η A i ≤ stt η' A' i := by
  refine Prod.mk_le_mk.2 ⟨hA, fun e he => ⟨?_, fun x hx => hA (he.2 x hx)⟩⟩
  have := hη e
  rw [he.1] at this
  exact Bool.eq_true_of_true_le this

/-- The cutoff product test. -/
noncomputable def cutProd (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) →
      Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞) : LabelledTest g a :=
  withCutoff L β g a γ fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (stt η A i)

section CutProd

variable {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {a : Fin g.n → ℕ} {γ : ℝ}
  {b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞}
  {f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) →
      Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞}

theorem cutProd_le_one (hb : ∀ l, b l ≤ 1) (hf1 : ∀ i l S, f i l S ≤ 1) :
    ∀ η A ℓ v, cutProd L β g a γ b f η A ℓ v ≤ 1 :=
  Auxiliary164.withCutoff_le_one L β g a γ _ fun _ _ _ _ =>
    mul_le_one' (hb _) (Finset.prod_le_one fun i _ => hf1 i _ _)

theorem cutProd_mono (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hfm : ∀ i l, Monotone (f i l)) :
    ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) →
      cutProd L β g a γ b f η A ℓ v ≤ cutProd L β g a γ b f η' A' ℓ v := by
  intro η η' A A' ℓ v he ho
  have hsub : ∀ i, A i ⊆ A' i ∧ η i ≤ η' i := fun i => by
    by_cases h : g.odd i = true
    · exact ho i h
    · have := he i (by simpa using h)
      rw [this.1, this.2]
      exact ⟨subset_rfl, le_rfl⟩
  unfold cutProd withCutoff
  have h1 := cutoffWeight_mono hβ g γ fun i => (hsub i).1
  have h2 : ∏ i, f i (ℓ, v) (stt η A i) ≤ ∏ i, f i (ℓ, v) (stt η' A' i) :=
    Finset.prod_le_prod fun i _ => hfm i _ (stt_mono (hsub i).1 (hsub i).2)
  exact mul_le_mul' h1 (mul_le_mul' le_rfl h2)

theorem cutProd_measurable : ∀ A ℓ v, Measurable fun η => cutProd L β g a γ b f η A ℓ v := by
  intro A ℓ v
  unfold cutProd withCutoff
  refine measurable_const.mul (measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_))
  exact (measurable_state (A i) (f i (ℓ, v))).comp (measurable_pi_apply i)

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
theorem cutProd_shift
    (hinv : ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      (fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (stt η A i) : LabelledTest g a) η A ℓ v =
        (fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (stt η A i) : LabelledTest g a)
          (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)) :
    ∀ z η A ℓ v, cutProd L β g a γ b f (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = cutProd L β g a γ b f η A ℓ v := by
  intro z η A ℓ v
  unfold cutProd withCutoff
  rw [cutoffWeight_shift]
  exact congrArg (cutoffWeight L β g γ A * ·) (hinv z η A ℓ v).symm

end CutProd

/-- `I^all ≤ I^e` for the cutoff product test, at an even root or under translation invariance. -/
theorem iall_le_ie_cutProd {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (hb : ∀ l, b l ≤ 1)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) →
      Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hfm : ∀ i l, Monotone (f i l)) (hf1 : ∀ i l S, f i l S ≤ 1)
    (hguard : g.odd root = false ∨ ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      (fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (stt η A i) : LabelledTest g a) η A ℓ v =
        (fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (stt η A i) : LabelledTest g a)
          (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)) :
    exposureIall L β g root a (cutProd L β g a γ b f) ≤
      exposureIe L β g root a (cutProd L β g a γ b f) :=
  iall_le_ie hβ g hg root a _ (cutProd_le_one hb hf1) (cutProd_mono hβ hfm)
    (hguard.imp id fun hinv => ⟨cutProd_shift hinv, cutProd_measurable⟩)

/-- A function of finitely many finite shapes and their internal open bonds is measurable. -/
theorem measurable_states {ι : Type} [Fintype ι] (A : ι → Finset (Fin 6 → ℤ))
    (G : (ι → Finset (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞) :
    Measurable fun η : ι → Bond → Bool =>
      G fun j => (A j, {e | η j e = true ∧ ∀ x ∈ e.1, x ∈ A j}) := by
  let T := fun j => {e : Bond | ∀ x ∈ e.1, x ∈ A j}
  have : ∀ j, Finite (T j) := fun j => (finite_internal (A j)).to_subtype
  let r : (ι → Bond → Bool) → ((p : (j : ι) × T j) → Bool) := fun η p => η p.1 p.2.1
  have hr : Measurable r := measurable_pi_iff.2 fun p =>
    (measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1)
  let G' : ((p : (j : ι) × T j) → Bool) → ℝ≥0∞ := fun τ =>
    G fun j => (A j, {e | ∃ h : (∀ x ∈ e.1, x ∈ A j), τ ⟨j, ⟨e, h⟩⟩ = true})
  have hG' : Measurable G' := measurable_of_finite G'
  have hc : (fun η : ι → Bond → Bool =>
      G fun j => (A j, {e | η j e = true ∧ ∀ x ∈ e.1, x ∈ A j})) = G' ∘ r := by
    funext η
    simp only [Function.comp, G', r]
    congr 1
    funext j
    congr 1
    ext e
    exact ⟨fun h => ⟨h.2, h.1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [hc]
  exact hG'.comp hr

/-- The cutoff joint test: increasing tests of the even clusters and a jointly increasing test of
the odd clusters. -/
noncomputable def cutJoint (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) →
      Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (h : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) →
      ({j : Fin g.n // g.odd j = true} → Finset (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞) :
    LabelledTest g a :=
  withCutoff L β g a γ fun η A ℓ v => b (ℓ, v) *
    (∏ i ∈ g.parityClass false, f i (ℓ, v) (stt η A i)) * h (ℓ, v) (fun j => stt η A j.val)

section CutJoint

variable {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {a : Fin g.n → ℕ} {γ : ℝ}
  {b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞}
  {f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) →
      Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞}
  {h : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) →
      ({j : Fin g.n // g.odd j = true} → Finset (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞}

theorem cutJoint_le_one (hb : ∀ l, b l ≤ 1) (hf1 : ∀ i l S, f i l S ≤ 1) (hh1 : ∀ l S, h l S ≤ 1) :
    ∀ η A ℓ v, cutJoint L β g a γ b f h η A ℓ v ≤ 1 :=
  Auxiliary164.withCutoff_le_one L β g a γ _ fun _ _ _ _ =>
    mul_le_one' (mul_le_one' (hb _) (Finset.prod_le_one fun i _ => hf1 i _ _)) (hh1 _ _)

theorem cutJoint_mono (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hfm : ∀ i l, Monotone (f i l))
    (hhm : ∀ l, Monotone (h l)) :
    ∀ η η' A A' ℓ v, (∀ i, g.odd i = false → A' i = A i ∧ η' i = η i) →
      (∀ i, g.odd i = true → A i ⊆ A' i ∧ η i ≤ η' i) →
      cutJoint L β g a γ b f h η A ℓ v ≤ cutJoint L β g a γ b f h η' A' ℓ v := by
  intro η η' A A' ℓ v he ho
  have hsub : ∀ i, A i ⊆ A' i ∧ η i ≤ η' i := fun i => by
    by_cases hi : g.odd i = true
    · exact ho i hi
    · have := he i (by simpa using hi)
      rw [this.1, this.2]
      exact ⟨subset_rfl, le_rfl⟩
  unfold cutJoint withCutoff
  have h1 := cutoffWeight_mono hβ g γ fun i => (hsub i).1
  have h2 : ∏ i ∈ g.parityClass false, f i (ℓ, v) (stt η A i) ≤
      ∏ i ∈ g.parityClass false, f i (ℓ, v) (stt η' A' i) :=
    Finset.prod_le_prod fun i _ => hfm i _ (stt_mono (hsub i).1 (hsub i).2)
  have h3 : h (ℓ, v) (fun j => stt η A j.val) ≤ h (ℓ, v) (fun j => stt η' A' j.val) :=
    hhm _ fun j => stt_mono (hsub j.val).1 (hsub j.val).2
  exact mul_le_mul' h1 (mul_le_mul' (mul_le_mul' le_rfl h2) h3)

theorem cutJoint_measurable : ∀ A ℓ v, Measurable fun η => cutJoint L β g a γ b f h η A ℓ v := by
  intro A ℓ v
  unfold cutJoint withCutoff
  refine measurable_const.mul ((measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)).mul ?_)
  · exact (measurable_state (A i) (f i (ℓ, v))).comp (measurable_pi_apply i)
  · have hm := measurable_states (ι := {j : Fin g.n // g.odd j = true}) (fun j => A j.val) (h (ℓ, v))
    exact hm.comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.val)

open Auxiliary2976.AlternatingCycleLocalPathTestBound in
theorem cutJoint_shift
    (hinv : ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      cutJoint L β g a γ b f h η A ℓ v =
        cutJoint L β g a γ b f h (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)) :
    ∀ z η A ℓ v, cutJoint L β g a γ b f h (shW z η) (shA z A)
      (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun i s => v i s + z) =
        cutJoint L β g a γ b f h η A ℓ v :=
  fun z η A ℓ v => (hinv z η A ℓ v).symm

/-- `I^all ≤ I^e` for the cutoff joint test, at an even root or under translation invariance. -/
theorem iall_le_ie_cutJoint (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (hb : ∀ l, b l ≤ 1) (hfm : ∀ i l, Monotone (f i l))
    (hf1 : ∀ i l S, f i l S ≤ 1) (hhm : ∀ l, Monotone (h l)) (hh1 : ∀ l S, h l S ≤ 1)
    (hguard : g.odd root = false ∨ ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      cutJoint L β g a γ b f h η A ℓ v =
        cutJoint L β g a γ b f h (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)) :
    exposureIall L β g root a (cutJoint L β g a γ b f h) ≤
      exposureIe L β g root a (cutJoint L β g a γ b f h) :=
  iall_le_ie hβ g hg root a _ (cutJoint_le_one hb hf1 hh1) (cutJoint_mono hβ hfm hhm)
    (hguard.imp id fun hinv => ⟨cutJoint_shift hinv, cutJoint_measurable⟩)

end CutJoint

end Auxiliary2410
end Z6
