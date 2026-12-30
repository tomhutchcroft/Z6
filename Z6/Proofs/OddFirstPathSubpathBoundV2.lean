module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

/-!
# Pruning in the odd-first law (EntryStanding version, guarded leaf removal)

Use graph truncation to insert the cap before each application of the leaf estimate. Between steps
the test is pulled back without a cap. The contraction tolerance is chosen once, as the minimum
over the finitely many roots and mark allocations.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2.OddFirstPathSubpathBound
open Auxiliary164 ContactGraph

private theorem insertCap {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} {b : Bool} (root : Fin (n+1)) (a : Fin (n+1) → ℕ) (Γ : ℝ)
    (F : LabelledTest (path n b) a) (hF : ∀ η A ℓ v, F η A ℓ v ≤ 1)
    (hi : Ex.Internal (g := path n b) (a := a) F)
    (cap bad : (Fin (n+1) → Finset (Fin 6 → ℤ)) → Prop)
    [_dc : DecidablePred cap] [_db : DecidablePred bad] (hc : ∀ A, ¬ cap A → bad A) :
    let g := path n b
    exposureJo L β g root a (withCutoff L β g a Γ F) ≤
      exposureJo L β g root a (withCutoff L β g a Γ
        fun η A ℓ v => if cap A then F η A ℓ v else 0) +
      exposureJo L β g root a (withCutoff L β g a Γ
        fun _ A _ _ => if bad A then 1 else 0) := by
  intro g
  let H := withCutoff L β g a Γ F
  let B := withCutoff L β g a Γ (fun _ A _ _ => if bad A then 1 else 0)
  let t := fun A => if cap A then (1 : ℝ≥0∞) else 0
  let s := fun A => if cap A then (0 : ℝ≥0∞) else 1
  have hg : (∃ m, g = cycle m) ∨ (∃ k c, g = path k c) := Or.inr ⟨n, b, rfl⟩
  have hs := jo_split L β g root a H (withCutoff_internal L β g a Γ F hi)
    t s (by intro A; by_cases h : cap A <;> simp [t, s, h])
  have he : (fun η A ℓ v => H η A ℓ v * t A) =
      withCutoff L β g a Γ (fun η A ℓ v => if cap A then F η A ℓ v else 0) := by
    funext η A ℓ v
    by_cases h : cap A <;> simp [H, withCutoff, t, h]
  rw [he] at hs
  have h1 := jo_finite hβ g hg root a _ (withCutoff_le_one L β g a Γ
    (fun η A ℓ v => if cap A then F η A ℓ v else 0)
    (by intro η A ℓ v; split; exact hF _ _ _ _; simp))
  have h2 := jo_finite hβ g hg root a B (withCutoff_le_one L β g a Γ
    (fun _ A _ _ => if bad A then 1 else 0) (by intros; split <;> simp))
  have hm := exposure_mono L β g root (joLaw g) (joEta g) a
    (fun η A ℓ v => H η A ℓ v * s A) B (by
      intro η A ℓ v
      by_cases h : cap A
      · simp [s, h]
      · simpa [s, h, H, B, withCutoff, hc A h] using
          (mul_le_of_le_one_right' (a := cutoffWeight L β g Γ A) (hF η A ℓ v)))
  unfold exposureJo
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (exposureUnit_nonneg hβ g a)
  change (exposureSum L β g root (joLaw g) (joEta g) a H).toReal ≤ _
  rw [hs, ENNReal.toReal_add h1.ne (ne_top_of_le_ne_top h2.ne hm)]
  exact add_le_add le_rfl (ENNReal.toReal_mono h2.ne hm)

private def shift {n s u : ℕ} (hu : u + s ≤ n) (i : Fin s) : Fin n :=
  ⟨u + i, by omega⟩

private def col (u : ℕ) (b : Bool) := (u % 2 == 1) != b

private theorem col_add (u v : ℕ) (b : Bool) : col (u + v) b = col v (col u b) := by
  have h : (u + v) % 2 = (u % 2 + v % 2) % 2 := Nat.add_mod _ _ _
  unfold col
  rw [h]
  rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with hu | hu <;>
    rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with hv | hv <;>
    rw [hu, hv] <;> cases b <;> rfl

private theorem path_degree (n : ℕ) (i : Fin (n+1)) :
    (Finset.univ.filter fun j : Fin n => j.castSucc = i ∨ j.succ = i).card ≤ 2 := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := i.val) (b := i.val - 1))
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  rcases (Finset.mem_filter.mp hj).2 with h | h
  · exact Finset.mem_insert.mpr (Or.inl (congrArg Fin.val h))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [← h]; rfl)))

private theorem path_odd (n : ℕ) (b : Bool) (j : Fin n) :
    (path n b).odd j.castSucc ≠ (path n b).odd j.succ := by
  change col j.val b ≠ col (j.val + 1) b
  rw [col_add]
  cases col j.val b <;> decide

private noncomputable def mask {g : ContactGraph} {a : Fin g.n → ℕ} (Φ : LabelledTest g a) :
    LabelledTest g a := fun η A ℓ v =>
  Φ (fun j e => if g.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v

private def pull {g q : ContactGraph} {a : Fin g.n → ℕ} {aQ : Fin q.n → ℕ}
    (f : Fin q.n → Fin g.n) (d : Fin q.m → Fin g.m) (ha : ∀ j, a (f j) = aQ j)
    (Φ : LabelledTest q aQ) : LabelledTest g a := fun η A ℓ v =>
  Φ (η ∘ f) (A ∘ f) (ℓ ∘ d) (fun j t => v (f j) (Fin.cast (ha j).symm t))

private theorem pull_internal {g q : ContactGraph} {a : Fin g.n → ℕ} {aQ : Fin q.n → ℕ}
    (f : Fin q.n → Fin g.n) (d : Fin q.m → Fin g.m) (ha : ∀ j, a (f j) = aQ j)
    (Φ : LabelledTest q aQ) :
    Ex.Internal (g := g) (a := a) (pull (g := g) (q := q) (a := a) f d ha (mask (g := q) Φ)) := by
  intro η η' A ℓ v he
  unfold pull mask
  apply congrArg (fun ω => Φ ω (A ∘ f) (ℓ ∘ d) _)
  funext j e
  split
  · rename_i h
    exact he _ _ h.2
  · rfl

/-- Simultaneous translation invariance of a labelled test. -/
private def InvT {g : ContactGraph} {a : Fin g.n → ℕ} (H : LabelledTest g a) : Prop :=
  ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
    (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
  H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
    (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)

private theorem invT_pull {g q : ContactGraph} {a : Fin g.n → ℕ} {aQ : Fin q.n → ℕ}
    (f : Fin q.n → Fin g.n) (d : Fin q.m → Fin g.m) (ha : ∀ j, a (f j) = aQ j)
    (Φ : LabelledTest q aQ) (h : InvT Φ) : InvT (pull (g := g) (q := q) (a := a) f d ha Φ) := by
  intro z η A ℓ v
  exact h z (η ∘ f) (A ∘ f) (ℓ ∘ d) (fun j t => v (f j) (Fin.cast (ha j).symm t))

/-- The test is masked on the retained graph before pulling back its labels. -/
private def Prune (L : ℕ) (β : ℝ≥0) (Γ : ℝ) (g q : ContactGraph)
    (f : Fin q.n → Fin g.n) (d : Fin q.m → Fin g.m) (R E : ℝ) : Prop :=
  ∀ (root : Fin q.n) (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ),
    2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
    (∀ i, i ∉ Set.range f → a i = 0) →
  ∀ ha : (∀ j, a (f j) = aQ j),
  ∀ Φ : LabelledTest q aQ,
    (∀ η A ℓ v, Φ η A ℓ v ≤ 1) →
    (∀ A ℓ v, Measurable fun η => Φ η A ℓ v) →
    (∀ η A A' ℓ v,
      (∀ j, q.odd j = true → A j = A' j) →
      (∀ j, q.odd j = false → A j ⊆ A' j) →
      Φ η A ℓ v ≤ Φ η A' ℓ v) →
    let test := mask (g := q) (a := aQ) Φ
    let lifted := pull (g := g) (q := q) (a := a) (aQ := aQ) f d ha test
    (q.odd root = true ∨ InvT test) →
    exposureJo L β g (f root) a (withCutoff L β g a Γ lifted) ≤
      R * exposureJo L β q root aQ (withCutoff L β q aQ Γ test) + E

private theorem prune_congr {L : ℕ} {β : ℝ≥0} {Γ R E : ℝ} {g q : ContactGraph}
    {f f' : Fin q.n → Fin g.n} {d d' : Fin q.m → Fin g.m} (hf : f = f') (hd : d = d')
    (h : Prune L β Γ g q f d R E) : Prune L β Γ g q f' d' R E := by
  subst hf hd
  exact h

private theorem prune_id (L : ℕ) (β : ℝ≥0) (Γ : ℝ) (g : ContactGraph) (E : ℝ) (hE : 0 ≤ E) :
    Prune L β Γ g g id id 1 E := by
  intro root a aQ _ _ _ ha Φ _ _ _
  have h : a = aQ := funext ha
  subst aQ
  dsimp only
  intro _
  rw [one_mul]
  exact le_add_of_nonneg_right hE

/-- Pullback commutes with masking because the inner embedding preserves parity. -/
private theorem prune_trans {L : ℕ} {β : ℝ≥0} {Γ R S E D W : ℝ}
    {g p q : ContactGraph} {f : Fin p.n → Fin g.n} {d : Fin p.m → Fin g.m}
    {j : Fin q.n → Fin p.n} {e : Fin q.m → Fin p.m}
    (h₁ : Prune L β Γ g p f d R E) (h₂ : Prune L β Γ p q j e S D)
    (hf : Function.Injective f) (hj : ∀ i, p.odd (j i) = q.odd i)
    (hR : 0 ≤ R) (hW : R * D + E ≤ W) :
    Prune L β Γ g q (f ∘ j) (d ∘ e) (R*S) W := by
  intro root a aQ hlo hhi hzero ha Φ hΦ hm hmono
  let m := a ∘ f
  have hz (i) (hi : i ∉ range f) : a i = 0 :=
    hzero i fun ⟨k, hk⟩ => hi ⟨j k, hk⟩
  have hsum : ∑ i, m i = ∑ i, a i := by
    have heq : ∑ i, m i = ∑ i ∈ Finset.univ.image f, a i :=
      (Finset.sum_image hf.injOn).symm
    rw [heq]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact hz i (by simpa using hi)
  have hz' (i) (hi : i ∉ range j) : m i = 0 :=
    hzero (f i) fun ⟨k, hk⟩ => hi ⟨k, hf hk⟩
  have hmj : ∀ i, m (j i) = aQ i := ha
  let Ψ := pull (g := p) (q := q) (a := m) (aQ := aQ) j e hmj Φ
  have hmask : mask (g := p) (a := m) Ψ =
      pull (g := p) (q := q) (a := m) j e hmj (mask (g := q) (a := aQ) Φ) := by
    funext η A ℓ v
    simp only [mask, Ψ, pull, Function.comp_def, hj]
  dsimp only
  intro hguard
  have hleft := h₁ (j root) a m hlo hhi hz (fun _ => rfl) Ψ
    (fun _ _ _ _ => hΦ _ _ _ _) (by
      intro A ℓ v
      exact (hm (A ∘ j) (ℓ ∘ e) (fun k t => v (j k) (Fin.cast (hmj k).symm t))).comp
        (Measurable.of_eval (fun k => measurable_pi_apply (j k)))) (by
      intro η A A' ℓ v ho he
      exact hmono _ _ _ _ _ (fun k h => ho (j k) ((hj k).trans h))
        (fun k h => he (j k) ((hj k).trans h))) (by
      rcases hguard with hg | hg
      · exact Or.inl ((hj root).trans hg)
      · refine Or.inr ?_
        show InvT (mask (g := p) (a := m) Ψ)
        rw [hmask]
        exact invT_pull j e hmj _ hg)
  have hright := h₂ root m aQ (hsum.symm ▸ hlo) (hsum.symm ▸ hhi) hz' hmj Φ hΦ hm hmono hguard
  rw [hmask] at hleft
  refine hleft.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hright hR) le_rfl).trans ?_
  rw [mul_add, ← mul_assoc, add_assoc]
  exact add_le_add le_rfl hW

private theorem shift_comp {n m s u v : ℕ} (h : u + m ≤ n) (k : v + s ≤ m) :
    shift (show u + v + s ≤ n by omega) = shift h ∘ shift k := by
  funext i
  exact Fin.ext (Nat.add_assoc _ _ _)

private theorem shift_inj {n s u : ℕ} (hu : u + s ≤ n) : Function.Injective (shift hu) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

variable {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ}

/-- The shape of the target after the pruning statement: a tolerance, then constants, then
the entry standing bundle. -/
private def Along (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (Cb CopAbs rowLoss rowDecay rowWindow rowPower
    rowWidth : ℝ) (p : ℝ → ℕ → ℝ≥0 → Prop) : Prop :=
  ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T → p C L β

private theorem along_map {p r : ℝ → ℕ → ℝ≥0 → Prop}
    (h : Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth p) (N : ℕ)
    (hr : ∀ (C : ℝ) (L : ℕ) (β : ℝ≥0), 0 < C → N ≤ L → 0 < flowLambda L β → flowLambda L β ≤ 1 →
      (∃ T, EntryHistory L δ M c₀ K K' T ∧ (β : ℝ≥0∞) < criticalIntensity L ∧
        entryS0 L ≤ flowTime L β ∧ flowTime L β ≤ T) → p C L β → r C L β) :
    Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth r := by
  obtain ⟨τ₀, hτ₀, h⟩ := h
  refine ⟨τ₀, hτ₀, fun τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop Cprofile Cmark
    Cform c1 c2 c3 c4 c5 c6 c7 c8 => ?_⟩
  obtain ⟨C, hC, L₀, hL⟩ := h τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop Cprofile
    Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8
  refine ⟨C, hC, max (max L₀ N) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL' T H β hb hl hT
  simp only [max_le_iff] at hL'
  obtain ⟨hlam, hlam'⟩ := Auxiliary242.lambda_le_one hL'.2.1 hL'.2.2 H.1 hb hl hT
  exact hr C L β hC hL'.1.2 hlam hlam' ⟨T, H.1, hb, hl, hT⟩ (hL L hL'.1.1 T H β hb hl hT)

private theorem along_triv {r : ℝ → ℕ → ℝ≥0 → Prop} (N : ℕ)
    (hr : ∀ (C : ℝ) (L : ℕ) (β : ℝ≥0), N ≤ L → 0 < flowLambda L β → flowLambda L β ≤ 1 →
      (∃ T, EntryHistory L δ M c₀ K K' T ∧ (β : ℝ≥0∞) < criticalIntensity L ∧
        entryS0 L ≤ flowTime L β ∧ flowTime L β ≤ T) → 0 < C → r C L β) :
    Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth r := by
  refine ⟨1, one_pos, fun τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop Cprofile Cmark
    Cform c1 c2 c3 c4 c5 c6 c7 c8 => ?_⟩
  refine ⟨1, one_pos, max N (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL' T H β hb hl hT
  simp only [max_le_iff] at hL'
  obtain ⟨hlam, hlam'⟩ := Auxiliary242.lambda_le_one hL'.2.1 hL'.2.2 H.1 hb hl hT
  exact hr 1 L β hL'.1 hlam hlam' ⟨T, H.1, hb, hl, hT⟩ one_pos

private theorem along_combine {p q r : ℝ → ℕ → ℝ≥0 → Prop}
    (hp : Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth p)
    (hq : Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth q)
    (hr : ∀ (C D : ℝ) (L : ℕ) (β : ℝ≥0), 0 < flowLambda L β → flowLambda L β ≤ 1 → p C L β → q D L β →
      r (C + D) L β) :
    Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth r := by
  obtain ⟨τ₁, hτ₁, h₁⟩ := hp
  obtain ⟨τ₂, hτ₂, h₂⟩ := hq
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop
    Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8 => ?_⟩
  obtain ⟨C, hC, L₁, hL₁⟩ := h₁ τe h1 (h2.trans (min_le_left _ _)) Klook po1 po2 po3 po4 Re ae r1
    r2 r3 CI Cweak Cop Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8
  obtain ⟨D, hD, L₂, hL₂⟩ := h₂ τe h1 (h2.trans (min_le_right _ _)) Klook po1 po2 po3 po4 Re ae r1
    r2 r3 CI Cweak Cop Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8
  refine ⟨C + D, add_pos hC hD, max (max L₁ L₂) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL' T H β hb hl hT
  simp only [max_le_iff] at hL'
  obtain ⟨hlam, hlam'⟩ := Auxiliary242.lambda_le_one hL'.2.1 hL'.2.2 H.1 hb hl hT
  exact hr C D L β hlam hlam' (hL₁ L hL'.1.1 T H β hb hl hT) (hL₂ L hL'.1.2 T H β hb hl hT)

private theorem exists_lower {I : Type} [Finite I] (f : I → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ τ > (0 : ℝ), ∀ i, τ ≤ f i := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨1, one_pos, fun i => (hI.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- There are finitely many choices of root and allocation of at most four marks. -/
private theorem along_uniform {I : Type} [Finite I] {p : I → ℝ → ℕ → ℝ≥0 → Prop}
    (mono : ∀ (x : I) (C D : ℝ) (L : ℕ) (β : ℝ≥0), 0 < flowLambda L β → C ≤ D → p x C L β → p x D L β)
    (h : ∀ x, Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth (p x)) :
    Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
      (fun C L β => ∀ x, p x C L β) := by
  have := Fintype.ofFinite I
  choose τ hτ hall using h
  obtain ⟨τ₀, hτ₀, hle⟩ := exists_lower τ hτ
  refine ⟨τ₀, hτ₀, fun τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop Cprofile Cmark
    Cform c1 c2 c3 c4 c5 c6 c7 c8 => ?_⟩
  choose C hC N hN using fun x => hall x τe h1 (h2.trans (hle x)) Klook po1 po2 po3 po4 Re ae r1 r2
    r3 CI Cweak Cop Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8
  have hn : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨(∑ i, C i) + 1, by positivity, max (Finset.univ.sup N) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T H β hb hl ht x
  simp only [max_le_iff] at hL
  have hle' : N x ≤ L := (Finset.le_sup (f := N) (Finset.mem_univ x)).trans hL.1
  obtain ⟨hlam, _⟩ := Auxiliary242.lambda_le_one hL.2.1 hL.2.2 H.1 hb hl ht
  exact mono x (C x) _ L β hlam ((Finset.single_le_sum (f := C)
    (fun i _ => (hC i).le) (Finset.mem_univ x)).trans (le_add_of_nonneg_right zero_le_one))
    (hN x L hle' T H β hb hl ht)

/-- The pruning bound at fixed Γ, P: the graph shift by u inside a path of n+1 positions. -/
private def Bound (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (Cb CopAbs rowLoss rowDecay rowWindow rowPower
    rowWidth : ℝ) (Γ P : ℝ) {n s u : ℕ} (hu : u + s ≤ n) : Prop :=
  Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth fun C L β =>
    ∀ b, Prune L β Γ (path n b) (path s (col u b))
      (shift (show u + (s+1) ≤ n+1 by omega)) (shift hu)
      (flowLambda L β ^ (-5 * Γ * ((n : ℝ) - s))) (C * flowLambda L β ^ P)

private theorem finite_marks (n : ℕ) :
    Finite {x : Fin (n+1) × (Fin (n+1) → ℕ) // 2 ≤ ∑ i, x.2 i ∧ (∑ i, x.2 i) ≤ 4} := by
  let encode (x : {x : Fin (n+1) × (Fin (n+1) → ℕ) // 2 ≤ ∑ i, x.2 i ∧ (∑ i, x.2 i) ≤ 4}) :
      Fin (n+1) × (Fin (n+1) → Fin 5) :=
    (x.val.1, fun i => ⟨x.val.2 i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := x.val.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        x.property.2)⟩)
  refine Finite.of_injective encode ?_
  intro x y he
  apply Subtype.ext
  have hfst := congrArg Prod.fst he
  refine Prod.ext hfst (funext fun i => ?_)
  exact congrArg (fun z => (z.2 i).val) he

private abbrev bad {n : ℕ} (L : ℕ) (β : ℝ≥0) (Γ : ℝ)
    (A : Fin (n+1) → Finset (Fin 6 → ℤ)) : Prop :=
  let lam := flowLambda L β
  (∃ i, lam ^ (-Γ) < normalizedVolume L β (A i)) ∨
  (∃ i, lam ^ (-3 * Γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
  ∃ j : Fin n, ENNReal.ofReal (flowG L β * chiReal L β * lam ^ (-Γ)) <
    mergeRate L (A j.castSucc) (A j.succ)

private def tailBound (Γ P : ℝ) {n : ℕ} (r : Fin (n+1)) (a : Fin (n+1) → ℕ)
    (L : ℕ) (β : ℝ≥0) (C : ℝ) : Prop :=
  ∀ b : Bool,
    exposureJo L β (path n b) r a (withCutoff L β (path n b) a Γ
      fun _ A _ _ => if bad L β Γ A then 1 else 0) ≤ C * flowLambda L β ^ P

private theorem tail_mono (Γ P : ℝ) {n : ℕ} (r : Fin (n+1)) (a : Fin (n+1) → ℕ)
    (L : ℕ) (β : ℝ≥0) (C D : ℝ) (h : C ≤ D) (ht : tailBound Γ P r a L β C)
    (hlam : 0 < flowLambda L β) :
    tailBound Γ P r a L β D :=
  fun b => (ht b).trans (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hlam _).le)

private theorem uncap {n : ℕ} {L : ℕ} {β : ℝ≥0} {Γ P C : ℝ} {b : Bool}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {r : Fin (n+1)} {a : Fin (n+1) → ℕ} (ht : tailBound Γ P r a L β C)
    (F : LabelledTest (path n b) a) (hF : ∀ η A ℓ v, F η A ℓ v ≤ 1)
    (hi : Ex.Internal (g := path n b) (a := a) F) (i : Fin (n+1)) (X : ℝ)
    (hcap : exposureJo L β (path n b) r a (withCutoff L β (path n b) a Γ
      fun η A ℓ v => if normalizedVolume L β (A i) ≤ flowLambda L β ^ (-Γ) ∧
        attachRate L β 1 (A i) ≤ flowLambda L β ^ (-3 * Γ) then F η A ℓ v else 0) ≤ X) :
    exposureJo L β (path n b) r a (withCutoff L β (path n b) a Γ F) ≤
      X + C * flowLambda L β ^ P := by
  let cap := fun A : Fin (n+1) → Finset (Fin 6 → ℤ) =>
    normalizedVolume L β (A i) ≤ flowLambda L β ^ (-Γ) ∧
      attachRate L β 1 (A i) ≤ flowLambda L β ^ (-3 * Γ)
  refine (insertCap (b := b) hβ r a Γ F hF hi cap (bad L β Γ)
    (_dc := fun A => instDecidableAnd)
    (_db := fun A => by dsimp only [bad]; infer_instance) ?_).trans
    (add_le_add (by convert hcap) (by convert ht b))
  intro A h
  by_cases hv : normalizedVolume L β (A i) ≤ flowLambda L β ^ (-Γ)
  · exact Or.inr (Or.inl ⟨i, (lt_of_not_ge fun ha => h ⟨hv, ha⟩).trans_le (le_max_left _ _)⟩)
  · exact Or.inl ⟨i, lt_of_not_ge hv⟩

/-- Increase the requested error power by 5Γ in the induction hypothesis, so that
the new leaf factor exactly cancels the increase. -/
private theorem iterate {Γ : ℝ}
    (step : ∀ m t : ℕ, 1 ≤ m → ∀ (ht : t + m ≤ m + 1) (P : ℝ),
      Bound δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth Γ P ht)
    (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (P : ℝ) :
    Bound δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth Γ P hu := by
  induction n generalizing u P with
  | zero => omega
  | succ m ih =>
    rcases (show s = m + 1 ∨ s ≤ m by omega) with he | hsm
    · subst s
      have hu0 : u = 0 := by omega
      subst u
      refine along_triv 0 ?_
      intro C L β _ hlam _ _ _ b
      have hid (k : ℕ) : shift (show 0 + k ≤ k by omega) = id :=
        funext fun i => Fin.ext (Nat.zero_add _)
      have hc0 : col 0 b = b := by cases b <;> rfl
      rw [show -5 * Γ * (((m+1 : ℕ) : ℝ) - ((m+1 : ℕ) : ℝ)) = 0 by ring, Real.rpow_zero]
      cases b <;>
      exact prune_congr (hid _).symm (hid _).symm
        (prune_id _ _ _ _ _ (by have := Real.rpow_pos_of_pos hlam P; positivity))
    · obtain ⟨t, v, ht, hv, rfl⟩ :
          ∃ t v, t + m ≤ m + 1 ∧ v + s ≤ m ∧ u = t + v := by
        cases u with
        | zero => exact ⟨0, 0, by omega, by omega, rfl⟩
        | succ k => exact ⟨1, k, by omega, by omega, by omega⟩
      have h₁ := step m t (by omega) ht P
      have h₂ := ih v hv (P + 5 * Γ)
      refine along_combine h₂ h₁ ?_
      intro D C L β hlam hlam' h₂' h₁' b
      have ht' : t + (m+1) ≤ m+1+1 := by omega
      have hv' : v + (s+1) ≤ m+1 := by omega
      have h₂'' := h₂' (col t b)
      have h₁'' := h₁' b
      rw [col_add, show -5 * Γ * (((m+1 : ℕ) : ℝ) - s) =
          -5 * Γ * (((m+1 : ℕ) : ℝ) - m) + -5 * Γ * ((m : ℝ) - s) by ring,
        Real.rpow_add hlam]
      have ptr := prune_trans h₁'' h₂'' (shift_inj ht') (by
          intro i
          change col (v + i.val) (col t b) = col i.val (col v (col t b))
          exact col_add _ _ _) (Real.rpow_pos_of_pos hlam _).le
          (W := (D + C) * flowLambda L β ^ P) (by
        rw [mul_left_comm, ← Real.rpow_add hlam, add_mul]
        push_cast
        rw [show -5 * Γ * ((m : ℝ) + 1 - m) + (P + 5 * Γ) = P by ring])
      exact prune_congr (shift_comp ht' hv').symm (shift_comp ht hv).symm ptr

end V2.OddFirstPathSubpathBound

open V2.OddFirstPathSubpathBound

set_option linter.unusedVariables false in
/-- The root is in the retained subpath and the test is pulled back along it. Odd positions can supply
their internal bonds. Even positions supply their sets and labels.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation.
Pullback along a parity-preserving embedding preserves both. -/
theorem odd_first_path_subpath_bound_of_inputs_v2
    (h_cluster_graph_truncation_bounds : ∀ (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        let onCycle := fun j => Relation.ReflTransGen
          (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)
        let full := exposureG L β (graph (fun _ => false)) root a
          (withCutoff L β (graph (fun _ => false)) a γ fun _ _ _ _ => 1)
        let rawG := exposureSum L β (graph (fun _ => false)) root
          (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let rawJo := fun odd => exposureSum L β (graph odd) root
          (fun ω A => (∀ i ∈ (graph odd).parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
            ∀ i ∈ (graph odd).parityClass false,
              (A i : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some i)))
          (fun ω A i => if odd i then ω none else closeAt ((graph odd).oddUnion A) (ω (some i))) a
          (fun _ _ _ _ => 1)
        rawG < ⊤ ∧
        exposureG L β (graph (fun _ => false)) root a (event (fun _ => false)) ≤ C * lam ^ P ∧
        (∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          rawJo odd < ⊤ ∧ exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P) ∧
        ((∃ j, onCycle j) → full ≤ C * lam ^ (1 - 30 * s * γ)) ∧
        ((∀ j, onCycle j) → v + 1 ≤ s → full ≤ C * lam ^ (1 + 1 / 2000 - 30 * s * γ)))
    (h_odd_first_path_single_leaf_bound : ∀ (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (hn : n = s + 1) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / 10)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
     ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let q := ContactGraph.path s ((u % 2 == 1) != oddStart)
        let embed : Fin q.n → Fin g.n := fun i => ⟨u + i, by
          have hi := i.isLt
          change i.val < s + 1 at hi
          change u + i.val < n + 1
          omega⟩
        let edge : Fin q.m → Fin g.m := fun e => ⟨u + e, by
          have he := e.isLt
          change e.val < s at he
          change u + e.val < n
          omega⟩
        ∀ (root : Fin q.n) (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ),
          2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
          (∀ i, i ∉ Set.range embed → a i = 0) →
        ∀ ha : (∀ j, a (embed j) = aQ j),
        ∀ Φ : LabelledTest q aQ,
          (∀ η A ℓ v, Φ η A ℓ v ≤ 1) →
          (∀ A ℓ v, Measurable fun η => Φ η A ℓ v) →
          (∀ η A A' ℓ v,
            (∀ j, q.odd j = true → A j = A' j) →
            (∀ j, q.odd j = false → A j ⊆ A' j) →
            Φ η A ℓ v ≤ Φ η A' ℓ v) →
        let test : LabelledTest q aQ := fun η A ℓ v =>
          Φ (fun j e => if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v
        let lifted : LabelledTest g a := fun η A ℓ v =>
          test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
            (fun j t => v (embed j) (Fin.cast (ha j).symm t))
        let neighbour : Fin g.n := if u = 0 then embed (Fin.last s) else embed ⟨0, Nat.zero_lt_succ s⟩
        let cap := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
          normalizedVolume L β (A neighbour) ≤ lam ^ (-Γ) ∧
            attachRate L β 1 (A neighbour) ≤ lam ^ (-3 * Γ)
        let Inv := fun (H : LabelledTest q aQ) => ∀ (z : Fin 6 → ℤ) (η : Fin q.n → Bond → Bool)
            (A : Fin q.n → Finset (Fin 6 → ℤ)) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (i : Fin q.n) → Fin (aQ i) → Fin 6 → ℤ),
          H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
            (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
        ((q.odd root = true ∨ g.odd neighbour = true ∨ embed root = neighbour ∨ Inv test) →
          exposureJo L β g (embed root) a
            (withCutoff L β g a Γ fun η A ℓ v => if cap A then lifted η A ℓ v else 0) ≤
            lam ^ (-5 * Γ) * exposureJo L β q root aQ (withCutoff L β q aQ Γ test)) ∧
        (∀ (B S : Finset (Fin 6 → ℤ)), B ⊆ S →
          normalizedVolume L β B ≤ lam ^ (-Γ) → attachRate L β 1 B ≤ lam ^ (-3 * Γ) →
          (∑ x ∈ B, ∑' y : Fin 6 → ℤ,
            if y ∉ S then ENNReal.ofReal (interaction L (x - y)) *
              percolationMeasure L β
                {ω | ENNReal.ofReal (lam ^ Γ * zetaReal L β) ≤
                  ((clusterOff S ω y).encard : ℝ≥0∞)}
            else 0) ≤ ENNReal.ofReal
              (G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B) ∧
          G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B ≤
            G * χ * lam ^ (-5 * Γ)) ∧
        (∀ (U B D : Finset (Fin 6 → ℤ)), Disjoint U B → Disjoint U D → Disjoint B D →
          let π := fun (S H : Finset (Fin 6 → ℤ)) =>
            percolationMeasure L β {ω | (H : Set (Fin 6 → ℤ)) ∈ clustersOff S ω}
          π U D * π (U ∪ D) B = π U B * π (U ∪ B) D))
    (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (Γ P : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / 10)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let q := ContactGraph.path s ((u % 2 == 1) != oddStart)
        let embed : Fin q.n → Fin g.n := fun i => ⟨u + i, by
          have hi := i.isLt
          change i.val < s + 1 at hi
          change u + i.val < n + 1
          omega⟩
        let edge : Fin q.m → Fin g.m := fun e => ⟨u + e, by
          have he := e.isLt
          change e.val < s at he
          change u + e.val < n
          omega⟩
        ∀ (root : Fin q.n) (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ),
          2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
          (∀ i, i ∉ Set.range embed → a i = 0) →
        ∀ ha : (∀ j, a (embed j) = aQ j),
        ∀ Φ : LabelledTest q aQ,
          (∀ η A ℓ v, Φ η A ℓ v ≤ 1) →
          (∀ A ℓ v, Measurable fun η => Φ η A ℓ v) →
          (∀ η A A' ℓ v,
            (∀ j, q.odd j = true → A j = A' j) →
            (∀ j, q.odd j = false → A j ⊆ A' j) →
            Φ η A ℓ v ≤ Φ η A' ℓ v) →
        let test : LabelledTest q aQ := fun η A ℓ v =>
          Φ (fun j e => if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v
        let lifted : LabelledTest g a := fun η A ℓ v =>
          test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
            (fun j t => v (embed j) (Fin.cast (ha j).symm t))
        let Inv := fun (H : LabelledTest q aQ) => ∀ (z : Fin 6 → ℤ) (η : Fin q.n → Bond → Bool)
            (A : Fin q.n → Finset (Fin 6 → ℤ)) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (i : Fin q.n) → Fin (aQ i) → Fin 6 → ℤ),
          H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
            (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
        (q.odd root = true ∨ Inv test) →
        exposureJo L β g (embed root) a (withCutoff L β g a Γ lifted) ≤
          lam ^ (-5 * Γ * ((n : ℝ) - s)) *
            exposureJo L β q root aQ (withCutoff L β q aQ Γ test) + C * lam ^ P := by
  have step : ∀ m t : ℕ, 1 ≤ m → ∀ (ht : t + m ≤ m + 1) (p : ℝ),
      Bound δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth Γ p ht := by
    intro m t hm ht p
    obtain ⟨N, hN⟩ := h_odd_first_path_single_leaf_bound (m+1) m t hm ht rfl Γ hΓ hΓmax
      δ M c₀ K K' hc₀ hc₀1
    -- Truncation takes a positive exponent even when the requested power is negative.
    have hQ : 0 < max p 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have : Finite {x : Fin (m+1+1) × (Fin (m+1+1) → ℕ) // 2 ≤ ∑ i, x.2 i ∧ (∑ i, x.2 i) ≤ 4} :=
      finite_marks (m+1)
    have htail : ∀ x : {x : Fin (m+1+1) × (Fin (m+1+1) → ℕ) //
        2 ≤ ∑ i, x.2 i ∧ (∑ i, x.2 i) ≤ 4},
        Along δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
          fun C L β => tailBound Γ (max p 1) x.1.1 x.1.2 L β C := by
      intro x
      obtain ⟨τ₀, hτ₀, hT⟩ := h_cluster_graph_truncation_bounds (m+1+1) (m+1)
        (Nat.succ_pos _) Fin.castSucc Fin.succ x.1.1
        (fun j he => by have := congrArg Fin.val he; simp at this)
        (Auxiliary164.conn_of_hg (ContactGraph.path (m+1) false) (Or.inr ⟨_, _, rfl⟩))
        x.1.2 x.2.1 x.2.2 Γ (max p 1) hΓ hQ Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
        rowLoss rowDecay rowWindow rowPower rowWidth
      refine ⟨τ₀, hτ₀, fun τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop Cprofile
        Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8 => ?_⟩
      obtain ⟨C, hC, R, hR⟩ := hT τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop
        Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8
      refine ⟨C, hC, R, ?_⟩
      intro L hL T H β hb hl hT' b
      exact ((hR L hL T H β hb hl hT').2.2.1 (ContactGraph.path (m+1) b).odd
        (path_odd _ b) (path_degree _)).2
    have htl := along_uniform (p := fun (x : {x : Fin (m+1+1) × (Fin (m+1+1) → ℕ) //
        2 ≤ ∑ i, x.2 i ∧ (∑ i, x.2 i) ≤ 4}) (C : ℝ) (L : ℕ) (β : ℝ≥0) =>
        tailBound Γ (max p 1) x.1.1 x.1.2 L β C)
      (fun _ C D L β hlam hCD ht => tail_mono _ _ _ _ _ _ _ _ hCD ht hlam) htail
    refine along_map htl N ?_
    intro C L β hC hNL hlam hlam' hctx hbad b root a aQ h1 h2 hz ha Φ hΦ hmΦ hmono
    obtain ⟨T, H, hb, hl, hT⟩ := hctx
    let f := shift (show t + (m+1) ≤ m+1+1 by omega)
    dsimp only
    intro hguard
    have hleaf := (hN L hNL T H β hb hl hT b root a aQ h1 h2 hz ha Φ hΦ hmΦ hmono).1
      (hguard.elim Or.inl fun hi => Or.inr (Or.inr (Or.inr hi)))
    rw [show (((m+1 : ℕ) : ℝ) - m) = 1 by push_cast; ring, mul_one]
    refine (uncap (b := b) hb (hbad ⟨(f root, a), h1, h2⟩) _ (fun _ _ _ _ => hΦ _ _ _ _)
      (pull_internal (g := ContactGraph.path (m+1) b) (q := ContactGraph.path m (col t b))
        (a := a) (aQ := aQ) f (shift ht) ha Φ)
      (if t = 0 then f (Fin.last m) else f 0) _ hleaf).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hlam hlam' (le_max_left _ _)) hC.le)
  obtain ⟨τ₀, hτ₀, h⟩ := iterate step n s u hs hu P
  refine ⟨τ₀, hτ₀, fun τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop Cprofile
    Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8 => ?_⟩
  obtain ⟨C, hC, L₀, hL⟩ := h τe h1 h2 Klook po1 po2 po3 po4 Re ae r1 r2 r3 CI Cweak Cop
    Cprofile Cmark Cform c1 c2 c3 c4 c5 c6 c7 c8
  exact ⟨C, hC, L₀, fun L hL' T H β hb hl hT => hL L hL' T H β hb hl hT⟩

end Z6
