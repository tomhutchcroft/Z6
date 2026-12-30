module

public import Mathlib
public import Z6.Evolution.AttachmentNormalizationAux
public import Z6.Evolution.GeneratorAux
public import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
public import Z6.Proofs.MomentGenerator
import Z6.Proofs.TwiceVolumeMarkedRatioFlowAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Finite merger identities for the volume forcing
eq:volume-forcing
-/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary820
/-- Block interaction `W(A,B)`. -/
def blockW {V : Type*} (J : Sym2 V → ℝ) (A B : Finset V) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
theorem blockW_symm {V : Type*} (J : Sym2 V → ℝ) (A B : Finset V) :
    blockW J A B = blockW J B A := by
  unfold blockW
  rw [Finset.sum_comm]
  simp_rw [Sym2.eq_swap (a := _) (b := _)]
theorem blockW_union_left {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ) {X Y : Finset V}
    (h : Disjoint X Y) (C : Finset V) :
    blockW J (X ∪ Y) C = blockW J X C + blockW J Y C := by
  unfold blockW
  rw [Finset.sum_union h]
/-- The ordered-pair sum `∑_(A ≠ B) a² b W(A,B)` over a family of blocks. -/
noncomputable def pairSum {V : Type*} (J : Sym2 V → ℝ) (s : Finset (Finset V)) : ℝ :=
  ∑ p ∈ s.offDiag, ((p.1.card : ℝ) ^ 2 * (p.2.card : ℝ)) * blockW J p.1 p.2
theorem pairSum_insert {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ) {s : Finset (Finset V)}
    {a : Finset V} (ha : a ∉ s) :
    pairSum J (insert a s) = pairSum J s + ∑ c ∈ s,
      (((a.card : ℝ) ^ 2 * (c.card : ℝ)) * blockW J a c +
        ((c.card : ℝ) ^ 2 * (a.card : ℝ)) * blockW J c a) := by
  unfold pairSum
  rw [Finset.offDiag_insert ha, Finset.sum_union, Finset.sum_union, Finset.sum_product,
    Finset.sum_product, Finset.sum_add_distrib]
  · simp only [Finset.sum_singleton]
    ring
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_product, Finset.mem_offDiag,
      Finset.mem_singleton] at hp hp'
    grind
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_product, Finset.mem_singleton] at hp hp'
    grind

/-- One merger of two blocks changes the ordered-pair sum by the removed own-pair terms and the
third-block increments of the source. -/
theorem pairSum_merge {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ) {π : Finset (Finset V)}
    (hπ : (π : Set (Finset V)).PairwiseDisjoint id) (hne0 : ∅ ∉ π) {A₁ A₂ : Finset V}
    (h₁ : A₁ ∈ π) (h₂ : A₂ ∈ π) (hne : A₁ ≠ A₂) :
    pairSum J (insert (A₁ ∪ A₂) ((π.erase A₁).erase A₂)) - pairSum J π =
      -(((A₁.card : ℝ) ^ 2 * A₂.card + (A₂.card : ℝ) ^ 2 * A₁.card) * blockW J A₁ A₂) +
      ∑ C ∈ (π.erase A₁).erase A₂,
        (((2 * A₁.card * A₂.card + (A₂.card : ℝ) ^ 2) * C.card * blockW J A₁ C) +
          ((2 * A₁.card * A₂.card + (A₁.card : ℝ) ^ 2) * C.card * blockW J A₂ C) +
          ((C.card : ℝ) ^ 2 * A₂.card * blockW J A₁ C) +
          ((C.card : ℝ) ^ 2 * A₁.card * blockW J A₂ C)) := by
  let s₀ := (π.erase A₁).erase A₂
  let f (A C : Finset V) := ((A.card : ℝ)^2 * C.card) * blockW J A C +
    ((C.card : ℝ)^2 * A.card) * blockW J C A
  let inc (C : Finset V) :=
    ((2 * (A₁.card : ℝ) * A₂.card + (A₂.card : ℝ)^2) * C.card * blockW J A₁ C) +
      ((2 * (A₁.card : ℝ) * A₂.card + (A₁.card : ℝ)^2) * C.card * blockW J A₂ C) +
      ((C.card : ℝ)^2 * A₂.card * blockW J A₁ C) + ((C.card : ℝ)^2 * A₁.card * blockW J A₂ C)
  have hmem C : C ∈ s₀ ↔ C ∈ π ∧ C ≠ A₁ ∧ C ≠ A₂ := by
    simp only [s₀, Finset.mem_erase]; tauto
  have h2s : A₂ ∉ s₀ := fun h => ((hmem _).1 h).2.2 rfl
  have h1s : A₁ ∉ insert A₂ s₀ := by
    intro h
    exact (Finset.mem_insert.mp h).elim hne (fun hh => ((hmem _).mp hh).2.1 rfl)
  have hπeq : π = insert A₁ (insert A₂ s₀) := by
    ext C
    simp only [Finset.mem_insert, hmem]
    grind
  have hd : Disjoint A₁ A₂ := hπ h₁ h₂ hne
  have hu : A₁ ∪ A₂ ∉ s₀ := by
    intro h
    have hC := (hmem _).1 h
    have hdis := hπ h₁ hC.1 hC.2.1.symm
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (fun e => hne0 (e ▸ h₁))
    exact Finset.disjoint_left.mp hdis hx (Finset.mem_union_left _ hx)
  have hcard : ((A₁ ∪ A₂).card : ℝ) = A₁.card + A₂.card := by
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add]
  have hinc : (∑ C ∈ s₀, f (A₁ ∪ A₂) C) = (∑ C ∈ s₀, f A₁ C) +
      (∑ C ∈ s₀, f A₂ C) + ∑ C ∈ s₀, inc C := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    dsimp only [f, inc]
    rw [hcard, blockW_symm J C (A₁ ∪ A₂), blockW_union_left J hd,
      blockW_symm J C A₁, blockW_symm J C A₂]
    ring
  have hown : f A₁ A₂ = ((A₁.card : ℝ)^2 * A₂.card + (A₂.card : ℝ)^2 * A₁.card) * blockW J A₁ A₂ := by
    dsimp only [f]
    rw [blockW_symm J A₂ A₁, add_mul]
  change pairSum J (insert (A₁ ∪ A₂) s₀) - pairSum J π = _ + ∑ C ∈ s₀, inc C
  rw [← hown]
  conv_lhs => rw [hπeq]
  rw [pairSum_insert J hu, pairSum_insert J h1s, pairSum_insert J h2s, Finset.sum_insert h2s]
  change (pairSum J s₀ + ∑ C ∈ s₀, f (A₁ ∪ A₂) C) -
    ((pairSum J s₀ + ∑ C ∈ s₀, f A₂ C) + (f A₁ A₂ + ∑ C ∈ s₀, f A₁ C)) = _
  rw [hinc]
  ring
private theorem sum_offDiag_erase {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α → ℝ) :
    (∑ p ∈ s.offDiag, f p.1 p.2) = ∑ a ∈ s, ∑ b ∈ s.erase a, f a b := by
  have h : s.offDiag = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp [Finset.mem_offDiag, and_assoc]
  rw [h, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.filter_ne, Finset.sum_filter]
private theorem sum_offDiag_swap {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α → ℝ) :
    (∑ p ∈ s.offDiag, f p.2 p.1) = ∑ p ∈ s.offDiag, f p.1 p.2 := by
  refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simpa [Finset.mem_offDiag, ne_comm, and_left_comm] using hp
  · intro p _ q _ h
    exact Prod.swap_injective h
  · intro p hp
    exact ⟨p.swap, by simpa [Finset.mem_offDiag, ne_comm, and_left_comm] using hp, Prod.swap_swap _⟩
/-- The positive part of the second merger generator, grouped at its middle block. -/
noncomputable def middleRow {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ)
    (π : Finset (Finset V)) (A : Finset V) : ℝ :=
  ∑ B ∈ π.erase A, ∑ C ∈ (π.erase A).erase B,
    blockW J A B * blockW J A C * ((A.card : ℝ) * B.card * C.card + B.card * (C.card : ℝ)^2)
/-- The negative part of the second merger generator from repeated contacts. -/
noncomputable def repeatedRow {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ)
    (π : Finset (Finset V)) (A : Finset V) : ℝ :=
  ∑ B ∈ π.erase A, blockW J A B ^ 2 * ((A.card : ℝ)^2 * B.card)
/-- Collect the increment at the common endpoint, and exchange the two exterior blocks. -/
theorem pairSum_generator {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ)
    (π : Finset (Finset V)) (hπ : (π : Set (Finset V)).PairwiseDisjoint id) (hne : ∅ ∉ π) :
    (1 / 2) * (∑ p ∈ π.offDiag,
      blockW J p.1 p.2 * (pairSum J (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - pairSum J π)) =
      2 * (∑ A ∈ π, middleRow J π A) - ∑ A ∈ π, repeatedRow J π A := by
  let d (A B : Finset V) := blockW J A B ^ 2 * ((A.card : ℝ)^2 * B.card)
  let e (A B C : Finset V) := blockW J A B * blockW J A C *
    (2 * (A.card : ℝ) * B.card * C.card + (B.card : ℝ)^2 * C.card + B.card * (C.card : ℝ)^2)
  let t (A B : Finset V) := ∑ C ∈ (π.erase A).erase B, e A B C
  have hp (p : Finset V × Finset V) (hp : p ∈ π.offDiag) :
      blockW J p.1 p.2 *
          (pairSum J (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - pairSum J π) =
        t p.1 p.2 + t p.2 p.1 - (d p.1 p.2 + d p.2 p.1) := by
    obtain ⟨hA, hB, hAB⟩ := Finset.mem_offDiag.mp hp
    rw [pairSum_merge J hπ hne hA hB hAB]
    unfold t d
    rw [Finset.erase_right_comm (a := p.2) (b := p.1), mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib, blockW_symm J p.2 p.1]
    have hsum : (∑ C ∈ (π.erase p.1).erase p.2,
        blockW J p.1 p.2 *
          ((2 * (p.1.card : ℝ) * p.2.card + (p.2.card : ℝ)^2) * C.card * blockW J p.1 C +
            (2 * (p.1.card : ℝ) * p.2.card + (p.1.card : ℝ)^2) * C.card * blockW J p.2 C +
            (C.card : ℝ)^2 * p.2.card * blockW J p.1 C +
            (C.card : ℝ)^2 * p.1.card * blockW J p.2 C)) =
          ∑ C ∈ (π.erase p.1).erase p.2, (e p.1 p.2 C + e p.2 p.1 C) := by
      refine Finset.sum_congr rfl fun C _ => ?_
      dsimp only [e]
      rw [blockW_symm J p.2 p.1]
      ring
    rw [hsum]
    ring
  have ht (A : Finset V) : (∑ B ∈ π.erase A, t A B) = 2 * middleRow J π A := by
    let S := π.erase A
    let f (B C : Finset V) := blockW J A B * blockW J A C * (B.card * (C.card : ℝ)^2)
    let k (B C : Finset V) := blockW J A B * blockW J A C * ((A.card : ℝ) * B.card * C.card)
    have he (B C : Finset V) : e A B C = 2 * k B C + f B C + f C B := by
      unfold e k f
      ring
    have hm (B C : Finset V) :
        blockW J A B * blockW J A C * ((A.card : ℝ) * B.card * C.card + B.card * (C.card : ℝ)^2) =
          k B C + f B C := by unfold k f; ring
    have hs : (∑ B ∈ S, ∑ C ∈ S.erase B, f C B) = ∑ B ∈ S, ∑ C ∈ S.erase B, f B C := by
      rw [← sum_offDiag_erase S (fun B C => f C B), ← sum_offDiag_erase S f, sum_offDiag_swap]
    change (∑ B ∈ S, ∑ C ∈ S.erase B, e A B C) = _
    dsimp only [S] at hs ⊢
    simp only [middleRow, he, hm, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    ring
  rw [Finset.sum_congr rfl hp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_offDiag_swap]
  rw [sum_offDiag_erase, sum_offDiag_erase]
  simp only [ht, ← Finset.mul_sum, repeatedRow, d]
  ring
/-- The sum of cubes is the unnormalized second volume moment after rerooting. -/
noncomputable def sumCubes {V : Type*} (π : Finset (Finset V)) : ℝ :=
  ∑ A ∈ π, (A.card : ℝ) ^ 3
theorem sumCubes_generator {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ)
    (π : Finset (Finset V)) (hπ : (π : Set (Finset V)).PairwiseDisjoint id) (hne : ∅ ∉ π) :
    (1 / 2) * (∑ p ∈ π.offDiag,
      blockW J p.1 p.2 * (sumCubes (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - sumCubes π)) =
      3 * pairSum J π := by
  let f (A B : Finset V) := ((A.card : ℝ)^2 * B.card) * blockW J A B
  have hgain (p : Finset V × Finset V) (hp : p ∈ π.offDiag) :
      blockW J p.1 p.2 * (sumCubes (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - sumCubes π) =
        3 * (f p.1 p.2 + f p.2 p.1) := by
    obtain ⟨hA, hB, hAB⟩ := Finset.mem_offDiag.mp hp
    have hd : Disjoint p.1 p.2 := hπ hA hB hAB
    have hB' : p.2 ∈ π.erase p.1 := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
    have hu : p.1 ∪ p.2 ∉ (π.erase p.1).erase p.2 := by
      intro h
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp h).2
      have hdis := hπ hA hm (Ne.symm hn)
      have hsub : p.1 ⊆ ∅ := fun a ha =>
        (Finset.disjoint_left.mp hdis ha (Finset.mem_union_left _ ha)).elim
      exact hne (Finset.subset_empty.mp hsub ▸ hA)
    unfold sumCubes f
    rw [Finset.sum_insert hu, Finset.card_union_of_disjoint hd, Nat.cast_add,
      blockW_symm J p.2 p.1]
    have hsum := Finset.sum_erase_add π (fun A : Finset V => (A.card : ℝ)^3) hA
    have hsum' := Finset.sum_erase_add (π.erase p.1) (fun A : Finset V => (A.card : ℝ)^3) hB'
    rw [← hsum, ← hsum']
    ring
  rw [Finset.sum_congr rfl hgain]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, sum_offDiag_swap]
  change _ = 3 * ∑ p ∈ π.offDiag, f p.1 p.2
  ring
private theorem blocks_nonempty {V : Type*} [Fintype V] (π : Setoid V) :
    ∅ ∉ Auxiliary27.blocks π := by
  classical
  intro h
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
  have hxmem := (Auxiliary27.mem_classFinset π x x).mpr (π.iseqv.refl x)
  rw [hx] at hxmem
  exact Finset.notMem_empty x hxmem
private theorem blocks_disjoint {V : Type*} [Fintype V] (π : Setoid V) :
    (Auxiliary27.blocks π : Set (Finset V)).PairwiseDisjoint id := by
  classical
  intro A hA B hB hAB
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hB
  refine Finset.disjoint_left.mpr fun z hx hy => hAB ?_
  exact (Auxiliary27.classFinset_eq_iff π x y).mpr
    (π.iseqv.trans ((Auxiliary27.mem_classFinset π x z).mp hx)
      (π.iseqv.symm ((Auxiliary27.mem_classFinset π y z).mp hy)))
/-- Expectation of a partition observable using the finite product law. -/
noncomputable def finiteExpectation {V : Type*} [Fintype V] [DecidableEq V]
    (J : Sym2 V → ℝ) (f : Finset (Finset V) → ℝ) (b : ℝ) : ℝ :=
  ∑ η, Auxiliary2965.finiteWeight J b η * f (Auxiliary27.partition η)
/-- The finite merger generator acting on a block observable. -/
noncomputable def finiteGenerator {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ)
    (f : Finset (Finset V) → ℝ) (π : Finset (Finset V)) : ℝ :=
  (1 / 2) * ∑ p ∈ π.offDiag,
    blockW J p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
theorem finiteExpectation_continuous {V : Type*} [Fintype V] [DecidableEq V]
    (J : Sym2 V → ℝ) (f : Finset (Finset V) → ℝ) : Continuous (finiteExpectation J f) := by
  unfold finiteExpectation
  apply continuous_finsetSum
  intro η _
  apply Continuous.mul _ continuous_const
  unfold Auxiliary2965.finiteWeight
  apply continuous_finsetProd
  intro e _
  split_ifs <;> fun_prop
theorem finite_volume_derivatives {V : Type*} [Fintype V] [DecidableEq V]
    (J : Sym2 V → ℝ)
    (hgen : ∀ f b, 0 ≤ b →
      HasDerivAt (finiteExpectation J f) (finiteExpectation J (finiteGenerator J f) b) b)
    {b : ℝ} (hb : 0 ≤ b) :
    HasDerivAt (finiteExpectation J sumCubes) (3 * finiteExpectation J (pairSum J) b) b ∧
    HasDerivAt (fun t => 3 * finiteExpectation J (pairSum J) t)
      (finiteExpectation J (fun π => 6 * (∑ A ∈ π, middleRow J π A) -
        3 * (∑ A ∈ π, repeatedRow J π A)) b) b := by
  have hπ (η : Auxiliary27.Bond V → Bool) : (Auxiliary27.partition η : Set (Finset V)).PairwiseDisjoint id := by
    rw [Auxiliary27.partition_eq_blocks]
    exact blocks_disjoint _
  have hne (η : Auxiliary27.Bond V → Bool) : ∅ ∉ Auxiliary27.partition η := by
    rw [Auxiliary27.partition_eq_blocks]
    exact blocks_nonempty _
  constructor
  · apply (hgen sumCubes b hb).congr_deriv
    unfold finiteExpectation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [finiteGenerator, sumCubes_generator J _ (hπ η) (hne η)]
    ring
  · apply ((hgen (pairSum J) b hb).const_mul 3).congr_deriv
    unfold finiteExpectation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [finiteGenerator, pairSum_generator J _ (hπ η) (hne η)]
    ring

open Auxiliary839 (Site Config cut)
open Auxiliary2965 (size restrictedRate)
/-- The root volume observable in a restricted configuration. -/
noncomputable def squareRow (_ : Set Site) (ω : Config) (x : Site) : ℝ≥0∞ :=
  size (cluster ω x) ^ 2
/-- Rooted ordered-pair score with one or two powers of the contact rate. -/
noncomputable def contactRow (L k : ℕ) (D : Set Site) (ω : Config) (x : Site) : ℝ≥0∞ :=
  Auxiliary839.pairSum D ω ω x (fun _ A B => mergeRate L A B ^ (k + 1) * (size A ^ 2 * size B))
/-- Rooted ordered-triple score with its middle block at the root. -/
noncomputable def pathRow (L : ℕ) (D : Set Site) (ω : Config) (x : Site) : ℝ≥0∞ :=
  Auxiliary839.threeSum D ω ω x (fun _ A B C => mergeRate L A B * mergeRate L A C *
    (size A * size B * size C + size B * size C ^ 2))
private abbrev sitesImage {V : Type*} {S : Finset Site} (ρ : V ≃ S) (A : Finset V) : Set Site :=
  (fun v => (ρ v : Site)) '' (A : Set V)
private theorem sitesImage_inj {V : Type*} {S : Finset Site} (ρ : V ≃ S) :
    Function.Injective (sitesImage ρ) := fun _ _ h => Finset.coe_injective
  ((Subtype.val_injective.comp ρ.injective).image_injective h)
private theorem sitesImage_size {V : Type*} {S : Finset Site} (ρ : V ≃ S) (A : Finset V) :
    size (sitesImage ρ A) = A.card := by
  change ((Subtype.val ∘ ρ) '' (A : Set V)).encard.toENNReal = _
  rw [(Subtype.val_injective.comp ρ.injective).encard_image,
    Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
private theorem sitesImage_rate {V : Type*} {S : Finset Site} (L : ℕ) (ρ : V ≃ S)
    (A B : Finset V) : mergeRate L (sitesImage ρ A) (sitesImage ρ B) =
      ENNReal.ofReal (blockW (restrictedRate L ρ) A B) := by
  let f (v : V) := (ρ v : Site)
  have hf : Function.Injective f := Subtype.val_injective.comp ρ.injective
  have he : mergeRate L (sitesImage ρ A) (sitesImage ρ B) = ∑' a : A, ∑' b : B,
      ENNReal.ofReal (interaction L (f b - f a)) := by
    unfold mergeRate
    rw [← (Equiv.Set.image f (A : Set V) hf).tsum_eq]
    refine tsum_congr fun a => ?_
    exact ((Equiv.Set.image f (B : Set V) hf).tsum_eq _).symm
  rw [he]
  rw [Finset.tsum_subtype A (fun a => ∑' b : B, ENNReal.ofReal (interaction L (f b - f a)))]
  have hb (a : V) : (∑' b : B, ENNReal.ofReal (interaction L (f b - f a))) =
      ∑ b ∈ B, ENNReal.ofReal (interaction L (f b - f a)) :=
    Finset.tsum_subtype B (fun b => ENNReal.ofReal (interaction L (f b - f a)))
  simp_rw [hb]
  unfold blockW restrictedRate
  simp only [Sym2.map_mk, Bridge.coe_boxKernel_mk]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Bridge.interaction_nonneg L _)]
  exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_sum_of_nonneg
    (fun b _ => Bridge.interaction_nonneg L (f b - f a))).symm
private theorem labels_sum {V : Type*} [Fintype V] [DecidableEq V] {S : Finset Site}
    (ρ : V ≃ S) (ω : Config) (P : Finset V → Prop) (Q : Set Site → Prop)
    [DecidablePred P] (hP : ∀ A, Q (sitesImage ρ A) ↔ P A) (f : Set Site → ℝ≥0∞) :
    let π := Auxiliary27.partition (fun e => ω (Auxiliary833.Box.liftBond ρ e))
    (∑' B : {B : Set Site // B ∈ clusters (cut S ω) ∧ Q B ∧ B ⊆ (S : Set Site)}, f B) =
      ∑ A ∈ π.filter P, f (sitesImage ρ A) := by
  classical
  intro π
  let η (e : Auxiliary27.Bond V) := ω (Auxiliary833.Box.liftBond ρ e)
  let Y := {B : Set Site // B ∈ clusters (cut S ω) ∧ Q B ∧ B ⊆ (S : Set Site)}
  have hπ : π = Finset.univ.image (Auxiliary27.classFinset (Auxiliary27.components η)) := by
    change Auxiliary27.partition η = _
    ext A
    simp only [Auxiliary27.partition_eq_blocks, Auxiliary27.blocks, Finset.mem_image, Finset.mem_univ, true_and]
  have hcluster (x : V) : cluster (cut S ω) (ρ x) =
      sitesImage ρ (Auxiliary27.classFinset (Auxiliary27.components η) x) :=
    Auxiliary833.Box.cluster_window_finset ρ ω x
  let m : ↥(π.filter P) → Y := fun A =>
    ⟨sitesImage ρ A, by
      obtain ⟨hA, hPA⟩ := Finset.mem_filter.mp A.2
      refine ⟨?_, (hP A).mpr hPA, ?_⟩
      · have hxA : (A : Finset V) ∈ Finset.univ.image (Auxiliary27.classFinset (Auxiliary27.components η)) :=
          hπ ▸ hA
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hxA
        exact ⟨ρ x, (hcluster x).trans (congrArg (sitesImage ρ) hx)⟩
      · rintro _ ⟨a, _, rfl⟩
        exact (ρ a).2⟩
  have hi : Function.Injective m := fun a b h => Subtype.ext
    (sitesImage_inj ρ (congrArg Subtype.val h))
  have hs : Function.Surjective m := by
    rintro ⟨B, ⟨x, hx⟩, hQ, hS⟩
    have hxS := hS (hx ▸ mem_cluster_self (cut ↑S ω) x)
    let v := ρ.symm ⟨x, hxS⟩
    have hv : (ρ v : Site) = x := by simp [v]
    let A := Auxiliary27.classFinset (Auxiliary27.components η) v
    have hA : sitesImage ρ A = B := by rw [← hcluster v, hv, hx]
    have hAP : A ∈ π.filter P := by
      refine Finset.mem_filter.mpr ⟨?_, (hP A).mp (hA.symm ▸ hQ)⟩
      rw [hπ]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    exact ⟨⟨A, hAP⟩, Subtype.ext hA⟩
  let e := Equiv.ofBijective m ⟨hi, hs⟩
  rw [← e.tsum_eq, tsum_fintype]
  exact Finset.sum_coe_sort (π.filter P) (fun A => f (sitesImage ρ A))
private theorem rooted_sum_real {V : Type*} [Fintype V] (π : Setoid V)
    (f : Finset V → ℝ) : (∑ A ∈ Auxiliary27.blocks π, f A) =
      ∑ x : V, f (Auxiliary27.classFinset π x) / ((Auxiliary27.classFinset π x).card : ℝ) := by
  classical
  let C := Auxiliary27.classFinset π
  have h (x : V) : (Finset.univ.filter fun y => C y = C x) = C x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C, Auxiliary27.classFinset_eq_iff,
      Auxiliary27.mem_classFinset]
    exact ⟨π.iseqv.symm, π.iseqv.symm⟩
  unfold Auxiliary27.blocks
  refine Finset.sum_image' _ fun x _ => ?_
  change f (C x) = ∑ y ∈ Finset.univ.filter (fun y => C y = C x), f (C y) / ((C y).card : ℝ)
  rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
    Finset.sum_const, h x, nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
    ⟨x, (Auxiliary27.mem_classFinset π x x).mpr (π.iseqv.refl x)⟩).ne'
/-- Finite pair score before dividing by root-cluster size. -/
noncomputable def contactBlock {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ) (k : ℕ)
    (π : Finset (Finset V)) (A : Finset V) : ℝ :=
  ∑ B ∈ π.erase A, blockW J A B ^ (k + 1) * ((A.card : ℝ)^2 * B.card)
theorem contactBlock_one {V : Type*} [DecidableEq V] (J : Sym2 V → ℝ)
    (π : Finset (Finset V)) : (∑ A ∈ π, contactBlock J 0 π A) = pairSum J π := by
  rw [pairSum, sum_offDiag_erase π (fun A B => ((A.card : ℝ)^2 * B.card) * blockW J A B)]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by
    simp only [Nat.zero_add, pow_one]
    ring
private theorem contactRow_finite {V : Type*} [Fintype V] [DecidableEq V] {S : Finset Site}
    (L k : ℕ) (ρ : V ≃ S) (ω : Config) (x : V) :
    let η : Auxiliary27.Bond V → Bool := fun e => ω (Auxiliary833.Box.liftBond ρ e)
    let π := Auxiliary27.partition η
    let A := Auxiliary27.classFinset (Auxiliary27.components η) x
    (contactRow L k S (cut S ω) (ρ x)).toReal =
      contactBlock (restrictedRate L ρ) k π A / (A.card : ℝ) := by
  classical
  intro η π A
  have hcl : cluster (cut S ω) (ρ x) = sitesImage ρ A := Auxiliary833.Box.cluster_window_finset ρ ω x
  have he (B : Finset V) : sitesImage ρ B ≠ sitesImage ρ A ↔ B ≠ A :=
    not_congr (sitesImage_inj ρ).eq_iff
  unfold contactRow Auxiliary839.pairSum
  rw [hcl, ENNReal.toReal_div, sitesImage_size, ENNReal.toReal_natCast]
  rw [labels_sum ρ ω (· ≠ A) (· ≠ sitesImage ρ A) he
    (fun B => mergeRate L (sitesImage ρ A) B ^ (k + 1) * (size (sitesImage ρ A) ^ 2 * size B))]
  simp only [Finset.filter_ne', contactBlock]
  rw [ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [sitesImage_rate, sitesImage_size, sitesImage_size, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal]
    unfold blockW
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      NNReal.coe_nonneg _
  · intro B _
    rw [sitesImage_rate, sitesImage_size, sitesImage_size]
    finiteness
private theorem pathRow_finite {V : Type*} [Fintype V] [DecidableEq V] {S : Finset Site}
    (L : ℕ) (ρ : V ≃ S) (ω : Config) (x : V) :
    let η : Auxiliary27.Bond V → Bool := fun e => ω (Auxiliary833.Box.liftBond ρ e)
    let π := Auxiliary27.partition η
    let A := Auxiliary27.classFinset (Auxiliary27.components η) x
    (pathRow L S (cut S ω) (ρ x)).toReal =
      middleRow (restrictedRate L ρ) π A / (A.card : ℝ) := by
  classical
  intro η π A
  let J := restrictedRate L ρ
  have hJ (B C : Finset V) : 0 ≤ blockW J B C :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hcl : cluster (cut S ω) (ρ x) = sitesImage ρ A := Auxiliary833.Box.cluster_window_finset ρ ω x
  have he (B C : Finset V) : sitesImage ρ B ≠ sitesImage ρ C ↔ B ≠ C :=
    not_congr (sitesImage_inj ρ).eq_iff
  let f (B C : Set Site) := mergeRate L (sitesImage ρ A) B * mergeRate L (sitesImage ρ A) C *
    (size (sitesImage ρ A) * size B * size C + size B * size C ^ 2)
  have hf (B C : Finset V) : f (sitesImage ρ B) (sitesImage ρ C) =
      ENNReal.ofReal (blockW J A B * blockW J A C *
        ((A.card : ℝ) * B.card * C.card + B.card * (C.card : ℝ)^2)) := by
    simp only [f, sitesImage_rate, sitesImage_size, J]
    change _ = ENNReal.ofReal (blockW J A B * blockW J A C * _)
    rw [ENNReal.ofReal_mul (mul_nonneg (hJ A B) (hJ A C)), ENNReal.ofReal_mul (hJ A B),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    simp only [ENNReal.ofReal_natCast]
    rfl
  unfold pathRow Auxiliary839.threeSum
  rw [hcl, ENNReal.toReal_div, sitesImage_size, ENNReal.toReal_natCast]
  have hsub (B : Set Site) :
      (∑' C : {C : Set Site // C ∈ clusters (cut S ω) ∧ C ≠ sitesImage ρ A ∧ C ≠ B ∧ C ⊆ (S : Set Site)},
        f B C) =
      ∑' C : {C : Set Site // C ∈ clusters (cut S ω) ∧ (C ≠ sitesImage ρ A ∧ C ≠ B) ∧ C ⊆ (S : Set Site)},
        f B C := by
    let e : {C : Set Site // C ∈ clusters (cut S ω) ∧ C ≠ sitesImage ρ A ∧ C ≠ B ∧ C ⊆ (S : Set Site)} ≃
        {C : Set Site // C ∈ clusters (cut S ω) ∧ (C ≠ sitesImage ρ A ∧ C ≠ B) ∧ C ⊆ (S : Set Site)} :=
      Equiv.subtypeEquivRight fun C => by simp only [and_assoc]
    exact e.tsum_eq (fun C => f B C)
  change (∑' B : {B : Set Site // B ∈ clusters (cut S ω) ∧ B ≠ sitesImage ρ A ∧ B ⊆ (S : Set Site)},
    ∑' C : {C : Set Site // C ∈ clusters (cut S ω) ∧ C ≠ sitesImage ρ A ∧ C ≠ B ∧ C ⊆ (S : Set Site)},
      f B C).toReal / A.card = _
  simp_rw [hsub]
  rw [labels_sum ρ ω (· ≠ A) (· ≠ sitesImage ρ A) (fun B => he B A)
    (fun B => ∑' C : {C : Set Site // C ∈ clusters (cut S ω) ∧
      (C ≠ sitesImage ρ A ∧ C ≠ B) ∧ C ⊆ (S : Set Site)}, f B C)]
  have hi (B : Finset V) :
      (∑' C : {C : Set Site // C ∈ clusters (cut S ω) ∧
        (C ≠ sitesImage ρ A ∧ C ≠ sitesImage ρ B) ∧ C ⊆ (S : Set Site)},
        f (sitesImage ρ B) C) =
      ∑ C ∈ (π.erase A).erase B, f (sitesImage ρ B) (sitesImage ρ C) := by
    rw [labels_sum ρ ω (fun C => C ≠ A ∧ C ≠ B) (fun C => C ≠ sitesImage ρ A ∧ C ≠ sitesImage ρ B)
      (fun C => and_congr (he C A) (he C B)) (f (sitesImage ρ B))]
    simp only [← Finset.filter_ne', Finset.filter_filter]
    rfl
  simp_rw [hi, Finset.filter_ne', hf]
  unfold middleRow
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)]
  congr 1
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun C _ => ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (hJ A B) (hJ A C)) (by positivity))

private theorem contact_near {L : ℕ} {A B : Set Site} (h : mergeRate L A B ≠ 0) :
    ∃ b ∈ B, b ∈ Auxiliary839.near L A := by
  classical
  by_contra hn
  push Not at hn
  apply h
  refine tsum_eq_zero_iff.mpr fun a => tsum_eq_zero_iff.mpr fun b => ?_
  rw [interaction_eq_ite]
  split_ifs with hab
  · exact (hn b b.2 ⟨a, a.2, hab.2⟩).elim
  · simp
private theorem sumRates_le_size {L : ℕ} (hL : 1 ≤ L) (ω : Config)
    (P : Set Site → Prop) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0 ∧ P B},
      mergeRate L (cluster ω 0) B) ≤ size (cluster ω 0) := by
  let e : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0 ∧ P B} ↪
      {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0} :=
    ⟨fun B => ⟨B.1, B.2.1, B.2.2.1⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0} => B.1) h)⟩
  calc
    _ ≤ ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, mergeRate L (cluster ω 0) B :=
      tsum_comp_le_tsum_of_injective e.injective _
    _ = ∑' a : cluster ω 0, ∑' b : {b : Site // b ∉ cluster ω 0}, Auxiliary2965.rate L a b := by
      simpa only [mul_one] using Auxiliary818.sum_cluster_edges L (fun _ => 1) ω 0
    _ ≤ ∑' _ : cluster ω 0, (1 : ℝ≥0∞) := tsum_le_tsum fun a => by
      rw [← Auxiliary2965.rate_row L a hL]
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective _
    _ = _ := ENNReal.tsum_set_one _
theorem volume_rows_bound {L : ℕ} (hL : 1 ≤ L) (D : Set Site) {ω σ : Config} (hω : ω ≤ σ) :
    let u := size (Auxiliary839.explored L σ 0)
    squareRow D ω 0 ≤ u^5 ∧ (∀ k ≤ 1, contactRow L k D ω 0 ≤ u^5) ∧ pathRow L D ω 0 ≤ 2 * u^5 := by
  intro u
  let A := cluster ω 0
  have hA : A ⊆ Auxiliary839.explored L σ 0 := (cluster_mono hω 0).trans (Auxiliary839.root_subset_explored L σ 0)
  have ha : size A ≤ u := ENat.toENNReal_le.mpr (Set.encard_le_encard hA)
  have ha₁ : 1 ≤ size A := one_le_encard_cluster ω
  have hu := ha₁.trans ha
  have hs {B : Set Site} (hB : B ∈ clusters ω) (hW : mergeRate L A B ≠ 0) : size B ≤ u := by
    obtain ⟨b, hb, a, ha', hab⟩ := contact_near hW
    obtain ⟨x, rfl⟩ := hB
    rw [← cluster_eq_of_mem hb]
    apply ENat.toENNReal_le.mpr (Set.encard_le_encard ((cluster_mono hω b).trans ?_))
    exact fun z hz => Set.mem_iUnion₂.mpr ⟨b, Or.inr ⟨a, cluster_mono hω 0 ha', hab⟩, hz⟩
  have hw (B : Set Site) : mergeRate L A B ≤ u := by
    by_cases hf : A.Finite
    · apply le_trans _ ha
      simpa only [hf.coe_toFinset, Auxiliary2965.size, hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe] using
        Auxiliary243.mergeRate_le_card hL hf.toFinset B
    · have ht : size A = ⊤ := by simp [Auxiliary2965.size, Set.encard_eq_top hf]
      exact le_top.trans (ht ▸ ha)
  have hdiv {v : ℝ≥0∞} : v / size A ≤ v :=
    ENNReal.div_le_of_le_mul (by simpa using mul_le_mul' (le_refl v) ha₁)
  refine ⟨(pow_le_pow_left' ha 2).trans (pow_le_pow_right₀ hu (by decide)), ?_, ?_⟩
  · intro k hk
    unfold contactRow Auxiliary839.pairSum
    apply hdiv.trans
    refine (tsum_le_tsum (g := fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A ∧ B ⊆ D} =>
      mergeRate L A B * u^4) (fun B => ?_)).trans ?_
    · change mergeRate L A B ^ (k + 1) * (size A ^ 2 * size B) ≤ _
      rw [pow_succ']
      by_cases hz : mergeRate L A B = 0
      · simp [hz]
      · have hpow : mergeRate L A B ^ k ≤ u :=
          (pow_le_pow_left' (hw B) k).trans ((pow_le_pow_right₀ hu hk).trans_eq (pow_one _))
        calc _ ≤ mergeRate L A B * u * (u ^ 2 * u) := by
               gcongr
               exact hs B.2.1 hz
             _ = _ := by ring
    · rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul' ((sumRates_le_size hL ω (· ⊆ D)).trans ha) le_rfl).trans_eq (by ring)
  · unfold pathRow Auxiliary839.threeSum
    apply hdiv.trans
    let P := {B : Set Site // B ∈ clusters ω ∧ B ≠ A ∧ B ⊆ D}
    let Q (B : Set Site) := {C : Set Site // C ∈ clusters ω ∧ C ≠ A ∧ C ≠ B ∧ C ⊆ D}
    have hi (B : P) : (∑' C : Q B, mergeRate L A B * mergeRate L A C *
        (size A * size B * size C + size B * size C ^ 2)) ≤ mergeRate L A B * (2 * u^4) := by
      refine (tsum_le_tsum (g := fun C : Q B => (mergeRate L A B * (2 * u^3)) * mergeRate L A C)
        (fun C => ?_)).trans ?_
      · by_cases hB : mergeRate L A B = 0
        · simp [hB]
        by_cases hC : mergeRate L A C = 0
        · simp [hC]
        have hb := hs B.2.1 hB
        have hc := hs C.2.1 hC
        calc _ ≤ mergeRate L A B * mergeRate L A C * (u * u * u + u * u^2) := by gcongr
             _ = _ := by ring
      · rw [ENNReal.tsum_mul_left]
        exact (mul_le_mul' le_rfl ((sumRates_le_size hL ω (fun C => C ≠ B ∧ C ⊆ D)).trans ha)).trans_eq
          (by ring)
    refine (tsum_le_tsum hi).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul' ((sumRates_le_size hL ω (· ⊆ D)).trans ha) le_rfl).trans_eq (by ring)
private theorem finite_rooted_expectation {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset Site} (L : ℕ) (ρ : V ≃ S) (b : ℝ≥0)
    (F : Finset (Finset V) → Finset V → ℝ) (r : Config → Site → ℝ)
    (hr : ∀ (ω : Config) (x : V),
      let η : Auxiliary27.Bond V → Bool := fun e => ω (Auxiliary833.Box.liftBond ρ e)
      let A := Auxiliary27.classFinset (Auxiliary27.components η) x
      r ω (ρ x) = F (Auxiliary27.partition η) A / (A.card : ℝ)) :
    (∑ x ∈ S, ∫ ω, r ω x ∂percolationMeasure L b) =
      finiteExpectation (restrictedRate L ρ) (fun π => ∑ A ∈ π, F π A) b := by
  classical
  let J := restrictedRate L ρ
  rw [← Finset.sum_coe_sort]
  rw [← Equiv.sum_comp ρ]
  have hr' (x : V) : (∫ ω, r ω (ρ x) ∂percolationMeasure L b) =
      ∑ η : Auxiliary27.Bond V → Bool, Auxiliary2965.finiteWeight J b η *
        (F (Auxiliary27.partition η) (Auxiliary27.classFinset (Auxiliary27.components η) x) /
          ((Auxiliary27.classFinset (Auxiliary27.components η) x).card : ℝ)) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun ω => hr ω x)).trans
      (Auxiliary833.Box.finite_integral L S ρ b (fun η => F (Auxiliary27.partition η)
        (Auxiliary27.classFinset (Auxiliary27.components η) x) / ((Auxiliary27.classFinset (Auxiliary27.components η) x).card : ℝ)))
  simp_rw [hr']
  unfold finiteExpectation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.mul_sum, Auxiliary27.partition_eq_blocks η]
  exact congrArg (Auxiliary2965.finiteWeight J b η * ·) (rooted_sum_real (Auxiliary27.components η) _).symm
theorem finite_box_scores {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset Site} (L : ℕ) (ρ : V ≃ S) (b : ℝ≥0) :
    let J := restrictedRate L ρ
    (∑ x ∈ S, ∫ ω, (squareRow S (cut S ω) x).toReal ∂percolationMeasure L b) =
        finiteExpectation J sumCubes b ∧
    (∀ k, (∑ x ∈ S, ∫ ω, (contactRow L k S (cut S ω) x).toReal ∂percolationMeasure L b) =
        finiteExpectation J (fun π => ∑ A ∈ π, contactBlock J k π A) b) ∧
    (∑ x ∈ S, ∫ ω, (pathRow L S (cut S ω) x).toReal ∂percolationMeasure L b) =
        finiteExpectation J (fun π => ∑ A ∈ π, middleRow J π A) b := by
  intro J
  refine ⟨?_, fun k => ?_, ?_⟩
  · refine finite_rooted_expectation L ρ b (fun _ A => (A.card : ℝ)^3) _ fun ω x => ?_
    dsimp only [squareRow]
    rw [show cluster (cut ↑S ω) (ρ x) = sitesImage ρ (Auxiliary27.classFinset (Auxiliary27.components
      (fun e => ω (Auxiliary833.Box.liftBond ρ e))) x) from Auxiliary833.Box.cluster_window_finset ρ ω x,
      sitesImage_size, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    have hn : (Auxiliary27.classFinset (Auxiliary27.components (fun e => ω (Auxiliary833.Box.liftBond ρ e))) x).Nonempty :=
      ⟨x, (Auxiliary27.mem_classFinset _ x x).mpr ((Auxiliary27.components _).iseqv.refl x)⟩
    field_simp [Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne']
  · exact finite_rooted_expectation L ρ b (contactBlock J k) _ (contactRow_finite L k ρ)
  · exact finite_rooted_expectation L ρ b (middleRow J) _ (pathRow_finite L ρ)
theorem finiteExpectation_linear {V : Type*} [Fintype V] [DecidableEq V] (J : Sym2 V → ℝ)
    (f g : Finset (Finset V) → ℝ) (a c b : ℝ) :
    finiteExpectation J (fun π => a * f π - c * g π) b =
      a * finiteExpectation J f b - c * finiteExpectation J g b := by
  unfold finiteExpectation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun η _ => by ring

abbrev Outside (A : Finset Site) := {x : Site // x ∉ A}
noncomputable def exteriorPair (L : ℕ) (A : Finset Site) (k l : ℕ) (ω : Config) : ℝ≥0∞ :=
  ∑' x : Outside A, ∑' y : Outside A,
    (ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y)) *
      {η | clusterOff A η x ≠ clusterOff A η y}.indicator
        (fun η => size (clusterOff A η x)^k * size (clusterOff A η y)^l) ω
theorem exteriorPair_measurable (L : ℕ) (A : Finset Site) (k l : ℕ) :
    Measurable (exteriorPair L A k l) := Measurable.tsum fun x => Measurable.tsum fun y =>
  measurable_const.mul ((((Auxiliary49.measurable_off_cluster_card A x).pow_const k).mul
    ((Auxiliary49.measurable_off_cluster_card A y).pow_const l)).indicator (Auxiliary47.measurable_off_distinct A x y))
theorem exteriorPair_closeAt (L : ℕ) (A : Finset Site) (k l : ℕ) (ω : Config) :
    exteriorPair L A k l (closeAt A ω) = exteriorPair L A k l ω := by
  have h (x : Outside A) : clusterOff A (closeAt A ω) x = clusterOff A ω x := by
    rw [clusterOff_of_notMem x.2, clusterOff_of_notMem x.2, Auxiliary49.closeAt_idem]
  simp only [exteriorPair, Set.indicator_apply, Set.mem_ofPred_eq, h]
theorem exteriorPair_clusters (L : ℕ) (A : Finset Site) (k l : ℕ) (ω : Config) :
    (∑' B : clustersOff A ω, ∑' C : clustersOff A ω, mergeRate L A B * mergeRate L A C *
      (if B.1 ≠ C.1 then size B.1 ^ k * size C.1 ^ l else 0)) = exteriorPair L A k l ω := by
  classical
  let w (x : Site) := ENNReal.ofReal (attachWeight L A x)
  let d (B C : Set Site) := if B ≠ C then size B ^ k * size C ^ l else 0
  have hsum (g : Set Site → ℝ≥0∞) : (∑' B : clustersOff A ω, mergeRate L A B * g B) =
      ∑' x : Outside A, w x * g (clusterOff A ω x) := by
    simp_rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
    exact (Auxiliary49.tsum_clustersOff_vertices A ω (fun B x => w x * g B)).trans
      (tsum_congr fun x => by rw [clusterOff_of_notMem x.2])
  calc
    _ = ∑' B : clustersOff A ω, mergeRate L A B * ∑' y : Outside A, w y * d B (clusterOff A ω y) := by
      exact tsum_congr fun B => by
        change (∑' C : clustersOff A ω, mergeRate L A B * mergeRate L A C * d B C) = _
        simp_rw [mul_assoc, ENNReal.tsum_mul_left, hsum (d B)]
    _ = _ := by
      rw [hsum (fun B => ∑' y : Outside A, w y * d B (clusterOff A ω y))]
      simp_rw [← ENNReal.tsum_mul_left, exteriorPair, d, w, Set.indicator_apply, Set.mem_ofPred_eq]
      exact tsum_congr fun x => tsum_congr fun y => by split_ifs <;> simp [mul_assoc]
theorem exteriorPair_expectation {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let Q := ∫⁻ ω, exteriorPair L A k l ω ∂percolationMeasure L β
    Q < ⊤ ∧ Q.toReal = (attachMoment L β A k).toReal * (attachMoment L β A l).toReal -
      boundaryDeficit L β A k l := by
  intro Q
  let μ := percolationMeasure L β
  let w (x : Outside A) := ENNReal.ofReal (attachWeight L A x)
  let α (x : Outside A) := w x * offMoment L β A k x
  let δ (y : Outside A) := w y * offMoment L β A l y
  let j (x y : Outside A) := ∫⁻ ω in {ω | clusterOff A ω x ≠ clusterOff A ω y},
    size (clusterOff A ω x)^k * size (clusterOff A ω y)^l ∂μ
  let γ (p : Outside A × Outside A) := (w p.1 * w p.2) * j p.1 p.2
  have hfin (n : ℕ) : attachMoment L β A n ≠ ⊤ :=
    ((Auxiliary49.attachMoment_le hL β A n).trans_lt (ENNReal.mul_lt_top (by finiteness) (volumeMoment_lt_top hβ n))).ne
  have hprod : ∑' p : Outside A × Outside A, α p.1 * δ p.2 ≠ ⊤ := by
    rw [Auxiliary47.tsum_pair_mul]
    exact ENNReal.mul_ne_top (hfin k) (hfin l)
  have hγ (p) : γ p ≤ α p.1 * δ p.2 := by
    have hj : j p.1 p.2 ≤ offMoment L β A k p.1 * offMoment L β A l p.2 := by
      dsimp only [j, μ, size]
      rw [Auxiliary47.offJoint_eq_tsum_tuples, Auxiliary47.offMoment_eq_tsum_tuples, Auxiliary47.offMoment_eq_tsum_tuples,
        ← Auxiliary47.tsum_pair_mul]
      exact tsum_le_tsum fun q => Auxiliary47.marked_tuples_le_product L β A hk hl _ _ q.1 q.2
    dsimp only [γ, α, δ]
    exact (mul_le_mul' le_rfl hj).trans_eq (by ring)
  have hγfin : ∑' p, γ p ≠ ⊤ := ne_top_of_le_ne_top hprod (tsum_le_tsum hγ)
  have he : Q = ∑' p, γ p := by
    let I (x y : Outside A) (ω : Config) := {η | clusterOff A η x ≠ clusterOff A η y}.indicator
      (fun η => size (clusterOff A η x)^k * size (clusterOff A η y)^l) ω
    have hm (x y : Outside A) : Measurable (I x y) :=
      (((Auxiliary49.measurable_off_cluster_card A x).pow_const k).mul
        ((Auxiliary49.measurable_off_cluster_card A y).pow_const l)).indicator (Auxiliary47.measurable_off_distinct A x y)
    let e (x y : Outside A) (ω : Config) := (w x * w y) * I x y ω
    have hme (x y) : Measurable (e x y) := (hm x y).const_mul _
    change (∫⁻ ω, ∑' x, ∑' y, e x y ω ∂μ) = _
    rw [lintegral_tsum (f := fun x ω => ∑' y, e x y ω)
      (fun x => (Measurable.tsum fun y => hme x y).aemeasurable), tsum_prod']
    refine tsum_congr fun x => ?_
    rw [lintegral_tsum (f := e x) (fun y => (hme x y).aemeasurable)]
    refine tsum_congr fun y => ?_
    dsimp only [e]
    rw [lintegral_const_mul _ (hm x y)]
    dsimp only [I]
    rw [lintegral_indicator (Auxiliary47.measurable_off_distinct A x y)]
  have hs : Summable fun p : Outside A × Outside A => (α p.1).toReal * (δ p.2).toReal - (γ p).toReal := by
    simpa only [ENNReal.toReal_mul] using (ENNReal.summable_toReal hprod).sub (ENNReal.summable_toReal hγfin)
  have hq : boundaryDeficit L β A k l = ∑' p, ((α p.1).toReal * (δ p.2).toReal - (γ p).toReal) := by
    rw [hs.tsum_prod]
    exact tsum_congr fun x => tsum_congr fun y => by
      dsimp only [α, δ, γ, w, j, μ, offDeficit, size]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A x),
        ENNReal.toReal_ofReal (attachWeight_nonneg L A y)]
      ring
  rw [he, hq, Auxiliary47.tsum_pair_real_deficit α δ γ (hfin k) (hfin l) hγfin]
  exact ⟨lt_top_iff_ne_top.mpr hγfin, (sub_sub_cancel _ _).symm⟩

theorem integrable_weighted_finLift {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ)
    (g : Finset (Fin 6 → ℤ) → ℝ) {M : ℝ} (hg : ∀ A, |g A| ≤ M) :
    Integrable (fun ω => Auxiliary818.aReal ω ^ k * finLift g (cluster ω 0))
      (percolationMeasure L β) := by
  refine ((Auxiliary818.integral_aReal_pow hβ k).1.mul_const M).mono' ?_ ?_
  · exact ((measurable_encard_cluster.ennreal_toReal.pow_const k).mul
      ((Auxiliary52.meas_finLift g).comp (Bridge.measurable_cluster 0))).aestronglyMeasurable
  · filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    have ha : 0 ≤ Auxiliary818.aReal ω := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha _)]
    have hf : (cluster ω 0).Finite := hω 0
    simpa only [finLift, hf, dite_true] using
      mul_le_mul_of_nonneg_left (hg hf.toFinset)
        (pow_nonneg (show 0 ≤ Auxiliary818.aReal ω from ENNReal.toReal_nonneg) k)
theorem centered_weighted_integral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ)
    (f g : Finset (Fin 6 → ℤ) → ℝ) {M N : ℝ}
    (hf : ∀ A, |f A| ≤ M) (hg : ∀ A, |g A| ≤ N) (c d : ℝ) :
    (∫ ω, Auxiliary818.aReal ω ^ k * finLift (fun A => (f A - c) * (g A - d)) (cluster ω 0)
      ∂percolationMeasure L β) =
      (∫ ω, Auxiliary818.aReal ω ^ k * finLift (fun A => f A * g A) (cluster ω 0)
        ∂percolationMeasure L β) -
      d * (∫ ω, Auxiliary818.aReal ω ^ k * finLift f (cluster ω 0) ∂percolationMeasure L β) -
      c * (∫ ω, Auxiliary818.aReal ω ^ k * finLift g (cluster ω 0) ∂percolationMeasure L β) +
      c * d * (volumeMoment L β k).toReal := by
  let μ := percolationMeasure L β
  let W (h : Finset (Fin 6 → ℤ) → ℝ) (ω : Bond → Bool) :=
    Auxiliary818.aReal ω ^ k * finLift h (cluster ω 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf ∅)
  have hp : Integrable (W (fun A => f A * g A)) μ :=
    integrable_weighted_finLift hβ k _ (fun A => by
      rw [abs_mul]
      exact mul_le_mul (hf A) (hg A) (abs_nonneg _) hM)
  have hu : Integrable (W f) μ := integrable_weighted_finLift hβ k _ hf
  have hv : Integrable (W g) μ := integrable_weighted_finLift hβ k _ hg
  obtain ⟨ha, hmass⟩ := Auxiliary818.integral_aReal_pow hβ k
  change (∫ ω, W (fun A => (f A - c) * (g A - d)) ω ∂μ) = _
  calc
    _ = ∫ ω, W (fun A => f A * g A) ω - d * W f ω - c * W g ω +
        (c * d) * Auxiliary818.aReal ω ^ k ∂μ := by
      apply integral_congr_ae
      filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hw
      have hfin := hw 0
      simp only [W, finLift, hfin, dite_true]
      ring
    _ = _ := by
      have e₁ := integral_sub hp (hu.const_mul d)
      have e₂ := integral_sub (hp.sub (hu.const_mul d)) (hv.const_mul c)
      have e₃ := integral_add ((hp.sub (hu.const_mul d)).sub (hv.const_mul c))
          (ha.const_mul (c * d))
      simp only [Pi.sub_apply] at e₁ e₂ e₃
      rw [e₃, e₂, e₁, integral_const_mul, integral_const_mul, integral_const_mul, hmass]

end Z6.Auxiliary820
