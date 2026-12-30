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
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.TripleContactPairMoments

/-!
# Boundary of a long cycle

The overlap formula bounds the shared boundary by a sum over triples. Each triple is covered by
the small-contact events and the event that all eligible rates are large. The two rate hypotheses
bound these contributions.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1470
open Auxiliary164 Auxiliary164.Ex

noncomputable section

variable {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {γ Γ : ℝ}

private def J (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (γ : ℝ) (F : Shapes g → ℝ≥0∞) : ℝ :=
  exposureJo L β g root a (withCutoff L β g a γ fun _ A _ _ => F A)

private theorem cutoff_mono (hl : 0 < flowLambda L β) (hl' : flowLambda L β ≤ 1)
    (hγ : γ ≤ Γ) (A : Shapes g) :
    cutoffWeight L β g γ A ≤ cutoffWeight L β g Γ A := by
  unfold cutoffWeight
  refine Finset.prod_le_prod fun i _ => ?_
  split_ifs with hi hj
  · exact le_rfl
  · exact (hj ((Real.rpow_le_rpow_of_exponent_ge hl hl' hγ).trans hi)).elim
  · exact zero_le
  · exact le_rfl

private def loss (β : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * x)))

private theorem loss_le_one (β : ℝ≥0) (x : ℝ) : loss β x ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_nonneg _))

private theorem loss_mono (β : ℝ≥0) : Monotone (loss β) := by
  intro x y hxy
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hxy β.coe_nonneg))) _)

private theorem loss_sum (β : ℝ≥0) {ι : Type} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    loss β (∑ i ∈ s, r i) ≤ ∑ i ∈ s, loss β (r i) := by
  induction s using Finset.induction_on with
  | empty => simp [loss]
  | @insert i s hi ih =>
    have hx : 0 ≤ r i := hr i (Finset.mem_insert_self ..)
    have hs (j) (hj : j ∈ s) := hr j (Finset.mem_insert_of_mem hj)
    have hy : 0 ≤ ∑ j ∈ s, r j := Finset.sum_nonneg hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl (ih hs))
    have aux (x : ℝ) (h : 0 ≤ x) : 0 ≤ 1 - Real.exp (-((β : ℝ) * x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg β.coe_nonneg h)))
    unfold loss
    rw [← ENNReal.ofReal_add (aux _ hx) (aux _ hy), mul_add, neg_add, Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (aux _ hx) (aux _ hy)])

/-- Transfer a finite pointwise cover to normalized odd-first exposures.
Only the individual covering terms need to be bounded by one. -/
private theorem J_le_sum (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ k, g = ContactGraph.cycle k) (root : Fin g.n) (a : Fin g.n → ℕ)
    (hcut : ∀ A, cutoffWeight L β g γ A ≤ cutoffWeight L β g Γ A)
    {ι : Type} (s : Finset ι) (F : Shapes g → ℝ≥0∞) (D : ι → Shapes g → ℝ≥0∞)
    (hD : ∀ i ∈ s, ∀ A, D i A ≤ 1) (h : ∀ A, F A ≤ ∑ i ∈ s, D i A) :
    J L β g root a γ F ≤ ∑ i ∈ s, J L β g root a Γ (D i) := by
  let test (δ : ℝ) (u : Shapes g → ℝ≥0∞) : LabelledTest g a :=
    withCutoff L β g a δ fun _ A _ _ => u A
  let raw (δ : ℝ) (u : Shapes g → ℝ≥0∞) :=
    exposureSum L β g root (joLaw g) (joEta g) a (test δ u)
  have expand (δ : ℝ) (u : Shapes g → ℝ≥0∞) :
      raw δ u = ∑' A : Shapes g, ∑' B : Marks g,
        coeff L root (fun _ _ _ _ => (1 : ℝ≥0∞)) (a := a) A B *
          (cutoffWeight L β g δ A * u A) *
          lawMeasure g L β (atom g (Set.univ \ (g.oddUnion A : Set Site)) Set.univ A B) := by
    unfold raw
    rw [jo_expand L β g root a (test δ u) (fun _ _ _ _ _ _ => rfl)]
    refine tsum_congr fun A => tsum_congr fun B => ?_
    rw [← coeff_mul L root (a := a) (fun _ _ _ _ => 1)
      (fun C => cutoffWeight L β g δ C * u C) A B]
    simp only [one_mul]
    rfl
  have hraw : raw γ F ≤ ∑ i ∈ s, raw Γ (D i) := by
    simp only [expand]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun A => ?_
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun B => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_left (mul_le_mul_right (mul_le_mul' (hcut A) (h A)) _) _
  have hfin (i) (hi : i ∈ s) : raw Γ (D i) ≠ ⊤ :=
    (jo_finite hβ g (.inl hg) root a (test Γ (D i))
      (withCutoff_le_one L β g a Γ (fun _ A _ _ => D i A) fun _ A _ _ => hD i hi A)).ne
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hraw
  rw [ENNReal.toReal_sum hfin] at hr
  unfold J exposureJo
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hr (exposureUnit_nonneg hβ g a)

/-- Sum the losses over one position of the cycle. -/
private theorem J_rate (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ k, g = ContactGraph.cycle k) (root : Fin g.n) (a : Fin g.n → ℕ)
    (hcut : ∀ A, cutoffWeight L β g γ A ≤ cutoffWeight L β g Γ A)
    (s : Finset (Fin g.n)) (x : Shapes g → ℝ) (r : Fin g.n → Shapes g → ℝ)
    (hr : ∀ i ∈ s, ∀ A, 0 ≤ r i A) (hx : ∀ A, x A ≤ ∑ i ∈ s, r i A)
    (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i ∈ s, J L β g root a Γ (fun A => loss β (r i A)) ≤ c) :
    J L β g root a γ (fun A => loss β (x A)) ≤ g.n * c := by
  refine (J_le_sum hβ hg root a hcut s _ (fun i A => loss β (r i A))
    (fun _ _ _ => loss_le_one _ _) fun A => (loss_mono β (hx A)).trans
      (loss_sum β s (fun i => r i A) (fun i hi => hr i hi A))).trans ?_
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast (show s.card ≤ g.n by simpa using Finset.card_le_univ s)

/-- For a fixed boundary triple, cover by the eligible small contacts and the
single remaining event (indexed by none). No disjointness is needed. -/
private theorem J_contacts (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ k, g = ContactGraph.cycle k) (root : Fin g.n) (a : Fin g.n → ℕ)
    (E E' : Fin g.n) (t : ℝ) (F : Shapes g → ℝ≥0∞) (hF : ∀ A, F A ≤ 1)
    (c d : ℝ) (hc : 0 ≤ c)
    (hs : ∀ B H : Fin g.n, g.odd B = false → B ≠ E → B ≠ E' →
      (∃ e, g.ends e = (B, H) ∨ g.ends e = (H, B)) →
      J L β g root a Γ (fun A =>
        if (mergeRate L (A B) (A H)).toReal ≤ t then F A else 0) ≤ c)
    (hl : J L β g root a Γ (fun A =>
      if ∀ B H : Fin g.n, g.odd B = false → B ≠ E → B ≠ E' →
        (∃ e, g.ends e = (B, H) ∨ g.ends e = (H, B)) →
        t < (mergeRate L (A B) (A H)).toReal then F A else 0) ≤ d) :
    J L β g root a Γ F ≤ d + (g.n : ℝ) ^ 2 * c := by
  let s := Finset.univ.filter fun p : Fin g.n × Fin g.n =>
    g.odd p.1 = false ∧ p.1 ≠ E ∧ p.1 ≠ E' ∧
      ∃ e, g.ends e = (p.1, p.2) ∨ g.ends e = (p.2, p.1)
  let large (A : Shapes g) := ∀ B H : Fin g.n, g.odd B = false → B ≠ E → B ≠ E' →
    (∃ e, g.ends e = (B, H) ∨ g.ends e = (H, B)) →
    t < (mergeRate L (A B) (A H)).toReal
  let D (i : Option (Fin g.n × Fin g.n)) (A : Shapes g) : ℝ≥0∞ :=
    match i with
    | none => if large A then F A else 0
    | some (B,H) => if (mergeRate L (A B) (A H)).toReal ≤ t then F A else 0
  have hD (i) (_ : i ∈ s.insertNone) (A) : D i A ≤ 1 := by
    cases i <;> simp only [D] <;> split <;> first | exact hF A | exact zero_le
  have cover (A) : F A ≤ ∑ i ∈ s.insertNone, D i A := by
    suffices ∃ i ∈ s.insertNone, D i A = F A by
      obtain ⟨i, hi, he⟩ := this
      exact he.ge.trans (Finset.single_le_sum (f := fun j => D j A) (fun _ _ => zero_le) hi)
    by_cases h : large A
    · exact ⟨none, Finset.none_mem_insertNone, ite_eq_left h⟩
    unfold large at h
    push Not at h
    obtain ⟨B, H, hB, hE, hE', he, ht⟩ := h
    exact ⟨some (B,H), Finset.some_mem_insertNone.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hE, hE', he⟩), ite_eq_left ht⟩
  refine (J_le_sum hβ hg root a (fun _ => le_rfl) s.insertNone F D hD cover).trans ?_
  rw [Finset.sum_insertNone]
  refine add_le_add hl ?_
  have hsmall (p) (hp : p ∈ s) : J L β g root a Γ (D (some p)) ≤ c := by
    obtain ⟨hB, hE, hE', he⟩ := (Finset.mem_filter.mp hp).2
    exact hs p.1 p.2 hB hE hE' he
  refine (Finset.sum_le_sum hsmall).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast (show s.card ≤ g.n ^ 2 by simpa [sq] using Finset.card_le_univ s)

/-- Reduce the boundary estimate to a uniform bound for a single overlap.
Each of the three sums costs at most the number of cycle positions. -/
private theorem boundary_of_triples (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ k, g = ContactGraph.cycle k) (root : Fin g.n) (a : Fin g.n → ℕ)
    (hcut : ∀ A, cutoffWeight L β g γ A ≤ cutoffWeight L β g Γ A)
    (hoverlap : ∀ A : Shapes g, sharedBoundary L g A ≤
      ∑ j ∈ g.parityClass true, ∑ i ∈ g.parityClass false,
        ∑ i' ∈ (g.parityClass false).filter (fun i' => i < i'),
          (mergeRate L (A j) (A i ∩ A i')).toReal)
    (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ O E E' : Fin g.n, g.odd O = true → g.odd E = false → g.odd E' = false → E ≠ E' →
      J L β g root a Γ (fun A => loss β (mergeRate L (A O) (A E ∩ A E')).toReal) ≤ c) :
    boundaryError L β g root a γ ≤ g.n * (g.n * (g.n * c)) := by
  let ev := g.parityClass false
  let r (O E E' : Fin g.n) (A : Shapes g) := (mergeRate L (A O) (A E ∩ A E')).toReal
  let u (O E : Fin g.n) (A : Shapes g) := ∑ E' ∈ ev.filter (E < ·), r O E E' A
  let v (O : Fin g.n) (A : Shapes g) := ∑ E ∈ ev, u O E A
  have hu (O E : Fin g.n) (A) : 0 ≤ u O E A :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine J_rate hβ hg root a hcut (g.parityClass true) (sharedBoundary L g) v
    (fun O _ A => Finset.sum_nonneg fun E _ => hu O E A) hoverlap _ (by positivity) ?_
  intro O hO
  refine J_rate hβ hg root a (fun _ => le_rfl) ev (v O) (u O)
    (fun E _ => hu O E) (fun _ => le_rfl) _ (by positivity) ?_
  intro E hE
  refine J_rate hβ hg root a (fun _ => le_rfl) (ev.filter (E < ·)) (u O E) (r O E)
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun _ => le_rfl) c hc ?_
  intro E' hE'
  obtain ⟨he', hlt⟩ := Finset.mem_filter.mp hE'
  exact h O E E' (Finset.mem_filter.mp hO).2 (Finset.mem_filter.mp hE).2
    (Finset.mem_filter.mp he').2 (ne_of_lt hlt)

end
end Auxiliary1470

open Auxiliary1470

theorem odd_first_long_cycle_boundary_bound_of_inputs
    (h_even_overlap_boundary_formula :
      ∀ (L : ℕ) (g : ContactGraph)
      (A : Fin g.n → Finset (Fin 6 → ℤ)),
      let even := g.parityClass false
      let count := fun x => (even.filter fun i => x ∈ A i).card
      let excess := fun x => attachWeight L (g.oddUnion A) x * ((count x - 1 : ℕ) : ℝ)
      Summable excess ∧ sharedBoundary L g A = ∑' x, excess x ∧ 0 ≤ sharedBoundary L g A ∧
        sharedBoundary L g A ≤ ∑ j ∈ g.parityClass true, ∑ i ∈ even,
          ∑ i' ∈ even.filter (fun i' => i < i'), (mergeRate L (A j) (A i ∩ A i')).toReal)
    (h_odd_first_cycle_small_rate_boundary :
      ∀ (k : ℕ) (hk : 90 ≤ 2 * k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
        (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          let G := flowG L β
          let χ := chiReal L β
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
          let Γ : ℝ := 1 / (2400 * (2 * (k : ℝ)))
          let ell := Real.sqrt G * lam ^ (1 / 40 : ℝ)
          ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 3 →
          ∀ (O E E' : Fin g.n), g.odd O = true → g.odd E = false → g.odd E' = false → E ≠ E' →
          ∀ B H : Fin g.n, g.odd B = false → B ≠ E → B ≠ E' →
            (∃ e, g.ends e = (B, H) ∨ g.ends e = (H, B)) →
          let f := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A O) (A E ∩ A E')).toReal)))
          let mass := exposureJo L β g root a (withCutoff L β g a Γ fun _ A _ _ =>
            if (mergeRate L (A B) (A H)).toReal ≤ ell * G * χ then f A else 0)
          mass ≤ C * (lam + ell / Real.sqrt G * lam ^ (-(30 * (2 * (k : ℝ)) - 14) * Γ)) ∧
            mass ≤ C * lam ^ (1 / 80 : ℝ))
    (h_odd_first_cycle_large_rates_boundary :
      ∀ (k : ℕ) (hk : 90 ≤ 2 * k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
        (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C Ck : ℝ, 0 < C ∧ 0 < Ck ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
          let Γ : ℝ := 1 / (2400 * (2 * (k : ℝ)))
          let ell := Real.sqrt G * lam ^ (1 / 40 : ℝ)
          ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 3 →
          ∀ (O E E' : Fin g.n), g.odd O = true → g.odd E = false → g.odd E' = false → E ≠ E' →
          let f := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A O) (A E ∩ A E')).toReal)))
          let mass := exposureJo L β g root a (withCutoff L β g a Γ fun _ A _ _ =>
            if ∀ (B H : Fin g.n),
              g.odd B = false → B ≠ E → B ≠ E' →
              (∃ e, g.ends e = (B, H) ∨ g.ends e = (H, B)) →
              ell * G * χ < (mergeRate L (A B) (A H)).toReal
            then f A else 0)
          mass ≤ C * lam ^ (-1 - 7 * Γ) * G ^ (-3 : ℝ) *
            (C * lam ^ (1 / 20 : ℝ)) ^ (2 * k - 4) ∧
          mass ≤ Ck * lam)
    (k : ℕ) (hk : 90 ≤ 2 * k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        let Γ : ℝ := 1 / (2400 * (2 * (k : ℝ)))
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 3 →
        ∀ γ : ℝ, 0 < γ → γ ≤ Γ →
          boundaryError L β g root a γ ≤ C * lam ^ (1 / 80 : ℝ) := by
  obtain ⟨τs, hτs, hs⟩ := h_odd_first_cycle_small_rate_boundary k hk Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τl, hτl, hl⟩ := h_odd_first_cycle_large_rates_boundary k hk Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τs τl, lt_min hτs hτl, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, L₁, hs'⟩ := hs τe hτe (hτle.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, D, _, hD, L₂, hl'⟩ := hl τe hτe (hτle.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  let n : ℝ := (ContactGraph.cycle k).n
  have hn : 0 < n := by
    have hn' : 0 < (ContactGraph.cycle k).n := by change 0 < 2 * k; omega
    exact Nat.cast_pos.mpr hn'
  refine ⟨n * (n * (n * (D + n ^ 2 * C))), by positivity,
    max (max L₁ L₂) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hist β hβ hstart hstop lam g root Γ a ha ha₂ ha₃ γ _ hγ
  obtain ⟨hL₁, hL₂⟩ := max_le_iff.mp (max_le_iff.mp hL).1
  obtain ⟨hLone, hLc⟩ := max_le_iff.mp (max_le_iff.mp hL).2
  obtain ⟨hpos, hle⟩ := Auxiliary242.lambda_le_one hLone hLc hist.1 hβ hstart hstop
  have hpow : lam ≤ lam ^ (1 / 80 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num : (1 / 80 : ℝ) ≤ 1))
  have hpow0 : 0 ≤ lam ^ (1 / 80 : ℝ) := hpos.le.trans hpow
  have hg : ∃ j, g = ContactGraph.cycle j := ⟨k, rfl⟩
  rw [mul_assoc, mul_assoc, mul_assoc, add_mul, mul_assoc (n ^ 2)]
  refine boundary_of_triples hβ hg root a (cutoff_mono hpos hle hγ)
    (fun A => (h_even_overlap_boundary_formula L g A).2.2.2) _ (by positivity) ?_
  intro O E E' hO hE hE' hne
  have small := hs' L hL₁ T hist β hβ hstart hstop a ha ha₂ ha₃ O E E' hO hE hE' hne
  have large := hl' L hL₂ T hist β hβ hstart hstop a ha ha₂ ha₃ O E E' hO hE hE' hne
  let G := flowG L β
  let t := Real.sqrt G * lam ^ (1 / 40 : ℝ) * G * chiReal L β
  refine J_contacts hβ hg root a E E' t _ (fun _ => loss_le_one _ _)
    (C * lam ^ (1 / 80 : ℝ)) (D * lam ^ (1 / 80 : ℝ)) (mul_nonneg hC.le hpow0) ?_ ?_
  · exact fun B H hB hBE hBE' he => (small B H hB hBE hBE' he).2
  · exact large.2.trans (mul_le_mul_of_nonneg_left hpow hD.le)

end Z6
