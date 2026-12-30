module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.DecoratedCycleGenuineClockSecondMomentAux

/-! # Second moment of a genuine decorated cycle clock -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2986
namespace DecoratedCycleGenuineClockSecondMoment
noncomputable section

open Auxiliary662 (companion mixture raw Space)
open Auxiliary170 (even odd half degrees)
variable {m : ℕ}

private def weight (n : ℕ) (r : ℝ) := if n = 0 then 1 else if n = 1 then r else r + 2*r^2
private def model (a : Fin (2*m) → ℕ) (w : Space) :=
  profilePsi w ^ (2*m) * ∏ i, weight (a i) (profilePsi w)

private lemma model_eq (a : Fin (2*m) → ℕ) (ha : ∀ i, a i ≤ 2) :
    (fun w => profilePsi w ^ (2*m) * ∏ i, clockMarkWeight
      ⟨a i,Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)) = model a := by
  funext w
  unfold model
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize ha i = hi
  generalize a i = n at hi ⊢
  interval_cases n <;> rfl

private lemma model_pos (a : Fin (2*m) → ℕ) (w : Space) : 0 ≤ model a w := by
  have h : 0 < profilePsi w := by unfold profilePsi; positivity
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
  unfold weight
  split_ifs <;> positivity

private lemma raised (a : Fin (2*m) → ℕ) (a' : Fin (2*(m+1)) → ℕ)
    (h : ∀ w : ℕ → ℝ, w 0 = 1 → (∏ i, w (a' i)) = ∏ i, w (a i)) :
    model a' = fun w => model a w * profilePsi w^2 := by
  funext w
  unfold model
  rw [h (fun j => weight j (profilePsi w)) rfl, mul_add, mul_one, pow_add]
  ring

private lemma bounded (m : ℕ) :
    ∃ B : ℝ, ∀ a : Fin (2*m) → ℕ, (∀ i, a i ≤ 2) → (∫ w, model a w ∂omegaMeasure) ≤ B := by
  let H (a : Fin (2*m) → Fin 3) := ∫ w, model (fun i => (a i).val) w ∂omegaMeasure
  obtain ⟨B,hB⟩ := (Set.finite_range H).bddAbove
  exact ⟨B,fun a ha => hB (Set.mem_range_self (f := H) (fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩))⟩

private lemma pair_sum (a : Fin (2*m) → ℕ) :
    (∑ j, (a (even j) + a (odd j))) = ∑ i, a i := by
  have h := Auxiliary170.prod_pairs (fun i => Multiplicative.ofAdd (a i))
  simpa using (congrArg Multiplicative.toAdd h).symm

private lemma recombine (a : Fin (2*m) → ℕ) :
    degrees (a ∘ even) (a ∘ odd) = a := by
  funext i
  unfold degrees
  simp only [ContactGraph.cycle, beq_iff_eq, Function.comp_apply]
  split_ifs <;> congr 1 <;> apply Fin.ext <;> simp only [even,odd,half] <;> omega

private def alt (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ) [NeZero m] :=
  exposureIe L β (ContactGraph.cycle m) (0 : Fin (2*m)) a (fun _ _ _ _ => 1)
private def gen (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ) [NeZero m] :=
  exposureG L β (ContactGraph.cycle m) (0 : Fin (2*m)) a (fun _ _ _ _ => 1)

private lemma ordinary [NeZero m] (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ) :
    alternatingCycleMeasure L β m (degrees (a ∘ even) (a ∘ odd)) (fun _ _ => 1) =
      alt L β a := by
  rw [recombine]
  simp only [alternatingCycleMeasure, ite_self, Finset.prod_const_one]
  rfl

private lemma model_pairs (a : Fin (2*m) → ℕ) :
    (fun w => profilePsi w ^ (2*m) * (∏ j, weight (a (even j)) (profilePsi w) *
       weight (a (odd j)) (profilePsi w)) * ∏ _j ∈ (∅ : Finset (Fin m)), (1 : ℝ)) = model a := by
  funext w
  rw [model, Finset.prod_empty, mul_one, Auxiliary170.prod_pairs (fun i => weight (a i) (profilePsi w))]

private def Trace (E : ℕ → ℝ → Prop) (m : ℕ) [NeZero m] (C : ℝ) (L₀ : ℕ) :=
  ∀ L ≥ L₀, ∀ T, E L T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T → 2700 ≤ 2*m →
    ∀ a : Fin (2*m) → ℕ, (∀ i, a i ≤ 2) → (∑ i, a i) ≤ 4 →
      Integrable (model a) omegaMeasure ∧
      (∫ w, model a w ∂omegaMeasure) ≤ C ∧
      alt L β a ≤ (∫ w, model a w ∂omegaMeasure) + C * flowLambda L β ^ (0.000002 : ℝ)

private lemma uniform {E : ℕ → ℝ → Prop} {δ M c₀ : ℝ} {K K' : ℕ → ℝ}
    (hE : ∀ L T, E L T → EntryHistory L δ M c₀ K K' T) (q : ℕ)
    (tr : ∀ i : Fin (3*q+8), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, Trace E (i.val+1) C L₀) :
    ∃ B > (0 : ℝ), ∃ L₁ : ℕ, ∀ (m : ℕ) [NeZero m], 2*m ≤ 3*q+8 →
      Trace E m B L₁ := by
  choose C hC l H using tr
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  obtain ⟨R,hR⟩ := (Set.finite_range l).bddAbove
  have bound i : C i ≤ B := hB (Set.mem_range_self i)
  refine ⟨B,(hC ⟨0, by omega⟩).trans_le (bound _), max 1 R,?_⟩
  intro m inst hm L hL T hT β hb hs ht hk a ha hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  let i : Fin (3*q+8) := ⟨n,by omega⟩
  have hl : l i ≤ L := (hR (Set.mem_range_self i)).trans ((le_max_right _ _).trans hL)
  obtain ⟨hi,hint,h⟩ := H i L hl T hT β hb hs ht hk a ha hn
  have hbeta := (Auxiliary269.lambda_le_of_stopped ((le_max_left _ _).trans hL) (hE L T hT) hb hs ht).1
  have hpos : 0 < flowLambda L β := flowLambda_pos ((le_max_left _ _).trans hL)
    (by linarith) (by simpa using hb)
  exact ⟨hi,hint.trans (bound i),h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (bound i) (by positivity)))⟩

private def Estimate (L : ℕ) (β : ℝ≥0) (B E ε : ℝ) (m : ℕ) [NeZero m] :=
  ∀ a : Fin (2*m) → ℕ, (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
    Integrable (model a) omegaMeasure ∧ (∫ w, model a w ∂omegaMeasure) ≤ B ∧
    raw L β a 0 (fun _ => 1) < ⊤ ∧
    gen L β a ≤ (∫ w, model a w ∂omegaMeasure) + E*ε

private lemma combine {x y u t B C c : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hb : 0 < B) (hc : 0 < C)
    (hx : x ≤ y + C*t^c) (hy : y ≤ u + B*t^(0.000002 : ℝ)) :
    x ≤ u + (B+C)*t^min c (0.000002 : ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht1 (min_le_left c (0.000002 : ℝ))) hc.le
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht1 (min_le_right c (0.000002 : ℝ))) hb.le
  linarith only [hx,hy,h₁,h₂]

private def total (B E D : ℝ) := 2*E + D*((2+(1+D)^2)*(B+E))

private lemma absorb {x y X Y u v t B E D ε : ℝ}
    (hB : 0 < B) (hE : 0 < E) (hD : 0 < D) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ D*ε)
    (hu : u ≤ B) (hv : v ≤ B) (hX : X ≤ u + E*ε) (hY : Y ≤ v + E*ε)
    (hx : x ≤ 2*Y + (1+D)^2*X) (hy : y = 2*Y + t*x) :
    y ≤ 2*v + total B E D * ε + t*x ∧ y ≤ 2*v + total B E D * ε := by
  have hee := mul_le_of_le_one_right hE.le he'
  have h1 : x ≤ (2+(1+D)^2)*(B+E) := by
    have hX' : X ≤ B + E := hX.trans (add_le_add hu hee)
    have hY' : Y ≤ B + E := hY.trans (add_le_add hv hee)
    rw [add_mul]
    exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left hY' (by norm_num))
      (mul_le_mul_of_nonneg_left hX' (sq_nonneg _)))
  have hm := (mul_le_mul_of_nonneg_left h1 ht).trans
    (mul_le_mul_of_nonneg_right ht' (by positivity))
  have hc : 2*E ≤ total B E D := le_add_of_nonneg_right (by positivity)
  constructor
  · linarith only [hy,hY,mul_le_mul_of_nonneg_right hc he]
  · unfold total
    linarith only [hy,hY,hm]

private lemma finish {L k : ℕ} [NeZero k] {β : ℝ≥0} {B E D ε : ℝ}
    (hB : 0 < B) (hE : 0 < E) (hD : 0 < D) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hn : 0 < clockScale L β) (ht : (clockScale L β)⁻¹ ≤ D*ε)
    (h : Estimate L β B E ε k) (h' : Estimate L β B E ε (k+1))
    (a : Fin (2*k) → ℕ) (ha : ∀ i, a i ≤ 2) (ha₂ : 2 ≤ (∑ i, a i)) (ha₄ : (∑ i, a i) ≤ 4)
    {d : ℕ} (i : Fin d) (p : Fin (2*k)) (hp : 0 < p.val) (hz : a p = 0) :
    let π := ((omegaMeasure.withDensity fun w => ENNReal.ofReal (model a w)).prod
      (Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1)).map
        (fun r : Space × (Fin d → ℝ) => fun j => (profilePsi r.1 * r.2 j).toNNReal)
    let comp := fun w => model a w * profilePsi w^2
    let n := clockScale L β
    let f := fun m => ENNReal.ofReal (scaledClock n m)
    let g := fun m => ENNReal.ofReal (scaledClock n m ^ 2)
    let M := fun H => (raw L β a p H).toReal / exposureUnit L β (ContactGraph.cycle k) a
    Integrable (fun v => (v i : ℝ)^2) π ∧ Integrable comp omegaMeasure ∧
    raw L β a p f < ⊤ ∧ raw L β a p g < ⊤ ∧
    (∫ v, (v i : ℝ)^2 ∂π) = 2*(∫ w, comp w ∂omegaMeasure) ∧
    M g ≤ 2*(∫ w, comp w ∂omegaMeasure) + total B E D * ε + n⁻¹*M f ∧
    M g ≤ (∫ v, (v i : ℝ)^2 ∂π) + total B E D * ε := by
  intro π comp n f g M
  obtain ⟨a',ha',hs,hw,hm⟩ :=
    companion hL hb hβ hl hn (ht.trans (mul_le_of_le_one_right hD.le he')) a ha p hp hz
  obtain ⟨hi,hu,hf,hX⟩ := h a ha ha₂ ha₄
  obtain ⟨hc,hv,hf',hY⟩ := h' a' ha' (ha₂.trans_eq hs.symm) (hs.trans_le ha₄)
  rw [raised a a' hw] at hc hv hY
  obtain ⟨h1,h2,hx,hy⟩ := hm hf hf'
  obtain ⟨hπ,hint⟩ := mixture i _ hi (model_pos a) hc
  refine ⟨hπ,hc,h1,h2,hint,?_⟩
  change (∫ v, (v i : ℝ)^2 ∂π) = 2*(∫ w, comp w ∂omegaMeasure) at hint
  rw [hint]
  exact absorb hB hE hD he he' (inv_nonneg.mpr hn.le) ht hu hv hX hY hx hy

end
end DecoratedCycleGenuineClockSecondMoment
end Auxiliary2986

open Auxiliary2986.DecoratedCycleGenuineClockSecondMoment

set_option linter.unusedVariables false in
theorem decorated_cycle_genuine_clock_second_moment_of_inputs
    (h_clock_ordered_contact_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
          (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
            UnitAddTorus (Fin 6))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
        (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let model := fun z => profilePsi z ^ (2 * m) *
              (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
              ∏ j ∈ J, profile j z
            let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
            (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            Integrable model omegaMeasure ∧ I < ⊤ ∧
            |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
        (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
          (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
          let test := fun j => if j = l then f else fun _ => 1
          let bound := ENNReal.ofReal C₀ * ((∑' A, prob A * f A) + ENNReal.ofReal
            (flowLambda L β ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound))
    (h_clock_stopped_scale_consequences : ∀
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_decorated_cycle_clock_mass_and_decreasing_comparison : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let π :=
              ((omegaMeasure.withDensity fun w => ENNReal.ofReal (density w)).prod
                (Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1)).map
                  (fun p : EuclideanSpace ℝ (Fin 6) × (Fin d → ℝ) =>
                    fun i => (profilePsi p.1 * p.2 i).toNNReal)
            let one : LabelledTest g a := fun _ _ _ _ => 1
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a one
            let massA := exposureSum L β g root
              (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
                ∀ i, g.odd i = true →
                  (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
              (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
                else ω (some i)) a one
            massG < ⊤ ∧ massA < ⊤ ∧
            (∫⁻ s, ENNReal.ofReal (1 + ∑ i, (s i : ℝ) ^ 3) ∂π) ≤ ENNReal.ofReal C ∧
            |genuine (fun _ _ _ _ => 1) - alternating (fun _ _ _ _ => 1)| ≤
              C * flowLambda L β ^ c ∧
            ∀ h : (Fin d → ℕ) → ℝ≥0∞, Antitone h → (∀ v, h v ≤ 1) →
            ∀ b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
              (∀ ℓ v, b ℓ v ≤ 1) →
              genuine (readTest b h) ≤ alternating (readTest b h) + C * flowLambda L β ^ c)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let π :=
              ((omegaMeasure.withDensity fun w => ENNReal.ofReal (density w)).prod
                (Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1)).map
                  (fun p : EuclideanSpace ℝ (Fin 6) × (Fin d → ℝ) =>
                    fun i => (profilePsi p.1 * p.2 i).toNNReal)
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a
            ∀ i : Fin d,
              let s (v : Fin d → ℕ) := scaledClock n (v i)
              let first := readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (s v))
              let second := readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (s v ^ 2))
              let companion (w : EuclideanSpace ℝ (Fin 6)) := density w * profilePsi w ^ 2
              Integrable (fun v => (v i : ℝ) ^ 2) π ∧
              Integrable companion omegaMeasure ∧
              massG first < ⊤ ∧ massG second < ⊤ ∧
              (∫ v, (v i : ℝ) ^ 2 ∂π) = 2 * (∫ w, companion w ∂omegaMeasure) ∧
              genuine second ≤ 2 * (∫ w, companion w ∂omegaMeasure) +
                C * flowLambda L β ^ c + n⁻¹ * genuine first ∧
              genuine second ≤ (∫ v, (v i : ℝ) ^ 2 ∂π) + C * flowLambda L β ^ c := by

  have _ := h_clock_ordered_contact_switching
  clear h_clock_ordered_contact_switching
  let ranks := (Finset.range (3*q+9)).filter (fun m => 2700 ≤ 2*m)
  have hranks (m : ℕ) (hm : m ∈ ranks) : 2700 ≤ 2*m := (Finset.mem_filter.mp hm).2
  obtain ⟨γ, hγ, _, catalogue⟩ := h_finite_decorated_cycle_catalogue_bounds ranks hranks
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c, hc, catalogueTolerance⟩ := catalogue γ hγ le_rfl
  obtain ⟨τcat, hτcat, catalogueBound⟩ := catalogueTolerance (max 2 M_B)
  choose τ hτ Hh using fun i : Fin (3*q+8) =>
    h_alternating_marked_trace_profiles (i.val+1) inferInstance Cb CopAbs δ (max 2 M_B) c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  have hq' : IsClockCutOrder (q+2) :=
    ⟨hq.1.add (by decide : Even 2), by have := hq.2.1; omega, by have := hq.2.2; omega⟩
  obtain ⟨_,_,t₀,ht₀,F⟩ := h_decorated_cycle_clock_mass_and_decreasing_comparison
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ (q+2) hq' rowLoss rowDecay rowWindow rowPower rowWidth
  clear h_decorated_cycle_clock_mass_and_decreasing_comparison
  let e := min c (0.000002 : ℝ)
  have he : 0 < e := lt_min hc (by norm_num)
  obtain ⟨_,_,_,_,S⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨D,hD,LS,hscale⟩ := S e
  have : Nonempty (Fin (3*q+8)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min τ
  refine ⟨e,he,min (min t₀ τcat) (τ i0),lt_min (lt_min ht₀ hτcat) (hτ i0),?_⟩
  intro τe ht ht' Klook ro mo to' Re ae rr rt rc CI Cweak Cop Cprofile Cmark Cform
    cc cp ct cv cs cr cl ce pr hpr
  have hti (i : Fin (3*q+8)) : τe ≤ τ i := ht'.trans ((min_le_right _ _).trans (hi0 i))
  have ht1 : τe ≤ t₀ := ht'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htcat : τe ≤ τcat := ht'.trans ((min_le_left _ _).trans (min_le_right _ _))
  choose Ct hCt lt Ht using fun i : Fin (3*q+8) =>
    Hh i τe ht (hti i) Klook pr ro mo to' Re ae rr rt rc CI Cweak Cop Cprofile Cmark Cform
      cc cp ct cv cs cr cl ce hpr
  obtain ⟨_,_,LM,hM⟩ := F τe ht ht1 Klook pr ro mo to' Re ae rr rt rc CI Cweak Cop
    Cprofile Cmark Cform cc cp ct cv cs cr cl ce hpr
  obtain ⟨C,hC,LC,hCat⟩ := catalogueBound τe ht htcat Klook pr ro mo to' Re ae rr rt rc
    CI Cweak Cop Cprofile Cmark Cform cc cp ct cv cs cr cl ce hpr
  clear F
  let E : ℕ → ℝ → Prop := fun L T =>
    EntryStanding L δ (max 2 M_B) c₀ K K' T
      Cb CopAbs Klook pr Cop Cprofile Cmark Cform CI Cweak τe Re ae
      rowLoss rowDecay rowWindow rowPower rowWidth ro mo to'
      rr rt rc cc cp ct cv cs cr cl ce
  have tr (i : Fin (3*q+8)) : ∃ C > (0 : ℝ), ∃ L₀ : ℕ, Trace E (i.val+1) C L₀ := by
    obtain ⟨B,hB⟩ := bounded (i.val+1)
    refine ⟨max (Ct i) B,lt_max_of_lt_left (hCt i),max 1 (lt i),?_⟩
    intro L hL T hT β hb hs ht hm a ha hn
    have hsum := (pair_sum a).trans_le hn
    have h := (Ht i L (le_trans (le_max_right _ _) hL) T hT β hb hs ht).1
      (a ∘ Auxiliary170.even) (a ∘ Auxiliary170.odd) ∅ (fun _ _ => 1) (fun j => ⟨ha _, ha _⟩)
      hsum (by change 4 * (∑ j, (a (Auxiliary170.even j) + a (Auxiliary170.odd j))) + 1408 ≤ 2*(i.val+1); omega) (by simp) (by simp)
      (by simp) (by simp) 0 (fun _ _ => 1) le_rfl (by simp) (by simp)
    have h₁ := h.2.1
    have h₂ := h.2.2.2.1
    rw [← model_pairs a]
    refine ⟨h₁, ?_, ?_⟩
    · rw [model_pairs]; exact (hB _ ha).trans (le_max_right _ _)
    rw [← ordinary L β a]
    have hbeta := (Auxiliary269.lambda_le_of_stopped (le_trans (le_max_left _ _) hL) hT.1 hb hs ht).1
    have hpos : 0 < flowLambda L β :=
      flowLambda_pos (le_trans (le_max_left _ _) hL) (by linarith) (by simpa using hb)
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h₂.trans (by
      dsimp only; rw [zero_add]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  obtain ⟨B,hB,LT,htr⟩ := uniform (E := E) (fun _ _ h => h.1) q tr
  refine ⟨total B (B+C) D,by unfold total; positivity,LT+LS+LM+LC+1+⌈c₀⁻¹⌉₊,?_⟩
  intro L hL T hEntry hStop _ _ β hβ hs hT
  have hL1 : 1 ≤ L := by omega
  have hβr := (Auxiliary269.lambda_le_of_stopped hL1 hEntry.1 hβ hs hT).1
  have hb : 0 < β := by exact_mod_cast (show 0 < (β : ℝ) by linarith)
  have hl1 := (Auxiliary242.lambda_le_one hL1 (by omega) hEntry.1 hβ hs hT).2
  obtain ⟨_,_,_,_,hl,hn,hr,_,_,_,_,hinv⟩ :=
    hscale L (by omega) T hEntry.1 hStop β hβ hs hT
  let ε := flowLambda L β ^ e
  have hin : (clockScale L β)⁻¹ ≤ D*ε :=
    (le_add_of_nonneg_right (inv_nonneg.mpr hr.le)).trans hinv
  have heps : 0 ≤ ε := Real.rpow_nonneg hl.le _
  have heps' : ε ≤ 1 := Real.rpow_le_one hl.le hl1 he.le
  have H (m : ℕ) [NeZero m] (lo : 2700 ≤ 2*m) (hi : 2*m ≤ 3*q+8) :
      Estimate L β B (B+C) ε m := by
    intro a ha h₂ h₄
    obtain ⟨hi',hb',halt⟩ :=
      htr m hi L (by omega) T hEntry β hβ hs hT lo a ha h₄
    let emp : Fin 0 ↪ Fin (2*m) := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
    have HM := hM L (by omega) T hEntry hStop β hβ hs hT m lo (by omega) a ha h₂ h₄
      0 emp (by decide) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    have hm : m ∈ ranks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), lo⟩
    have hcompare : gen L β a ≤ alt L β a + C * flowLambda L β ^ c := by
      have h := (hCat L (by omega) T hEntry β hβ hs hT m hm a ha h₂ h₄).2.2.2.2.2.2
        0 emp (by decide) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => 1) (fun _ _ => le_rfl)
      simpa only [gen, alt, one_mul] using! h
    exact ⟨hi',hb',HM.1,combine hl hl1 hB hC hcompare halt⟩
  intro k inst hk hk' g root a ha ha₂ ha₄ d pos _ hp _ _ n N readTest genuine alternating
    density π massG i s first second comp
  have hp' : 0 < (pos i).val := by
    have ho : (pos i).val % 2 = 1 := by
      simpa only [g,ContactGraph.cycle,beq_iff_eq] using (hp i).1
    omega
  have hf := finish hB (add_pos hB hC) hD heps heps' hL1 hb hβ hl hn hin
    (H k hk (by omega)) (H (k+1) (by omega) (by omega)) a ha ha₂ ha₄ i (pos i) hp' (hp i).2
  have hd : density = model a := model_eq a ha
  unfold π comp
  rw [hd]
  simp only [first,second,readTest,one_mul]
  exact hf

end Z6
