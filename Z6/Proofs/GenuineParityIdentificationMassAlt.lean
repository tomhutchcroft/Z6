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
public import Z6.Proofs.GenuineParityIdentificationMassAltAux
import Z6.Proofs.TripleContactPairMoments

/-!
# Genuine parity identification mass (standing entry clauses)

Conditional on the graph truncation bounds.  Each identification of the closed walk of the even
cycle is a quotient graph with fewer vertices than contacts, all of whose contacts lie on a cycle;
the last assertion of the truncation bounds gives the power.  The contraction tolerance is the
minimum, over the finitely many identifications, of the tolerances of the truncation bounds.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975
namespace GenuineParityIdentificationMass

/-- The last assertion of the truncation bounds, for a quotient of the even cycle. -/
@[expose] def HFull (m : ℕ) (γ : ℝ) (Cb CopAbs δ M c₀ : ℝ) (K K' : ℕ → ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) : Prop :=
  ∀ (v : ℕ) (u w : Fin (2 * m) → Fin v) (root : Fin v)
    (_ : ∀ j, u j ≠ w j)
    (_ : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (_ : 2 ≤ ∑ i, a i) (_ : (∑ i, a i) ≤ 4),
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
        (∀ j : Fin (2 * m), Relation.ReflTransGen
          (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)))
          (u j) (w j)) →
        v + 1 ≤ 2 * m →
        exposureG L β ⟨v, 2 * m, fun j => (u j, w j), fun _ => false, false⟩ root a
          (withCutoff L β ⟨v, 2 * m, fun j => (u j, w j), fun _ => false, false⟩ a γ
            fun _ _ _ _ => 1) ≤
          C * flowLambda L β ^ (1 + 1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ)

theorem aux23_inst_bound (m : ℕ) [NeZero m] (γ : ℝ) (hγ' : γ ≤ (1 / 2000 : ℝ) / (60 * (2 * m)))
    (Cb CopAbs δ M c₀ : ℝ) (K K' : ℕ → ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ)
    (hfull : HFull m γ Cb CopAbs δ M c₀ K K' rowLoss rowDecay rowWindow rowPower rowWidth)
    (πe : Finpartition ((ContactGraph.cycle m).parityClass false))
    (πo : Finpartition ((ContactGraph.cycle m).parityClass true))
    (a : Fin (ContactGraph.cycle m).n → ℕ) (root : Fin (ContactGraph.cycle m).n) :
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
        (partitionIdentifies πe ∨ partitionIdentifies πo) → ((∑ i, a i) = 2 ∨ (∑ i, a i) = 3) →
        identifiedG L β (ContactGraph.cycle m) root a γ πe πo ≤
          C * flowLambda L β ^ (1 / 4000 : ℝ) := by
  by_cases hcase : (partitionIdentifies πe ∨ partitionIdentifies πo) ∧
      ((∑ i, a i) = 2 ∨ (∑ i, a i) = 3)
  swap
  · refine ⟨1, one_pos, fun τe _ _ => ?_⟩
    intros
    exact ⟨1, one_pos, 0, fun L _ T _ β _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hcase⟩
  obtain ⟨hid, hsum⟩ := hcase
  have hm : 0 < 2 * m := by have := NeZero.pos m; omega
  let q := qmap πe πo
  let u : Fin (2 * m) → Fin (Nat.card (Quotient (relSetoid πe πo))) := fun e => q e
  let w : Fin (2 * m) → Fin (Nat.card (Quotient (relSetoid πe πo))) :=
    fun e => q (finRotate (2 * m) e)
  have hu : ∀ k, u k = q k := fun k => rfl
  have hw : ∀ k, w k = q (finRotate (2 * m) k) := fun k => rfl
  have hloop : ∀ j, u j ≠ w j := by
    intro j h
    have hr := rel_odd πe πo ((qmap_eq_iff πe πo _ _).1 h)
    have e := rot_val (2 * m) hm j
    have hj := j.isLt
    change (j.val % 2 == 1) = ((finRotate (2 * m) j).val % 2 == 1) at hr
    rw [e] at hr
    split_ifs at hr <;> simp at hr <;> omega
  have hconn := connected_cycle hm u w q hu hw (qmap_surj πe πo)
  have hv : Nat.card (Quotient (relSetoid πe πo)) + 1 ≤ 2 * m := by
    have := card_lt πe πo hid
    change _ < 2 * m at this
    omega
  have hd : 2 ≤ ∑ b, marks (ContactGraph.cycle m) q a b ∧
      (∑ b, marks (ContactGraph.cycle m) q a b) ≤ 4 := by
    rw [sum_marks]
    rcases hsum with h | h <;> omega
  obtain ⟨τe₀, hτ, H⟩ := hfull _ u w (q root) hloop hconn
    (marks (ContactGraph.cycle m) q a) hd.1 hd.2
  refine ⟨τe₀, hτ, fun τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨C, hC, L₀, H⟩ := H τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨C, hC, L₀ + ⌈c₀⁻¹⌉₊ + 1, fun L hL T hT β hβ hs hT' _ _ => ?_⟩
  obtain ⟨hlpos, hl1⟩ := Auxiliary242.lambda_le_one (by omega) (by omega) hT.1 hβ hs hT'
  have hon : ∀ j : Fin (2 * m), Relation.ReflTransGen
      (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j) := by
    intro j
    have hle : Adj (2 * m) u w j.val ≤
        (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) :=
      fun x y ⟨k, hk, h⟩ => ⟨k, fun e => hk (congrArg Fin.val e), h⟩
    exact Relation.ReflTransGen.mono hle _ _ (on_cycle hm u w q hu hw j)
  have hb := H L (by omega) T hT β hβ hs hT' hon hv
  rw [identifiedG_eq L β (ContactGraph.cycle m) rfl πe πo q (qmap_surj πe πo)
    (fun i j => qmap_eq_iff πe πo i j) root a γ]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hsγ : 30 * ((2 * m : ℕ) : ℝ) * γ ≤ 1 / 4000 := by
    have h1 : γ * (60 * (2 * m)) ≤ 1 / 2000 := (le_div_iff₀ (by positivity)).1 hγ'
    push_cast
    nlinarith
  have hexp : (1 / 4000 : ℝ) ≤ 1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge hlpos hl1 hexp
  rw [div_le_iff₀ hlpos]
  calc _ ≤ C * flowLambda L β ^ (1 + 1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) := hb
    _ = C * (flowLambda L β * flowLambda L β ^ (1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ)) := by
        rw [show (1 + 1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) =
          1 + (1 / 2000 - 30 * ((2 * m : ℕ) : ℝ) * γ) by ring,
          Real.rpow_add hlpos, Real.rpow_one]
    _ ≤ C * (flowLambda L β * flowLambda L β ^ (1 / 4000 : ℝ)) := by gcongr
    _ = C * flowLambda L β ^ (1 / 4000 : ℝ) * flowLambda L β := by ring

theorem aux23_all_bound (m : ℕ) [NeZero m] (γ : ℝ) (hγ' : γ ≤ (1 / 2000 : ℝ) / (60 * (2 * m)))
    (Cb CopAbs δ M c₀ : ℝ) (K K' : ℕ → ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ)
    (hfull : HFull m γ Cb CopAbs δ M c₀ K K' rowLoss rowDecay rowWindow rowPower rowWidth) :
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
        ∀ (a : Fin (ContactGraph.cycle m).n → ℕ) (root : Fin (ContactGraph.cycle m).n),
          ((∑ i, a i) = 2 ∨ (∑ i, a i) = 3) →
          identificationError L β (ContactGraph.cycle m) root a γ ≤
            C * flowLambda L β ^ (1 / 4000 : ℝ) := by
  have hm : 0 < 2 * m := by have := NeZero.pos m; omega
  have hx : ∀ x : (Finpartition ((ContactGraph.cycle m).parityClass false) ×
        Finpartition ((ContactGraph.cycle m).parityClass true)) ×
        (Fin (ContactGraph.cycle m).n → Fin 4) × Fin (ContactGraph.cycle m).n,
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
          (partitionIdentifies x.1.1 ∨ partitionIdentifies x.1.2) →
          ((∑ i, ((x.2.1 i : Fin 4) : ℕ)) = 2 ∨ (∑ i, ((x.2.1 i : Fin 4) : ℕ)) = 3) →
          identifiedG L β (ContactGraph.cycle m) x.2.2 (fun i => ((x.2.1 i : Fin 4) : ℕ)) γ
              x.1.1 x.1.2 ≤ C * flowLambda L β ^ (1 / 4000 : ℝ) :=
    fun x => aux23_inst_bound m γ hγ' Cb CopAbs δ M c₀ K K' rowLoss rowDecay rowWindow rowPower rowWidth hfull x.1.1 x.1.2
      (fun i => ((x.2.1 i : Fin 4) : ℕ)) x.2.2
  choose τ hτ hτH using hx
  have hne : (Finset.univ : Finset ((Finpartition ((ContactGraph.cycle m).parityClass false) ×
        Finpartition ((ContactGraph.cycle m).parityClass true)) ×
        (Fin (ContactGraph.cycle m).n → Fin 4) × Fin (ContactGraph.cycle m).n)).Nonempty :=
    ⟨((⊥, ⊥), fun _ => 0, ⟨0, hm⟩), Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne τ, (Finset.lt_inf'_iff hne).2 fun x _ => hτ x,
    fun τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst => ?_⟩
  have hx' := fun x => hτH x τe hτe (hτe'.trans (Finset.inf'_le _ (Finset.mem_univ x)))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  choose C hC L0 hL using hx'
  have hne : (Finset.univ : Finset ((Finpartition ((ContactGraph.cycle m).parityClass false) ×
        Finpartition ((ContactGraph.cycle m).parityClass true)) ×
        (Fin (ContactGraph.cycle m).n → Fin 4) × Fin (ContactGraph.cycle m).n)).Nonempty :=
    ⟨((⊥, ⊥), fun _ => 0, ⟨0, hm⟩), Finset.mem_univ _⟩
  refine ⟨∑ x, C x, Finset.sum_pos (fun x _ => hC x) hne, ∑ x, L0 x + ⌈c₀⁻¹⌉₊ + 1,
    fun L hLL T hT β hβ hs hT' a root hsum => ?_⟩
  obtain ⟨hlpos, -⟩ := Auxiliary242.lambda_le_one (by omega) (by omega) hT.1 hβ hs hT'
  have ha3 : ∀ i, a i ≤ 3 := fun i => by
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rcases hsum with h | h <;> omega
  let a4 : Fin (ContactGraph.cycle m).n → Fin 4 := fun i => ⟨a i, by have := ha3 i; omega⟩
  let φ : (Finpartition ((ContactGraph.cycle m).parityClass false) ×
        Finpartition ((ContactGraph.cycle m).parityClass true)) →
      (Finpartition ((ContactGraph.cycle m).parityClass false) ×
        Finpartition ((ContactGraph.cycle m).parityClass true)) ×
        (Fin (ContactGraph.cycle m).n → Fin 4) × Fin (ContactGraph.cycle m).n :=
    fun π => (π, a4, root)
  have hφ : Function.Injective φ := fun x y h => (Prod.mk.inj h).1
  unfold identificationError
  set S := Finset.univ.filter fun π : Finpartition ((ContactGraph.cycle m).parityClass false) ×
      Finpartition ((ContactGraph.cycle m).parityClass true) =>
        partitionIdentifies π.1 ∨ partitionIdentifies π.2 with hS
  calc _ ≤ ∑ π ∈ S, C (φ π) * flowLambda L β ^ (1 / 4000 : ℝ) := by
        refine Finset.sum_le_sum fun π hπ => ?_
        have hid := (Finset.mem_filter.1 hπ).2
        have hle : L0 (φ π) ≤ L := by
          have := Finset.single_le_sum (f := L0) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (φ π))
          omega
        exact hL (φ π) L hle T hT β hβ hs hT' hid hsum
    _ = (∑ π ∈ S, C (φ π)) * flowLambda L β ^ (1 / 4000 : ℝ) := by rw [Finset.sum_mul]
    _ ≤ (∑ x, C x) * flowLambda L β ^ (1 / 4000 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlpos.le _)
        rw [← Finset.sum_image (f := C) (fun x _ y _ h => hφ h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun x => (hC x).le

end GenuineParityIdentificationMass
end Auxiliary2975

/-- Multiplicities of volume labels are retained.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem genuine_parity_identification_mass_of_inputs
    (h_cluster_graph_truncation_bounds :
      ∀ (v s : ℕ) (_hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (_loopless : ∀ j, u j ≠ w j)
        (_connected : ∀ i j, Relation.ReflTransGen
          (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
        (a : Fin v → ℕ) (_hd : 2 ≤ ∑ i, a i) (_hd' : (∑ i, a i) ≤ 4) (γ P : ℝ) (_hγ : 0 < γ)
        (_hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
        (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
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
    (m : ℕ) [NeZero m] (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ (1 / 2000 : ℝ) / (60 * (2 * m))) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let g := ContactGraph.cycle m
        ∀ (a : Fin g.n → ℕ) (root : Fin g.n), (∑ i, a i) = 2 ∨ (∑ i, a i) = 3 →
          identificationError L β g root a γ ≤ C * flowLambda L β ^ (1 / 4000 : ℝ) := by
  have hm : 0 < 2 * m := by have := NeZero.pos m; omega
  have hfull : Auxiliary2975.GenuineParityIdentificationMass.HFull m γ Cb CopAbs δ M c₀ K K' rowLoss rowDecay rowWindow rowPower rowWidth := by
    intro v u w root hloop hconn a hd hd'
    obtain ⟨τe₀, hτ, H⟩ := h_cluster_graph_truncation_bounds v (2 * m) hm u w root hloop hconn
      a hd hd' γ 1 hγ one_pos Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
      rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨τe₀, hτ, fun τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst => ?_⟩
    obtain ⟨C, hC, L₀, H⟩ := H τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    exact ⟨C, hC, L₀, fun L hL T hT β hβ hs hT' hon hv =>
      (H L hL T hT β hβ hs hT').2.2.2.2 hon hv⟩
  exact Auxiliary2975.GenuineParityIdentificationMass.aux23_all_bound m γ hγ' Cb CopAbs δ M c₀ K K' rowLoss rowDecay rowWindow rowPower rowWidth hfull

end Z6
