module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Proofs.OddFirstCycleLargeRatesBoundaryAux2
import Z6.Proofs.OddFirstCycleLargeRatesBoundaryAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.FutureVolumeExteriorFormulaAux

/-!
# Large-rate part of the long cycle boundary

Cut the contact from E to its successor, retaining the large-contact tests on all but at most
three edges in the resulting path.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary1413 Auxiliary1033

set_option linter.unusedVariables false in
theorem odd_first_cycle_large_rates_boundary_of_inputs
    (h_independent_large_contact_hilbert_schmidt : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let ℓ := Real.sqrt G * d ^ (1/40 : ℝ)
        let H (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
          (∑' x : Fin 6 → ℤ,
            let W := mergeRate L A ((· + x) '' B)
            if ENNReal.ofReal (ℓ * G * χ) < W then W else 0) /
            (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞))
        volumeBiased L β (fun A => volumeBiased L β (fun B => H A B ^ 2)) ≤
          ENNReal.ofReal (C * d ^ (1/10 : ℝ)))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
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
(k : ℕ) (hk : 90 ≤ 2 * k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        mass ≤ Ck * lam := by
  let n := 2 * k - 1
  let g := ContactGraph.cycle k
  let Γ : ℝ := 1 / (2400 * (2 * (k : ℝ)))
  have hn : n + 1 = 2 * k := by unfold n; omega
  have hkpos : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hΓ : 0 < Γ := by unfold Γ; positivity
  have hΓ' : Γ ≤ 1 / 1000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  obtain ⟨D, hD, Ld, estimate⟩ := h_independent_large_contact_hilbert_schmidt δ M c₀ K K' hδ hc₀ hc₀1
  obtain ⟨c, hc, Lw, hgrow⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀1
  let B := 1 + D
  have hB : 1 ≤ B := le_add_of_nonneg_right hD.le
  let I := Fin g.n × {b : Fin g.n → Fin 3 //
    2 ≤ ∑ i, (b i).val ∧ (∑ i, (b i).val) ≤ 3}
  let val (i : I) : Fin g.n → ℕ := fun j => (i.2.val j).val
  let : Fintype I := Fintype.ofFinite I
  have each (i : I) : ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      J L β Γ (flat g) i.1 (val i) (badTest L β (flat g) Γ) ≤
        C * flowLambda L β ^ ((2 : ℝ)*k + 1) := by
    have hloopless (j : Fin (2 * k)) : j ≠ finRotate _ j :=
      fun h => cycle_bipartite k j (congrArg g.odd h)
    obtain ⟨τ₀, hτ₀, bound⟩ :=
      h_cluster_graph_truncation_bounds (2 * k) (2 * k) (by omega) id (finRotate _) i.1
        hloopless (Auxiliary164.conn_of_hg g (.inl ⟨k, rfl⟩)) (val i) i.2.property.1
        (i.2.property.2.trans (by decide)) Γ (2*k + 1) hΓ (by positivity) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
        rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨τ₀, hτ₀, ?_⟩
    intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
      rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    obtain ⟨C, hC, N, bound'⟩ := bound τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
      rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
      rowEnvelopeConst
    refine ⟨C, hC, N, ?_⟩
    intro L hL T hist β hβ hstart hstop
    exact ((bound' L hL T hist β hβ hstart hstop).2.2.1 g.odd
      (cycle_bipartite k) (cycle_degree k)).2
  choose τ₀ hτ₀ hall using each
  refine ⟨1 / (1 + ∑ i : I, 1 / τ₀ i), ?_, ?_⟩
  · have : 0 ≤ ∑ i : I, 1 / τ₀ i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (hτ₀ i)).le
    positivity
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hle (i : I) : τe ≤ τ₀ i := by
    refine hτe'.trans ?_
    have h1 : 1 / τ₀ i ≤ ∑ j : I, 1 / τ₀ j :=
      Finset.single_le_sum (f := fun j : I => 1 / τ₀ j) (fun j _ => (one_div_pos.mpr (hτ₀ j)).le)
        (Finset.mem_univ i)
    have h0 : 0 < 1 + ∑ j : I, 1 / τ₀ j := by linarith [one_div_pos.mpr (hτ₀ i)]
    rw [div_le_iff₀ h0]
    have h2 : 1 ≤ τ₀ i * (1 / τ₀ i) := by rw [mul_one_div_cancel (hτ₀ i).ne']
    nlinarith [(hτ₀ i).le, h1, mul_le_mul_of_nonneg_left h1 (hτ₀ i).le]
  have each' (i : I) := hall i τe hτe (hle i) Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  choose C hC N hN using each'
  let Ct := 1 + ∑ i : I, C i
  let Lt := Finset.univ.sup N
  have hCt : 0 < Ct :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hC i).le)
  refine ⟨Ct + B ^ n, (Ct + B ^ n) * c ^ (-3 : ℝ), by positivity, by positivity,
    max (max Lt (max Lw Ld)) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hist' β hb hs ht d G χ g₀ root γ₀ ell a ha ha₂ ha₃ O E E' hO hE hE' hnE f mass
  have hist : EntryHistory L δ M c₀ K K' T := hist'.1
  obtain ⟨hLt, hLrest⟩ := max_le_iff.mp (max_le_iff.mp hL).1
  obtain ⟨hLw, hLd⟩ := max_le_iff.mp hLrest
  obtain ⟨hh, hLc⟩ := max_le_iff.mp (max_le_iff.mp hL).2
  obtain ⟨hd, hd1⟩ := Auxiliary242.lambda_le_one hh hLc hist hb hs ht
  obtain ⟨hg,hg1⟩ := scales hh hb
  have hχ : 0 < χ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hhalf : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (by unfold entryS0; positivity)).trans hs
  have hcg : c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β := by
    obtain ⟨β₀, hβ₀, hstart⟩ := Auxiliary415.exists_start hh
      (by unfold entryS0; positivity : 0 ≤ entryS0 L)
    exact (hgrow L hLw T hist β₀ hβ₀ hstart β hb hs ht).2.2
  let i : I := (root, ⟨fun j => ⟨a j, by have := ha j; omega⟩, ha₂, ha₃⟩)
  have hNi : N i ≤ L := (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hLt
  have hCi : C i ≤ Ct := (Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have htail : J L β Γ g root a (badTest L β g Γ) ≤ Ct * d ^ ((2:ℝ)*k) := by
    rw [cycle_tail g rfl root a]
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ C i * d ^ ((2:ℝ)*k + 1) := hN i L hNi T hist' β hb hs ht
      _ ≤ Ct * d ^ ((2:ℝ)*k + 1) := mul_le_mul_of_nonneg_right hCi (by positivity)
      _ = _ := by rw [Real.rpow_add hd, Real.rpow_one, mul_assoc]
  have hest : hsValue L β (ENNReal.ofReal (ell * G * χ)) ≤
      ENNReal.ofReal (B ^ 2 * d ^ (1/10 : ℝ)) := by
    rw [hs_eq hb]
    exact (estimate L hLd T hist β hb hs ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (show D ≤ B ^ 2 by unfold B; nlinarith only [hD, sq_nonneg D]) (by positivity)))
  have hpos : 0 ≤ ell * G * χ := by
    have hG : 0 < G := hg
    have hd' : 0 < d := hd
    unfold ell; positivity
  have hmass := large_mass (k := k) hh hb hd hd1 hΓ hpos a ha₃ E E' root hE f
    (fun _ => damp_le _ _) hn hB hest
  refine combine (x := mass) hd hd1 hg hg1 hc hcg hΓ hΓ' hCt hB hk hn htail ?_
  refine le_trans (le_of_eq ?_) hmass
  unfold mass J
  apply congrArg (exposureJo L β g root a)
  apply congrArg (withCutoff L β g a Γ)
  funext η A ℓ v
  dsimp only
  split_ifs <;> rfl

end Z6
