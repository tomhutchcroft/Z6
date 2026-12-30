module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Proofs.CappedDeficitPathDomainChangeBoundsAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Capped deficit path domain changes (entry-standing form)

The additive identity controls the scalar sum by its two positive terms. Domain order before
taking the norm gives the same inequality for phases.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
open Z6.Auxiliary1299

private theorem aux25_normalize (n : ℕ) [NeZero n] (α : ℝ) {G χ l z : ℝ}
    (hg : 0 < G) (hx : 0 < χ) (hl : 0 < l) (hz : 0 < z) {u v : ℝ≥0∞}
    (h : u ≤ ENNReal.ofReal ((G * χ * l ^ (-α)) ^ (n - 1)) *
      (ENNReal.ofReal (G * χ) ^ 2 * ENNReal.ofReal z) * v) :
    u / ENNReal.ofReal (G ^ (n + 2) * χ ^ (n + 3) * z) ≤
      ENNReal.ofReal (l ^ (-((n - 1 : ℕ) : ℝ) * α)) * (v / ENNReal.ofReal (G * χ ^ 2)) := by
  have he : ((G * χ * l ^ (-α)) ^ (n - 1) * ((G * χ) ^ 2 * z)) /
      (G ^ (n + 2) * χ ^ (n + 3) * z) = l ^ (-((n - 1 : ℕ) : ℝ) * α) / (G * χ ^ 2) := by
    rw [show -((n - 1 : ℕ) : ℝ) * α = -α * ((n - 1 : ℕ) : ℝ) by ring,
      Real.rpow_mul hl.le, Real.rpow_natCast,
      div_eq_div_iff (by positivity) (by positivity)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [Nat.succ_sub_one, mul_pow, mul_pow, Nat.succ_eq_add_one]
    ring
  refine (ENNReal.div_le_div_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_pow (mul_pos hg hx).le,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    mul_comm _ v, mul_div_assoc, ← ENNReal.ofReal_div_of_pos (by positivity), he,
    ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem aux25_first (a b w g x : ℝ≥0∞) (hg : g ≠ 0) (hgt : g ≠ ⊤) :
    w * b * (g * a * x) + w * b * (g * a * x) ≤
      g ^ 2 * a * (b * (2 * (w / g) * x + a / b * x ^ 2)) := by
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (le_add_right le_rfl) _) _)
  apply le_of_eq
  calc
    _ = (w / g * g) * b * (g * a * x) + (w / g * g) * b * (g * a * x) := by
      rw [ENNReal.div_mul_cancel hg hgt]
    _ = _ := by ring

private theorem aux25_second (a b w g z x y : ℝ≥0∞) (hg : g ≠ 0) (hgt : g ≠ ⊤)
    (hz : z ≠ 0) (hzt : z ≠ ⊤) :
    w * b * (g * z * a * y) + w * b ^ 2 * (g * a * x) ≤
      g ^ 2 * z * a * (b * (w / g * y + w / g * (b / z) * x + a / b * x * y)) := by
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (le_add_right le_rfl) _) _)
  apply le_of_eq
  calc
    _ = (w / g * g) * b * (g * z * a * y) +
        (w / g * g) * b * (b / z * z) * (g * a * x) := by
      rw [ENNReal.div_mul_cancel hg hgt, ENNReal.div_mul_cancel hz hzt, sq, mul_assoc w b b]
    _ = _ := by ring

private theorem aux25_marked (a b w g z x : ℝ≥0∞) (hg : g ≠ 0) (hgt : g ≠ ⊤)
    (hz : z ≠ 0) (hzt : z ≠ ⊤) :
    a * (w * b * (g * a * x) + w * b * (g * a * x)) ≤
      g ^ 2 * z * a * (b * (a / z * (2 * (w / g) * x + a / b * x ^ 2))) := by
  refine (mul_le_mul_right (aux25_first a b w g x hg hgt) a).trans_eq ?_
  calc
    _ = (a / z * z) * (g ^ 2 * a * (b * (2 * (w / g) * x + a / b * x ^ 2))) := by
      rw [ENNReal.div_mul_cancel hz hzt]
    _ = _ := by ac_rfl

/-- The contact labels b and c stay fixed during the domain change. Taking the modulus of its Fourier
sum is controlled by the positive terms of the additive identity. A bound for an additional path
mark inserts Z on the first cluster.
The contraction tolerance is fixed before the entry constants: ∃ τe₀ precedes them. -/
theorem capped_deficit_path_domain_change_bounds_of_inputs
    (h_additive_weighted_exterior_domain_change : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (F : Finset (Fin 6 → ℤ)) (j₁ j₂ j₃ : (Fin 6 → ℤ) → ℝ≥0),
        let Site := Fin 6 → ℤ
        let μ := percolationMeasure L β
        let claim (q : Finset Site → Site → Site → ℝ)
            (a b d e : Finset Site → Site → ℝ) :=
          let summed (f : Finset Site → Site → Site → ℝ) :=
            ∑' u : Site, ∑' v : Site, ∑' w : Site,
              (j₁ u : ℝ≥0∞) * (j₂ v : ℝ≥0∞) * (j₃ w : ℝ≥0∞) *
                ∫⁻ ω, finLift (fun C => ENNReal.ofReal (f C u v)) (clusterOff F ω w) ∂μ
          let loss := summed (fun C u v => q F u v - q (F ∪ C) u v)
          let left := summed (fun C u v => a C u * e C v)
          let right := summed (fun C u v => b C v * d C u)
          let cross := summed (fun C u v => d C u * e C v)
          loss + cross = left + right ∧ loss ≤ left + right ∧
          (left + right < ⊤ → loss.toReal = left.toReal + right.toReal - cross.toReal)
        (∀ s p : ℕ+, claim (fun U => offDeficit L β U s p)
          (fun C u => if u ∈ C then (C.card : ℝ) ^ (s : ℕ) else 0)
          (fun C v => if v ∈ C then (C.card : ℝ) ^ (p : ℕ) else 0)
          (fun C => momentDeletionIncrement L β F C s)
          (fun C => momentDeletionIncrement L β F C p)) ∧
        ∀ z y : Site, claim (fun U u v => vertexDeficit L β U u z v y)
          (fun C u => if u ∈ C ∧ z ∈ C then 1 else 0)
          (fun C v => if v ∈ C ∧ y ∈ C then 1 else 0)
          (fun C u => (twoPointOff L β F u z).toReal - (twoPointOff L β (F ∪ C) u z).toReal)
          (fun C v => (twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ C) v y).toReal))
    (h_deficit_path_switching_weight_below_pivotal_cap : ∀ (α : ℝ) (_hα : 0 < α) (n : ℕ) (_hn : NeZero n)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let lam := flowLambda L β
            0 < lam ∧ G ^ (n + 2) * χ ^ (n + 3) = G * χ * cycleUnitU L β (n + 1) / lam ∧
            ∀ (ω : Bond → Bool) (b c : Site), c ∈ cluster ω b →
              (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β →
              switchingFactor L β ^ (n - 1) * ((pivotalDist ω b c).choose (n - 1) : ℝ) ≤
                (G * χ * lam ^ (-α)) ^ (n - 1))
    (_h_finite_deficit_path_pair_test_sum : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let lam := flowLambda L β
            let pair (f : Set Site → Set Site → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                  (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let loss (m : ℕ) (A F : Set Site) :=
              finLift (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
            let test (q : Fin 3) (k : EuclideanSpace ℝ (Fin 6)) (A : Set Site) :=
              let θ : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
              if q = 0 then finLift (fun A' => ENNReal.ofReal |attachRate L β 1 A' - 1|) A
              else if q = 1 then
                let D := attachRate L β 2
                finLift (fun A' => ENNReal.ofReal |D A' - volumeBiasedReal L β (finLift D)|) A
              else ‖markResidual L β θ A‖ₑ
            let Tsum (k : EuclideanSpace ℝ (Fin 6)) :=
              ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i.val + j.val ≤ 2),
                ∑ p : Fin 2, ∑ p' : Fin 2, ∑ q : Fin 3,
                  pair (fun A F => Z A ^ i.val * Z F ^ j.val *
                    (Y A F * (test q k A + loss (p.val + 1) A F) +
                    (test q k F + loss (p.val + 1) F A) * loss (p'.val + 1) A F +
                    (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞) *
                      loss (p.val + 1) A F * loss (p'.val + 1) A F))
            let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
            (⨆ k : {k : EuclideanSpace ℝ (Fin 6) // ‖k‖ * corrLength L β ≤ 1}, Tsum k.val) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (A C : Finset (Fin 6 → ℤ)) (_hAC : Disjoint A C) (m : ℕ) (_hm : 1 ≤ m),
        let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ C) m x)
        let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
        let Lm := ℓ.toReal / normalizer
        let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
        (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
        ℓ < ⊤ ∧
        Summable (fun x => attachWeight L A x *
          ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
        ℓ.toReal = ∑' x, attachWeight L A x *
          ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
        0 ≤ ℓ.toReal ∧
        mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
        (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (n : ℕ) [NeZero n] (α : ℝ) (hα : 0 < α) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let capped (test : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω => finLift fun F =>
            ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
              ∑ b ∈ F, ∑ c ∈ F,
                if (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β then
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * test F b c else 0)
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let N := G ^ (n + 2) * χ ^ (n + 3)
        let capFactor := ENNReal.ofReal (lam ^ (-((n - 1 : ℕ) : ℝ) * α))
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let loss (m : ℕ) (A F : Set Site) := finLift
          (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let ratio (A F : Set Site) := (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞)
        let unmarkedTest (A F : Set Site) := 2 * Y A F * loss 1 A F + ratio A F * loss 1 A F ^ 2
        let secondTest (A F : Set Site) := Y A F * loss 2 A F +
          Y A F * Z F * loss 1 A F + ratio A F * loss 1 A F * loss 2 A F
        let scalar (m : ℕ+) (F : Finset Site) (b c : Site) :=
          ∫⁻ ω, ∑' B : clustersOff F ω, mergeRate L F B *
            finLift (fun B' => ENNReal.ofReal
              |clockDeficit L β F 1 m b c - clockDeficit L β (F ∪ B') 1 m b c|) B
              ∂μ
        let phased (k : EuclideanSpace ℝ (Fin 6)) (F : Finset Site) (b c : Site) :=
          ∫⁻ ω, ∑' B : clustersOff F ω, mergeRate L F B * finLift (fun B' =>
            ‖clockLabelledG L β F b c (F16.latticePhase k) -
              clockLabelledG L β (F ∪ B') b c (F16.latticePhase k)‖ₑ) B ∂μ
        capped (scalar 1) / ENNReal.ofReal N ≤ ENNReal.ofReal C * capFactor * pair unmarkedTest ∧
        capped (scalar 2) / ENNReal.ofReal (N * ζ) ≤ ENNReal.ofReal C * capFactor * pair secondTest ∧
        capped (fun F b c => (F.card : ℝ≥0∞) * scalar 1 F b c) / ENNReal.ofReal (N * ζ) ≤
          ENNReal.ofReal C * capFactor * pair (fun A F => Z A * unmarkedTest A F) ∧
        ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * corrLength L β ≤ 1 →
          capped (phased k) / ENNReal.ofReal N ≤ ENNReal.ofReal C * capFactor * pair unmarkedTest := by
  obtain ⟨L₀, h₀⟩ := h_deficit_path_switching_weight_below_pivotal_cap
    α hα n inferInstance δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨1, zero_lt_one, ?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨1, zero_lt_one, max 1 L₀, ?_⟩
  intro L hL T hstand β hβ hs ht Site G χ lam pair capped ζ μ N capFactor Z loss Y ratio
    unmarkedTest secondTest scalar phased
  dsimp only [Site] at *
  obtain ⟨hl, _, hc⟩ := h₀ L (le_of_max_le_right hL) T hstand.1 β hβ hs ht
  have hL1 := le_of_max_le_left hL
  have hg : 0 < G := Auxiliary243.flowG_pos hL1 hβ
  have hx : 0 < χ := chiReal_pos (by simpa using hβ)
  have hz : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  let g := ENNReal.ofReal (G * χ)
  let z := ENNReal.ofReal ζ
  have hg0 : g ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hg hx)).ne'
  have hz0 : z ≠ 0 := (ENNReal.ofReal_pos.mpr hz).ne'
  have hZ (B : Block) : Z B = B.card / z := by
    simp only [Z, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos (show 0 < zetaReal L β from hz), ENNReal.ofReal_natCast]
    rfl
  have hi (F B : Block) (hF : F.Nonempty) (hd : Disjoint F B) (m : ℕ+) :
      incSum L β F B m = g * z ^ ((m : ℕ) - 1) * F.card * loss m F B := by
    have h := h_exterior_deletion_loss_nonneg L hL1 β hβ F B hd m m.pos
    dsimp only [loss]
    rw [finLift_coe _ F, finLift_coe _ B]
    exact inc_eq (mul_pos hg hx) hz hF B m h.1 h.2.2.1
  have hsum (F : Block) (m : ℕ+) :
      (∑ b ∈ F, ∑ c ∈ F, scalar m F b c) ≤
        row L β F (fun B => mergeRate L F B * B.card * incSum L β F B m +
          mergeRate L F B * (B.card : ℝ≥0∞) ^ (m : ℕ) * incSum L β F B 1) := by
    let j (x : Pt) := (attachWeight L F x).toNNReal
    exact sum_scalar_le hβ F m ((h_additive_weighted_exterior_domain_change L β hβ F j j j).1
      1 m).2.1
  have hnorm (s : ℝ) (hs' : 0 < s) (t : Block → Pt → Pt → ℝ≥0∞)
      (f : Set Pt → Set Pt → ℝ≥0∞)
      (hh : ∀ F : Block, F.Nonempty → (∑ b ∈ F, ∑ c ∈ F, t F b c) ≤
        g ^ 2 * ENNReal.ofReal s * F.card * row L β F (fun B => B.card * f F B)) :
      capped t / ENNReal.ofReal (N * s) ≤ capFactor * pair f :=
    aux25_normalize n α hg hx hl hs' (cap_pair hβ n α _ _ t f hc hh)
  have hfirst (F : Block) (hF : F.Nonempty) :
      (∑ b ∈ F, ∑ c ∈ F, scalar 1 F b c) ≤
        g ^ 2 * ENNReal.ofReal 1 * F.card * row L β F (fun B => B.card * unmarkedTest F B) := by
    refine (hsum F 1).trans ?_
    rw [← one_mul (row L β F _)]
    apply row_mono
    intro B hd
    simp only [hi F B hF hd 1, PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one,
      pow_one, one_mul, ENNReal.ofReal_one, unmarkedTest, ratio,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact aux25_first F.card B.card (mergeRate L F B) g (loss 1 F B) hg0 ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [mul_one] using hnorm 1 zero_lt_one (scalar 1) unmarkedTest hfirst
  · apply hnorm ζ hz (scalar 2) secondTest
    intro F hF
    refine (hsum F 2).trans ?_
    rw [← one_mul (row L β F _)]
    apply row_mono
    intro B hd
    simp only [hi F B hF hd 1, hi F B hF hd 2, PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one,
      Nat.reduceSub, pow_one, one_mul, secondTest, ratio, hZ,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact aux25_second F.card B.card (mergeRate L F B) g z (loss 1 F B) (loss 2 F B)
      hg0 ENNReal.ofReal_ne_top hz0 ENNReal.ofReal_ne_top
  · apply hnorm ζ hz _ (fun A F => Z A * unmarkedTest A F)
    intro F hF
    simp only [← Finset.mul_sum]
    refine (mul_le_mul_right (hsum F 1) _).trans ?_
    apply row_mono
    intro B hd
    simp only [hi F B hF hd 1, PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one,
      pow_one, unmarkedTest, ratio, hZ, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact aux25_marked F.card B.card (mergeRate L F B) g z (loss 1 F B)
      hg0 ENNReal.ofReal_ne_top hz0 ENNReal.ofReal_ne_top
  · intro k _
    have hp (F : Block) (b c : Pt) : phased k F b c ≤ scalar 1 F b c :=
      row_le L β F (fun B => phase_le hβ F B b c k)
    simpa only [mul_one] using hnorm 1 zero_lt_one (phased k) unmarkedTest
      (fun F hF => (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
        hp F b c).trans (hfirst F hF))

end Z6
