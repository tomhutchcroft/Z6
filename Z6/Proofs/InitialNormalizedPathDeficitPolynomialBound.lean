module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

/-!
# Polynomial bounds for the initial normalized path deficits

(H4) compares the entry parameter to the flow parameter. The three hypotheses are not used in the
proof.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

private theorem early_path_sum_le {Cboundary ν ce Ce : ℝ} {R L : ℕ} {β : ℝ≥0}
    (he : F20b.EarlyLossSystem Cboundary R ν ce 1 Ce L β)
    (n : ℕ) [NeZero n] (hn : n ≤ R) (i : Fin n) :
    |normalizedPathDeficit L β n| + |normalizedSecondMomentPathDeficit L β n| +
      |spatialPathDeficitCoeff L β n| + |normalizedMarkedPathDeficit L β n i| ≤
        4 * (Ce * entryJ L ^ (-ν)) := by
  have hs := ((he n hn).2.2.2.2.2.2 i).2.2
  have hb : (β : ℝ).toNNReal = β := by simp
  simp only [hb] at hs
  change 0 ≤ normalizedPathDeficit L β n ∧ 0 ≤ normalizedSecondMomentPathDeficit L β n ∧
    0 ≤ spatialPathDeficitCoeff L β n ∧ 0 ≤ normalizedMarkedPathDeficit L β n i ∧
    max (max (normalizedPathDeficit L β n) (normalizedSecondMomentPathDeficit L β n))
      (max (spatialPathDeficitCoeff L β n) (normalizedMarkedPathDeficit L β n i)) ≤
        Ce * entryJ L ^ (-ν) ∧ _ at hs
  obtain ⟨hh, hk, hx, ha, hm, -⟩ := hs
  rw [abs_of_nonneg hh, abs_of_nonneg hk, abs_of_nonneg hx, abs_of_nonneg ha]
  rw [max_le_iff, max_le_iff, max_le_iff] at hm
  linarith only [hm.1.1, hm.1.2, hm.2.1, hm.2.2]

/-- The initial intensity is the subcritical intensity at this susceptibility time. -/
theorem initial_normalized_path_deficit_polynomial_bound_of_inputs
    (h_path_and_attachment_spatial_moment_bounds : ∀
      (n : ℕ) (_inst : NeZero n) (j : ℕ) (_hj : 1 ≤ j)
      (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let Shape := Finset Site
          let Tuple := Fin n → Shape
          let Test := Site → ℂ
          let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
          let one : LabelWeight := fun _ _ _ _ => 1
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let U := fun A : Tuple => pathUnion A
          let path := fun (w : LabelWeight)
              (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
            rootBracketComplex L β fun η => finLift fun F =>
              ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
                ((pathWeight L A.val).toReal : ℂ) *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                  (w η A.val b c : ℂ) *
                  ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                    (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
          let D := fun (f : Test) (U : Shape) (u v : Site) =>
            ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
          let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
          let X := fun (w : LabelWeight) (f : Test) =>
            path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
          let Y := fun (w : LabelWeight) (f : Test) =>
            path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
              (fun z => f (-z)) ∂percolationMeasure L β
          let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
          let B := flowB L β

          (H one weight).re ≤ C * χ ^ (n + 2) * G ^ (n - 1) * B ^ (n - 1) ∧
          (X one weight + Y one weight).re ≤ C * χ ^ (n + 3) * G ^ (n - 1) * B ^ (n - 1) ∧
          (n = 1 →
            (labelledAttachmentX L β weight (fun _ => 1) +
              labelledAttachmentY L β weight (fun _ => 1)).re ≤ C * χ ^ 4) ∧
          let integrand := fun η : Bond → Bool => ∑' c : cluster η (0 : Site),
            ((pivotalDist η (0 : Site) c : ℝ) / clockScale L β) ^ (n - 1) * (weight c).re
          Integrable integrand (percolationMeasure L β) ∧
          (G * χ) ^ (n - 1) * (∫ η, integrand η ∂percolationMeasure L β) ≤
            C * χ * (G * χ) ^ (n - 1) * B ^ (n - 1))
    (h_path_switching_collapse_identity : ∀
      (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ₀ : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (_inst : NeZero n),
      let Site := Fin 6 → ℤ
      let shift (x : Site) (e : Bond) : Bond :=
        ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
      let exteriorTest {E : Type} [MeasurableSpace E]
          (ψ : Finset Site → Site → Site → (Bond → Bool) → E) :=
        (∀ F b c, Measurable (ψ F b c)) ∧
        (∀ F b c (ω : Bond → Bool) x,
          ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) (ω ∘ shift (-x)) = ψ F b c ω)
      let left (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
          (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
        rootBracket L β (fun ω K =>
          ∑' A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
            let F := pathUnion A.val
            pathWeight L A.val * mark A.val *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω))
      let right (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
          (mark : Finset Site → ℝ≥0∞) :=
        rootBracket L β (fun ω K =>
          finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
            ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * mark F * ψ F b c (closeAt F ω)) K)
      let switch := switchingFactor L β
      (∀ ψ, exteriorTest ψ →
        left ψ (fun _ => 1) = ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun _ => 1) ∧
        ∀ i : Fin n, left ψ (fun A => (A i).card) ≤
          ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun F => F.card)) ∧
      ∀ ψ : Finset Site → Site → Site → (Bond → Bool) → ℂ, exteriorTest ψ →
        let absTest := fun F b c ω => ‖ψ F b c ω‖ₑ
        right absTest (fun _ => 1) < ⊤ →
        let lhs := fun (ω : Bond → Bool) (K : Set Site) =>
          ∑' A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
            let F := pathUnion A.val
            (pathWeight L A.val).toReal *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω)
        let rhs := fun (ω : Bond → Bool) (K : Set Site) =>
          finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
            ((pivotalDist ω b c).choose (n - 1) : ℂ) * ψ F b c (closeAt F ω)) K
        left absTest (fun _ => 1) < ⊤ ∧
        Integrable (fun ω => lhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        Integrable (fun ω => rhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs)
    (h_stopped_normalized_volume_moments : ∀
      (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (N : ℕ) (Cboundary ν ce Ce : ℝ) (hν : 0 < ν) (hce : 0 < ce) (hCe : 0 < Ce)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ M : ℝ, ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
        F20b.EarlyLossSystem Cboundary (N + 2) ν ce 1 Ce L βs →
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
          |normalizedPathDeficit L βs n| + |normalizedSecondMomentPathDeficit L βs n| +
            |spatialPathDeficitCoeff L βs n| + |normalizedMarkedPathDeficit L βs n i| ≤
            C * flowLambda L βs ^ (-A) := by
  -- The H5 bound is already at the desired time and covers every requested rank.
  have _ := h_path_and_attachment_spatial_moment_bounds
  have _ := h_path_switching_collapse_identity
  have _ := h_stopped_normalized_volume_moments
  have _ := hce
  have _ := hδ
  have _ := hc₀₁
  intro M
  refine ⟨ν, hν, 4 * Ce * c₀ ^ (-ν), by positivity, 1, ?_⟩
  intro L hL T hhist β hβ ht he n _ hn i
  have ht' : flowTime L β ≤ entryS0 L := ht.le.trans (half_le_self (sq_nonneg (entryR L)))
  obtain ⟨-, hlo, hhi, -⟩ := hhist.2 β hβ ht.ge ht'
  have hpos := (mul_pos hc₀ (entryJ_pos hL)).trans_le hlo
  have hscale : c₀ * flowLambda L β ≤ entryJ L := (le_inv_mul_iff₀ hc₀).mp hhi
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ hpos) hscale (neg_nonpos.mpr hν.le)
  rw [Real.mul_rpow hc₀.le hpos.le] at hp
  calc
    _ ≤ 4 * (Ce * entryJ L ^ (-ν)) := early_path_sum_le he n hn i
    _ ≤ 4 * (Ce * (c₀ ^ (-ν) * flowLambda L β ^ (-ν))) := by gcongr
    _ = _ := by simp only [mul_assoc]

end Z6
