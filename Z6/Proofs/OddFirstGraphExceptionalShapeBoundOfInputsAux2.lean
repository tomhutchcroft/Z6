module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
import Z6.Bridge.Law
import Z6.Foundations.Brackets
import Z6.Proofs.ShellSeedGrowthLowerBoundAux
import Z6.Proofs.ClockThinningInequalityFreeBoxLimitAux2
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2

/-!
# The even leaf sum of the odd-first path

An even leaf attached to a fixed parent shape `B`, sampled as a cluster off `U` in its own
configuration, with an increasing translation-invariant test, costs at most `|B|` times the
full-space expectation of its test: restore its domain (the cluster off `U` is inside the full
cluster), resolve the contact at the leaf end, and translate.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2113

/-- A functional of the cluster of `y` is almost everywhere measurable below `β_c`. -/
theorem aemeasurable_cluster_at {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (y : Fin 6 → ℤ) (G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    AEMeasurable (fun ω => G (cluster ω y)) (percolationMeasure L β) := by
  have hm : Measurable fun ω : Bond → Bool => ∑' A : Finset (Fin 6 → ℤ),
      {ω' : Bond → Bool | cluster ω' y = (A : Set (Fin 6 → ℤ))}.indicator
        (fun _ => G (A : Set (Fin 6 → ℤ))) ω :=
    Measurable.tsum fun A => measurable_const.indicator (measurableSet_cluster_eq y _)
  refine hm.aemeasurable.congr ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  have hfin := hω y
  rw [tsum_eq_single hfin.toFinset]
  · simp
  · intro A hA
    have : cluster ω y ≠ (A : Set (Fin 6 → ℤ)) := by
      intro h
      apply hA
      ext x
      simp [h]
    simp [this]

/-- The even leaf bound. -/
theorem even_leaf_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U B : Finset (Fin 6 → ℤ)) (G : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hmono : ∀ X Y : Set (Fin 6 → ℤ), X ⊆ Y → Y.Finite → G X ≤ G Y)
    (hinv : ∀ (z : Fin 6 → ℤ) X, G ((· + z) '' X) = G X) :
    ∫⁻ ω, ∑' C : clustersOff U ω, mergeRate L C.1 B * G C.1 ∂percolationMeasure L β ≤
      (B.card : ℝ≥0∞) * ∫⁻ ω, G (cluster ω 0) ∂percolationMeasure L β := by
  let c : (Fin 6 → ℤ) → ℝ≥0∞ := fun y =>
    ∑' b : (B : Set (Fin 6 → ℤ)), ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - y))
  have hpt : ∀ᵐ ω ∂percolationMeasure L β,
      ∑' C : clustersOff U ω, mergeRate L C.1 B * G C.1 ≤ ∑' y, c y * G (cluster ω y) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    have h1 : (∑' C : clustersOff U ω, mergeRate L C.1 B * G C.1) =
        ∑' C : clustersOff U ω, ∑' y : C.1, c y * G C.1 := by
      refine tsum_congr fun C => ?_
      rw [mergeRate, ENNReal.tsum_mul_right]
    rw [h1, Auxiliary49.tsum_clustersOff_vertices U ω (fun C y => c y * G C)]
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective
      (Subtype.val_injective (p := fun y : Fin 6 → ℤ => y ∉ U)) (fun y => c y * G (cluster ω y)))
    refine tsum_le_tsum fun y => ?_
    gcongr
    exact hmono _ _ (Auxiliary1007.cluster_closeAt_subset U ω y) (hω y)
  have hc : ∑' y, c y ≤ (B.card : ℝ≥0∞) := by
    rw [tsum_comm]
    calc (∑' b : (B : Set (Fin 6 → ℤ)), ∑' y, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - y)))
        ≤ ∑' _b : (B : Set (Fin 6 → ℤ)), (1 : ℝ≥0∞) := by
          refine tsum_le_tsum fun b => ?_
          calc (∑' y, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - y)))
              = ∑' y, ENNReal.ofReal (interaction L (y - (b : Fin 6 → ℤ))) := by
                refine tsum_congr fun y => ?_
                rw [← Bridge.interaction_neg L, neg_sub]
            _ ≤ 1 := Auxiliary1019.tsum_interaction_sub_le_one L b
      _ = (B.card : ℝ≥0∞) := by
          rw [ENNReal.tsum_const, Finset.coe_sort_coe, ENat.card_eq_coe_fintype_card,
            Fintype.card_coe]
          simp
  have htr (y : Fin 6 → ℤ) :
      ∫⁻ ω, G (cluster ω y) ∂percolationMeasure L β = ∫⁻ ω, G (cluster ω 0) ∂percolationMeasure L β := by
    have := lintegral_cluster_add L β 0 y G
    rw [zero_add] at this
    rw [this]
    exact lintegral_congr fun ω => hinv y _
  calc _ ≤ ∫⁻ ω, ∑' y, c y * G (cluster ω y) ∂percolationMeasure L β := lintegral_mono_ae hpt
    _ = ∑' y, c y * ∫⁻ ω, G (cluster ω 0) ∂percolationMeasure L β := by
      rw [lintegral_tsum fun y => (aemeasurable_cluster_at hβ y G).const_mul _]
      refine tsum_congr fun y => ?_
      rw [lintegral_const_mul'' _ (aemeasurable_cluster_at hβ y G), htr]
    _ = (∑' y, c y) * ∫⁻ ω, G (cluster ω 0) ∂percolationMeasure L β := ENNReal.tsum_mul_right
    _ ≤ _ := by gcongr

/-- The pointwise unit conversion: `n^k = n ζ^(k-1) (n/ζ)^(k-1)` for `n ≥ 1`. -/
theorem card_pow_eq (ζ : ℝ) (hζ : 0 < ζ) (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℝ≥0∞) ^ k = (n : ℝ≥0∞) * (ENNReal.ofReal (ζ ^ ((k : ℤ) - 1)) *
      ENNReal.ofReal (((n : ℝ) / ζ) ^ ((k : ℤ) - 1))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_mul (zpow_nonneg hζ.le _), ← mul_zpow,
    mul_div_cancel₀ _ hζ.ne', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le,
    ← ENNReal.ofReal_pow hn'.le]
  congr 1
  rw [← zpow_one_add₀ hn'.ne', ← zpow_natCast]
  congr 1
  ring

/-- The rooted `k`-th label moment in volume-biased units:
`𝔼[|K|^k f(K)] = χ ζ^(k-1) Ê[Z^(k-1) f]`. -/
theorem lintegral_card_pow_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, finLift (fun A => ((A.card : ℝ≥0∞) ^ k * f A)) (cluster ω 0) ∂percolationMeasure L β =
      susceptibility L β * ENNReal.ofReal (zetaReal L β ^ ((k : ℤ) - 1)) *
        volumeBiased L β (finLift fun A => ENNReal.ofReal
          (normalizedVolume L β A ^ ((k : ℤ) - 1)) * f A) := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hχ0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχt : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  unfold volumeBiased
  have hI : ∀ c x : ℝ≥0∞, susceptibility L β * c * (x / susceptibility L β) = c * x := by
    intro c x
    rw [mul_comm (susceptibility L β) c, mul_assoc, ENNReal.mul_div_cancel hχ0 hχt]
  rw [hI, ← lintegral_const_mul'' _ (Auxiliary2113.aemeasurable_cluster_at hβ 0 (fun C =>
    (C.encard : ℝ≥0∞) * finLift (fun A => ENNReal.ofReal
      (normalizedVolume L β A ^ ((k : ℤ) - 1)) * f A) C))]
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  have hfin := hω 0
  have hne : (hfin.toFinset).Nonempty := ⟨0, by simp [mem_cluster_self]⟩
  have hcl : cluster ω 0 = ((hfin.toFinset : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) := by simp
  rw [hcl, finLift_coe, finLift_coe, Set.encard_coe_eq_coe_finsetCard]
  simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast]
  rw [card_pow_eq _ hζ _ k hne.card_pos]
  ring

/-- The even leaf bound in the finset form of the exposure sums, in volume-biased units:
an even leaf with `k` labels (its contact end and its volume marks) attached to `B` costs at
most `|B| χ ζ^(k-1) Ê[Z^(k-1) f]`. -/
theorem even_leaf_le_finset {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U B : Finset (Fin 6 → ℤ)) (k : ℕ) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hmono : ∀ A A' : Finset (Fin 6 → ℤ), A ⊆ A' → f A ≤ f A')
    (hinv : ∀ (z : Fin 6 → ℤ) A, f (A.image (· + z)) = f A) :
    ∫⁻ ω, ∑' A : Finset (Fin 6 → ℤ), (if (A : Set (Fin 6 → ℤ)) ∈ clustersOff U ω then
        mergeRate L A B * (A.card : ℝ≥0∞) ^ k * f A else 0) ∂percolationMeasure L β ≤
      (B.card : ℝ≥0∞) * (susceptibility L β * ENNReal.ofReal (zetaReal L β ^ ((k : ℤ) - 1)) *
        volumeBiased L β (finLift fun A => ENNReal.ofReal
          (normalizedVolume L β A ^ ((k : ℤ) - 1)) * f A)) := by
  let G : Set (Fin 6 → ℤ) → ℝ≥0∞ := finLift (fun A => ((A.card : ℝ≥0∞) ^ k * f A))
  have hG0 : ∀ X : Set (Fin 6 → ℤ), ¬ X.Finite → G X = 0 := by
    intro X hX
    simp [G, finLift, hX]
  have hGc : ∀ A : Finset (Fin 6 → ℤ), G A = (A.card : ℝ≥0∞) ^ k * f A := fun A => finLift_coe _ A
  have hmonoG : ∀ X Y : Set (Fin 6 → ℤ), X ⊆ Y → Y.Finite → G X ≤ G Y := by
    intro X Y hXY hY
    have hX := hY.subset hXY
    rw [← hX.coe_toFinset, ← hY.coe_toFinset, hGc, hGc]
    have hs : hX.toFinset ⊆ hY.toFinset := Set.Finite.toFinset_subset_toFinset.mpr hXY
    gcongr
    · exact hmono _ _ hs
  have hinvG : ∀ (z : Fin 6 → ℤ) X, G ((· + z) '' X) = G X := by
    intro z X
    by_cases hX : X.Finite
    · have hI : (· + z) '' X = ((hX.toFinset.image (· + z) : Finset _) : Set (Fin 6 → ℤ)) := by
        simp
      have hX' : X = ((hX.toFinset : Finset _) : Set (Fin 6 → ℤ)) := hX.coe_toFinset.symm
      rw [hI, hGc, hinv, Finset.card_image_of_injective _ (add_left_injective z)]
      conv_rhs => rw [hX']
      rw [hGc]
    · have hI : ¬ ((· + z) '' X).Finite := fun h =>
        hX (h.of_finite_image (add_left_injective z).injOn)
      rw [hG0 _ hX, hG0 _ hI]
  have hpt (ω : Bond → Bool) :
      (∑' A : Finset (Fin 6 → ℤ), (if (A : Set (Fin 6 → ℤ)) ∈ clustersOff U ω then
        mergeRate L A B * (A.card : ℝ≥0∞) ^ k * f A else 0)) =
        ∑' C : clustersOff U ω, mergeRate L C.1 B * G C.1 := by
    rw [Auxiliary45.tsum_clustersOff_eq_finset U ω (fun C => mergeRate L C B * G C)
      (fun C hC => by rw [hG0 C hC, mul_zero])]
    refine tsum_congr fun A => ?_
    simp only [Set.indicator_apply, hGc, mul_assoc]
  simp_rw [hpt]
  rw [← lintegral_card_pow_eq hβ k f]
  exact even_leaf_le hβ U B G hmonoG hinvG

end Auxiliary2113
end Z6
