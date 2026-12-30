module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Foundations.CovarianceSign

/-!
# Row-averaged contact bound

Conditional on the weighted contact bound and the row marginal bounds. The argument in the paper is
conditional Cauchy-Schwarz, `(R_A Y)^2 ≤ D(A) R_A(Y^2)`, followed by the pair identity for `R_A`.
Here the conditional Cauchy-Schwarz is proved by writing the row sum as a sum over the exterior
sites and applying Holder on the product of the percolation measure with counting measure.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary301

/-- Cauchy-Schwarz for the lower integral of a measurable function. -/
theorem cs_lintegral {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) {h : Z → ℝ≥0∞}
    (hh : Measurable h) :
    (∫⁻ z, h z ∂ν) ^ 2 ≤ ν Set.univ * ∫⁻ z, h z ^ 2 ∂ν := by
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ≥0∞)) (g := h) aemeasurable_const hh.aemeasurable
  simp only [Pi.mul_apply, one_mul, one_pow, lintegral_const, ENNReal.rpow_two] at key
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ z, h z ∂ν) ^ 2
      ≤ ((ν Set.univ) ^ (1 / 2 : ℝ) * (∫⁻ z, h z ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = ν Set.univ * ∫⁻ z, h z ^ 2 ∂ν := by
        rw [mul_pow, hsq, hsq]

/-- Cauchy-Schwarz for a weighted countable sum inside an integral. -/
theorem cs_tsum {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S]
    (μ : Measure Ω) [SFinite μ] (w h : S → Ω → ℝ≥0∞) (hw : ∀ x, Measurable (w x))
    (hh : ∀ x, Measurable (h x)) :
    (∫⁻ ω, ∑' x, w x ω * h x ω ∂μ) ^ 2 ≤
      (∫⁻ ω, ∑' x, w x ω ∂μ) * ∫⁻ ω, ∑' x, w x ω * h x ω ^ 2 ∂μ := by
  let W : Ω × S → ℝ≥0∞ := fun z => w z.2 z.1
  let H : Ω × S → ℝ≥0∞ := fun z => h z.2 z.1
  have hW : Measurable W := measurable_from_prod_countable_left (fun x => hw x)
  have hH : Measurable H := measurable_from_prod_countable_left (fun x => hh x)
  let ρ : Measure (Ω × S) := μ.prod Measure.count
  have hint (f : Ω × S → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, f z ∂ρ = ∫⁻ ω, ∑' x, f (ω, x) ∂μ := by
    rw [lintegral_prod _ hf.aemeasurable]
    simp_rw [lintegral_count]
  have hν := cs_lintegral (ρ.withDensity W) hH
  have e1 : ∫⁻ z, H z ∂ρ.withDensity W = ∫⁻ ω, ∑' x, w x ω * h x ω ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul ρ hW hH, hint _ (hW.mul hH)]
    rfl
  have e2 : ρ.withDensity W Set.univ = ∫⁻ ω, ∑' x, w x ω ∂μ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hint _ hW]
  have e3 : ∫⁻ z, H z ^ 2 ∂ρ.withDensity W = ∫⁻ ω, ∑' x, w x ω * h x ω ^ 2 ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul ρ hW (hH.pow_const 2),
      hint _ (hW.mul (hH.pow_const 2))]
    rfl
  rw [e1, e2, e3] at hν
  exact hν

/-- The row sum over the exterior clusters is a sum over the exterior sites. -/
theorem num_eq_sites (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f C
      ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        mergeRate L A (cluster (closeAt A ω) x) * f (cluster (closeAt A ω) x)
      ∂percolationMeasure L β := by
  refine lintegral_congr fun ω => ?_
  exact (tsum_congr fun C => mul_assoc _ _ _).trans
    (Auxiliary57.tsum_exterior_cluster_partition A ω (fun C => mergeRate L A C * f C)).symm

theorem div_sq_le_mul_div {a b c d : ℝ≥0∞} (h : a ^ 2 ≤ b * c) :
    (a / d) ^ 2 ≤ (b / d) * (c / d) := by
  simp only [div_eq_mul_inv]
  calc (a * d⁻¹) ^ 2 = a ^ 2 * d⁻¹ ^ 2 := by ring
    _ ≤ (b * c) * d⁻¹ ^ 2 := by gcongr
    _ = _ := by ring

/-- Conditional Cauchy-Schwarz for the attachment row. -/
theorem sq_row_le (L : ℕ) (β : ℝ≥0) (g den : ℝ≥0∞) (A : Finset (Fin 6 → ℤ)) :
    ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * (mergeRate L A C / g)
      ∂percolationMeasure L β) / den) ^ 2 ≤
    ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C
      ∂percolationMeasure L β) / den) *
    ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * (mergeRate L A C / g) ^ 2
      ∂percolationMeasure L β) / den) := by
  have e1 := num_eq_sites L β A (fun C => mergeRate L A C / g)
  have e2 := num_eq_sites L β A (fun _ => (1 : ℝ≥0∞))
  have e3 := num_eq_sites L β A (fun C => (mergeRate L A C / g) ^ 2)
  beta_reduce at e1 e2 e3
  simp only [mul_one] at e2
  rw [e1, e2, e3]
  have hw : ∀ x : {x : Fin 6 → ℤ // x ∉ A},
      Measurable fun ω => mergeRate L A (cluster (closeAt A ω) x) := fun x =>
    (Auxiliary2966.mergeRate_measurable L A).comp (measurable_clusterOff A x)
  have hh : ∀ x : {x : Fin 6 → ℤ // x ∉ A},
      Measurable fun ω => mergeRate L A (cluster (closeAt A ω) x) / g := fun x =>
    (hw x).div_const g
  have hcs := cs_tsum (percolationMeasure L β)
    (fun (x : {x : Fin 6 → ℤ // x ∉ A}) ω => mergeRate L A (cluster (closeAt A ω) x))
    (fun (x : {x : Fin 6 → ℤ // x ∉ A}) ω => mergeRate L A (cluster (closeAt A ω) x) / g) hw hh
  exact div_sq_le_mul_div hcs

/-- Pulling a finite constant out of a row. -/
theorem num_mul_const (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) (c den : ℝ≥0∞) (hc : c ≠ ⊤) :
    (∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * (F C * c)
      ∂percolationMeasure L β) / den =
    c * ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * F C
      ∂percolationMeasure L β) / den) := by
  have h : ∀ ω, ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * (F C * c) =
      c * ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * F C := fun ω => by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun C => by ring
  simp_rw [h]
  rw [lintegral_const_mul' _ _ hc, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Monotonicity of the volume-biased expectation, tested on nonempty clusters. -/
theorem volumeBiased_mono_root (L : ℕ) (β : ℝ≥0) {F F' : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ K : Set (Fin 6 → ℤ), (0 : Fin 6 → ℤ) ∈ K → F K ≤ F' K) :
    volumeBiased L β F ≤ volumeBiased L β F' := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right
    (lintegral_mono fun ω => mul_le_mul_right (h _ (mem_cluster_self ω 0)) _) _

end Auxiliary301

theorem conditional_contact_row_second_moment_of_inputs
    (h_pair_weighted_attachment_contact_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1) (_ : δ ≤ 1e-8),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                      f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let D (m : ℕ) := finLift (attachRate L β m)
              let Dstar := fun A => 1 + D 1 A + D 2 A
              let κ : ℝ := (1 / 250 : ℝ) / 8
              E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
                  E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
                ENNReal.ofReal (C * lam ^ (1 + κ)))
    (h_attachment_row_marginal_and_loss_bounds :
      ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
              attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
            (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
              volumeBiased L β (attachmentRow L β f) = pair f) ∧
            ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
              attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧
                contactLoss L β m A B ≤ C / G)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
            ENNReal.ofReal (C * lam ^ (1 + κ)) := by
  obtain ⟨C, hC, L₀, hP⟩ := h_pair_weighted_attachment_contact_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨C', -, hR⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨L₁, hR'⟩ := hR δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨C, hC, max L₀ L₁, fun L hL T hH β hβ hs hT => ?_⟩
  have hP' := hP L (le_of_max_le_left hL) T hH β hβ hs hT
  have hR'' := hR' L (le_of_max_le_right hL) T hH β hβ hs hT
  obtain ⟨hr1, hr2, -⟩ := hR''
  have hG : 0 ≤ flowG L (β : ℝ) :=
    flowG_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])
  have hD : ∀ (k : ℕ) (A : Finset (Fin 6 → ℤ)), 0 ≤ attachRate L β k A := fun k A =>
    div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hG (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
  dsimp only at hP' hr1 hr2 ⊢
  -- the weight whose row is dominated
  have point : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      ((∫⁻ ω, ∑' C : clustersOff A ω,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β))
        ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * A.card)) ^ 2 ≤
      attachmentRow L β (fun A' C =>
        (mergeRate L A' C / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2 *
          ENNReal.ofReal ((1 + finLift (attachRate L β 1) A' + finLift (attachRate L β 2) A') ^ 2))
        A := by
    intro A hA
    have hcs := Auxiliary301.sq_row_le L β (ENNReal.ofReal (flowG L β * chiReal L β))
      (ENNReal.ofReal (flowG L β * chiReal L β * A.card)) A
    have e1 : (∫⁻ ω, ∑' C : clustersOff A ω,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C
        ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * A.card) =
        ENNReal.ofReal (attachRate L β 1 A) := by
      rw [← hr1 A hA, attachmentRow_coe]
      simp only [mul_one]
    rw [e1] at hcs
    refine hcs.trans ?_
    rw [attachmentRow_coe]
    simp only [finLift_coe]
    refine le_of_le_of_eq (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      (Auxiliary301.num_mul_const L β A (fun C => (mergeRate L A C /
        ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2)
        (ENNReal.ofReal ((1 + attachRate L β 1 A + attachRate L β 2 A) ^ 2))
        (ENNReal.ofReal (flowG L β * chiReal L β * A.card)) ENNReal.ofReal_ne_top).symm
    have h1 := hD 1 A
    have h2 := hD 2 A
    nlinarith
  refine (Auxiliary301.volumeBiased_mono_root L β (F' := attachmentRow L β (fun A' C =>
        (mergeRate L A' C / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2 *
          ENNReal.ofReal ((1 + finLift (attachRate L β 1) A' + finLift (attachRate L β 2) A') ^ 2)))
      ?_).trans ?_
  · intro K hK
    by_cases hfin : K.Finite
    · obtain ⟨A, rfl⟩ : ∃ A : Finset (Fin 6 → ℤ), (A : Set (Fin 6 → ℤ)) = K :=
        ⟨hfin.toFinset, hfin.coe_toFinset⟩
      rw [finLift_coe]
      exact point A ⟨0, hK⟩
    · simp [finLift, hfin]
  · rw [hr2]
    exact le_self_add.trans hP'

end Z6

end
