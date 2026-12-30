module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
import Z6.Foundations.FlowVariables
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.MarkedAttachmentMeans
import Z6.Evolution.SpatialMassIdentities
import Z6.Proofs.EntryInitialVolumeDriftAux
import Z6.Proofs.EntryInitialVolumeDriftAux2
import Z6.Proofs.EntryInitialVolumeDriftAux3

/-!
# Initial volume drift at the entry intensity

The conditional theorem combines the second attachment deletion loss, the marked two-point tree
bounds, the moment generator and the walk bounds.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem aux24_aux_prod_le (a l : ℝ) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    (1 + l / 100) * (a + l / 100) ≤ (1 + a) * (1 + l) ^ 2 := by
  have h1 : 1 + l / 100 ≤ 1 + l := by linarith
  have h2 : a + l / 100 ≤ (1 + a) * (1 + l) := by nlinarith [mul_nonneg ha hl]
  calc (1 + l / 100) * (a + l / 100) ≤ (1 + l) * ((1 + a) * (1 + l)) :=
        mul_le_mul h1 h2 (by linarith) (by linarith)
    _ = (1 + a) * (1 + l) ^ 2 := by ring

theorem entry_initial_volume_drift_of_inputs
    (h_entry_second_attachment_deletion_loss : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)),
      let χ := susceptibility L β
      let m₂ := volumeMoment L β 2
      let J := fun z => ENNReal.ofReal (interaction L z)
      let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ twoPoint L β) z +
        χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
      let S₂ := attachMoment L β A 2
      m₂ < ⊤ ∧ S₂ ≤ (A.card : ℝ≥0∞) * m₂ ∧
        (A.card : ℝ≥0∞) * m₂ - S₂ ≤ pairEnergySum k₂ A)
    (h_entry_marked_two_point_tree_bounds : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let χ := susceptibility L β
      ∀ z, volumeMarkedTwoPoint L β z ≤ χ * τ2 z ∧
        volumeSquaredMarkedTwoPoint L β z ≤ χ ^ 3 * τ2 z + 2 * χ ^ 2 * (τ ⋆ᵣ₊ τ2) z)
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_entry_walk_initial_bounds :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let χ := chiReal L β
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
          let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
          (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
          DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
          1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
          C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
          0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
          (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
          (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) :
    let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    let majorant (L : ℕ) :=
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L (βe L)
      let τ2 := τ ⋆ᵣ₊ τ
      (⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z) +
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L (βe L)
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      (βe L : ℝ≥0∞) < criticalIntensity L ∧ majorant L < ⊤ ∧
      0 < flowV L (βe L) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
      |vRate L (βe L)| ≤ C * (majorant L).toReal) ∧
    Tendsto (fun L : ℕ => (majorant L).toReal) atTop (𝓝 0) := by
  intro βe majorant
  obtain ⟨C0, hC0, hwalk⟩ := h_entry_walk_initial_bounds
  have hβe : ∀ L : ℕ, 1 ≤ L → ((βe L : ℝ≥0) : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ) := by
    intro L hL
    exact Real.coe_toNNReal _ (sub_nonneg.2 (Real.rpow_le_one (entryJ_pos hL).le
      (Auxiliary520.entryJ_lt_one hL).le (by norm_num)))
  have point : ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, β ≤ βe L →
      (β : ℝ≥0∞) < criticalIntensity L ∧
      0 < flowG L β ∧ 0 < flowV L β ∧ 0 < chiReal L β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (β : ℝ) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (β : ℝ) ∧
      (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
        (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) ≤
          ENNReal.ofReal (C0 * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))) ∧
      (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
        ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) ≤
          ENNReal.ofReal (C0 * entryJ L * chiReal L β) ∧
      ∃ w : ℝ, 0 ≤ 1 - flowG L β ∧ 1 - flowG L β ≤
          (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
            (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0).toReal ∧ 0 ≤ w ∧
        w ≤ 2 * (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0).toReal +
        2 * (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0).toReal /
          (chiReal L β * flowV L β) ∧
        vRate L β = 3 * ((1 - flowG L β) - w) / flowG L β := by
    intro L hL β hβ
    obtain ⟨hcrit, hχtop, hdχ, hχ1, hχ2, hχ3, hχ4, hG0, hK3top, hGK3, hS3, hS4, -, -⟩ :=
      hwalk L hL β hβ
    obtain ⟨-, hmean, -, -, hdiff, -⟩ := h_moment_generator L hL β hcrit
    obtain ⟨-, hD2, -⟩ := marked_attachment_means_of_inputs h_moment_generator
      (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
      (fun L β hβ => spatial_mass_identities_of_inputs h_moment_generator hβ) hL hcrit
    have hcrit' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    have hχpos : 0 < chiReal L β := chiReal_pos hcrit'
    have hK4top : (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
        ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((le_iSup (fun z => ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
        ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) 0).trans hS4)
    obtain ⟨hG, hV, w, hw0, hw, hvw⟩ := Auxiliary520.drift_formula hL hcrit hmean hD2
      (fun A => ⟨(h_entry_second_attachment_deletion_loss L hL β hcrit A).2.1,
        (h_entry_second_attachment_deletion_loss L hL β hcrit A).2.2⟩)
      (fun z => (h_entry_marked_two_point_tree_bounds L β hcrit z).1) hK3top.ne hK4top
    refine ⟨hcrit, hG, hV, hχpos, hdiff, ?_, hS3, hS4, w, hG0, hGK3, hw0, hw, hvw⟩
    exact (hdχ.log hχpos.ne')
  -- the majorant at the entry intensity
  have hmaj : ∀ L : ℕ, 1 ≤ L → majorant L < ⊤ ∧
      (majorant L).toReal =
        (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L (βe L) ⋆ᵣ₊ (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z).toReal +
        (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)) ⋆ᵣ₊
            (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z).toReal / chiReal L (βe L) := by
    intro L hL
    obtain ⟨hcrit, -, -, -, -, -, hS3, hS4, -⟩ := point L hL (βe L) le_rfl
    have h3 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS3
    have h4 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS4
    have hχ0 : susceptibility L (βe L) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_susceptibility L (βe L))).ne'
    have hχt : susceptibility L (βe L) ≠ ⊤ := (susceptibility_lt_top hcrit).ne
    change (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L (βe L) ⋆ᵣ₊ (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z) +
        (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)) ⋆ᵣ₊
            (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z) / susceptibility L (βe L) < ⊤ ∧ _
    refine ⟨ENNReal.add_lt_top.2 ⟨h3.lt_top, ENNReal.div_lt_top h4 hχ0⟩, ?_⟩
    rw [ENNReal.toReal_add h3 (ENNReal.div_ne_top h4 hχ0), ENNReal.toReal_div, chiReal_coe]
  -- the unconditional bound
  have hU : ∀ L : ℕ, 1 ≤ L → 0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧
      |vRate L (βe L)| ≤ 3 / flowG L (βe L) * (3 + 2 / flowV L (βe L)) * (majorant L).toReal := by
    intro L hL
    obtain ⟨hcrit, hG, hV, hχ, -, -, hS3, hS4, w, h1G, h1k, hw0, hw, hvw⟩ :=
      point L hL (βe L) le_rfl
    obtain ⟨-, hmr⟩ := hmaj L hL
    refine ⟨hG, hV, ?_⟩
    have h3 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS3
    have h4 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS4
    have hk3 : (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L (βe L) ⋆ᵣ₊ (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) 0).toReal ≤
        (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L (βe L) ⋆ᵣ₊ (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z).toReal :=
      ENNReal.toReal_mono h3 (le_iSup (fun z => ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L (βe L) ⋆ᵣ₊ (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z) 0)
    have hk4 : (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)) ⋆ᵣ₊
            (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) 0).toReal ≤
        (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)) ⋆ᵣ₊
            (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z).toReal :=
      ENNReal.toReal_mono h4 (le_iSup (fun z => ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)) ⋆ᵣ₊
            (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z) 0)
    have habs := Auxiliary520.abs_v_le hG hV hχ ENNReal.toReal_nonneg ENNReal.toReal_nonneg h1G h1k hw0
      hw hvw
    have hpos : 0 ≤ 3 / flowG L (βe L) * (3 + 2 / flowV L (βe L)) := by positivity
    refine habs.trans ?_
    rw [hmr]
    exact mul_le_mul_of_nonneg_left (by gcongr) hpos
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ∀ L, ℓ L = Real.log ((1 - ((βe L : ℝ≥0) : ℝ))⁻¹) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨e3, he3⟩ : ∃ e3 : ℕ → ℝ, ∀ L, e3 L = C0 * entryJ L * (1 + ℓ L) := ⟨_, fun _ => rfl⟩
  have hC0pos : 0 < C0 := lt_of_lt_of_le zero_lt_one hC0
  have hone : ∀ L : ℕ, 1 ≤ L → 1 - ((βe L : ℝ≥0) : ℝ) = entryJ L ^ (1 / 100 : ℝ) := by
    intro L hL
    rw [hβe L hL]
    ring
  have hpowpos : ∀ L : ℕ, 1 ≤ L → 0 < entryJ L ^ (1 / 100 : ℝ) := fun L hL =>
    Real.rpow_pos_of_pos (entryJ_pos hL) _
  have hℓeq : ∀ L : ℕ, 1 ≤ L → ℓ L = (1 / 100) * Real.log (entryJ L)⁻¹ := by
    intro L hL
    rw [hℓ, hone L hL, Real.log_inv, Real.log_rpow (entryJ_pos hL), Real.log_inv]
    ring
  have hlogJ : ∀ L : ℕ, 1 ≤ L → 0 ≤ Real.log (entryJ L)⁻¹ := by
    intro L hL
    rw [Real.log_inv]
    exact neg_nonneg.2 (Real.log_nonpos (entryJ_pos hL).le (Auxiliary520.entryJ_lt_one hL).le)
  have hℓ0 : ∀ L : ℕ, 1 ≤ L → 0 ≤ ℓ L := by
    intro L hL
    rw [hℓeq L hL]
    exact mul_nonneg (by norm_num) (hlogJ L hL)
  have he3pos : ∀ L : ℕ, 1 ≤ L → 0 < e3 L := by
    intro L hL
    rw [he3]
    have := hℓ0 L hL
    have := entryJ_pos hL
    positivity
  have he43 : ∀ L : ℕ, 1 ≤ L → C0 * entryJ L ≤ e3 L := by
    intro L hL
    rw [he3]
    have h1 := hℓ0 L hL
    have h2 : 0 ≤ C0 * entryJ L := (mul_pos hC0pos (entryJ_pos hL)).le
    nlinarith
  have hlb : ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, β ≤ βe L →
      0 ≤ C0 * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ∧
        C0 * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ≤ e3 L := by
    intro L hL β hβ
    have hβr : (β : ℝ) ≤ ((βe L : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 hβ
    have hpe := hpowpos L hL
    have hpos1 : 0 < 1 - ((βe L : ℝ≥0) : ℝ) := by rw [hone L hL]; exact hpe
    have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
    have hpos2 : 0 < 1 - (β : ℝ) := by linarith
    have hlog0 : 0 ≤ Real.log ((1 - (β : ℝ))⁻¹) := by
      rw [Real.log_inv]
      exact neg_nonneg.2 (Real.log_nonpos hpos2.le (by linarith))
    have hlog1 : Real.log ((1 - (β : ℝ))⁻¹) ≤ ℓ L := by
      rw [hℓ, Real.log_inv, Real.log_inv]
      exact neg_le_neg (Real.log_le_log hpos1 (by linarith))
    have hJ := entryJ_pos hL
    refine ⟨by positivity, ?_⟩
    rw [he3]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos hC0pos hJ).le
  -- pointwise facts along the entry range, under the smallness condition `e3 ≤ 1/2`
  have hpt : ∀ L : ℕ, 1 ≤ L → e3 L ≤ 1 / 2 → ∀ β : ℝ≥0, β ≤ βe L →
      (β : ℝ≥0∞) < criticalIntensity L ∧ 1 / 2 ≤ flowG L β ∧ 0 < flowV L β ∧ 0 < chiReal L β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (β : ℝ) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (β : ℝ) ∧
      -(12 * (e3 L * flowV L β + C0 * entryJ L)) ≤ flowV L β * vRate L β := by
    intro L hL he β hβ
    obtain ⟨hcrit, hG, hV, hχ, hd1, hd2, hS3, hS4, w, h1G, h1k, hw0, hw, hvw⟩ :=
      point L hL β hβ
    obtain ⟨hlb0, hlb1⟩ := hlb L hL β hβ
    have h3 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS3
    have h4 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS4
    have hk3 : (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0).toReal ≤ e3 L := by
      have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((le_iSup (fun z => ((fun z =>
          ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) 0).trans hS3)
      rw [ENNReal.toReal_ofReal hlb0] at h5
      exact h5.trans hlb1
    have hk4 : (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0).toReal ≤
        C0 * entryJ L * chiReal L β := by
      have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((le_iSup (fun z => ((fun z =>
          ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
            (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) 0).trans hS4)
      rwa [ENNReal.toReal_ofReal (by have := entryJ_pos hL; positivity)] at h5
    have hGhalf : 1 / 2 ≤ flowG L β := by linarith
    refine ⟨hcrit, hGhalf, hV, hχ, hd1, hd2, ?_⟩
    exact Auxiliary520.key_ineq hV hχ h1G h1k hk3 he hk4 hw0 hw hvw
  -- the Gronwall argument: `V ≥ 1/2` at the entry intensity
  have hV : ∀ L : ℕ, 1 ≤ L → e3 L ≤ 1 / 2 → 12 * e3 L * (Real.log C0 + ℓ L) ≤ 1 / 4 →
      1 / 2 ≤ flowV L (βe L) := by
    intro L hL he hE2
    have hb0 : (0 : ℝ) ≤ ((βe L : ℝ≥0) : ℝ) := (βe L).coe_nonneg
    have he3p := he3pos L hL
    have hJ := entryJ_pos hL
    have hode := Auxiliary520.ode_lower (fun x => Real.log (flowV L x)) (flowTime L)
      ((βe L : ℝ≥0) : ℝ) (12 * e3 L) (C0 * entryJ L / e3 L) hb0
      (by
        intro x hx
        obtain ⟨β', rfl⟩ : ∃ β' : ℝ≥0, (β' : ℝ) = x := ⟨x.toNNReal, Real.coe_toNNReal _ hx.1⟩
        exact (hpt L hL he β' (NNReal.coe_le_coe.1 hx.2)).2.2.2.2.1)
      (by
        intro x hx
        obtain ⟨β', rfl⟩ : ∃ β' : ℝ≥0, (β' : ℝ) = x := ⟨x.toNNReal, Real.coe_toNNReal _ hx.1⟩
        exact (hpt L hL he β' (NNReal.coe_le_coe.1 hx.2)).2.2.2.2.2.1)
      (by
        intro x hx
        obtain ⟨β', rfl⟩ : ∃ β' : ℝ≥0, (β' : ℝ) = x :=
          ⟨x.toNNReal, Real.coe_toNNReal _ hx.1.le⟩
        obtain ⟨hcrit, hGh, hV, hχ, -, -, hk⟩ :=
          hpt L hL he β' (NNReal.coe_le_coe.1 hx.2.le)
        have hcrit' : ENNReal.ofReal (β' : ℝ) < criticalIntensity L := by
          rwa [ENNReal.ofReal_coe_nnreal]
        have hT : derivWithin (flowTime L) (Set.Ici 0) (β' : ℝ) = flowG L β' * chiReal L β' :=
          derivWithin_flowTime β'.coe_nonneg hcrit'
        have hTpos : 0 < flowG L β' * chiReal L β' := by
          have := hGh; positivity
        have hvr : vRate L β' = derivWithin (fun b => Real.log (flowV L b)) (Set.Ici 0) (β' : ℝ) /
            derivWithin (flowTime L) (Set.Ici 0) (β' : ℝ) := rfl
        have hD : derivWithin (fun b => Real.log (flowV L b)) (Set.Ici 0) (β' : ℝ) =
            vRate L β' * (flowG L β' * chiReal L β') := by
          rw [hvr, hT]
          field_simp
        have hexp : Real.exp (Real.log (flowV L (β' : ℝ))) = flowV L β' := Real.exp_log hV
        show -(12 * e3 L * (Real.exp (Real.log (flowV L (β' : ℝ))) + C0 * entryJ L / e3 L)) *
            derivWithin (flowTime L) (Set.Ici 0) (β' : ℝ) ≤
          Real.exp (Real.log (flowV L (β' : ℝ))) *
            derivWithin (fun b => Real.log (flowV L b)) (Set.Ici 0) (β' : ℝ)
        rw [hexp, hT, hD]
        have hc : 12 * e3 L * (C0 * entryJ L / e3 L) = 12 * (C0 * entryJ L) := by
          field_simp
        have := mul_le_mul_of_nonneg_right hk hTpos.le
        calc -(12 * e3 L * (flowV L β' + C0 * entryJ L / e3 L)) * (flowG L β' * chiReal L β')
            = -(12 * (e3 L * flowV L β' + C0 * entryJ L)) * (flowG L β' * chiReal L β') := by
              have : 12 * e3 L * (flowV L β' + C0 * entryJ L / e3 L) =
                  12 * (e3 L * flowV L β' + C0 * entryJ L) := by
                rw [mul_add, hc]; ring
              rw [this]
          _ ≤ _ := this
          _ = _ := by ring)
    -- values at `0` and at the entry intensity
    obtain ⟨hcr0, -, -, h01, -, -, -, -, -, -, -, -, -, -⟩ := hwalk L hL 0 (zero_le)
    have hcr0' : ENNReal.ofReal (0 : ℝ) < criticalIntensity L := by simpa using hcr0
    have hc0 : chiReal L 0 = 1 := by
      simp only [NNReal.coe_zero, sub_zero] at h01
      have hge := one_le_chiReal hcr0'
      have hle : chiReal L 0 ≤ 1 := (one_le_inv₀ (by linarith)).1 h01
      exact le_antisymm hle hge
    have hV0 : 1 ≤ flowV L 0 := by
      unfold flowV
      rw [hc0]
      simpa using one_le_zetaReal hcr0'
    have ht0 : flowTime L 0 = 0 := by
      unfold flowTime
      rw [hc0]
      simp
    obtain ⟨hcrb, -, -, -, -, -, hχub, -, -, -, -, -, -, -⟩ := hwalk L hL (βe L) le_rfl
    have hcrb' : ENNReal.ofReal ((βe L : ℝ≥0) : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    have hpos1 : 0 < 1 - ((βe L : ℝ≥0) : ℝ) := by rw [hone L hL]; exact hpowpos L hL
    have htb0 : 0 ≤ flowTime L ((βe L : ℝ≥0) : ℝ) :=
      Real.log_nonneg (one_le_chiReal hcrb')
    have htb : flowTime L ((βe L : ℝ≥0) : ℝ) ≤ Real.log C0 + ℓ L := by
      unfold flowTime
      calc Real.log (chiReal L ((βe L : ℝ≥0) : ℝ))
          ≤ Real.log (C0 * (1 - ((βe L : ℝ≥0) : ℝ))⁻¹) :=
            Real.log_le_log (chiReal_pos hcrb') hχub
        _ = Real.log C0 + ℓ L := by
            rw [Real.log_mul hC0pos.ne' (inv_ne_zero hpos1.ne'), hℓ]
    have hVp0 : 0 < flowV L 0 := flowV_pos hcr0'
    have hVpb : 0 < flowV L ((βe L : ℝ≥0) : ℝ) := flowV_pos hcrb'
    have hode' : (flowV L 0 + C0 * entryJ L / e3 L) * Real.exp (12 * e3 L * flowTime L 0) ≤
        (flowV L ((βe L : ℝ≥0) : ℝ) + C0 * entryJ L / e3 L) *
          Real.exp (12 * e3 L * flowTime L ((βe L : ℝ≥0) : ℝ)) := by
      simpa only [Real.exp_log hVp0, Real.exp_log hVpb] using hode
    have hc0' : 0 ≤ C0 * entryJ L / e3 L := by
      have := (mul_pos hC0pos hJ).le
      positivity
    have hc1 : C0 * entryJ L / e3 L ≤ 1 := by
      rw [div_le_one he3p]
      exact he43 L hL
    have hs : 12 * e3 L * flowTime L ((βe L : ℝ≥0) : ℝ) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left htb (by positivity)).trans hE2
    exact Auxiliary520.V_ge_half hV0 ht0 htb0 hc0' hc1 (by positivity) hs hode'
  -- smallness for large `L`
  have hC0log : 0 ≤ Real.log C0 := Real.log_nonneg hC0
  have hg1 : ∀ L : ℕ, 1 ≤ L → e3 L ≤ C0 * (entryJ L * (1 + Real.log (entryJ L)⁻¹)) := by
    intro L hL
    rw [he3, hℓeq L hL]
    have := hlogJ L hL
    have := entryJ_pos hL
    have h2 : 0 ≤ C0 * entryJ L := by positivity
    nlinarith
  have hg2 : ∀ L : ℕ, 1 ≤ L → 12 * e3 L * (Real.log C0 + ℓ L) ≤
      12 * C0 * (1 + Real.log C0) * (entryJ L * (1 + Real.log (entryJ L)⁻¹) ^ 2) := by
    intro L hL
    have h1 := aux24_aux_prod_le (Real.log C0) (Real.log (entryJ L)⁻¹) hC0log (hlogJ L hL)
    have hJ := entryJ_pos hL
    rw [he3, hℓeq L hL]
    have h2 : 0 ≤ 12 * C0 * entryJ L := by positivity
    calc 12 * (C0 * entryJ L * (1 + 1 / 100 * Real.log (entryJ L)⁻¹)) *
          (Real.log C0 + 1 / 100 * Real.log (entryJ L)⁻¹)
        = 12 * C0 * entryJ L * ((1 + Real.log (entryJ L)⁻¹ / 100) *
            (Real.log C0 + Real.log (entryJ L)⁻¹ / 100)) := by ring
      _ ≤ 12 * C0 * entryJ L * ((1 + Real.log C0) * (1 + Real.log (entryJ L)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [h1]) h2
      _ = _ := by ring
  have hlim1 : Tendsto (fun L : ℕ => C0 * (entryJ L * (1 + Real.log (entryJ L)⁻¹))) atTop
      (𝓝 0) := by
    simpa using (Auxiliary520.tendsto_j_log.1).const_mul C0
  have hlim2 : Tendsto (fun L : ℕ => 12 * C0 * (1 + Real.log C0) *
      (entryJ L * (1 + Real.log (entryJ L)⁻¹) ^ 2)) atTop (𝓝 0) := by
    simpa using (Auxiliary520.tendsto_j_log.2).const_mul (12 * C0 * (1 + Real.log C0))
  have hev : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ e3 L ≤ 1 / 2 ∧
      12 * e3 L * (Real.log C0 + ℓ L) ≤ 1 / 4 := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 hlim1).2 (1 / 2) (by norm_num),
      (tendsto_order.1 hlim2).2 (1 / 4) (by norm_num)] with L hL h1 h2
    exact ⟨hL, (hg1 L hL).trans h1.le, (hg2 L hL).trans h2.le⟩
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hev
  refine ⟨⟨42 + ∑ L ∈ Finset.range L0,
      |3 / flowG L (βe L) * (3 + 2 / flowV L (βe L))|, by positivity, ?_⟩, ?_⟩
  · intro L hL
    obtain ⟨hcrit, -, hVp, -, hd1, hd2, -⟩ := point L hL (βe L) le_rfl
    obtain ⟨hmt, -⟩ := hmaj L hL
    obtain ⟨hGp, hVp', hUb⟩ := hU L hL
    refine ⟨hcrit, hmt, hVp, hd2, hd1, ?_⟩
    have hM : 0 ≤ (majorant L).toReal := ENNReal.toReal_nonneg
    by_cases hLL : L0 ≤ L
    · obtain ⟨-, he, hE2⟩ := hL0 L hLL
      obtain ⟨-, hGh, -, -, -, -, -⟩ := hpt L hL he (βe L) le_rfl
      have hVh := hV L hL he hE2
      have hcoef : 3 / flowG L (βe L) * (3 + 2 / flowV L (βe L)) ≤ 42 := by
        have h1 : 3 / flowG L (βe L) ≤ 6 := by
          rw [div_le_iff₀ hGp]; linarith
        have h2 : 2 / flowV L (βe L) ≤ 4 := by
          rw [div_le_iff₀ hVp']; linarith
        have h3 : 0 ≤ 3 / flowG L (βe L) := by positivity
        nlinarith
      refine hUb.trans (mul_le_mul_of_nonneg_right ?_ hM)
      have : (42 : ℝ) ≤ 42 + ∑ L ∈ Finset.range L0, |3 / flowG L (βe L) *
          (3 + 2 / flowV L (βe L))| := by
        have := Finset.sum_nonneg (fun L (_ : L ∈ Finset.range L0) =>
          abs_nonneg (3 / flowG L (βe L) * (3 + 2 / flowV L (βe L))))
        linarith
      linarith
    · have hmem : L ∈ Finset.range L0 := Finset.mem_range.2 (not_le.1 hLL)
      refine hUb.trans (mul_le_mul_of_nonneg_right ?_ hM)
      have h1 : |3 / flowG L (βe L) * (3 + 2 / flowV L (βe L))| ≤ ∑ L ∈ Finset.range L0,
          |3 / flowG L (βe L) * (3 + 2 / flowV L (βe L))| :=
        Finset.single_le_sum (f := fun L => |3 / flowG L (βe L) * (3 + 2 / flowV L (βe L))|)
          (fun _ _ => abs_nonneg _) hmem
      have h2 := le_abs_self (3 / flowG L (βe L) * (3 + 2 / flowV L (βe L)))
      linarith
  · have hup : Tendsto (fun L : ℕ => 2 * (C0 * (entryJ L * (1 + Real.log (entryJ L)⁻¹))))
        atTop (𝓝 0) := by
      simpa using hlim1.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun L => ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    obtain ⟨hcrit, -, -, hχ, -, -, hS3, hS4, -⟩ := point L hL (βe L) le_rfl
    obtain ⟨-, hmr⟩ := hmaj L hL
    obtain ⟨hlb0, hlb1⟩ := hlb L hL (βe L) le_rfl
    rw [hmr]
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS3
    rw [ENNReal.toReal_ofReal hlb0] at h3
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS4
    rw [ENNReal.toReal_ofReal (by have := entryJ_pos hL; positivity)] at h4
    have h5 : (⨆ z, ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
          ((twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)) ⋆ᵣ₊
            (twoPoint L (βe L) ⋆ᵣ₊ twoPoint L (βe L)))) z).toReal /
        chiReal L (βe L) ≤ C0 * entryJ L := by
      rw [div_le_iff₀ hχ]
      exact h4
    have := he43 L hL
    have := hg1 L hL
    linarith
