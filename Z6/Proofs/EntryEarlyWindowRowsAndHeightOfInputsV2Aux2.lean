module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
import Z6.Proofs.DyadicTwoSourceMajorantsAux3
import Z6.Proofs.DyadicTwoSourceMajorantsAux4

/-! # Early-window rows and height: assembly of the block estimates -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2619

/-- The six block statements of the two-source majorants, from the per-scale facts on the
history. -/
theorem core_j {L : ℕ} {β : ℝ≥0} {cSrc ς A0 A1 χ d x₀ : ℝ}
    (hc : 0 < cSrc) (hς : 0 < ς) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    {C' : ℝ} (hCC : 256 * cSrc * (1 + A0 * (1 : ℝ) ^ (-ς / 4) + A1) ≤ C')
    (hχ0 : 0 < χ) (hx0 : 0 < x₀) (hd0 : 0 < d)
    {atχ : ℝ → ℝ≥0} {qPart : Fin 2 → ℝ≥0 → (Fin 6 → ℤ) → ℝ} {H : ℝ → ℝ}
    {τ source factor : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ}
    (hb : ∀ s ∈ Icc x₀ χ, (atχ s : ℝ≥0∞) < criticalIntensity L)
    (hH : ∀ s ∈ Icc x₀ χ, 0 ≤ H s ∧ H s ≤ 2 * Real.log (1 / d))
    (hq : ∀ i s x, s ∈ Icc x₀ χ →
      0 ≤ qPart i (atχ s) x ∧ qPart i (atχ s) x ≤ markedKernel L (atχ s) x)
    (hξ : ∀ s ∈ Icc x₀ χ, 0 < corrLength L (atχ s) ∧
      corrLength L β ^ 2 ≤ 2 * (χ / s) * corrLength L (atχ s) ^ 2)
    (hn0 : ∀ s ∈ Icc x₀ χ, scaledNorm L (atχ s) 3 (qPart 0 (atχ s)) ≤
      ENNReal.ofReal (A0 * d ^ (-ς / 8)))
    (hn1 : ∀ s ∈ Icc x₀ χ, scaledNorm L (atχ s) 2 (qPart 1 (atχ s)) ≤
      ENNReal.ofReal (A1 * d ^ (7 / 100 : ℝ)))
    (hmQ : ∀ i x, AEMeasurable (fun s => qPart i (atχ s) x) (volume.restrict (Icc x₀ χ)))
    (hmH : AEMeasurable H (volume.restrict (Icc x₀ χ)))
    (hmS : ∀ A x y, AEMeasurable (fun s => source s A x y) (volume.restrict (Icc x₀ χ)))
    (hmF : ∀ A x y, AEMeasurable (fun s => factor s A x y) (volume.restrict (Icc x₀ χ)))
    (hF : ∀ s ∈ Icc x₀ χ, ∀ A x y, 0 < factor s A x y ∧ factor s A x y ≤ 2)
    (hS0 : ∀ s ∈ Icc x₀ χ, ∀ A x y, 0 ≤ source s A x y)
    (hblk : ∀ z ∈ Icc x₀ χ, ∀ A x y,
      IntervalIntegrable (fun s => factor s A x y * source s A x y) volume (max x₀ (z / 2)) z ∧
      (∫ s in (max x₀ (z / 2))..z, factor s A x y * source s A x y) ≤ 2 * τ z A x y) :
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
          ∀ z ∈ Set.Icc x₀ χ,
          let u := z/χ
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let major (i : Fin 2) (x : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
          let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
              (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
            ENNReal.ofReal (2 * τ z A x y / χ)) ∧
          (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧
          (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal
            (C' * Real.log (1/d) ^ 4 * u)) ∧
          scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
            ENNReal.ofReal (C' *
              Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
          scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
            ENNReal.ofReal (C' *
              Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u) := by
  intro good err herrm herr z hz u block mass ρ major errRow
  set Λ := Real.log (1 / d) with hΛ
  set C := 256 * cSrc * (1 + A0 * (1 : ℝ) ^ (-ς / 4) + A1) with hC
  have hz0 : 0 < z := hx0.trans_le hz.1
  have hblock : block ⊆ Icc x₀ χ := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans hz.2⟩
  have hhalf : ∀ s ∈ block, z / 2 ≤ s := fun s hs => (le_max_right _ _).trans hs.1
  have hl : max x₀ (z / 2) ≤ z := max_le hz.1 (by linarith)
  have hmono : volume.restrict block ≤ volume.restrict (Icc x₀ χ) :=
    Measure.restrict_mono hblock le_rfl
  have hgood : ∀ i s x, s ∈ Icc x₀ χ → 0 ≤ good i s x := fun i s x hs =>
    mul_nonneg (mul_nonneg hc.le (pow_nonneg (hH s hs).1 4)) (hq i s x hs).1
  have hmG : ∀ i x, AEMeasurable (fun s => good i s x) (volume.restrict (Icc x₀ χ)) :=
    fun i x => (aemeasurable_const.mul (hmH.pow_const 4)).mul (hmQ i x)
  have hmM : ∀ A x y, AEMeasurable (fun s => mass A x y s) (volume.restrict (Icc x₀ χ)) :=
    fun A x y => ((hmF A x y).mul (hmS A x y)).div_const χ
  have hD0 : ∀ s ∈ Icc x₀ χ, ∀ A x y,
      0 ≤ good 0 s (y - x) + good 1 s (y - x) + err s A x y := fun s hs A x y =>
    add_nonneg (add_nonneg (hgood 0 s _ hs) (hgood 1 s _ hs)) (herr s hs A x y).1
  have hc1 : ∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
      ∫⁻ s in block, ENNReal.ofReal (mass A x y s) := by
    intro A x y
    have hDm := ((hmG 0 (y - x)).add (hmG 1 (y - x))).add (herrm A x y)
    exact Auxiliary2527.conj1 measurableSet_Icc
      ((((hmM A x y).mul (hmG 0 (y - x))).div hDm).ennreal_ofReal.mono_measure hmono)
      ((((hmM A x y).mul (hmG 1 (y - x))).div hDm).ennreal_ofReal.mono_measure hmono)
      (fun s hs => ⟨hgood 0 s _ (hblock hs), hgood 1 s _ (hblock hs),
        (herr s (hblock hs) A x y).1, fun h0 => div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hF s (hblock hs) A x y).1.le
            (h0 ▸ (herr s (hblock hs) A x y).2)) hχ0.le⟩)
  -- the summed majorants
  have hsum : ∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (32 * cSrc * Λ ^ 4 / χ) * volume block := by
    intro i
    refine Auxiliary2527.tsum_lint_le measurableSet_Icc
      (fun x => (((hmG i x).const_mul 2).div_const χ).ennreal_ofReal.mono_measure hmono)
      (fun s hs => ?_)
    have hsI := hblock hs
    have hcoef : 0 ≤ 2 * cSrc * H s ^ 4 / χ := by
      have := (hH s hsI).1
      positivity
    calc ∑' x, ENNReal.ofReal (2 * good i s x / χ) =
          ∑' x, ENNReal.ofReal (2 * cSrc * H s ^ 4 / χ * qPart i (atχ s) x) := by
          refine tsum_congr fun x => ?_
          congr 1
          simp only [good]
          ring
      _ ≤ ENNReal.ofReal (2 * cSrc * H s ^ 4 / χ) :=
          Auxiliary2527.tsum_ofReal_le (hb s hsI) hcoef (fun x => hq i s x hsI)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Auxiliary2527.num_coeff hc hχ0 (hH s hsI).1 (hH s hsI).2)
  have hfin : ∀ i, (∑' x, major i x) < ⊤ := fun i =>
    lt_of_le_of_lt (hsum i) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt Auxiliary2527.vol_block ENNReal.ofReal_lt_top))
  refine ⟨hc1, fun A x y => ?_, fun i A x y => ?_, fun i => ?_, ?_, ?_⟩
  · -- the block input
    rw [hc1 A x y]
    exact Auxiliary2527.lint_le hl hχ0 (hblk z hz A x y).1
      (fun s hs => mul_nonneg (hF s (hblock hs) A x y).1.le (hS0 s (hblock hs) A x y))
      (hblk z hz A x y).2
  · -- the proportional piece and its majorant
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
      ENNReal.ofReal_le_ofReal ?_)
    have hsI := hblock hs
    exact Auxiliary2527.pt3 (hF s hsI A x y).1 (hF s hsI A x y).2 hχ0 (hgood i s _ hsI) (herr s hsI A x y).2
      (hD0 s hsI A x y)
  · -- the summed bound
    refine (hsum i).trans ((mul_le_mul_right Auxiliary2527.vol_block _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hCc : 16 * cSrc ≤ C := by
      have : 0 ≤ A0 * (1 : ℝ) ^ (-ς / 4) := by positivity
      rw [hC]
      nlinarith
    have hu : u = z / χ := rfl
    rw [hu]
    calc 32 * cSrc * Λ ^ 4 / χ * (z / 2) = 16 * cSrc * Λ ^ 4 * (z / χ) := by
          field_simp; ring
      _ ≤ C * Λ ^ 4 * (z / χ) := by gcongr
      _ ≤ C' * Λ ^ 4 * (z / χ) := by gcongr
  · -- the scaled three-norm of the low majorant
    have h := Auxiliary2527.scaled_major (L := L) (β := β) (p := 3) (by norm_num) (by norm_num)
      measurableSet_Icc
      (fun x => (((hmG 0 x).const_mul 2).div_const χ).ennreal_ofReal.mono_measure hmono)
      (hfin 0)
      (M := 32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (2 : ℝ) *
        (A0 * ((1 : ℝ) ^ (-ς / 4) * d ^ (-ς / 8)))) (fun s hs => ?_)
    · refine h.trans ((mul_le_mul_right Auxiliary2527.vol_block _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((Auxiliary2527.num5b hc hχ0 hz0 hA0 hA1 one_pos hd0).trans
        (by gcongr))
    · have hsI := hblock hs
      obtain ⟨hξb, hξr⟩ := hξ s hsI
      have hs0 : 0 < s := hx0.trans_le hsI.1
      have hcoef : 0 ≤ 2 * cSrc * H s ^ 4 / χ := by
        have := (hH s hsI).1
        positivity
      have hp := Auxiliary2527.pt_norm (L := L) (β := β) (b := atχ s) (p := 3) (by norm_num) (by norm_num)
        hcoef (by positivity : (0 : ℝ) ≤ 2 * (χ / s)) hξb hξr (by norm_num)
        (fun x => (hq 0 s x hsI).1) (hn0 s hsI)
      have he : (6 * (1 - (3 : ℝ≥0∞).toReal⁻¹) / 2) = (2 : ℝ) := by norm_num
      rw [he] at hp
      have hg : ∀ x, 2 * good 0 s x / χ = 2 * cSrc * H s ^ 4 / χ * qPart 0 (atχ s) x := by
        intro x
        simp only [good]
        ring
      rw [show (∑' x, ENNReal.ofReal (2 * good 0 s x / χ) ^ (3 : ℝ≥0∞).toReal) =
          ∑' x, ENNReal.ofReal (2 * cSrc * H s ^ 4 / χ * qPart 0 (atχ s) x) ^
            (3 : ℝ≥0∞).toReal from tsum_congr fun x => by rw [hg x]]
      refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
      exact Auxiliary2527.num5 hc hχ0 hz0 (hhalf s hs) (hH s hsI).1 (hH s hsI).2 hA0 one_pos hd0 hς
        (by rw [one_pow, one_mul])
  · -- the scaled two-norm of the high majorant
    have h := Auxiliary2527.scaled_major (L := L) (β := β) (p := 2) (by norm_num) (by norm_num)
      measurableSet_Icc
      (fun x => (((hmG 1 x).const_mul 2).div_const χ).ennreal_ofReal.mono_measure hmono)
      (hfin 1)
      (M := 32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (3 / 2 : ℝ) *
        (A1 * (2 * d ^ (7 / 100 : ℝ)))) (fun s hs => ?_)
    · refine h.trans ((mul_le_mul_right Auxiliary2527.vol_block _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((Auxiliary2527.num6b (A1 := A1) hc hχ0 hz0 hA0 one_pos hd0).trans
        (by gcongr))
    · have hsI := hblock hs
      obtain ⟨hξb, hξr⟩ := hξ s hsI
      have hs0 : 0 < s := hx0.trans_le hsI.1
      have hcoef : 0 ≤ 2 * cSrc * H s ^ 4 / χ := by
        have := (hH s hsI).1
        positivity
      have hp := Auxiliary2527.pt_norm (L := L) (β := β) (b := atχ s) (p := 2) (by norm_num) (by norm_num)
        hcoef (by positivity : (0 : ℝ) ≤ 2 * (χ / s)) hξb hξr (by norm_num)
        (fun x => (hq 1 s x hsI).1) (hn1 s hsI)
      have he : (6 * (1 - (2 : ℝ≥0∞).toReal⁻¹) / 2) = (3 / 2 : ℝ) := by norm_num
      rw [he] at hp
      have hg : ∀ x, 2 * good 1 s x / χ = 2 * cSrc * H s ^ 4 / χ * qPart 1 (atχ s) x := by
        intro x
        simp only [good]
        ring
      rw [show (∑' x, ENNReal.ofReal (2 * good 1 s x / χ) ^ (2 : ℝ≥0∞).toReal) =
          ∑' x, ENNReal.ofReal (2 * cSrc * H s ^ 4 / χ * qPart 1 (atχ s) x) ^
            (2 : ℝ≥0∞).toReal from tsum_congr fun x => by rw [hg x]]
      refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
      exact Auxiliary2527.num6 hc hχ0 hz0 (hhalf s hs) (hH s hsI).1 (hH s hsI).2 hA1 hd0 hd0.le (by linarith)

end Auxiliary2619
end Z6
