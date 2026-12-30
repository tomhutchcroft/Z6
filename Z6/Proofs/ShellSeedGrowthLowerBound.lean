module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.ShellSeedGrowthLowerBoundAux

/-! # Growth lower bound for a shell seed -/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

set_option linter.unusedVariables false in
theorem shell_seed_growth_lower_bound_of_inputs
(h_beta_difference_on_common_boundary_window : ∀ (A : ℝ) (hA : 0 < A) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        ∀ (r : ℝ), d ^ A ≤ r → 0 < r → r < 1 →
        ∀ βr : ℝ≥0, (βr : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L βr → chiReal L βr = r * x →
          (1 - r) / (2 * G * r * x) ≤ (β : ℝ) - (βr : ℝ) ∧
            (β : ℝ) - (βr : ℝ) ≤ 1 / (G * r * x))
(h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
(h_future_volume_exterior_formula : ∀ (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty),
  let Site := Fin 6 → ℤ
  let seedLaw := fun (b c : ℝ≥0) =>
    (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let Δ := (βt : ℝ) - βs
  let θ := chiReal L βs / chiReal L βt
  let hit := fun C : Set Site => ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal)))
  let total := ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * hit C
    ∂percolationMeasure L βt
  total < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤ ∧
  (seedSpatialMoment L βs βt 0 A).toReal = θ + θ / A.card * total.toReal ∧
  ∀ w : Site → ℂ,
    (∫⁻ q, ∑' z : later A q, ‖w z‖ₑ ∂seedLaw βs βt) < ⊤ →
    (∀ᵐ q ∂seedLaw βs βt, Summable (fun z : later A q => w z)) ∧
    (∀ᵐ ω ∂percolationMeasure L βt,
      (∀ C : clustersOff A ω, Summable (fun z : (C : Set Site) => w z)) ∧
        Summable (fun C : clustersOff A ω => (hit C).toReal • (∑' z : (C : Set Site), w z))) ∧
    Integrable (fun q => ∑' z : later A q, w z) (seedLaw βs βt) ∧
    Integrable (fun ω => ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z))
      (percolationMeasure L βt) ∧
    (θ / A.card) • (∫ q, ∑' z : later A q, w z ∂seedLaw βs βt) =
      (θ / A.card) • ((∑ a ∈ A, w a) + ∫ ω,
        ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z) ∂percolationMeasure L βt))
(h_stopped_history_comparisons : ∀ (W : ℝ) (hW : 0 ≤ W) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ Cw > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε)
 (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)  :
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let h := lam ^ ε / Real.sqrt z
            let y := χ / (1 + h)
            ∀ βy : ℝ≥0, (βy : ℝ≥0∞) < criticalIntensity L → chiReal L βy = y →
              let Δ := (β : ℝ) - βy
              let low (A : Finset Site) := R A (fun C =>
                if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
              let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βy))
              let later (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) :=
                ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
              let F (A : Finset Site) := ∫⁻ q,
                (((later A q).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ m ∂seedLaw
              h / (2 * G * χ) ≤ Δ ∧ Δ ≤ 2 * h / (G * χ) ∧
              Δ * G * χ * ystar ≤ 2 * lam ^ (ε / 2) ∧
              ∀ A : Finset Site, A.Nonempty →
                F A < ⊤ ∧ ENNReal.ofReal (h / 4) * Z (A : Set Site) * low A ≤ F A := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, N, hwin⟩ :=
    h_stopped_scale_window 1 1 zero_le_one one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨η, hη, hsmall⟩ := Auxiliary1007.small_threshold ε Cw hε
  obtain ⟨N', hN'⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (max (Ct / η) 0))
  refine ⟨max 1 (max N N'), ?_⟩
  intro L hL T hist β hβ hs0 hβT Site G χ ζ lam Y Z R m hm z hz1 hz2 ystar h y βy hβy hχy Δ low seedLaw later F
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hNL : N ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hN'L : N' ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs0nn : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
  have hs0h : entryS0 L / 2 ≤ flowTime L β := by linarith only [hs0, hs0nn]
  obtain ⟨-, hwin2, hwin3⟩ := hwin L hNL T hist
  obtain ⟨hβ12, -, hCtb, hcG, -⟩ := hwin3 β hβ hs0h hβT
  obtain ⟨-, -, -, hcomp, hlast⟩ := hwin2 β hβ hs0 hβT
  have hβpos : (0 : ℝ) < β := by linarith only [hβ12]
  have hlam : 0 < lam := flowLambda_pos hL1 hβpos hb
  have hGpos : 0 < G := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hlam _)) hcG
  have hχ : 0 < χ := chiReal_pos hb
  have hζ : 0 < ζ := lt_of_lt_of_le zero_lt_one (one_le_zetaReal hb)
  have htime : Ct / η < flowTime L β := by
    have hlog := hN' L hN'L
    have hx := (le_max_left (Ct / η) 0).trans hlog
    have hx0 := (le_max_right (Ct / η) 0).trans hlog
    rw [entryS0_eq] at hs0
    nlinarith only [hx, hx0, hs0]
  have hlamη : lam < η := by
    have h1 : lam * (Ct / η) < lam * flowTime L β := mul_lt_mul_of_pos_left htime hlam
    have h2 : lam * flowTime L β ≤ Ct := by
      have := mul_le_mul_of_nonneg_left hCtb hlam.le
      rwa [mul_div_cancel₀ _ hlam.ne'] at this
    have h3 : lam * (Ct / η) < Ct := lt_of_lt_of_le h1 h2
    rw [mul_div_assoc', div_lt_iff₀ hη] at h3
    nlinarith only [h3, hCt]
  obtain ⟨hl1, hl2, hl3⟩ := hsmall lam hlam hlamη
  have hsq : 0 < Real.sqrt z := lt_of_lt_of_le hlam
    (by calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam.le).symm
          _ ≤ Real.sqrt z := Real.sqrt_le_sqrt hz1)
  have hzl : lam ≤ Real.sqrt z := by
    calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam.le).symm
      _ ≤ Real.sqrt z := Real.sqrt_le_sqrt hz1
  have hlamε : 0 < lam ^ ε := Real.rpow_pos_of_pos hlam ε
  have hh0 : 0 < h := div_pos hlamε hsq
  have hlamε2 : lam ^ ε ≤ lam ^ (ε / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hlam (by linarith only [hl1]) (by linarith only [hε])
  have hh1 : 1 + h ≤ 1 / lam := by
    have hle : h ≤ lam ^ ε / lam := div_le_div_of_nonneg_left hlamε.le hlam hzl
    have : lam ^ ε / lam ≤ 1 / lam - 1 := by
      rw [div_le_iff₀ hlam, sub_mul, one_div, inv_mul_cancel₀ hlam.ne']
      linarith only [hlamε2, hl1, hl2]
    linarith only [hle, this]
  have hy0 : 0 < y := div_pos hχ (by linarith only [hh0])
  have hylt : y < χ := by
    change χ / (1 + h) < χ
    rw [div_lt_iff₀ (by linarith only [hh0])]
    nlinarith only [hh0, hχ]
  have hyβ : βy < β := by
    by_contra hcon
    have := Auxiliary1007.chi_mono_nn L (not_lt.mp hcon) hβy
    rw [hχy] at this
    exact absurd hylt (not_lt.mpr this)
  have hyβ' : (βy : ℝ) < β := by exact_mod_cast hyβ
  have hby : ENNReal.ofReal (βy : ℝ) < criticalIntensity L := by simpa using hβy
  have hTime : flowTime L βy ≤ flowTime L β :=
    Real.log_le_log (chiReal_pos hby) (Auxiliary1007.chi_mono_nn L hyβ.le hβ)
  have hlen : flowTime L β - flowTime L βy ≤ Real.log (1 / lam) := by
    have e : flowTime L βy = flowTime L β - Real.log (1 + h) := by
      change Real.log (chiReal L βy) = Real.log (chiReal L β) - Real.log (1 + h)
      rw [hχy]
      change Real.log (χ / (1 + h)) = Real.log χ - Real.log (1 + h)
      rw [Real.log_div hχ.ne' (by linarith only [hh0])]
    rw [e]
    have := Real.log_le_log (by linarith only [hh0]) hh1
    linarith only [this]
  obtain ⟨βs, -, hβs1, hβs2⟩ := hlast
  have hsβy : entryS0 L / 2 ≤ flowTime L βy := by
    linarith only [hβs1, hβs2, hlen]
  have hβy12 := (hwin3 βy hβy hsβy (hTime.trans hβT)).1
  have hy0' : 0 < (βy : ℝ) := by linarith only [hβy12]
  have hε' : Cw * lam * Real.log (1 / lam) ≤ 1 / 2 := hl3
  have hGcomp : ∀ x ∈ Set.Icc (βy : ℝ) β, |flowG L x / flowG L β - 1| ≤ Cw * lam * Real.log (1 / lam) := by
    intro x hx
    have hx0 : 0 ≤ x := hy0'.le.trans hx.1
    have hxβ : x.toNNReal ≤ β := Real.toNNReal_le_iff_le_coe.mpr hx.2
    have hβyx : βy ≤ x.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0]; exact hx.1
    have hxc : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x hx0
    have hwindow : flowTime L β - flowTime L x.toNNReal ≤ 1 * Real.log (1 / flowLambda L β) := by
      have := Real.log_le_log (chiReal_pos hby) (Auxiliary1007.chi_mono_nn L hβyx (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hxβ) hβ))
      have h1 : flowTime L βy ≤ flowTime L x.toNNReal := this
      linarith only [h1, hlen]
    have := (hcomp x.toNNReal hxβ hwindow).2.1
    rwa [hxc] at this
  obtain ⟨hlo, hup⟩ := Auxiliary1007.delta_bounds hβ hy0' hyβ' hGpos _ hε' hGcomp h hh0 hχy
  have hGχ : 0 < G * χ := mul_pos hGpos hχ
  have hys : 0 ≤ ystar := by
    change 0 ≤ lam ^ (-(ε / 2)) * Real.sqrt z
    positivity
  have hmid : Δ * G * χ * ystar ≤ 2 * lam ^ (ε / 2) := by
    have h1 : Δ * (G * χ) ≤ 2 * h := by
      have := (le_div_iff₀ hGχ).mp hup
      linarith only [this]
    have h2 : h * ystar = lam ^ (ε / 2) := by
      change lam ^ ε / Real.sqrt z * (lam ^ (-(ε / 2)) * Real.sqrt z) = lam ^ (ε / 2)
      rw [show lam ^ ε / Real.sqrt z * (lam ^ (-(ε / 2)) * Real.sqrt z) =
        lam ^ ε * lam ^ (-(ε / 2)) * (Real.sqrt z / Real.sqrt z) by ring,
        div_self hsq.ne', mul_one, ← Real.rpow_add hlam]
      ring_nf
    calc Δ * G * χ * ystar = Δ * (G * χ) * ystar := by ring
      _ ≤ 2 * h * ystar := by gcongr
      _ = 2 * lam ^ (ε / 2) := by rw [mul_assoc, h2]
  refine ⟨hlo, hup, hmid, fun A hA => ?_⟩
  exact Auxiliary1007.F_bounds L hβ hyβ.le m hm ζ G χ ystar h Δ hζ hGχ rfl hh0.le hlo hys
    (by linarith only [hmid, hl2]) A hA

end Z6
