module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Proofs.EntryStoppedDyadicHistoryAndKernelBoundsAux
import all Z6.Proofs.EntryWalkInitialBounds
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Model.CriticalFinite
import Z6.Proofs.EntryWalkInitialScalarLimits

/-!
# Dyadic bounds on the stopped entry history

Join the walk and stopped intervals using log susceptibility, then apply the positive dyadic
decomposition with the square threshold tracked explicitly.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

open Auxiliary1318

-- The logarithmic triangle estimate is uniformly small up to the walk endpoint.
private theorem Auxiliary1318.eventually_walk_triangle_small {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧
      ∀ γ : ℝ≥0, γ ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal →
        A * entryJ L * (1 + Real.log ((1 - (γ : ℝ))⁻¹)) ≤ 1 / 2 := by
  have hlim : Tendsto (fun L : ℕ => A * (entryJ L * (1 + Real.log (entryJ L)⁻¹))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((Auxiliary521.tendsto_j_log 0).1.const_mul A)
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with L hL hsmall
  refine ⟨hL, fun γ hγ => ?_⟩
  have hj := entryJ_pos hL
  have hj₁ := Auxiliary521.entryJ_lt_one hL
  let δ := entryJ L ^ (1 / 100 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hj _
  have hδ₁ : δ < 1 := Real.rpow_lt_one hj.le hj₁ (by norm_num)
  have hb : (γ : ℝ) ≤ 1 - δ := by
    have hh : (γ : ℝ) ≤ ((1 - δ).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hγ
    rwa [Real.coe_toNNReal _ (sub_nonneg.mpr hδ₁.le)] at hh
  have hgap : δ ≤ 1 - (γ : ℝ) := by linarith
  have hlogj : 0 ≤ Real.log (entryJ L)⁻¹ :=
    Real.log_nonneg (one_le_inv_iff₀.2 ⟨hj, hj₁.le⟩)
  have hlog : Real.log ((1 - (γ : ℝ))⁻¹) ≤ Real.log (entryJ L)⁻¹ := by
    calc
      _ ≤ Real.log δ⁻¹ := Real.log_le_log (inv_pos.mpr (hδ.trans_le hgap)) (inv_anti₀ hδ hgap)
      _ = Real.log (entryJ L)⁻¹ / 100 := by
        dsimp only [δ]
        rw [Real.log_inv, Real.log_rpow hj, Real.log_inv]
        ring
      _ ≤ _ := by linarith
  calc
    _ ≤ A * entryJ L * (1 + Real.log (entryJ L)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (mul_nonneg (by linarith) hj.le)
    _ = A * (entryJ L * (1 + Real.log (entryJ L)⁻¹)) := by ring
    _ ≤ _ := hsmall

-- Extend the summation of the first-merger loss to any subcritical intensity.
private theorem Auxiliary1318.mass_deficit {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hfirst : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      let τ := twoPoint L b
      let K2 := Auxiliary517.kTwo L b
      let upper := (τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (fun z => τ z * K2 z)
      ∀ z, let f := fun x : ℝ => (twoPoint L x.toNNReal z).toReal
        let loss := (K2 z).toReal - derivWithin f (Set.Ici 0) b
        DifferentiableWithinAt ℝ f (Set.Ici 0) b ∧ K2 z < ⊤ ∧ upper z < ⊤ ∧
          0 ≤ loss ∧ loss ≤ (upper z).toReal)
    (hfin : (Auxiliary523.JE L ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0 < ⊤) :
    0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤
      (Auxiliary523.JE L ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) 0 := by
  have hβI := Auxiliary745.coe_mem hL hβ
  obtain ⟨c, hbc, hcc⟩ := exists_between hβI.2
  have hc₀ : 0 ≤ c := β.coe_nonneg.trans hbc.le
  have hc : (c.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (Auxiliary745.mem_iff (criticalIntensity_lt_top L hL).ne).mp ⟨hc₀, hcc⟩ |>.2
  have hxle (x : ℝ) (hx : x ∈ Icc 0 c) : x.toNNReal ≤ c.toNNReal := Real.toNNReal_mono hx.2
  have hsub (x : ℝ) (hx : x ∈ Icc 0 c) : (x.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hxle x hx)).trans_lt hc
  have hd (z : Site) (x : ℝ) (hx : x ∈ Icc 0 c) :
      DifferentiableWithinAt ℝ (Auxiliary517.pt L z) (Ici 0) x ∧
      derivWithin (Auxiliary517.pt L z) (Ici 0) x ≤ (Auxiliary517.kTwo L x.toNNReal z).toReal := by
    have hh := hfirst x.toNNReal (hsub x hx) z
    refine ⟨?_, ?_⟩
    · have h := hh.1
      change DifferentiableWithinAt ℝ (Auxiliary517.pt L z) (Ici 0) (x.toNNReal : ℝ) at h
      rwa [Real.coe_toNNReal _ hx.1] at h
    · have hl := hh.2.2.2.1
      change 0 ≤ (Auxiliary517.kTwo L x.toNNReal z).toReal -
        derivWithin (Auxiliary517.pt L z) (Ici 0) (x.toNNReal : ℝ) at hl
      rw [Real.coe_toNNReal _ hx.1] at hl
      linarith
  have ht : (∑' z, Auxiliary517.kTwo L c.toNNReal z) ≠ ⊤ := by
    rw [Auxiliary517.kTwo_mass hL]
    exact ENNReal.pow_ne_top (susceptibility_lt_top hc).ne
  obtain ⟨hs, hχd⟩ := Auxiliary517.sum_deriv β.coe_nonneg hbc (ENNReal.summable_toReal ht)
    (f := fun z => Auxiliary517.pt L z) (g := chiReal L) (fun x hx => by
      have h := summable_twoPoint_toReal (hsub x hx)
      rw [chiReal, ← tsum_twoPoint, ENNReal.tsum_toReal_eq (twoPoint_ne_top _ _)]
      exact h.hasSum)
    (fun z x hx => (hd z x hx).1) (fun z x hx => by
      rw [Real.norm_of_nonneg ((Auxiliary517.pt_mono L z).monotoneOn _).derivWithin_nonneg]
      have hmono := Auxiliary517.twoPoint_mono_intensity L (hxle x hx)
      exact (hd z x hx).2.trans (ENNReal.toReal_mono
        (ne_top_of_le_ne_top ht (le_tsum _ z)) (Auxiliary523.conv_mono (fun _ => le_rfl)
          (Auxiliary523.conv_mono hmono hmono) z)))
  obtain ⟨h0, h1⟩ := Auxiliary517.mass_loss hL hβ hs hχd hfin (fun z => (hfirst β hβ z).2.2.2)
  exact ⟨h0, (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_toReal hfin.ne).le⟩

set_option linter.unusedVariables false in
/-- The positive decomposition and weighted bounds apply up to the current susceptibility, including
the walk history. The square hypothesis uses the fixed stop constant, up to an absolute multiplier
for the walk history. -/
theorem entry_stopped_dyadic_history_and_kernel_bounds_of_inputs
    (h_entry_positive_scale_decomposition : ∀ (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀),
    ∃ Cnorm : ℝ, 0 < Cnorm ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let χ := chiReal L β
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ χ →
      c ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
      (let τγ := twoPoint L γ
       let τγ2 := τγ ⋆ᵣ₊ τγ
       (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
         ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
    (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
        (if a = 0 then atom z else 0) +
          ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
        let Y := (2 : ℝ) ^ n
        (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
        (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
        ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
            ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')) ∧
    (3 < r + s + m →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
        (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3))) ∧
    (let K1 := J ⋆ᵣ₊ τ
     let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
     let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
     (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * entryJ L) ∧
     (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * entryJ L * (1 + Real.log χ)) ∧
     (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
       ENNReal.ofReal (Cnorm * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
     (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ) ∧
     (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ ^ 2)))
    (h_entry_stopped_volume_and_spatial_moments :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ m k : ℕ, ∃ Cmk > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let scale := entryQJ L * chiReal L β
      let μ := normalizedTwoPoint L β
      let Z := normalizedVolume L β
      let N4 (b : ℝ) := twoPointMoment L b.toNNReal 4 / (entryQJ L * chiReal L b) ^ 2
      let U (i : Fin 6) (n : ℕ) (b : ℝ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * normalizedTwoPoint L b.toNNReal z) /
          ((2 * n).factorial * (entryQJ L * chiReal L b) ^ n)
      let Ji (i : Fin 6) (n : ℕ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) /
          ((2 * n).factorial * scale ^ n)
      let spatial := finLift fun A : Finset (Fin 6 → ℤ) =>
        ((A.card : ℝ) ^ 2 * corrLength L β ^ (2 * m))⁻¹ *
          ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ (2 * m)
      0 < j ∧ 0 < scale ∧ 0 < zetaReal L β ∧ 0 < corrLength L β ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * μ z) ∧
      twoPointMoment L β 4 ≤ C * scale ^ 2 ∧
      DifferentiableWithinAt ℝ N4 (Set.Ici 0) β ∧
      timeDeriv L N4 β + (3 - 2 / flowG L β) * N4 β ≤ C ∧
      (∀ i : Fin 6,
        Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * μ z) ∧
        U i m β ≤ Cmk ∧
        (1 ≤ m →
          U i m 0 = 0 ∧
          (∀ n ≤ m, Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * μ z) ∧
            Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) ∧ Ji i n ≤ C ^ n) ∧
          DifferentiableWithinAt ℝ (U i m) (Set.Ici 0) β ∧
          timeDeriv L (U i m) β + ((m : ℝ) + 1 - 2 / flowG L β) * U i m β ≤
            (flowG L β)⁻¹ * ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range m,
              if h + l ≤ m then Ji i (m - h - l) * U i h β * U i l β else 0)) ∧
      (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt scale) * μ z)) ≤
        ENNReal.ofReal C ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (c * Z A))) ≤ ENNReal.ofReal C ∧
      (1 ≤ k → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmk) ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ k * spatial A)) ≤ ENNReal.ofReal Cmk)
    (h_entry_coarse_bootstrap_setup :
    ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
    ∀ Cstar : ℝ, Cmin ≤ Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
        ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
      let T := sInf (insert (entryS0 L) exits)
      (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
      0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
      stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
      stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
      |gRate L βe| ≤ Cg * entryJ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L β → flowTime L β ≤ T → good β))
    (h_entry_walk_weighted_dyadic_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K1 := J ⋆ᵣ₊ τ
        let K2 := J ⋆ᵣ₊ τ2
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        (β : ℝ≥0∞) < criticalIntensity L ∧
        c ≤ flowG L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2 ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * K2 z) ≤
          ENNReal.ofReal (C * entryJ L * entryQJ L * χ) ∧
        (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C * entryJ L) ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal (C * entryJ L * (1 + Real.log χ)) ∧
        (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
          ENNReal.ofReal (C * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
        (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C * entryJ L ^ 2 * χ) ∧
        (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C * entryJ L ^ 2 * χ ^ 2)) ∧
    (∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let χ := chiReal L β
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
          | 0 => atom
          | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
        (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
            (if a = 0 then atom z else 0) +
              ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
          ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
            let Y := (2 : ℝ) ^ n
            (∑' z, pieces n z) ≤ ENNReal.ofReal (C' * Y ^ r) ∧
            (⨆ z, pieces n z) ≤ ENNReal.ofReal (C' * entryJ L * Y ^ r / Y ^ 3) ∧
            ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
              (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
                ENNReal.ofReal (C' * Y ^ r * (entryQJ L * Y) ^ m')) ∧
        (3 < r + s + m →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
            (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
              ENNReal.ofReal (C' * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3)))))
    (h_entry_first_merger_loss : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let K2 := J ⋆ᵣ₊ τ2
    let upper := τ2 ⋆ᵣ₊ (fun z => τ z * K2 z)
    ∀ z, let f := fun b : ℝ => (twoPoint L b.toNNReal z).toReal
      let loss := (K2 z).toReal - derivWithin f (Set.Ici 0) β
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧ K2 z < ⊤ ∧ upper z < ⊤ ∧
        0 ≤ loss ∧ loss ≤ (upper z).toReal)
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
    ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
    ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
    ∃ C > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
      let τ := twoPoint L β
      let χ := chiReal L β
      let j := entryJ L
      let qJ := entryQJ L
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
        | 0 => atom
        | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L γ → chiReal L γ ≤ χ →
        1 / 2 ≤ flowG L γ ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
        twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
        stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
      (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
          (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
        ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
          let Y := (2 : ℝ) ^ n
          (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
          (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
          ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
              ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
      (3 < r + s + m →
        (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
          (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
            ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
      (let K1 := J ⋆ᵣ₊ τ
       let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
       let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
       (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
       (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
       (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
       (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
       (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
       0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0) := by
  classical
  obtain ⟨εM, M, cM, hεM, -, hM, -, momentBounds⟩ := h_entry_stopped_volume_and_spatial_moments
  obtain ⟨εB, _, Cmin, hεB, -, -, -, bootstrap⟩ := h_entry_coarse_bootstrap_setup
  obtain ⟨_, W, -, hW, walk, -⟩ := h_entry_walk_weighted_dyadic_bound
  obtain ⟨A, hA, initial⟩ := h_entry_walk_initial_bounds
  obtain ⟨LG, hLG⟩ := eventually_atTop.1 (eventually_walk_triangle_small hA)
  let D : ℝ := 1 + M + W
  have hD : 0 < D := by positivity
  have hMD : M ≤ D := by linarith
  have hWD : W ≤ D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have quant := quantitative_pieces h_entry_first_merger_loss D hD
  obtain ⟨N1, hN1, norms1⟩ := quant 1 1 le_rfl (by norm_num)
  obtain ⟨N2, hN2, norms2⟩ := quant 1 2 (by norm_num) (by norm_num)
  obtain ⟨N3, hN3, norms3⟩ := quant 1 3 (by norm_num) le_rfl
  let N : ℝ := N1 + N2 + N3
  have hN : 0 < N := by positivity
  obtain ⟨Cn, hCn, norms⟩ := kernel_norms hN
  let C₀ : ℝ := D + Cn
  have hDC : D ≤ C₀ := by linarith
  have hCnC : Cn ≤ C₀ := by linarith
  let εmax : ℝ := min εM (min εB (1 / 10))
  have hεmax : 0 < εmax := lt_min hεM (lt_min hεB (by norm_num))
  obtain ⟨CwalkNorm, _, decompose⟩ := h_entry_positive_scale_decomposition (1 / 2) D (by norm_num) hD
  refine ⟨εmax, C₀, hεmax, (min_le_right _ _).trans (min_le_right _ _), by positivity, ?_⟩
  intro a b r s m hr hr' hs hs' hm hm'
  obtain ⟨Ca, hCa, getA⟩ := quant a r hr hr'
  obtain ⟨Cb, hCb, getB⟩ := quant b s hs hs'
  obtain ⟨Cw, hCw, walkDecomp⟩ := decompose a b r s m hr hr' hs hs' hm hm'
  let C : ℝ := Cw + Ca + 8 * Ca * Cb
  have hCaC : Ca ≤ C := by linarith [mul_pos hCa hCb]
  have hCwC : Cw ≤ C := by linarith [mul_pos hCa hCb]
  have hCabC : 8 * Ca * Cb ≤ C := by linarith
  refine ⟨C, by positivity, ?_⟩
  intro ε₀ Cstar hε₀ hε₀max hCstar
  have hF : 0 < Cstar := zero_lt_one.trans_le hCstar
  have hF12 : Cstar ≤ Cstar ^ 2 := le_self_pow₀ hCstar (by norm_num)
  obtain ⟨_, _, moments⟩ := momentBounds 0 0
  obtain ⟨LM, hLM, hMom⟩ := moments ε₀ Cstar hε₀ (hε₀max.trans (min_le_left _ _)) hF
  obtain ⟨LB, _, hBoot⟩ := bootstrap ε₀ hε₀
    (hε₀max.trans ((min_le_right _ _).trans (min_le_left _ _))) Cmin le_rfl
  refine ⟨max LG (max LM LB), by omega, ?_⟩
  intro L hL₀ βe te J K4 stop₁ stop₂ stop₃ good T hteT hTs hgood β hβ hχ hβT τ χ j qJ atom convPow
  have hLG' : LG ≤ L := by omega
  have hLM' : LM ≤ L := by omega
  have hLB' : LB ≤ L := by omega
  have hL : 1 ≤ L := hLM.trans hLM'
  obtain ⟨hβe, -, -, -, hq, -⟩ := hBoot L hLB'
  have hj : 0 < j := entryJ_pos hL
  have hFj : 0 < Cstar * j := mul_pos hF hj
  have hcp : convPow = Auxiliary523.cp := by funext K n; cases n <;> rfl
  have hWalk (γ : ℝ≥0) (hγ : γ ≤ βe) :
      1 / 2 ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ D * (qJ * chiReal L γ) ^ 2 ∧
      stop₃ γ ≤ ENNReal.ofReal (D * j * chiReal L γ) := by
    obtain ⟨-, -, -, -, -, -, -, -, hKfin, hLoss, hTriangle, -⟩ := initial L hL γ hγ
    obtain ⟨hγc, -, hSum, hMoment, hSquare, -⟩ := walk L hL γ hγ
    have hχγ : 1 ≤ chiReal L γ := one_le_chiReal (by simpa using hγc)
    have hsmall := (hLG L hLG').2 γ hγ
    have hle := (le_iSup _ (0 : Site)).trans (hTriangle.trans (ENNReal.ofReal_le_ofReal hsmall))
    have hLoss' := hLoss.trans ((ENNReal.le_ofReal_iff_toReal_le hKfin.ne (by norm_num)).1 hle)
    exact ⟨by linarith, hSum, hMoment.trans (by gcongr),
      hSquare.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩
  have hHist (γ : ℝ≥0) (hγc : (γ : ℝ≥0∞) < criticalIntensity L)
      (hχγ : 1 ≤ chiReal L γ) (hχγβ : chiReal L γ ≤ χ) :
      1 / 2 ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ D * (qJ * chiReal L γ) ^ 2 ∧
      stop₃ γ ≤ ENNReal.ofReal (D * Cstar * j * chiReal L γ) := by
    by_cases hγ : γ ≤ βe
    · obtain ⟨hG, hS, hM4, hSq⟩ := hWalk γ hγ
      refine ⟨hG, hS, hM4, hSq.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left hCstar hD.le) hj.le) (by linarith)
    · have hγt : te ≤ flowTime L γ :=
        (Auxiliary745.flowTime_strictMonoOn hL).1.monotoneOn (Auxiliary745.coe_mem hL hβe) (Auxiliary745.coe_mem hL hγc)
          (NNReal.coe_le_coe.mpr (le_of_not_ge hγ))
      have hγT : flowTime L γ ≤ T := (Real.log_le_log (by linarith) hχγβ).trans hβT
      have hh := hgood γ hγc hγt hγT
      obtain ⟨-, -, -, -, hSum, hFourth, -⟩ := hMom L hLM' T hteT hTs hgood γ hγc hγt hγT
      have hGabs : |flowG L γ - 1| ≤ ε₀ := by
        have h := hh.1
        change |flowG L γ - 1| + |flowV L γ - 1| + |flowS L γ / entryQJ L - 1| ≤ ε₀ at h
        linarith [abs_nonneg (flowV L γ - 1), abs_nonneg (flowS L γ / entryQJ L - 1)]
      have hε : ε₀ ≤ 1 / 10 := hε₀max.trans ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨by linarith [(abs_le.mp hGabs).1], hSum, hFourth.trans (by gcongr), ?_⟩
      exact hh.2.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_right hD1 hF.le) hj.le)
        (zero_le_one.trans hχγ)))
  have hQuant (γ : ℝ≥0) (hγc : (γ : ℝ≥0∞) < criticalIntensity L)
      (hχγ : 1 ≤ chiReal L γ) (hχγβ : chiReal L γ ≤ χ) :
      1 / 2 ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ D * (qJ * chiReal L γ) ^ 2 ∧
      (⨆ z, (Auxiliary523.JE L ⋆ᵣ₊ Auxiliary523.cp (twoPoint L γ) 4) z) ≤
        ENNReal.ofReal (D * Cstar * j * chiReal L γ) := by
    rw [cp_four]
    exact hHist γ hγc hχγ hχγβ
  refine ⟨?_, ?_⟩
  · intro γ hγc hχγ hχγβ
    obtain ⟨hg, hsm, h4, hsq⟩ := hHist γ hγc hχγ hχγβ
    exact ⟨hg, hsm, h4.trans (by gcongr), hsq.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDC hF.le) hj.le) (zero_le_one.trans hχγ)))⟩
  rw [← and_assoc]
  refine ⟨?_, ?_⟩
  · by_cases hβwalk : β ≤ βe
    · have hWpast (γ : ℝ≥0) (hγc : (γ : ℝ≥0∞) < criticalIntensity L)
          (_ : 1 ≤ chiReal L γ) (hχγ : chiReal L γ ≤ χ) :=
        hWalk γ ((NNReal.coe_le_coe.mp (((Auxiliary745.chi_strictMonoOn hL).1.le_iff_le
          (Auxiliary745.coe_mem hL hγc) (Auxiliary745.coe_mem hL hβ)).mp hχγ)).trans hβwalk)
      obtain ⟨⟨P, hP, hPb⟩, hLoop, -⟩ := walkDecomp L hL β hβ hWpast
      have hCscale : Cw ≤ C * Cstar := hCwC.trans (by
        simpa using mul_le_mul_of_nonneg_left hCstar (show 0 ≤ C by positivity))
      refine ⟨⟨P, hP, ?_⟩, ?_⟩
      · intro n hn
        obtain ⟨hp, hq, hmom⟩ := hPb n hn
        exact ⟨hp.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
          hq.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
          fun m' hm1 hm2 => (hmom m' hm1 hm2).trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩
      · intro horder
        have hCscale2 : Cw ≤ C * Cstar ^ 2 := hCscale.trans
          (mul_le_mul_of_nonneg_left hF12 (by positivity))
        exact (hLoop horder).trans (ENNReal.ofReal_le_ofReal (by gcongr))
    · obtain ⟨P⟩ := getA L hL β hβ Cstar hCstar hQuant
      obtain ⟨Q⟩ := getB L hL β hβ Cstar hCstar hQuant
      have hCscale : Ca ≤ C * Cstar := hCaC.trans (by
        simpa using mul_le_mul_of_nonneg_left hCstar (show 0 ≤ C by positivity))
      rw [hcp]
      refine ⟨⟨P.pieces, P.majorizes, ?_⟩, ?_⟩
      · intro n hn
        have hpc := P.mass n hn
        have hph := P.height n hn
        refine ⟨hpc.trans (ENNReal.ofReal_le_ofReal (by gcongr)), ?_, ?_⟩
        · refine hph.trans (ENNReal.ofReal_le_ofReal ?_)
          rw [← mul_assoc]
          gcongr
        · intro m' hm1 hm2
          exact (P.moment n hn m' hm1 hm2).trans (ENNReal.ofReal_le_ofReal (by gcongr))
      · intro horder
        refine (weighted_loop hr hs hm hm' horder hCa hCb hFj.le hq.le P Q).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [← mul_assoc]
        gcongr
  · intro K1 K2 K3
    obtain ⟨P1⟩ := norms1 L hL β hβ Cstar hCstar hQuant
    obtain ⟨P2⟩ := norms2 L hL β hβ Cstar hCstar hQuant
    obtain ⟨P3⟩ := norms3 L hL β hβ Cstar hCstar hQuant
    have hP1 : DyadicPieces K1 1 1 χ N (Cstar * j) qJ :=
      P1.mono_const (by linarith) hFj.le hq.le
    have hP2 : DyadicPieces K2 1 2 χ N (Cstar * j) qJ :=
      P2.mono_const (by linarith) hFj.le hq.le
    have hP3 : DyadicPieces K3 1 3 χ N (Cstar * j) qJ := by
      have h := P3.mono_const (C' := N) (by linarith) hFj.le hq.le
      rw [Auxiliary523.cp_one, cp_three] at h
      change DyadicPieces (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) 1 3 χ N (Cstar * j) qJ
      exact h
    obtain ⟨h1, h2, h4, h13, h23⟩ := norms K1 K2 K3 χ (Cstar * j) qJ hχ hFj hP1 hP2 hP3
    have hK3fin : K3 0 < ⊤ := ((le_iSup K3 0).trans h2).trans_lt ENNReal.ofReal_lt_top
    have hloss := mass_deficit hL hβ (h_entry_first_merger_loss L) hK3fin
    have hχ0 : 0 ≤ χ := by linarith
    have ht0 : 0 ≤ 1 + Real.log χ := by linarith [Real.log_nonneg hχ]
    have hFp : Cstar ^ (3 / 4 : ℝ) ≤ Cstar := Real.rpow_le_self_of_one_le hCstar (by norm_num)
    have hF2 : Cstar ^ 2 ≤ Cstar ^ 3 := pow_le_pow_right₀ hCstar (by norm_num)
    have hCscale : Cn * Cstar ^ 2 ≤ C₀ * Cstar ^ 3 := mul_le_mul hCnC hF2 (by positivity) (by positivity)
    refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), h2.trans (ENNReal.ofReal_le_ofReal ?_),
      h4.trans (ENNReal.ofReal_le_ofReal ?_), h13.trans (ENNReal.ofReal_le_ofReal ?_),
      h23.trans (ENNReal.ofReal_le_ofReal ?_), hloss⟩
    · rw [mul_assoc C₀]
      exact mul_le_mul_of_nonneg_right hCnC hFj.le
    · change Cn * (Cstar * j) * (1 + Real.log χ) ≤ C₀ * Cstar * j * (1 + Real.log χ)
      rw [mul_assoc C₀ Cstar j]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCnC hFj.le) ht0
    · rw [mul_assoc Cstar j χ, Real.mul_rpow hF.le (mul_nonneg hj.le hχ0), ← mul_assoc Cn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hCnC hFp (by positivity) (by positivity)) (by positivity)
    · rw [mul_pow, ← mul_assoc Cn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCscale (sq_nonneg _)) hχ0
    · rw [mul_pow, ← mul_assoc Cn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCscale (sq_nonneg _)) (sq_nonneg _)

end Z6

end
