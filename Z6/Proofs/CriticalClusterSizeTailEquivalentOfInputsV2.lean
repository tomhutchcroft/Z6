module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Proofs.IseRandomMeasureExists
import Z6.Foundations.Rerooting

/-!
# Critical cluster-size tail equivalent

The amplitude constants of the two statements are identified by the uniqueness of the constants in
two asymptotic equivalents of the same function.
-/

public section
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

namespace Auxiliary2467

/-- Two asymptotic equivalents of the same function: if the second comparison function is
eventually a constant multiple of the first, nonvanishing one, that constant is one. -/
theorem const_eq_one {α : Type*} {l : Filter α} [l.NeBot] {f g h : α → ℝ} {c : ℝ}
    (h1 : f ~[l] g) (h2 : f ~[l] h) (hg : ∀ᶠ x in l, g x ≠ 0)
    (hh : ∀ᶠ x in l, h x = c * g x) : c = 1 := by
  have hhg : h ~[l] g := h2.symm.trans h1
  have ht := (isEquivalent_iff_tendsto_one hg).1 hhg
  have hc : (h / g) =ᶠ[l] fun _ => c := by
    filter_upwards [hg, hh] with x hx hx'
    simp only [Pi.div_apply, hx']
    field_simp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hc.symm) ht

/-- Left of a positive critical point, the gap lies eventually in the open unit interval. -/
theorem eventually_gap (βc : ℝ≥0) :
    ∀ᶠ β : ℝ≥0 in 𝓝[<] βc, 0 < (βc : ℝ) - β ∧ (βc : ℝ) - β < 1 := by
  have h1 : ∀ᶠ β : ℝ≥0 in 𝓝 βc, (βc : ℝ) - 1 < β :=
    (NNReal.continuous_coe.tendsto βc).eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with β hβ hβ'
  have : (β : ℝ) < βc := by exact_mod_cast hβ'
  constructor <;> linarith

/-- The tail integral of the stable density. -/
theorem integral_density :
    ∫ u in Set.Ioi (1 : ℝ), (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * 2 := by
  have hc : ∀ u ∈ Set.Ioi (1 : ℝ), (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * u ^ (-(3 / 2) : ℝ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    rw [mul_inv, Real.rpow_neg hu0.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

/-- The finite-cluster tail event is measurable. -/
theorem measurableSet_tail (n : ℕ) :
    MeasurableSet {ω : Bond → Bool |
      (cluster ω 0).Finite ∧ (n : ℝ) ≤ ((cluster ω 0).ncard : ℝ)} := by
  have he : {ω : Bond → Bool | (cluster ω 0).Finite ∧ (n : ℝ) ≤ ((cluster ω 0).ncard : ℝ)} =
      (fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞)) ⁻¹'
        ({k : ℝ≥0∞ | k ≠ ⊤} ∩ Set.Ici (n : ℝ≥0∞)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ici]
    constructor
    · rintro ⟨hf, hn⟩
      rw [← hf.cast_ncard_eq]
      refine ⟨by simp, ?_⟩
      have : n ≤ (cluster ω 0).ncard := by exact_mod_cast hn
      simpa using this
    · rintro ⟨ht, hn⟩
      have hf : (cluster ω 0).Finite := Set.encard_ne_top_iff.1 (by simpa using ht)
      refine ⟨hf, ?_⟩
      rw [← hf.cast_ncard_eq] at hn
      have : n ≤ (cluster ω 0).ncard := by simpa using hn
      exact_mod_cast this
  rw [he]
  exact measurable_encard_cluster ((measurableSet_singleton ⊤).compl.inter measurableSet_Ici)

/-- Up to the null infinite-cluster event, the finite-cluster tail event is the tail event. -/
theorem measure_tail_eq (μ : Measure (Bond → Bool))
    (h : μ {ω | (cluster ω 0).encard = ⊤} = 0) (n : ℕ) :
    μ {ω | (cluster ω 0).Finite ∧ (n : ℝ) ≤ ((cluster ω 0).ncard : ℝ)} =
      μ {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} := by
  apply le_antisymm
  · apply measure_mono
    rintro ω ⟨hf, hn⟩
    show (n : ℕ∞) ≤ (cluster ω 0).encard
    rw [← hf.cast_ncard_eq]
    exact_mod_cast hn
  · calc μ {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}
        ≤ μ ({ω | (cluster ω 0).Finite ∧ (n : ℝ) ≤ ((cluster ω 0).ncard : ℝ)} ∪
            {ω | (cluster ω 0).encard = ⊤}) := by
          apply measure_mono
          intro ω hω
          by_cases ht : (cluster ω 0).encard = ⊤
          · exact Or.inr ht
          · left
            have hf : (cluster ω 0).Finite := Set.encard_ne_top_iff.1 ht
            refine ⟨hf, ?_⟩
            have hω' : (n : ℕ∞) ≤ (cluster ω 0).encard := hω
            rw [← hf.cast_ncard_eq] at hω'
            exact_mod_cast hω'
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [h, add_zero]

end Auxiliary2467

/-- Conditional on the statements of main:ise#zero-window-limit, main:ise#no-infinite-cluster and
main:amplitudes. -/
theorem critical_cluster_size_tail_equivalent_of_inputs_v2
    (h_zero_critical_window_integral_limit :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ((fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
      ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
      ∀ b : ℕ → ℝ≥0, (∀ n, b n ≤ βc) →
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 0) →
      ∀ s > (0 : ℝ), ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let η : ℝ → ℝ := fun x => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        let densityTest := fun u : ℝ =>
          (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ *
            ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P
        IntegrableOn densityTest (Set.Ioi s) ∧
        Tendsto (fun n : ℕ => (η n)⁻¹ *
          ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
            (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
            ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)))
    (h_critical_origin_cluster_is_almost_surely_finite :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      percolationMeasure L βc {ω | (cluster ω 0).encard = ⊤} = 0)
    (h_amp :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        9 / (2 * Real.pi ^ 3) * (cV ^ 2 / cS ^ 3) = 2 / 21 ∧
        (fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β))) ∧
        (fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2)) ∧
        (fun β : ℝ≥0 =>
            Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal))
          ~[𝓝[<] βc] (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
            |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ)) ∧
        (fun β : ℝ≥0 =>
            deriv (fun b : ℝ => (susceptibility L b.toNNReal).toReal) β /
              (susceptibility L β).toReal ^ 2)
          ~[𝓝[<] βc] (fun β => cG * Real.log (susceptibility L β).toReal ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 =>
            (volumeSecondMoment L β).toReal / (susceptibility L β).toReal /
              (susceptibility L β).toReal ^ 2)
          ~[𝓝[<] βc] (fun β => cV * Real.log (susceptibility L β).toReal ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 =>
            (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
              (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ))) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV : ℝ, 0 < cG → 0 < cV →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      (fun n : ℕ =>
        (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
        ~[atTop] (fun n => Real.sqrt (2 / (Real.pi * cV)) *
          (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt n) := by
  obtain ⟨L₁, hZ⟩ := h_zero_critical_window_integral_limit
  obtain ⟨L₂, hN⟩ := h_critical_origin_cluster_is_almost_surely_finite
  obtain ⟨L₃, hA⟩ := h_amp
  obtain ⟨P, hP⟩ := ise_random_measure_exists
  have : IsProbabilityMeasure P := hP.1
  refine ⟨max L₁ (max L₂ L₃), fun L hL βc hβc hβc0 cG cV hcG hcV hχ hζ => ?_⟩
  have hL1 : L ≥ L₁ := le_trans (le_max_left _ _) hL
  have hL2 : L ≥ L₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL3 : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  obtain ⟨βa, hβa, -, cG', cV', cS, hcG', hcV', hcS, -, hχ', hζ', hξ', -⟩ := hA L hL3
  have hba : βa = βc := by rw [hβc] at hβa; exact_mod_cast hβa.symm
  rw [hba] at hχ' hζ' hξ'
  obtain ⟨βn, hβn, -, hnull⟩ := hN L hL2
  have hbn : βn = βc := by rw [hβc] at hβn; exact_mod_cast hβn.symm
  rw [hbn] at hnull
  have : (𝓝[<] βc).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hβc0⟩
  have hgap := Auxiliary2467.eventually_gap βc
  have hGe : cG' = cG := by
    have h1 := Auxiliary2467.const_eq_one (c := cG / cG') hχ hχ' ?_ ?_
    · rw [div_eq_one_iff_eq hcG'.ne'] at h1; exact h1.symm
    · filter_upwards [hgap] with β hβ
      have hl : 0 < |Real.log ((βc : ℝ) - β)| :=
        abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hβ.1 hβ.2.ne)
      exact div_ne_zero (Real.rpow_pos_of_pos hl _).ne' (mul_ne_zero hcG.ne' hβ.1.ne')
    · filter_upwards [hgap] with β hβ
      field_simp [hcG.ne', hcG'.ne', hβ.1.ne']
  rw [hGe] at hζ' hξ'
  have hVe : cV' = cV := by
    have h1 := Auxiliary2467.const_eq_one (c := cV' / cV) hζ hζ' ?_ ?_
    · rw [div_eq_one_iff_eq hcV.ne'] at h1; exact h1
    · filter_upwards [hgap] with β hβ
      exact div_ne_zero hcV.ne' (mul_ne_zero (pow_ne_zero _ hcG.ne') (pow_ne_zero _ hβ.1.ne'))
    · filter_upwards [hgap] with β hβ
      field_simp [hcV.ne', hcG.ne', hβ.1.ne']
  have hlim := hZ L hL1 βc hβc hβc0 cG cV cS hcG hcV hcS hχ hζ hξ' P hP (fun _ => βc)
    (fun _ => le_rfl) (by simp) 1 one_pos 1
  have hT := hlim.2
  simp only [FunLike.coe_one, Pi.one_apply, integral_const, probReal_univ,
    smul_eq_mul, mul_one, one_mul] at hT
  rw [Auxiliary2467.integral_density] at hT
  have hS : ∀ n : ℕ, (∫ ω in {ω | (cluster ω 0).Finite ∧ (n : ℝ) ≤ ((cluster ω 0).ncard : ℝ)},
      (if h : (cluster ω 0).Finite then (1 : ℝ) else 0) ∂percolationMeasure L βc) =
      (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal := by
    intro n
    rw [setIntegral_congr_fun (Auxiliary2467.measurableSet_tail n) (g := fun _ => (1 : ℝ))
      (fun ω hω => by simp [hω.1]), setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Auxiliary2467.measure_tail_eq _ hnull n]
  set K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * 2 with hKdef
  have hK0 : K ≠ 0 := by positivity
  have hT' : Tendsto (fun n : ℕ => ((Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n))⁻¹ *
      (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal) atTop (𝓝 K) := by
    convert hT using 3 with n
    exact (hS n).symm
  have hconst : Real.sqrt (2 / (Real.pi * cV)) = K * (Real.sqrt cV)⁻¹ := by
    have hnn : 0 ≤ K * (Real.sqrt cV)⁻¹ := by positivity
    rw [← Real.sqrt_sq hnn, mul_pow, hKdef, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hcV.le]
    congr 1
    field_simp
  have hK : ∀ n : ℕ, Real.sqrt (2 / (Real.pi * cV)) * (Real.log n / 2) ^ (2 / 7 : ℝ) /
      Real.sqrt n = K * ((Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)) := by
    intro n
    rw [Real.sqrt_mul hcV.le, hconst]
    ring
  have hη : ∀ᶠ n : ℕ in atTop, (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hl : 0 < Real.log n / 2 := by have := Real.log_pos hn'; positivity
    exact div_ne_zero (Real.rpow_pos_of_pos hl _).ne'
      (Real.sqrt_pos.2 (mul_pos hcV (by linarith))).ne'
  have hfin : (fun n : ℕ =>
      (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal) ~[atTop]
      fun n : ℕ => K * ((Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)) := by
    apply isEquivalent_of_tendsto_one
    have h1 := hT'.div_const K
    rw [div_self hK0] at h1
    refine h1.congr' ?_
    filter_upwards [hη] with n hn
    simp only [Pi.div_apply]
    field_simp
  exact hfin.congr_right (Eventually.of_forall fun n => (hK n).symm)

end Z6
