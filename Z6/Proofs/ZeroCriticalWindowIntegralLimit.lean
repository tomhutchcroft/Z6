module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Bridge.Law
import Z6.Model.Monotonicity
import Z6.Proofs.ZeroCriticalWindowIntegralLimitAux

/-!
# Zero critical window integral limit

Compare with a positive window by the size-band bound, let the window parameter go to zero, and
remove the upper size cutoff by the critical tail bound.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

theorem zero_critical_window_integral_limit_of_inputs
    (h_positive_critical_window_integral_limit :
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
            ∀ (b : ℕ → ℝ≥0) (w : ℝ), 0 < w → (∀ n, b n ≤ βc) →
            Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) →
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
                Real.exp (-(w * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) *
                  ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P
              IntegrableOn densityTest (Set.Ioi s) ∧
              Tendsto (fun n : ℕ => (η n)⁻¹ *
                ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
                  (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
                  ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)))
    (h_stopped_window_tests_compare_with_criticality :
          ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
            ∀ cG cV : ℝ, 0 < cG → 0 < cV →
            ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
              (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
            ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
              (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
            ∀ s A : ℝ, 0 < s → s < A →
            ∃ C > (0 : ℝ), ∀ (b : ℕ → ℝ≥0) (w : ℝ), 0 ≤ w → (∀ n, b n ≤ βc) →
              Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) →
              ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
                ∀ F : Finset (Fin 6 → ℤ) → ℝ, (∀ S, |F S| ≤ 1) →
                  let η := (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
                  let Y := fun ω : Bond → Bool =>
                    finLift (fun S => if s * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * n then F S else 0)
                      (cluster ω 0)
                  η⁻¹ * |(∫ ω, Y ω ∂percolationMeasure L (b n)) -
                    ∫ ω, Y ω ∂percolationMeasure L βc| ≤ C * Real.sqrt w + ε)
    (h_critical_truncated_cluster_mean_and_tail_upper_bounds :
          ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
            ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
              let ell := (Real.log m / 2) ^ (2 / 7 : ℝ)
              (∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
                  ∂percolationMeasure L βc) ≤ C * Real.sqrt m * ell ∧
              percolationMeasure L βc {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
                ENNReal.ofReal (C * ell / Real.sqrt m)) :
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
                ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)) := by
  obtain ⟨L1, hL1⟩ := h_positive_critical_window_integral_limit
  obtain ⟨L2, hL2⟩ := h_stopped_window_tests_compare_with_criticality
  obtain ⟨L3, hL3⟩ := h_critical_truncated_cluster_mean_and_tail_upper_bounds
  refine ⟨max L1 (max L2 L3), ?_⟩
  intro L hL βc hcrit hpos cG cV cS hG hV hS hχ hζ hξ P hP b hb hbT s hs F
  have hL1' : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2' : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL3' : L3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hPos := hL1 L hL1' βc hcrit hpos cG cV cS hG hV hS hχ hζ hξ P hP
  obtain ⟨βc', hcrit', hpos', C, hC, m₀, hm₀, hT⟩ := hL3 L hL3'
  have hββ : βc' = βc := by
    have : (βc' : ℝ≥0∞) = βc := by rw [← hcrit', hcrit]
    exact_mod_cast this
  subst hββ
  have hCmp := hL2 L hL2' βc' hcrit hpos cG cV hG hV hχ hζ
  intro r η emp densityTest
  -- notation
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ, Φ = fun u : ℝ =>
      ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P :=
    ⟨_, rfl⟩
  have hdt : densityTest = fun u : ℝ =>
      (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * Φ u := by
    rw [hΦdef]
  have hPprob : IsProbabilityMeasure P := hP.1
  have hΦb : ∀ u, |Φ u| ≤ ‖F‖ := by
    intro u
    rw [hΦdef]
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
        F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x))) (C := ‖F‖)
      (Filter.Eventually.of_forall fun m => F.norm_coe_le_norm _)
    simpa [Measure.real] using h
  -- the sequence of tests
  obtain ⟨aa, haa⟩ : ∃ aa : (ℕ → ℝ≥0) → ℕ → ℝ, ∀ (b : ℕ → ℝ≥0) (n : ℕ), aa b n =
      (η n)⁻¹ * ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
        (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
          ∂percolationMeasure L (b n) := ⟨_, fun _ _ => rfl⟩
  have hkey : ∀ w' : ℝ, 0 < w' → ∃ b' : ℕ → ℝ≥0, (∀ n, b' n ≤ βc') ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc' : ℝ) - b' n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w') ∧
      IntegrableOn (fun u : ℝ => Real.exp (-(w' * u / 2)) /
        (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) * Φ u) (Set.Ioi s) ∧
      Tendsto (aa b') atTop (𝓝 (∫ u in Set.Ioi s, Real.exp (-(w' * u / 2)) /
        (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) * Φ u)) := by
    intro w' hw'
    obtain ⟨b', hb', hT'⟩ := Auxiliary799.exists_window_seq βc' hpos' cG cV w' hG hV hw'
    refine ⟨b', hb', hT', ?_⟩
    have h := hPos b' w' hw' hb' hT' s hs F
    obtain ⟨h1, h2⟩ := h
    rw [hΦdef]
    refine ⟨h1, ?_⟩
    rw [show aa b' = _ from funext (haa b')]
    exact h2
  -- the limit density and its integrability
  obtain ⟨b1, -, -, hI1, -⟩ := hkey 1 one_pos
  obtain ⟨hgI, hlim⟩ := Auxiliary799.density_limit Φ ‖F‖ s hs hΦb hI1
  rw [hdt]
  refine ⟨hgI, ?_⟩
  refine Tendsto.congr (fun n => haa b n) ?_
  refine Auxiliary799.tendsto_of_approx (aa b) _ ?_
  intro δ hδ
  -- functions used in the comparison
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Finset (Fin 6 → ℤ) → ℝ, ∀ n S,
      G n S = F (emp n (r n) (S : Set (Fin 6 → ℤ)) (Finset.finite_toSet S)) := ⟨_, fun _ _ => rfl⟩
  have hGb : ∀ n S, |G n S| ≤ ‖F‖ := fun n S => by
    rw [hG, ← Real.norm_eq_abs]; exact F.norm_coe_le_norm _
  have hemp : ∀ (c a : ℝ) (S T : Set (Fin 6 → ℤ)) (hS : S.Finite) (hT : T.Finite), S = T →
      emp c a S hS = emp c a T hT := by
    intro c a S T hS hT e; subst e; rfl
  have hint : ∀ (n : ℕ) (ω : Bond → Bool), (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0) =
      finLift (G n) (cluster ω 0) := by
    intro n ω
    unfold finLift
    by_cases h : (cluster ω 0).Finite
    · simp only [h, ↓reduceDIte, hG]
      exact congrArg F (hemp _ _ _ _ _ _ (Set.Finite.coe_toFinset h).symm)
    · simp only [h, ↓reduceDIte]
  -- constants
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  have hM'pos : 0 < ‖F‖ + 1 := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * ‖F‖ * C * Real.sqrt cV := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max (s + 1) ((10 * K / δ) ^ 2) := ⟨_, rfl⟩
  have hA2 : s + 1 ≤ A := by rw [hA]; exact le_max_left _ _
  have hsA : s < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hAK : 2 * K / Real.sqrt A ≤ δ / 5 := by
    have h1 : 10 * K / δ ≤ Real.sqrt A := by
      have : (10 * K / δ) ^ 2 ≤ A := by rw [hA]; exact le_max_right _ _
      calc 10 * K / δ = Real.sqrt ((10 * K / δ) ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt A := Real.sqrt_le_sqrt this
    have h2 : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
    rw [div_le_iff₀ h2]
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  obtain ⟨Cc, hCc, hCmpA⟩ := hCmp s A hs hsA
  obtain ⟨YI, hYI⟩ : ∃ YI : ℝ≥0 → ℕ → ℝ, ∀ β n, YI β n = ∫ ω, finLift (fun S =>
      if s * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * n then G n S / (‖F‖ + 1) else 0)
      (cluster ω 0) ∂percolationMeasure L β := ⟨_, fun _ _ => rfl⟩
  have hηpos : ∀ n : ℕ, 2 ≤ n → 0 < η n := by
    intro n hn2
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    show 0 < (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
    positivity
  have hsplit : ∀ bb : ℕ → ℝ≥0, (∀ n, bb n ≤ βc') → ∀ n : ℕ, 2 ≤ n → m₀ ≤ n → 2 * A ≤ n →
      |aa bb n - (η n)⁻¹ * ((‖F‖ + 1) * YI (bb n) n)| ≤ K / Real.sqrt A := by
    intro bb hbb n hn2 hnm hn2A
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsp := Auxiliary799.split_band_tail (percolationMeasure L (bb n)) (G n) ‖F‖ (‖F‖ + 1) s A n
      (hGb n) hM'pos (by positivity)
    rw [haa, hYI]
    simp only [hint n]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (hηpos n hn2))]
    refine (mul_le_mul_of_nonneg_left hsp (inv_nonneg.2 (hηpos n hn2).le)).trans ?_
    have hmm : m₀ ≤ ⌊A * n⌋₊ + 1 := by
      have : n ≤ ⌊A * n⌋₊ := Nat.le_floor (by nlinarith)
      omega
    obtain ⟨-, htail⟩ := hT (⌊A * n⌋₊ + 1) hmm
    have hTb := le_trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (percolationMeasure_tail_mono L (hbb n) (⌊A * n⌋₊ + 1)))
      (ENNReal.toReal_le_of_le_ofReal (by positivity) htail)
    have := Auxiliary799.eta_tail_bound cV C ‖F‖ A _ n hV hC hF0 hA1 hn2A hn2 hTb
    rw [hK]
    exact this
  have hper : ∀ (b' : ℕ → ℝ≥0) (w' : ℝ), 0 < w' → (∀ n, b' n ≤ βc') →
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc' : ℝ) - b' n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w') →
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        |aa b n - aa b' n| ≤ 2 * (K / Real.sqrt A) + (‖F‖ + 1) * (Cc * Real.sqrt w' + 2 * ε) := by
    intro b' w' hw' hb' hT' ε hε
    have c1 := hCmpA b 0 le_rfl hb hbT ε hε
    have c2 := hCmpA b' w' hw'.le hb' hT' ε hε
    filter_upwards [c1, c2, eventually_ge_atTop (max 2 (max m₀ ⌈2 * A⌉₊))] with n h1 h2 hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnm : m₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hc : ⌈2 * A⌉₊ ≤ n := le_trans (le_trans (le_max_right m₀ _) (le_max_right 2 _)) hn
    have hn2A : 2 * A ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hF1 : ∀ S : Finset (Fin 6 → ℤ), |G n S / (‖F‖ + 1)| ≤ 1 := by
      intro S
      rw [abs_div, abs_of_pos hM'pos, div_le_one hM'pos]
      linarith [hGb n S]
    have h1' := h1 (fun S => G n S / (‖F‖ + 1)) hF1
    have h2' := h2 (fun S => G n S / (‖F‖ + 1)) hF1
    have h1'' : (η n)⁻¹ * |YI (b n) n - YI βc' n| ≤ Cc * Real.sqrt 0 + ε := by
      simp only [hYI]; exact h1'
    have h2'' : (η n)⁻¹ * |YI (b' n) n - YI βc' n| ≤ Cc * Real.sqrt w' + ε := by
      simp only [hYI]; exact h2'
    have := Auxiliary799.combine_errors (η n) (‖F‖ + 1) (YI (b n) n) (YI βc' n) (YI (b' n) n)
      (aa b n) (aa b' n) (K / Real.sqrt A) _ _ (hηpos n hn2) hM'pos
      (hsplit b hb n hn2 hnm hn2A) (hsplit b' hb' n hn2 hnm hn2A) h1'' h2''
    rw [Real.sqrt_zero] at this
    linarith
  -- choose the window parameter
  have hev1 : ∀ᶠ w in 𝓝[>] (0 : ℝ), |(∫ u in Set.Ioi s, Real.exp (-(w * u / 2)) /
      (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) * Φ u) -
      ∫ u in Set.Ioi s, (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * Φ u| ≤ δ / 5 := by
    have := (Metric.tendsto_nhds.1 hlim) (δ / 5) (by positivity)
    filter_upwards [this] with w hw
    exact (Real.dist_eq _ _ ▸ hw).le
  have hev2 : ∀ᶠ w in 𝓝[>] (0 : ℝ), (‖F‖ + 1) * (Cc * Real.sqrt w) ≤ δ / 5 := by
    have hc : Continuous fun w : ℝ => (‖F‖ + 1) * (Cc * Real.sqrt w) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [Real.sqrt_zero, mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 5))).mono fun w hw => hw.le
  obtain ⟨w', hw1, hw2, hw3⟩ := (hev1.and (hev2.and self_mem_nhdsWithin)).exists
  have hw3' : (0 : ℝ) < w' := hw3
  obtain ⟨b', hb', hT', -, hlim'⟩ := hkey w' hw3'
  refine ⟨_, hw1.trans (by linarith), ?_⟩
  have hε : 0 < δ / (10 * (‖F‖ + 1)) := by positivity
  have hev := hper b' w' hw3' hb' hT' _ hε
  have hev' := (Metric.tendsto_nhds.1 hlim') (δ / 5) (by positivity)
  filter_upwards [hev, hev'] with n h1 h2
  rw [Real.dist_eq] at h2
  have h3 : (‖F‖ + 1) * (2 * (δ / (10 * (‖F‖ + 1)))) = δ / 5 := by field_simp; ring
  have h4 : 2 * (K / Real.sqrt A) ≤ δ / 5 := by rw [← mul_div_assoc]; exact hAK
  calc |aa b n - _| ≤ |aa b n - aa b' n| + |aa b' n - _| := abs_sub_le _ _ _
    _ ≤ δ := by nlinarith

end Z6
