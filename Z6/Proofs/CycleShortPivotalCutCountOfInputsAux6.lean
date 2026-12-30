module

public import Mathlib
public import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux4
public import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux5
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # The mass of short pieces from the count bound and the pair tails -/

public section

open MeasureTheory Filter Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2117

theorem mass_core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G χ ζ a lam γ ν Ca C1 Ct : ℝ) (r k : ℕ) (hr : 3 ≤ r)
    (hG : 0 < G) (hχ : 0 < χ) (_hζ : 0 < ζ) (ha : 0 < a) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hγ : 0 < γ) (hCa0 : 0 < Ca) (hC10 : 0 < C1) (hCt0 : 0 < Ct)
    (_hν0 : 0 < ν) (hν : ν * ((2 * (r - 3) + k + 1 : ℕ) : ℝ) = ((k : ℝ) + 1) * γ / 32)
    (hCa : (G * χ / a)⁻¹ ≤ Ca * lam ^ (γ / 8))
    (nv : Set (Fin 6 → ℤ) → ℝ) (hnv0 : ∀ A, 0 ≤ nv A)
    (hnv : ∀ A : Set (Fin 6 → ℤ), A.Finite →
      ENNReal.ofReal (nv A) = (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ)
    (cnt : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℕ)
    (hcount : ∀ ω u v, v ∈ cluster ω u →
      (cnt ω u v : ℝ) ≤ C1 * (((⌊G * χ / a * lam ^ (γ / 8)⌋₊ : ℕ) : ℝ) + 1) *
        (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3))
    (hmass : contactsOf L β (ENNReal.ofReal (G ^ 2 * χ ^ 3)) (fun _ _ _ _ _ _ _ => 1) ≤
      ENNReal.ofReal (6 * lam))
    (htail : ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞)),
      Marginals L β G χ ζ (G * χ / a) μ →
      ∫⁻ p in {p | ENNReal.ofReal (lam ^ (-ν)) < 1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i},
        (1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i) ^ (((2 * (r - 3) + k + 1 : ℕ) : ℝ)) *
          p.2.2.1 ^ (1 : ℝ) * ENNReal.ofReal (G ^ (-(0 : ℝ))) ∂μ ≤
        ENNReal.ofReal (Ct * lam ^ (1 : ℝ))) :
    contactsOf L β (ENNReal.ofReal (G ^ 2 * χ ^ 3))
        (fun ω A C _ _ _ y => (cnt ω (y 0) (y 1) : ℝ≥0∞) *
          ENNReal.ofReal ((nv A + nv C) ^ k)) /
      ENNReal.ofReal (lam * (G * χ / a) ^ (r - 2)) ≤
    ENNReal.ofReal (C1 * (1 + Ca) ^ (r - 2) * (6 + 2 * Ct) *
      lam ^ (γ / 8 - ((k : ℝ) + 1) * γ / 32)) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 3 := ⟨r - 3, by omega⟩
  have hj : j + 3 - 3 = j := by omega
  have hj2 : j + 3 - 2 = j + 1 := by omega
  simp only [hj, hj2] at *
  have hn : 0 < G * χ / a := by positivity
  set nχ := G * χ / a with hnχ
  set s' : ℕ := 2 * j + k + 1 with hs'
  set t : ℝ≥0∞ := ENNReal.ofReal (lam ^ (-ν)) with ht
  set cap : ℝ≥0∞ := t ^ s' with hcapdef
  set κ : ℝ := ((k : ℝ) + 1) * γ / 32 with hκ
  have hcap : cap = ENNReal.ofReal (lam ^ (-κ)) := by
    rw [hcapdef, ht, ofReal_pow_rpow hlam, hν]
  set C2 : ℝ := C1 * (1 + Ca) ^ (j + 1) with hC2
  have hC2pos : 0 < C2 := by positivity
  set Kr : ℝ := C2 * nχ ^ (j + 1) * lam ^ (γ / 8) with hKr
  have hKrpos : 0 < Kr := by positivity
  set K0 : ℝ≥0∞ := ENNReal.ofReal Kr with hK0
  let Φ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) → ℝ≥0∞ := fun p =>
    if cap < (1 + p.2.2.2 0) ^ (2 * j) * (p.1 + p.2.1) ^ k
      then (1 + p.2.2.2 0) ^ (2 * j) * (p.1 + p.2.1) ^ k else 0
  have hΦ : Measurable Φ := by
    have h0 : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) => p.2.2.2 0) :=
      (measurable_pi_apply 0).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hP : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) =>
        (1 + p.2.2.2 0) ^ (2 * j) * (p.1 + p.2.1) ^ k) :=
      ((measurable_const.add h0).pow_const _).mul
        ((measurable_fst.add (measurable_fst.comp measurable_snd)).pow_const _)
    exact Measurable.ite (measurableSet_lt measurable_const hP) hP measurable_const
  have hΦ' : Measurable (fun p => K0 * Φ p) := hΦ.const_mul _
  have hcap' : K0 * cap ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [hcapdef, ht]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hg : ∀ᵐ ω ∂percolationMeasure L β, ∀ C ∈ clusters ω, C ≠ cluster ω 0 →
      ∀ y0 ∈ C, ∀ y1 ∈ C, ∀ w ∈ C,
        (cnt ω y0 y1 : ℝ≥0∞) * ENNReal.ofReal ((nv (cluster ω 0) + nv C) ^ k) ≤
          K0 * cap + K0 * Φ (marks L nχ ζ (G * χ) ω (cluster ω 0) C y0 w) +
            K0 * Φ (marks L nχ ζ (G * χ) ω (cluster ω 0) C y1 w) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    intro C hC hne y0 hy0 y1 hy1 w hw
    obtain ⟨z, hz⟩ := hC
    have hcl : ∀ x ∈ C, cluster ω x = C := fun x hx => by
      rw [← hz] at hx ⊢
      exact cluster_eq_of_mem hx
    have hy1' : y1 ∈ cluster ω y0 := by rw [hcl y0 hy0]; exact hy1
    have hw' : w ∈ cluster ω y0 := by rw [hcl y0 hy0]; exact hw
    have hfinC : C.Finite := hz ▸ hω z
    have hfinA : (cluster ω 0).Finite := hω 0
    set N : ℕ := pivotalDist ω y0 y1 with hN
    have h1 : (cnt ω y0 y1 : ℝ≥0∞) ≤ K0 * (1 + ENNReal.ofReal ((N : ℝ) / nχ)) ^ j := by
      calc (cnt ω y0 y1 : ℝ≥0∞) = ENNReal.ofReal (cnt ω y0 y1 : ℝ) :=
            (ENNReal.ofReal_natCast _).symm
        _ ≤ ENNReal.ofReal (C1 * (((⌊nχ * lam ^ (γ / 8)⌋₊ : ℕ) : ℝ) + 1) *
              (1 + (N : ℝ)) ^ j) := ENNReal.ofReal_le_ofReal (hcount ω y0 y1 hy1')
        _ ≤ ENNReal.ofReal (Kr * (1 + (N : ℝ) / nχ) ^ j) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := real_count_bound (nχ := nχ) (lam := lam) (Ca := Ca) (C1 := C1)
              (e := γ / 8) hn hlam hlam1 hCa0 (by positivity) hCa hC10.le
              ⌊nχ * lam ^ (γ / 8)⌋₊ (Nat.floor_le (by positivity)) (N : ℝ) (Nat.cast_nonneg _) j
            rw [hKr, hC2]
            linarith [this]
        _ = K0 * (1 + ENNReal.ofReal ((N : ℝ) / nχ)) ^ j := by
            rw [ENNReal.ofReal_mul hKrpos.le, ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    have h2 : ENNReal.ofReal ((nv (cluster ω 0) + nv C) ^ k) =
        ((cluster ω 0).encard / ENNReal.ofReal ζ + C.encard / ENNReal.ofReal ζ) ^ k := by
      rw [ENNReal.ofReal_pow (add_nonneg (hnv0 _) (hnv0 _)),
        ENNReal.ofReal_add (hnv0 _) (hnv0 _), hnv _ hfinA, hnv _ hfinC]
    have htri : N ≤ pivotalDist ω y0 w + pivotalDist ω y1 w :=
      Auxiliary532.pivotalDist_triangle hy1' hw'
    have h3 : ENNReal.ofReal ((N : ℝ) / nχ) ≤
        ENNReal.ofReal ((pivotalDist ω y0 w : ℝ) / nχ) +
          ENNReal.ofReal ((pivotalDist ω y1 w : ℝ) / nχ) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast htri) hn.le
    have h4 := pw_split _ _ _ ((cluster ω 0).encard / ENNReal.ofReal ζ +
      C.encard / ENNReal.ofReal ζ) cap h3 j k
    rw [h2]
    calc (cnt ω y0 y1 : ℝ≥0∞) * ((cluster ω 0).encard / ENNReal.ofReal ζ +
          C.encard / ENNReal.ofReal ζ) ^ k
        ≤ K0 * (1 + ENNReal.ofReal ((N : ℝ) / nχ)) ^ j *
          ((cluster ω 0).encard / ENNReal.ofReal ζ + C.encard / ENNReal.ofReal ζ) ^ k := by
          gcongr
      _ = K0 * ((1 + ENNReal.ofReal ((N : ℝ) / nχ)) ^ j *
          ((cluster ω 0).encard / ENNReal.ofReal ζ + C.encard / ENNReal.ofReal ζ) ^ k) :=
          mul_assoc _ _ _
      _ ≤ K0 * (cap + (if cap < (1 + ENNReal.ofReal ((pivotalDist ω y0 w : ℝ) / nχ)) ^ (2 * j) *
            ((cluster ω 0).encard / ENNReal.ofReal ζ + C.encard / ENNReal.ofReal ζ) ^ k then
            (1 + ENNReal.ofReal ((pivotalDist ω y0 w : ℝ) / nχ)) ^ (2 * j) *
            ((cluster ω 0).encard / ENNReal.ofReal ζ + C.encard / ENNReal.ofReal ζ) ^ k else 0) +
          (if cap < (1 + ENNReal.ofReal ((pivotalDist ω y1 w : ℝ) / nχ)) ^ (2 * j) *
            ((cluster ω 0).encard / ENNReal.ofReal ζ + C.encard / ENNReal.ofReal ζ) ^ k then
            (1 + ENNReal.ofReal ((pivotalDist ω y1 w : ℝ) / nχ)) ^ (2 * j) *
            ((cluster ω 0).encard / ENNReal.ofReal ζ + C.encard / ENNReal.ofReal ζ) ^ k else 0)) :=
          mul_le_mul_right h4 _
      _ = _ := by
          simp only [Φ, marks]
          ring
  obtain ⟨μ, hmarg, hbound⟩ := contacts_tail hβ G χ ζ nχ hG hχ (fun p => K0 * Φ p) hΦ'
    (K0 * cap) hcap'
    (fun ω A C y0 y1 => (cnt ω y0 y1 : ℝ≥0∞) * ENNReal.ofReal ((nv A + nv C) ^ k)) hg
  have hsum : ∀ p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞), ∑ i, p.2.2.2 i = p.2.2.2 0 := by
    intro p
    simp
  have hXi : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) =>
      1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i) := by
    have h0 : ∀ i : Fin 1, Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) => p.2.2.2 i) :=
      fun i => (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have h1 : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) => ∑ i, p.2.2.2 i) :=
      Finset.measurable_sum _ fun i _ => h0 i
    have h2 : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) => p.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have h3 : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) => p.2.1) :=
      measurable_fst.comp measurable_snd
    exact ((((measurable_const.add measurable_fst).add h3).add h2).add h1)
  have hS : MeasurableSet {p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) |
      t < 1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i} := measurableSet_lt measurable_const hXi
  have hint : ∫⁻ p, p.2.2.1 * (K0 * Φ p) ∂μ ≤ K0 * ENNReal.ofReal (Ct * lam ^ (1 : ℝ)) := by
    calc ∫⁻ p, p.2.2.1 * (K0 * Φ p) ∂μ = ∫⁻ p, K0 * (p.2.2.1 * Φ p) ∂μ :=
          lintegral_congr fun p => mul_left_comm _ _ _
      _ = K0 * ∫⁻ p, p.2.2.1 * Φ p ∂μ :=
          lintegral_const_mul _ ((measurable_fst.comp (measurable_snd.comp measurable_snd)).mul hΦ)
      _ ≤ K0 * ∫⁻ p in {p | t < 1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i},
            (1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i) ^ ((s' : ℕ) : ℝ) *
              p.2.2.1 ^ (1 : ℝ) * ENNReal.ofReal (G ^ (-(0 : ℝ))) ∂μ := by
          refine mul_le_mul_right ?_ _
          rw [← lintegral_indicator hS]
          refine lintegral_mono fun p => ?_
          have := phi_dom t p.1 p.2.1 p.2.2.1 (p.2.2.2 0) j k G
          simp only [hsum, Set.indicator_apply, Set.mem_ofPred_eq]
          exact this
      _ ≤ _ := mul_le_mul_right (htail μ hmarg) _
  have hA := hbound.trans (add_le_add (mul_le_mul_right hmass (K0 * cap))
    (mul_le_mul_right hint 2))
  refine ENNReal.div_le_of_le_mul (hA.trans ?_)
  have hκ0 : 0 ≤ κ := by positivity
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  calc K0 * cap * ENNReal.ofReal (6 * lam) +
        2 * (K0 * ENNReal.ofReal (Ct * lam ^ (1 : ℝ)))
      = ENNReal.ofReal (Kr * lam ^ (-κ) * (6 * lam) + 2 * (Kr * (Ct * lam))) := by
        rw [hcap, hK0, e2, Real.rpow_one, ← ENNReal.ofReal_mul hKrpos.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (C2 * (6 + 2 * Ct) * lam ^ (γ / 8 - κ) * (lam * nχ ^ (j + 1))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := final_real (lam := lam) (C2 := C2) (nχ := nχ) (Ct := Ct) (e := γ / 8) (κ := κ)
          hlam hlam1 hC2pos.le hn hCt0.le hκ0 j
        rw [hKr]
        linarith [this]
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]

end Auxiliary2117
end Z6

end
