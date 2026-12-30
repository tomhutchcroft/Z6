module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux
import Z6.Proofs.ClockGeometricFiniteCut

/-! # Filtered finite coefficients: the closure as a sum over seeds -/

@[expose] public section

open Classical MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators

namespace Z6

namespace Auxiliary2574

/-- The closing weight of a seed with contact sites `b, c`. -/
noncomputable def closeWeight (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
  ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
      ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
        ∂percolationMeasure L β

/-- The closure functional on functions of the seed, its internal bonds, contacts and clock. -/
noncomputable def closureSum (L : ℕ) (β : ℝ≥0)
    (f : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
    ∑' N : ℕ, F18.seedClockMass L β F E b c N *
      (closeWeight L β F b c * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) * f F E b c N

theorem lintegral_clockClosureMeasure (L : ℕ) (β : ℝ≥0) (g : Finset Site × ℕ → ℝ≥0∞) :
    ∫⁻ x, g x ∂clockClosureMeasure L β = closureSum L β fun F _ _ _ N => g (F, N) := by
  unfold clockClosureMeasure F18.seedClockSum closureSum closeWeight
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  refine tsum_congr fun F => Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => tsum_congr fun N => ?_
  ring

theorem closureSum_add (L : ℕ) (β : ℝ≥0) (f g : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) :
    closureSum L β (fun F E b c N => f F E b c N + g F E b c N) =
      closureSum L β f + closureSum L β g := by
  unfold closureSum
  rw [← tsum_add]
  refine tsum_congr fun F => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← tsum_add]
  refine tsum_congr fun N => ?_
  ring

theorem closureSum_const_mul (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞)
    (f : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) :
    closureSum L β (fun F E b c N => a * f F E b c N) = a * closureSum L β f := by
  unfold closureSum
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun F => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun N => ?_
  ring

theorem closureSum_finset_sum (L : ℕ) (β : ℝ≥0) {ι : Type*} (s : Finset ι)
    (f : ι → Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) :
    closureSum L β (fun F E b c N => ∑ u ∈ s, f u F E b c N) =
      ∑ u ∈ s, closureSum L β (f u) := by
  induction s using Finset.induction_on with
  | empty => simp [closureSum]
  | insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    rw [closureSum_add, ih]

theorem closureSum_mono (L : ℕ) (β : ℝ≥0)
    {f g : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞}
    (h : ∀ F E b c N, f F E b c N ≤ g F E b c N) : closureSum L β f ≤ closureSum L β g := by
  unfold closureSum
  gcongr with F E _ b _ c _ N
  exact h F E b c N

/-- A pointwise signed expansion into nonnegative pieces with finite closure values passes to
the real closure values. -/
theorem closureSum_toReal_expand (L : ℕ) (β : ℝ≥0) {ι : Type*} (s : Finset ι)
    (φ : Finset Site → Finset Bond → Site → Site → ℕ → ℝ) (coef : ι → ℝ)
    (h : ι → Finset Site → Finset Bond → Site → Site → ℕ → ℝ)
    (hφ : ∀ F E b c N, 0 ≤ φ F E b c N) (hh : ∀ u F E b c N, 0 ≤ h u F E b c N)
    (hfin : ∀ u ∈ s, closureSum L β (fun F E b c N => ENNReal.ofReal (h u F E b c N)) < ⊤)
    (heq : ∀ F E b c N, φ F E b c N = ∑ u ∈ s, coef u * h u F E b c N) :
    (closureSum L β fun F E b c N => ENNReal.ofReal (φ F E b c N)).toReal =
      ∑ u ∈ s, coef u *
        (closureSum L β fun F E b c N => ENNReal.ofReal (h u F E b c N)).toReal := by
  set H : ι → ℝ≥0∞ := fun u => closureSum L β fun F E b c N => ENNReal.ofReal (h u F E b c N)
  have key : ∀ F E b c N, ENNReal.ofReal (φ F E b c N) +
      ∑ u ∈ s, ENNReal.ofReal (max (-coef u) 0) * ENNReal.ofReal (h u F E b c N) =
      ∑ u ∈ s, ENNReal.ofReal (max (coef u) 0) * ENNReal.ofReal (h u F E b c N) := by
    intro F E b c N
    simp_rw [← ENNReal.ofReal_mul (le_max_right _ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => mul_nonneg (le_max_right _ _) (hh u F E b c N)),
      ← ENNReal.ofReal_sum_of_nonneg (fun u _ => mul_nonneg (le_max_right _ _) (hh u F E b c N)),
      ← ENNReal.ofReal_add (hφ F E b c N)
        (Finset.sum_nonneg fun u _ => mul_nonneg (le_max_right _ _) (hh u F E b c N))]
    congr 1
    rw [heq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases le_total 0 (coef u) with hc | hc
    · rw [max_eq_left hc, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hc, max_eq_left (by linarith)]; ring
  have hsum := congrArg (closureSum L β) (funext fun F => funext fun E => funext fun b =>
    funext fun c => funext fun N => key F E b c N)
  rw [closureSum_add, closureSum_finset_sum, closureSum_finset_sum] at hsum
  simp only [closureSum_const_mul] at hsum
  have hHt : ∀ u ∈ s, H u ≠ ⊤ := fun u hu => (hfin u hu).ne
  have hR : ∀ u ∈ s, ENNReal.ofReal (max (coef u) 0) * H u ≠ ⊤ := fun u hu =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHt u hu)
  have hL' : ∀ u ∈ s, ENNReal.ofReal (max (-coef u) 0) * H u ≠ ⊤ := fun u hu =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hHt u hu)
  have hrt : (∑ u ∈ s, ENNReal.ofReal (max (coef u) 0) * H u) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 hR
  have hφt : (closureSum L β fun F E b c N => ENNReal.ofReal (φ F E b c N)) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsum
    exact hrt hsum.symm
  have hlt : (∑ u ∈ s, ENNReal.ofReal (max (-coef u) 0) * H u) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 hL'
  have h2 := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hφt hlt, ENNReal.toReal_sum hL', ENNReal.toReal_sum hR] at h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _)] at h2
  have h3 : ∀ u (x : ℝ), coef u * x = max (coef u) 0 * x - max (-coef u) 0 * x := by
    intro u x
    rcases le_total 0 (coef u) with hc | hc
    · rw [max_eq_left hc, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hc, max_eq_left (by linarith)]; ring
  simp only [h3, Finset.sum_sub_distrib]
  linarith

end Auxiliary2574

end Z6

end

/-! # Filtered finite coefficients: the six resolvent coefficients -/

@[expose] public section

open MvPowerSeries Finset

namespace Z6

namespace Auxiliary2574

/-- The bivariate exponent with `i` in variable zero and `j` in variable one. -/
noncomputable abbrev mi (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

theorem mi_apply0 (i j : ℕ) : mi i j 0 = i := by simp [mi]

theorem mi_apply1 (i j : ℕ) : mi i j 1 = j := by simp [mi]

theorem fin2_eq_mi (f : Fin 2 →₀ ℕ) : f = mi (f 0) (f 1) := by
  ext x; fin_cases x <;> simp [mi]

theorem mi_inj {a b c d : ℕ} : mi a b = mi c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa [mi] using congrArg (fun f => f 0) h, by simpa [mi] using congrArg (fun f => f 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem zero_eq_mi : (0 : Fin 2 →₀ ℕ) = mi 0 0 := by simp [mi]

theorem single0_eq_mi (a : ℕ) : Finsupp.single (0 : Fin 2) a = mi a 0 := by simp [mi]

theorem single1_eq_mi (a : ℕ) : Finsupp.single (1 : Fin 2) a = mi 0 a := by simp [mi]

theorem coeff_mul_mi {R : Type*} [CommSemiring R] (φ ψ : MvPowerSeries (Fin 2) R) (i j : ℕ) :
    coeff (mi i j) (φ * ψ) = ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
      coeff (mi a b) φ * coeff (mi (i - a) (j - b)) ψ := by
  classical
  rw [coeff_mul, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (p.1 0, p.1 1))
    (fun ab => (mi ab.1 ab.2, mi (i - ab.1) (j - ab.2))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h : p.1 + p.2 = mi i j := by simpa using hp
    have h0 : p.1 0 + p.2 0 = i := by simpa using congrArg (fun f => f 0) h
    have h1 : p.1 1 + p.2 1 = j := by simpa using congrArg (fun f => f 1) h
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro ab hab
    simp only [Finset.mem_product, Finset.mem_range] at hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [fin2_eq_mi (mi ab.1 ab.2 + mi (i - ab.1) (j - ab.2)), mi_inj]
    constructor <;> simp <;> omega
  · intro p hp
    have h : p.1 + p.2 = mi i j := by simpa using hp
    have h0 : p.1 0 + p.2 0 = i := by simpa using congrArg (fun f => f 0) h
    have h1 : p.1 1 + p.2 1 = j := by simpa using congrArg (fun f => f 1) h
    ext1
    · exact (fin2_eq_mi p.1).symm
    · simp only
      rw [fin2_eq_mi p.2]; congr 1 <;> omega
  · intro ab _
    simp [mi_apply0, mi_apply1]
  · intro p hp
    have h : p.1 + p.2 = mi i j := by simpa using hp
    have h0 : p.1 0 + p.2 0 = i := by simpa using congrArg (fun f => f 0) h
    have h1 : p.1 1 + p.2 1 = j := by simpa using congrArg (fun f => f 1) h
    have e1 : p.2 = mi (i - p.1 0) (j - p.1 1) := by rw [fin2_eq_mi p.2, mi_inj]; omega
    dsimp only
    rw [← fin2_eq_mi p.1, ← e1]

theorem coeff_mi_X0_pow {R : Type*} [CommSemiring R] (a b e : ℕ) :
    coeff (mi a b) ((X 0 : MvPowerSeries (Fin 2) R) ^ e) = if a = e ∧ b = 0 then 1 else 0 := by
  classical
  rw [coeff_X_pow, single0_eq_mi]
  simp only [mi_inj]

theorem coeff_mi_X1_pow {R : Type*} [CommSemiring R] (a b e : ℕ) :
    coeff (mi a b) ((X 1 : MvPowerSeries (Fin 2) R) ^ e) = if a = 0 ∧ b = e then 1 else 0 := by
  classical
  rw [coeff_X_pow, single1_eq_mi]
  simp only [mi_inj]

theorem coeff_mi_X0 {R : Type*} [CommSemiring R] (a b : ℕ) :
    coeff (mi a b) (X 0 : MvPowerSeries (Fin 2) R) = if a = 1 ∧ b = 0 then 1 else 0 := by
  rw [← pow_one (X 0 : MvPowerSeries (Fin 2) R), coeff_mi_X0_pow]

theorem coeff_mi_X1 {R : Type*} [CommSemiring R] (a b : ℕ) :
    coeff (mi a b) (X 1 : MvPowerSeries (Fin 2) R) = if a = 0 ∧ b = 1 then 1 else 0 := by
  rw [← pow_one (X 1 : MvPowerSeries (Fin 2) R), coeff_mi_X1_pow]

theorem coeff_mi_C {R : Type*} [CommSemiring R] (a b : ℕ) (c : R) :
    coeff (mi a b) (C c : MvPowerSeries (Fin 2) R) = if a = 0 ∧ b = 0 then c else 0 := by
  classical
  rw [coeff_C, zero_eq_mi]
  simp only [mi_inj]

theorem coeff_mi_one {R : Type*} [CommSemiring R] (a b : ℕ) :
    coeff (mi a b) (1 : MvPowerSeries (Fin 2) R) = if a = 0 ∧ b = 0 then 1 else 0 := by
  rw [← map_one (C (σ := Fin 2) (R := R)), coeff_mi_C]

theorem coeff_marking (r : ℝ) (a b : ℕ) :
    coeff (mi a b) (clockMarkingSeries (𝕜 := ℝ) r) =
      if b = 0 then (if a = 0 then 1 else if a = 1 then r else if a = 2 then
        clockMarkWeight 2 r / 2 else 0) else 0 := by
  simp only [clockMarkingSeries, RCLike.ofReal_real_eq_id, id]
  generalize clockMarkWeight 2 r / 2 = w
  simp only [map_add, coeff_mi_one, coeff_C_mul, coeff_mi_X0_pow, coeff_mi_X0]
  split_ifs <;> simp_all

theorem coeff_shift (n z : ℝ) (a b : ℕ) :
    coeff (mi a b) (clockShiftSeries (𝕜 := ℝ) n z) =
      if a = 0 then (if b = 0 then z else if b = 1 then -(1 - z / n) else if b = 2 then
        -((1 - z / n) / (2 * n)) else 0) else 0 := by
  simp only [clockShiftSeries, RCLike.ofReal_real_eq_id, id]
  generalize 1 - z / n = u
  simp only [map_sub, coeff_mi_C, coeff_C_mul, coeff_mi_X1_pow, coeff_mi_X1]
  split_ifs <;> simp_all

/-- The explicit resolvent coefficients through total degree two. -/
noncomputable def resCoeff (n r z : ℝ) (i j : ℕ) : ℝ :=
  let K := (1 + z * r)⁻¹
  let u := 1 - z / n
  if i = 0 ∧ j = 0 then K
  else if i = 1 ∧ j = 0 then r * K ^ 2
  else if i = 0 ∧ j = 1 then r * u * K ^ 2
  else if i = 2 ∧ j = 0 then r ^ 2 * K ^ 3 + r / 2 * K ^ 2
  else if i = 1 ∧ j = 1 then 2 * r ^ 2 * u * K ^ 3
  else if i = 0 ∧ j = 2 then r ^ 2 * u ^ 2 * K ^ 3 + r * u / (2 * n) * K ^ 2
  else 0

theorem clockFiniteResolvent_coeff_eq (n r z : ℝ) (h : 1 + z * r ≠ 0) (i j : ℕ)
    (hij : i + j ≤ 2) :
    (clockFiniteResolvent n z r).coeff (mi i j) = resCoeff n r z i j := by
  set A : MvPowerSeries (Fin 2) ℝ := clockMarkingSeries r with hA
  set S : MvPowerSeries (Fin 2) ℝ := clockShiftSeries n z with hS
  set Ai := A⁻¹ with hAi
  set Xs := Ai + C r * S with hXs
  have hcA : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, zero_eq_mi, hA, coeff_marking]; simp
  have hAA : A * Ai = 1 := MvPowerSeries.mul_inv_cancel A (by rw [hcA]; exact one_ne_zero)
  have eA : ∀ a b, coeff (mi a b) (A * Ai) = if a = 0 ∧ b = 0 then 1 else 0 := by
    intro a b; rw [hAA, coeff_mi_one]
  have cA : ∀ a b, coeff (mi a b) A = if b = 0 then (if a = 0 then 1 else if a = 1 then r
      else if a = 2 then clockMarkWeight 2 r / 2 else 0) else 0 := coeff_marking r
  have cS : ∀ a b, coeff (mi a b) S = if a = 0 then (if b = 0 then z else if b = 1 then
      -(1 - z / n) else if b = 2 then -((1 - z / n) / (2 * n)) else 0) else 0 := coeff_shift n z
  have e00 := eA 0 0; have e10 := eA 1 0; have e01 := eA 0 1
  have e20 := eA 2 0; have e11 := eA 1 1; have e02 := eA 0 2
  simp only [coeff_mul_mi, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cA]
    at e00 e10 e01 e20 e11 e02
  norm_num at e00 e10 e01 e20 e11 e02
  have a00 : coeff (mi 0 0) Ai = 1 := e00
  have a01 : coeff (mi 0 1) Ai = 0 := by simpa [a00] using e01
  have a10 : coeff (mi 1 0) Ai = -r := by rw [a00] at e10; linarith
  have a02 : coeff (mi 0 2) Ai = 0 := by simpa [a00, a01] using e02
  have a11 : coeff (mi 1 1) Ai = 0 := by simpa [a00, a01, a10] using e11
  have a20 : coeff (mi 2 0) Ai = r ^ 2 - clockMarkWeight 2 r / 2 := by
    rw [a00, a10] at e20; linarith
  have cX : ∀ a b, coeff (mi a b) Xs = coeff (mi a b) Ai + r * coeff (mi a b) S := by
    intro a b; simp [hXs]
  have x00 : coeff (mi 0 0) Xs = 1 + z * r := by rw [cX, a00, cS]; simp; ring
  have x10 : coeff (mi 1 0) Xs = -r := by rw [cX, a10, cS]; simp
  have x01 : coeff (mi 0 1) Xs = -(r * (1 - z / n)) := by rw [cX, a01, cS]; simp; ring
  have x20 : coeff (mi 2 0) Xs = -(r / 2) := by
    rw [cX, a20, cS]; simp [clockMarkWeight]; ring
  have x11 : coeff (mi 1 1) Xs = 0 := by rw [cX, a11, cS]; simp
  have x02 : coeff (mi 0 2) Xs = -(r * ((1 - z / n) / (2 * n))) := by
    rw [cX, a02, cS]; simp
  have hcX : constantCoeff Xs ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, zero_eq_mi, x00]; exact h
  have hXX : Xs * Xs⁻¹ = 1 := MvPowerSeries.mul_inv_cancel Xs hcX
  have eX : ∀ a b, coeff (mi a b) (Xs * Xs⁻¹) = if a = 0 ∧ b = 0 then 1 else 0 := by
    intro a b; rw [hXX, coeff_mi_one]
  have f00 := eX 0 0; have f10 := eX 1 0; have f01 := eX 0 1
  have f20 := eX 2 0; have f11 := eX 1 1; have f02 := eX 0 2
  simp only [coeff_mul_mi, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    x00, x10, x01, x20, x11, x02] at f00 f10 f01 f20 f11 f02
  norm_num at f00 f10 f01 f20 f11 f02
  have hres : clockFiniteResolvent n z r = MvPowerSeries.truncTotal 3 Xs⁻¹ := by
    simp only [clockFiniteResolvent, hXs, hAi, hA, hS, RCLike.ofReal_real_eq_id, id]
  rw [hres, MvPowerSeries.coeff_truncTotal _ (by simp only [mi, map_add, Finsupp.degree_single]; omega)]
  have hK : (1 + z * r) * (1 + z * r)⁻¹ = 1 := mul_inv_cancel₀ h
  set K := (1 + z * r)⁻¹ with hKdef
  have hsolve : ∀ R c : ℝ, (1 + z * r) * R = c → R = c * K := fun R c hR => by
    rw [← hR, mul_comm (1 + z * r), mul_assoc, hK, mul_one]
  have r00 : coeff (mi 0 0) Xs⁻¹ = K :=
    (hsolve _ 1 (by linear_combination f00)).trans (one_mul K)
  have r10 : coeff (mi 1 0) Xs⁻¹ = r * K ^ 2 := by
    rw [hsolve (coeff (mi 1 0) Xs⁻¹) (r * K) (by linear_combination f10 + r * r00)]; ring
  have r01 : coeff (mi 0 1) Xs⁻¹ = r * (1 - z / n) * K ^ 2 := by
    rw [hsolve (coeff (mi 0 1) Xs⁻¹) (r * (1 - z / n) * K) (by linear_combination f01 + r * (1 - z / n) * r00)]
    ring
  have r20 : coeff (mi 2 0) Xs⁻¹ = r ^ 2 * K ^ 3 + r / 2 * K ^ 2 := by
    rw [hsolve (coeff (mi 2 0) Xs⁻¹) (r * (r * K ^ 2) + r / 2 * K)
      (by linear_combination f20 + r * r10 + r / 2 * r00)]
    ring
  have r11 : coeff (mi 1 1) Xs⁻¹ = 2 * r ^ 2 * (1 - z / n) * K ^ 3 := by
    rw [hsolve (coeff (mi 1 1) Xs⁻¹) (r * (r * (1 - z / n) * K ^ 2) + r * (1 - z / n) * (r * K ^ 2))
      (by linear_combination f11 + r * r01 + r * (1 - z / n) * r10)]
    ring
  have r02 : coeff (mi 0 2) Xs⁻¹ =
      r ^ 2 * (1 - z / n) ^ 2 * K ^ 3 + r * (1 - z / n) / (2 * n) * K ^ 2 := by
    rw [hsolve (coeff (mi 0 2) Xs⁻¹) (r * (1 - z / n) * (r * (1 - z / n) * K ^ 2) +
        r * ((1 - z / n) / (2 * n)) * K)
      (by linear_combination f02 + r * (1 - z / n) * r01 + r * ((1 - z / n) / (2 * n)) * r00)]
    ring
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  clear f00 f10 f01 f20 f11 f02 e00 e10 e01 e20 e11 e02 cA cS eX eA
  interval_cases i <;> interval_cases j <;>
    first | omega | (simp only [r00, r10, r01, r20, r11, r02, hKdef, resCoeff]; norm_num)

end Auxiliary2574

end Z6

end

/-!
# Filtered finite coefficients: geometric evaluation of the segment expansion

Applied coordinatewise, it turns a segment identity valid for all clocks into the continuum
identity.
-/

@[expose] public section

open Finset

namespace Z6

namespace Auxiliary2574

theorem clockTest_real (n z : ℝ) (N : ℕ) : clockTest n z N = (1 - z / n) ^ N := by
  simp [clockTest]

/-- Transform of the clock test. -/
theorem hasSum_gw_test (n z x : ℝ) (hy : |x * (1 - z / n)| < 1) :
    HasSum (fun N : ℕ => (1 - x) * x ^ N * clockTest n z N) ((1 - x) / (1 - x * (1 - z / n))) := by
  have h := (hasSum_geometric_of_abs_lt_one hy).mul_left (1 - x)
  simp only [clockTest_real]
  convert h using 1
  · funext N; rw [mul_pow]; ring
  · rw [div_eq_mul_inv]

/-- Transform of a scaled binomial coefficient. -/
theorem hasSum_gw_choose (n x : ℝ) (o : ℕ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun N : ℕ => (1 - x) * x ^ N * ((n ^ o)⁻¹ * (N.choose o : ℝ)))
      ((1 - x) * (n ^ o)⁻¹ * (x ^ o / (1 - x) ^ (o + 1))) := by
  have hx : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one o hx).mul_left ((1 - x) * (n ^ o)⁻¹ * x ^ o)
  have h2 : HasSum (fun t : ℕ => (fun N : ℕ => (1 - x) * x ^ N * ((n ^ o)⁻¹ * (N.choose o : ℝ)))
      (t + o)) ((1 - x) * (n ^ o)⁻¹ * (x ^ o / (1 - x) ^ (o + 1))) := by
    convert h using 1
    · funext t; simp only [pow_add]; ring
    · ring
  have h0 : ∑ i ∈ range o, (1 - x) * x ^ i * ((n ^ o)⁻¹ * ((i.choose o : ℕ) : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  refine (hasSum_nat_add_iff' o).1 ?_
  rw [h0, sub_zero]
  exact h2

/-- The parametrization `x = n r / (1 + n r)`. -/
noncomputable def gx (n r : ℝ) : ℝ := n * r / (1 + n * r)

theorem gx_props (n r : ℝ) (hn : 0 < n) (hr : 0 ≤ r) :
    0 ≤ gx n r ∧ gx n r < 1 ∧ 1 - gx n r = (1 + n * r)⁻¹ := by
  have hpos : 0 < 1 + n * r := by positivity
  refine ⟨div_nonneg (by positivity) hpos.le, (div_lt_one hpos).2 (by linarith), ?_⟩
  unfold gx; field_simp; ring

theorem gw_test_value (n r z : ℝ) (hn : 0 < n) (hr : 0 ≤ r) (hz0 : 0 ≤ z) (hzn : z ≤ n) :
    HasSum (fun N : ℕ => (1 - gx n r) * gx n r ^ N * clockTest n z N) (1 + z * r)⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := gx_props n r hn hr
  have hu0 : 0 ≤ 1 - z / n := by rw [sub_nonneg, div_le_one hn]; exact hzn
  have hu1 : 1 - z / n ≤ 1 := by have : 0 ≤ z / n := div_nonneg hz0 hn.le; linarith
  have hy : |gx n r * (1 - z / n)| < 1 := by
    rw [abs_of_nonneg (mul_nonneg h0 hu0)]
    calc gx n r * (1 - z / n) ≤ gx n r * 1 := mul_le_mul_of_nonneg_left hu1 h0
      _ < 1 := by simpa using h1
  convert hasSum_gw_test n z (gx n r) hy using 1
  have hpos : 0 < 1 + n * r := by positivity
  have hzr : 0 < 1 + z * r := by positivity
  have hn' : n ≠ 0 := hn.ne'
  have hzr' : 1 + z * r ≠ 0 := hzr.ne'
  have hpos' : 1 + n * r ≠ 0 := hpos.ne'
  rw [h2]; unfold gx
  rw [eq_comm, div_eq_iff (by field_simp; ring_nf; positivity)]
  field_simp
  ring

theorem gw_choose_value (n r : ℝ) (hn : 0 < n) (hr : 0 ≤ r) (o : ℕ) :
    HasSum (fun N : ℕ => (1 - gx n r) * gx n r ^ N * ((n ^ o)⁻¹ * (N.choose o : ℝ))) (r ^ o) := by
  obtain ⟨h0, h1, h2⟩ := gx_props n r hn hr
  convert hasSum_gw_choose n (gx n r) o h0 h1 using 1
  have hpos : 0 < 1 + n * r := by positivity
  have hx : gx n r = n * r * (1 - gx n r) := by rw [h2]; unfold gx; field_simp
  have h1x : (1 - gx n r) ≠ 0 := by rw [h2]; positivity
  have hn' : n ^ o ≠ 0 := pow_ne_zero _ hn.ne'
  have hxo : gx n r ^ o = n ^ o * r ^ o * (1 - gx n r) ^ o := by
    conv_lhs => rw [hx]
    rw [mul_pow, mul_pow]
  rw [hxo, pow_succ]
  field_simp

/-- The finite-cut remainder in the form used by the segment expansion. -/
noncomputable def segRem (n z : ℝ) (o h M : ℕ) : ℝ :=
  (n ^ o)⁻¹ * ∑ E ∈ (range M).powersetCard o,
    clockTest n z (((range M).filter fun e => e ∉ E ∧ (E.filter fun e' => e' < e).card = h).card)

theorem segRem_eq (n z : ℝ) (hn : 0 < n) (hz0 : 0 < z) (hzn : z ≤ n) (o h M : ℕ) (ho : 1 ≤ o)
    (hh : h ≤ o) :
    segRem n z o h M = ((-z) ^ o)⁻¹ *
      (clockTest n z M - ∑ i ∈ range o, (-z) ^ i * (n ^ i)⁻¹ * (M.choose i : ℝ)) := by
  obtain ⟨h1, -⟩ := clock_geometric_finite_cut n z hn ⟨hz0.le, hzn⟩ M o h ho hh
  have hz : (-z) ^ o ≠ 0 := pow_ne_zero _ (by linarith)
  rw [eq_inv_mul_iff_mul_eq₀ hz, mul_comm, h1]
  simp only [segRem]
  ring

theorem segRem_indep (n z : ℝ) (hn : 0 < n) (hz0 : 0 < z) (hzn : z ≤ n) (o h g M : ℕ)
    (ho : 1 ≤ o) (hh : h ≤ o) (hg : g ≤ o) : segRem n z o h M = segRem n z o g M := by
  rw [segRem_eq n z hn hz0 hzn o h M ho hh, segRem_eq n z hn hz0 hzn o g M ho hg]

theorem gw_segRem_value (n r z : ℝ) (hn : 0 < n) (hr : 0 ≤ r) (hz0 : 0 < z) (hzn : z ≤ n)
    (o h : ℕ) (ho : 1 ≤ o) (hh : h ≤ o) :
    HasSum (fun M : ℕ => (1 - gx n r) * gx n r ^ M * segRem n z o h M)
      (r ^ o * (1 + z * r)⁻¹) := by
  have hT := gw_test_value n r z hn hr hz0.le hzn
  have hC : HasSum (fun M : ℕ => ∑ i ∈ range o, (-z) ^ i *
      ((1 - gx n r) * gx n r ^ M * ((n ^ i)⁻¹ * (M.choose i : ℝ))))
      (∑ i ∈ range o, (-z) ^ i * r ^ i) :=
    hasSum_sum fun i _ => (gw_choose_value n r hn hr i).mul_left _
  have hsum := (hT.sub hC).mul_left (((-z) ^ o)⁻¹)
  convert hsum using 1
  · funext M
    rw [segRem_eq n z hn hz0 hzn o h M ho hh,
      show ∀ a b T S : ℝ, a * (b * (T - S)) = b * (a * T - a * S) from fun _ _ _ _ => by ring,
      Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hzr : 0 < 1 + z * r := by positivity
    have hz : (-z) ^ o ≠ 0 := pow_ne_zero _ (by linarith)
    have hg : ∑ i ∈ range o, (-z) ^ i * r ^ i = (1 - (-z * r) ^ o) / (1 + z * r) := by
      simp_rw [← mul_pow]
      have hzr0 : 0 ≤ z * r := by positivity
      rw [geom_sum_eq (by nlinarith) o, div_eq_div_iff (by nlinarith) hzr.ne']
      ring
    rw [hg]
    field_simp
    ring

/-- Coordinatewise transform of an identity valid for all clocks. -/
theorem transform_identity {k : ℕ} {α : Type*} (s : Finset α) (c : α → ℝ)
    (X : α → Fin k → ℕ → ℝ) (Xh : α → Fin k → ℝ) (Y : Fin k → ℕ → ℝ) (Yh : Fin k → ℝ)
    (c0 : ℝ) (w : Fin k → ℕ → ℝ)
    (hX : ∀ a ∈ s, ∀ l, HasSum (fun t => w l t * X a l t) (Xh a l))
    (hY : ∀ l, HasSum (fun t => w l t * Y l t) (Yh l))
    (hid : ∀ N : Fin k → ℕ, ∑ a ∈ s, c a * ∏ l, X a l (N l) = c0 * ∏ l, Y l (N l)) :
    ∑ a ∈ s, c a * ∏ l, Xh a l = c0 * ∏ l, Yh l := by
  classical
  have key : ∀ m : ℕ, ∀ N : Fin k → ℕ,
      ∑ a ∈ s, c a * ∏ l, (if l.val < m then Xh a l else X a l (N l)) =
        c0 * ∏ l, (if l.val < m then Yh l else Y l (N l)) := by
    intro m
    induction m with
    | zero => intro N; simpa using hid N
    | succ m ih =>
      intro N
      by_cases hm : m < k
      · set ml : Fin k := ⟨m, hm⟩
        have hml : ∀ l : Fin k, l ≠ ml → (l.val < m + 1 ↔ l.val < m) := by
          intro l hl
          have : l.val ≠ m := fun h => hl (Fin.ext h)
          omega
        set G : α → ℝ := fun a => ∏ l ∈ univ.erase ml, (if l.val < m then Xh a l else X a l (N l))
        set H : ℝ := ∏ l ∈ univ.erase ml, (if l.val < m then Yh l else Y l (N l))
        have hL : ∀ t a, ∏ l, (if l.val < m then Xh a l else X a l (Function.update N ml t l)) =
            X a ml t * G a := by
          intro t a
          rw [← Finset.mul_prod_erase univ
            (fun l => if l.val < m then Xh a l else X a l (Function.update N ml t l)) (mem_univ ml)]
          have e1 : (if ml.val < m then Xh a ml else X a ml (Function.update N ml t ml)) =
              X a ml t := by simp [ml]
          rw [e1]
          congr 1
          exact Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        have hR : ∀ t, ∏ l, (if l.val < m then Yh l else Y l (Function.update N ml t l)) =
            Y ml t * H := by
          intro t
          rw [← Finset.mul_prod_erase univ
            (fun l => if l.val < m then Yh l else Y l (Function.update N ml t l)) (mem_univ ml)]
          have e1 : (if ml.val < m then Yh ml else Y ml (Function.update N ml t ml)) =
              Y ml t := by simp [ml]
          rw [e1]
          congr 1
          exact Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        have hs1 : HasSum (fun t => ∑ a ∈ s, c a * G a * (w ml t * X a ml t))
            (∑ a ∈ s, c a * G a * Xh a ml) :=
          hasSum_sum fun a ha => (hX a ha ml).mul_left _
        have hs2 : HasSum (fun t => c0 * H * (w ml t * Y ml t)) (c0 * H * Yh ml) :=
          (hY ml).mul_left _
        have heq : (fun t => ∑ a ∈ s, c a * G a * (w ml t * X a ml t)) =
            fun t => c0 * H * (w ml t * Y ml t) := by
          funext t
          have := ih (Function.update N ml t)
          simp only [hL, hR] at this
          calc ∑ a ∈ s, c a * G a * (w ml t * X a ml t)
              = w ml t * ∑ a ∈ s, c a * (X a ml t * G a) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
            _ = c0 * H * (w ml t * Y ml t) := by rw [this]; ring
        rw [heq] at hs1
        have hu := hs1.unique hs2
        have hL' : ∀ a, ∏ l, (if l.val < m + 1 then Xh a l else X a l (N l)) = Xh a ml * G a := by
          intro a
          rw [← Finset.mul_prod_erase univ
            (fun l => if l.val < m + 1 then Xh a l else X a l (N l)) (mem_univ ml)]
          have e1 : (if ml.val < m + 1 then Xh a ml else X a ml (N ml)) = Xh a ml := by simp [ml]
          rw [e1]
          congr 1
          exact Finset.prod_congr rfl fun l hl => if_congr (hml l (Finset.ne_of_mem_erase hl)) rfl rfl
        have hR' : ∏ l, (if l.val < m + 1 then Yh l else Y l (N l)) = Yh ml * H := by
          rw [← Finset.mul_prod_erase univ
            (fun l => if l.val < m + 1 then Yh l else Y l (N l)) (mem_univ ml)]
          have e1 : (if ml.val < m + 1 then Yh ml else Y ml (N ml)) = Yh ml := by simp [ml]
          rw [e1]
          congr 1
          exact Finset.prod_congr rfl fun l hl => if_congr (hml l (Finset.ne_of_mem_erase hl)) rfl rfl
        simp only [hL', hR']
        calc ∑ a ∈ s, c a * (Xh a ml * G a) = ∑ a ∈ s, c a * G a * Xh a ml :=
              Finset.sum_congr rfl fun a _ => by ring
          _ = c0 * H * Yh ml := hu
          _ = c0 * (Yh ml * H) := by ring
      · have h1 : ∀ l : Fin k, l.val < m + 1 ↔ l.val < m := fun l => by have := l.2; omega
        simp only [h1]
        exact ih N
  have := key k (fun _ => 0)
  simpa using this

/-- The continuum segment identity: the geometric transform of the segment expansion, with an
independent radius in every segment. -/
theorem segment_continuum (n z : ℝ) (hn : 0 < n) (hz0 : 0 < z) (hzn : z ≤ n) {κ k : ℕ}
    (terms : Finset ((Fin k → Fin κ) × Finset (Fin k))) (poly : (Fin k → Fin κ) × Finset (Fin k) → ℝ)
    (c0 : ℝ) (hord : ∀ a ∈ terms, ∀ l ∈ a.2, 1 ≤ (a.1 l).val)
    (hid : ∀ N : Fin k → ℕ, c0 * ∏ l, clockTest n z (N l) =
      ∑ a ∈ terms, poly a * ∏ l, (if l ∈ a.2 then segRem n z (a.1 l).val 0 (N l)
        else (n ^ (a.1 l).val)⁻¹ * ((N l).choose (a.1 l).val : ℝ)))
    (r : Fin k → ℝ) (hr : ∀ l, 0 ≤ r l) :
    c0 * ∏ l, (1 + z * r l)⁻¹ = ∑ a ∈ terms, poly a * ∏ l,
      (if l ∈ a.2 then r l ^ (a.1 l).val * (1 + z * r l)⁻¹ else r l ^ (a.1 l).val) := by
  refine (transform_identity terms poly
    (fun a l t => if l ∈ a.2 then segRem n z (a.1 l).val 0 t
      else (n ^ (a.1 l).val)⁻¹ * (t.choose (a.1 l).val : ℝ))
    (fun a l => if l ∈ a.2 then r l ^ (a.1 l).val * (1 + z * r l)⁻¹ else r l ^ (a.1 l).val)
    (fun _ t => clockTest n z t) (fun l => (1 + z * r l)⁻¹) c0
    (fun l t => (1 - gx n (r l)) * gx n (r l) ^ t) ?_ ?_ fun N => (hid N).symm).symm
  · intro a ha l
    by_cases hl : l ∈ a.2
    · simp only [hl, ite_true]
      exact gw_segRem_value n (r l) z hn (hr l) hz0 hzn _ 0 (hord a ha l hl) (Nat.zero_le _)
    · simp only [hl, ite_false]
      exact gw_choose_value n (r l) hn (hr l) _
  · intro l
    exact gw_test_value n (r l) z hn (hr l) hz0.le hzn

end Auxiliary2574

end Z6

end
