module

public import Mathlib

public section
namespace Z6.Auxiliary77

open scoped ComplexConjugate

section Weighted

variable {ι : Type*}

@[expose] def sqIntegrable (w : ι → ℝ) (f : ι → ℂ) := Summable (fun i => w i * ‖f i‖ ^ 2)

@[expose] noncomputable def pairing (w : ι → ℝ) (f g : ι → ℂ) := ∑' i, (w i : ℂ) * conj (f i) * g i

@[expose] noncomputable def operate (w : ι → ℝ) (K : ι → ι → ℂ) (f : ι → ℂ) (i : ι) :=
  ∑' j, (w j : ℂ) * K i j * f j

variable {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : HasSum w 1)
  {K : ι → ι → ℂ} {k : ℝ} (hk : ∀ i j, ‖K i j‖ ≤ k)

include hw hw1 in
theorem l1_of_l2 {f : ι → ℂ} (hf : sqIntegrable w f) :
    Summable (fun i => w i * ‖f i‖) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) _ (hw1.summable.add hf)
  intro i
  change w i * ‖f i‖ ≤ w i + w i * ‖f i‖^2
  rw [← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  nlinarith [sq_nonneg (‖f i‖ - 1)]

include hw hw1 in
theorem mean_sq_le {f : ι → ℂ} (hf : sqIntegrable w f) :
    (∑' i, w i * ‖f i‖)^2 ≤ ∑' i, w i * ‖f i‖^2 := by
  let m := ∑' i, w i * ‖f i‖
  have h1 := ((l1_of_l2 hw hw1 hf).hasSum.mul_right (2*m))
  have h2 := hf.hasSum.add (hw1.mul_right (m^2))
  have hb := hasSum_le (fun i => show w i * ‖f i‖ * (2*m) ≤ w i * ‖f i‖^2 + w i * m^2 by
    nlinarith [mul_nonneg (hw i) (sq_nonneg (‖f i‖ - m))]) h1 h2
  change m^2 ≤ _
  change m * (2*m) ≤ _ + 1 * m^2 at hb
  linarith

include hw hk in
theorem row_norm_le (f : ι → ℂ) (i j : ι) :
    ‖(w j : ℂ) * K i j * f j‖ ≤ w j * ‖f j‖ * k := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (hk i j) (mul_nonneg (hw j) (norm_nonneg _))

include hw hw1 hk in
theorem row_abs {f : ι → ℂ} (hf : sqIntegrable w f) (i : ι) :
    Summable (fun j => ‖(w j : ℂ) * K i j * f j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (row_norm_le hw hk f i)
    ((l1_of_l2 hw hw1 hf).mul_right k)

include hw hw1 hk in
theorem output_bound {f : ι → ℂ} (hf : sqIntegrable w f) (i : ι) :
    ‖operate w K f i‖ ≤ (∑' j, w j * ‖f j‖) * k := by
  have h := row_abs hw hw1 hk hf i
  apply (norm_tsum_le_tsum_norm h).trans
  rw [← tsum_mul_right]
  exact h.tsum_le_tsum (row_norm_le hw hk f i) ((l1_of_l2 hw hw1 hf).mul_right k)

include hw hw1 hk in
theorem output_l2_bound {f : ι → ℂ} (hf : sqIntegrable w f) :
    sqIntegrable w (operate w K f) ∧
    (∑' i, w i * ‖operate w K f i‖^2) ≤ (k^2 + 1) * ∑' i, w i * ‖f i‖^2 := by
  let m := ∑' i, w i * ‖f i‖
  have h (i : ι) : w i * ‖operate w K f i‖^2 ≤ w i * (m*k)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (output_bound hw hw1 hk hf i) _) (hw i)
  have hs := (hw1.mul_right ((m*k)^2))
  have ho := Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _)) h hs.summable
  refine ⟨ho, (hasSum_le h ho.hasSum hs).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_right (mean_sq_le hw hw1 hf) (sq_nonneg k)
  change m^2 * k^2 ≤ _ at hh
  have hpos : 0 ≤ ∑' i, w i * ‖f i‖^2 := tsum_nonneg fun i => mul_nonneg (hw i) (sq_nonneg ‖f i‖)
  nlinarith

include hw in
theorem pair_abs {f g : ι → ℂ} (hf : sqIntegrable w f) (hg : sqIntegrable w g) :
    Summable (fun i => (w i : ℂ) * conj (f i) * g i) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hf.add hg)
  intro i
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i), Complex.norm_conj]
  change w i * ‖f i‖ * ‖g i‖ ≤ w i * ‖f i‖^2 + w i * ‖g i‖^2
  rw [mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖), sq_nonneg ‖f i‖, sq_nonneg ‖g i‖]

theorem pairing_self (w : ι → ℝ) (f : ι → ℂ) :
    pairing w f f = ((∑' i, w i * ‖f i‖^2 : ℝ) : ℂ) := by
  simp only [pairing, mul_assoc, Complex.conj_mul', Complex.ofReal_tsum, Complex.ofReal_mul,
    Complex.ofReal_pow]

include hw hw1 hk in
theorem pair_operator {f g : ι → ℂ} (hf : sqIntegrable w f) (hg : sqIntegrable w g)
    (hK : ∀ i j, conj (K j i) = K i j) :
    pairing w f (operate w K g) = pairing w (operate w K f) g := by
  let D := fun i j => ((w i : ℂ) * conj (f i)) * ((w j : ℂ) * K i j * g j)
  have hD : Summable (fun p : ι × ι => D p.1 p.2) := by
    apply Summable.of_norm
    have hh := (l1_of_l2 hw hw1 hf).mul_of_nonneg (l1_of_l2 hw hw1 hg)
      (fun i => mul_nonneg (hw i) (norm_nonneg _)) (fun j => mul_nonneg (hw j) (norm_nonneg _))
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hh.mul_right k)
    rintro ⟨i,j⟩
    change ‖D i j‖ ≤ _ * k
    simp only [D, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw _)]
    calc
      _ = (w i * ‖f i‖ * (w j * ‖g j‖)) * ‖K i j‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hk i j)
        (mul_nonneg (mul_nonneg (hw i) (norm_nonneg _)) (mul_nonneg (hw j) (norm_nonneg _)))
  calc
    pairing w f (operate w K g) = ∑' i, ∑' j, D i j := by
      simp only [pairing, operate, D, tsum_mul_left]
    _ = ∑' j, ∑' i, D i j := (hD.tsum_comm' (f := D) (fun i => hD.prod_factor i)
      (fun j => hD.prod_symm.prod_factor j)).symm
    _ = pairing w (operate w K f) g := by
      apply tsum_congr
      intro j
      simp only [operate, Complex.conj_tsum, map_mul, Complex.conj_ofReal, hK,
        ← tsum_mul_left, ← tsum_mul_right]
      apply tsum_congr
      intro i
      dsimp [D]
      ring

include hw in
theorem project_orthogonal {u f : ι → ℂ} (hu : sqIntegrable w u)
    (hu1 : pairing w u u = 1) (hf : sqIntegrable w f) :
    sqIntegrable w (fun i => u i * pairing w u f) ∧
      pairing w u (f - fun i => u i * pairing w u f) = 0 := by
  let c := pairing w u f
  have hp : sqIntegrable w (fun i => u i * c) := by
    apply (hu.mul_right (‖c‖^2)).congr
    intro i
    simp only [norm_mul, mul_pow, mul_assoc]
  refine ⟨hp, ?_⟩
  have hsub := (pair_abs hw hu hf).tsum_sub (pair_abs hw hu hp)
  change (∑' i, (w i : ℂ) * conj (u i) * (f i - u i * c)) = 0
  simp_rw [mul_sub]
  rw [hsub]
  have heq : (∑' i, (w i : ℂ) * conj (u i) * (u i * c)) = c := by
    simp_rw [← mul_assoc _ (u _) c]
    rw [tsum_mul_right]
    change pairing w u u * c = c
    rw [hu1, one_mul]
  rw [heq]
  exact sub_self c

end Weighted

end Z6.Auxiliary77
