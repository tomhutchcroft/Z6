module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.FiniteRankPathDeficitCrudeAndWeightedBoundsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.ClockExteriorDisplacementCapAndTail
import Z6.Foundations.TwoPoint
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux

/-! Pointwise finite-rank deficit estimates for `loss:descent#crude-bounds#on-history`. -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6.Auxiliary2696
open Z6.Auxiliary568
noncomputable section
variable {L n : ℕ} {β : ℝ≥0} {C ν θ : ℝ} [NeZero n]
private def big (C : ℝ) := 4*C*C^4 + 4*(C*(C^2+C))
private def finalC (C : ℝ) := 6*(2*C + big C)
def crudeConstant (C : ℝ) := finalC C
theorem crudeConstant_pos {C : ℝ} (hC : 0 < C) : 0 < crudeConstant C := by
  unfold crudeConstant finalC big; positivity
private def X (L : ℕ) (β : ℝ≥0) (n : ℕ) := cycleUnitU L β (n+1)
private def Msp (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (j : ℕ) :=
  mass L β (sp L β (fun x => ENNReal.ofReal (W (corrLength L β) j x)) : P n → _)
@[expose] def Rm (L : ℕ) (β : ℝ≥0) (m : ℕ) :=
  rInt L β m (Auxiliary533.psiE L β) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
@[expose] def Pm (L : ℕ) (β : ℝ≥0) (m j : ℕ) :=
  rInt L β m (sw (corrLength L β) j)
@[expose] def Vm (L : ℕ) (β : ℝ≥0) (k : ℕ) :=
  volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k)

theorem Rm_eq (L : ℕ) (β : ℝ≥0) (m : ℕ) :
    Rm L β m = rInt L β m (Auxiliary533.psiE L β) /
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := rfl

theorem Pm_eq (L : ℕ) (β : ℝ≥0) (m j : ℕ) :
    Pm L β m j = rInt L β m (sw (corrLength L β) j) := rfl

theorem Vm_eq (L : ℕ) (β : ℝ≥0) (k : ℕ) :
    Vm L β k = volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) := rfl

private structure Facts (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (C θ : ℝ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hc : 1 ≤ C
  hχ : 0 < chiReal L β
  hζ : 0 < zetaReal L β
  hξ : 0 < corrLength L β
  hG : 0 < flowG L β
  hl : 0 < flowLambda L β
  hl1 : flowLambda L β ≤ 1
  hk : 0 < clockScale L β
  hB : 0 ≤ flowB L β
  hr : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β
  col : Coll L β n
  hm : flowB L β ^ (n-1) ≤ C
  hg : flowLambda L β ^ θ / 2 ≤ flowG L β

private theorem norm_le {a : ℝ≥0∞} {x c : ℝ} (hx : 0 < x)
    (h : a ≤ ENNReal.ofReal (c*x)) : a / ENNReal.ofReal x ≤ ENNReal.ofReal c := by
  rw [mul_comm, ENNReal.ofReal_mul hx.le, mul_comm] at h
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top).2 h

private theorem high_scale {l G θ : ℝ} (hl : 0 < l) (hg : l^θ/2 ≤ G) :
    l⁻¹ * G ^ (-(2 : ℤ)) ≤ 4 * l^(-1 - 2*θ) := by
  have hp := Real.rpow_pos_of_pos hl θ
  rw [zpow_neg, Real.rpow_sub hl, Real.rpow_neg hl.le, Real.rpow_one,
    mul_comm 2 θ, Real.rpow_mul hl.le, Real.rpow_two]
  calc
    _ ≤ l⁻¹ * ((l^θ/2)^2)⁻¹ := by gcongr; exact pow_le_pow_left₀ (by positivity) hg _
    _ = _ := by field_simp; ring

private theorem unit (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] :
    X L β n = (flowG L β * chiReal L β)^(n-1) * (flowG L β ^ 2 * chiReal L β ^ 3) *
      flowLambda L β := by
  unfold X cycleUnitU
  rw [show n+1 = n-1+2 by have := NeZero.ne n; omega, pow_add]
  ring

private theorem ordinary (s : Facts L β n C θ)
    (h : Rm L β (n-1) ≤ ENNReal.ofReal (C*flowLambda L β^(1-ν))) :
    H L β n ≤ ENNReal.ofReal (C * flowLambda L β ^ (-ν) * X L β n) := by
  obtain ⟨_, hb, hc, hχ, _, _, hG, hl, _, _, _, _, col, _⟩ := s
  have hc0 := one_pos.trans_le hc
  unfold Rm at h
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top] at h
  unfold H
  simp_rw [rowD hb]
  refine (col _ (Auxiliary533.psiE_image L β)).trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    unit, Real.rpow_sub hl, Real.rpow_one, Real.rpow_neg hl.le]
  congr 1
  ring

private theorem spatial (s : Facts L β n C θ) (j : ℕ) (hd : (4:ℝ)^(2*j) ≤ C)
    (h0 : Pm L β 0 j ≤ ENNReal.ofReal (C * chiReal L β))
    (hm : Pm L β (n-1) j ≤ ENNReal.ofReal (C * chiReal L β * flowB L β ^ (n-1))) :
    Msp L β n j ≤ ENNReal.ofReal
      (C^4 * (flowLambda L β)⁻¹ * flowG L β ^ (-(2:ℤ)) * flowB L β ^ (n-1) * X L β n) := by
  obtain ⟨hL, hb, hc, hχ, _, hξ, hG, hl, _, _, hB, hr, col, _⟩ := s
  have hc0 := one_pos.trans_le hc
  have h := col (sw (corrLength L β) j) (by intro A b c z; simp [sw])
  refine (mass_mul L β (sp_bound hL hb hξ hr j)).trans
    ((mul_le_mul' (mul_le_mul' (pow_le_pow_left' h0 2) (ENNReal.ofReal_le_ofReal hd))
      (h.trans (mul_le_mul_right hm _))).trans_eq ?_)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), unit, zpow_neg]
  congr 1
  field_simp

private theorem marked (s : Facts L β n C θ) {k : ℕ} {f : P n → ℝ}
    (hv : Vm L β (2*k) ≤ ENNReal.ofReal C)
    (hp : Pm L β (2*(n-1)) 1 ≤ ENNReal.ofReal (C * chiReal L β * C))
    (h : ∀ A, ENNReal.ofReal (f A) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 * zetaReal L β) *
      row (Z (zetaReal L β) k) A) :
    mass L β (fun A => ENNReal.ofReal (f A)) ≤
      ENNReal.ofReal (big C * flowLambda L β ^ (-1-2*θ) * (X L β n * zetaReal L β)) := by
  obtain ⟨_, hb, hc, hχ, hζ, _, hG, hl, _, hk, _, _, col, _, hg⟩ := s
  have hc0 := one_pos.trans_le hc
  have hz := col (Z (zetaReal L β) k) (by
    intro A b c z; simp only [Z, Finset.card_image_of_injective A (add_left_injective z)])
  have he : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hvol := (vol hb hk hζ k (n-1)).trans (add_le_add hp (mul_le_mul' hv he.le))
  refine (mass_mul L β h).trans ((mul_le_mul_right (hz.trans (mul_le_mul_right hvol _)) _).trans ?_)
  rw [← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hu : 0 < X L β n := by unfold X cycleUnitU; positivity
  calc
    _ = C*(C^2+C) * ((flowLambda L β)⁻¹ * flowG L β ^ (-(2:ℤ))) * (X L β n * zetaReal L β) := by
      rw [unit, zpow_neg]; field_simp
    _ ≤ C*(C^2+C) * (4*flowLambda L β ^ (-1-2*θ)) * (X L β n * zetaReal L β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (high_scale hl hg) (by positivity)) (by positivity)
    _ ≤ _ := by rw [← mul_assoc _ (4:ℝ), mul_comm _ (4:ℝ)]; unfold big; gcongr; exact le_add_of_nonneg_left (by positivity)

private theorem absorb (s : Facts L β n C θ) {j : ℕ}
    (h : Msp L β n j ≤ ENNReal.ofReal
      (C^4 * (flowLambda L β)⁻¹ * flowG L β ^ (-(2:ℤ)) * flowB L β ^ (n-1) * X L β n)) :
    Msp L β n j ≤ ENNReal.ofReal (big C * flowLambda L β ^ (-1-2*θ) * X L β n) := by
  obtain ⟨_, _, hc, hχ, _, _, hG, hl, _, _, hB, _, _, hm, hg⟩ := s
  have hc0 := one_pos.trans_le hc
  have hu : 0 < X L β n := by unfold X cycleUnitU; positivity
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (C^4)]
  have ht := high_scale hl hg
  apply mul_le_mul_of_nonneg_right _ hu.le
  calc
    _ ≤ C^4 * (4*flowLambda L β ^ (-1-2*θ)) * C := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hm (by positivity) (by positivity)
    _ = 4*C*C^4 * flowLambda L β ^ (-1-2*θ) := by ring
    _ ≤ _ := by unfold big; gcongr; exact le_add_of_nonneg_right (by positivity)

private theorem crude (s : Facts L β n C θ) (hν : 0 < ν) {p : ℕ} (hp : 2 ≤ (p:ℝ)*(ν/2))
    (ht : θ ≤ 1/2) (i : Fin n)
    (hh : H L β n ≤ ENNReal.ofReal (C * flowLambda L β ^ (-(ν/2)) * X L β n))
    (hs : Msp L β n (p+1) ≤ ENNReal.ofReal (big C * flowLambda L β ^ (-1-2*θ) * X L β n))
    (hK : mass L β (fun A : P n => ENNReal.ofReal (Kmark L β p A)) ≤
      ENNReal.ofReal (big C * flowLambda L β ^ (-1-2*θ) * (X L β n * zetaReal L β)))
    (hA : mass L β (fun A => ENNReal.ofReal (Amark L β p i A)) ≤
      ENNReal.ofReal (big C * flowLambda L β ^ (-1-2*θ) * (X L β n * zetaReal L β))) :
    max (max |normalizedPathDeficit L β n| |normalizedSecondMomentPathDeficit L β n|)
      (max |spatialPathDeficitCoeff L β n| |normalizedMarkedPathDeficit L β n i|) ≤
        finalC C * flowLambda L β ^ (-ν) := by
  obtain ⟨_, hb, hc, hχ, hζ, hξ, hG, hl, hl1, _⟩ := s
  let l := flowLambda L β
  let R := l ^ (-(ν/2))
  let T := l ^ (-ν)
  let U := X L β n
  let ζ := zetaReal L β
  have hU : 0 < U := by unfold U X cycleUnitU; positivity
  have hR : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by linarith)
  have hR0 := one_pos.trans_le hR
  have hT : R*R = T := by unfold R T; rw [← Real.rpow_add hl]; congr 1; ring
  have hsmall : (R^p)⁻¹ * l ^ (-1-2*θ) ≤ T := by
    unfold R T
    rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_neg hl.le, ← Real.rpow_add hl]
    exact Real.rpow_le_rpow_of_exponent_ge hl hl1 (by nlinarith)
  have hC := one_pos.trans_le hc
  have hD : 0 < big C := by unfold big; positivity
  have hT0 : 0 < T := Real.rpow_pos_of_pos hl _
  have h1 : C*R ≤ finalC C*T := by
    have : R ≤ T := by rw [← hT]; exact le_mul_of_one_le_left hR0.le hR
    exact mul_le_mul (by unfold finalC; linarith) this hR0.le (by unfold finalC; positivity)
  have h2 : 2*R*(C*R) + (R^p)⁻¹*(big C*l ^ (-1-2*θ)) ≤ (2*C+big C)*T := by
    linarith only [mul_le_mul_of_nonneg_left hsmall hD.le, congrArg (fun x => 2*C*x) hT]
  have h3 : 2*(R*ζ)*(C*R*U) + (R^p)⁻¹*(big C*l ^ (-1-2*θ)*(U*ζ)) ≤
      finalC C*T*(U*ζ) := by
    have : 0 < ζ := hζ
    have h4 : 2*C+big C ≤ finalC C := by unfold finalC; linarith
    linarith only [mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right h4 hT0.le))
      (show 0 ≤ U*ζ by positivity)]
  have hV : 0 < big C * l^(-1-2*θ) := mul_pos hD (Real.rpow_pos_of_pos hl _)
  have hF : 0 < finalC C := by unfold finalC; positivity
  have hZ := mul_pos hU hζ
  have hk := mass_cap (f := fun A => D L β A 2) (by positivity) (mul_pos hV hZ).le
    (by positivity) (by positivity) hh hK (fun A => K_cap hb hζ A hR0 p)
  have ha := mass_cap (f := fun A => (A i).card * D L β A 1) (by positivity) (mul_pos hV hZ).le
    (by positivity) (by positivity) hh hA (fun A => A_cap hb hζ A i hR0 p)
  have hf := hh.trans_lt ENNReal.ofReal_lt_top
  have hu : 0 < X L β n := hU
  have hu2 : 0 < U := hU
  change 0 < cycleUnitU L β (n+1) at hU
  change 0 < cycleUnitU L β (n+1) * zetaReal L β at hZ
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [normalizedPathDeficit, pathDeficit, fourier hb hf, charFun_zero, Complex.ofReal_re,
      Measure.real, law_univ hb, abs_div, abs_of_pos hU, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (div_le_iff₀ hU).2 ((ENNReal.toReal_le_of_le_ofReal (by positivity) hh).trans
      (mul_le_mul_of_nonneg_right h1 hU.le))
  · rw [normalizedSecondMomentPathDeficit, abs_div, abs_of_pos hZ]
    exact (div_le_iff₀ hZ).2 (real_path_le _ (fun A => D0 hb A 2) (mul_pos (mul_pos hF hT0) hZ).le
      (hk.trans (ENNReal.ofReal_le_ofReal h3)))
  · rw [spatialPathDeficitCoeff, abs_div, abs_neg, ← corrLength_sq, abs_of_pos (mul_pos hU (sq_pos_of_pos hξ))]
    refine (div_le_iff₀ (mul_pos hU (sq_pos_of_pos hξ))).2
      ((lap_cap hb hξ (by positivity) (mul_pos hV hU).le hR p hh hs).trans ?_)
    have h4 := (add_le_add_left (show R*(C*R) ≤ 2*R*(C*R) by nlinarith [show 0 ≤ C*R^2 by positivity])
      ((R^p)⁻¹*(big C*l ^ (-1-2*θ)))).trans h2
    change 6 * (_ * (R*(C*R*U) + _*(big C*l ^ (-1-2*θ)*U))) ≤ finalC C*T*(U*_ )
    unfold finalC
    linarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ U*corrLength L β^2 by positivity)]
  · rw [normalizedMarkedPathDeficit, abs_div, abs_of_pos hZ]
    exact (div_le_iff₀ hZ).2 (real_path_le _ (fun A => mul_nonneg (Nat.cast_nonneg _) (D0 hb A 1))
      (mul_pos (mul_pos hF hT0) hZ).le (ha.trans (ENNReal.ofReal_le_ofReal h3)))

private def Goal (L : ℕ) (β : ℝ≥0) (n p j : ℕ) [NeZero n] (C ν θ : ℝ) :=
  Msp L β n j / ENNReal.ofReal (X L β n) ≤ ENNReal.ofReal
    (C * (flowLambda L β)⁻¹ * flowG L β ^ (-(2:ℤ)) * flowB L β ^ (n-1)) ∧
  mass L β (fun A : P n => ENNReal.ofReal (Kmark L β p A)) /
    ENNReal.ofReal (X L β n * zetaReal L β) ≤ ENNReal.ofReal (C * flowLambda L β ^ (-1-2*θ)) ∧
  ∀ i : Fin n, mass L β (fun A => ENNReal.ofReal (Amark L β p i A)) /
    ENNReal.ofReal (X L β n * zetaReal L β) ≤ ENNReal.ofReal (C * flowLambda L β ^ (-1-2*θ)) ∧
    max (max |normalizedPathDeficit L β n| |normalizedSecondMomentPathDeficit L β n|)
      (max |spatialPathDeficitCoeff L β n| |normalizedMarkedPathDeficit L β n i|) ≤ C * flowLambda L β ^ (-ν)

private theorem finish (s : Facts L β n C θ) (hν : 0 < ν) {p j r : ℕ} (hj : 1 ≤ j)
    (hp : 2 ≤ (r:ℝ)*(ν/2)) (ht : θ ≤ 1/2)
    (hd : (4:ℝ)^(2*(j+r+1)) ≤ C) (hB2 : flowB L β ^ (2*(n-1)) ≤ C)
    (hh : Rm L β (n-1) ≤ ENNReal.ofReal (C*flowLambda L β^(1-ν/2)))
    (hv : ∀ k ≤ 2*(p+r+1), Vm L β k ≤ ENNReal.ofReal C ∧
      (volumeMoment L β (k+1)).toReal ≤ C * (chiReal L β * zetaReal L β ^ k))
    (hm : ∀ m ≤ 2*(n-1), ∀ a, 1 ≤ a → a ≤ j+r+1 →
      Pm L β m a ≤ ENNReal.ofReal (C * chiReal L β * flowB L β ^ m)) :
    Goal L β n p j (finalC C) ν θ := by
  have h := ordinary s hh
  have hχ := s.hχ
  have hl := s.hl
  have hG := s.hG
  have hB := s.hB
  have hc := one_pos.trans_le s.hc
  have hU : 0 < X L β n := by unfold X cycleUnitU; positivity
  have hD : 0 < big C := by unfold big; positivity
  have hd' : big C ≤ finalC C := by unfold finalC; linarith
  have he : C^4 ≤ finalC C := by
    refine le_trans (le_mul_of_one_le_left (by positivity) (show 1 ≤ 4*C by linarith [s.hc])) ?_
    exact (le_add_of_nonneg_right (by positivity)).trans hd'
  have hsp (a) (ha : 1 ≤ a) (ha' : a ≤ j+r+1) := spatial s a
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.mul_le_mul_left 2 ha')).trans hd)
    (by simpa using hm 0 (by omega) a ha ha') (hm _ (by omega) a ha ha')
  have hpp := (hm (2*(n-1)) le_rfl 1 le_rfl (by omega)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB2 (by positivity)))
  have mk (a) (ha : a ≤ p+r) (i : Fin n) :=
    fun A => high s.hL s.hb s.hζ a A i s.hc (hv (a+1) (by omega)).2
  have hK (a) (ha : a ≤ p+r) := marked s (f := fun A => Kmark L β a A)
    (hv (2*0) (by omega)).1 hpp (fun A => (mk a ha 0 A).1)
  have hA (a) (ha : a ≤ p+r) (i : Fin n) := marked s (f := fun A => Amark L β a i A)
    (hv (2*(a+1)) (by omega)).1 hpp (fun A => (mk a ha i A).2)
  refine ⟨(norm_le hU (hsp j hj (by omega))).trans (ENNReal.ofReal_le_ofReal ?_),
    (norm_le (mul_pos hU s.hζ) (hK p (by omega))).trans (ENNReal.ofReal_le_ofReal ?_), fun i =>
    ⟨(norm_le (mul_pos hU s.hζ) (hA p (by omega) i)).trans (ENNReal.ofReal_le_ofReal ?_),
      crude s hν hp ht i h (absorb s (hsp (r+1) (by omega) (by omega)))
        (hK r (by omega)) (hA r (by omega) i)⟩⟩ <;> gcongr

theorem crude_bound (ν : ℝ) (hν : 0 < ν) (r p j : ℕ) (hj : 1 ≤ j)
    (hr : 2 ≤ (r : ℝ) * (ν / 2)) (θ : ℝ) (hθ : θ ≤ 1 / 2) (C : ℝ)
    (hd : (4 : ℝ) ^ (2 * (j + r + 1)) ≤ C)
    (hB2 : flowB L β ^ (2 * (n - 1)) ≤ C)
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hC : 1 ≤ C)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (hξ : 0 < corrLength L β)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    (hk : 0 < clockScale L β) (hB : 0 ≤ flowB L β)
    (hrange : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (col : Auxiliary568.Coll L β n) (hm : flowB L β ^ (n - 1) ≤ C)
    (hgr : flowLambda L β ^ θ / 2 ≤ flowG L β)
    (hh : Rm L β (n - 1) ≤ ENNReal.ofReal (C * flowLambda L β ^ (1 - ν / 2)))
    (hv : ∀ k ≤ 2 * (p + r + 1), Vm L β k ≤ ENNReal.ofReal C ∧
      (volumeMoment L β (k + 1)).toReal ≤ C * (chiReal L β * zetaReal L β ^ k))
    (hp : ∀ m ≤ 2 * (n - 1), ∀ a, 1 ≤ a → a ≤ j + r + 1 →
      Pm L β m a ≤ ENNReal.ofReal (C * chiReal L β * flowB L β ^ m)) :
    ∀ i : Fin n,
      max (max |normalizedPathDeficit L β n| |normalizedSecondMomentPathDeficit L β n|)
        (max |spatialPathDeficitCoeff L β n| |normalizedMarkedPathDeficit L β n i|) ≤
        crudeConstant C * flowLambda L β ^ (-ν) := by
  let s : Facts L β n C θ := ⟨hL, hb, hC, hχ, hζ, hξ, hG, hl, hl1, hk, hB,
    hrange, col, hm, hgr⟩
  have h := finish s hν hj hr hθ hd hB2 hh hv hp
  exact fun i => (h.2.2 i).2

end
end Z6.Auxiliary2696
