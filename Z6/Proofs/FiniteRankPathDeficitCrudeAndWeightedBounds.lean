module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.FiniteRankPathDeficitCrudeAndWeightedBoundsAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.ClockExteriorDisplacementCapAndTail
import Z6.Foundations.TwoPoint

/-! # Finite-rank deficit bounds on stopped histories -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
open Auxiliary568

namespace Auxiliary568
noncomputable section
variable {L n : ℕ} {β : ℝ≥0} {C ν θ : ℝ} [NeZero n]
private def big (C : ℝ) := 4*C*C^4 + 4*(C*(C^2+C))
private def finalC (C : ℝ) := 6*(2*C + big C)
private def X (L : ℕ) (β : ℝ≥0) (n : ℕ) := cycleUnitU L β (n+1)
private def Msp (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (j : ℕ) :=
  mass L β (sp L β (fun x => ENNReal.ofReal (W (corrLength L β) j x)) : P n → _)
private def Rm (L : ℕ) (β : ℝ≥0) (m : ℕ) :=
  rInt L β m (Auxiliary533.psiE L β) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
private def Pm (L : ℕ) (β : ℝ≥0) (m j : ℕ) :=
  rInt L β m (sw (corrLength L β) j)
private def Vm (L : ℕ) (β : ℝ≥0) (k : ℕ) :=
  volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k)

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

private theorem growth {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (hist : EntryHistory L δ M c₀ K K' T)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L β)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    (hc : c₀⁻¹ * entryJ L ≤ 1) (hc0 : 0 < c₀)
    (h : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → flowTime L b = entryS0 L →
      flowG L b * (flowLambda L β / flowLambda L b) ^ ((3+δ)/(21/2-δ)) ≤ flowG L β) :
    flowLambda L β ^ (2/7 + 8*δ) / 2 ≤ flowG L β := by
  obtain ⟨b, hb1, hbb, ht⟩ := Auxiliary269.exists_entry_time hL hb hs
  let x : ℝ≥0 := ⟨b, by linarith⟩
  have hx : (x : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (show x ≤ β from hbb)).trans_lt hb
  obtain ⟨hg, h0, h1, _⟩ := hist.2 x hx (by change _ ≤ flowTime L b; rw [ht]; linarith [Auxiliary269.one_le_entryS0 hL]) ht.le
  have hδ := hist.1.1
  have hδ' := hist.1.2.1
  have he : (3+δ)/(21/2-δ) ≤ 2/7+8*δ := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  rw [div_eq_inv_mul, ← one_div]
  refine (mul_le_mul hg ((Real.rpow_le_rpow_of_exponent_ge hl hl1 he).trans
    (Real.rpow_le_rpow hl.le (le_div_iff₀ ((mul_pos hc0 (entryJ_pos hL)).trans_le h0) |>.2
      (mul_le_of_le_one_right hl.le (h1.trans hc))) (div_nonneg (by linarith) (by linarith)))) (by positivity)
        (by linarith)).trans (h x hx ht)

private def Stops (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (L : ℕ) (β : ℝ≥0) :=
  ∃ T, EntryHistory L δ M c₀ K K' T ∧ (β : ℝ≥0∞) < criticalIntensity L ∧
    entryS0 L ≤ flowTime L β ∧ flowTime L β ≤ T

private theorem core (N : ℕ) (ν : ℝ) (hν : 0 < ν) (p j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hrm : ∀ m : ℕ, ∀ᶠ t : ℝ × ℕ in atTop, ∀ β, Stops δ M c₀ K K' t.2 β →
      Rm t.2 β m ≤ ENNReal.ofReal (t.1*flowLambda t.2 β^(1-ν/2)))
    (hpm : ∀ m a : ℕ, 1 ≤ a → ∀ᶠ t : ℝ × ℕ in atTop, ∀ β, Stops δ M c₀ K K' t.2 β →
      0 < clockScale t.2 β →
      Pm t.2 β m a ≤ ENNReal.ofReal (t.1 * chiReal t.2 β * flowB t.2 β ^ m))
    (hvm : ∀ k : ℕ, ∀ᶠ t : ℝ × ℕ in atTop, ∀ β, Stops δ M c₀ K K' t.2 β →
      Vm t.2 β k ≤ ENNReal.ofReal t.1 ∧ (volumeMoment t.2 β (k+1)).toReal ≤
        t.1 * (chiReal t.2 β * zetaReal t.2 β ^ k))
    (hcol : ∀ L, 1 ≤ L → ∀ β : ℝ≥0, 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
      ∀ n : ℕ, ∀ [NeZero n], 0 < clockScale L β → Coll L β n) :
    ∃ C > (0:ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ β, Stops δ M c₀ K K' L β →
      ∀ (n : ℕ) [NeZero n], n ≤ N+2 → Goal L β n p j C ν (2/7+8*δ) := by
  obtain ⟨r, hr⟩ := exists_nat_ge (2 / (ν/2))
  have hr' := (div_le_iff₀ (by positivity : 0 < ν/2)).mp hr
  obtain ⟨_, _, Lg, hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Lj, hJ⟩ := Auxiliary269.exists_entryJ_small hc₀
    (show (0:ℝ) < min 1 (continuumC4/216) by unfold continuumC4; positivity)
  have ep := (eventually_all_finite (finite_Iic (2*(N+2)))).2 fun m _ =>
    (eventually_all_finite (finite_Icc 1 (j+r+1))).2 fun a ha => hpm m a ha.1
  have er := (eventually_all_finite (finite_Iic (N+2))).2 fun m _ => hrm m
  have ev := (eventually_all_finite (finite_Iic (2*(p+r+1)))).2 fun k _ => hvm k
  let D := max 1 (max ((4:ℝ)^(2*(j+r+1))) ((max M 1)^(2*(N+2))))
  obtain ⟨⟨C,L₀⟩, he⟩ := eventually_atTop.1
    ((eventually_ge_atTop (D, max 1 (max Lg Lj))).and (ep.and (er.and ev)))
  have hd := (he (C,L₀) le_rfl).1.1
  have hc : 1 ≤ C := (le_max_left _ _).trans hd
  refine ⟨finalC C, by unfold finalC big; positivity, L₀, ?_⟩
  intro L hL β hs n _ hn
  obtain ⟨hlo, hp, hrem, hv⟩ := he (C,L) ⟨le_rfl,hL⟩
  have hlower : max 1 (max Lg Lj) ≤ L := hlo.2
  have hL1 : 1 ≤ L := by omega
  obtain ⟨T,hist,hb,hs₀,hT⟩ := hs
  have hstop : Stops δ M c₀ K K' L β := ⟨T,hist,hb,hs₀,hT⟩
  obtain ⟨h12,hll⟩ := Auxiliary269.lambda_le_of_stopped hL1 hist hb hs₀ hT
  obtain ⟨hχ,hl,hξ,_⟩ := Auxiliary269.stopped_facts hL1 hb h12
  obtain ⟨h1,h2⟩ := le_min_iff.mp (hJ L (by omega) hL1)
  have hb0 : 0 < β := by exact_mod_cast (show (0:ℝ) < β by linarith)
  have hG := Auxiliary282.flowG_pos_stopped hL1 hist hb hs₀ hT
  have hk : 0 < clockScale L β := div_pos (mul_pos hG hχ) (Auxiliary631.switchingFactor_pos hL1 hb0)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β:ℝ)) (by simpa using hb))
  have hB : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG.le
  have hm := (hist.1.2.2.2 β β.coe_nonneg (by simpa using hb)
    ((half_le_self (sq_nonneg (entryR L))).trans hs₀) hT).2.2.2.2
  have hpow (k : ℕ) (hk : k ≤ 2*(N+2)) : flowB L β ^ k ≤ C :=
    (pow_le_pow_left₀ hB (hm.trans (le_max_left M 1)) k).trans
      ((pow_le_pow_right₀ (le_max_right M 1) hk).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  have hgr := growth hL1 hist hb hs₀ hl (hll.trans h1) h1 hc₀
    (fun b hsub ht => (hg L (by omega) T hist b hsub ht β hb hs₀ hT).2.1)
  have s : Facts L β n C (2/7+8*δ) := ⟨hL1,hb,hc,hχ,hζ,hξ,hG,hl,hll.trans h1,hk,hB,
    range_bound hc₀ hL1 hb h12 hs₀ hll h2, hcol L hL1 β hb0 hb n hk, hpow _ (by omega), hgr⟩
  exact finish s hν hj hr' (by linarith) ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
    (hpow _ (by omega)) (hrem _ (show n-1 ≤ N+2 by omega) β hstop)
    (fun k hk => hv k hk β hstop)
    (fun m h a ha ha' => hp m (show m ≤ 2*(N+2) by omega) a ⟨ha,ha'⟩ β hstop hk)

end
end Auxiliary568

/-- The second exterior mark is raised from order two to order p+2, and the marked path factor is
|A_i| Z_i^p. The spatial test is w_j. -/
theorem finite_rank_path_deficit_crude_and_weighted_bounds_of_inputs
    (h_normalized_removal_pivotal_moments : ∀ (q ν₀ : ℝ) (hq : 0 ≤ q) (hν : 0 < ν₀)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let ν (j : ℕ)
              (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
                (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
              (C.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' A : clustersOff C ω,
                  ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                    (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                      ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
                ∂percolationMeasure L β) C) /
              ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let normalizer := ENNReal.ofReal (G ^ 2 * χ ^ 3)
          let H (q : ℝ) :=
            (∫⁻ ω, finLift (fun A : Finset (Fin 6 → ℤ) =>
              ∑ c ∈ A, ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / nχ) ^ q *
                ∑' (i : {i : Fin 6 → ℤ // i ∉ A}) (j : {j : Fin 6 → ℤ // j ∉ A}),
                  ENNReal.ofReal (interaction L i * interaction L ((j : Fin 6 → ℤ) - c) *
                    offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) / normalizer
          let C (q : ℝ) :=
            ν 1 (fun ω _ u _ => ENNReal.ofReal ((pivotalDist ω (u 0) (u 1) : ℝ) / nχ) ^ q)
          let bound := ENNReal.ofReal (C₁ * flowLambda L β ^ (1 - ν₀))
          H 0 = ENNReal.ofReal (lossQ L β) / normalizer ∧ C 0 = lossP L β / normalizer ∧
            H q ≤ bound ∧ C q ≤ bound ∧ 2 * H q + C q ≤ bound)
    (h_path_switching_collapse_identity : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ₀ : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (_inst : NeZero n),
      let Site := Fin 6 → ℤ
      let shift (x : Site) (e : Bond) : Bond :=
        ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
      let exteriorTest {E : Type} [MeasurableSpace E]
          (ψ : Finset Site → Site → Site → (Bond → Bool) → E) :=
        (∀ F b c, Measurable (ψ F b c)) ∧
        (∀ F b c (ω : Bond → Bool) x,
          ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) (ω ∘ shift (-x)) = ψ F b c ω)
      let left (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
          (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
        rootBracket L β (fun ω K =>
          ∑' A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
            let F := pathUnion A.val
            pathWeight L A.val * mark A.val *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω))
      let right (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
          (mark : Finset Site → ℝ≥0∞) :=
        rootBracket L β (fun ω K =>
          finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
            ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * mark F * ψ F b c (closeAt F ω)) K)
      let switch := switchingFactor L β
      (∀ ψ, exteriorTest ψ →
        left ψ (fun _ => 1) = ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun _ => 1) ∧
        ∀ i : Fin n, left ψ (fun A => (A i).card) ≤
          ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun F => F.card)) ∧
      ∀ ψ : Finset Site → Site → Site → (Bond → Bool) → ℂ, exteriorTest ψ →
        let absTest := fun F b c ω => ‖ψ F b c ω‖ₑ
        right absTest (fun _ => 1) < ⊤ →
        let lhs := fun (ω : Bond → Bool) (K : Set Site) =>
          ∑' A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
            let F := pathUnion A.val
            (pathWeight L A.val).toReal *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω)
        let rhs := fun (ω : Bond → Bool) (K : Set Site) =>
          finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
            ((pivotalDist ω b c).choose (n - 1) : ℂ) * ψ F b c (closeAt F ω)) K
        left absTest (fun _ => 1) < ⊤ ∧
        Integrable (fun ω => lhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        Integrable (fun ω => rhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs)
    (h_stopped_normalized_volume_moments : ∀
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        ∀ k : ℕ, 1 ≤ k → k ≤ n →
          volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
          volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
            ENNReal.ofReal (z βt k))
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
              C * corrLength L βt ^ (2 * n) ∧
            volumeBiased L βt (finLift fun A => ENNReal.ofReal
                ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                  ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
            ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
            ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
              |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_path_and_attachment_spatial_moment_bounds : ∀
    (n : ℕ) (_inst : NeZero n) (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let Shape := Finset Site
          let Tuple := Fin n → Shape
          let Test := Site → ℂ
          let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
          let one : LabelWeight := fun _ _ _ _ => 1
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let U := fun A : Tuple => pathUnion A
          let path := fun (w : LabelWeight)
              (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
            rootBracketComplex L β fun η => finLift fun F =>
              ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
                ((pathWeight L A.val).toReal : ℂ) *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                  (w η A.val b c : ℂ) *
                  ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                    (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
          let D := fun (f : Test) (U : Shape) (u v : Site) =>
            ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
          let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
          let X := fun (w : LabelWeight) (f : Test) =>
            path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
          let Y := fun (w : LabelWeight) (f : Test) =>
            path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
              (fun z => f (-z)) ∂percolationMeasure L β
          let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
          let B := flowB L β

          (H one weight).re ≤ C * χ ^ (n + 2) * G ^ (n - 1) * B ^ (n - 1) ∧
          (X one weight + Y one weight).re ≤ C * χ ^ (n + 3) * G ^ (n - 1) * B ^ (n - 1) ∧
          (n = 1 →
            (labelledAttachmentX L β weight (fun _ => 1) +
              labelledAttachmentY L β weight (fun _ => 1)).re ≤ C * χ ^ 4) ∧
          let integrand := fun η : Bond → Bool => ∑' c : cluster η (0 : Site),
            ((pivotalDist η (0 : Site) c : ℝ) / clockScale L β) ^ (n - 1) * (weight c).re
          Integrable integrand (percolationMeasure L β) ∧
          (G * χ) ^ (n - 1) * (∫ η, integrand η ∂percolationMeasure L β) ≤
            C * χ * (G * χ) ^ (n - 1) * B ^ (n - 1))
    (h_exterior_deficits_nonneg_and_domain_order : ∀
    (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U U' : Finset (Fin 6 → ℤ)) (_hUU' : U ⊆ U'),
      let μ := percolationMeasure L β
      (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
        let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
          ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
        offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
        0 ≤ offDeficit L β U' p q u v ∧
        offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
        offDeficit L β U p q u v ≤ common.toReal) ∧
      ∀ u z v y : Fin 6 → ℤ,
        0 ≤ vertexDeficit L β U' u z v y ∧
        vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
        vertexDeficit L β U u z v y ≤
          (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
            y ∈ clusterOff U ω u}).toReal)
    (h_uniform_pivotal_tail_bounds :
      (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
                (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let z := volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
        (∫⁻ ω, ∑' v : clusterOff U ω u,
            ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
              ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
            (1 + z) ^ (1 / 2 : ℝ)) ∧
      (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
          let σ := closeAt U ω
          ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds σ u v |
                p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                  p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal R
        (∫⁻ ω, ∑' v : clusterOff U ω u,
            (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2))
    (N : ℕ) (ν : ℝ) (hν : 0 < ν) (p j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (n : ℕ) [NeZero n], n ≤ N + 2 →
          let lam := flowLambda L β
          let G := flowG L β
          let ζ := zetaReal L β
          let U := cycleUnitU L β (n + 1)
          let W := fun z : Fin 6 → ℤ => (1 + ‖latticeEuclid z‖ / corrLength L β) ^ (2 * j)
          let positive := fun f : (Fin n → Finset (Fin 6 → ℤ)) → ℝ≥0∞ =>
            rootBracket L β fun ω => finLift fun S =>
              ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
                  (fun i => (A i : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω S},
                pathWeight L A.val * f A.val
          let Hsp := positive fun A =>
            ∑' x, ∑' y, ∑' z, ∑' w, ENNReal.ofReal
              (attachWeight L (A 0) x * attachWeight L (A (Fin.rev 0)) y *
                W (w - z) * vertexDeficit L β (pathUnion A) x z y w)
          let Kp := positive fun A =>
            ENNReal.ofReal (pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A)
              1 (⟨p + 2, by omega⟩ : ℕ+) / ζ ^ p)
          let θ := 2 / 7 + 8 * δ
          Hsp / ENNReal.ofReal U ≤
            ENNReal.ofReal (C * lam⁻¹ * G ^ (-(2 : ℤ)) * flowB L β ^ (n - 1)) ∧
          Kp / ENNReal.ofReal (U * ζ) ≤ ENNReal.ofReal (C * lam ^ (-1 - 2 * θ)) ∧
          ∀ i : Fin n,
            let Ap := positive fun A =>
              ENNReal.ofReal ((A i).card * normalizedVolume L β (A i) ^ p *
                pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 1)
            Ap / ENNReal.ofReal (U * ζ) ≤ ENNReal.ofReal (C * lam ^ (-1 - 2 * θ)) ∧
            max (max |normalizedPathDeficit L β n| |normalizedSecondMomentPathDeficit L β n|)
              (max |spatialPathDeficitCoeff L β n| |normalizedMarkedPathDeficit L β n i|) ≤
              C * lam ^ (-ν) := by
  -- The last (pivotal) estimate of the path input also supplies the spatial
  
  have _ := h_uniform_spatial_moments
  have _ := h_exterior_deficits_nonneg_and_domain_order
  have _ := h_uniform_pivotal_tail_bounds
  clear h_uniform_spatial_moments h_exterior_deficits_nonneg_and_domain_order h_uniform_pivotal_tail_bounds
  suffices h : ∃ C > (0:ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ β, Stops δ M c₀ K K' L β →
      ∀ (n : ℕ) [NeZero n], n ≤ N+2 → Goal L β n p j C ν (2/7+8*δ) by
    obtain ⟨C,hC,L₀,h⟩ := h
    refine ⟨C,hC,L₀,?_⟩
    intro L hL T hist β hb hs hT n _ hn
    have he := h L hL β ⟨T,hist,hb,hs,hT⟩ n hn
    intro lam G ζ U weight positive Hsp Kp θ
    have hsp : Hsp = Msp L β n j := by
      have hpe (f : P n → ℝ≥0∞) : positive f = mass L β f := positive_eq L β f
      exact (hpe (fun A => ∑' x, ∑' y, ∑' z, ∑' w, ENNReal.ofReal
        (aw L A x y * weight (w-z) * vertexDeficit L β (pathUnion A) x z y w))).trans
          (congrArg (mass L β) (funext (sp_eq (n := n) L β j)))
    have hk : Kp = mass L β (fun A : P n => ENNReal.ofReal (Kmark L β p A)) :=
      positive_eq L β (fun A : P n => ENNReal.ofReal (Kmark L β p A))
    rw [hsp,hk]
    refine ⟨he.1, he.2.1, fun i => ?_⟩
    intro Ap
    rw [show Ap = mass L β (fun A => ENNReal.ofReal (Amark L β p i A)) from
      positive_eq L β (fun A => ENNReal.ofReal (Amark L β p i A))]
    exact he.2.2 i
  apply Auxiliary568.core N ν hν p j hj δ M c₀ K K' hδ hc₀ hc₀₁
  · intro m
    obtain ⟨C,L₀,h⟩ := h_normalized_removal_pivotal_moments m (ν/2) (by positivity) (by positivity)
      δ M c₀ K K' hδ hc₀ hc₀₁
    filter_upwards [eventually_ge_atTop (C, max 1 L₀)] with t ht
    rcases t with ⟨D,L⟩
    have hL : max 1 L₀ ≤ L := ht.2
    have hd : C ≤ D := ht.1
    rintro β ⟨T,hist,hb,hs,hT⟩
    have h1 : 1 ≤ L := by omega
    have h12 := (Auxiliary269.lambda_le_of_stopped h1 hist hb hs hT).1
    have hl := (Auxiliary269.stopped_facts h1 hb h12).2.1
    have hk : 0 < clockScale L β := div_pos
      (mul_pos (Auxiliary282.flowG_pos_stopped h1 hist hb hs hT) (chiReal_pos (by simpa using hb)))
      (Auxiliary631.switchingFactor_pos h1 (by exact_mod_cast (show (0:ℝ) < β by linarith)))
    have hr := (h L (by omega) T hist β hb hs hT).2.2.1
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd
      (Real.rpow_nonneg hl.le (1-ν/2))))
    simp only [Rm, rInt, Auxiliary533.psiE, sub_zero, ENNReal.ofReal_pow
      ((show ∀ a : ℕ, 0 ≤ (a:ℝ) / clockScale L β from fun a => by positivity) _) _]
    simp only [ENNReal.rpow_natCast] at hr
    exact hr
  · intro m a ha
    obtain ⟨C,_,L₀,h⟩ := h_path_and_attachment_spatial_moment_bounds
      (m+1) inferInstance a ha δ c₀ K K' hδ hc₀ hc₀₁ M
    filter_upwards [eventually_ge_atTop (C, max 1 L₀)] with t ht
    rcases t with ⟨D,L⟩
    have hL : max 1 L₀ ≤ L := ht.2
    have hd : C ≤ D := ht.1
    rintro β ⟨T,hist,hb,hs,hT⟩ hk
    have hG := Auxiliary282.flowG_pos_stopped (by omega) hist hb hs hT
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
    have hB : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) hG.le
    obtain ⟨hi,hr⟩ := (h L (by omega) T hist β hb hs hT).2.2.2
    change rInt L β m (sw (corrLength L β) a) ≤ ENNReal.ofReal (D * chiReal L β * flowB L β ^ m)
    rw [rInt_piv hb hk m a hi]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (show C * chiReal L β * flowB L β ^ m ≤ _ by gcongr))
    apply le_of_mul_le_mul_left _ (pow_pos (mul_pos hG hχ) m)
    exact hr.trans_eq (by simp only [Nat.add_sub_cancel]; ring)
  · intro k
    obtain ⟨C,_,L₀,h⟩ := h_stopped_normalized_volume_moments (k+1) δ M c₀ K K' hc₀ hc₀₁
    filter_upwards [eventually_ge_atTop (C,L₀)] with t ht
    rcases t with ⟨D,L⟩
    rintro β ⟨T,hist,hb,hs,hT⟩
    obtain ⟨_,hz,he⟩ := h L ht.2 T hist β hb hs hT (k+1) (by omega) le_rfl
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
    have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β:ℝ)) (by simpa using hb))
    simp only [Nat.add_sub_cancel] at hz he
    exact ⟨he.le.trans (ENNReal.ofReal_le_ofReal (hz.trans ht.1)), (div_le_iff₀ (by positivity)).mp (hz.trans ht.1)⟩
  · intro L hL β hb0 hb n _ hk
    apply collapse hb (Auxiliary631.switchingFactor_pos hL hb0) hk
    intro f hf
    have hs := ((h_path_switching_collapse_identity L hL β hb0 hb n inferInstance).1
      (fun A b c _ => f A b c) ⟨fun _ _ _ => measurable_const, by
        intro A b c ω x
        have he : A.map (Equiv.addLeft x).toEmbedding = A.image (· + x) := by ext; simp [add_comm]
        rw [he, add_comm x b, add_comm x c]
        exact hf A b c x⟩).1
    rw [← mass_eq]
    simpa only [mul_one, row] using hs

end Z6
end
