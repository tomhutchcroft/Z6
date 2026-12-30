module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.CycleLongStretchSmallPieceMassAux
import all Z6.Proofs.CycleLongStretchSmallPieceMass

/-!
# Long stretches in small cut pieces on a history window, all exponents

History version of cyc:small-genuine#long-short-interval: the pointwise form at scale `lam`,
small-piece threshold `lam ^ γ`, with the taper and the polynomial bounds for every power `P`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary374
namespace Auxiliary2744

/-- Long stretches in small cut pieces: pointwise form with taper, scale `lam`. -/
theorem long_all (r : ℕ) {γ M c₀ Cq Cz P : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hc : 0 < c₀) (hCq : 0 < Cq) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0) (lam : ℝ), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) →
      0 < lam → lam ≤ 1 → lam ≤ (16 * 1)⁻¹ →
      c₀ ≤ flowG L β → flowB L β ≤ M →
      (flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)))⁻¹ ≤
        1 * lam ^ (2 : ℝ) →
      (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        (∫⁻ ω, ∑' v : clusterOff U ω u,
            (if (∃ p : (TreeWitnesses.openGraph (closeAt U ω)).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds (closeAt U ω) u v ∧
                e₂ ∈ pivotalBonds (closeAt U ω) u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds (closeAt U ω) u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update (closeAt U ω) e₁ false) u ∧
                  ((cluster (Function.update (Function.update (closeAt U ω) e₁ false) e₂ false)
                    w).encard : ℝ≥0∞) ≤ ENNReal.ofReal R) then 1 else 0 : ℝ≥0∞)
              ∂percolationMeasure L β) / susceptibility L β ≤
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) * m /
              (8 * Real.sqrt R)))) *
            (susceptibility L β /
              ENNReal.ofReal ((entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) * m)) ^ 2) →
      rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A C * (((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^
                (((6 * (r - 2) + 6 : ℕ) : ℝ)) +
                (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^
                (((6 * (r - 2) + 6 : ℕ) : ℝ)))) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal Cq →
      rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A C * (mergeRate L A C /
                ENNReal.ofReal (flowG L β * chiReal L β)) ^ (((6 * (r - 2) + 6 : ℕ) : ℝ))) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal Cq →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) *
              ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                ENNReal.ofReal (interaction L (x.1 - u.1)) *
                  ∑' v : (B : Set (Fin 6 → ℤ)), (ENNReal.ofReal ((pivotalDist ω x v : ℝ) /
                    (flowG L β * chiReal L β /
                      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))))) ^
                      (((6 * (r - 2) + 6 : ℕ) : ℝ))) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal (Cq / flowG L β) →
      rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A C * (mergeRate L A C /
                ENNReal.ofReal (flowG L β * chiReal L β)) ^ (0 : ℝ)) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal Cz →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
          {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
          {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
        let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
          {c ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
            normalizedVolume L β (piece ω c x) < lam ^ γ ∧
              4 * m + 8 ≤ length ω u v (piece ω c x)}.ncard
        let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
          (count ω (y 0) (y 1) : ℝ≥0∞) *
            ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
          ENNReal.ofReal (lam * nχ ^ (r - 2))
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let taper := Real.exp (-(1 / 128 : ℝ) * aβ * m / Real.sqrt (lam ^ γ * zetaReal L β))
        taper ≤ Real.exp (-(1 / 256 : ℝ) * M⁻¹ * lam ^ (-3 * γ / 8)) ∧
        ∀ k : ℕ, k ≤ 1 →
          mass k ≤ ENNReal.ofReal (C * lam ^ (-(6 : ℝ)) * taper) ∧
          mass k ≤ ENNReal.ofReal (C * lam ^ P) := by
  by_cases hM : 0 < M
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro L β lam hL₁ hβ hβhalf hlam hlam₁ hlams hGc hBM
    exfalso
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
    have hG : 0 < flowG L β := hc.trans_le hGc
    have hζ : 0 < zetaReal L β :=
      zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
    have hB' : Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) ≤ M := by
      simpa only [flowB, flowV, Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le,
        div_div, mul_comm (chiReal L β)] using hBM
    have hpos : 0 < Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) := by positivity
    exact hM (hpos.trans_le hB')
  let c := c₀
  let Ca : ℝ := 1
  have hCa : 0 < Ca := one_pos
  let j := r - 2
  let q : ℕ := 6 * j + 6
  let s := 3 * γ / 8
  let bb := (1 / 256 : ℝ) * M⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hbb : 0 < bb := by dsimp [bb]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge ((P + 6) / s)
  have hPN : P + 6 ≤ s * (N : ℝ) := by simpa [mul_comm] using (div_le_iff₀ hs).mp hN
  let D := max Cq Cz
  let D₁ := 512 * Real.exp 1 * c⁻¹ ^ 3
  let D₂ := (3 + c⁻¹) * D
  let C₁ := (2 : ℝ) ^ (j + 1) * (D₁ + 1000 * D₂)
  let C₂ := C₁ * (1 + (N.factorial : ℝ) / bb ^ N)
  have hD : 0 < D := hCq.trans_le (le_max_left _ _)
  have hD₁ : 0 < D₁ := by dsimp [D₁, c]; positivity
  have hD₂ : 0 < D₂ := by dsimp [D₂, c]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₂, hC₂, ?_⟩
  intro L β lam hL₁ hβ hβhalf hlam hlam₁ hlams hGc hBM hinv
    h_row hpS1 hpS2 hpS3 hp0 contacts n m choices piece length count mass a taper
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hβr : 0 < (β : ℝ) := by linarith
  have ha : 0 < a := div_pos (entryJ_pos hL₁)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβr (entryJ_pos hL₁))))
  have hGℓ : c * lam ≤ flowG L β := by
    have : c * lam ≤ c := by
      simpa using mul_le_mul_of_nonneg_left hlam₁ hc.le
    exact this.trans hGc
  have hG := (mul_pos hc hlam).trans_le hGℓ
  have hn : 0 < n := div_pos (mul_pos hG hχ) ha
  have hζ : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hinv' : n⁻¹ ≤ Ca * lam ^ 2 := by
    rw [Real.rpow_two] at hinv
    exact hinv
  obtain ⟨hm, hfloor⟩ : 8 ≤ m ∧ n * lam ^ (γ / 8) / 2 ≤ (m : ℝ) :=
    floor_scale hn hlam hlam₁ hγ₁ hCa hlams hinv'
  have hm₂ : 2 ≤ m := by omega
  have hB' : Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) ≤ M := by
    simpa only [flowB, flowV, Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le,
      div_div, mul_comm (chiReal L β)] using hBM
  let R := lam ^ γ * zetaReal L β
  let X := a * (m : ℝ) / Real.sqrt R
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have htx : taper = Real.exp (-X / 128) := by dsimp only [taper, X, R]; congr 1; ring
  have htaper : taper ≤ Real.exp (-bb * lam ^ (-s)) := by
    have hh := taper_exponent hG hχ ha hζ hlam hM hB' hfloor
    rw [htx, Real.exp_le_exp, show -bb * lam ^ (-s) =
      -(((M⁻¹ / 2) * lam ^ (-3 * γ / 8)) / 128) by dsimp [bb, s]; ring_nf]
    simpa only [neg_div] using neg_le_neg
      (div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 128))
  refine ⟨by simpa only [bb, s, neg_mul, neg_div] using htaper, ?_⟩
  intro k hk
  let t := ENNReal.ofReal taper
  have htaperpos : 0 < taper := Real.exp_pos _
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr htaperpos).ne'
  have htT : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht₁ : t ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [htx, Real.exp_le_one_iff]; linarith)
  have hu : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam).mpr hlam₁
  have hGi : (ENNReal.ofReal (flowG L β))⁻¹ ≤ ENNReal.ofReal (c⁻¹ * lam⁻¹) := by
    rw [← ENNReal.ofReal_inv_of_pos hG, ← mul_inv]
    exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ hG (mul_pos hc hlam)).2 hGℓ)
  have hMbound : mass k ≤ ENNReal.ofReal (C₁ * lam⁻¹ ^ 6 * taper) := by
    let f : Test := fun ω A B u v => (count ω u v : ℝ≥0∞) *
      ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β B) ^ k)
    have heq : mass k = two L β (density L β j m k (lam ^ γ) n) / ENNReal.ofReal lam := by
      change two L β f / ENNReal.ofReal (lam * n ^ j) =
        two L β (fun ω A B u v => f ω A B u v / ENNReal.ofReal (n ^ j)) / ENNReal.ofReal lam
      rw [two_div L β f _ (ENNReal.ofReal_pos.mpr (pow_pos hn _)).ne']
      simp only [div_eq_mul_inv, ENNReal.ofReal_mul (show 0 ≤ lam from hlam.le)]
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (show 0 < lam from hlam)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      ac_rfl
    rw [heq]
    by_cases hR : 2 ≤ R
    · have h0 : one L β (fun _ _ _ _ _ => 1) ≤ ENNReal.ofReal Cz := by
        rw [one_pair]
        simpa only [ENNReal.rpow_zero] using hp0
      have hY : one L β (fun _ A B _ _ => rate L β A B ^ q) ≤ ENNReal.ofReal Cq := by
        rw [one_pair]
        simpa only [rate, ENNReal.rpow_natCast] using hpS2
      have hZ : one L β (fun _ A B _ _ => vol L β A ^ q + vol L β B ^ q) ≤ ENNReal.ofReal Cq := by
        rw [one_pair]
        simpa only [vol, ENNReal.rpow_natCast] using hpS1
      have hdist : one L β (fun ω _ _ u w => dist n ω u w ^ q) ≤
          ENNReal.ofReal Cq / ENNReal.ofReal (flowG L β) := by
        simpa only [one, dist, ENNReal.rpow_natCast, ENNReal.ofReal_div_of_pos hG] using hpS3
      have hCqD := ENNReal.ofReal_le_ofReal (show Cq ≤ D from le_max_left _ _)
      have hpoly := one_poly hβ q n (ENNReal.ofReal D)
        (h0.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) (hY.trans hCqD)
        (hZ.trans hCqD) (hdist.trans (ENNReal.div_le_div_right hCqD _))
      have hp : _ ≤ ENNReal.ofReal (D₂ * lam⁻¹ ^ 5) := calc
        _ ≤ 3 * ENNReal.ofReal D + ENNReal.ofReal D * ENNReal.ofReal (c⁻¹ * lam⁻¹) := by
          refine hpoly.trans (add_le_add le_rfl ?_)
          rw [div_eq_mul_inv]
          exact mul_le_mul_right hGi _
        _ = ENNReal.ofReal ((3 + c⁻¹ * lam⁻¹) * D) := by
          rw [← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
            ← ENNReal.ofReal_add (by positivity) (by dsimp [c]; positivity)]
          congr 1
          ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have h₁ : 1 ≤ lam⁻¹ ^ 5 := one_le_pow₀ hu
          have h₅ : lam⁻¹ ≤ lam⁻¹ ^ 5 := by
            simpa only [pow_one] using pow_le_pow_right₀ hu (show (1 : ℕ) ≤ 5 by norm_num)
          have hsum : 3 + c⁻¹ * lam⁻¹ ≤ (3 + c⁻¹) * lam⁻¹ ^ 5 := by
            rw [add_mul]
            exact add_le_add (by simpa only [mul_one] using
              mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (3 : ℝ)))
              (mul_le_mul_of_nonneg_left h₅ (inv_nonneg.mpr hc.le))
          simpa only [D₂, mul_right_comm _ D] using mul_le_mul_of_nonneg_right hsum hD.le)
      have hχ' : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
        rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
      have hratio := row_prefactor ha hG hχ hc hlam hlam₁ hγ₁ hGℓ hm hfloor
      have hE := one_event_le hL₁ hβ hG m R
        (ENNReal.ofReal (128 * Real.exp 1) * t ^ 8 *
          (ENNReal.ofReal (2 * c⁻¹ * lam⁻¹ ^ 2)) ^ 2) (fun U u => by
        have hrow := h_row U u m R hm hR
        refine hrow.trans ?_
        rw [hχ', ← ENNReal.ofReal_div_of_pos (show 0 < a * (m : ℝ) by
          exact mul_pos ha (by exact_mod_cast (show 0 < m by omega)))]
        refine mul_le_mul' ?_ (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hratio) 2)
        rw [← ENNReal.ofReal_pow htaperpos.le, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [htx, ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [show -((β : ℝ) * a * (m : ℝ) / (8 * Real.sqrt R)) = -(β : ℝ) * X / 8 by
          dsimp [X]; ring]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hβhalf) hX])
      have he : t⁻¹ ^ 3 * one L β (fun ω _ _ u w => eventWeight m R ω u w) ≤
          ENNReal.ofReal (D₁ * lam⁻¹ ^ 5) * t := by
        have h8 : t⁻¹ ^ 3 * t ^ 8 = t ^ 5 := by
          rw [show t⁻¹ ^ 3 * t ^ 8 = (t * t⁻¹) ^ 3 * t ^ 5 by ring,
            ENNReal.mul_inv_cancel ht htT, one_pow, one_mul]
        refine (mul_le_mul_right (hE.trans (mul_le_mul_left hGi _)) _).trans ?_
        rw [show t⁻¹ ^ 3 * (ENNReal.ofReal (c⁻¹ * lam⁻¹) *
            (ENNReal.ofReal (128 * Real.exp 1) * t ^ 8 * ENNReal.ofReal (2 * c⁻¹ * lam⁻¹ ^ 2) ^ 2)) =
            (ENNReal.ofReal (c⁻¹ * lam⁻¹) * ENNReal.ofReal (128 * Real.exp 1) *
              ENNReal.ofReal (2 * c⁻¹ * lam⁻¹ ^ 2) ^ 2) * (t⁻¹ ^ 3 * t ^ 8) by ring,
          h8, ← ENNReal.ofReal_pow (by dsimp [c]; positivity),
          ← ENNReal.ofReal_mul (by dsimp [c]; positivity),
          ← ENNReal.ofReal_mul (by dsimp [c]; positivity), show c⁻¹ * lam⁻¹ * (128 * Real.exp 1) *
            (2 * c⁻¹ * lam⁻¹ ^ 2) ^ 2 = D₁ * lam⁻¹ ^ 5 by dsimp [D₁]; ring]
        exact mul_le_mul_right (by simpa using
          (pow_le_pow_right_of_le_one' ht₁ (show (1 : ℕ) ≤ 5 by norm_num))) _
      have htwo := density_mass (j := j) (ℓ := lam ^ γ) hn hm₂ hk hζ hβ hG hχ ht htT q
        (by dsimp [q]; omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
      refine (ENNReal.div_le_div_right (htwo.trans (mul_le_mul_right
        (add_le_add he (mul_le_mul_right hp _)) _)) _).trans_eq ?_
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (show 0 < lam from hlam)]
      simp (disch := positivity) only [C₁, t, ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
      ring
    · rw [zero_mass hm₂ hζ hβ hR, ENNReal.zero_div]
      exact zero_le
  have hC₁₂ : C₁ ≤ C₂ := by
    have h : (1 : ℝ) ≤ 1 + (N.factorial : ℝ) / bb ^ N := le_add_of_nonneg_right (by positivity)
    simpa only [C₂, mul_one] using mul_le_mul_of_nonneg_left h hC₁.le
  constructor
  · refine hMbound.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_neg hlam.le, Real.rpow_ofNat, ← inv_pow]
    gcongr
  · refine hMbound.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C₁ * (lam⁻¹ ^ 6 * Real.exp (-bb * lam ^ (-s))) := by rw [mul_assoc]; gcongr
      _ ≤ C₁ * ((N.factorial : ℝ) / bb ^ N * lam ^ P) :=
          mul_le_mul_of_nonneg_left (exp_power_bound hlam hlam₁ hbb hPN) hC₁.le
      _ ≤ _ := by rw [← mul_assoc]; dsimp [C₂]; gcongr; linarith

end Auxiliary2744
end Z6

end
