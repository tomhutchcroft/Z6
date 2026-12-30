module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint.Translation

/-! # Domain-change errors on the pivotal tail -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary1300

namespace Auxiliary1300
open Auxiliary270 (Site)
open Auxiliary541 (test Ω)
variable {L : ℕ} {β : ℝ≥0}

-- The first volume degree is used for the second moment after deletion.
-- An extra degree on the collapsed cluster covers the additional path mark.
private noncomputable def poly (L : ℕ) (β : ℝ≥0) (s j : ℕ) :=
  Auxiliary530.gfull L β 1 0 (s+j+1) (s+j)

private noncomputable def raw (L : ℕ) (β : ℝ≥0) (s j : ℕ) :=
  rootBracket L β (fun ω A => ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
    contact L A F (fun b c => mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β) *
      poly L β s j ω A F b c))

private noncomputable def scale (L : ℕ) (β : ℝ≥0) (α : ℝ) (s j : ℕ) :=
  (flowG L β * chiReal L β) ^ j * flowLambda L β ^ ((s : ℝ) * α)

-- Multiply by the s-th power of the pivotal distance in clock units on the tail.
private theorem scalar {l α z a d B N : ℝ} (hl : 0 < l) (hz : 0 < z) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hB : 0 < B) (hN : 0 < N) (s j : ℕ) (h : l ^ (-α) * N < d) :
    let q := d / (N * Real.sqrt z)
    (1 + a) * ((1 + z) * ((B / N) ^ j * d ^ j)) ≤
      (B ^ j * l ^ ((s : ℝ) * α)) *
        ((1 + a) * (1 + z)^(s+j+1) * (1 + q)^(s+j)) := by
  intro q
  let r := d / N
  have hr : 0 ≤ r := div_nonneg hd hN.le
  have ht : l ^ (-α) < r := (lt_div_iff₀ hN).mpr h
  have hs := (Auxiliary541.ratios hl hz.le hr s (α := α)).2
  simp only [ht, ite_true] at hs
  have hq : 0 ≤ q := by unfold q; positivity
  have hu : r ≤ (1 + z) * (1 + q) := by
    have he : r = Real.sqrt z * q := by
      have := Real.sqrt_pos.2 hz
      unfold r q; field_simp
    rw [he]
    have h1 : Real.sqrt z ≤ 1 + z := by nlinarith [Real.sq_sqrt hz.le, sq_nonneg (Real.sqrt z - 1)]
    gcongr; linarith
  have hs' : 1 ≤ l ^ ((s : ℝ) * α) * ((1 + z) * (1 + q))^s := hs.trans (by gcongr)
  calc
    _ = B ^ j * (1 + a) * (1 + z) * r^j * 1 := by
      unfold r; rw [div_pow, div_pow]; ring
    _ ≤ B ^ j * (1 + a) * (1 + z) * ((1 + z) * (1 + q))^j *
        (l ^ ((s : ℝ) * α) * ((1 + z) * (1 + q))^s) := by gcongr
    _ = _ := by simp only [pow_add, mul_pow]; ring

private theorem cutoff_le (hg : 0 < flowG L β) (hc : 0 < chiReal L β)
    (hz : 0 < zetaReal L β) (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (α : ℝ) (s j : ℕ) (ω : Ω) (A F : Finset Site) (hne : F.Nonempty) (b c : Site) :
    ENNReal.ofReal (1 + normalizedVolume L β A) * test (cutoff L β α j) ω F b c ≤
      ENNReal.ofReal (scale L β α s j) * poly L β s j ω A F b c := by
  have hV : normalizedVolume L β F = (F.card : ℝ) / zetaReal L β := by simp [normalizedVolume]
  have hn : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hu : 0 < normalizedVolume L β F := hV.symm ▸ div_pos hn hz
  have hN : 0 < clockScale L β := div_pos (mul_pos hg hc) ha
  have hZ : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hz.le
  let d := pivotalDist ω b c
  rw [test, cutoff]
  split
  next ht =>
    have hB := mul_pos hg hc
    have he : switchingFactor L β = flowG L β * chiReal L β / clockScale L β := by
      unfold clockScale; field_simp
    have h := scalar hl hu hZ (Nat.cast_nonneg d) hB hN s j (α := α) ht
    rw [← he] at h
    have hd : (d.choose j : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) ^ j) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      exact_mod_cast Nat.choose_le_pow d j
    rw [← hV]
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hd _) _) _).trans ?_
    unfold scale poly Auxiliary530.gfull
    simp only [pow_zero, mul_one, pow_one]
    rw [← ENNReal.ofReal_mul (pow_nonneg ha.le j),
      ← ENNReal.ofReal_mul (show 0 ≤ 1 + normalizedVolume L β F by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ 1 + normalizedVolume L β A by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  · simp

private theorem master_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β) (α : ℝ) (s j : ℕ) :
    master L β α j ≤ ENNReal.ofReal (scale L β α s j) *
      ENNReal.ofReal (flowG L β * chiReal L β) * raw L β s j := by
  rw [master, transport hβ, raw, rootBracket, rootBracket,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [Auxiliary538.ae_all_cluster_finite hβ] with ω hω
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun F => ?_) _
  obtain ⟨x,hx⟩ := F.property.1
  have hF : F.val.Finite := hx ▸ hω x
  obtain ⟨A,hA⟩ := (hω 0).exists_finset_coe
  obtain ⟨S,hS⟩ := hF.exists_finset_coe
  have hne : S.Nonempty := Finset.coe_nonempty.mp ⟨x, hS.symm ▸ hx ▸ mem_cluster_self ω x⟩
  simpa only [hA, hS] using
    pair_le L β _ ω A S (poly L β s j ω A S) _ _ (by positivity) ENNReal.ofReal_ne_top
      (cutoff_le hg hc hz hl ha α s j ω A S hne)

private theorem normalize {G χ lam P r α : ℝ} (hg : 0 < G) (hc : 0 < χ)
    (hl : 0 < lam) (hp : 0 < P) (hr : 0 < r) (n : ℕ) [NeZero n] (s : ℕ) :
    ENNReal.ofReal (2 * χ * r) * 2 *
        (ENNReal.ofReal ((G * χ) ^ (n - 1) * lam ^ ((s : ℝ) * α)) *
          ENNReal.ofReal (G * χ) *
          (ENNReal.ofReal (P * lam ^ (1 - (1 / 2 : ℝ))) * ENNReal.ofReal (G * χ ^ 2))) =
      ENNReal.ofReal (4 * P * (G ^ (n + 2) * χ ^ (n + 3)) * r * G⁻¹ *
        lam ^ ((s : ℝ) * α + 1 / 2)) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by
    exact_mod_cast ENNReal.ofReal_natCast 2
  rw [← htwo, ← ENNReal.ofReal_mul (show 0 ≤ 2 * χ * r by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ (G * χ) ^ (n - 1) * lam ^ ((s : ℝ) * α) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ P * lam ^ (1 - (1 / 2 : ℝ)) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ ((G * χ) ^ (n - 1) * lam ^ ((s : ℝ) * α)) * (G * χ) by
      positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hn := NeZero.pos n
  rw [Real.rpow_add hl, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show n + 2 = (n - 1) + 3 by omega, show n + 3 = (n - 1) + 4 by omega]
  simp only [pow_add, mul_pow]
  field_simp [hg.ne']
  ring

private theorem bound_tail (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (n : ℕ) [NeZero n] (α : ℝ) (s : ℕ) {P : ℝ} (hp : 0 < P)
    (hpoly : raw L β s (n - 1) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      ENNReal.ofReal (P * flowLambda L β ^ (1 - (1 / 2 : ℝ))))
    {r : ℝ} (hr : 0 < r) {f : Finset Site → Site → Site → ℝ≥0∞}
    (hf : Majorant L β (2 * chiReal L β * r) f) :
    tailSum L β α (n - 1) f ≤
      ENNReal.ofReal (4 * P * (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3)) *
        r * (flowG L β)⁻¹ * flowLambda L β ^ ((s : ℝ) * α + 1 / 2)) := by
  have hraw := (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp hpoly
  refine (tail_le L β α (n - 1) _ f hf).trans ?_
  rw [← normalize hg hc hl hp hr n s]
  exact mul_le_mul_right ((master_le hβ hg hc hz hl ha α s (n - 1)).trans
    (mul_le_mul_right hraw _)) _

end Auxiliary1300

set_option linter.unusedVariables false in
/-- Expose the cluster at the J_F-weighted vertex before eliminating the inverse volume. The collapsed
pivotal-tail weight keeps the exact binomial and switching factor. The A bound uses |F| for the
additional mark after collapse. -/
theorem collapsed_path_domain_change_tail_bounds_of_inputs
    (h_additive_weighted_exterior_domain_change : ∀
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ)) (j₁ j₂ j₃ : (Fin 6 → ℤ) → ℝ≥0),
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let claim (q : Finset Site → Site → Site → ℝ)
        (a b d e : Finset Site → Site → ℝ) :=
      let summed (f : Finset Site → Site → Site → ℝ) :=
        ∑' u : Site, ∑' v : Site, ∑' w : Site,
          (j₁ u : ℝ≥0∞) * (j₂ v : ℝ≥0∞) * (j₃ w : ℝ≥0∞) *
            ∫⁻ ω, finLift (fun C => ENNReal.ofReal (f C u v)) (clusterOff F ω w) ∂μ
      let loss := summed (fun C u v => q F u v - q (F ∪ C) u v)
      let left := summed (fun C u v => a C u * e C v)
      let right := summed (fun C u v => b C v * d C u)
      let cross := summed (fun C u v => d C u * e C v)
      loss + cross = left + right ∧ loss ≤ left + right ∧
      (left + right < ⊤ → loss.toReal = left.toReal + right.toReal - cross.toReal)
    (∀ s p : ℕ+, claim (fun U => offDeficit L β U s p)
      (fun C u => if u ∈ C then (C.card : ℝ) ^ (s : ℕ) else 0)
      (fun C v => if v ∈ C then (C.card : ℝ) ^ (p : ℕ) else 0)
      (fun C => momentDeletionIncrement L β F C s)
      (fun C => momentDeletionIncrement L β F C p)) ∧
    ∀ z y : Site, claim (fun U u v => vertexDeficit L β U u z v y)
      (fun C u => if u ∈ C ∧ z ∈ C then 1 else 0)
      (fun C v => if v ∈ C ∧ y ∈ C then 1 else 0)
      (fun C u => (twoPointOff L β F u z).toReal - (twoPointOff L β (F ∪ C) u z).toReal)
      (fun C v => (twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ C) v y).toReal))
    (h_polynomial_tests_of_one_and_two_contacts : ∀
    (ε : ℝ) (hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)) ∧
        one (fun ω A F c y => Y A F * g ω A F c y) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)))
    (h_deficit_path_switching_weight_below_pivotal_cap : ∀
    (α : ℝ) (hα : 0 < α) (n : ℕ) (inst : NeZero n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        0 < lam ∧ G ^ (n + 2) * χ ^ (n + 3) = G * χ * cycleUnitU L β (n + 1) / lam ∧
        ∀ (ω : Bond → Bool) (b c : Site), c ∈ cluster ω b →
          (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β →
          switchingFactor L β ^ (n - 1) * ((pivotalDist ω b c).choose (n - 1) : ℝ) ≤
            (G * χ * lam ^ (-α)) ^ (n - 1))
    (h_cluster_conditioning_indep : ∀
    (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (n : ℕ) [NeZero n] (α : ℝ) (hα : 0 < α) (s : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let norm := G ^ (n + 2) * χ ^ (n + 3)
        let row (F : Finset Site) (f : Finset Site → ℝ≥0∞) :=
          ∫⁻ ω, ∑' C : clustersOff F ω, mergeRate L F C.val * finLift f C.val ∂percolationMeasure L β
        let l (F C : Finset Site) (b : Site) :=
          ∑' v, ENNReal.ofReal (interaction L (v - b) * momentDeletionIncrement L β F C 1 v)
        let W (b : Site) (C : Finset Site) := ∑ v ∈ C, ENNReal.ofReal (interaction L (v - b))
        let D (p : ℕ+) (F : Finset Site) (b c : Site) :=
          row F fun C => ENNReal.ofReal |clockDeficit L β F 1 p b c -
            clockDeficit L β (F ∪ C) 1 p b c|
        let tail (f : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β fun ω => finLift fun F =>
            ∑ b ∈ F, ∑ c ∈ F,
              if lam ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
                ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * f F b c
              else 0
        (∀ F : Finset Site, ∀ b ∈ F, ∀ c ∈ F,
          (∀ A : Finset Site, l F A b ≤ ENNReal.ofReal χ) ∧
          row F (fun A => l F A b) = row F (fun A => W b A * A.card) ∧
          D 1 F b c ≤ ENNReal.ofReal (2 * χ) * row F (fun A => A.card * (W b A + W c A)) ∧
          D 2 F b c ≤ ENNReal.ofReal (2 * χ * ζ) *
            row F (fun A => A.card * ENNReal.ofReal (1 + normalizedVolume L β A) * (W b A + W c A))) ∧
        tail (D 1) ≤ ENNReal.ofReal (C * norm * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)) ∧
        tail (D 2) ≤ ENNReal.ofReal (C * norm * ζ * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)) ∧
        tail (fun F b c => F.card * D 1 F b c) ≤
          ENNReal.ofReal (C * norm * ζ * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)) := by
  obtain ⟨P, hP, Lp, hp⟩ := h_polynomial_tests_of_one_and_two_contacts (1 / 2)
    (by norm_num) 1 0 (s + (n - 1) + 1) (s + (n - 1)) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Ls, hs⟩ := h_deficit_path_switching_weight_below_pivotal_cap α hα n
    inferInstance δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, _, _, _, _, _, _, Lw, hw⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  refine ⟨4 * P, by positivity, max 1 (max Lp (max Ls Lw)), ?_⟩
  intro L hL T hT β hβ ht hu
  simp only [max_le_iff] at hL
  obtain ⟨hL, hlp, hls, hlw⟩ := hL
  have hl := (hs L hls T hT β hβ ht hu).1
  have hb := ((hw L hlw T hT).2.2 β hβ (by
    have hn : 0 ≤ entryS0 L := sq_nonneg _
    linarith) hu).1
  have ha := Auxiliary631.switchingFactor_pos hL (show 0 < β by
    exact_mod_cast (show (0 : ℝ) < β by linarith))
  have hg := Auxiliary243.flowG_pos hL hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hc := chiReal_pos hβ'
  have hz := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hi : ∀ F b c, Identity L β F b c := fun F b c p =>
    ((h_additive_weighted_exterior_domain_change L β hβ F (J L b) (J L c) (JF L F)).1 1 p).2.1
  obtain ⟨h₁, h₂, h₃⟩ := majorants hβ hz hi
  have hp' := (hp L hlp T hT β hβ ht hu).2
  have ht₁ := bound_tail hβ hg hc hz hl ha n α s hP hp' zero_lt_one h₁
  have ht₂ := bound_tail hβ hg hc hz hl ha n α s hP hp' hz h₂
  have ht₃ := bound_tail hβ hg hc hz hl ha n α s hP hp' hz h₃
  intro Site G χ ζ lam norm row l W D tail
  refine ⟨?_, ?_, ht₂, ht₃⟩
  · intro F b _ c _
    exact ⟨fun A => ell_one hβ F A b,
      row_ell hβ (fun A x E hE => h_cluster_conditioning_indep L β A x E hE) F b,
      bound_one hβ (hi F b c), bound_two hβ hz (hi F b c)⟩
  · rw [mul_one] at ht₁
    exact ht₁

end Z6
