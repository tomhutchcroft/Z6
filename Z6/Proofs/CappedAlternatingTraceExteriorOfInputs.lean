module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
import all Z6.Proofs.CappedAlternatingTraceExteriorAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Exterior frequencies of the capped alternating trace (two inputs)

Two ordinary factors provide a square-integral bound. The operator norms of the remaining factors
give the exterior power.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary2975.CappedAlternatingTraceExterior

private theorem square_le {X : Type*} (w : X → ℝ) (u v : X → ℂ)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ A, ‖u A‖ ≤ D * ‖v A‖) :
    squareSize w u ≤ ENNReal.ofReal D ^ 2 * squareSize w v := by
  unfold squareSize
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm, ← mul_pow]
  have hA : ‖u A‖ₑ ≤ ENNReal.ofReal D * ‖v A‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hD]
    exact ENNReal.ofReal_le_ofReal (h A)
  exact mul_le_mul_right (pow_le_pow_left' hA _) _

private theorem marked_square {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb₀ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) {D : ℝ≥0∞}
    (hop : F22.clusterOperatorNorm L β 0 (markedBlock L β (fun _ _ _ _ => 1)) ≤ D)
    (f : Finset Site → ℝ≥0∞) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ E, f E ≤ ENNReal.ofReal M)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (v : Shape → ℂ) (hv : ShapeCovariant θ v)
    {N : ℝ} (hN : 0 ≤ N) (hvN : ∀ A, ‖v A‖ ≤ N)
    (hvfin : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (weightedBlock L β θ f t) v) ≤
      (ENNReal.ofReal M * D) ^ 2 * squareSize (shapeWeight L β) v := by
  let w := shapeWeight L β
  let Abs (A : Shape) := (‖v A‖ : ℂ)
  have hAbs (A : Shape) : ‖Abs A‖ = ‖v A‖ := by simp [Abs]
  have hAbsE (A : Shape) : ‖Abs A‖ₑ = ‖v A‖ₑ := by simp only [← ofReal_norm, hAbs]
  have hAbsS : squareSize w Abs = squareSize w v := by simp only [squareSize, hAbsE]
  have hcov : ShapeCovariant 0 Abs := by
    intro A z
    simp only [Abs, hv A z, mFourier_zero_at, one_mul, norm_mul, Auxiliary77.phase_norm]
  have hS := block_square hL hb₀ hb 0 hop Abs hcov hN
    (fun A => (hAbs A).trans_le (hvN A)) (hAbsS.symm ▸ hvfin)
  rw [hAbsS] at hS
  refine (square_le w _ _ hM ?_).trans ((mul_le_mul_right hS _).trans_eq (by rw [mul_pow, mul_assoc]))
  intro A
  let B := ordinaryBlock L β 0
  let K := weightedBlock L β θ f t
  have hB (C : Shape) : ‖K A C‖ ≤ M * (B A C).re ∧ 0 ≤ (B A C).re ∧
      B A C = ((B A C).re : ℂ) := kernel_domination hL hb θ f hM hf t ht A C
  have hF (C : Shape) : 0 ≤ w C * (B A C).re * ‖v C‖ :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hB C).2.1) (norm_nonneg _)
  have hbound (C : Shape) : w C * (B A C).re * ‖v C‖ ≤ w C * (flowG L β ^ 2)⁻¹ * N := by
    have h := weightedBlock_norm_le hL hb 0 (fun _ => 1) zero_le_one (fun _ => by simp)
      (fun _ => 1) (fun _ => le_rfl) A C
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1 / flowG L β ^ 2)] at h
    have hh : ‖B A C‖ = (B A C).re := by
      rw [show ‖B A C‖ = ‖((B A C).re : ℂ)‖ from congrArg norm (hB C).2.2,
        Complex.norm_real, Real.norm_of_nonneg (hB C).2.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh ▸ h.trans_eq (one_div _)) ENNReal.toReal_nonneg)
      (hvN C) (norm_nonneg _) (by positivity)
  have hsum := ((shapeWeight_sum hb).summable.mul_right _ |>.mul_right N).of_nonneg_of_le hF hbound
  have hnorm (C : Shape) : ‖(w C : ℂ) * K A C * v C‖ ≤ M * (w C * (B A C).re * ‖v C‖) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ w C from ENNReal.toReal_nonneg)]
    calc
      _ ≤ w C * (M * (B A C).re) * ‖v C‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB C).1 ENNReal.toReal_nonneg) (norm_nonneg _)
      _ = _ := by ring
  have hsum' := (hsum.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have heq : Auxiliary77.operate w B Abs A = ((∑' C, w C * (B A C).re * ‖v C‖ : ℝ) : ℂ) := by
    rw [Auxiliary77.operate, Complex.ofReal_tsum]
    refine tsum_congr fun C => ?_
    simp only [Complex.ofReal_mul, Abs]
    rw [← (hB C).2.2]
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hF), ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hnorm (hsum.mul_left M))

private noncomputable abbrev sandwich (good : Shape → Prop) (M : Shape → ℂ)
    (K : Shape → Shape → ℂ) : Shape → Shape → ℂ :=
  fun A C => if good A ∧ good C then M A * K A C else 0

private theorem sandwich_square {L : ℕ} {β : ℝ≥0} {θ : Freq}
    (good : Shape → Prop) (hg : ∀ A z, good (shiftShape A z) ↔ good A)
    (M : Shape → ℂ) (K : Shape → Shape → ℂ) {U : ℝ} (hU : 0 ≤ U) (hM : ∀ A, ‖M A‖ ≤ U)
    {D : ℝ≥0∞}
    (hK : ∀ (v : Shape → ℂ), ShapeCovariant θ v → (∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) →
      squareSize (shapeWeight L β) v < ⊤ →
      squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) K v) ≤
        D ^ 2 * squareSize (shapeWeight L β) v)
    (v : Shape → ℂ) (hv : ShapeCovariant θ v) (hvN : ∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N)
    (hvfin : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (sandwich good M K) v) ≤
      (ENNReal.ofReal U * D) ^ 2 * squareSize (shapeWeight L β) v := by
  let w := shapeWeight L β
  let cut A := if good A then v A else 0
  have hcut : ShapeCovariant θ cut := by
    intro A z
    simp only [cut, hg, hv A z]
    split_ifs <;> simp
  have cut_le (A : Shape) : ‖cut A‖ ≤ ‖v A‖ := by
    by_cases h : good A <;> simp [cut, h]
  have hcutN : ∃ N ≥ (0 : ℝ), ∀ A, ‖cut A‖ ≤ N := by
    obtain ⟨N, hN, hNv⟩ := hvN
    exact ⟨N, hN, fun A => (cut_le A).trans (hNv A)⟩
  have hcs : squareSize w cut ≤ squareSize w v := by
    simpa only [ENNReal.ofReal_one, one_pow, one_mul] using
      square_le w cut v zero_le_one (fun A => (cut_le A).trans_eq (one_mul _).symm)
  have hF := hK cut hcut hcutN (hcs.trans_lt hvfin)
  have he A : Auxiliary77.operate w (sandwich good M K) v A =
      (if good A then M A else 0) * Auxiliary77.operate w K cut A := by
    rw [Auxiliary77.operate, Auxiliary77.operate, ← tsum_mul_left]
    refine tsum_congr fun C => ?_
    by_cases hA : good A <;> by_cases hC : good C <;> simp [sandwich, cut, hA, hC]
    ring
  refine (square_le w _ (Auxiliary77.operate w K cut) hU ?_).trans ?_
  · intro A
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right (by by_cases h : good A <;> simp [h, hM A, hU]) (norm_nonneg _)
  · rw [mul_pow, mul_assoc]
    exact mul_le_mul_right (hF.trans (mul_le_mul_right hcs (D ^ 2))) _

private theorem adjacent_trace {X : Type*} {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : HasSum w 1)
    (P : (X → X → ℂ) → Prop) (Q : (X → ℂ) → Prop)
    (hcomp : ∀ J H, P J → P (kernelCompose w J H))
    (hcol : ∀ J, P J → ∀ y, Q (fun x => J x y))
    (K : Fin m → X → X → ℂ) (hP : ∀ j, P (K j))
    (R : ℝ) (hR₀ : 0 ≤ R) (hR : ∀ j x y, ‖K j x y‖ ≤ R)
    (j : Fin m) (r : Fin m → ℝ≥0∞) (hr : ∀ i, r i ≠ ⊤)
    (hop : ∀ i v, Q v → (∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N) → squareSize w v < ⊤ →
      squareSize w (Auxiliary77.operate w (K i) v) ≤ (r i)^2 * squareSize w v)
    (hj : kernelEnergy w (K j) < ⊤) :
    ‖∑' A : Fin m → X, ∏ i, (w (A i) : ℂ) * K i (A i) (A (i+1))‖ₑ ≤
      Auxiliary170.halfPow (kernelEnergy w (K (j+1))) * Auxiliary170.halfPow (kernelEnergy w (K j)) *
        ∏ i ∈ (Finset.univ.erase j).erase (j+1), r i := by
  obtain ⟨n, hn⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  subst m
  let e := Equiv.addRight (j + 1)
  have he (i : Fin (n + 2)) : e i + 1 = e (i + 1) := by simp only [e, Equiv.coe_addRight]; abel
  have h0 : e 0 = j + 1 := zero_add _
  have hlast : e (Fin.last (n+1)) = j := by
    change Fin.last (n+1) + (j + 1) = j
    rw [add_left_comm, Fin.last_add_one, add_zero]
  have hrot : (∑' A : Fin (n + 2) → X, ∏ i, (w (A i) : ℂ) * K i (A i) (A (i+1))) =
      ∑' A : Fin (n + 2) → X, ∏ i, (w (A i) : ℂ) * K (e i) (A i) (A (i+1)) := by
    rw [← (e.arrowCongr (Equiv.refl X)).tsum_eq]
    refine tsum_congr fun A => ?_
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [he, Equiv.arrowCongr_apply]
  let I (i : Fin n) := e i.succ.castSucc
  have hI : (Finset.univ.image I) = (Finset.univ.erase j).erase (j+1) := by
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [← h0, ← hlast]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, I, e.injective.eq_iff, e.injective.ne_iff]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · refine Fin.cases ?_ (fun l => ?_) k
      · simp [Fin.succ_ne_zero]
      · refine ⟨fun _ => ⟨?_, Fin.castSucc_ne_last _, trivial⟩, fun _ => ⟨l, rfl⟩⟩
        rw [← Fin.castSucc_zero]
        exact fun h => Fin.succ_ne_zero _ (Fin.castSucc_injective _ h)
  have hprod : (∏ i : Fin n, r (I i)) = ∏ i ∈ (Finset.univ.erase j).erase (j+1), r i := by
    rw [← hI, Finset.prod_image]
    exact fun _ _ _ _ h => Fin.succ_injective _ (Fin.castSucc_injective _ (e.injective h))
  rw [hrot, ← hprod]
  have h := weighted_cycle_hs w hw₀ hw P Q hcomp hcol n (K ∘ e) (fun _ => hP _) R hR₀
    (fun i => hR (e i)) (r ∘ I) (fun _ => hr _) (fun i => hop (I i))
    (show kernelEnergy w (K (e (Fin.last (n+1)))) < ⊤ by rwa [hlast])
  simpa only [Function.comp_apply, h0, hlast] using h

private theorem trace_factor {m : ℕ} [NeZero m] {S : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ S) (hj' : j+1 ∈ S) (hne : j ≠ j+1)
    (C : Fin m → ℝ≥0∞) (R q : ℝ≥0∞) :
    C (j+1) * C j * (∏ i ∈ (Finset.univ.erase j).erase (j+1), C i * (R * (if i ∈ S then q else 1))) =
      (∏ i, C i) * R ^ (m-2) * q ^ (S.card-2) := by
  classical
  let T := (Finset.univ.erase j).erase (j+1)
  have hjall : j ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hj'all : j+1 ∈ Finset.univ.erase j := by simp [hne.symm]
  have hc : T.card = m-2 := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem hj'all, Finset.card_erase_of_mem hjall, Finset.card_univ,
      Fintype.card_fin]
    omega
  have hh : (∏ i ∈ T, C i) * C (j+1) * C j = ∏ i, C i := by
    dsimp only [T]
    rw [Finset.prod_erase_mul _ _ hj'all, Finset.prod_erase_mul _ _ hjall]
  have hTs : (T.filter (· ∈ S)) = (S.erase j).erase (j+1) := by
    ext i
    simp [T, and_assoc]
  have hT : (T.filter (· ∈ S)).card = S.card - 2 := by
    rw [hTs, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hj'⟩), Finset.card_erase_of_mem hj]
    omega
  change C (j+1) * C j * (∏ i ∈ T, C i * (R * (if i ∈ S then q else 1))) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hc,
    ← Finset.prod_filter, Finset.prod_const, hT, ← hh]
  ac_rfl

private noncomputable abbrev capWeight (L : ℕ) (β : ℝ≥0) (cap : ℝ) (k : ℕ)
    (A : Finset Site) : ℝ≥0∞ :=
  if k = 0 ∨ normalizedVolume L β A ≤ cap then Auxiliary170.volumeMark L β k A else 0

private theorem capWeight_le {L : ℕ} {β : ℝ≥0} {cap : ℝ} (_hc : 0 ≤ cap)
    (k : ℕ) (A : Finset Site) : capWeight L β cap k A ≤ ENNReal.ofReal (cap ^ k) := by
  by_cases hk : k = 0
  · simp [capWeight, Auxiliary170.volumeMark, hk]
  · simp only [capWeight, hk, false_or]
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) h k)
    · exact bot_le

private theorem capWeight_shift (L : ℕ) (β : ℝ≥0) (cap : ℝ) (k : ℕ)
    (A : Finset Site) (z : Site) : capWeight L β cap k (z +ᵥ A) = capWeight L β cap k A := by
  simp only [capWeight, Auxiliary170.volumeMark, normalizedVolume, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_vadd_finset]

private theorem capWeight_cast (L : ℕ) (β : ℝ≥0) (cap : ℝ) (k : ℕ) (A : Finset Site) :
    ((capWeight L β cap k A).toReal : ℂ) =
      if k = 0 ∨ normalizedVolume L β A ≤ cap then (normalizedVolume L β A : ℂ) ^ k else 0 := by
  have hZ : 0 ≤ normalizedVolume L β A :=
    div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simp only [capWeight, Auxiliary170.volumeMark]
  split_ifs <;> simp [ENNReal.toReal_ofReal (pow_nonneg hZ k)]

private theorem capWeight_norm {L : ℕ} {β : ℝ≥0} {cap : ℝ} (hc : 0 ≤ cap) (k : ℕ) (A : Shape) :
    ‖((capWeight L β cap k A.val).toReal : ℂ)‖ ≤ cap^k := by
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (capWeight_le hc k A.val)).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg hc k))

private theorem sandwich_energy {X : Type*} (w : X → ℝ) (g : X → Prop)
    (f : X → ℂ) (K : X → X → ℂ) {C : ℝ} (_hC : 0 ≤ C) (hf : ∀ A, ‖f A‖ ≤ C) :
    Auxiliary170.halfPow (kernelEnergy w (fun A B => if g A ∧ g B then f A * K A B else 0)) ≤
      ENNReal.ofReal C * Auxiliary170.halfPow (kernelEnergy w K) := by
  have h (A B : X) :
      ‖(if g A ∧ g B then f A * K A B else 0)‖ₑ ≤ ENNReal.ofReal C * ‖K A B‖ₑ := by
    split_ifs
    · have hf' : ‖f A‖ₑ ≤ ENNReal.ofReal C := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hf A)
      rw [eNorm_mul]
      exact mul_le_mul_left hf' _
    · simp
  have he : kernelEnergy w (fun A B => if g A ∧ g B then f A * K A B else 0) ≤
      ENNReal.ofReal C ^ 2 * kernelEnergy w K := by
    unfold kernelEnergy
    simp only [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_right (pow_le_pow_left' (h A B) 2) _
  refine (ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
  norm_num [Auxiliary170.halfPow]

private noncomputable abbrev cappedWord {m : ℕ} (L : ℕ) (β : ℝ≥0) (cap : ℝ)
    (good : Shape → Prop) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (θ : Freq)
    (j : Fin m) : Shape → Shape → ℂ :=
  sandwich good (fun A => ((capWeight L β cap (a j) A.val).toReal : ℂ))
    (weightedBlock L β θ (capWeight L β cap (b j)) (t j))

private theorem capped_word_estimate {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {cap : ℝ} (hc : 0 ≤ cap) (good : Shape → Prop) (hg : ∀ A z, good (shiftShape A z) ↔ good A)
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (t : Fin m → ℕ → ℝ≥0)
    (hrank : 4 * (∑ j, (a j+b j)) + 1408 ≤ 2*m) (hJ : J.card ≤ 3)
    (ht : ∀ j k, t j k ≤ 1) (ht₁ : ∀ j ∉ J, ∀ k, t j k = 1) (θ : Freq) :
    let H := cappedWord L β cap good a b t θ
    let W := fun A : Fin m → Shape => ∏ j, (shapeWeight L β (A j) : ℂ) * H j (A j) (A (j+1))
    let S := Finset.univ.filter fun j => b j = 0 ∧ j ∉ J
    352 ≤ S.card ∧ Summable W ∧
    ∀ (R q : ℝ≥0∞), R ≠ ⊤ → q ≠ ⊤ →
      F22.clusterOperatorNorm L β 0 (markedBlock L β (fun _ _ _ _ => 1)) ≤ R →
      F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ R*q →
      ‖∑' A, W A‖ₑ ≤ ENNReal.ofReal (cap ^ (∑ j, (a j+b j))) * R^(m-2) * q^(S.card-2) *
        kernelEnergy (shapeWeight L β) (ordinaryBlock L β θ) := by
  intro H W S
  let w := shapeWeight L β
  let B := ordinaryBlock L β θ
  let R₀ := ∑ j, cap ^ (a j + b j) / flowG L β ^ 2
  have hR₀ : 0 ≤ R₀ := by unfold R₀; positivity
  have hmon j : ∀ x y, ‖H j x y‖ ≤ R₀ := by
    intro x y
    change ‖sandwich good _ _ x y‖ ≤ _
    unfold sandwich
    split_ifs
    · rw [norm_mul]
      have h := weightedBlock_norm_le hL hb θ (capWeight L β cap (b j))
        (pow_nonneg hc _) (capWeight_le hc _) (t j) (ht j) x y
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      refine (mul_le_mul (capWeight_norm hc _ _) h (norm_nonneg _) (by positivity)).trans ?_
      rw [← mul_div_assoc, ← pow_add]
      exact Finset.single_le_sum (f := fun j : Fin m => cap^(a j+b j) / flowG L β ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    · simpa only [norm_zero] using hR₀
  obtain ⟨hp, j, hj, hj', hne⟩ := ordinary_count a b J hrank hJ
  have hw := shapeWeight_sum hb
  have hwn (A : Shape) : 0 ≤ w A := ENNReal.toReal_nonneg
  refine ⟨hp, (bounded_cycle_summable w hwn hw.summable H R₀ hmon).of_norm, ?_⟩
  intro R q hR hq hbR hbq
  let P (K : Shape → Shape → ℂ) := ∀ A z C, K (shiftShape A z) C = mFourier z θ * K A C
  have hcomp (K U : Shape → Shape → ℂ) (h : P K) : P (kernelCompose w K U) := by
    intro A z C
    rw [kernelCompose, ← tsum_mul_left]
    exact tsum_congr fun x => by rw [h]; ring
  have hP (i : Fin m) : P (H i) := by
    intro A z C
    have he := weightedBlock_shift L β θ (capWeight L β cap (b i))
      (capWeight_shift L β cap (b i)) (t i) A C z 0
    rw [show shiftShape C 0 = C from Subtype.ext (zero_vadd ..), sub_zero] at he
    have hm : capWeight L β cap (a i) (shiftShape A z).val = capWeight L β cap (a i) A.val :=
      capWeight_shift L β cap (a i) A.val z
    simp only [H, cappedWord, sandwich, hg, hm, he]
    split_ifs <;> ring
  have hord (i : Fin m) (hi : i ∈ S) :
      H i = sandwich good (fun A => ((capWeight L β cap (a i) A.val).toReal : ℂ)) B := by
    have h := (Finset.mem_filter.mp hi).2
    have ht' : t i = fun _ => 1 := funext (ht₁ i h.2)
    have hc0 : capWeight L β cap 0 = fun _ => 1 := by funext A; simp [capWeight, Auxiliary170.volumeMark]
    simp only [H, cappedWord, B, ordinaryBlock, h.1, ht', hc0]
  let C (i : Fin m) := ENNReal.ofReal cap ^ (a i + b i)
  let r i := C i * (R * (if i ∈ S then q else 1))
  have hC (i : Fin m) : C i = ENNReal.ofReal (cap ^ a i) * ENNReal.ofReal (cap ^ b i) := by
    simp [C, ENNReal.ofReal_pow hc, pow_add]
  have hhalf (i : Fin m) (hi : i ∈ S) :
      Auxiliary170.halfPow (kernelEnergy w (H i)) ≤ C i * Auxiliary170.halfPow (kernelEnergy w B) := by
    rw [hord i hi, hC, (Finset.mem_filter.mp hi).2.1, pow_zero, ENNReal.ofReal_one, mul_one]
    exact sandwich_energy w good _ B (pow_nonneg hc _) (capWeight_norm hc _)
  have hop (i : Fin m) (v : Shape → ℂ) (hv : ShapeCovariant θ v)
      (hvN : ∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) (hs : squareSize w v < ⊤) :
      squareSize w (Auxiliary77.operate w (H i) v) ≤ (r i)^2 * squareSize w v := by
    by_cases hi : i ∈ S
    · rw [hord i hi]
      dsimp only [r]
      rw [ite_eq_left hi, hC, (Finset.mem_filter.mp hi).2.1, pow_zero, ENNReal.ofReal_one, mul_one]
      apply sandwich_square good hg _ B (pow_nonneg hc _) (capWeight_norm hc _ ) _ v hv hvN hs
      rintro v hv ⟨N, hN, hvN⟩ hvfin
      exact block_square hL hb₀ hb θ hbq v hv hN hvN hvfin
    · dsimp only [r]
      rw [ite_eq_right hi, mul_one, hC, mul_assoc]
      apply sandwich_square good hg _ _ (pow_nonneg hc _) (capWeight_norm hc _) _ v hv hvN hs
      rintro v hv ⟨N, hN, hvN⟩ hvfin
      exact marked_square hL hb₀ hb θ hbR _ (pow_nonneg hc _) (capWeight_le hc _) _ (ht i)
        v hv hN hvN hvfin
  have hh := adjacent_trace (by omega : 2 ≤ m) w hwn hw P (ShapeCovariant θ) hcomp
    (fun _ h C A z => h A z C) H hP R₀ hR₀ hmon j r
    (fun i => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top hR (by split_ifs <;> simp_all))) hop
    ((energy_le w hwn hw (H j) hR₀ (hmon j)).trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  refine hh.trans ((mul_le_mul_left (mul_le_mul' (hhalf _ hj') (hhalf _ hj)) _).trans_eq ?_)
  rw [show (C (j+1) * Auxiliary170.halfPow (kernelEnergy w B)) * (C j * Auxiliary170.halfPow (kernelEnergy w B)) *
      (∏ i ∈ (Finset.univ.erase j).erase (j+1), r i) =
      (C (j+1) * C j * (∏ i ∈ (Finset.univ.erase j).erase (j+1), r i)) *
        (Auxiliary170.halfPow (kernelEnergy w B))^2 by rw [sq]; ac_rfl,
    Auxiliary170.halfSq, trace_factor hj hj' hne C R q]
  have hCp : (∏ i, C i) = ENNReal.ofReal (cap ^ (∑ i, (a i + b i))) := by
    simp only [C, Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_pow hc]
  rw [hCp]

private theorem ordinaryEnergy_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    kernelEnergy (shapeWeight L β) (ordinaryBlock L β θ) =
      volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun C =>
        ‖(∑' z : Site, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A
          (C.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2)) := by
  simp only [kernelEnergy, weight_ofReal, Auxiliary1034.prob_eval hb, finLift_coe]
  refine tsum_congr fun A => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  rw [mul_assoc]
  congr 1
  have he : ordinaryBlock L β θ A C =
      (∑' z : Site, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val
        (C.val.image (· + z))) /
        ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ) := by
    unfold ordinaryBlock weightedBlock
    congr 1
    refine tsum_congr fun (z : Site) => ?_
    rw [Auxiliary170.image_eq_vadd]
    exact congrArg (mFourier z θ * ·) (ordinary_coeff hL hb A (shiftShape C z))
  simp only [he]

private theorem cappedBlock_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (cap : ℝ) (k : ℕ)
    (t : ℕ → ℝ≥0) (ht : ∀ i, t i ≤ 1) (θ : Freq) (A C : Shape) :
    weightedBlock L β θ (capWeight L β cap k) t A C =
      ∑' z : Site, mFourier z θ * markedContactKernel L β
        (fun η E x y => finLift (fun U => if k = 0 ∨ normalizedVolume L β U ≤ cap then
          (normalizedVolume L β U : ℂ)^k else 0) E * (t (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
            ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ) := by
  have hle (U : Finset Site) : capWeight L β cap k U ≤ Auxiliary170.volumeMark L β k U := by
    unfold capWeight
    split_ifs <;> simp
  simp_rw [weightedBlock, ← tsum_div_const, ← weighted_contact_eq hL hb _ k hle t ht, capWeight_cast]

private theorem exterior_integral {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {cap : ℝ} (hc : 0 ≤ cap) (good : Shape → Prop) (hg : ∀ A z, good (shiftShape A z) ↔ good A)
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (t : Fin m → ℕ → ℝ≥0)
    (hrank : 4 * (∑ j, (a j+b j)) + 1408 ≤ 2*m) (hJ : J.card ≤ 3)
    (ht : ∀ j k, t j k ≤ 1) (ht₁ : ∀ j ∉ J, ∀ k, t j k = 1)
    (E : Set Freq) (hE : MeasurableSet E) {D d Cg : ℝ} (hD : 0 ≤ D) (hd : 0 < d)
    (hd₁ : d ≤ 1) (hCg : 0 ≤ Cg)
    (hglob : ∀ θ, F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ ENNReal.ofReal D)
    {Y : ℝ} (hY : 0 ≤ Y) (B : Set Freq)
    (hB : nuMeasure L β B ≤ ENNReal.ofReal Y * ENNReal.ofReal (d ^ (1 / 288 : ℝ)) ^ (m-2))
    (htail : ∀ θ ∈ E, θ ∉ B → F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤
      ENNReal.ofReal (D * d ^ (1 / 288 : ℝ)))
    (hI : (∫⁻ θ, kernelEnergy (shapeWeight L β) (ordinaryBlock L β θ) ∂nuMeasure L β) ≤
      ENNReal.ofReal (Cg / flowG L β ^ 4)) :
    let W := fun θ (A : Fin m → Shape) => ∏ j, (shapeWeight L β (A j) : ℂ) *
      cappedWord L β cap good a b t θ j (A j) (A (j+1))
    let p := (Finset.univ.filter fun j => b j = 0 ∧ j ∉ J).card
    (∫⁻ θ in E, ‖∑' A, W θ A‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal
      (((Cg + Y) * D ^ (m-2)) * cap ^ (∑ j, (a j+b j)) *
        flowG L β ^ (-(4 : ℤ)) * d ^ (((p : ℝ) - 2) / 288)) := by
  intro W p
  let F := fun θ => kernelEnergy (shapeWeight L β) (ordinaryBlock L β θ)
  let q := d ^ (1 / 288 : ℝ)
  let A := cap ^ (∑ j, (a j+b j)) * D ^ (m-2) * q^(p-2)
  have hq : 0 ≤ q := by positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG := Auxiliary243.flowG_pos hL hb
  have hP : 352 ≤ p := (ordinary_count a b J hrank hJ).1
  let U := toMeasurable (nuMeasure L β) B
  have hU : MeasurableSet U := measurableSet_toMeasurable ..
  have hsmall : nuMeasure L β U ≤ ENNReal.ofReal Y * ENNReal.ofReal q ^ (p-2) := by
    have hpm : p ≤ m := (Finset.card_filter_le ..).trans_eq (by simp)
    have hq₁ : ENNReal.ofReal q ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hd.le hd₁ (by norm_num))
    exact (measure_toMeasurable ..).trans_le (hB.trans (mul_le_mul_right (pow_le_pow_of_le_one zero_le hq₁ (by omega)) _))
  have hall (θ : Freq) : ‖∑' x, W θ x‖ₑ ≤
      ENNReal.ofReal (cap ^ (∑ j, (a j+b j)) * D ^ (m-2) * (1 / flowG L β ^ 4)) := by
    have hh := (capped_word_estimate hL hb₀ hb hc good hg a b J t hrank hJ ht ht₁ θ).2.2
      (ENNReal.ofReal D) 1 ENNReal.ofReal_ne_top ENNReal.one_ne_top (hglob 0) (by simpa using hglob θ)
    rw [one_pow, mul_one] at hh
    have he : F θ ≤ ENNReal.ofReal (1 / flowG L β ^ 2) ^ 2 := by
      refine energy_le _ (fun _ => ENNReal.toReal_nonneg) (shapeWeight_sum hb) _ (by positivity) ?_
      intro x y
      have h := weightedBlock_norm_le hL hb θ (fun _ => 1) zero_le_one (fun _ => by simp)
        (fun _ => 1) (fun _ => le_rfl) x y
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    refine hh.trans ((mul_le_mul_right he _).trans_eq ?_)
    rw [← ENNReal.ofReal_pow hD, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 / flowG L β ^ 2),
      ← ENNReal.ofReal_mul (pow_nonneg hc _), ← ENNReal.ofReal_mul (by positivity),
      div_pow, one_pow, ← pow_mul]
  calc
    _ = (∫⁻ θ in E ∩ U, ‖∑' x, W θ x‖ₑ ∂nuMeasure L β) +
        ∫⁻ θ in E \ U, ‖∑' x, W θ x‖ₑ ∂nuMeasure L β := (lintegral_inter_add_sdiff _ _ hU).symm
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (Y * (1 / flowG L β ^ 4)) +
        ∫⁻ θ in E \ U, ENNReal.ofReal A * F θ ∂nuMeasure L β := by
      refine add_le_add ?_ ?_
      · refine (lintegral_mono hall).trans ?_
        rw [setLIntegral_const]
        refine (mul_le_mul_right ((measure_mono Set.inter_subset_right).trans hsmall) _).trans_eq ?_
        simp only [A, ENNReal.ofReal_mul (by positivity : 0 ≤ cap ^ (∑ j, (a j + b j)) * D ^ (m-2)),
          ENNReal.ofReal_pow hq, ENNReal.ofReal_mul hY]
        ac_rfl
      apply setLIntegral_mono' (hE.diff hU)
      intro θ hθ
      have hh := (capped_word_estimate hL hb₀ hb hc good hg a b J t hrank hJ ht ht₁ θ).2.2
          (ENNReal.ofReal D) (ENNReal.ofReal q) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hglob 0)
          (by rw [← ENNReal.ofReal_mul hD]; exact htail θ hθ.1 (fun hx => hθ.2 (subset_toMeasurable _ _ hx)))
      simpa only [F, A, ENNReal.ofReal_mul (pow_nonneg hc _), ENNReal.ofReal_mul (pow_nonneg hD _),
          ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hc _) (pow_nonneg hD _)),
          ENNReal.ofReal_pow hD, ENNReal.ofReal_pow hq, mul_assoc] using hh
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (Y * (1 / flowG L β ^ 4)) +
        ENNReal.ofReal A * ENNReal.ofReal (Cg / flowG L β ^ 4) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add le_rfl (mul_le_mul_right ((setLIntegral_le_lintegral _ F).trans hI) _)
    _ = _ := by
      rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hA]
      congr 1
      dsimp only [A, q]
      rw [← Real.rpow_mul_natCast hd.le, Nat.cast_sub (by omega : 2 ≤ p)]
      norm_num only [Nat.cast_ofNat]
      rw [show (1 / 288 : ℝ) * ((p : ℝ) - 2) = ((p : ℝ) - 2) / 288 by ring,
        zpow_neg, zpow_ofNat]
      simp only [div_eq_mul_inv]
      ring

/-- The frequency integral uses the capped word with the even projections inserted. An ordinary odd
position is unmarked and untested. -/
theorem _root_.Z6.capped_alternating_trace_exterior_of_inputs
    (h_wide_ball_operator_tail : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    ∀ k, (flowLambda L β) ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L β →
      op β k (B β) ≤ ENNReal.ofReal (C * (flowLambda L β) ^ (1 / 288 : ℝ)))
    (h_global_operator_norm_and_square_integral : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ k, op β k (B β) ≤ 33 / 32) ∧
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4))
    (m : ℕ) [NeZero m] (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let p := (Finset.univ.filter fun j => b j = 0 ∧ j ∉ J).card
          let H := fun θ j (A C : Sh) => if good A ∧ good C then mark (a j) A *
            block θ (mark (b j)) (test j) A C else 0
          let bound := C₀ * cap ^ n * flowG L β ^ (-(4 : ℤ)) * lam ^ (((p : ℝ) - 2) / 288)
          352 ≤ p ∧ (∀ θ, Summable (wordTerm (H θ))) ∧
          (∫⁻ θ in {θ | Ω < torusFreqNorm θ * corrLength L β},
            ‖tr (H θ)‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal bound ∧
          bound ≤ C₁ * lam ^ (1 / 100 : ℝ) := by
  obtain ⟨τe₀, hτ, hglob⟩ := h_global_operator_norm_and_square_integral Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cg, hCg, Ng, hg⟩ := hglob τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨D, hD, N, ht⟩ := h_wide_ball_operator_tail δ M c₀ K K' hδ hc₀ hc₁
    Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨c, hc, _, _, _, _, _, _, Ns, hscale⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  obtain ⟨Nj, hNj⟩ := Auxiliary269.exists_entryJ_small hc₀ (η := 1) one_pos
  let R := max D 2
  let C₀ := (Cg + 1) * R ^ (m-2)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀, C₀ * (c ^ 4)⁻¹, by positivity, max (max N Ng) (max Ns (max Nj 1)), ?_⟩
  intro L hL T hstand β hb hs hT Sh prob Z term block lam Ω cap good mark wordTerm tr
    a b J test n _ hn hrank hJ _ htest hout p H bound
  simp only [max_le_iff] at hL
  obtain ⟨⟨hN, hNg⟩, hNs, hNjL, hL₁⟩ := hL
  have hB := hg L hNg T hstand β hb hs hT
  obtain ⟨history, -, -, -, ho, -, -, hcyc⟩ := hstand
  have hc' : EntryCycleProfiles Klook 0 Cprofile Cmark Cform L := by
    intro b hb hs he
    obtain ⟨a, b, c, d, e, f, g, h⟩ := hcyc b hb hs he
    exact ⟨a, b, c, d, e, f, g, fun i hi => h i (hi.trans (Nat.zero_le profileOrder))⟩
  obtain ⟨hβhalf, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL₁ history hb hs hT
  have hlam₀ : 0 < lam := (Auxiliary269.stopped_facts hL₁ hb hβhalf).2.1
  have hlam₁ : lam ≤ 1 := hlam.trans (hNj L hNjL hL₁)
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hβhalf)
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [Auxiliary269.one_le_entryS0 hL₁, hs]
  have hG := ((hscale L hNs T history).2.2 β hb hhalf hT).2.2.2.1
  have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
  have hgood (A : Shape) (z : Site) : good (shiftShape A z).val ↔ good A.val := by
    simp only [good, shiftShape, Finset.coe_vadd_finset, boundaryOverlapWeight, translationClass_vadd]
  have hw (θ : Freq) : wordTerm (H θ) =
      fun A : Fin m → Shape => ∏ j, (shapeWeight L β (A j) : ℂ) *
        cappedWord L β cap (fun C => good C.val) a b test θ j (A j) (A (j+1)) := by
    funext A
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [H, cappedWord, sandwich, capWeight_cast, cappedBlock_eq hL₁ hb _ _ _ (htest j),
      shapeWeight, Auxiliary1034.prob, prob, block, term, mark, Z]
  have hp : 352 ≤ p := (ordinary_count a b J hrank hJ).1
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro θ
    rw [hw θ]
    exact (capped_word_estimate hL₁ hβ₀ hb hcap (fun C => good C.val) hgood a b J test
      hrank hJ htest hout θ).2.1
  · have hE : MeasurableSet {θ | Ω < torusFreqNorm θ * corrLength L β} :=
      measurableSet_lt measurable_const (by unfold torusFreqNorm; fun_prop)
    have hglobal (θ : Freq) : F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ ENNReal.ofReal R :=
      (hB.1 θ).trans ((show (33 / 32 : ℝ≥0∞) ≤ ENNReal.ofReal 2 from by
        rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from ENNReal.ofReal_natCast 2]
        exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).2 (by norm_num)).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    have hIt : (∫⁻ θ, kernelEnergy (shapeWeight L β) (ordinaryBlock L β θ) ∂nuMeasure L β) ≤
        ENNReal.ofReal (Cg / flowG L β ^ 4) := by
      simp_rw [ordinaryEnergy_eq hL₁ hb]
      exact hB.2
    have ht' := ht L hN T history ho hc' β hb hs hT
    have inc : ENNReal.ofReal (D * lam ^ (1 / 288 : ℝ)) ≤ ENNReal.ofReal (R * lam ^ (1 / 288 : ℝ)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    simpa only [tr, hw, C₀, bound] using
      exterior_integral hL₁ hβ₀ hb hcap (fun C => good C.val) hgood a b J test hrank hJ htest hout
        _ hE hR.le hlam₀ hlam₁ hCg.le hglobal (Y := 1) zero_le_one ∅ (by simp)
        (fun θ hθ _ => (ht' θ (by rw [← neg_div]; exact hθ)).trans inc) hIt
  · dsimp only [bound]
    rw [mul_assoc, mul_assoc, ← mul_assoc (cap ^ n)]
    exact (mul_le_mul_of_nonneg_left (scale_gain hlam₀ hlam₁ hc hG hp hn) hC₀.le).trans_eq
      (by dsimp only [C₀]; ring)

end Z6.Auxiliary2975.CappedAlternatingTraceExterior

end
