module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import Z6.Proofs.MixedContactMassIncrementAux

/-!
# Mixed contact mass increment

The two earlier path series bound the mixed mass. The equal-time boundary form supplies the mass
to subtract.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary149

private theorem anchored_block_mass {L : ℕ} {t : ℝ≥0} (hL : 1 ≤ L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (a : Auxiliary77.Shape → Auxiliary77.Site)
    (M : Auxiliary77.Shape → Auxiliary77.Shape → ℂ)
    (hM : ∀ A B, M A B =
      (∑' z : Auxiliary77.Site, mFourier z (0 : UnitAddTorus (Fin 6)) *
        markedContactKernel L t (fun _ _ _ _ => 1) A.1 (Auxiliary77.shift B z).1) /
        ((chiReal L t * A.1.card * B.1.card : ℝ) : ℂ)) :
    let S := ∑' A : Auxiliary77.Shape, ∑' B : Auxiliary77.Shape, ENNReal.ofReal
      (Auxiliary77.weight L t a A * Auxiliary77.weight L t a B * (M A B).re)
    S.toReal = flowG L t ^ 2 *
      (volumeBiasedComplex L t (fun _ A => Auxiliary93.block L t (fun _ => 1) A)).re := by
  classical
  let row := Auxiliary93.blockRow L t (fun _ => 1)
  let Q (A B : Finset Auxiliary77.Site) := (row A B).re
  let Z (A B : Finset Auxiliary77.Site) := ENNReal.ofReal (Q A B)
  let V (A : Finset Auxiliary77.Site) := volumeBiased L t (finLift (Z A))
  let E := finLift V
  let G := flowG L t
  have hG : 0 < G := Auxiliary243.flowG_pos hL ht
  have hχ := chiReal_pos (L := L) (β := t) (by simpa using ht)
  have hval (A B : Finset Auxiliary77.Site) : row A B =
      ((∑' z : Auxiliary77.Site, (Auxiliary93.kernel L t A (B.image (· + z))).toReal) /
        (G ^ 2 * chiReal L t * A.card * B.card) : ℝ) := by
    simp only [row, Auxiliary93.blockRow, mul_one, Complex.ofReal_div, Complex.ofReal_tsum]
    rfl
  have hR (A B : Finset Auxiliary77.Site) : row A B = (Q A B : ℂ) := by
    change row A B = ((row A B).re : ℂ)
    rw [hval, Complex.ofReal_re]
  have hQ (A B : Finset Auxiliary77.Site) : 0 ≤ Q A B := by
    change 0 ≤ (row A B).re
    rw [hval, Complex.ofReal_re]
    exact div_nonneg (tsum_nonneg fun _ => ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg G) hχ.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hzero (z : Auxiliary77.Site) : mFourier z (0 : UnitAddTorus (Fin 6)) = 1 := by simp [mFourier]
  have hImage (B : Auxiliary77.Shape) (z : Auxiliary77.Site) : (Auxiliary77.shift B z).1 = B.1.image (· + z) := by
    simp [Auxiliary77.shift, Finset.map_eq_image]
  have hkernel (A B : Auxiliary77.Shape) : row A.1 B.1 = Auxiliary77.kernel L t 0 A B := by
    change Auxiliary93.blockRow L t (fun _ => 1) A.1 B.1 = Auxiliary77.kernel L t 0 A B
    rw [Auxiliary93.blockRow, Auxiliary77.kernel, div_eq_inv_mul]
    simp only [hzero, one_mul]
    congr 1
    refine tsum_congr fun z => ?_
    rw [← hImage B z, mul_one]
    exact congrArg (fun x : ℝ => (x : ℂ))
      (Auxiliary93.kernel_real L t A.1 (Auxiliary77.shift B z).1 A.2 (Auxiliary77.shift B z).2)
  have hshift (A B : Auxiliary77.Shape) (z z' : Auxiliary77.Site) :
      Z (Auxiliary77.shift A z).1 (Auxiliary77.shift B z').1 = Z A.1 B.1 := by
    dsimp only [Z, Q]
    rw [hkernel, hkernel, Auxiliary77.kernel_translate, hzero, one_mul]
  have hbound (A B : Finset Auxiliary77.Site) : Z A B ≤ ENNReal.ofReal (G ^ 2)⁻¹ := by
    have hcov : Auxiliary93.Cov (0 : UnitAddTorus (Fin 6)) (fun _ => 1) := by
      intro A z
      simp [hzero]
    have h := Auxiliary93.blockRow_bound hL ht (fun _ => 1) hcov A B
    have hh : ‖row A B‖ₑ = Z A B := by
      rw [hR, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hQ A B)]
    simpa [row, G, ← hh] using h
  have hVfin (A : Finset Auxiliary77.Site) : V A ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (G ^ 2)⁻¹) ENNReal.ofReal_ne_top ?_
    calc
      _ ≤ volumeBiased L t (fun _ => ENNReal.ofReal (G ^ 2)⁻¹) := by
        refine Auxiliary265.volumeBiased_mono' fun K => ?_
        by_cases hK : K.Finite
        · obtain ⟨B, rfl⟩ := hK.exists_finset_coe
          rw [finLift_coe]
          exact hbound A B
        · simp [finLift, hK]
      _ = _ := by
        rw [show (fun _ : Set Auxiliary77.Site => ENNReal.ofReal (G ^ 2)⁻¹) =
          fun _ => ENNReal.ofReal (G ^ 2)⁻¹ * 1 by simp,
          volumeBiased_const_mul ht, Auxiliary265.volumeBiased_one ht, mul_one]
  have hAvg (A : Auxiliary77.Shape) : V A.1 =
      ∑' B, ENNReal.ofReal (Auxiliary77.weight L t a B) * Z A.1 B.1 := by
    have hh := volumeBiased_shape ht a (finLift (Z A.1)) (fun B => by
      rw [finLift_coe, finLift_coe]
      simpa only [Auxiliary77.shift_zero, Auxiliary77.rep] using hshift A B 0 (-a B))
    simpa only [finLift_coe] using hh.symm
  have hVshift (A : Auxiliary77.Shape) (z : Auxiliary77.Site) : V (Auxiliary77.shift A z).1 = V A.1 := by
    rw [hAvg, hAvg]
    refine tsum_congr fun B => ?_
    rw [← hshift A B z 0, Auxiliary77.shift_zero]
  have hBlock (K : Set Auxiliary77.Site) : Auxiliary93.block L t (fun _ => 1) K = ((E K).toReal : ℂ) := by
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      change Auxiliary93.block L t (fun _ => 1) (A : Set Auxiliary77.Site) = ((finLift V (A : Set Auxiliary77.Site)).toReal : ℂ)
      rw [Auxiliary93.block, finLift_coe, finLift_coe]
      have hh (K : Set Auxiliary77.Site) : finLift (row A) K = ((finLift (Q A) K : ℝ) : ℂ) ∧
          ENNReal.ofReal (finLift (Q A) K) = finLift (Z A) K ∧ 0 ≤ finLift (Q A) K := by
        by_cases hK : K.Finite
        · obtain ⟨B, rfl⟩ := hK.exists_finset_coe
          simp only [finLift_coe]
          exact ⟨hR A B, rfl, hQ A B⟩
        · simp [finLift, hK]
      change (volumeBiasedComplex L t fun _ B => finLift (row A) B) = ((V A).toReal : ℂ)
      rw [show (fun (_ : Bond → Bool) B => finLift (row A) B) =
        (fun _ B => ((finLift (Q A) B : ℝ) : ℂ)) from funext fun _ => funext fun B => (hh B).1,
        volumeBiasedComplex_ofReal, Auxiliary49.volumeBiasedReal_eq_toReal ht _ (fun K => (hh K).2.2),
        show (fun K => ENNReal.ofReal (finLift (Q A) K)) = finLift (Z A) from funext fun K => (hh K).2.1]
    · simp [Auxiliary93.block, E, finLift, hK]
  have hEfin (K : Set Auxiliary77.Site) : E K ≠ ⊤ := by
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      change finLift V (A : Set Auxiliary77.Site) ≠ ⊤
      rw [finLift_coe]
      exact hVfin A
    · simp [E, finLift, hK]
  have hExpect : (volumeBiasedComplex L t (fun _ A => Auxiliary93.block L t (fun _ => 1) A)).re =
      (∑' A : Auxiliary77.Shape, ENNReal.ofReal (Auxiliary77.weight L t a A) * V A.1).toReal := by
    simp_rw [hBlock]
    rw [volumeBiasedComplex_ofReal, Complex.ofReal_re,
      Auxiliary49.volumeBiasedReal_eq_toReal ht _ (fun _ => ENNReal.toReal_nonneg)]
    simp_rw [ENNReal.ofReal_toReal (hEfin _)]
    congr 1
    have hh := volumeBiased_shape ht a E (fun A => by
      dsimp only [E]
      rw [finLift_coe, finLift_coe]
      exact hVshift A (-a A))
    simpa only [E, finLift_coe] using hh.symm
  have hMscale (A B : Auxiliary77.Shape) : (M A B).re = G ^ 2 * Q A.1 B.1 := by
    have hh : M A B = ((G ^ 2 : ℝ) : ℂ) * row A.1 B.1 := by
      rw [hM, hval, Complex.ofReal_div, Complex.ofReal_tsum]
      simp_rw [hzero, one_mul, Auxiliary257.markedContactKernel_one, hImage]
      suffices H : ((G ^ 2 * chiReal L t * (A.1.card : ℝ) * B.1.card : ℝ) : ℂ) =
          ((G ^ 2 : ℝ) : ℂ) * ((chiReal L t * A.1.card * B.1.card : ℝ) : ℂ) by
        rw [H, mul_div_assoc', mul_div_mul_left _ _
          (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hG.ne'))]
        rfl
      push_cast
      ring
    rw [hh, hR, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hmass : (∑' A : Auxiliary77.Shape, ∑' B : Auxiliary77.Shape, ENNReal.ofReal
      (Auxiliary77.weight L t a A * Auxiliary77.weight L t a B * (M A B).re)) =
        ENNReal.ofReal (G ^ 2) * ∑' A : Auxiliary77.Shape, ENNReal.ofReal (Auxiliary77.weight L t a A) * V A.1 := by
    have hw (A : Auxiliary77.Shape) : 0 ≤ Auxiliary77.weight L t a A := ENNReal.toReal_nonneg
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    rw [hAvg, ← mul_assoc, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun B => ?_
    rw [hMscale, ENNReal.ofReal_mul (mul_nonneg (hw A) (hw B)), ENNReal.ofReal_mul (hw A),
      ENNReal.ofReal_mul (sq_nonneg G)]
    unfold Z
    ac_rfl
  dsimp only
  rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg G), hExpect]

set_option linter.unusedVariables false in
theorem mixed_contact_mass_increment_of_inputs
    (h_mixed_contact_path_series_domination : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        open Classical in
        let Site := Fin 6 → ℤ
        let Shape := {A : Finset Site // A.Nonempty}
        let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
        ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
        let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
          if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
        let D (A : Set Site) := finLift (attachRate L βs 1) A
        let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
          rootBracket L βs (fun ω A =>
            ∑' p : cycleTuples (n+1) ω A,
              (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
                (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
            ENNReal.ofReal (cycleUnitT L βs n)
        let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
          ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
        let sprinklingLaw := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
        let occurs (B : Shape) (ω : Bond → Bool) := ∃ x ∈ B.1, cluster ω x = (B.1 : Set Site)
        let hit (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
          let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B.1 ≤ 1 + Real.exp (-h) / 4
          let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
            p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
          ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ Relation.ReflTransGen edge B E
        let part (allGood : Bool) (A C : Shape) (u v : Site) :=
          let good := sprinklingLaw {p | hit A C u v p}
          if allGood then good else twoPointOff L β (A.1 ∪ C.1) u v - good
        let J (A : Shape) (u : Site) := ENNReal.ofReal (attachWeight L A.1 u)
        let db := (β : ℝ≥0∞) - (βs : ℝ≥0∞)
        let upper (allGood : Bool) (A C : Shape) (u v : Site) := ∑' n : ℕ, ∑' B : Fin (n + 1) → Shape,
          let last := B (Fin.last n)
          let H := Finset.univ.biUnion (fun i => (B i).1)
          let admissible (i : Fin (n + 1)) := D (B i).1 ≤ 1 + Real.exp (-h) / 4
          let pathWeight := db ^ n * ∏ i : Fin n, mergeRate L (B i.castSucc).1 (B i.succ).1
          let joint := percolationMeasure L βs {ω | occurs A ω ∧ ∀ i, occurs (B i) ω}
          let endpoint := percolationMeasure L β {ω | ∃ x ∈ C.1, clusterOff H ω x = (C.1 : Set Site)}
          let W := mergeRate L last.1 C.1
          if Function.Injective B ∧ Disjoint H (A.1 ∪ C.1) ∧ u ∈ (B 0).1 ∧
              (∀ i : Fin n, admissible i.castSucc) then
            J A u * pathWeight * joint * endpoint * J C v *
            (if allGood then
              if admissible (Fin.last n) ∧ v ∈ last.1 then
                ENNReal.ofReal (1 - Real.exp (-(db * W).toReal)) / (db * W) else 0
             else if ¬admissible (Fin.last n) then futureJoinProb L βs β last.1 v else 0)
          else 0
        let total (allGood : Bool) := ∑' A : Shape, ∑' C : Shape, ENNReal.ofReal (w βs A * w β C) *
          (∑' z : Site, ∑' u : Site, ∑' v : Site, J A u * J (shift C z) v * part allGood A (shift C z) u v) /
          ENNReal.ofReal (chiReal L β * A.1.card * C.1.card)
        let ϑ := Real.exp (-h)
        let Gs := flowG L βs
        let y := chiReal L βs
        let Gbar := (1 - ϑ) / (db.toReal * y)
        let r := ENNReal.ofReal (db.toReal * Gs * y)
        let F := finLift fun A => (seedSpatialMoment L βs β 0 A).toReal
        let U (A : Set Site) := (F A - ϑ) / (1 - ϑ)
        (∀ (ok : Bool) (A C : Shape) (u v : Site),
          percolationMeasure L βs {ω | occurs A ω} * percolationMeasure L β {ω | occurs C ω} *
            J A u * J C v * part ok A C u v ≤ upper ok A C u v) ∧
        total true ≤ ENNReal.ofReal (Gs * Gbar * ϑ) * ∑' m : ℕ, r ^ m *
          mass (m+1) (fun p => if prefixOK p (m+1) then ENNReal.ofReal (U (p (Fin.last (m+1)))) else 0) ∧
        total false ≤ ENNReal.ofReal Gs * ∑' m : ℕ, r ^ m * mass (m+1) (fun p =>
          let last := p (Fin.last (m+1))
          if prefixOK p m ∧ 1 + ϑ / 4 < D last then ENNReal.ofReal (F last) else 0))
    (h_peeling_actual_contact_paths : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        open Classical in
        let Site := Fin 6 → ℤ
        let D (A : Set Site) := finLift (attachRate L βs 1) A
        let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
          rootBracket L βs (fun ω A =>
            ∑' p : cycleTuples (n+1) ω A,
              (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
                (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
            ENNReal.ofReal (cycleUnitT L βs n)
        let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
          ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
        ∀ n : ℕ, 1 ≤ n → ∀ f : Set Site → ℝ≥0∞,
          (∀ (x : Site) A, f ((· + x) '' A) = f A) →
          mass n (fun p => if prefixOK p (n - 1) then f (p (Fin.last n)) else 0) ≤
            ENNReal.ofReal ((1 + Real.exp (-h) / 4) ^ (n - 1)) *
              volumeBiased L βs (fun A => ENNReal.ofReal (D A) * f A) ∧
          mass n (fun p => if prefixOK p n then 1 else 0) ≤ ENNReal.ofReal
            (1 + C * Real.sqrt d * ∑ j ∈ Finset.range (n - 1), (1 + Real.exp (-h) / 4) ^ j))
    (h_mixed_window_future_volume_estimates : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        let ϑ := Real.exp (-h)
        let q := 1 + ϑ / 4
        let G := flowG L β
        let D := attachRate L βs 1
        let F A := (seedSpatialMoment L βs β 0 A).toReal
        let U A := (F A - ϑ) / (1 - ϑ)
        let E (f : Finset (Fin 6 → ℤ) → ℝ) := volumeBiased L βs (finLift fun A => ENNReal.ofReal (f A))
        E (fun A => D A * |U A - 1|) ≤ ENNReal.ofReal (C * (1 + h) * Real.sqrt d) ∧
        E (fun A => if q < D A then D A * F A else 0) ≤
          ENNReal.ofReal (C * (d / ϑ ^ 2 + h * d / (ϑ * Real.sqrt G))) ∧
        E (fun A => if q < D A then D A + D A ^ 2 else 0) ≤ ENNReal.ofReal (C * d / ϑ ^ 2))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (h_contact_operator_boundary_form : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
    (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤),
        let G := flowG L β
        let χ := chiReal L β
        let kernel (A B : Finset (Fin 6 → ℤ)) :=
          ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
            ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
              ENNReal.ofReal (attachWeight L B v)
        let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
          ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
        let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
          (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
        let 𝓑 := finLift fun A =>
          volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
        let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
        let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
        let diff (A : Set (Fin 6 → ℤ)) :=
          conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
        let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
          (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
        let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
            (ω : Bond → Bool) (B : clustersOff A ω) :=
          (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
            ((mergeRate L A B).toReal : ℂ) * g B
        (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
        (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
          ∀ A : Finset (Fin 6 → ℤ),
            (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
            Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
        (∀ A : Finset (Fin 6 → ℤ),
          Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
        Integrable (weighted diff) (percolationMeasure L β) ∧
        Integrable integrand (boundaryMeasure L β) ∧
        (volumeBiasedComplex L β (fun _ A => diff A) =
          ∫ q, integrand q ∂boundaryMeasure L β) ∧
        boundaryMass L β =
          ∫⁻ q, ENNReal.ofReal (boundaryWeight q) ∂boundaryMeasure L β)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
    let ϑ := Real.exp (-h)
    let G := flowG L β
    S βs β < ⊤ ∧ S β β < ⊤ ∧ boundaryMass L β < ⊤ ∧
    max ((S βs β).toReal - (S β β).toReal) 0 / G ^ 3 ≤
      C * ((boundaryMass L β).toReal / G + (1 + h) * Real.sqrt d / (G * ϑ) +
        d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2)) := by
  classical
  obtain ⟨Np, hp⟩ := h_mixed_contact_path_series_domination δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cp, hCp, Nq, hq⟩ := h_peeling_actual_contact_paths δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cf, hCf, Nf, hf⟩ := h_mixed_window_future_volume_estimates δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, _, Ct, _, Cw, hCw, Ca, _, Nw, hw⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  clear h_mixed_contact_path_series_domination h_peeling_actual_contact_paths
    h_mixed_window_future_volume_estimates h_stopped_scale_window
  obtain ⟨η, hη, hηbound⟩ := small_window_error Cw hCw
  obtain ⟨N₀, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ hη
  let C := 1 + 48 * Cw + 16 * Cp + 8 * Cf
  let N := max (max Np Nq) (max (max Nf Nw) (max N₀ 1))
  refine ⟨C, by dsimp [C]; positivity, N, ?_⟩
  intro L hN T H s t hst ht ht₀ htT h d hlog Site Shape shift term mixed a ha w S θ G
  have hL : 1 ≤ L := by omega
  have hNp : Np ≤ L := by omega
  have hNq : Nq ≤ L := by omega
  have hNf : Nf ≤ L := by omega
  have hNw : Nw ≤ L := by omega
  have hN₀ : N₀ ≤ L := by omega
  have hsub {b : ℝ≥0} (hb : b ≤ t) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt ht
  have hs := hsub hst.le
  have htime {b b' : ℝ≥0} (hb : b ≤ b') (hbt : b' ≤ t) : flowTime L b ≤ flowTime L b' :=
    Auxiliary269.time_mono hb (susceptibility_lt_top (hsub hbt)).ne
  have hh : 0 ≤ h := sub_nonneg.mpr (htime hst.le le_rfl)
  have hwindow := (hw L hNw T H).2
  obtain ⟨-, -, -, hclose, v, hv, hv₀, hvtime⟩ := hwindow.1 t ht ht₀ htT
  have hs₀ : entryS0 L / 2 ≤ flowTime L s := by linarith only [hv₀, hvtime, hlog]
  have hspos : 0 < s := by
    have hl := (hwindow.2 s hs hs₀ ((htime hst.le le_rfl).trans htT)).1
    exact_mod_cast (show (0 : ℝ) < s by linarith only [hl])
  have hG : 0 < G := Auxiliary243.flowG_pos hL ht
  have hd : 0 < d := flowLambda_pos hL (by exact_mod_cast hspos.trans hst)
    (by simpa using ht)
  have hdη : d ≤ η := (Auxiliary269.lambda_le_of_stopped hL H ht ht₀ htT).2.trans
    (hsmall L hN₀ hL)
  have hθ : 0 < θ := Real.exp_pos _
  have hθd : Real.sqrt d ≤ θ := by
    have hex : Real.exp (-(Real.log (1 / d) / 2)) = Real.sqrt d := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd, Real.log_div one_ne_zero hd.ne', Real.log_one]
      congr 1
      ring
    rw [← hex]
    exact Real.exp_le_exp.mpr (neg_le_neg hlog)
  let e := Cw * d * Real.log (1 / d)
  obtain ⟨he, heθ, heD⟩ := hηbound d θ hd hdη hθd
  obtain ⟨b, hb, hmean⟩ := clock_mean_value hL hst hspos ht
  let y := chiReal L s
  let Gs := flowG L s
  let Gm := flowG L b
  let Δ := (t : ℝ) - s
  change 1 - θ = Δ * y * Gm at hmean
  have hGs : 0 < Gs := Auxiliary243.flowG_pos hL hs
  have hGm : 0 < Gm := Auxiliary243.flowG_pos hL (hsub hb.2)
  have hy : 0 < y := chiReal_pos (by simpa using hs)
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hθ₁ : θ < 1 := by linarith only [hmean, mul_pos (mul_pos hΔ hy) hGm]
  have hcloseG (b' : ℝ≥0) (hb' : b' ∈ Icc s t) : |flowG L b' / G - 1| ≤ e := by
    refine (hclose b' hb'.2 ?_).2.1
    have htb := htime hb'.1 hb'.2
    linarith only [htb, hlog]
  have hGsclose := hcloseG s ⟨le_rfl, hst.le⟩
  have hGmclose := hcloseG b hb
  clear hcloseG hclose hw hwindow hv hv₀ hvtime htime hb hsub hsmall hηbound
  change 0 ≤ e at he
  change e ≤ θ / 16 at heθ
  change e ≤ 4 * Cw * Real.sqrt d at heD
  have hGstwice : Gs ≤ 2 * G := by
    apply (div_le_iff₀ hG).mp
    have h := (abs_le.mp hGsclose).2
    linarith only [h, heθ, hθ₁]
  let r := Δ * Gs * y
  let q := 1 + θ / 4
  have hdb : ((t : ℝ≥0∞) - (s : ℝ≥0∞)).toReal = Δ := by
    rw [ENNReal.toReal_sub_of_le (ENNReal.coe_le_coe.mpr hst.le) ENNReal.coe_ne_top]
    rfl
  have hbar : (1 - θ) / (Δ * y) = Gm := by rw [hmean]; field_simp
  have hrEq : r = (1 - θ) * (Gs / Gm) := by
    rw [hmean]
    dsimp [r]
    field_simp
  obtain ⟨hr, hgap, hgapq, hprod, hbase⟩ :=
    window_prefactor hG hGs hGm hθ hθ₁ he heθ hGsclose hGmclose hrEq
  change θ / 2 ≤ 1 - r*q at hgapq
  have hr₁ : r < 1 := by linarith only [hgap, hθ]
  have hrq : r * q < 1 := by linarith only [hgapq, hθ]
  have hq₁ : 1 ≤ q := by dsimp [q]; linarith
  have hθle : θ ≤ 1 := hθ₁.le
  have hw₀ (u : ℝ≥0) (B : Shape) : 0 ≤ w u B := ENNReal.toReal_nonneg
  have hrow (A B : Shape) := mixed_zero L ht A B
  have hM (A B : Shape) : (mixed t 0 A B).re =
      ((∑' z : Site, Auxiliary93.kernel L t A.1 (shift B z).1) /
        ENNReal.ofReal (chiReal L t * A.1.card * B.1.card)).toReal := by
    dsimp only [mixed, term, shift]
    simpa only [Auxiliary77.shift, Complex.ofReal_re] using congrArg Complex.re (hrow A B).2
  have hSfin (u : ℝ≥0) (hu : (u : ℝ≥0∞) < criticalIntensity L) : S u t < ⊤ :=
    (mixed_mass_finite hL hu ht a (fun A B => (mixed t 0 A B).re) hM).trans_lt ENNReal.one_lt_top
  let D := finLift (attachRate L s 1)
  let F := finLift (fun A => (seedSpatialMoment L s t 0 A).toReal)
  let U (A : Set Site) := (F A - θ) / (1 - θ)
  let prefixOK {n : ℕ} (p : Fin (n+1) → Set Site) (j : ℕ) :=
    ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
  let good (A B : Shape) (u v : Site) :=
    (percolationMeasure L s).prod (percolationMeasure L (t - s)) {p |
      let live (C : Shape) := (C.1 : Set Site) ∈ clustersOff (A.1 ∪ B.1) p.1 ∧ D C.1 ≤ q
      let edge (C E : Shape) := live C ∧ live E ∧ ∃ x ∈ C.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ C E : Shape, u ∈ C.1 ∧ v ∈ E.1 ∧ live C ∧ live E ∧ Relation.ReflTransGen edge C E}
  let bad (A B : Shape) (u v : Site) := twoPointOff L t (A.1 ∪ B.1) u v - good A B u v
  let total (P : Shape → Shape → Site → Site → ℝ≥0∞) :=
    ∑' A : Shape, ∑' B : Shape, ENNReal.ofReal (w s A * w t B) *
      (∑' z : Site, ∑' u : Site, ∑' v : Site, ENNReal.ofReal (attachWeight L A.1 u) *
        ENNReal.ofReal (attachWeight L (shift B z).1 v) * P A (shift B z) u v) /
      ENNReal.ofReal (chiReal L t * A.1.card * B.1.card)
  have hsplit (A B : Shape) (u v : Site) :
      good A B u v + bad A B u v = twoPointOff L t (A.1 ∪ B.1) u v :=
    good_add_bad hst.le (A.1 ∪ B.1) u v
      (fun p C => (C.1 : Set Site) ∈ clustersOff (A.1 ∪ B.1) p.1 ∧ D C.1 ≤ q)
      (fun _ _ h => h.1)
  have hStotal : S s t = total good + total bad := by
    dsimp only [S, total]
    rw [← tsum_add]
    refine tsum_congr fun A => ?_
    rw [← tsum_add]
    refine tsum_congr fun B => ?_
    have hrowFin : ((∑' z : Site, Auxiliary93.kernel L t A.1 (shift B z).1) /
        ENNReal.ofReal (chiReal L t * A.1.card * B.1.card)) ≠ ⊤ := (hrow A B).1
    rw [hM A B, ENNReal.ofReal_mul (mul_nonneg (hw₀ s A) (hw₀ t B)),
      ENNReal.ofReal_toReal hrowFin, ← ENNReal.add_div, ← mul_add, ← mul_div_assoc]
    congr 2
    simp_rw [← tsum_add, ← mul_add, hsplit, Auxiliary93.kernel]
    refine tsum_congr fun z => tsum_congr fun u => tsum_congr fun v => ?_
    exact mul_right_comm _ _ _
  let mGood (m : ℕ) := pathMass L s (m+1) (fun p =>
    if prefixOK p (m+1) then ENNReal.ofReal (U (p (Fin.last (m+1)))) else 0)
  let mBad (m : ℕ) := pathMass L s (m+1) (fun p =>
    let last := p (Fin.last (m+1))
    if prefixOK p m ∧ q < D last then ENNReal.ofReal (F last) else 0)
  obtain ⟨-, hpg, hpb⟩ := hp L hNp T H s t hst ht ht₀ htT hlog a ha
  have hgood : total good ≤ ENNReal.ofReal (Gs * Gm * θ) *
      ∑' m, ENNReal.ofReal r ^ m * mGood m := by
    dsimp only at hpg
    rw [hdb, hbar] at hpg
    exact hpg
  have hbad : total bad ≤ ENNReal.ofReal Gs *
      ∑' m, ENNReal.ofReal r ^ m * mBad m := by
    dsimp only at hpb
    rw [hdb] at hpb
    exact hpb
  clear hpg hpb hp
  let x := 4 * Cp * Real.sqrt d / θ + Cf * (1 + h) * Real.sqrt d
  let Y := Cf * (d / θ ^ 2 + h * d / (θ * Real.sqrt G))
  let f (A : Set Site) := ENNReal.ofReal |U A - 1|
  let g (A : Set Site) := if q < D A then ENNReal.ofReal (F A) else 0
  have hσ (z : Site) (A : Set Site) : F ((· + z) '' A) = F A :=
    finLift_translate _ (fun A z => by rw [seed_zero_shift]) z A
  have hDcov (z : Site) (A : Set Site) : D ((· + z) '' A) = D A :=
    finLift_translate _ (attach_one_shift L s) z A
  have hfcov (z : Site) (A : Set Site) : f ((· + z) '' A) = f A := by
    dsimp only [f, U]
    rw [hσ z A]
  have hgcov (z : Site) (A : Set Site) : g ((· + z) '' A) = g A := by
    dsimp only [g]
    rw [hDcov z A, hσ z A]
  obtain ⟨hf₀, hg₀, -⟩ := hf L hNf T H s t hst ht ht₀ htT hlog
  have hDrate (A : Finset Site) : 0 ≤ attachRate L s 1 A := by
    exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hGs.le (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
  have hfE : volumeBiased L s (fun A => ENNReal.ofReal (D A) * f A) ≤
      ENNReal.ofReal (Cf * (1 + h) * Real.sqrt d) := by
    refine le_trans (le_of_eq ?_) hf₀
    congr 1
    funext A
    by_cases hA : A.Finite
    · obtain ⟨K, rfl⟩ := hA.exists_finset_coe
      simp only [f, U, F, D, θ, h, finLift_coe, ENNReal.ofReal_mul (hDrate K)]
    · simp [D, finLift, hA]
  have hgE : volumeBiased L s (fun A => ENNReal.ofReal (D A) * g A) ≤ ENNReal.ofReal Y := by
    refine le_trans (le_of_eq ?_) hg₀
    congr 1
    funext A
    by_cases hA : A.Finite
    · obtain ⟨K, rfl⟩ := hA.exists_finset_coe
      simp only [g, F, D, finLift_coe]
      split_ifs <;> simp [ENNReal.ofReal_mul (hDrate K)]
    · simp [D, finLift, hA]
  have hpeel := hq L hNq T H s t hst ht ht₀ htT hlog
  have hMg (m : ℕ) : mGood m ≤ ENNReal.ofReal (1 + x * q ^ m) := by
    obtain ⟨hEnd, hFull⟩ := hpeel (m+1) (by omega) f hfcov
    simp only [Nat.add_sub_cancel] at hEnd hFull
    have hbnd := path_good_bound hs (m+1) (fun p => prefixOK p (m+1))
      (fun p => prefixOK p m)
      (fun p hp i hi hj => hp i hi (hj.trans (Nat.le_succ _))) U
    have hgeom : ∑ j ∈ Finset.range m, q ^ j ≤ 4 * q ^ m / θ := by
      rw [geom_sum_eq (ne_of_gt (by dsimp [q]; linarith)), div_le_iff₀ (by dsimp [q]; linarith)]
      rw [show q - 1 = θ / 4 from by dsimp [q]; ring]
      calc
        q ^ m - 1 ≤ q ^ m := sub_le_self _ zero_le_one
        _ = _ := by field_simp
    have hpow : 0 ≤ q ^ m := pow_nonneg (zero_le_one.trans hq₁) m
    have hFull' : pathMass L s (m+1) (fun p => if prefixOK p (m+1) then 1 else 0) ≤
        ENNReal.ofReal (1 + Cp * Real.sqrt d * ∑ j ∈ Finset.range m, q ^ j) := hFull
    have hEnd' : pathMass L s (m+1)
        (fun p => if prefixOK p m then f (p (Fin.last (m+1))) else 0) ≤
        ENNReal.ofReal (q ^ m * (Cf * (1 + h) * Real.sqrt d)) :=
      hEnd.trans ((mul_le_mul_right hfE _).trans_eq (by rw [← ENNReal.ofReal_mul hpow]))
    refine le_trans ?_ ((add_le_add hFull' hEnd').trans ?_)
    · refine le_trans ?_ (hbnd.trans (add_le_add ?_ ?_))
      · dsimp only [mGood]
        apply path_mono
        intro p
        by_cases hp : prefixOK p (m+1) <;> simp only [hp, ite_true, ite_false, le_refl]
      · apply path_mono
        intro p
        by_cases hp : prefixOK p (m+1) <;> simp only [hp, ite_true, ite_false, le_refl]
      · apply path_mono
        intro p
        by_cases hp : prefixOK p m <;> simp only [hp, ite_true, ite_false, f, le_refl]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 1 + Cp * Real.sqrt d * (4 * q ^ m / θ) +
          q ^ m * (Cf * (1 + h) * Real.sqrt d) := by gcongr
      _ = _ := by dsimp [x]; ring
  have hMb (m : ℕ) : mBad m ≤ ENNReal.ofReal (Y * q ^ m) := by
    have hEnd := (hpeel (m+1) (by omega) g hgcov).1
    simp only [Nat.add_sub_cancel] at hEnd
    have hb' : mBad m ≤ ENNReal.ofReal (q ^ m) *
        volumeBiased L s (fun A => ENNReal.ofReal (D A) * g A) := by
      have hEnd' : pathMass L s (m+1) (fun p => if prefixOK p m then g (p (Fin.last (m+1))) else 0) ≤
          ENNReal.ofReal (q ^ m) * volumeBiased L s (fun A => ENNReal.ofReal (D A) * g A) := hEnd
      refine le_trans ?_ hEnd'
      dsimp only [mBad]
      apply path_mono
      intro p
      by_cases hp : prefixOK p m
      · simp [g, hp]
      · simp [hp]
    exact hb'.trans ((mul_le_mul_right hgE _).trans_eq (by
      rw [← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hq₁) _), mul_comm]))
  let Xerr := G ^ 2 * ((1 + h) * Real.sqrt d / θ)
  let Yerr := G * (d / θ ^ 3 + h * d / (θ ^ 2 * Real.sqrt G))
  have hXerr : 0 ≤ Xerr := by dsimp [Xerr]; positivity
  have hYerr : 0 ≤ Yerr := by dsimp [Yerr]; positivity
  have hmass : (S s t).toReal ≤ G ^ 2 + (C - 1) * (Xerr + Yerr) :=
    scalar_series_mass_bound hG hGs hGm hθ hθle hh hd.le hCw hCp hCf hr hr₁
      hGstwice hprod hbase heD hStotal hgapq hgood hbad hMg hMb
  let f₁ : Set Site → ℂ := fun _ => 1
  have hzero (z : Site) : mFourier z (0 : UnitAddTorus (Fin 6)) = 1 := by simp [mFourier]
  have hf₁ (z : Site) (A : Set Site) : f₁ ((· + z) '' A) = mFourier z 0 * f₁ A := by
    simp [f₁, hzero]
  have hf₁₂ : volumeBiased L t (fun A => (‖f₁ A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    simp [f₁, Auxiliary265.volumeBiased_one ht]
  obtain ⟨-, -, -, hDiffInt, hBoundInt, hForm, hBoundary⟩ :=
    h_contact_operator_boundary_form L hL t ht 0 f₁ hf₁ hf₁₂
  let W (p : Finset Site × Set Site × Set Site) :=
    1 - Real.exp (-((t : ℝ) * (mergeRate L p.1 (p.2.1 ∩ p.2.2)).toReal))
  have hW₀ (p : Finset Site × Set Site × Set Site) : 0 ≤ W p :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hWInt : Integrable (fun p => (W p : ℂ)) (boundaryMeasure L t) := by
    simpa only [f₁, map_one, one_mul, W] using hBoundInt
  have hWReal : Integrable W (boundaryMeasure L t) := by
    simpa using hWInt.re
  change boundaryMass L t = ∫⁻ p, ENNReal.ofReal (W p) ∂boundaryMeasure L t at hBoundary
  have hBoundaryFin : boundaryMass L t < ⊤ := by
    rw [hBoundary]
    simpa only [Real.eNorm_of_nonneg (hW₀ _)] using
      (hasFiniteIntegral_iff_eNorm.mp hWReal.hasFiniteIntegral)
  have hBoundaryInt : (∫ p, (W p : ℂ) ∂boundaryMeasure L t) =
      (boundaryMass L t).toReal := by
    rw [integral_complex_ofReal, hBoundary,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW₀) hWReal.aestronglyMeasurable]
  let TT := contactOperator L t (contactOperator L t f₁)
  let block := Auxiliary93.block L t f₁
  let wt (F : Set Site → ℂ) (ω : Bond → Bool) :=
    (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
  have hBlockEq : block = finLift (fun A =>
      volumeBiasedComplex L t (fun _ B => finLift (fun B =>
        (∑' z : Auxiliary93.Site, ((Auxiliary93.kernel L t A (B.image (· + z))).toReal : ℂ)) /
          ((G ^ 2 * chiReal L t * A.card * B.card : ℝ) : ℂ)) B)) := by
    dsimp only [block, Auxiliary93.block, f₁]
    refine congrArg finLift (funext fun A => ?_)
    refine congrArg (volumeBiasedComplex L t) (funext fun _ => ?_)
    refine congrArg finLift (funext fun B => ?_)
    simp only [Auxiliary93.blockRow, mul_one, G]
  have hForm' : (volumeBiasedComplex L t (fun _ A => TT A - block A)) =
      (∫ p, (W p : ℂ) ∂boundaryMeasure L t) := by
    rw [hBlockEq]
    simpa only [f₁, hzero, map_one, one_mul, mul_one, TT, Auxiliary93.kernel, W] using hForm
  have hDiffInt' : Integrable (wt (fun A => TT A - block A)) (percolationMeasure L t) := by
    rw [hBlockEq]
    simpa only [f₁, hzero, map_one, one_mul, mul_one, TT, Auxiliary93.kernel, wt] using hDiffInt
  have hTT : Integrable (wt TT) (percolationMeasure L t) := by
    have hf₁norm (A : Set Site) : ‖f₁ A‖ ≤ 1 := by simp [f₁]
    have hTTnorm := Auxiliary417.contactOperator_bound' hL ht (contactOperator L t f₁)
      (Auxiliary417.contactOperator_bound' hL ht f₁ hf₁norm)
    refine ((Auxiliary49.integrable_root_card ht).mul_const (1 * G⁻¹ * G⁻¹)).mono'
      (Auxiliary265.aestronglyMeasurable_comp_cluster ht
        (fun A => (((A.encard : ℝ≥0∞).toReal : ℂ) * TT A))) (ae_of_all _ fun ω => ?_)
    dsimp only [wt]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hTTnorm _) ENNReal.toReal_nonneg
  have hBlockInt : Integrable (wt block) (percolationMeasure L t) := by
    convert hTT.sub hDiffInt' using 1
    funext ω
    dsimp [wt]
    ring
  have hsubForm : (volumeBiasedComplex L t fun _ A => TT A - block A) =
      (volumeBiasedComplex L t fun _ A => TT A) -
        (volumeBiasedComplex L t fun _ A => block A) := by
    unfold volumeBiasedComplex
    rw [← sub_div, ← integral_sub hTT hBlockInt]
    congr 2
    funext ω
    exact mul_sub _ _ _
  have hdiag := anchored_block_mass hL ht a (mixed t 0) (fun _ _ => rfl)
  change (S t t).toReal = G ^ 2 * (volumeBiasedComplex L t fun _ A => block A).re at hdiag
  rw [hsubForm, hBoundaryInt] at hForm'
  have hFormRe := congrArg Complex.re hForm'
  simp only [Complex.sub_re, Complex.ofReal_re] at hFormRe
  have hContact := contact_square_ge_one hL ht
  change 1 ≤ (volumeBiasedComplex L t fun _ A => TT A).re at hContact
  have hdiagLower : G ^ 2 ≤ (S t t).toReal + G ^ 2 * (boundaryMass L t).toReal := by
    rw [hdiag, ← mul_add]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show
      1 ≤ (volumeBiasedComplex L t fun _ A => block A).re + (boundaryMass L t).toReal by
        linarith only [hContact, hFormRe]) (sq_nonneg G)
  refine ⟨hSfin s hs, hSfin t ht, hBoundaryFin, ?_⟩
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith
  have hBoundary₀ : 0 ≤ (boundaryMass L t).toReal := ENNReal.toReal_nonneg
  have htotalBound : max ((S s t).toReal - (S t t).toReal) 0 ≤
      C * (G ^ 2 * (boundaryMass L t).toReal + (Xerr + Yerr)) := by
    refine max_le ?_ (by positivity)
    nlinarith only [hmass, hdiagLower, mul_nonneg (sub_nonneg.mpr hC₁)
      (mul_nonneg (sq_nonneg G) hBoundary₀), hXerr, hYerr]
  apply (div_le_iff₀ (pow_pos hG 3)).mpr
  have hpowG : G ^ (5 / 2 : ℝ) = G ^ 2 * Real.sqrt G := by
    rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hG,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  refine htotalBound.trans_eq ?_
  rw [hpowG]
  dsimp [Xerr, Yerr]
  field_simp
  ring

end Z6

end
