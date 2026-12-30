module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux4
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint.Translation

/-!
# Pivotal tail of exterior root errors

The deficit order and attachment row estimates give the two pointwise bounds in the auxiliary
file. The switching estimate gives positivity of λ, and the stopped window bounds β away from
zero. We prove a weighted version of the two-contact rerooting identity to handle both exterior
moments together, so the unweighted rerooting premise is redundant. The polynomial bound is used
with ε equal to one half, exterior degree two, and collapsed and pivotal degrees s + j + 1 and s +
j + 2, where j is the binomial order n − 1.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary541

namespace Auxiliary541
open Auxiliary538
variable {L : ℕ} {β : ℝ≥0}

private noncomputable def cutoff (L : ℕ) (β : ℝ≥0) (α : ℝ) (j m d : ℕ) :=
  if flowLambda L β ^ (-α) * clockScale L β < (d : ℝ) then
    ENNReal.ofReal (1 + (m : ℝ) / zetaReal L β) *
      (ENNReal.ofReal (switchingFactor L β ^ j) * (d.choose j : ℝ≥0∞))
  else 0

private noncomputable def scale (L : ℕ) (β : ℝ≥0) (α : ℝ) (s j : ℕ) :=
  (flowG L β * chiReal L β) ^ j * flowLambda L β ^ (((s + 2 : ℕ) : ℝ) * α)

private noncomputable def poly (L : ℕ) (β : ℝ≥0) (s j : ℕ) (ω : Ω) (A F : Set Pt)
    (b c : Pt) := Auxiliary530.gfull L β 2 0 (s+j+1) (s+j+2) ω A F b c

private noncomputable def contacts (L : ℕ) (β : ℝ≥0) (s j : ℕ) (ω : Ω) (A F : Set Pt) :=
  ∑' (_ : A) (_ : F) (x : Fin 2 → A) (y : Fin 2 → F),
    (∏ i, ENNReal.ofReal (interaction L ((y i).val - (x i).val))) *
      poly L β s j ω A F (y 0) (y 1)

private noncomputable def raw (L : ℕ) (β : ℝ≥0) (s j : ℕ) :=
  rootBracket L β (fun ω A => ∑' F : {F : Set Pt // F ∈ clusters ω ∧ F ≠ A},
    contacts L β s j ω A F)

private theorem cutoff_le (hg : 0 < flowG L β) (hc : 0 < chiReal L β)
    (hz : 0 < zetaReal L β) (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (α : ℝ) (s j : ℕ) (ω : Ω) {A F : Set Pt} (hA : A.Finite) (hF : F.Finite)
    (hne : F.Nonempty) (b c : Pt) :
    W (zetaReal L β) A * (ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F) *
      finLift (fun S => test (cutoff L β α j) ω S b c) F) ≤
        ENNReal.ofReal (scale L β α s j) * poly L β s j ω A F b c := by
  obtain ⟨U,rfl⟩ := hF.exists_finset_coe
  have hV : normalizedVolume L β U = (U.card : ℝ) / zetaReal L β := by
    simp [normalizedVolume]
  have hn : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.coe_nonempty.mp hne)
  have hu : 0 < normalizedVolume L β U := hV.symm ▸ div_pos hn hz
  have hN : 0 < clockScale L β := div_pos (mul_pos hg hc) ha
  have hZ : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hz.le
  have hw : W (zetaReal L β) A = ENNReal.ofReal (1 + normalizedVolume L β A) := by
    rw [W, ENNReal.ofReal_add zero_le_one hZ, ENNReal.ofReal_one, normalizedVolume,
      ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_toReal (by exact_mod_cast hA.encard_lt_top.ne),
      div_eq_mul_inv]
  let d := pivotalDist ω b c
  rw [finLift_coe, test, cutoff]
  split
  next ht =>
    have hB := mul_pos hg hc
    have he : switchingFactor L β = flowG L β * chiReal L β / clockScale L β := by
      unfold clockScale; field_simp
    have h := scalar_tail hl hu hZ (Nat.cast_nonneg d) hB hN s j (α := α) ht
    rw [← he] at h
    have hd : (d.choose j : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) ^ j) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      exact_mod_cast Nat.choose_le_pow d j
    rw [hw, ← hV]
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hd _) _) _) _).trans ?_
    unfold scale poly Auxiliary530.gfull
    simp only [pow_zero, mul_one]
    rw [← ENNReal.ofReal_mul (pow_nonneg ha.le j),
      ← ENNReal.ofReal_mul (show 0 ≤ 1 + normalizedVolume L β U by positivity),
      ← ENNReal.ofReal_mul (div_nonneg hZ hu.le),
      ← ENNReal.ofReal_mul (show 0 ≤ 1 + normalizedVolume L β A by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  · simp

private theorem contacts_le (hg : 0 < flowG L β) (hc : 0 < chiReal L β)
    (hz : 0 < zetaReal L β) (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (α : ℝ) (s j : ℕ) (ω : Ω) {A F : Set Pt} (hA : A.Finite) (ha' : A.Nonempty)
    (hF : F.Finite) (hne : F.Nonempty) :
    weighted L β (cutoff L β α j) ω A F ≤ ENNReal.ofReal (scale L β α s j) *
      contacts L β s j ω A F := by
  rw [weighted, ← term_eq L β hz _ _ ω A hA ha' F hF hne, contacts]
  simp only [← ENNReal.tsum_mul_left, id_eq]
  refine tsum_le_tsum fun _ => tsum_le_tsum fun _ => tsum_le_tsum fun _ => tsum_le_tsum fun y => ?_
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (scale ..))]
  exact mul_le_mul_right (cutoff_le hg hc hz hl ha α s j ω hA hF hne (y 0) (y 1)) _

private noncomputable def master (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ) :=
  rootBracket L β (fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F, test (cutoff L β α j) ω F b c * hwgt L β F b c)

private theorem master_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β) (α : ℝ) (s j : ℕ) :
    master L β α j ≤ ENNReal.ofReal (scale L β α s j) * raw L β s j := by
  rw [master, transport hβ, raw, rootBracket, rootBracket,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_cluster_finite hβ] with ω hω
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun F => ?_) _
  obtain ⟨x,hx⟩ := F.property.1
  exact contacts_le hg hc hz hl ha α s j ω (hω 0) ⟨0, mem_cluster_self ..⟩ (hx ▸ hω x)
    ⟨x, hx ▸ mem_cluster_self ω x⟩

private noncomputable def tailSum (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ)
    (f : Finset Pt → Pt → Pt → ℝ≥0∞) :=
  rootBracket L β (fun ω => finLift fun F =>
    ENNReal.ofReal (switchingFactor L β ^ j) * ∑ b ∈ F, ∑ c ∈ F,
      if flowLambda L β ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
        ((pivotalDist ω b c).choose j : ℝ≥0∞) * f F b c else 0)

private theorem tail_le (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ) (a : ℝ)
    (f : Finset Pt → Pt → Pt → ℝ≥0∞)
    (hf : ∀ (F : Finset Pt) (b c : Pt), f F b c ≤ ENNReal.ofReal a *
      (ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) * hwgt L β F b c)) :
    tailSum L β α j f ≤ ENNReal.ofReal a * master L β α j := by
  rw [tailSum, master, rootBracket, rootBracket,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  unfold finLift
  split
  · simp only [Finset.mul_sum, test, cutoff]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    split
    · exact (mul_le_mul_right (mul_le_mul_right (hf _ b c) _) _).trans (le_of_eq (by ac_rfl))
    · simp
  · simp

private theorem normalize {G χ l D P C r α : ℝ} (hg : 0 < G) (hc : 0 < χ)
    (hl : 0 < l) (hd : 0 < D) (hp : 0 < P) (hC : D * P ≤ C) (hr : 0 < r)
    (n : ℕ) [NeZero n] (s : ℕ) :
    ENNReal.ofReal (D * χ * r) *
      (ENNReal.ofReal ((G * χ) ^ (n - 1) * l ^ (((s+2 : ℕ) : ℝ) * α)) *
      (ENNReal.ofReal (P * l ^ (1 - (1 / 2 : ℝ))) * ENNReal.ofReal (G ^ 2 * χ ^ 3))) ≤
    ENNReal.ofReal (C * (G ^ (n + 2) * χ ^ (n + 3)) * G⁻¹ *
      l ^ (((s+2 : ℕ) : ℝ) * α + (1 / 2 : ℝ)) * r) := by
  rw [← ENNReal.ofReal_mul (show 0 ≤ P * l ^ (1 - (1/2 : ℝ)) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ (G * χ) ^ (n - 1) * l ^ (((s+2 : ℕ) : ℝ) * α) by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b := D * P * (G ^ (n + 2) * χ ^ (n + 3)) * G⁻¹ *
      l ^ (((s+2 : ℕ) : ℝ) * α + (1 / 2 : ℝ)) * r) (le_of_eq ?_) (by gcongr)
  rw [Real.rpow_add hl, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show n + 2 = (n-1) + 3 by have := NeZero.pos n; omega,
    show n + 3 = (n-1) + 4 by have := NeZero.pos n; omega, pow_add, pow_add, mul_pow]
  field_simp

private noncomputable def targetBound (L : ℕ) (β : ℝ≥0) (n s : ℕ) (α C : ℝ) :=
  C * (flowG L β ^ (n+2) * chiReal L β ^ (n+3)) * (flowG L β)⁻¹ *
    flowLambda L β ^ (((s+2 : ℕ) : ℝ) * α + (1/2 : ℝ))

private theorem bound_all (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (n : ℕ) [NeZero n] (α : ℝ) (s : ℕ) {D P C : ℝ}
    (hd : 0 < D) (hp : 0 < P) (hC : D * P ≤ C)
    (hpoly : raw L β s (n-1) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
      ENNReal.ofReal (P * flowLambda L β ^ (1 - (1 / 2 : ℝ))))
    (r : ℝ) (hr : 0 < r) (f : Finset Pt → Pt → Pt → ℝ≥0∞)
    (hf : ∀ (F : Finset Pt) (b c : Pt), f F b c ≤ ENNReal.ofReal (D * chiReal L β * r) *
      (ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) * hwgt L β F b c)) :
    tailSum L β α (n-1) f ≤ ENNReal.ofReal (targetBound L β n s α C * r) := by
  have hraw := (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp hpoly
  exact (tail_le L β α (n-1) _ f hf).trans
    ((mul_le_mul_right ((master_le hβ hg hc hz hl ha α s (n-1)).trans
      (mul_le_mul_right hraw _)) _).trans (normalize hg hc hl hd hp hC hr n s))

private theorem one_volume (hz : 0 < zetaReal L β) (F : Finset Pt) :
    1 ≤ ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) := by
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  exact le_self_add

private theorem k_majorant (hz : 0 < zetaReal L β) (hc : 0 < chiReal L β)
    {D : ℝ} (hd : 0 < D) (F : Finset Pt) (b c : Pt) :
    ENNReal.ofReal (D * chiReal L β) *
      (Hm L β 3 F b c + ENNReal.ofReal (zetaReal L β) * Hm L β 2 F b c) ≤
    ENNReal.ofReal (D * chiReal L β * zetaReal L β) *
      (ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) * hwgt L β F b c) := by
  rw [ENNReal.ofReal_mul (mul_pos hd hc).le, mul_assoc]
  refine mul_le_mul_right (le_trans (b := ENNReal.ofReal (zetaReal L β) * hwgt L β F b c)
    (le_of_eq ?_) (mul_le_mul_right (le_mul_of_one_le_left' (one_volume hz F)) _)) _
  rw [hwgt, mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hz).ne'
    ENNReal.ofReal_ne_top, one_mul, add_comm]

private theorem h_majorant (hz : 0 < zetaReal L β) (F : Finset Pt) (b c : Pt) :
    Hm L β 2 F b c ≤ ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) * hwgt L β F b c :=
  le_self_add.trans (le_mul_of_one_le_left' (one_volume hz F))

private theorem card_majorant (hz : 0 < zetaReal L β) (hc : 0 < chiReal L β)
    {D : ℝ} (hd : 0 < D) (F : Finset Pt) (b c : Pt) :
    ENNReal.ofReal (F.card : ℝ) * (ENNReal.ofReal (D * chiReal L β) * Hm L β 2 F b c) ≤
    ENNReal.ofReal (D * chiReal L β * zetaReal L β) *
      (ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) * hwgt L β F b c) := by
  rw [mul_left_comm, ENNReal.ofReal_mul (mul_pos hd hc).le, mul_assoc, ← mul_assoc
    (ENNReal.ofReal (zetaReal L β)), ← ENNReal.ofReal_mul hz.le]
  refine mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_self_add) _
  rw [mul_add, mul_one, mul_div_cancel₀ _ hz.ne']
  linarith

end Auxiliary541

set_option linter.unusedVariables false in
/-- The pivotal cutoff is taken on the collapsed cluster. The rerooted measure keeps the inverse
normalized volume of that cluster. The squared exterior root uses the third common-cluster moment
as well as ζ times the second moment. The freely chosen integer s supplies any fixed tail power. -/
theorem deficit_path_exterior_root_pivotal_tail_of_inputs
    (h_exterior_deficits_nonneg_and_domain_order : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U U' : Finset (Fin 6 → ℤ)) (hUU' : U ⊆ U'),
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
    (h_two_contact_rerooting_with_inverse_collapsed_volume : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let G := flowG L β
    let χ := chiReal L β
    let shift (x : Site) (e : Bond) : Bond :=
      ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
    let internal (F : Set Site) (ω : Bond → Bool) :=
      fun e : Bond => if ∀ x ∈ e.val, x ∈ F then ω e else false
    let h (F : Finset Site) (b c : Site) :=
      ∫⁻ ω, ∑' A : clustersOff F ω, (A.val.encard : ℝ≥0∞) ^ 2 *
        (∑' x : A.val, ENNReal.ofReal (interaction L (b - x.val))) *
        (∑' y : A.val, ENNReal.ofReal (interaction L (c - y.val))) ∂percolationMeasure L β
    let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
        (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
          ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A F v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (G ^ 2 * χ ^ 3)
    ∀ Φ : (Bond → Bool) → Finset Site → Site → Site → ℝ≥0∞,
      (∀ F b c, Measurable fun ω => Φ ω F b c) →
      (∀ (ω : Bond → Bool) (F : Finset Site) (b c x : Site),
        Φ (ω ∘ shift (-x)) (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) = Φ ω F b c) →
      rootBracket L β (fun ω => finLift fun F =>
        ∑ b ∈ F, ∑ c ∈ F, h F b c * Φ (internal F ω) F b c) =
      ENNReal.ofReal (G ^ 2 * χ ^ 3) *
        two (fun ω A F _ _ _ y => ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F) *
          finLift (fun S => Φ (internal F ω) S (y 0) (y 1)) F))
    (h_polynomial_tests_of_one_and_two_contacts : ∀ (ε : ℝ) (hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ)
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
    (h_deficit_path_switching_weight_below_pivotal_cap : ∀ (α : ℝ) (hα : 0 < α) (n : ℕ) (_inst : NeZero n)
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
    (h_attachment_row_marginal_and_loss_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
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
    (n : ℕ) [NeZero n] (α : ℝ) (hα : 0 < α) (s : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let N := G ^ (n + 2) * χ ^ (n + 3)
        let tail (test : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω => finLift fun F =>
            ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
              ∑ b ∈ F, ∑ c ∈ F,
                if lam ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * test F b c else 0)
        let h (m : ℕ) (F : Finset Site) (b c : Site) :=
          ∫⁻ ω, ∑' B : clustersOff F ω, (B.val.encard : ℝ≥0∞) ^ m *
            (∑' x : B.val, ENNReal.ofReal (interaction L (b - x.val))) *
            (∑' y : B.val, ENNReal.ofReal (interaction L (c - y.val))) ∂μ
        let Space := EuclideanSpace ℝ (Fin 6)
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let phased (k : Space) (F : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B =>
            let del := (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B F x (-k)) /
              (G * χ * B.card : ℝ)
            ‖(B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
              phasedDeletionIncrement L β F B v k‖) (clusterOff F ω u)
        let H (k : Space) (F : Finset Site) (b c : Site) :=
          G * χ * F18.contactSum L F b c (fun u v =>
            ∫ ω, phased k F u v ω + phased (-k) F v u ω ∂μ)
        let K (F : Finset Site) (b c : Site) :=
          G * χ * F18.rootErrors L β F b c
            (fun B y => |(B.card : ℝ) * contactResidual L β 1 B F *
              momentDeletionIncrement L β F B 2 y|)
            (fun B x => |2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B F *
              momentDeletionIncrement L β F B 1 x| +
              |ζ * B.card * contactResidual L β 2 B F * momentDeletionIncrement L β F B 1 x|)
        let bound := C * N * G⁻¹ * lam ^ ((s + 2 : ℕ) * α + (1 / 2 : ℝ))
        (∀ (ω : Bond → Bool) (b : Site) (c : cluster ω b),
          let Z := normalizedVolume L β (cluster ω b)
          let ratio := (pivotalDist ω b c : ℝ) / clockScale L β
          (lam ^ (-α) < ratio → Z⁻¹ ≤ lam ^ (2 * α) * scaledPivotalRatio L β ω b c ^ 2) ∧
          (if lam ^ (-α) < ratio then (1 : ℝ) else 0) ≤ lam ^ ((s : ℝ) * α) * ratio ^ s) ∧
        (∀ (F : Finset Site) (b c : Site), b ∈ F → c ∈ F →
          ENNReal.ofReal (K F b c) ≤ ENNReal.ofReal (C * χ) *
              (h 3 F b c + ENNReal.ofReal ζ * h 2 F b c) ∧
          ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 → ENNReal.ofReal (H k F b c) ≤
            ENNReal.ofReal (C * χ) * h 2 F b c) ∧
        tail (fun F b c => ENNReal.ofReal (K F b c)) ≤ ENNReal.ofReal (bound * ζ) ∧
        tail (fun F b c => ENNReal.ofReal ((F.card : ℝ) * H 0 F b c)) ≤ ENNReal.ofReal (bound * ζ) ∧
        ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 →
          tail (fun F b c => ENNReal.ofReal (H k F b c)) ≤ ENNReal.ofReal bound := by
  
  have _ := h_two_contact_rerooting_with_inverse_collapsed_volume
  obtain ⟨P,hP,Lp,hp⟩ := h_polynomial_tests_of_one_and_two_contacts (1 / 2) (by norm_num)
    2 0 (s + (n-1) + 1) (s + (n-1) + 2) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨R,hR,hr⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr,hr⟩ := hr δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Ls,hs⟩ := h_deficit_path_switching_weight_below_pivotal_cap α hα n
    inferInstance δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_,_,_,_,_,_,_,_,Lw,hw⟩ := h_stopped_scale_window 0 1 le_rfl zero_lt_one
    δ M c₀ K K' hc₀ hc₀₁
  let D := 8 + 3 * (R+2)
  let C := D + D * P
  have hd : 0 < D := by unfold D; positivity
  have hD : D ≤ C := le_add_of_nonneg_right (mul_pos hd hP).le
  have hC : D * P ≤ C := le_add_of_nonneg_left hd.le
  refine ⟨C, hd.trans_le hD, max 1 (max Lp (max Lr (max Ls Lw))), ?_⟩
  intro L hL T hT β hβ ht hu
  simp only [max_le_iff] at hL
  obtain ⟨hL,hlp,hlr,hls,hlw⟩ := hL
  have ho : Auxiliary541.Order L β := fun F p q x y =>
    ((h_exterior_deficits_nonneg_and_domain_order L β hβ F F (Finset.Subset.refl F)).1
      p q x y).2.2.2.2.2
  have hrow : Row L β R := (hr L hlr T hT β hβ ht hu).2.2
  have hl : 0 < flowLambda L β := (hs L hls T hT β hβ ht hu).1
  have hb := ((hw L hlw T hT).2.2 β hβ (by
    have hn : 0 ≤ entryS0 L := sq_nonneg _
    linarith) hu).1
  have ha := Auxiliary631.switchingFactor_pos hL (show 0 < β by
    exact_mod_cast (show (0 : ℝ) < β by linarith))
  have hg := Auxiliary243.flowG_pos hL hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hc := chiReal_pos hβ'
  have hz := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have htail := bound_all hβ hg hc hz hl ha n α s hd hP hC (hp L hlp T hT β hβ ht hu).1
  have h₁ : 8 ≤ D := by unfold D; linarith
  have h₂ : 3 * (R+2) ≤ D := by unfold D; linarith
  intro Site G χ lam ζ μ N tail h Space θ phased H K₀ bound
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω b c Z ratio
    have hn : 0 < clockScale L β := div_pos (mul_pos hg hc) ha
    have hZ : 0 ≤ Z := div_nonneg ENNReal.toReal_nonneg hz.le
    have hratio : 0 ≤ ratio := div_nonneg (Nat.cast_nonneg _) hn.le
    have eq : scaledPivotalRatio L β ω b c = ratio / Real.sqrt Z := by
      unfold scaledPivotalRatio ratio Z
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [eq]
    exact ratios hl hZ hratio s
  · intro F b c _ _
    exact ⟨boundK hβ hg hz ho hR hrow (h₂.trans hD) F b c,
      boundH hL hβ hg ho (h₁.trans hD) F b c⟩
  · exact htail ζ hz (fun F b c => ENNReal.ofReal (K₀ F b c)) fun F b c =>
      (boundK hβ hg hz ho hR hrow h₂ F b c).trans (k_majorant hz hc hd F b c)
  · refine htail ζ hz (fun F b c => ENNReal.ofReal ((F.card : ℝ) * H 0 F b c)) fun F b c => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (mul_le_mul_right (boundH hL hβ hg ho h₁ F b c 0 (by simp)) _).trans
      (card_majorant hz hc hd F b c)
  · intro k hk
    have hfinal := htail 1 zero_lt_one (fun F b c => ENNReal.ofReal (H k F b c))
      (fun F b c => by
        rw [mul_one]
        exact (boundH hL hβ hg ho h₁ F b c k hk).trans (mul_le_mul_right (h_majorant hz F b c) _))
    rw [mul_one] at hfinal
    exact hfinal

end Z6
