module

import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
public import Mathlib
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux7
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.ShiftedRunFrequencyTailsAlt
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Defs.Sec6
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux8
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux8
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux2
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6
import all Z6.Proofs.LeadingMarkedTraceWord
import Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3

/-!
# Assembly of the model comparison

The continuum tail of the two-frequency model and the final three-term bound.
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Pointwise

namespace Z6.Auxiliary2984.TwoFrequencyMarkedCycleProfile

/-- The continuum model has a uniform tail outside the coefficient ball. -/
theorem model_tail_const (m : ℕ) : ∃ Bt : ℝ, 0 ≤ Bt ∧ ∀ (i : Fin (2*m)), 0 < i.val →
    ∀ v : Vec, ‖v‖ ≤ 1 → ∀ (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ),
    (∀ j ∈ J, Measurable (profile j) ∧ ∀ p, 0 ≤ profile j p ∧ profile j p ≤ 1) →
    ∀ d : ℝ, 0 < d →
    ∫ z in {z : Vec | ‖z‖ ≤ d ^ (-0.000001 : ℝ) / 2}ᶜ, |profilePsi z ^ (2*m-i.val+1) *
      profilePsi (z+v) ^ (i.val+1) * ∏ j ∈ J, profile j z| ∂omegaMeasure ≤
      Bt * d ^ (0.000002 : ℝ) := by
  refine ⟨(2 : ℝ)^(2*m) * 12^4 * Auxiliary2986.LeadingMarkedTraceWord.unitMass * 512,
    by have := Auxiliary2986.LeadingMarkedTraceWord.unitMass_nonneg; positivity, ?_⟩
  intro i hi v hv J profile hp d hd
  have hint := (integrable_profile i hi v J profile hp).integrableOn
    (s := {z : Vec | ‖z‖ ≤ d ^ (-0.000001 : ℝ) / 2}ᶜ)
  have ht := model_tail i hi v hv J profile (fun j hj => (hp j hj).2) hd
  have hset : {p : Vec | d ^ (-0.000001 : ℝ) / 2 < ‖p‖} =
      {z : Vec | ‖z‖ ≤ d ^ (-0.000001 : ℝ) / 2}ᶜ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hset, ← ofReal_integral_norm_eq_lintegral_eNorm hint] at ht
  have hB : 0 ≤ (2 : ℝ)^(2*m) * 12^4 * Auxiliary2986.LeadingMarkedTraceWord.unitMass * 512 * d ^ (0.000002 : ℝ) := by
    have := Auxiliary2986.LeadingMarkedTraceWord.unitMass_nonneg; positivity
  simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff hB).mp ht

/-- Three-term assembly of the normalized trace against the model. -/
theorem split_bound {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) (R : ℝ)
    (hR : R < Real.pi * corrLength L β)
    (f : UnitAddTorus (Fin 6) → ℂ) (hf : Continuous f)
    (F : Vec → ℝ) (hF : Integrable F omegaMeasure) (c : ℝ) (hc : |c| ≤ 1)
    (Bi Be Bt ε x : ℝ) (hBe : 0 ≤ Be) (hBt : 0 ≤ Bt) (hε : 0 ≤ ε) :
    let w := fun θ : UnitAddTorus (Fin 6) => WithLp.toLp 2 (fun i => 2 * Real.pi *
      corrLength L β * ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
    let s := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤ R}
    IntegrableOn (fun θ => F (w θ)) s (nuMeasure L β) →
    (∫ θ in s, ‖f θ - ((c * F (w θ) : ℝ) : ℂ)‖ ∂nuMeasure L β) / continuumC4 ≤ Bi * (ε + x) →
    (∫ θ in sᶜ, ‖f θ‖ ∂nuMeasure L β) / continuumC4 ≤ Be * x →
    ∫ z in {z : Vec | ‖z‖ ≤ R}ᶜ, |F z| ∂omegaMeasure ≤ Bt * x →
    ‖(∫ θ, f θ ∂nuMeasure L β) / (continuumC4 : ℂ) - ((c * ∫ z, F z ∂omegaMeasure : ℝ) : ℂ)‖ ≤
      (Bi + Be + Bt) * (ε + x) := by
  intro w s hFw hI hE hT
  have hfi : Integrable f (nuMeasure L β) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h := model_split hξ R hR f hfi F hF c hFw
  have hTn : 0 ≤ ∫ z in {z : Vec | ‖z‖ ≤ R}ᶜ, |F z| ∂omegaMeasure :=
    integral_nonneg fun _ => abs_nonneg _
  refine h.trans ?_
  have h1 : |c| * ∫ z in {z : Vec | ‖z‖ ≤ R}ᶜ, |F z| ∂omegaMeasure ≤ Bt * x :=
    (mul_le_of_le_one_left hTn hc).trans hT
  have h2 : Be * x ≤ Be * (ε + x) := mul_le_mul_of_nonneg_left (by linarith) hBe
  have h3 : Bt * x ≤ Bt * (ε + x) := mul_le_mul_of_nonneg_left (by linarith) hBt
  nlinarith

theorem sq_smul (L : ℕ) (β : ℝ≥0) (c : ℂ) (g : Set Site → ℂ) :
    volumeBiased L β (fun A => ‖c * g A‖ₑ ^ 2) = ‖c‖ₑ ^ 2 * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2) := by
  rw [← Auxiliary214.volumeBiased_const_mul' L β _ (by simp)]
  congr 1
  funext A
  rw [eNorm_mul, mul_pow]

theorem smul_mem_clusterHilbert {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)} (c : ℂ)
    {g : Set Site → ℂ} (hg : g ∈ clusterHilbert L β θ) :
    (fun A => c * g A) ∈ clusterHilbert L β θ := by
  refine ⟨fun A hA x => by show c * g (x +ᵥ A) = _; rw [hg.1 A hA x]; ring, ?_⟩
  have h := sq_smul L β c g
  simp only [eNorm_eq_nnNorm] at h
  rw [h]
  exact ENNReal.mul_lt_top (by simp) hg.2

/-- An operator-norm bound by a supremum over the unit ball of `clusterHilbert` gives the
quadratic bound on every vector. -/
theorem sq_le_of_op {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}
    (F : (Set Site → ℂ) → Set Site → ℂ)
    (hF : ∀ (c : ℂ) g, F (fun A => c * g A) = fun A => c * F g A) {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (hop : (⨆ (v : clusterHilbert L β θ) (_ : volumeBiased L β (fun A => ‖v.val A‖ₑ ^ 2) ≤ 1),
      (volumeBiased L β (fun A => ‖F v.val A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)) ≤ r)
    (f : Set Site → ℂ) (hf : f ∈ clusterHilbert L β θ) :
    volumeBiased L β (fun A => ‖F f A‖ₑ ^ 2) ≤ r ^ 2 * volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) := by
  let sq := fun g : Set Site → ℂ => volumeBiased L β (fun A => ‖g A‖ₑ ^ 2)
  change sq (F f) ≤ r ^ 2 * sq f
  change (⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1), (sq (F v.val)) ^ (1 / 2 : ℝ)) ≤ r at hop
  have key : ∀ c : ℂ, ‖c‖ₑ ^ 2 * sq f ≤ 1 → ‖c‖ₑ ^ 2 * sq (F f) ≤ r ^ 2 := by
    intro c hc
    have hm := smul_mem_clusterHilbert c hf
    have h1 : sq (fun A => c * f A) ≤ 1 := by rw [show sq _ = _ from sq_smul L β c f]; exact hc
    have h2 := (le_iSup₂ (f := fun (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1) =>
      (sq (F v.val)) ^ (1 / 2 : ℝ)) ⟨_, hm⟩ h1).trans hop
    have h3 : sq (F (fun A => c * f A)) ≤ r ^ 2 := by
      have := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two] at this
    rwa [hF, show sq _ = _ from sq_smul L β c (F f)] at h3
  have hfin : sq f ≠ ⊤ := by
    have := hf.2
    simp only [← eNorm_eq_nnNorm] at this
    exact this.ne
  by_cases h0 : sq f = 0
  · rw [h0, mul_zero, nonpos_iff_eq_zero]
    by_contra hne
    have hr2 : r ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hr
    have h1 := key 1 (by rw [h0, mul_zero]; exact zero_le_one)
    rw [eNorm_one, one_pow, one_mul] at h1
    have hxfin : sq (F f) ≠ ⊤ := ne_top_of_le_ne_top hr2 h1
    have ha : 0 < (sq (F f)).toReal := ENNReal.toReal_pos hne hxfin
    obtain ⟨n, hn⟩ := exists_nat_gt ((r ^ 2).toReal / (sq (F f)).toReal)
    have hk := key (n : ℂ) (by rw [h0, mul_zero]; exact zero_le_one)
    have hnorm : ‖(n : ℂ)‖ₑ = (n : ℝ≥0∞) := by
      rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    rw [hnorm] at hk
    have hk' := ENNReal.toReal_mono hr2 hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at hk'
    have hb0 : 0 ≤ (r ^ 2).toReal := ENNReal.toReal_nonneg
    have hn' := (div_lt_iff₀ ha).mp hn
    have hn1 : (1 : ℝ) ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; rw [Nat.cast_zero, zero_mul] at hn'; linarith
      · exact_mod_cast h
    nlinarith
  · let t : ℝ := (sq f)⁻¹.toReal
    let c : ℂ := (Real.sqrt t : ℂ)
    have hc : ‖c‖ₑ ^ 2 = (sq f)⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h0)]
    have hk := key c (by rw [hc, ENNReal.inv_mul_cancel h0 hfin])
    rw [hc] at hk
    calc sq (F f) = (sq f * (sq f)⁻¹) * sq (F f) := by rw [ENNReal.mul_inv_cancel h0 hfin, one_mul]
      _ = sq f * ((sq f)⁻¹ * sq (F f)) := mul_assoc ..
      _ ≤ sq f * r ^ 2 := by gcongr
      _ = _ := mul_comm ..

/-- A quadratic bound for the unmarked block on `clusterHilbert` transfers to the shape kernel
acting on covariant bounded shape vectors (pattern of `shape_ordinary_norm`, Aux6). -/
private theorem shape_kernel_op {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) {r : ℝ≥0∞}
    (hop : ∀ g ∈ clusterHilbert L β θ,
      volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) g A‖ₑ ^ 2) ≤
        r * volumeBiased L β (fun A => ‖g A‖ₑ ^ 2))
    (v : Auxiliary170.Shape → ℂ) (hv : ShapeCovariant θ v) {N : ℝ} (hvN : ∀ A, ‖v A‖ ≤ N)
    (hf : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (Auxiliary77.kernel L β θ) v) ≤
      r * squareSize (shapeWeight L β) v := by
  have hmem : liftShape v ∈ clusterHilbert L β θ := by
    refine ⟨liftShape_covariant hv, ?_⟩
    change volumeBiased L β (fun A => ‖liftShape v A‖ₑ ^ 2) < ⊤
    rwa [liftShape_square hb]
  have hh := hop (liftShape v) hmem
  rw [liftShape_square hb, Auxiliary170.prob_eval hb] at hh
  have hB (A : Auxiliary170.Shape) : markedBlock L β (fun _ _ _ _ => 1) (liftShape v) A.val =
      Auxiliary77.operate (shapeWeight L β) (Auxiliary77.kernel L β θ) v A := by
    rw [ordinary_row_action hL hb θ _ hmem.1 (N := N) (fun A => by rw [liftShape_apply]; exact hvN A),
      show (fun A : Auxiliary170.Shape => liftShape v A.val) = v from funext (liftShape_apply v)]
  simp only [hB] at hh
  have hp (A : Auxiliary170.Shape) : ENNReal.ofReal (shapeWeight L β A) = Auxiliary170.prob L β A :=
    ENNReal.ofReal_toReal (prob_ne_top L β A)
  simpa only [squareSize, hp] using hh

private theorem tail_block_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A C : Auxiliary170.Shape) :
    (∑' z, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
      ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)) =
      Auxiliary77.kernel L β θ A C := by
  unfold Auxiliary77.kernel
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [Auxiliary2975.PositiveTwoContactKernelAndBoundary.shifted C z, marked_one_eq_contact L β A (Auxiliary77.shift C z), div_eq_inv_mul]

/-- The Hilbert-Schmidt quantity of `shifted_run_frequency_tails` is the kernel energy. -/
private theorem tail_hs_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    (∑' (A : Auxiliary170.Shape) (C : Auxiliary170.Shape), Auxiliary170.prob L β A * Auxiliary170.prob L β C *
      ‖Auxiliary77.kernel L β θ A C‖ₑ ^ 2) = kernelEnergy (shapeWeight L β) (Auxiliary77.kernel L β θ) := by
  have hp (A : Auxiliary170.Shape) : ENNReal.ofReal (shapeWeight L β A) = Auxiliary170.prob L β A :=
    ENNReal.ofReal_toReal (prob_ne_top L β A)
  simp only [kernelEnergy, hp]

open Auxiliary1208 (Freq Shape)
open Auxiliary2974.WideBallTraceWordExpansion (Op mask sandwich_square good_shift mask_energy)
open Auxiliary2988.ShiftedRunFrequencyTails (op energy)
open Classical
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}
noncomputable section

private theorem kernel_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (hr : op L β θ ≠ ⊤) (v : Shape → ℂ) (hv : ShapeCovariant θ v)
    (hN : ∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) (hf : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (Auxiliary77.kernel L β θ) v) ≤
      op L β θ ^ 2 * squareSize (shapeWeight L β) v := by
  obtain ⟨_,_,hn⟩ := hN
  exact shape_kernel_op hL hb θ
    (sq_le_of_op _ (fun c g => Auxiliary265.markedBlock_const_mul c _ g) hr le_rfl) v hv hn hf

private theorem energy_eq (L : ℕ) (β : ℝ≥0) (θ : Freq) :
    energy L β θ = kernelEnergy (shapeWeight L β) (Auxiliary77.kernel L β θ) := by
  rw [← tail_hs_eq]
  simp only [energy, Auxiliary2988.ShiftedRunFrequencyTails.term, tail_block_eq]

private theorem mask_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (hr : op L β θ ≠ ⊤) (D : ℝ≥0∞) {M : Shape → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hm : ∀ A, ‖M A‖ ≤ d) (v : Shape → ℂ) (hv : ShapeCovariant θ v)
    (hN : ∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) (hf : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β)
      (mask L β D M (Auxiliary77.kernel L β θ)) v) ≤
      (ENNReal.ofReal d * op L β θ)^2 * squareSize (shapeWeight L β) v :=
  sandwich_square _ (good_shift L β D) _ _ hd hm (kernel_op hL hb θ hr) v hv hN hf

private theorem mask_hs (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (D : ℝ≥0∞) {M : Shape → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hm : ∀ A, ‖M A‖ ≤ d) :
    let E := kernelEnergy (shapeWeight L β) (mask L β D M (Auxiliary77.kernel L β θ))
    E < ⊤ ∧ E ^ (1/2 : ℝ) ≤ ENNReal.ofReal d * energy L β θ ^ (1/2 : ℝ) := by
  intro E
  have he : E ≤ ENNReal.ofReal d ^ 2 * kernelEnergy (shapeWeight L β) (Auxiliary77.kernel L β θ) :=
    mask_energy hd hm D _
  constructor
  · exact he.trans_lt (ENNReal.mul_lt_top (by finiteness)
      ((ker_finite hL hb θ).trans_lt (by finiteness)))
  rw [energy_eq]
  refine (ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
  norm_num

private theorem small_set (i : Fin (2*m)) (J : Finset (Fin m)) (hj : J.card ≤ 1)
    (hm : 1424 ≤ 2*m) :
    let P := (insert (Auxiliary170.half i) J)ᶜ
    m + 698 ≤ 2*P.card ∧ ∃ j ∈ P, j+1 ∈ P := by
  intro P
  have h := Finset.card_compl_add_card (insert (Auxiliary170.half i) J)
  rw [Fintype.card_fin] at h
  have ht := Finset.card_insert_le (Auxiliary170.half i) J
  have hh : m + 698 ≤ 2*P.card := by dsimp only [P]; omega
  exact ⟨hh,Auxiliary2974.WideBallTraceWordExpansion.adjacent P (by omega)⟩

private theorem exterior_at (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hm : 1424 ≤ 2*m)
    (D : ℝ≥0∞) {R X : ℝ} (hR : 0 ≤ R) (hX : 1 ≤ X)
    (h0 : Op L β 0 (mask L β D (fun _ => 1) (Auxiliary77.kernel L β 0)) X)
    (a b : Fin m → ℕ) (hdeg : ∑ j, (a j + b j) = 2) (i : Fin (2*m))
    (hbo : ∀ j, j ≠ Auxiliary170.half i → b j = 0) (k : Freq) (t : Fin m → ℕ → ℝ≥0)
    (ht : ∀ j n, t j n ≤ 1) (J : Finset (Fin m)) (hout : ∀ j ∉ J, ∀ n, t j n = 1)
    (j : Fin m) (P : Finset (Fin m)) (hP : ∀ l ∈ P, l ≠ Auxiliary170.half i ∧ l ∉ J)
    (hj : j ∈ P) (hn : j+1 ∈ P) (p : Freq) (hf : ∀ l, op L β (arc i p k l) ≠ ⊤) :
    ‖∑' A : Fin m → Shape, ∏ l, (shapeWeight L β (A l) : ℂ) * rows L β D R a b i k t p l (A l) (A (l+1))‖ₑ ≤
      ENNReal.ofReal (X^m * R^2) * (energy L β (arc i p k (j+1)) ^ (1/2:ℝ) *
        energy L β (arc i p k j) ^ (1/2:ℝ) *
          ∏ l ∈ (P.erase j).erase (j+1), op L β (arc i p k l)) := by
  let B l := X * R^(a l+b l)
  let r l := if l ∈ P then op L β (arc i p k l) else 1
  have hX0 := zero_le_one.trans hX
  have hB l : 0 ≤ B l := by unfold B; positivity
  have hprod : (∏ l, B l) = X^m * R^2 := by
    simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, hdeg]
  have hr l : r l ≠ ⊤ := by unfold r; split_ifs <;> first | exact hf _ | simp
  have he : (∏ l ∈ (Finset.univ.erase j).erase (j+1), r l) =
      ∏ l ∈ (P.erase j).erase (j+1), op L β (arc i p k l) := by
    rw [show (P.erase j).erase (j+1) =
      ((Finset.univ.erase j).erase (j+1)).filter (· ∈ P) by ext; simp [and_assoc], Finset.prod_filter]
  have hO l (hl : l ∈ P) := ordinary_row hb D R a b i p k t l (hP l hl).1 (hbo l (hP l hl).1)
    (hout l (hP l hl).2)
  have hM l (hl : l ∈ P) (A : Shape) : ‖evenAmp L β R a i k l A‖ ≤ B l := by
    unfold B
    rw [hbo l (hP l hl).1,Nat.add_zero]
    exact (evenAmp_le hR a i k l A).trans (le_mul_of_one_le_left (by positivity) hX)
  rw [← hprod, ← he]
  refine product_trace hb (by omega) (incoming i p k) _
    (fun l => ⟨rows_bdd hL hb D hR a b i p k t ht l,rows_cov hL hb D hR a b i p k t ht l⟩)
    j B hB r (fun l => energy L β (arc i p k l) ^ (1/2:ℝ)) hr ?_ ?_
  · intro l v hv hn hs
    rw [incoming_next] at hv
    by_cases hl : l ∈ P
    · rw [hO l hl, show r l = _ from ite_eq_left hl]
      exact mask_op hL hb _ (hf l) D (hB l) (hM l hl) v hv hn hs
    rw [show r l = _ from ite_eq_right hl,mul_one]
    unfold B
    rw [mul_comm X]
    exact rows_op hL hb D hR a b i p k t ht l h0 v hv hn hs
  · intro l hl
    have hp : l ∈ P := by simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl|rfl <;> assumption
    rw [hO l hp]
    exact mask_hs hL hb _ D (hB l) (hM l hp)

private def outerRegion (L : ℕ) (β : ℝ≥0) :=
  {p : Freq | flowLambda L β ^ (-1/128 : ℝ) < torusFreqNorm p * corrLength L β}

private theorem exterior_integral (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (hm : 1424 ≤ 2*m)
    (D : ℝ≥0∞) {X : ℝ} (hX : 1 ≤ X)
    (h0 : Op L β 0 (mask L β D (fun _ => 1) (Auxiliary77.kernel L β 0)) X)
    (a b : Fin m → ℕ) (hdeg : ∑ j, (a j + b j) = 2) (i : Fin (2*m))
    (hbo : ∀ j, j ≠ Auxiliary170.half i → b j = 0) (k : Freq) (t : Fin m → ℕ → ℝ≥0)
    (ht : ∀ j n, t j n ≤ 1) (J : Finset (Fin m)) (hJ : J.card ≤ 1)
    (hout : ∀ j ∉ J, ∀ n, t j n = 1) (Ct : ℝ)
    (hf : ∀ p ∈ outerRegion L β, op L β p ≠ ⊤ ∧ op L β (p+k) ≠ ⊤)
    (htail : ∀ (n : ℕ) (s : Fin n → Bool) (a b : Bool), 350 ≤ n → n + 2 ≤ m →
       let freq := fun (θ : Freq) (u : Bool) => if u then θ + k else θ
       ENNReal.ofReal (flowLambda L β ^ (-2 / 28800 : ℝ)) *
         (∫⁻ θ in outerRegion L β, energy L β (freq θ a) ^ (1/2:ℝ) * energy L β (freq θ b) ^ (1/2:ℝ) *
           ∏ j, op L β (freq θ (s j)) ∂nuMeasure L β) ≤
           ENNReal.ofReal (Ct * flowLambda L β ^ (1/100 : ℝ))) :
    let R := flowLambda L β ^ (-1/28800 : ℝ)
    (∫⁻ p in outerRegion L β, ‖∑' A : Fin m → Shape, ∏ l, (shapeWeight L β (A l) : ℂ) *
      rows L β D R a b i k t p l (A l) (A (l+1))‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (X^m * (Ct * flowLambda L β ^ (1/100:ℝ))) := by
  intro R
  have hX0 := zero_le_one.trans hX
  let P := (insert (Auxiliary170.half i) J)ᶜ
  obtain ⟨hc,j,hj,hn⟩ := small_set i J hJ hm
  have hjn : j+1 ≠ j := by
    intro he
    have hz : (1 : Fin m) = 0 := add_left_cancel (a := j) (by simpa only [add_zero] using he)
    have := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this
  let U := (P.erase j).erase (j+1)
  have hU : U.card + 2 = P.card := by
    have hp : j+1 ∈ P.erase j := Finset.mem_erase.mpr ⟨hjn,hn⟩
    change j ∈ P at hj
    unfold U
    rw [Finset.card_erase_of_mem hp, Finset.card_erase_of_mem hj]
    change m + 698 ≤ 2*P.card at hc
    omega
  let σ := fun l : Fin m => decide (l ∈ Finset.Iio (Auxiliary170.half i))
  have hu : P.card ≤ m := by simpa using Finset.card_le_univ P
  change m + 698 ≤ 2*P.card at hc
  have hh := htail U.card (fun l => σ (U.equivFin.symm l).val) (σ (j+1)) (σ j) (by omega) (by omega)
  let freq := fun (θ : Freq) (u : Bool) => if u then θ + k else θ
  have ha (p : Freq) l : freq p (σ l) = arc i p k l := by simp [freq,σ,arc]
  have he (p : Freq) :
      (∏ l, op L β (freq p (σ (U.equivFin.symm l).val))) = ∏ l ∈ U, op L β (arc i p k l) := by
    simp only [ha]
    rw [Equiv.prod_comp U.equivFin.symm (fun l : U => op L β (arc i p k l.val))]
    exact Finset.prod_attach U (fun l => op L β (arc i p k l))
  change ENNReal.ofReal _ * (∫⁻ p in outerRegion L β, energy L β (freq p (σ (j+1))) ^ (1/2:ℝ) *
    energy L β (freq p (σ j)) ^ (1/2:ℝ) * ∏ l, op L β (freq p (σ (U.equivFin.symm l).val))
      ∂nuMeasure L β) ≤ _ at hh
  simp_rw [he,ha] at hh
  rw [ENNReal.ofReal_mul (pow_nonneg hX0 _)]
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hX0 _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm' : MeasurableSet (outerRegion L β) := by
    apply measurableSet_lt measurable_const
    unfold torusFreqNorm; fun_prop
  refine setLIntegral_mono' hm' fun p hp => ?_
  have hR : R^2 = flowLambda L β ^ (-2/28800 : ℝ) := by
    unfold R; rw [← Real.rpow_mul_natCast hd.le]; norm_num
  rw [← hR]
  exact exterior_at hL hb hm D (Real.rpow_nonneg hd.le _) hX h0 a b hdeg i hbo k t ht J hout j P
    (by simp [P]) hj hn p (fun l => by
      unfold arc
      split_ifs
      · exact (hf p hp).2
      · exact (hf p hp).1)

private theorem zero_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {C ψ : ℝ} (hc : 0 ≤ C) (hψ : ψ ∈ Set.Icc 0 1)
    (hwide : ∀ v ∈ clusterHilbert L β 0,
      volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) v A -
        ((ψ^2 : ℝ) : ℂ) * markProjection L β 0 v A‖ₑ ^ 2) ≤
        ENNReal.ofReal (C^2) * volumeBiased L β (fun A => ‖v A‖ₑ ^ 2))
    (D : ℝ≥0∞) {X : ℝ} (hX : 2*(C+1) ≤ X) :
    Op L β 0 (mask L β D (fun _ => 1) (Auxiliary77.kernel L β 0)) X := by
  intro v hv hn hs
  have hx : 2 * (ENNReal.ofReal (C^2) + ENNReal.ofReal (ψ^4)) ≤ ENNReal.ofReal X ^ 2 := by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_ofNat (n:=2), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by linarith : 0 ≤ X)]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (by nlinarith [pow_le_one₀ hψ.1 hψ.2 (n:=4)] : 2*(C^2+ψ^4) ≤ (2*(C+1))^2)
      (pow_le_pow_left₀ (by positivity) hX _)
  have hh := sandwich_square (L:=L) (β:=β) (θ:=0) (fun A => boundaryOverlapWeight L β A.val ≤ D) (good_shift L β D) (fun _ => 1)
    (Auxiliary77.kernel L β 0) zero_le_one (fun _ => by simp) (D:=ENNReal.ofReal X)
    (fun u hu hN hf => by
      obtain ⟨_,hN,hn'⟩ := hN
      exact (shape_ordinary_norm hL hb 0 hψ.1 hc hwide u hu hN hn' hf).trans
        (mul_le_mul_left hx _)) v hv hn hs
  rw [ENNReal.ofReal_one,one_mul] at hh
  exact hh

open Auxiliary2974.WideBallTraceWordExpansion (Bdd psi rk rank_energy from_energy)
open Auxiliary2975.AlternatingMarkedTraceProfiles (cutLevel radius)

private theorem far_error (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    {Ct C : ℝ} (ht : 0 ≤ Ct) (hc : 2*(Ct+2304) ≤ C) (θ : Freq)
    (hθ : wideScale L β < position L β θ)
    (hop : op L β θ ≤ ENNReal.ofReal (Ct * flowLambda L β ^ (1/288:ℝ))) :
    normalError L β (cutLevel L β) θ (C * flowLambda L β ^ (1/288:ℝ)) := by
  intro M D hD hM
  let a := cutLevel L β
  let d := flowLambda L β ^ (1/288:ℝ)
  have hd' : 0 ≤ d := Real.rpow_nonneg hd.le _
  have hk : Bdd (Auxiliary77.kernel L β θ) := by
    refine ⟨1/flowG L β^2,by positivity,fun A E => ?_⟩
    rw [← shapeBlock_one hb]
    exact (shapeBlock_domination hL hb θ A E _ _ (fun _ => le_rfl) zero_le_one (fun _ => by simp)).2
  have h₁ : Op L β θ (mask L β a M (Auxiliary77.kernel L β θ)) (D*((Ct+2304)*d)) := by
    intro v hv hn hf
    refine (mask_op hL hb θ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hop) a hD hM v hv hn hf).trans
      (mul_le_mul_left (pow_le_pow_left' ?_ _) _)
    rw [ENNReal.ofReal_mul hD]
    exact mul_le_mul_right (hop.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) hd'))) _
  have hp : psi L β θ ≤ (Ct+2304)*d := by
    rw [psi,F22.psiAtFrequency,Auxiliary460.psi_eq,← one_div]
    exact (Auxiliary2988.ShiftedRunFrequencyTails.annular_decay hd hd1
      ((half_le_self (Real.rpow_nonneg hd.le _)).trans hθ.le)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hd')
  have h₂ : Op L β θ (mask L β a M (rk L β θ (psi L β θ))) (D*((Ct+2304)*d)) := by
    have hE := rank_energy hb θ (psi L β θ)
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hE
    apply from_energy
    refine (mask_energy hD hM a _).trans ((mul_le_mul_right hE _).trans ?_)
    rw [← mul_pow,← ENNReal.ofReal_mul hD]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hD)) _
  rw [← mask_sub]
  exact (Op.diff hb (by positivity) (hk.masked a hD hM)
    ((Auxiliary2974.WideBallTraceWordExpansion.rk_bdd ..).masked a hD hM) h₁ h₂).mono
      (by
        rw [mul_left_comm,← mul_assoc 2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hd') hD)

private abbrev rowConstant (Cw Cc Ct : ℝ) := 5000+2*Cw+Cc+2*Ct
private abbrev scaleConstant (c : ℝ) := 1 + (c ^ 2)⁻¹

private theorem makeWide {Cw Cc Ct c D : ℝ} (h : CoeffData L β D) (hξ : 0 < corrLength L β)
    (hw : 0 < Cw) (hc : 0 < Cc) (ht : 0 < Ct) (hs : 0 < c)
    (hG : c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (hwide : ∀ θ, position L β θ ≤ wideScale L β → ∀ v ∈ clusterHilbert L β θ,
      Auxiliary1208.sq L β (fun A => markedBlock L β (fun _ _ _ _ => 1) v A -
        ((profilePsi (Auxiliary727.freq L β θ)^2 : ℝ) : ℂ) * markProjection L β θ v A) ≤
        ENNReal.ofReal ((Cw * flowLambda L β ^ (1/288:ℝ))^2) * Auxiliary1208.sq L β v)
    (hcomp : ∀ η θ, position L β η ≤ 2 * wideScale L β → position L β θ ≤ 2 * wideScale L β →
      ∀ (f : Auxiliary1208.Mark) (b : ℝ≥0), IsCovariant (η - θ) f →
        (∀ A : Finset Site, A.Nonempty → ‖f A‖ ≤ b) →
        ∀ v ∈ clusterHilbert L β θ, let Q := Auxiliary1208.cut L β (cutLevel L β)
          let u := normalizedMark L β
          Auxiliary1208.sq L β (fun A => Q (markedBlock L β (fun _ E _ _ => f E) (Q v)) A -
            bridge L β η θ f * Q (u η) A * clusterInner L β (Q (u θ)) v) ≤
            ENNReal.ofReal ((Cc*b)^2 * flowLambda L β ^ (1/288:ℝ)) * Auxiliary1208.sq L β v)
    (hop : ∀ θ, wideScale L β < position L β θ →
      op L β θ ≤ ENNReal.ofReal (Ct * flowLambda L β ^ (1/288:ℝ))) :
    Wide L β (rowConstant Cw Cc Ct) (scaleConstant c) := by
  let C := rowConstant Cw Cc Ct
  have hd := h.hd
  have hC : 4 ≤ C := by unfold C rowConstant; linarith
  have hCw : Cw ≤ C := by unfold C rowConstant; linarith
  have hCc : Cc ≤ C := by unfold C rowConstant; linarith
  have he : (flowLambda L β ^ (1/576:ℝ))^2 = flowLambda L β ^ (1/288:ℝ) := by
    rw [← Real.rpow_mul_natCast hd.le]; norm_num
  refine ⟨h.hL,h.hb,hd,h.hd1,hξ,hC,le_add_of_nonneg_right (by positivity),?_,?_,?_,?_⟩
  · rw [one_div]
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hG 2)).trans ?_
    rw [mul_pow,mul_inv,← Real.rpow_mul_natCast hd.le,← Real.rpow_neg hd.le]
    norm_num
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  · have hz : position L β 0 ≤ wideScale L β := by simp [position,torusFreqNorm,wideScale]; positivity
    refine zero_bound h.hL h.hb (by positivity) (profile_mem _) (hwide 0 hz) _ ?_
    have h1 := mul_le_of_le_one_right hw.le (Real.rpow_le_one hd.le h.hd1 (by norm_num : (0:ℝ) ≤ 1/288))
    unfold rowConstant; linarith
  · intro θ
    rw [he]
    rcases le_or_gt (position L β θ) (wideScale L β) with hθ|hθ
    · intro M A ha hm
      have hp := hwide θ hθ
      rw [← Auxiliary727.psi_eq] at hp
      exact (ordinary_error h.hL h.hb θ _ ha hm (by positivity) hp).mono
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCw (by positivity)) ha)
    exact far_error h.hL h.hb hd h.hd1 ht.le (by unfold rowConstant; linarith) θ hθ (hop θ hθ)
  intro η θ hη hθ f b hf hbf v hv
  refine (hcomp η θ hη hθ f b hf hbf v hv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [mul_right_comm (rowConstant ..), mul_pow (rowConstant .. * (b:ℝ)), he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hCc b.coe_nonneg) _) (by positivity)

private theorem pieces {D C X Ct : ℝ} (h : CoeffData L β D) (w : Wide L β C X)
    {i : Fin (2*m)} {t : Fin m → ℕ → ℝ≥0} {J : Finset (Fin m)} (P : Pattern i t J)
    (hdeg : ∑ j, (evenN i j + oddN i j) = 2)
    (hout : ∀ j ∉ J, ∀ n, t j n = 1)
    (hs : ∀ j A E, Summable (Auxiliary170.term L β 0 (oddN i j) (t j) A E))
    (hw : Summable (Auxiliary170.word L β (evenN i) (oddN i) t 0))
    (hr : flowLambda L β ≤ (1/2:ℝ)^(1000000:ℝ))
    (hchart : omega0 L β < Real.pi * corrLength L β)
    {k : Freq} (hk : position L β k ≤ 1)
    (hshift : ∀ p, position L β p ≤ innerScale L β → core L β p ∧ core L β (p+k))
    (hCt : 0 ≤ Ct)
    (hf : ∀ p ∈ outerRegion L β, op L β p ≠ ⊤ ∧ op L β (p+k) ≠ ⊤)
    (htail : ∀ (n : ℕ) (s : Fin n → Bool) (a b : Bool), 350 ≤ n → n + 2 ≤ m →
       let freq := fun (θ : Freq) (u : Bool) => if u then θ + k else θ
       ENNReal.ofReal (flowLambda L β ^ (-2 / 28800 : ℝ)) *
         (∫⁻ θ in outerRegion L β, energy L β (freq θ a) ^ (1/2:ℝ) * energy L β (freq θ b) ^ (1/2:ℝ) *
           ∏ j, op L β (freq θ (s j)) ∂nuMeasure L β) ≤
           ENNReal.ofReal (Ct * flowLambda L β ^ (1/100 : ℝ)))
    {ε : ℝ} (he : 0 ≤ ε) (profile : Fin m → Vec → ℝ)
    (hprofile : ∀ j ∈ J, Measurable (profile j) ∧ ∀ z, 0 ≤ profile j z ∧ profile j z ≤ 1)
    (ha : ∀ j ∈ J, ∀ p, core L β p → ‖clusterInner L β (normalizedMark L β p)
      (markedBlock L β (fun η _ x y => (t j (pivotalDist η x y) : ℂ)) (normalizedMark L β p)) -
        ((profilePsi (Auxiliary727.freq L β p)^2 * profile j (Auxiliary727.freq L β p) : ℝ) : ℂ)‖ ≤ ε) :
    let s := {p | position L β p ≤ innerScale L β}
    let B := totalCost m C X (innerConst m D) Ct
    let f := goodTrace L β i k t
    (∫ p in s, ‖f p - continuumModel L β i k J profile p‖ ∂nuMeasure L β) / continuumC4 ≤
      B * (ε + little L β) ∧
    (∫ p in sᶜ, ‖f p‖ ∂nuMeasure L β) / continuumC4 ≤ B * little L β := by
  have ho j (hj : ¬ isOddMark i j) : oddN i j = 0 := by rw [oddN_eq,ite_eq_right hj]
  have hf' := goodTrace_eq h P k hs hw
  have hR := (Auxiliary2988.ShiftedRunFrequencyTails.radii h.hd h.hd1 hr).1
  refine w.reduce P.hm (evenN i) (oddN i) hdeg i ho k hk t P.ht J P.card hout _ _ hf'
    (inner_nonneg m h.hD) hCt he (interior h P w.hξ hR hchart hk hshift he profile hprofile ha) ?_
  simp_rw [hf']
  exact exterior_integral h.hL h.hb h.hd P.hm (cutLevel L β) (le_trans (by norm_num) w.hC) w.zero
    (evenN i) (oddN i) hdeg i (fun j hj => ho j (fun h => hj h.1)) k t P.ht J P.card hout Ct hf htail

end
end Z6.Auxiliary2984.TwoFrequencyMarkedCycleProfile
