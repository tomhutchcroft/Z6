module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import all Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.VolumeMarkedPathMarkedDerivativeAux
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.TripleContactPairMoments

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
open Auxiliary2972
namespace Auxiliary2977.PhasedCycleMergerEquationAndError
open Auxiliary877
open Auxiliary890 (pathMass)
open Auxiliary155 (mass markedWeight)
variable {L r : ℕ} [NeZero r] {β : ℝ≥0}
private theorem gl_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin r) (q : Proj) (k : Auxiliary2972.Wave) (A : Path r) :
    gl L β i q k A = endRate L A * q (raw L β (A 0) (pathUnion A) (-k) * fourierVolume k (A i)) := by
  have hm := (Auxiliary543.attachment_mean (A 0) (pathUnion A) (-k) (Auxiliary545.om hb _)).1
  unfold gl raw
  rw [← integral_mul_const,← q.integral_comp_comm (hm.mul_const _),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hu := (Auxiliary543.partition L (A 0) (pathUnion A) (-k) ω).1
  dsimp only
  rw [← tsum_mul_right, q.map_tsum (hu.mul_right _),← tsum_mul_left]
  refine tsum_congr fun Y => ?_
  unfold finLift
  split
  · next h =>
    have hx := (Auxiliary890.rate_frac hL 0 A h.toFinset).2
    rw [h.coe_toFinset] at hx
    rw [gt,rate,rate,h.coe_toFinset,← mul_assoc,hx,mul_assoc,← Complex.real_smul,map_smul,smul_eq_mul]
    unfold pc;ring
  simp

private theorem grow_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β * chiReal L β) {d : ℝ} (H : Control L β r d)
    (hd : 0 ≤ cycleUnitU L β r * d)
    (i : Fin r) (hi : i ≠ 0) (q : Proj) (hq : ∀ z, |q z| ≤ ‖z‖)
    (k : Auxiliary2972.Wave) (hk : ‖k‖ * corrLength L β ≤ 1)
    {b : ℝ} (h : HasSum (fun A => pathMass L β A * gl L β i q k A) b) :
    |b - q (((flowG L β * chiReal L β : ℝ) : ℂ) *
      markRayleigh L β (Auxiliary580.θ k) * phasedCycleSum L β r i k)| ≤
      2 * (flowG L β * chiReal L β) * (cycleUnitU L β r * d) := by
  let g := flowG L β * chiReal L β
  let p := (g : ℂ) * markRayleigh L β (Auxiliary580.θ k)
  let Q := q.comp (ContinuousLinearMap.mul ℝ ℂ p)
  let Z (A : Path r) := Auxiliary155.residualBound L β 1 (A 0) (otherClustersUnion A 0)
  let W (A : Path r) := ENNReal.ofReal g * (test L β (-k) (A 0) + ENNReal.ofReal (Z A))
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hp := ENNReal.coe_lt_coe.mp hbt
  have hs := (phase_transfer hL (zero_le.trans_lt hp) ht i Q k).2 β hp.le
  refine by_mass i (fun A => gl L β i q k A - val L i Q k A)
    ((h.sub hs).congr_fun fun A => (mul_sub ..)) W (by positivity) ?_ ?_
  · have h' := H i hi
    have e := h'.1 (-k) (by rwa [norm_neg])
    unfold W
    simp only [mul_left_comm (markedWeight _ _ _) (ENNReal.ofReal g), Auxiliary155.mass_mul,
      mul_add (markedWeight _ _ _), Auxiliary155.mass_add]
    refine (mul_le_mul' le_rfl (add_le_add e h'.2.1)).trans ?_
    rw [← ENNReal.ofReal_add hd hd,← ENNReal.ofReal_mul hg.le]
    exact ENNReal.ofReal_le_ofReal (by exact le_of_eq (by ring))
  intro A hA
  have he : pathUnion A = A 0 ∪ otherClustersUnion A 0 := by
    ext x
    simp only [pathUnion,otherClustersUnion,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact ⟨fun ⟨j,hj⟩ => if h : j = 0 then Or.inl (h ▸ hj) else Or.inr ⟨j,h,hj⟩,
      fun h => h.elim (fun h => ⟨0,h⟩) (fun ⟨j,_,hj⟩ => ⟨j,hj⟩)⟩
  have hv := raw_bound hb hg (A 0) (otherClustersUnion A 0) hA (-k)
  rw [← he,show Auxiliary543.freq (-k) = Auxiliary580.θ (-k) from rfl,Auxiliary580.ray_even hb] at hv
  have hw : g * (residual L β (-k) (A 0) + Z A) ≤ (W A).toReal := by
    unfold W
    rw [test,ENNReal.toReal_mul,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hg.le]
    have ht (x : ℝ) : x ≤ (ENNReal.ofReal x).toReal := by
      rcases le_total 0 x with hx|hx
      · exact (ENNReal.toReal_ofReal hx).symm.le
      exact hx.trans ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_left (add_le_add (ht _) (ht _)) hg.le
  rw [gl_eq hL hb, val,pc,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ endRate L A from ENNReal.toReal_nonneg)]
  change _ * |q _ - q (p * (_ * _))| ≤ _
  rw [← map_sub,← mul_assoc p,← sub_mul]
  have hm := mul_le_mul hv (Auxiliary545.vs k (A i)) (norm_nonneg _) ((norm_nonneg _).trans hv)
  rw [← norm_mul] at hm
  refine (mul_le_mul_of_nonneg_left ((hq _).trans hm) (show 0 ≤ endRate L A from ENNReal.toReal_nonneg)).trans ?_
  convert mul_le_mul_of_nonneg_left hw (show 0 ≤ endRate L A * ((A 0).card * ((A i).card : ℝ)) by
    unfold endRate rate; positivity) using 1
  unfold Z g Auxiliary545.sz; ring

private noncomputable def leading (L : ℕ) (β : ℝ≥0) (i : Fin r) (k : Auxiliary2972.Wave) : ℂ :=
  (2 : ℝ) • (((flowG L β * chiReal L β : ℝ) : ℂ) * markRayleigh L β (Auxiliary580.θ k) *
    phasedCycleSum L β r i k) +
  ((i.val : ℝ)+1) • phasedCycleSum L β (r+1) i.succ k +
  ((r : ℝ)-i.val+1) • phasedCycleSum L β (r+1) i.castSucc k

private theorem projected (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β * chiReal L β) {d : ℝ} (H : Control L β r d)
    (hd : 0 ≤ cycleUnitU L β r * d)
    (i : Fin r) (hi : i ≠ 0) (k : Auxiliary2972.Wave) (hk : ‖k‖ * corrLength L β ≤ 1)
    (q : Proj) (hq : ∀ z, |q z| ≤ ‖z‖) :
    ∃ u : ℝ, HasDerivWithinAt (fun x : ℝ => q (phasedCycleSum L x.toNNReal r i k)) u (Ici 0) β ∧
      |u - q (leading L β i k)| ≤ (4 + (r : ℝ)^2) *
        (flowG L β * chiReal L β * cycleUnitU L β r * d) := by
  obtain ⟨a,b,c,ha,hb',hc,hder⟩ := variation hL hb i hi q k
  refine ⟨_,hder,?_⟩
  have ca := chord_bound hL H (by rw [mul_assoc (flowG L β * chiReal L β)]; exact mul_nonneg hg.le hd)
    i hi q hq k ha
  have cb := grow_bound hL hb hg H hd i hi q hq k hk hb'
  have cc := grow_bound hL hb hg H hd (-i) (neg_ne_zero.mpr hi) q hq (-k) (by rwa [norm_neg]) hc
  let p := ((flowG L β * chiReal L β : ℝ) : ℂ) * markRayleigh L β (Auxiliary580.θ k)
  have he : q (p * phasedCycleSum L β r (-i) (-k)) = q (p * phasedCycleSum L β r i k) :=
    same hL hb i (q.comp (ContinuousLinearMap.mul ℝ ℂ p)) k
  rw [Auxiliary580.ray_even hb,he] at cc
  simp only [leading,map_add,map_smul,smul_eq_mul]
  unfold p at cc
  exact abs_le.mpr ⟨by linarith only [abs_le.mp ca,abs_le.mp cb,abs_le.mp cc],
    by linarith only [abs_le.mp ca,abs_le.mp cb,abs_le.mp cc]⟩

private theorem conclude (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β * chiReal L β) {d : ℝ} (H : Control L β r d)
    (hd : 0 ≤ cycleUnitU L β r * d)
    (i : Fin r) (hi : i ≠ 0) (k : Auxiliary2972.Wave) (hk : ‖k‖ * corrLength L β ≤ 1) :
    ∃ v : ℂ, HasDerivWithinAt (fun x : ℝ => phasedCycleSum L x.toNNReal r i k) v (Ici 0) β ∧
      ‖v - leading L β i k‖ ≤ 2 * (4 + (r : ℝ)^2) *
        (flowG L β * chiReal L β * cycleUnitU L β r * d) := by
  obtain ⟨x,hx,ex⟩ := projected hL hb hg H hd i hi k hk Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨y,hy,ey⟩ := projected hL hb hg H hd i hi k hk Complex.imCLM Complex.abs_im_le_norm
  refine ⟨(x : ℂ) + y * Complex.I, ?_, ?_⟩
  · simpa only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im,Pi.add_def] using
      hx.ofReal_comp.add (hy.ofReal_comp.mul_const Complex.I)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero,Complex.sub_im,Complex.add_im,Complex.mul_I_im,zero_add]
  exact (add_le_add ex ey).trans_eq (by ring)

end Auxiliary2977.PhasedCycleMergerEquationAndError

theorem aux25_phased_cycle_merger_partB_of_inputs
    (h_cycle_generator_root_residual_bound : ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (m : ℕ) (_hm : m = 1 ∨ m = 2) (Cb CopAbs : ℝ) (δ c₀ : ℝ)
    (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ = (1 / 250 : ℝ) / 8 ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let Z := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
          let ζ := zetaReal L β
          let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / aβ
          let twoContact := fun (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) =>
            (rootBracket L β fun ω A =>
              ∑' B : {B : clusters ω // (B : Set (Fin 6 → ℤ)) ≠ A},
                (A.encard : ℝ≥0∞) *
                ∑' v : (B : Set (Fin 6 → ℤ)),
                  ∑' x : A, ∑' y : (B : Set (Fin 6 → ℤ)),
                    ∑' x' : A, ∑' y' : (B : Set (Fin 6 → ℤ)),
                      ENNReal.ofReal (interaction L ((y : Fin 6 → ℤ) - x)) *
                      ENNReal.ofReal (interaction L ((y' : Fin 6 → ℤ) - x')) * F ω A B y y' v) /
              ENNReal.ofReal (G ^ 2 * χ ^ 3)
          let poly := fun (ω : Bond → Bool) (y y' v : Fin 6 → ℤ) =>
            (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / nχ) ^ (r - 2)
          ∀ (i : Fin r), i ≠ 0 →
          ∀ extra : Option (Fin r),
          let a := extra.elim (markVector [0, i]) (fun l => markVector [0, i, l])
          let Fsum := fun (f : (Fin r → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
            rootBracket L β fun ω K =>
              ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
                (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
                cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ))) *
                  (∏ l, ((A.val l).card : ℝ≥0∞) ^ a l) * f A.val
          let norm := cycleUnitU L β r * (if extra.isSome then ζ else 1)
          let bracket := fun (B H : Set (Fin 6 → ℤ)) =>
            finLift (fun A => finLift (fun C =>
              |attachRate L β m A - volumeBiasedReal L β (finLift (attachRate L β m))| +
                contactLoss L β m A C) H) B
          let mass := Fsum (fun A => ENNReal.ofReal
            (bracket (A 0) (otherClustersUnion A 0)))
          let bound := twoContact (fun ω A H y y' v =>
            ENNReal.ofReal (poly ω y y' v * bracket A H *
              (if extra.isSome then Z A + Z H else 1)))
          mass < ⊤ ∧ bound < ⊤ ∧
          mass.toReal / norm ≤ lam⁻¹ * bound.toReal ∧
          lam⁻¹ * bound.toReal ≤ C * lam ^ (κ₀ / 4))
    (h_cycle_generator_chord_bound : ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ κ₀ c : ℝ, 0 < κ₀ ∧ 0 < c ∧ κ₀ = (1 / 250 : ℝ) / 8 ∧ c = κ₀ / 16 ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let Z := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
          let ζ := zetaReal L β
          let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / aβ
          let twoContact := fun (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) =>
            (rootBracket L β fun ω A =>
              ∑' B : {B : clusters ω // (B : Set (Fin 6 → ℤ)) ≠ A},
                (A.encard : ℝ≥0∞) *
                ∑' v : (B : Set (Fin 6 → ℤ)),
                  ∑' x : A, ∑' y : (B : Set (Fin 6 → ℤ)),
                    ∑' x' : A, ∑' y' : (B : Set (Fin 6 → ℤ)),
                      ENNReal.ofReal (interaction L ((y : Fin 6 → ℤ) - x)) *
                      ENNReal.ofReal (interaction L ((y' : Fin 6 → ℤ) - x')) * F ω A B y y' v) /
              ENNReal.ofReal (G ^ 2 * χ ^ 3)
          let poly := fun (ω : Bond → Bool) (y y' v : Fin 6 → ℤ) =>
            (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / nχ) ^ (r - 2)
          ∀ (i : Fin r), i ≠ 0 →
          ∀ extra : Option (Fin r),
          let a := extra.elim (markVector [0, i]) (fun l => markVector [0, i, l])
          let Fsum := fun (f : (Fin r → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
            rootBracket L β fun ω K =>
              ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
                (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
                cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ))) *
                  (∏ l, ((A.val l).card : ℝ≥0∞) ^ a l) * f A.val
          let norm := cycleUnitU L β r * (if extra.isSome then ζ else 1)
          let Y := fun A H : Set (Fin 6 → ℤ) => mergeRate L A H / ENNReal.ofReal (G * χ)
          let pairY2 := (rootBracket L β fun ω A =>
            ∑' H : {H : clusters ω // (H : Set (Fin 6 → ℤ)) ≠ A},
            (A.encard : ℝ≥0∞) * ((H : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A H * Y A H ^ 2) / ENNReal.ofReal (G * χ ^ 2)
          let moment := twoContact (fun ω A H y y' v =>
            ENNReal.ofReal (poly ω y y' v * (if extra.isSome then Z A + Z H else 1)) * Y A H)
          let α := κ₀ / (16 * (r : ℝ))
          ∀ (j l : Fin r), j ≠ l →
            let chord := Fsum (fun A => mergeRate L (A j) (A l))
            pairY2 < ⊤ ∧ moment < ⊤ ∧ chord < ⊤ ∧
            chord.toReal / (G * χ * norm) ≤ C * lam⁻¹ * moment.toReal ∧
            lam⁻¹ * moment.toReal ≤ C * lam ^ (-(r : ℝ) * α - 1) * pairY2.toReal + C * lam ∧
            chord.toReal / (G * χ * norm) ≤ C * lam ^ c)
    (h_marked_same_end_pair_forcing_bound : ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
    (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) →
              E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (_hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let d := flowLambda L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let single (F : ℝ≥0∞ → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) *
                  ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                    ENNReal.ofReal (interaction L (x.1 - u.1)) *
                      ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
                ENNReal.ofReal (G * χ ^ 2)
          pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
          pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
          single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
          (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
            (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
              Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
              (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
            (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
              (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
            let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
              1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
            (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
              Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_two_seeded_cycle_switching : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ₀ : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (i : Fin r) (_hi : i ≠ 0)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
    (_hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)),
      ∀ k a : Fin r, a ≤ k → k < i →
      let Site := Fin 6 → ℤ
      let last := Fin.rev (0 : Fin r)
      let cycle :=
        (∫⁻ ω, ∑' q : {q : Fin r → Set Site //
            (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
          let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
          let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
          if 0 ∈ A then
            (∑' (v : q.val a) (w : q.val i)
                (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
              let opened (e : Bond) :=
                if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
              let x (j : Fin 2) : Site := if j = 0 then u k else z last
              let y (j : Fin 2) : Site := if j = 0 then z k else u last
              (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
                g opened A H v w x y) / (A.encard : ℝ≥0∞)
          else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
      let contacts := fun
          (f : (Bond → Bool) → Set Site → Set Site →
            Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
        rootBracket L β (fun ω A =>
          ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
            ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
              (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                f ω A H v w (fun j => x j) (fun j => y j)) /
          ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
      let nχ := flowG L β * chiReal L β /
        (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
      let count (ω : Bond → Bool) (p q m : Site) :=
        ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
      cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
        ENNReal.ofReal (nχ ^ (r - 2))⁻¹ *
          ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
          ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) *
          ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
          ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
          g ω A H v w x y))
    (R : ℕ) :
    ∃ c > (0 : ℝ), c ≤ ((1 / 250 : ℝ) / 8) / 16 ∧
    ∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let _Site := Fin 6 → ℤ
      let Space := EuclideanSpace ℝ (Fin 6)
      let _μ := percolationMeasure L β
      let lam := flowLambda L β
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let θ (w : Space) : UnitAddTorus (Fin 6) :=
        fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
      let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) (w : Space) =>
        phasedCycleSum L b.toNNReal r i w
      let rs := fun (w : Space) => markRayleigh L β (θ w)
      let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        (2 * G * χ : ℝ) * rs w * phase β r i w +
          ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
          ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
      let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
      ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        cycleSum L β r (markVector [0, i]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.succ]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.castSucc]) < ⊤ ∧
        ∀ w : Space, ‖w‖ * ξ ≤ 1 →
          HasDerivWithinAt (fun b : ℝ => phase b r i w)
            (main r i w + err r i w) (Ici 0) (β : ℝ) ∧
          ‖err r i w‖ ≤ C * G * χ * cycleUnitU L β r * lam ^ (2 * c) := by
  refine ⟨((1 / 250 : ℝ) / 8) / 32, by norm_num, by norm_num, ?_⟩
  intro δ c₀ K K' hc₀ hc₀1 hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth M
  let I := ↥(Finset.Icc 2 R)
  let rankFintype : Fintype I := Finset.fintypeCoeSort _
  have hrange (q : I) : 2 ≤ q.val ∧ q.val ≤ R := Finset.mem_Icc.mp q.property
  let rankNZ (q : I) : NeZero q.val := ⟨by have := (hrange q).1; omega⟩
  obtain ⟨tp, htp, pairAll⟩ := h_marked_same_end_pair_forcing_bound 3 (by norm_num)
    Cb CopAbs δ M c₀ K K' hc₀ hc₀1 hδ rowLoss rowDecay rowWindow rowPower rowWidth
  have data (q : I) : ∃ t > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ t →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ d > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          Control L β q.val (d * flowLambda L β ^ (κ / 16)) := by
    let r := q.val
    have hr : 2 ≤ r := (hrange q).1
    obtain ⟨_, _, rflκ, roots⟩ := h_cycle_generator_root_residual_bound r inferInstance hr 1
      (Or.inl rfl) Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
    obtain ⟨_, _, _, _, hκ, he, chords⟩ := h_cycle_generator_chord_bound r inferInstance hr
      Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
    rw [rflκ] at roots
    rw [he, hκ] at chords
    obtain ⟨tr, htr, root⟩ := roots M
    obtain ⟨tc, htc, chord⟩ := chords M
    refine ⟨min (min tr tc) tp, lt_min (lt_min htr htc) htp, ?_⟩
    intro τ hτ ht k p a b d re ae rad thr cut ci cw co cp cm cf cc pc tc' pv so tr' sp en
    have ht1 := le_min_iff.mp ht
    have ht2 := le_min_iff.mp ht1.1
    obtain ⟨Cr, hCr, Lr, hroot⟩ := root τ hτ ht2.1 k p a b d re ae rad thr cut ci
      cw co cp cm cf cc pc tc' pv so tr' sp en
    obtain ⟨Cc, hCc, Lc, hchord⟩ := chord τ hτ ht2.2 k p a b d re ae rad thr cut ci
      cw co cp cm cf cc pc tc' pv so tr' sp en
    obtain ⟨Cp, hCp, Lp, pair⟩ := pairAll τ hτ ht1.2 k p a b d re ae rad thr cut ci
      cw co cp cm cf cc pc tc' pv so tr' sp en
    obtain ⟨_, _, tails⟩ := h_joining_pair_moments_and_power_tails r (by positivity)
      δ M c₀ K K' hδ hc₀ hc₀1
    have ha : 0 < κ / (16 * r) := by
      have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      unfold κ
      positivity
    obtain ⟨Ct, hCt, Lt, tail⟩ := tails 2 _ 1 1 (by norm_num) ha (by norm_num) (by norm_num) 1
    let D := 2 ^ (r - 2) * 2 * (Cp + 3 * Ct)
    have hD : 0 < D := by unfold D; positivity
    refine ⟨D + Cr + Cc, by positivity,
      max (max 1 ⌈c₀⁻¹⌉₊) (max (max Lp Lr) (max Lc Lt)), ?_⟩
    intro L hL T H β hβ hs hT
    have hL₁ : 1 ≤ L := by omega
    have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hpos : 0 < (β : ℝ) := by linarith [(Auxiliary269.lambda_le_of_stopped hL₁ H.1 hβ hs hT).1]
    have hG := Auxiliary282.flowG_pos_stopped hL₁ H.1 hβ hs hT
    have hχ := chiReal_pos hβR
    have hζ := zero_lt_one.trans_le (one_le_zetaReal hβR)
    obtain ⟨hl, hl₁⟩ := Auxiliary242.lambda_le_one hL₁ (by omega) H.1 hβ hs hT
    let lam := flowLambda L β
    have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
    intro i hi
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      let θ := F19.rescaledTorusFrequency 1 w
      let B := residual L β w
      let G := flowG L β
      let χ := chiReal L β
      let n := G * χ / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
      let Y (A H : Set (Fin 6 → ℤ)) := mergeRate L A H / ENNReal.ofReal (G * χ)
      have hn : 0 < n := div_pos (mul_pos hG hχ) (div_pos (entryJ_pos hL₁)
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hpos (entryJ_pos hL₁)))))
      have hv : markVariance L β θ ≤ ENNReal.ofReal lam := by
        have hp := (H.1.1.2.2.2 β hpos.le hβR
          (by linarith [Auxiliary269.one_le_entryS0 hL₁]) hT).2.2.2.1
        rw [Real.toNNReal_coe] at hp
        exact (le_iSup (markVariance L β) θ).trans ((le_add_self ..).trans hp)
      obtain ⟨hshift, hbd, hvar⟩ := residual_test hL₁ hβ hG w hw hv
      have hbase : singleMark L β B ≤ ENNReal.ofReal (Cp * lam ^ (1 + κ / 4)) := by
        have h := pair L (by omega) T H β hβ hs hT (test L β w) hshift hbd hvar
          0 0 (by norm_num) 1 (Or.inl rfl)
        dsimp only at h
        simp only [pow_zero, one_mul] at h
        refine le_trans ?_ h
        rw [singleMark, Auxiliary366.oneContact_base]
        refine ENNReal.div_le_div_right (Auxiliary532.rb_mono L β ?_) _
        intro ω A
        refine tsum_le_tsum fun C => mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        rw [show B = residual L β w from rfl, residual_lift]
        exact le_self_add
      -- The joining law has the pair and one-distance marginals in the tail premise.
      let μ := Auxiliary366.marksLaw L β n
      have ht' := (tail L (by omega) T H.1 β hβ hs hT).2.2.2 (by positivity) μ
        (fun F hF => by
          let Φ (p : Auxiliary366.Marks) := F p.1 p.2.1 p.2.2.1
          have hΦ : Measurable Φ := hF.comp (measurable_fst.prodMk
            (measurable_snd.fst.prodMk measurable_snd.snd.fst))
          refine (Auxiliary366.marks_integral hβ n Φ hΦ).trans ?_
          exact Auxiliary366.oneContact_base (fun A H => F
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β))
            ((H.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) (Y A H)))
        (fun j F hF => by
          let Φ (p : Auxiliary366.Marks) := F (p.2.2.2 j)
          have hΦ : Measurable Φ := hF.comp ((measurable_pi_apply j).comp measurable_snd.snd.snd)
          exact Auxiliary366.marks_integral hβ n Φ hΦ)
      have hbound : twoMark L β r n B ≤ ENNReal.ofReal (D * lam ^ (1 + κ / 16)) := by
        refine capped hβ hG hχ hζ hr hn hl hl₁ hCp hCt B (mark hL₁ hβ hG w hw) hbase ?_
        apply Auxiliary366.marks_tail hβ
        simpa only [Auxiliary366.markSize, cap, ENNReal.rpow_natCast, ENNReal.rpow_one,
          Real.rpow_neg_one, Real.rpow_two] using ht'
      refine control_scale hl hu (C := D) (by linarith) ?_
      refine le_trans ?_ (mul_le_mul' le_rfl hbound)
      -- Collapse at position zero. Only the two counts on the other arc survive.
      let g (_ : Bond → Bool) (A _ : Set (Fin 6 → ℤ)) (_ _ : Fin 6 → ℤ)
          (_ _ : Fin 2 → Fin 6 → ℤ) := ENNReal.ofReal (B A)
      have hsw := h_two_seeded_cycle_switching L hL₁ β (by exact_mod_cast hpos) hβ r
        inferInstance hr i hi g (fun _ _ _ _ _ _ => measurable_const) 0 0 le_rfl
        (Fin.pos_iff_ne_zero.mpr hi)
      dsimp only at hsw
      simp only [g, Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hsw
      have hSource := Auxiliary366.cycle_input_le hζ i none (fun A _ => ENNReal.ofReal (B A))
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, ENNReal.ofReal_one, div_one,
        mul_one] at hSource
      rw [waveMass, Auxiliary155.mass_eq_rootBracket]
      refine (ENNReal.div_le_div_right hSource _).trans ?_
      rw [hsw, twoMark, Auxiliary366.contact_eq_arrows]
      refine mul_le_mul' le_rfl (ENNReal.div_le_div_right (Auxiliary532.rb_mono L β ?_) _)
      intro ω A
      refine tsum_le_tsum fun H => tsum_le_tsum fun v => tsum_le_tsum fun u =>
        tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (1 +
        ((pivotalDist ω (y 0) u + pivotalDist ω (y 1) u : ℕ) : ℝ) / n) ^ (r - 2))]
      exact mul_le_mul' (Auxiliary366.count_choose_bound hr i hi ω (y 0) (y 1) u n hn) le_rfl
    · have hh := hroot L (by omega) T H β hβ hs hT i hi none
      dsimp only at hh
      simp only [finLift_coe, Option.isSome_none, Bool.false_eq_true, ite_false, mul_one] at hh
      rw [Auxiliary155.mass_eq_rootBracket]
      refine Auxiliary155.mass_le_of_div_le hh.1 hu (hh.2.2.1.trans (hh.2.2.2.trans ?_))
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hl hl₁
        (by norm_num [κ])) (by positivity) (by positivity)
    · intro j l hjl
      have hh := hchord L (by omega) T H β hβ hs hT i hi none j l hjl
      dsimp only at hh
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, mul_one] at hh
      rw [Auxiliary155.mass_eq_rootBracket]
      refine Auxiliary155.mass_le_of_div_le hh.2.2.1 (mul_pos (mul_pos hG hχ) hu) (hh.2.2.2.2.2.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  choose t ht hdata using data
  let t₀ := (1 + ∑ q, (t q)⁻¹)⁻¹
  have ht₀ : 0 < t₀ := by
    have hs := Finset.sum_nonneg (s := Finset.univ) (fun q _ => (inv_pos.mpr (ht q)).le)
    unfold t₀
    positivity
  refine ⟨t₀, ht₀, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  have htq (q : I) : τe ≤ t q := by
    apply hτe₀.trans
    have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => (inv_pos.mpr (ht j)).le)
      (Finset.mem_univ q)
    simpa only [one_div, inv_inv, t₀] using one_div_le_one_div_of_le (inv_pos.mpr (ht q))
      (show (t q)⁻¹ ≤ 1 + ∑ j, (t j)⁻¹ by linarith)
  choose d hd N hN using fun q => hdata q τe hτe (htq q) Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  let C := 1 + ∑ q, d q
  have hC : 0 < C := by
    have := Finset.sum_nonneg (s := Finset.univ) fun q _ => (hd q).le
    unfold C
    positivity
  refine ⟨2 * (4 + R ^ 2 : ℝ) * C, by positivity, max 1 (Finset.univ.sup N), le_max_left _ _, ?_⟩
  intro L hN₀ T H β hβ hs hT Site Space μ lam G χ ξ θ phase rs main err r inst hr hrR i hi
  have hL : 1 ≤ L := by omega
  let q : I := ⟨r, Finset.mem_Icc.mpr ⟨hr, hrR⟩⟩
  have hq : Control L β r (d q * lam ^ (κ / 16)) :=
    hN q L ((Finset.le_sup (f := N) (Finset.mem_univ q)).trans
      ((le_max_right ..).trans hN₀)) T H β hβ hs hT
  refine ⟨Auxiliary2972.cycle_finite hβ _, Auxiliary2972.cycle_finite hβ _, Auxiliary2972.cycle_finite hβ _, ?_⟩
  intro w hw
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hpos : 0 < (β : ℝ) := by linarith [(Auxiliary269.lambda_le_of_stopped hL H.1 hβ hs hT).1]
  have hG : 0 < G := Auxiliary282.flowG_pos_stopped hL H.1 hβ hs hT
  have hχ : 0 < χ := chiReal_pos hβR
  have hl : 0 < lam := flowLambda_pos hL hpos hβR
  have hu : 0 < cycleUnitU L β r :=
    mul_pos (mul_pos hχ (pow_pos (mul_pos hG hχ) _)) hl
  have hdq := hd q
  obtain ⟨v,hv,herr⟩ := Auxiliary2977.PhasedCycleMergerEquationAndError.conclude hL hβ (mul_pos hG hχ) hq (by positivity) i hi w hw
  have he : main r i w = Auxiliary2977.PhasedCycleMergerEquationAndError.leading L β i w := by
    simp only [main,phase,rs,θ,G,χ,Auxiliary2977.PhasedCycleMergerEquationAndError.leading,Complex.real_smul,Real.toNNReal_coe]
    push_cast; ring
  have he' : err r i w = v - Auxiliary2977.PhasedCycleMergerEquationAndError.leading L β i w := by
    unfold err phase
    rw [hv.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg),he]
  rw [he',he,add_sub_cancel]
  refine ⟨hv,herr.trans ?_⟩
  have hdC : d q ≤ C := by
    have hm := Finset.single_le_sum (s := Finset.univ) (fun j _ => (hd j).le) (Finset.mem_univ q)
    unfold C
    linarith
  rw [show 2 * ((1 / 250 : ℝ) / 8 / 32) = κ / 16 by norm_num [κ]]
  calc
    _ ≤ 2 * (4 + (R : ℝ)^2) * (G * χ * cycleUnitU L β r * (C * lam ^ (κ / 16))) := by
      change 2 * (4 + (r : ℝ)^2) * (G * χ * cycleUnitU L β r * (d q * lam ^ (κ / 16))) ≤ _
      gcongr
    _ = _ := by ring

end Z6
