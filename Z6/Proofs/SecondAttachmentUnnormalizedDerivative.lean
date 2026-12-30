module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.SecondAttachmentUnnormalizedDerivativeAux
import Z6.Common.RootScore
import Z6.Common.RootScoreFlux
import Z6.Common.ParametricScoreDerivative
import Z6.Common.AttachMomentDerivative
import Z6.Foundations.FlowVariables
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Unnormalized centred second attachment evolution
Differentiate at a fixed centering coefficient and use orthogonality to remove the derivative of
the projection.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary917
noncomputable section
open Auxiliary93 (Site)

variable {L : ℕ} {β : ℝ≥0}

private abbrev coeff (L : ℕ) (β : ℝ≥0) (m : ℕ) :=
  br L β (fun A => a A * S L β m A) / chiReal L β

private abbrev energy (L : ℕ) (β : ℝ≥0) (d : ℝ) :=
  br L β (fun A => residual L β 2 d A ^ 2)

private theorem square_card (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun A => a A ^ 2) (ρ L β) ∧ (∫ A, a A ^ 2 ∂ρ L β) = chiReal L β := by
  have he : (∫⁻ A, ENNReal.ofReal (a A ^ 2) ∂ρ L β) = susceptibility L β := by
    change _ = ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β
    rw [lintegral_comp_cluster_eq_tsum hβ (fun K => (K.encard : ℝ≥0∞))]
    simp only [ρ,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,smul_eq_mul,
      r,Auxiliary93.rootProb,a,ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe]
    refine tsum_congr fun A => ?_
    rcases A.eq_empty_or_nonempty with rfl|ha
    · simp
    rw [pow_two, ← mul_assoc, ENNReal.div_mul_cancel
      (by exact_mod_cast (Finset.card_pos.mpr ha).ne') (by simp)]
  have hm := (measurable_of_countable (fun A => a A ^ 2)).aestronglyMeasurable (μ := ρ L β)
  constructor
  · refine ⟨hm, ?_⟩
    simp only [HasFiniteIntegral,Real.eNorm_eq_ofReal (sq_nonneg _), he]
    exact susceptibility_lt_top hβ
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun A => sq_nonneg (a A)) hm,
    he,chiReal_coe]

private theorem int_card_S (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    Integrable (fun A => a A * S L β m A) (ρ L β) := by
  apply ((square_card hβ).1.mul_const (volumeMoment L β m).toReal).mono'
    (measurable_of_countable _).aestronglyMeasurable
  refine Eventually.of_forall fun A => ?_
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (volumeMoment_lt_top hβ m).ne) (Auxiliary49.attachMoment_le hL β A m)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  simp only [a,S,norm_mul,Real.norm_natCast,Real.norm_of_nonneg ENNReal.toReal_nonneg,
    pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

-- The correction to the energy at a fixed coefficient is quadratic.
private theorem energy_move (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℝ) :
    energy L β (coeff L β 2) = energy L β d - (coeff L β 2 - d)^2 * chiReal L β := by
  let c := coeff L β 2
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hc : (∫ A, a A * S L β 2 A ∂ρ L β) = c * chiReal L β := by
    dsimp only [c,coeff]
    rw [br_eq hβ,div_mul_cancel₀ _ hx.ne']
  have hs : Integrable (fun A => S L β 2 A ^ 2) (ρ L β) := by
    apply ((square_card hβ).1.mul_const ((volumeMoment L β 2).toReal ^ 2)).mono'
      (measurable_of_countable _).aestronglyMeasurable
    refine Eventually.of_forall fun A => ?_
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (volumeMoment_lt_top hβ 2).ne) (Auxiliary49.attachMoment_le hL β A 2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h _
  have hv (u : ℝ) : energy L β u = (∫ A, S L β 2 A ^ 2 ∂ρ L β) -
      2 * u * (c * chiReal L β) + u ^ 2 * chiReal L β := by
    rw [energy, br_eq hβ, ← hc, ← (square_card hβ).2, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub hs ((int_card_S hL hβ 2).const_mul (2*u))]
    erw [← integral_add (hs.sub ((int_card_S hL hβ 2).const_mul (2*u)))
        ((square_card hβ).1.const_mul (u^2))]
    exact integral_congr_ae (Eventually.of_forall fun A => by simp only [residual,Pi.sub_apply]; ring)
  rw [hv,hv]
  dsimp only [c]
  ring

private theorem score_bound (f : Block → ℝ) (K : ℝ)
    (h : ∀ A, ‖f A‖ ≤ K * a A ^ 2) (B : Set Site) (hf : B.Finite) (hn : B.Nonempty) :
    ‖score f B‖ ≤ K * (B.encard : ℝ≥0∞).toReal ^ 1 := by
  obtain ⟨A,rfl⟩ := hf.exists_finset_coe
  have hp : 0 < a A := by exact_mod_cast Finset.card_pos.mpr (Finset.coe_nonempty.mp hn)
  simp only [score,finLift_coe,Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, norm_div, Real.norm_natCast, pow_one]
  rw [div_le_iff₀ hp]
  simpa only [a,pow_two,mul_assoc] using h A

private theorem param (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hβb : β < b) (f g : ℝ → Block → ℝ) (K : ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A, ‖f t A‖ ≤ K * a A ^ 2)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A, ‖g t A‖ ≤ K * a A ^ 2)
    (hd : ∀ A, ∀ t ∈ Set.Icc (0 : ℝ) b,
      HasDerivWithinAt (fun s => f s A) (g t A) (Set.Ici 0) t) :
    HasDerivWithinAt (fun t : ℝ => br L t.toNNReal (f t))
      ((∫ ω, ∑' C : others ω, (mergeRate L (cluster ω 0) C).toReal *
        (score (f β) (cluster ω 0 ∪ C) - score (f β) (cluster ω 0)) ∂percolationMeasure L β)
        + br L β (g β)) (Set.Ici 0) (β : ℝ) := by
  refine Common.ParametricScore.rootScore_param_hasDerivWithinAt_of_inputs
    (fun _ hl p hp _ K hf _ h => Common.RootScore.rootScore_hasDerivWithinAt hl p hp K hf h)
    (fun _ hl p hp _ h => Common.RootScore.rootScoreOff_flux_bound_continuous_integral hl p hp h)
    hL 1 le_rfl hb (fun t => score (f t)) (fun t => score (g t)) K
    (fun t ht => score_bound _ K (hf t ht)) (fun t ht => score_bound _ K (hg t ht)) ?_ hβb
  intro A t ht
  simp only [score,finLift_coe]
  exact ((hd A t ht).mono Set.Icc_subset_Ici_self).div_const _

-- Uniform bounds on a closed subcritical interval come from the exterior
-- root score. The supplied derivative will identify g at the base point.
private theorem window_data (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∃ (K : ℝ) (g : ℝ → Block → ℝ), 0 ≤ K ∧
    ∀ t ∈ Set.Icc (0 : ℝ) b, ∀ A,
      ‖S L t.toNNReal 2 A‖ ≤ K * a A ∧ ‖g t A‖ ≤ K * a A ∧
      HasDerivWithinAt (fun s : ℝ => S L s.toNNReal 2 A) (g t A) (Set.Ici 0) t := by
  obtain ⟨K,h⟩ := Common.ParametricScore.attachMoment_hasDerivWithinAt_of_inputs
    (fun _ hl p hp _ k hf U x hx _ h =>
      Common.RootScore.rootScoreOff_hasDerivWithinAt hl p hp k hf U x hx h)
    (fun _ hl p hp _ h => Common.RootScore.rootScoreOff_flux_bound_continuous_integral hl p hp h)
    hL 2 (by decide) hb
  refine ⟨|K|, fun t A => derivWithin (fun s : ℝ => S L s.toNNReal 2 A) (Set.Ici 0) t,
    abs_nonneg _,?_⟩
  intro t ht A
  have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_mono ht.2
  have hd := (h A).1 t.toNNReal htb
  rw [Real.coe_toNNReal t ht.1] at hd
  have hu := uniqueDiffOn_Ici (0 : ℝ) t ht.1
  have hk : K * a A ≤ |K| * a A := mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
  refine ⟨((h A).2.2.1 t ht).trans hk, ?_, hd.differentiableWithinAt.hasDerivWithinAt⟩
  dsimp only [S]
  rw [hd.derivWithin hu]
  exact ((h A).2.1 t ht).trans hk

private theorem energy_deriv (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (v : Block → ℝ) (hv : ∀ A, HasDerivWithinAt (fun t : ℝ => S L t.toNNReal 2 A)
      (v A) (Set.Ici 0) (β : ℝ)) :
    let e := residual L β 2 (coeff L β 2)
    HasDerivWithinAt (fun t : ℝ => energy L t.toNNReal (coeff L t.toNNReal 2))
      ((∫ ω, ∑' C : others ω, (mergeRate L (cluster ω 0) C).toReal *
        delta e (cluster ω 0) C ∂percolationMeasure L β) +
        br L β (fun A => 2 * e A * v A)) (Set.Ici 0) (β : ℝ) := by
  intro e
  obtain ⟨b,hb₀,hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hβb := ENNReal.coe_lt_coe.mp hb₀
  obtain ⟨K,g,hK,h⟩ := window_data hL hb
  have ha (t) (ht : t ∈ Set.Icc (0 : ℝ) b) (A : Block) := (h t ht A).1
  have hm (A : Block) (y : ℝ) (hy : ‖y‖ ≤ K * a A) :
      ‖a A * y‖ ≤ K * a A ^ 2 := by
    rw [norm_mul, a, Real.norm_natCast, pow_two, ← mul_assoc, mul_comm K, mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have hnum := param hL hb hβb (fun t A => a A * S L t.toNNReal 2 A)
    (fun t A => a A * g t A) K (fun t ht A => hm A _ (ha t ht A))
    (fun t ht A => hm A _ (h t ht A).2.1) (fun A t ht => (h t ht A).2.2.const_mul _)
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hχ := Auxiliary2967.chi_deriv_of_pos (Auxiliary243.flowG_pos hL hβ) hx
  have hc : DifferentiableWithinAt ℝ (fun t : ℝ => coeff L t.toNNReal 2) (Set.Ici 0) (β : ℝ) := by
    simp only [coeff,chiReal_coe]
    exact (hnum.div hχ hx.ne').differentiableWithinAt
  let d := coeff L β 2
  let M := K + ‖d‖
  have hM : 0 ≤ M := add_nonneg hK (norm_nonneg _)
  have he (t) (ht : t ∈ Set.Icc (0 : ℝ) b) (A : Block) :
      ‖residual L t.toNNReal 2 d A‖ ≤ M * a A := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, a, Real.norm_natCast, show M = K + ‖d‖ from rfl, add_mul]
    exact add_le_add_left (ha t ht A) _
  have hf := param hL hb hβb (fun t A => residual L t.toNNReal 2 d A ^ 2)
    (fun t A => 2 * residual L t.toNNReal 2 d A * g t A) (2 * M ^ 2)
    (by
      intro t ht A
      rw [norm_pow,mul_assoc,← mul_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (he t ht A) _).trans
        (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))
    (by
      intro t ht A
      have hg : ‖g t A‖ ≤ M * a A := (h t ht A).2.1.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (Nat.cast_nonneg _))
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        mul_assoc, mul_assoc, ← mul_pow, pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (he t ht A) hg (norm_nonneg _)
        ((norm_nonneg _).trans (he t ht A))) (by norm_num))
    (by
      intro A t ht
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, residual] using
        (((h t ht A).2.2.sub_const (d * a A)).fun_pow 2))
  have hz : HasDerivWithinAt (fun t : ℝ =>
      (coeff L t.toNNReal 2 - d)^2 * chiReal L t.toNNReal) 0 (Set.Ici 0) (β : ℝ) := by
    simp only [chiReal_coe]
    simpa [d,chiReal] using (((hc.hasDerivWithinAt.sub_const d).fun_pow 2).fun_mul hχ)
  have hmem : (β : ℝ) ∈ Set.Ici (0 : ℝ) := β.coe_nonneg
  have hg : g β = v := by
    funext A
    have hu := uniqueDiffOn_Ici (0 : ℝ) (β : ℝ) hmem
    exact ((h β ⟨β.coe_nonneg,by exact_mod_cast hβb.le⟩ A).2.2.derivWithin hu).symm.trans
      ((hv A).derivWithin hu)
  simp only [Real.toNNReal_coe,hg] at hf
  refine ((hf.fun_sub hz).congr_deriv (sub_zero _)).congr_of_eventuallyEq_of_mem ?_ hmem
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (β : ℝ) < b by exact_mod_cast hβb))] with t ht
  have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_mono ht.le
  exact energy_move hL ((ENNReal.coe_le_coe.mpr htb).trans_lt hb) d

private abbrev pair (L : ℕ) (β : ℝ≥0) (e : Block → ℝ) (f : Block → Block → ℝ) :=
  ∫ p, e p.1 * f p.1 p.2 ∂ν L β

private theorem pair_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (e : Block → ℝ) (f : Block → Block → ℝ)
    (hi : Integrable (fun p => e p.1 * f p.1 p.2) (ν L β)) :
    pair L β e f = br L β (fun A => e A * T L β A (f A)) := by
  rw [br_eq hβ]
  exact (weighted e f hi).2

private theorem pair_add (e : Block → ℝ) (f g h : Block → Block → ℝ) (k : ℝ)
    (hg : Integrable (fun p => e p.1 * g p.1 p.2) (ν L β))
    (hh : Integrable (fun p => e p.1 * h p.1 p.2) (ν L β))
    (hf : ∀ A C, f A C = g A C + k * h A C) :
    pair L β e f = pair L β e g + k * pair L β e h := by
  unfold pair
  rw [← integral_const_mul, ← integral_add hg (hh.const_mul k)]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp only [hf]; ring)

-- Orthogonality removes the projection from both power marginals.
private theorem pair_pow (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℝ) (h0 : br L β (fun A => residual L β 2 d A * a A) = 0)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (k : ℝ) :
    let e := residual L β 2 d
    pair L β e (fun _ C => a C ^ m) =
      br L β (fun A => e A * residual L β m k A) := by
  intro e
  have hc : Good L β (fun p => a p.2 ^ m) := by
    rcases hm with rfl|rfl
    · simpa only [pow_one] using card₂ L β
    exact (card₂ L β).sq
  have hi := weighted e (fun _ C => a C ^ m)
    (((good_e hL hβ 2 d _ (card₁ L β)).mul hc).int hL hβ)
  simp only [T_pow hβ _ m hm] at hi
  have hj : Integrable (fun A => e A * a A) (ρ L β) := by
    have he : (fun A => e A * a A) = fun A => a A * S L β 2 A - d * a A ^ 2 := by
      funext A
      simp only [e,residual]
      ring
    rw [he]
    exact (int_card_S hL hβ 2).sub ((square_card hβ).1.const_mul d)
  rw [br_eq hβ] at h0
  have hz : (∫ A, e A * a A ∂ρ L β) = 0 := h0
  rw [br_eq hβ]
  unfold pair
  rw [hi.2]
  calc
    _ = (∫ A, e A * S L β m A ∂ρ L β) - k * ∫ A, e A * a A ∂ρ L β := by simp [hz]
    _ = _ := by
      rw [← integral_const_mul, ← integral_sub hi.1 (hj.const_mul k)]
      exact integral_congr_ae (Eventually.of_forall fun A => by simp only [residual,e]; ring)

private abbrev B (L : ℕ) (β : ℝ≥0) (A C : Block) :=
  loss L β 2 C A + 2 * a C * loss L β 1 C A
private abbrev H (L : ℕ) (β : ℝ≥0) (A C : Block) :=
  loss L β 2 A C + 2 * loss L β 2 C A + 2 * a C * loss L β 1 C A
private abbrev v (L : ℕ) (β : ℝ≥0) (A : Block) :=
  T L β A (S L β 2) + 2 * T L β A (fun C => a C * S L β 1 C) - T L β A (B L β A)

private theorem good_B (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Good L β (fun p => B L β p.1 p.2) :=
  (good_loss hL hβ 2 (by decide) Prod.snd Prod.fst (card₂ L β)).add
    (((Good.const L β 2).mul (card₂ L β)).mul
      (good_loss hL hβ 1 (by decide) Prod.snd Prod.fst (card₂ L β)))

private theorem good_D (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Good L β (D L β) :=
  (good_loss hL hβ 2 (by decide) Prod.fst Prod.snd (card₁ L β)).add
    (good_loss hL hβ 2 (by decide) Prod.snd Prod.fst (card₂ L β))

private theorem drift (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (e : Block → ℝ) (he : Good L β (fun p => e p.1)) :
    br L β (fun A => 2 * e A * v L β A) =
      2 * (pair L β e (fun _ => S L β 2) +
        2 * pair L β e (fun _ C => a C * S L β 1 C) - pair L β e (B L β)) := by
  have h₂ := weighted e (fun _ => S L β 2)
    ((he.mul (good_S hL hβ 2 Prod.snd (card₂ L β))).int hL hβ)
  have h₁ := weighted e (fun _ C => a C * S L β 1 C)
    ((he.mul ((card₂ L β).mul (good_S hL hβ 1 Prod.snd (card₂ L β)))).int hL hβ)
  have hb := weighted e (B L β) ((he.mul (good_B hL hβ)).int hL hβ)
  unfold pair
  rw [br_eq hβ, h₂.2, h₁.2, hb.2, ← integral_const_mul (2 : ℝ)
      (fun A => e A * T L β A (fun C => a C * S L β 1 C)),
    ← integral_add h₂.1 (h₁.1.const_mul 2)]
  erw [← integral_sub (h₂.1.add (h₁.1.const_mul 2)) hb.1, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun A => by simp only [v, Pi.add_apply]; ring)

-- Expand the two exterior attachments and combine the two loss rows.
private theorem collect (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d k : ℝ) (h0 : br L β (fun A => residual L β 2 d A * a A) = 0) :
    let e := residual L β 2 d
    let u := residual L β 1 k
    pair L β e (fun _ => e) - 2 * pair L β e (fun A C => D L β (A,C)) +
        br L β (fun A => 2 * e A * v L β A) =
      4 * k * energy L β d + 3 * br L β (fun A => e A * T L β A e) +
        2 * d * br L β (fun A => e A * u A) +
        4 * br L β (fun A => e A * T L β A (fun C => a C * u C)) -
        2 * br L β (fun A => e A * T L β A (H L β A)) := by
  intro e u
  have he : Good L β (fun p => e p.1) := good_e hL hβ 2 d _ (card₁ L β)
  have hq := (he.mul (good_e hL hβ 2 d Prod.snd (card₂ L β))).int hL hβ
  have hu := (he.mul ((card₂ L β).mul (good_e hL hβ 1 k Prod.snd (card₂ L β)))).int hL hβ
  have h₁ := pair_add e (fun _ => S L β 2) (fun _ => e) (fun _ C => a C ^ 1) d hq
    (by simpa only [pow_one] using (he.mul (card₂ L β)).int hL hβ)
    (by intro A C; simp [e,residual])
  have h₂ := pair_add e (fun _ C => a C * S L β 1 C) (fun _ C => a C * u C)
    (fun _ C => a C ^ 2) k hu ((he.mul (card₂ L β).sq).int hL hβ)
    (by intro A C; unfold u residual; ring)
  have hH := pair_add e (H L β) (B L β) (fun A C => D L β (A,C)) 1
    ((he.mul (good_B hL hβ)).int hL hβ) ((he.mul (good_D hL hβ)).int hL hβ)
    (by intro A C; simp only [H,B,D]; ring)
  have hi : Good L β (fun p => H L β p.1 p.2) := by
    have h : (fun p : Pair => H L β p.1 p.2) = fun p => B L β p.1 p.2 + D L β p := by
      funext p; simp only [H,B,D]; ring
    rw [h]
    exact (good_B hL hβ).add (good_D hL hβ)
  rw [pair_pow hL hβ d h0 1 (Or.inl rfl) k] at h₁
  rw [pair_pow hL hβ d h0 2 (Or.inr rfl) d] at h₂
  have hE : br L β (fun A => e A * e A) = energy L β d := by
    simp only [energy,e,pow_two]
  rw [drift hL hβ e he,h₁,h₂,← pair_eq hβ e (fun _ => e) hq,
    ← pair_eq hβ e (fun _ C => a C * u C) hu,
    ← pair_eq hβ e (H L β) ((he.mul hi).int hL hβ), hH]
  dsimp only [e] at hE
  dsimp only [u,e]
  rw [hE]
  ring

private abbrev Y (L : ℕ) (β : ℝ≥0) :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
      finLift (fun A' => finLift (fun C' => ENNReal.ofReal (D L β (A',C') ^ 2)) C) A)

private theorem Y_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hy : Y L β < ⊤) :
    (∫ p, D L β p ^ 2 ∂ν L β) = (Y L β).toReal := by
  have h : (∫⁻ p, ENNReal.ofReal (D L β p ^ 2) ∂ν L β) = Y L β :=
    pair_lint hβ (fun p => ENNReal.ofReal (D L β p ^ 2))
  have hm := (measurable_of_countable (fun p => ENNReal.ofReal (D L β p ^ 2))).aemeasurable
    (μ := ν L β)
  rw [← h, ← integral_toReal hm (ae_lt_top' hm (h.trans_lt hy).ne)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

end
end Auxiliary917

open Auxiliary917 in
/-- Unnormalized evolution of the centred second attachment moment: with `e_m = S_m - c_m a`, `⟨·⟩`
the per-vertex cluster average and `H₂(A) = 𝔼^A ∑_C W(A,C) [ℓ₂(A,C) + 2ℓ₂(C,A) + 2|C|ℓ₁(C,A)]`,
`∂_β⟨e₂²⟩ = 4c₁⟨e₂²⟩ + 3⟨e₂, T e₂⟩ + 2c₂⟨e₂ e₁⟩ + 4⟨e₂, T(a e₁)⟩ - 2⟨e₂ H₂⟩ + 𝒴₂`, where `𝒴₂ = Y₂/2`
is the squared merger loss "corresponding" to `𝒴`: at a merger `e₂(A ∪ C) = e₂(A) + e₂(C) - ℓ₂(A,C)
- ℓ₂(C,A)` (additivity of `S₂` up to the deletion losses and of `a`). -/
theorem second_attachment_unnormalized_derivative_of_centering {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let T := fun (A : Finset Site) (f : Finset Site → ℝ) =>
      ∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C ∂percolationMeasure L β
    let H₂ := fun A => T A (fun C => ℓ 2 A C + 2 * ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)
    let Y₂ := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => ENNReal.ofReal ((ℓ 2 A' C' + ℓ 2 C' A') ^ 2)) C) A)
    let E2 := fun b => clusterAverageReal L b (finLift fun A => e b 2 A ^ 2)
    let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
    let μ := percolationMeasure L β
    let Tint := fun (A : Finset Site) (f : Finset Site → ℝ) (ω : Bond → Bool) =>
      ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C
    br (fun A => e β 2 A * a A) = 0 →
    Y₂ < ⊤ →
    (∀ A : Finset Site,
      attachMoment L β A 1 < ⊤ ∧ attachMoment L β A 2 < ⊤ ∧
      Integrable (Tint A (S β 2)) μ ∧
      Integrable (Tint A (fun C => (C.card : ℝ) * S β 1 C)) μ ∧
      Integrable (Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)) μ ∧
      HasDerivWithinAt (fun b : ℝ => S b.toNNReal 2 A)
        ((∫ ω, Tint A (S β 2) ω ∂μ) +
          2 * (∫ ω, Tint A (fun C => (C.card : ℝ) * S β 1 C) ω ∂μ) -
          ∫ ω, Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A) ω ∂μ)
        (Set.Ici 0) (β : ℝ)) →
    HasDerivWithinAt (fun b : ℝ => E2 b.toNNReal)
      (4 * c β 1 * E2 β + 3 * br (fun A => e β 2 A * T A (e β 2)) +
        2 * c β 2 * br (fun A => e β 2 A * e β 1 A) +
        4 * br (fun A => e β 2 A * T A (fun C => a C * e β 1 C)) -
        2 * br (fun A => e β 2 A * H₂ A) + Y₂.toReal / 2)
      (Set.Ici 0) (β : ℝ) := by
  intro Site a S c e ℓ T H₂ Y₂ E2 br μ Tint h0 hy hf
  have hv : ∀ A, HasDerivWithinAt (fun t : ℝ => S t.toNNReal 2 A) (v L β A)
      (Set.Ici 0) (β : ℝ) := fun A => (hf A).2.2.2.2.2
  refine (energy_deriv hL hβ (v L β) hv).congr_deriv ?_
  rw [merger_flux hL hβ (coeff L β 2), Y_eq hβ hy, add_right_comm]
  exact congrArg (fun z => z + (Y L β).toReal / 2) (collect hL hβ (c β 2) (c β 1) h0)

end Z6
