module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.ThreeMarkNormalizedEvolutionBoundAux
import all Z6.Evolution.ContactoperatorSelfAdjoint
import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Foundations.ClusterConditioning
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.PhiBounds
import all Z6.Proofs.FourierAttachmentReciprocalEvolution
import TauCeti.Analysis.Fourier.Monomial
/-!
# Three Fourier marks under the merger flow
Differentiate the rooted score, symmetrize the two orientations, and condition on the exterior for
each singleton mark.
-/
public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary834.ThreeMark
open Auxiliary2965 (Site Config size)
open Auxiliary265
open Classical
abbrev Freq := Fin 3 → UnitAddTorus (Fin 6)
variable {L : ℕ} {β : ℝ≥0} (k : Freq)

noncomputable def two (i : Fin 3) (A : Set Site) :=
  ∏ j ∈ Finset.univ.erase i, fourierMark (k j) A
noncomputable def three (A : Set Site) := ∏ j, fourierMark (k j) A
noncomputable def score (A : Set Site) := cardC A ^ 2 * three k A
noncomputable def delta (L : ℕ) : Kernel := fun A B =>
  if A.Finite ∧ B.Finite then
    ((mergeRate L A B).toReal : ℂ) * (score k (A ∪ B) - score k A) / cardC B else 0
noncomputable def singleK (L : ℕ) (i : Fin 3) : Kernel :=
  Auxiliary45.pairKernelTerm L (fun A => conj (cardC A * two k i A)) (fourierMark (k i))

theorem two_mul_mark (i : Fin 3) (A : Set Site) :
    two k i A * fourierMark (k i) A = three k A :=
  Finset.prod_erase_mul _ (fun j => fourierMark (k j) A) (Finset.mem_univ i)

theorem mark_le (A : Set Site) (s : Finset (Fin 3)) :
    ‖∏ i ∈ s, fourierMark (k i) A‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_fourierMark_le _ _

theorem score_le (A : Set Site) : ‖score k A‖ ≤ (size A).toReal ^ 2 := by
  rw [score, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right (sq_nonneg _) (mark_le k A _)

theorem card_ne {A : Set Site} (hf : A.Finite) (ha : A.Nonempty) : cardC A ≠ 0 := by
  obtain ⟨s,rfl⟩ := hf.exists_finset_coe
  simpa [cardC, size] using (Finset.card_pos.mpr (Finset.coe_nonempty.mp ha)).ne'

theorem norm_card {A : Set Site} (ha : A.Finite) : ‖cardC A‖ₑ = size A := by
  obtain ⟨s,rfl⟩ := ha.exists_finset_coe
  simp [← ofReal_norm, cardC, size]

theorem norm_rate (L : ℕ) (A B : Set Site) :
    ‖((mergeRate L A B).toReal : ℂ)‖ₑ ≤ mergeRate L A B := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem card_shift (z : Site) (A : Set Site) :
    cardC ((· + z) '' A) = cardC A := by rw [cardC, Auxiliary818.size_image_add]

theorem mark_shift (z : Site) {A : Set Site} (hA : A.Finite) (s : Finset (Fin 3)) :
    (∏ i ∈ s, fourierMark (k i) ((· + z) '' A)) =
      (∏ i ∈ s, mFourier z (k i)) * ∏ i ∈ s, fourierMark (k i) A := by
  open scoped Pointwise in
  have he : (· + z) '' A = z +ᵥ A := by ext; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm z]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [he]; exact isCovariant_fourierMark _ _ hA z

theorem phase (hk : ∑ i, k i = 0) (z : Site) : (∏ i, mFourier z (k i)) = 1 := by
  rw [Fin.sum_univ_three] at hk
  rw [Fin.prod_univ_three, ← mFourier_apply_add, ← mFourier_apply_add, hk]
  simp [mFourier]

theorem score_shift (hk : ∑ i, k i = 0) (z : Site) {A : Set Site} (hA : A.Finite) :
    score k ((· + z) '' A) = score k A := by
  rw [score, score, card_shift, three, mark_shift k z hA, phase k hk, one_mul]; rfl

theorem delta_regular (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hk : ∑ i, k i = 0) : Regular L β (delta k L) := by
  refine ⟨valid_bound hL hβ ?_, fun A B h => ite_eq_right h, ?_⟩
  · intro A B ha hb hn
    rw [delta, ite_eq_left ⟨ha,hb⟩, ← norm_card hb, ← eNorm_mul,
      mul_div_cancel₀ _ (card_ne hb hn), eNorm_mul, norm_card hb]
    refine mul_le_mul' (norm_rate ..) (eNorm_sub_le.trans ?_)
    have h (S : Set Site) : ‖score k S‖ₑ ≤ size S ^ 2 := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (score_le k S)).trans ?_
      rw [← ENNReal.toReal_pow]; exact ENNReal.ofReal_toReal_le
    have hu : size (A ∪ B) ≤ size A + size B := by
      rw [← ENat.toENNReal_add]; exact ENat.toENNReal_le.2 (Set.encard_union_le A B)
    rw [two_mul]
    exact add_le_add ((h _).trans (pow_le_pow_left' hu _))
      ((h _).trans (pow_le_pow_left' le_self_add _))
  · intro z A B
    simp only [delta, Set.finite_image_iff (add_left_injective z).injOn, Auxiliary45.mergeRate_shift,
      card_shift, ← Set.image_union]
    split_ifs with h
    · rw [score_shift k hk z (h.1.union h.2), score_shift k hk z h.1]
    · rfl

theorem single_regular (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hk : ∑ i, k i = 0) (i : Fin 3) : Regular L β (singleK k L i) := by
  refine ⟨valid_bound hL hβ ?_, fun A B h => ite_eq_right h, ?_⟩
  · intro A B ha hb _
    have h : ‖two k i A‖ₑ * ‖fourierMark (k i) B‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_one.mpr ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_fourierMark_le _ _)).trans (mark_le k A _))
    simp only [singleK, Auxiliary45.pairKernelTerm, ite_eq_left (And.intro ha hb), starRingEnd_self_apply, eNorm_mul,
      norm_card ha, mul_assoc]
    rw [mul_left_comm (size B), ← mul_assoc (size B)]
    refine mul_le_mul' (norm_rate ..) ?_
    rw [sq, two_mul]
    exact (mul_le_of_le_one_right' h).trans ((mul_le_mul' le_add_self le_self_add).trans le_self_add)
  · intro z A B
    simp only [singleK, Auxiliary45.pairKernelTerm, Set.finite_image_iff (add_left_injective z).injOn,
      Auxiliary45.mergeRate_shift, starRingEnd_self_apply, card_shift]
    split_ifs with h
    · have hb := mark_shift k z h.2 {i}
      rw [Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton] at hb
      rw [two, mark_shift k z h.1, hb]
      have hp := (Finset.prod_erase_mul _ (fun j => mFourier z (k j)) (Finset.mem_univ i)).trans
        (phase k hk z)
      unfold two
      linear_combination (mergeRate L A B).toReal * cardC A *
        (∏ j ∈ Finset.univ.erase i, fourierMark (k j) A) * fourierMark (k i) B * hp
    · rfl

theorem mark_add (θ : UnitAddTorus (Fin 6)) {A B : Set Site} (ha : A.Finite) (hb : B.Finite)
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    cardC (A ∪ B) * fourierMark θ (A ∪ B) =
      cardC A * fourierMark θ A + cardC B * fourierMark θ B := by
  have he (S : Set Site) (hf : S.Finite) (hn : S.Nonempty) :
      cardC S * fourierMark θ S = ∑' x : S, mFourier (x : Site) θ :=
    mul_inv_cancel_left₀ (card_ne hf hn) _
  rw [he _ (ha.union hb) (hA.mono subset_union_left), he _ ha hA, he _ hb hB]
  obtain ⟨s,rfl⟩ := ha.exists_finset_coe
  obtain ⟨t,rfl⟩ := hb.exists_finset_coe
  rw [← Finset.coe_union, Finset.tsum_subtype' _ (fun x => mFourier x θ),
    Finset.tsum_subtype' _ (fun x => mFourier x θ), Finset.tsum_subtype' _ (fun x => mFourier x θ)]
  exact Finset.sum_union (Finset.disjoint_coe.mp hd)

theorem expand_three (a b : ℂ) (x y : Fin 3 → ℂ) :
    (∏ i, (a * x i + b * y i)) - a ^ 3 * ∏ i, x i - b ^ 3 * ∏ i, y i =
      ∑ i, (a ^ 2 * b * (∏ j ∈ Finset.univ.erase i, x j) * y i +
        b ^ 2 * a * (∏ j ∈ Finset.univ.erase i, y j) * x i) := by
  simp only [Fin.prod_univ_three, Fin.sum_univ_three,
    show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
  simp
  ring

theorem merge_identity (L : ℕ) (A B : Set Site) (ha : A.Finite) (hb : B.Finite)
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    delta k L A B + delta k L B A = ∑ i, (singleK k L i A B + singleK k L i B A) := by
  have hab : cardC (A ∪ B) = cardC A + cardC B := by
    unfold cardC size
    rw [Set.encard_union_eq hd, ENat.toENNReal_add, ENNReal.toReal_add, Complex.ofReal_add]
    · simpa using ha
    · simpa using hb
  have hu : cardC (A ∪ B) * score k (A ∪ B) =
      ∏ i, (cardC A * fourierMark (k i) A + cardC B * fourierMark (k i) B) := by
    simp_rw [← mark_add _ ha hb hA hB hd, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, score, three]
    ring
  have he := expand_three (cardC A) (cardC B) (fun i => fourierMark (k i) A)
    (fun i => fourierMark (k i) B)
  rw [← hu, hab] at he
  simp only [delta, singleK, Auxiliary45.pairKernelTerm, ha, hb, and_self, ↓reduceIte,
    union_comm B A, Auxiliary45.mergeRate_symm L B A, starRingEnd_self_apply]
  field_simp [card_ne ha hA, card_ne hb hB]
  simp only [score, two, three, Fin.sum_univ_three] at he ⊢
  linear_combination (mergeRate L A B).toReal * he

noncomputable def raw (L : ℕ) (b : ℝ) :=
  ∫ ω, score k (cluster ω 0) ∂percolationMeasure L b.toNNReal

theorem near_sub (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᶠ b : ℝ in 𝓝[Ici 0] (β : ℝ), (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
  mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
    continuous_const).mem_nhds (by simpa using hβ))

theorem raw_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω => score k (cluster ω 0)) (percolationMeasure L β) := by
  refine ⟨aestronglyMeasurable_comp_cluster hβ _, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono ?_) (volumeMoment_lt_top hβ 2)
  intro ω
  dsimp only
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (score_le k _)).trans ?_
  rw [← ENNReal.toReal_pow]
  exact ENNReal.ofReal_toReal_le

theorem box_to_lattice (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hk : ∑ i, k i = 0)
    (hd : ∀ F : Set Site → ℝ, (∀ A, ‖F A‖ ≤ (size A).toReal ^ 2) →
      HasDerivWithinAt (latticeScore L F)
        (∫ ω, ∑' B : Others ω, (mergeRate L (cluster ω 0) B).toReal *
          (F (cluster ω 0 ∪ B) - F (cluster ω 0)) ∂percolationMeasure L β) (Ici 0) (β : ℝ)) :
    HasDerivWithinAt (raw k L) (∑ i, evalPair L β (singleK k L i)) (Ici 0) (β : ℝ) := by
  have hr := delta_regular k hL hβ hk
  rw [← eval_eq_sum hβ hr _ (single_regular k hL hβ hk) (merge_identity k L)]
  have hp (p : ℂ →L[ℝ] ℝ) (h : ∀ z, ‖p z‖ ≤ ‖z‖) :
      HasDerivWithinAt (fun b => p (raw k L b)) (p (evalPair L β (delta k L))) (Ici 0) (β : ℝ) := by
    have hv := hr.1
    have ht := hd (fun A => p (score k A)) fun A => (h _).trans (score_le k A)
    have hv' (b : ℝ) (hb : (b.toNNReal : ℝ≥0∞) < criticalIntensity L) :
        p (raw k L b) = latticeScore L (fun A => p (score k A)) b :=
      (p.integral_comp_comm (raw_integrable k hb)).symm
    refine (ht.congr_of_eventuallyEq (f₁ := fun b => p (raw k L b))
      ((near_sub hβ).mono hv') (hv' β (by simpa using hβ))).congr_deriv ?_
    rw [evalPair, ← p.integral_comp_comm (hv.integrable hβ hr.2.1)]
    apply integral_congr_ae
    filter_upwards [hv.sum hβ, Auxiliary45.ae_all_clusters_finite hβ] with ω hs hf
    rw [total, p.map_tsum hs]
    refine tsum_congr fun B => ?_
    obtain ⟨B, ⟨x,rfl⟩, _⟩ := B
    rw [delta, ite_eq_left ⟨hf _, hf _⟩, mul_div_cancel₀ _ (card_ne (hf x)
      ⟨x, mem_cluster_self _ _⟩), ← Complex.real_smul, map_smul, map_sub, smul_eq_mul]
  have hre := hp Complex.reCLM (fun z => Complex.abs_re_le_norm z)
  have him := hp Complex.imCLM (fun z => Complex.abs_im_le_norm z)
  simpa only [Pi.add_def, Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im] using
    hre.ofReal_comp.add (him.ofReal_comp.mul_const Complex.I)

noncomputable def wt (L : ℕ) (β : ℝ≥0) (i : Fin 3) (A : Set Site) :=
  conj ((normalizedVolume L β A : ℂ) * two k i A)
noncomputable def Q (L : ℕ) (β : ℝ≥0) := volumeBiasedComplex L β
  (fun _ A => (normalizedVolume L β A : ℂ) * three k A)
noncomputable def err (L : ℕ) (β : ℝ≥0) (i : Fin 3) :=
  clusterInner L β (wt k L β i) (markResidual L β (k i))
noncomputable def mass (L : ℕ) (b : ℝ) := chiReal L b * zetaReal L b
noncomputable def speed (L : ℕ) (b : ℝ) := derivWithin (flowTime L) (Ici 0) b

theorem q_inner (i : Fin 3) : clusterInner L β (wt k L β i) (fourierMark (k i)) = Q k L β := by
  unfold clusterInner Q
  congr 1
  funext ω A
  rw [wt, starRingEnd_self_apply, mul_assoc, two_mul_mark]

theorem mass_pos {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    0 < mass L b := mul_pos (chiReal_pos hb) (zero_lt_one.trans_le (one_le_zetaReal hb))

theorem raw_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    raw k L β = (mass L β : ℂ) * Q k L β := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := Complex.ofReal_ne_zero.mpr (chiReal_pos hb).ne'
  have hz := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (one_le_zetaReal hb)).ne'
  rw [raw, Real.toNNReal_coe, Q, volumeBiasedComplex, ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [score, cardC, size, mass, normalizedVolume, Complex.ofReal_mul, Complex.ofReal_div]
  field_simp

theorem single_eq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hk : ∑ i, k i = 0) (i : Fin 3) :
    evalPair L β (singleK k L i) = (speed L β : ℂ) * (mass L β : ℂ) *
      clusterInner L β (wt k L β i) (contactOperator L β (fourierMark (k i))) := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  have hz := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (one_le_zetaReal hb)).ne'
  let f := fun A => conj (cardC A * two k i A)
  have he := pairInner_eq_bracket hβ hG hχ
    (fun A _ he => cluster_conditioning_indep L β A 0 he)
    f (fourierMark (k i)) (single_regular k hL hβ hk i).1
  rw [Auxiliary45.rootBracketComplex_pairTerm_eq_row hβ] at he
  change clusterInner L β f _ = _ * evalPair L β (singleK k L i) at he
  have hf : f = fun A => (zetaReal L β : ℂ) * wt k L β i A := by
    funext A
    simp only [f, wt, normalizedVolume, cardC, size, Complex.ofReal_div, map_mul,
      map_div₀, Complex.conj_ofReal]
    field_simp
  rw [hf, inner_const_mul_left, Complex.conj_ofReal, eq_inv_mul_iff_mul_eq₀
    (Complex.ofReal_ne_zero.mpr (mul_pos hG (sq_pos_of_pos hχ)).ne')] at he
  rw [← he, mass, speed, derivWithin_flowTime β.coe_nonneg hb]
  push_cast
  ring

private theorem wt_bound {MZ : ℝ}
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) ≤
      ENNReal.ofReal MZ) (i : Fin 3) : nsq L β (wt k L β i) ≤ ENNReal.ofReal MZ := by
  refine le_trans (volumeBiased_mono' ?_) hm
  intro A
  dsimp only [wt]
  rw [← eNorm_eq_nnNorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right (sq_nonneg _)
  simpa using pow_le_pow_left₀ (norm_nonneg _) (show ‖two k i A‖ ≤ 1 from mark_le k A _) 2

private theorem contact_split (hβ : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin 3)
    (hw : nsq L β (wt k L β i) ≠ ⊤) (hv : markVariance L β (k i) ≠ ⊤) :
    clusterInner L β (wt k L β i) (contactOperator L β (fourierMark (k i))) =
      markRayleigh L β (k i) * Q k L β + err k L β i := by
  have hx := (nsq_fourierMark_le_one hβ (k i)).trans_lt ENNReal.one_lt_top
  have hp : nsq L β (fun A => markRayleigh L β (k i) * fourierMark (k i) A) ≠ ⊤ := by
    rw [nsq_const_mul hβ]
    exact ENNReal.mul_ne_top (by simp) hx.ne
  rw [← q_inner k i, ← inner_const_mul_right, err, ← inner_add_right hβ hw hp hv]
  congr 1
  funext A
  rw [markResidual]; ring

theorem speed_pos (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) :
    0 < speed L β := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  rw [speed, derivWithin_flowTime β.coe_nonneg hb]
  exact mul_pos hG (chiReal_pos hb)

theorem mass_exp {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    mass L b = Real.exp (Real.log (flowV L b) + 3 * flowTime L b) := by
  rw [Real.exp_add, Real.exp_log (flowV_pos hb), show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, exp_flowTime hb, flowV, mass]
  have := (chiReal_pos hb).ne'
  field_simp

theorem mass_deriv (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : 0 < speed L β)
    (hv : DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Ici 0) β) :
    HasDerivWithinAt (fun b => (mass L b : ℂ))
      ((speed L β : ℂ) * (mass L β : ℂ) * (vRate L β + 3)) (Ici 0) (β : ℝ) := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have ht : HasDerivWithinAt (flowTime L) (speed L β) (Ici 0) (β : ℝ) :=
    (differentiableWithinAt_of_derivWithin_ne_zero hs.ne').hasDerivWithinAt
  have hd := (hv.hasDerivWithinAt.add (ht.const_mul 3)).exp
  have he : HasDerivWithinAt (mass L) (mass L β * (vRate L β * speed L β + 3 * speed L β))
      (Ici 0) (β : ℝ) := by
    refine (hd.congr_of_eventuallyEq (f₁ := mass L) ?_ (mass_exp hb)).congr_deriv ?_
    · filter_upwards [near_sub hβ] with b h using mass_exp h
    · rw [mass_exp hb, vRate, timeDeriv, ← show speed L β =
        derivWithin (flowTime L) (Ici 0) β from rfl, div_mul_cancel₀ _ hs.ne']
      rfl
  exact he.ofReal_comp.congr_deriv (by push_cast; ring)

noncomputable def den (L : ℕ) (β : ℝ≥0) := ∏ i, phi L β (k i)

theorem den_pos (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < den k L β := by
  apply Finset.prod_pos
  intro i _
  obtain ⟨_, _, h, h'⟩ := phi_bounds_of_inputs (fun _ _ hb θ => fourier_mark_norm hb θ) hL hβ (k i)
  exact h.trans_le h'

theorem den_deriv (β : ℝ≥0)
    (h : ∀ i, HasDerivWithinAt (fun b : ℝ => (phi L b.toNNReal (k i) : ℂ))
      ((speed L β : ℂ) * (markRayleigh L β (k i) - 1) * (phi L β (k i) : ℂ)) (Ici 0) (β : ℝ)) :
    HasDerivWithinAt (fun b : ℝ => (den k L b.toNNReal : ℂ))
      ((speed L β : ℂ) * (den k L β : ℂ) * ((∑ i, markRayleigh L β (k i)) - 3)) (Ici 0) (β : ℝ) := by
  simp only [den, Fin.prod_univ_three, Complex.ofReal_mul]
  refine (((h 0).mul (h 1)).mul (h 2)).congr_deriv ?_
  simp only [Real.toNNReal_coe, Pi.mul_apply, Fin.sum_univ_three]
  ring

noncomputable def remainder (L : ℕ) (β : ℝ≥0) :=
  ((∑ i, err k L β i) - (vRate L β : ℂ) * Q k L β) / (den k L β : ℂ)

private theorem cancel (m d s r v e q : ℂ) (hm : m ≠ 0) (hd : d ≠ 0) :
    (s * m * (r * q + e) * (m * d) -
      m * q * (s * m * (v + 3) * d + m * (s * d * (r - 3)))) / (m * d) ^ 2 =
      s * ((e - v * q) / d) := by
  field_simp
  ring

theorem ratio_deriv (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hk : ∑ i, k i = 0)
    (hv : DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Ici 0) β)
    (hw : ∀ i, volumeBiased L β (fun A => (‖wt k L β i A‖₊ : ℝ≥0∞) ^ 2) ≠ ⊤)
    (hn : ∀ i, markVariance L β (k i) < ⊤)
    (hr : HasDerivWithinAt (raw k L) (∑ i, evalPair L β (singleK k L i)) (Ici 0) (β : ℝ))
    (hφ : ∀ i, HasDerivWithinAt (fun b : ℝ => (phi L b.toNNReal (k i) : ℂ))
      ((speed L β : ℂ) * (markRayleigh L β (k i) - 1) * (phi L β (k i) : ℂ)) (Ici 0) (β : ℝ)) :
    HasDerivWithinAt (fun b : ℝ => Q k L b.toNNReal / (den k L b.toNNReal : ℂ))
      ((speed L β : ℂ) * remainder k L β) (Ici 0) (β : ℝ) := by
  have hbase : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hm := Complex.ofReal_ne_zero.mpr (mass_pos hbase).ne'
  have hd := Complex.ofReal_ne_zero.mpr (den_pos k hL hβ).ne'
  have hrd := (mass_deriv hβ (speed_pos hβ hG) hv).mul (den_deriv k β hφ)
  have he (b : ℝ) (hb : (b.toNNReal : ℝ≥0∞) < criticalIntensity L) :
      Q k L b.toNNReal / (den k L b.toNNReal : ℂ) =
        raw k L b / ((mass L b : ℂ) * (den k L b.toNNReal : ℂ)) := by
    have he' := raw_eq k hb
    simp only [raw, Real.toNNReal_coe, mass, zetaReal, chiReal] at he'
    have he'' : raw k L b = (mass L b : ℂ) * Q k L b.toNNReal := he'
    rw [he'', mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (mass_pos hb).ne')]
  have hd' := hr.div hrd (by simp only [Pi.mul_apply, Real.toNNReal_coe]; exact mul_ne_zero hm hd)
  refine (hd'.congr_of_eventuallyEq ((near_sub hβ).mono he) (he β (by simpa using hβ))).congr_deriv ?_
  simp only [single_eq k hL hβ hG hk, fun i => contact_split k hβ i (hw i) (hn i).ne,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Pi.mul_apply,
    Real.toNNReal_coe, raw_eq k hβ, remainder]
  exact cancel _ _ _ _ _ _ _ hm hd

theorem rooted_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L) {MZ : ℝ}
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) ≤
      ENNReal.ofReal MZ) :
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * three k q.1) (rootedLaw L β) := by
  refine ⟨(Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, Auxiliary257.lintegral_fst_rootedLaw hβ
    (fun A => ENNReal.ofReal ‖(normalizedVolume L β A : ℂ) * three k A‖)]
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.2
    ⟨ENNReal.one_lt_top, hm.trans_lt ENNReal.ofReal_lt_top⟩)
  rw [← volumeBiased_one hβ, ← volumeBiased_add' hβ]
  refine volumeBiased_mono' fun A => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_of_le_one_right (abs_nonneg _) (show ‖three k A‖ ≤ 1 from mark_le k A _)).trans ?_
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (normalizedVolume L β A + 1)],
    by nlinarith [sq_nonneg (normalizedVolume L β A - 1)]⟩

noncomputable def constant (MZ : ℝ) := Real.sqrt (ENNReal.ofReal MZ).toReal + 1

private theorem inner_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) {MZ : ℝ}
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) ≤
      ENNReal.ofReal MZ) (i : Fin 3) (g : Set Site → ℂ) (hg : nsq L β g ≠ ⊤) :
    ‖clusterInner L β (wt k L β i) g‖ ≤ constant MZ * Real.sqrt (nsq L β g).toReal := by
  have hw := wt_bound k hm i
  have h := norm_inner_le hβ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) hg
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw)).trans
      (le_add_of_nonneg_right zero_le_one)) (Real.sqrt_nonneg _))

theorem estimate (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {MZ : ℝ}
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) ≤
      ENNReal.ofReal MZ) (hv : ∀ i, markVariance L β (k i) < ⊤) :
    ‖remainder k L β‖ ≤ constant MZ *
      (|vRate L β| + ∑ i, Real.sqrt (markVariance L β (k i)).toReal) / den k L β := by
  have hc : 0 < constant MZ := by unfold constant; positivity
  have hx := nsq_fourierMark_le_one hβ (k 0)
  have hq : ‖Q k L β‖ ≤ constant MZ := by
    rw [← q_inner k 0]
    refine (inner_bound k hβ hm 0 _ (ne_top_of_le_ne_top ENNReal.one_ne_top hx)).trans
      (mul_le_of_le_one_right hc.le ?_)
    have := Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.one_ne_top hx)
    simpa using this
  have he : ‖∑ i, err k L β i‖ ≤ constant MZ * ∑ i, Real.sqrt (markVariance L β (k i)).toReal := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      inner_bound k hβ hm i (markResidual L β (k i)) (hv i).ne)
  have hd := den_pos k hL hβ
  rw [remainder, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, mul_add, add_comm]
  apply div_le_div_of_nonneg_right _ hd.le
  refine (norm_sub_le _ _).trans (add_le_add he ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

private theorem volumeMoment_lt_top_of_ui {L : ℕ} {b : ℝ≥0} (k : ℕ)
    (h : Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ b),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) :
    volumeMoment L b k < ⊤ := by
  obtain ⟨M, hm⟩ := (h.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  let f (ω : Bond → Bool) := ((cluster ω 0).encard : ℝ≥0∞) ^ k
  let A : Set (Bond → Bool) := {ω | (M : ℝ≥0∞) ≤ f ω}
  have hf : Measurable f := Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0) |>.pow_const k
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  have ht : (∫⁻ ω in A, f ω ∂percolationMeasure L b) < ⊤ :=
    (le_iSup_of_le b (le_iSup (fun _ : b ≤ b => ∫⁻ ω in A, f ω ∂percolationMeasure L b)
      le_rfl)).trans_lt (hm.trans (by simp))
  have hb : (∫⁻ ω in Aᶜ, f ω ∂percolationMeasure L b) < ⊤ := by
    have ha : f ≤ᵐ[(percolationMeasure L b).restrict Aᶜ] fun _ => (M : ℝ≥0∞) :=
      (ae_restrict_mem hA.compl).mono fun _ hx => le_of_lt (lt_of_not_ge hx)
    refine (lintegral_mono_ae ha).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  change (∫⁻ ω, f ω ∂percolationMeasure L b) < ⊤
  rw [← lintegral_add_compl _ hA]
  exact ENNReal.add_lt_top.2 ⟨ht, hb⟩

theorem box_window (n : ℕ) (ω : Config) :
    Auxiliary818.window (Auxiliary818.boxSites n) ω = fun e =>
      if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false := by
  funext e
  simp only [Auxiliary818.window, Auxiliary818.mem_boxSites]

theorem phi_deriv (θ : UnitAddTorus (Fin 6)) (hs : 0 < speed L β)
    (hφ : DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Ici 0) β)
    (ht : timeDeriv L (fun b => phi L b.toNNReal θ) β =
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re - phi L β θ)
    (hr : (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ) =
      markRayleigh L β θ * (phi L β θ : ℂ)) :
    HasDerivWithinAt (fun b : ℝ => (phi L b.toNNReal θ : ℂ))
      ((speed L β : ℂ) * (markRayleigh L β θ - 1) * (phi L β θ : ℂ)) (Ici 0) (β : ℝ) := by
  refine hφ.hasDerivWithinAt.ofReal_comp.congr_deriv ?_
  rw [(div_eq_iff hs.ne').mp ht, Complex.ofReal_mul, Complex.ofReal_sub,
    attachmentTransform_ofReal, hr]
  ring

end Auxiliary834.ThreeMark

open Auxiliary834.ThreeMark

/-- The moment bound is fixed before the range. The generator, truncation and uniform integrability
give the lattice derivative. The moment law differentiates the volume normalization. Fourier
evolution and the joining-pair identity give the parallel coefficients. -/
theorem three_mark_normalized_evolution_bound_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (_instF : Fintype Λ) (_instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
      (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
        (flowG L β ^ 2 * chiReal L β ^ 3)
      let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
      DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
      timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
      timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
      |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      Summable (fun z => sigmaLaw L β z) ∧
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
        volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
      volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
        markRayleigh L β θ * (phi L β θ : ℂ))
    (h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
      (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
        susceptibility L β ≤ ENNReal.ofReal C ∧
        (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
        (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
            ∂percolationMeasure L β) atTop (𝓝 0)))
    (MZ : ℝ) :
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) ≤ ENNReal.ofReal MZ →
    ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    let denom (b : ℝ≥0) := ∏ i, phi L b (k i)
    let ratio (b : ℝ) := Q b.toNNReal / (denom b.toNNReal : ℂ)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    (∀ i, markVariance L β (k i) < ⊤) ∧
    ∃ D : ℂ, HasDerivWithinAt ratio (((derivWithin (flowTime L) (Set.Ici 0) (β : ℝ) : ℝ) : ℂ) * D)
      (Set.Ici 0) (β : ℝ) ∧
      ‖D‖ ≤ C * (|vRate L β| + ∑ i, Real.sqrt ((markVariance L β (k i)).toReal)) / denom β := by
  refine ⟨Auxiliary834.ThreeMark.constant MZ, by unfold Auxiliary834.ThreeMark.constant; positivity, ?_⟩
  intro L hL β hβ hm k hk Q denom ratio
  obtain ⟨_, hmean, _, _, hv, _⟩ := h_moment_generator L hL β hβ
  have hG := Auxiliary818.flowG_pos_of_normalization hβ hmean
  have hn (i : Fin 3) : markVariance L β (k i) < ⊤ := by
    obtain ⟨_, _, hN, _⟩ := h_fourier_attachment_second_evolution L hL β hβ (k i)
    exact (Auxiliary265.markVariance_le hβ (k i) hN.ne).trans_lt ENNReal.ofReal_lt_top
  refine ⟨rooted_integrable k hβ hm, hn, remainder k L β, ?_, estimate k hL hβ hm hn⟩
  refine ratio_deriv k hL hβ hG hk hv
    (fun i => (wt_bound k hm i).trans_lt ENNReal.ofReal_lt_top |>.ne) hn ?_ ?_
  · apply box_to_lattice k hL hβ hk
    intro F hF
    refine score_hasDerivWithinAt_cluster h_merger_generator_deriv 2 (by decide) hL ?_ ?_ hF hβ
    · intro ω hω
      obtain ⟨R,hR⟩ := (Auxiliary818.eventually_subset_boxSites hω).exists
      filter_upwards [eventually_ge_atTop (R + L)] with n hn'
      rw [box_window]
      refine ((h_box_truncation L).1 n R 0 ω ?_).2 ?_
      · intro i
        simp only [Pi.zero_apply, abs_zero, zero_add]
        exact_mod_cast hn'
      · intro y hy i
        simpa using (Auxiliary818.mem_boxSites R y).mp (hR hy) i
    · exact fun b hb => volumeMoment_lt_top_of_ui 2
        ((h_subcritical_uniform_integrability L hL b hb).2.1 2)
  · intro i
    obtain ⟨_, _, _, hφ, _, ht, _⟩ := h_fourier_attachment_second_evolution L hL β hβ (k i)
    obtain ⟨_, hσ, hr⟩ := h_sigma_transform_eq_rayleigh L β hβ (k i)
    exact phi_deriv (k i) (speed_pos hβ hG) hφ ht (hσ.trans hr)

end Z6
