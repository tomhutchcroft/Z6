module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Assembly.AttachmentNormalization
public import Z6.Foundations.ClusterConditioning
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureFourierMarkTransportAux
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Proofs.AttachmentRowMarginalAndLossBounds
import all Z6.Proofs.AttachmentRowMarginalAndLossBounds
public import Z6.Proofs.CommonBoundaryMiddleClusterMarginal
import all Z6.Proofs.CommonBoundaryMiddleClusterMarginal
public import Z6.Proofs.ConditionalContactRowSecondMoment
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
public import Z6.Proofs.JoiningPairVolumeMoment
import all Z6.Proofs.JoiningPairVolumeMoment
public import Z6.Proofs.LastVisitPairDeletionBoundAux
public import Z6.Proofs.SeparatedTripleContactInitialValue

/-! The helpers use no entry history; their hypotheses are the subcritical range and the bound on eta1
or the stopped volume moments. -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2710
namespace AlternatingVolumeBlockHilbertSchmidt
open Auxiliary170 (Site Shape Kpos J offTest)

variable {L : ℕ} {β : ℝ≥0}

noncomputable abbrev V (L : ℕ) (β : ℝ≥0) (n : ℕ) (E : Set Site) :=
  ENNReal.ofReal (normalizedVolume L β E ^ n)

theorem vol_nn (L : ℕ) (β : ℝ≥0) (E : Set Site) : 0 ≤ normalizedVolume L β E :=
  div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

theorem V_sq (L : ℕ) (β : ℝ≥0) (n : ℕ) (E : Set Site) :
    V L β n E ^ 2 = V L β (2*n) E := by
  rw [V, V, ← ENNReal.ofReal_pow (pow_nonneg (vol_nn ..) _), ← pow_mul, mul_comm n]

theorem V_mono (n : ℕ) {D E : Set Site} (h : D ⊆ E) (he : E.Finite) :
    V L β n D ≤ V L β n E := by
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (vol_nn ..) ?_ n)
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
    (ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr he))
    (ENat.toENNReal_mono (Set.encard_mono h))) (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

theorem K_mono (L : ℕ) (β : ℝ≥0) (b : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1)
    (A D : Finset Site) : Kpos L β b t A D ≤ Kpos L β b (fun _ => 1) A D := by
  refine tsum_le_tsum fun E => mul_le_mul_right (tsum_le_tsum fun l => tsum_le_tsum fun r =>
    mul_le_mul_right (lintegral_mono fun ω => ?_) _) _
  unfold offTest
  split_ifs
  · exact ENNReal.coe_le_coe.mpr (ht _)
  · exact le_rfl

theorem K_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (b : ℕ) (A D : Finset Site) :
    Kpos L β b (fun _ => 1) A D =
      ∫⁻ ω, ∑' E : clustersOff (A ∪ D) ω,
        mergeRate L D E * (mergeRate L A E * V L β b E) ∂percolationMeasure L β := by
  have ho (E : Finset Site) (x y : Site) :
      (∫⁻ ω, offTest (A ∪ D) E (fun _ => 1) x y ω ∂percolationMeasure L β) =
        Auxiliary93.shapeProb L β (A ∪ D) E := by
    rw [Auxiliary93.shapeProb, ← lintegral_indicator_one (Auxiliary45.measurableSet_mem_clustersOff _ _)]
    simp [offTest, Set.indicator_apply]
  rw [exterior_lintegral_eq_tsum hb (A ∪ D) (fun E => mergeRate L D E * (mergeRate L A E * V L β b E))]
  refine tsum_congr fun E => ?_
  simp only [J, ho, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, Auxiliary170.sum_edge]
  rw [Auxiliary45.mergeRate_symm L (E : Set Site) D]
  unfold V
  ac_rfl

theorem vertices (L : ℕ) (D U : Finset Site) (ω : Bond → Bool) (f : Set Site → ℝ≥0∞) :
    (∑' E : clustersOff U ω, mergeRate L D E * f E) =
      ∑' x : {x : Site // x ∉ U}, ENNReal.ofReal (attachWeight L D x) *
        f (cluster (closeAt U ω) x) := by
  rw [← Auxiliary49.tsum_clustersOff_vertices U ω (fun E x => ENNReal.ofReal (attachWeight L D x) * f E)]
  exact tsum_congr fun E => by rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_mul_right]

/-- Restoring D enlarges the cluster at each surviving contact site. Both its
merge rate with A and its volume mark increase. -/
theorem restore (hb : (β : ℝ≥0∞) < criticalIntensity L) (b : ℕ) (A D : Finset Site) :
    Kpos L β b (fun _ => 1) A D ≤ ∑' E : Finset Site, Auxiliary93.shapeProb L β A E *
      (mergeRate L D E * (mergeRate L A E * V L β b E)) := by
  let f := fun E : Set Site => mergeRate L A E * V L β b E
  rw [K_eq hb, ← exterior_lintegral_eq_tsum hb A (fun E => mergeRate L D E * f E)]
  apply lintegral_mono_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  rw [vertices L D (A ∪ D) ω f, vertices L D A ω f]
  let i : {x : Site // x ∉ A ∪ D} → {x : Site // x ∉ A} :=
    fun x => ⟨x.val, fun h => x.property (Finset.mem_union_left _ h)⟩
  have hi : Function.Injective i :=
    fun _ _ h => Subtype.ext (congrArg (fun x : {x : Site // x ∉ A} => x.val) h)
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective hi _)
  refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
  have hsub : cluster (closeAt (A ∪ D) ω) x.val ⊆ cluster (closeAt A ω) x.val :=
    fun y hy => isUpperSet_connection x.val y (Auxiliary227.closeAt_anti Finset.subset_union_left ω) hy
  have he : (cluster (closeAt A ω) x.val).Finite :=
    (hω x.val).subset fun _ hy => Auxiliary13.mem_cluster_of_closeAt hy
  exact mul_le_mul' (Auxiliary2966.mergeRate_mono L A hsub) (V_mono _ hsub he)

theorem rate_sum (hL : 1 ≤ L) (C E : Finset Site) :
    (∑' z : Site, mergeRate L (z +ᵥ C : Finset Site) E) = (E.card : ℝ≥0∞) * C.card := by
  have hw (x z : Site) : attachWeight L (z +ᵥ C) x = attachWeight L C (x - z) := by
    rw [← Auxiliary170.image_eq_vadd, attachWeight, attachWeight,
      Finset.sum_image (add_left_injective z).injOn]
    simp only [sub_add_eq_sub_sub, sub_right_comm x _ z]
  simp_rw [Auxiliary49.mergeRate_finite_left, hw]
  rw [tsum_comm]
  have hs (x : Site) : (∑' z : Site, ENNReal.ofReal (attachWeight L C (x-z))) = C.card :=
    ((Equiv.subLeft x).tsum_eq (fun y => ENNReal.ofReal (attachWeight L C y))).trans
      (Auxiliary243.weight_sum hL C)
  simp only [hs, ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

noncomputable abbrev mass (L : ℕ) (β : ℝ≥0) (A : Finset Site) (F : Set Site → ℝ≥0∞) :=
  ∑' E : Finset Site, Auxiliary93.edge L β A E * F E

theorem row_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (F : Set Site → Set Site → ℝ≥0∞) :
    attachmentRow L β F A = mass L β A (F A) / ENNReal.ofReal (flowG L β * chiReal L β * A.card) := by
  rw [attachmentRow_coe, exterior_lintegral_eq_tsum hb A (fun E =>
    (E.encard : ℝ≥0∞) * mergeRate L A E * F A E)]
  simp only [mass, Auxiliary93.edge, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, mul_assoc]

theorem mass_finite (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (b : ℕ) (A : Finset Site) : mass L β A (V L β b) < ⊤ := by
  have hz := one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hm : (∑' E : Finset Site, Auxiliary93.rootedMass L β E * (E.card : ℝ≥0∞)^b) < ⊤ := by
    have h := Auxiliary93.root_mass_lintegral hb (fun E => (E.encard : ℝ≥0∞)^b)
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← pow_succ'] at h
    rw [← h]
    exact volumeMoment_lt_top hb (b+1)
  refine lt_of_le_of_lt (tsum_le_tsum fun E => mul_le_mul_right ?_ _)
    (Auxiliary93.edge_row_finite hL β A (fun E => (E.card : ℝ≥0∞)^b)
      (fun E z => by rw [Finset.card_image_of_injective _ (add_left_injective _)]) hm)
  rw [V, ENNReal.ofReal_pow (vol_nn ..)]
  apply pow_le_pow_left'
  simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast]
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal
    (div_le_self (Nat.cast_nonneg E.card) hz)

theorem K_sum (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (b : ℕ) (A C : Finset Site) :
    (∑' z : Site, Kpos L β b (fun _ => 1) A (z +ᵥ C)) ≤
      mass L β A (V L β b) * C.card := by
  refine (tsum_le_tsum fun z => restore hb b A (z +ᵥ C)).trans_eq ?_
  rw [tsum_comm, mass, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun E => ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, rate_sum hL, Auxiliary93.edge]
  ring

theorem fourier_bound (θ : UnitAddTorus (Fin 6)) (k m : Site → ℝ≥0∞)
    (h : ∀ z, k z ≤ m z) (hm : (∑' z, m z) < ⊤) {d : ℝ} (hd : 0 < d) :
    let f := fun z => mFourier z θ * (↑(k z).toReal : ℂ) / (d : ℂ)
    let g := fun z => mFourier z 0 * (↑(m z).toReal : ℂ) / (d : ℂ)
    Summable f ∧ ‖∑' z, f z‖ ≤ ‖∑' z, g z‖ ∧
      ‖∑' z, g z‖ₑ ≤ (∑' z, m z) / ENNReal.ofReal d := by
  intro f g
  have hfin z : m z ≠ ⊤ := ((le_tsum m z).trans_lt hm).ne
  let u z := (m z).toReal / d
  have hs : Summable u := (ENNReal.summable_toReal hm.ne).div_const _
  have hu : ‖∑' z, g z‖ = ∑' z, u z := by
    have hg z : g z = (u z : ℂ) := by simp [g, u, mFourier]
    simp_rw [hg]
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg]
    exact tsum_nonneg fun _ => div_nonneg ENNReal.toReal_nonneg hd.le
  have hf z : ‖f z‖ ≤ u z := by
    simp only [f, norm_div, norm_mul,
      show ‖mFourier z θ‖ = 1 by simp [mFourier, norm_prod, fourier_apply], one_mul, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hd.le]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (hfin z) (h z)) hd.le
  have hsum := hs.of_norm_bounded hf
  refine ⟨hsum, ?_, ?_⟩
  · rw [hu]
    exact (norm_tsum_le_tsum_norm hsum.norm).trans (hsum.norm.tsum_le_tsum hf hs)
  · rw [← ofReal_norm, hu]
    unfold u
    rw [tsum_div_const, ← ENNReal.tsum_toReal_eq hfin, ENNReal.ofReal_div_of_pos hd,
      ENNReal.ofReal_toReal hm.ne]

theorem cancel_card {G X : ℝ} (hg : 0 < G) {n : ℕ} (hn : n ≠ 0)
    (m : ℝ≥0∞) :
    m * n / ENNReal.ofReal (G * X * n) = ENNReal.ofReal G⁻¹ * (m / ENNReal.ofReal X) := by
  have h : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hg.le,
    ENNReal.ofReal_inv_of_pos hg, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr h),
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hg).ne') (Or.inl ENNReal.ofReal_ne_top)]
  calc
    _ = (n * (n : ℝ≥0∞)⁻¹) * ((ENNReal.ofReal G)⁻¹ * (m * (ENNReal.ofReal X)⁻¹)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel h (ENNReal.natCast_ne_top _), one_mul]

noncomputable abbrev term (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (b : ℕ)
    (t : ℕ → ℝ≥0) (A C : Shape) (z : Site) : ℂ :=
  mFourier z θ * markedContactKernel L β (fun η E x y =>
    finLift (fun B => (normalizedVolume L β B : ℂ)^b) E * (t (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
    ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)

theorem block_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (b : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (A C : Shape) :
    Summable (term L β θ b t A C) ∧
    ‖∑' z, term L β θ b t A C z‖ ≤ ‖∑' z, term L β 0 b (fun _ => 1) A C z‖ ∧
    ‖∑' z, term L β 0 b (fun _ => 1) A C z‖ₑ ≤ ENNReal.ofReal (flowG L β)⁻¹ *
      attachmentRow L β (fun _ => V L β b) A.val := by
  have hg := Auxiliary243.flowG_pos hL hb
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have ha : 0 < (A.val.card : ℝ) := by exact_mod_cast A.property.card_pos
  have hc : 0 < (C.val.card : ℝ) := by exact_mod_cast C.property.card_pos
  have hsum := K_sum hL hb b A.val C.val
  have hf := hsum.trans_lt (ENNReal.mul_lt_top (mass_finite hL hb b A.val) (by simp))
  have hd : 0 < flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card := by positivity
  have H := fourier_bound θ _ _ (fun z => K_mono L β b t ht A.val (z +ᵥ C.val)) hf hd
  unfold term
  simp only [Auxiliary170.Kpos_kernel hL hb b t ht,
    Auxiliary170.Kpos_kernel hL hb b (fun _ => 1) (fun _ => le_rfl)]
  refine ⟨H.1, H.2.1, H.2.2.trans ((ENNReal.div_le_div_right hsum _).trans_eq ?_)⟩
  rw [row_eq hb, show flowG L β ^ 2 * chiReal L β * A.val.card =
    flowG L β * (flowG L β * chiReal L β * A.val.card) by ring]
  exact cancel_card hg C.property.card_ne_zero _

noncomputable abbrev prob (L : ℕ) (β : ℝ≥0) (A : Shape) : ℝ≥0∞ :=
  ((A.val.card : ℝ≥0∞) *
    percolationMeasure L β {ω | cluster ω 0 = (A.val : Set Site)}) / susceptibility L β

theorem prob_eval (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) : volumeBiased L β F = ∑' A : Shape, prob L β A * F A.val := by
  unfold prob
  erw [tsum_subtype {A : Finset Site | A.Nonempty} (fun A => ((A.card : ℝ≥0∞) *
    percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)}) / susceptibility L β * F A)]
  rw [volumeBiased_eq_tsum hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  by_cases ha : A.Nonempty
  · simp [ha, Set.encard_coe_eq_coe_finsetCard, div_eq_mul_inv]; ac_rfl
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ha
    simp

noncomputable abbrev R (L : ℕ) (β : ℝ≥0) (b : ℕ) (A : Shape) :=
  attachmentRow L β (fun _ => V L β b) A.val

theorem row_sq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (b : ℕ) (A : Shape) :
    R L β b A ^ 2 ≤ ENNReal.ofReal (flowG L β)⁻¹ * R L β (2*b) A := by
  have hg := Auxiliary243.flowG_pos hL hb
  have h1 : attachmentRow L β (fun _ _ => 1) A.val ≤ ENNReal.ofReal (flowG L β)⁻¹ := by
    rw [Auxiliary1004.attachmentRow_one hL hb hg _ A.property]
    exact ENNReal.ofReal_le_ofReal (Auxiliary1004.attachRate_le_inv hL hb hg _ _)
  refine le_trans ?_ (mul_le_mul_left h1 _)
  have h := Auxiliary93.weighted_schwarz (Auxiliary93.edge L β A.val) (fun E => V L β b E)
  simp only [V_sq] at h
  simp only [R, row_eq hb, mass, mul_one]
  exact Auxiliary301.div_sq_le_mul_div h

noncomputable abbrev pair (L : ℕ) (β : ℝ≥0) (a b : ℕ) :=
  Auxiliary416.pairNum L β (fun A C => ENNReal.ofReal
    (normalizedVolume L β A ^ (2*a) * normalizedVolume L β C ^ (2*b))) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

theorem row_average (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (a b : ℕ) :
    (∑' A : Shape, prob L β A * V L β (2*a) A.val * R L β b A ^ 2) ≤
      ENNReal.ofReal (flowG L β)⁻¹ * pair L β a b := by
  let F (A C : Set Site) := ENNReal.ofReal
    (normalizedVolume L β A ^ (2*a) * normalizedVolume L β C ^ (2*b))
  have hp : volumeBiased L β (attachmentRow L β F) = pair L β a b :=
    Auxiliary1004.volumeBiased_attachmentRow hb (Auxiliary243.flowG_pos hL hb).le
      (fun A _ h => cluster_conditioning_indep L β A 0 h) F
  rw [← hp, prob_eval hb, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => (mul_le_mul_right (row_sq hL hb b A) _).trans_eq ?_
  have hrow : attachmentRow L β F A.val = V L β (2*a) A.val * R L β (2*b) A := by
    simp only [R, row_eq hb, mass, F, ENNReal.ofReal_mul (pow_nonneg (vol_nn ..) _),
      V, div_eq_mul_inv, ← mul_assoc]
    rw [← ENNReal.tsum_mul_left]
    congr 1
    exact tsum_congr fun E => by ring
  rw [hrow]
  ring

/-- The normalized attachment rate has mean one. Bound the product of the
rate and a mark by the squared deviation, one, and the squared mark. -/
theorem marginal (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (he : eta1 L β ≤ 1) (k : ℕ) :
    volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) * V L β k A) ≤
      1 + 1 + volumeBiased L β (V L β (2*k)) := by
  let err := finLift (fun A => ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2))
  have he' : volumeBiased L β err ≤ 1 := by
    rw [eta1, (attachment_normalization hL hb).2.2.2.1] at he
    exact he
  have h1 : volumeBiased L β (fun _ => 1) ≤ 1 := by
    simp only [volumeBiased, mul_one]
    exact ENNReal.div_self_le_one
  refine (Auxiliary416.volumeBiased_mono_pt (F' := fun A => err A + 1 + V L β (2*k) A) ?_).trans ?_
  · intro A
    rw [← V_sq]
    by_cases ha : A.Finite
    · simp only [err, finLift, ha, dite_true, V]
      set d := attachRate L β 1 ha.toFinset
      set x := normalizedVolume L β A ^ k
      have hx : 0 ≤ x := pow_nonneg (vol_nn ..) _
      rw [← ENNReal.ofReal_mul' hx, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one,
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (d-x), sq_nonneg (d-2)])
    · simp [finLift, ha]
  · rw [Auxiliary416.volumeBiased_add hb (fun A => err A + 1) (V L β (2*k)),
      Auxiliary416.volumeBiased_add hb err (fun _ => 1)]
    exact add_le_add (add_le_add he' h1) le_rfl

theorem pair_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (he : eta1 L β ≤ 1) (a b : ℕ) {C : ℝ} (hc : 0 < C)
    (ha : volumeBiased L β (V L β (2*(2*(2*a)))) ≤ ENNReal.ofReal C)
    (hb' : volumeBiased L β (V L β (2*(2*(2*b)))) ≤ ENNReal.ofReal C) :
    pair L β a b ≤ ENNReal.ofReal (4 + 2*C) := by
  let x := 2*(2*a)
  let y := 2*(2*b)
  have hpt (A B : Set Site) : ENNReal.ofReal (normalizedVolume L β A ^ (2*a) *
      normalizedVolume L β B ^ (2*b)) ≤ V L β x A + V L β y B := by
    rw [ENNReal.ofReal_mul (pow_nonneg (vol_nn ..) _)]
    simpa only [V_sq] using Auxiliary416.mul_le_sq_add_sq (V L β (2*a) A) (V L β (2*b) B)
  have hshift (z : Site) (E : Set Site) : V L β y ((· + z) '' E) = V L β y E := by
    simp only [V, normalizedVolume, (add_left_injective z).encard_image]
  obtain ⟨-, -, -, -, hl, hr⟩ := attachment_normalization hL hb
  have h0 := (ENNReal.ofReal_pos.mpr (mul_pos (Auxiliary243.flowG_pos hL hb)
    (pow_pos (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)) 2))).ne'
  refine (ENNReal.div_le_div_right (Auxiliary416.pairNum_mono (F' := fun A B =>
    V L β x A + V L β y B) hpt) _).trans ?_
  rw [Auxiliary416.pairNum_add hb (fun A _ => V L β x A) (fun _ B => V L β y B),
    ENNReal.add_div, Auxiliary416.pairNum, Auxiliary416.pairNum, hl (V L β x), hr (V L β y) hshift,
    Auxiliary416.mul_div_cancel_left_ennreal _ h0 ENNReal.ofReal_ne_top,
    Auxiliary416.mul_div_cancel_left_ennreal _ h0 ENNReal.ofReal_ne_top]
  refine (add_le_add ((marginal hL hb he x).trans (add_le_add le_rfl ha))
    ((marginal hL hb he y).trans (add_le_add le_rfl hb'))).trans_eq ?_
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
  norm_num
  ring

theorem hilbert (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (a b c : ℕ) (B : Shape → Shape → ℂ)
    (hB : ∀ A C, ‖B A C‖ₑ ≤ ENNReal.ofReal (flowG L β)⁻¹ * R L β b A) :
    (∑' (A : Shape) (C : Shape), prob L β A * prob L β C *
      ‖(normalizedVolume L β A.val : ℂ)^a * B A C * (normalizedVolume L β C.val : ℂ)^c‖ₑ ^ 2) ≤
    ENNReal.ofReal (flowG L β ^ (-(2 : ℤ))) * volumeBiased L β (V L β (2*c)) *
      ∑' A : Shape, prob L β A * V L β (2*a) A.val * R L β b A ^ 2 := by
  have hg := Auxiliary243.flowG_pos hL hb
  rw [show flowG L β ^ (-(2 : ℤ)) = ((flowG L β)⁻¹)^2 by simp,
    ENNReal.ofReal_pow (inv_pos.mpr hg).le, prob_eval hb, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun C => ?_
  rw [eNorm_mul, eNorm_mul, Auxiliary170.norm_volume, Auxiliary170.norm_volume]
  refine (mul_le_mul_right (pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (hB A C) _) _) 2) _).trans_eq ?_
  rw [← V_sq, ← V_sq]
  unfold V
  ring

theorem scale {G C : ℝ} (hg : 0 < G) (hc : 0 < C) {u v p : ℝ≥0∞}
    (hu : u ≤ ENNReal.ofReal C) (hv : v ≤ ENNReal.ofReal G⁻¹ * p)
    (hp : p ≤ ENNReal.ofReal (4 + 2*C)) :
    ENNReal.ofReal (G ^ (-(2 : ℤ))) * u * v ≤ ENNReal.ofReal (G ^ (-(3 : ℤ))) * u * p ∧
    ENNReal.ofReal (G ^ (-(3 : ℤ))) * u * p ≤ ENNReal.ofReal (C * (4 + 2*C) * G ^ (-(3 : ℤ))) := by
  constructor
  · refine (mul_le_mul_right hv _).trans_eq ?_
    have h : G ^ (-(3 : ℤ)) = G ^ (-(2 : ℤ)) * G⁻¹ := by
      rw [show -(3 : ℤ) = -2 + -1 by norm_num, zpow_add₀ hg.ne', zpow_neg_one]
    rw [h, ENNReal.ofReal_mul (by positivity)]
    ring
  · refine (mul_le_mul' (mul_le_mul_right hu _) hp).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc.le]
    ring

end AlternatingVolumeBlockHilbertSchmidt
end Auxiliary2710
end Z6
