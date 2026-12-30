module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
import Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import Z6.Foundations.FlowVariables
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.ExteriorDeficitDomainOrderOnLattice
import all Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import all Z6.Proofs.CappedDeficitPathDomainChangeBoundsAux
import Z6.Assembly.PhasedAttachmentDeletionLossBound
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Foundations.SmallFrequency
import all Z6.Proofs.PhasedPathRemainderCurvatureBoundAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import all Z6.Proofs.DeficitPathExteriorRootPivotalTail
import all Z6.Proofs.CollapsedPathDomainChangeTailBounds
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux4
import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux5

/-!
# Pointwise path bounds on a coarse history

The estimates use the positive parts of the exterior attachment and deletion formulas with the
seed labels fixed.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

private abbrev Site := Fin 6 → ℤ

private theorem aux36_volumeBiased_bound {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {f : Set Site → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (hf : ∀ A, f A ≤ a) : volumeBiased L β f ≤ a := by
  have h := Auxiliary214.volumeBiased_const_mul' L β a ha (fun _ => 1)
  simp only [mul_one, Auxiliary265.volumeBiased_one hb] at h
  exact (Auxiliary214.volumeBiased_mono f _ hf).trans h.le

private theorem aux36_mark_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1) (B : Set Site) :
    ‖markResidual L β (Auxiliary541.angle k) B‖ ≤ 3 / flowG L β := by
  let θ := Auxiliary541.angle k
  have hp : 1 / 2 ≤ phi L β θ := by
    have h : torusFreqNorm θ ≤ ‖k‖ := by
      have he : θ = F19.rescaledTorusFrequency 1 k := by
        funext i; simp [θ, Auxiliary541.angle, F19.rescaledTorusFrequency]
      rw [he]; exact Auxiliary855.torusFreqNorm_le k
    have ht : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    have hc : 0 ≤ corrLength L β := Real.sqrt_nonneg _
    have hq : torusFreqNorm θ ^ 2 * xiSqReal L β ≤ 1 := by
      rw [← corrLength_sq, ← mul_pow]
      exact pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_right h hc).trans hk)
    linarith [one_sub_phi_le hL hβ θ]
  have hm := Auxiliary265.norm_fourierMark_le θ
  have ht := Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ
  have hr : ‖markRayleigh L β θ‖ ≤ 2 / flowG L β := by
    unfold markRayleigh
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < phi L β θ by linarith),
      div_le_iff₀ (by linarith : 0 < phi L β θ)]
    refine le_trans (b := (flowG L β)⁻¹) ?_ ?_
    · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      refine (Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ _).trans (aux36_volumeBiased_bound hβ ENNReal.ofReal_ne_top fun A => ?_)
      apply ENNReal.ofReal_le_ofReal
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_mul (hm A) (ht A) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    · convert mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 / flowG L β by positivity) using 1
      ring
  unfold markResidual
  refine (norm_sub_le _ _).trans ((add_le_add (ht B) (d := 2 / flowG L β) ?_).trans ?_)
  · rw [norm_mul]
    exact (mul_le_mul hr (hm B) (norm_nonneg _) (by positivity)).trans (mul_one _).le
  · exact le_of_eq (by ring)

private theorem aux36_finLift_residual_norm {L : ℕ} {β : ℝ≥0}
    (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    finLift (fun F => ‖markResidual L β θ (F : Set Site)‖ₑ) A = ‖markResidual L β θ A‖ₑ := by
  by_cases hA : A.Finite
  · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
    exact finLift_coe _ F
  · simp [finLift, hA, markResidual, contactOperator, fourierMark, Set.Infinite.encard_eq hA]

open scoped Pointwise in
private theorem aux36_residual_norm_translate {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (A : Finset Site) (z : Site) :
    ‖markResidual L β θ (A.image (· + z) : Set Site)‖ₑ = ‖markResidual L β θ A‖ₑ := by
  have hshift : z +ᵥ (A : Set Site) = (· + z) '' (A : Set Site) := by
    change ((fun a : Site => z + a) '' (A : Set Site)) = _
    simp only [add_comm z]
  have hX := Auxiliary265.isCovariant_fourierMark θ A A.finite_toSet z
  rw [hshift] at hX
  simp only [Finset.coe_image, markResidual, Auxiliary417.contactOperator_fourierMark_cov hL hβ, hX]
  have hfactor (a r b u : ℂ) : u * a - r * (u * b) = u * (a - r * b) := by ring
  rw [hfactor, ← ofReal_norm, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul, ofReal_norm]

private theorem aux36_capped_switch {n L : ℕ} {β : ℝ≥0} (α : ℝ)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hS : 0 < switchingFactor L β) :
    Auxiliary1304.Switch L β n α := by
  intro ω b c _ hcap
  have hc : ((pivotalDist ω b c).choose (n - 1) : ℝ) ≤ (pivotalDist ω b c : ℝ) ^ (n - 1) := by
    exact_mod_cast Nat.choose_le_pow (pivotalDist ω b c) (n - 1)
  have hclock : switchingFactor L β * clockScale L β = flowG L β * chiReal L β := by
    unfold clockScale
    field_simp
  calc
    _ ≤ (switchingFactor L β * (pivotalDist ω b c : ℝ)) ^ (n - 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hc (pow_nonneg hS.le _)
    _ ≤ (switchingFactor L β * (flowLambda L β ^ (-α) * clockScale L β)) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hcap hS.le) _
    _ = _ := by rw [mul_left_comm, hclock, mul_comm]; rfl

private theorem aux36_wave_cap {n L : ℕ} [NeZero n] {β : ℝ≥0} {α : ℝ}
    (hL : 1 ≤ L) (hβ₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hlam : 0 < flowLambda L β) (k : Space) :
    Auxiliary1304.cap L β n α (fun F b c => ENNReal.ofReal (Auxiliary541.errH L β k F b c)) /
      ENNReal.ofReal (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3)) ≤
        2 * ENNReal.ofReal (flowLambda L β ^ (-((n - 1 : ℕ) : ℝ) * α)) *
          Auxiliary1304.pair L β (Auxiliary1304.ht L β k) := by
  have hχ := Auxiliary214.chiReal_pos' hb
  have hζ := Auxiliary214.zetaReal_pos' hb
  have hS : 0 < switchingFactor L β := by
    unfold switchingFactor
    exact div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (NNReal.coe_pos.mpr hβ₀) (entryJ_pos hL))))
  have hsw := aux36_capped_switch (n := n) α hG hχ hS
  have hm : Auxiliary1304.Moments L β := by
    intro F B hd m
    have h := exterior_deletion_loss_nonneg hL hb F B hd m m.pos
    exact ⟨h.1, h.2.2.1⟩
  have hp : Auxiliary1304.PhaseBound L β := by
    intro B F hd hn k
    exact ((phased_attachment_deletion_loss_bound L hL β hb B F hd hn).2.2.1 k).2.1
  have h := Auxiliary1304.normalize hb hG hlam hsw (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one
    (Auxiliary1304.fourier hb (mul_pos hG hχ) hζ hm hp k)
  simpa only [mul_one] using h

private theorem aux36_scaled_residual {L : ℕ} {β : ℝ≥0} {C₀ jₕ : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hC₀ : 0 < C₀) (hjₕ : 0 < jₕ) (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1)
    (hVar : markVariance L β (Auxiliary541.angle k) ≤ ENNReal.ofReal (C₀ * jₕ)) :
    ∃ f : Finset Site → ℝ≥0∞,
      (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) ∧
      (∀ A : Finset Site, f A ≤ ENNReal.ofReal (3 / flowG L β)) ∧
      volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal jₕ ∧
      ∀ A : Set Site, ‖markResidual L β (Auxiliary541.angle k) A‖ₑ = ENNReal.ofReal (1 + C₀) * finLift f A := by
  let θ := Auxiliary541.angle k
  let t : ℝ := 1 + C₀
  let d := ENNReal.ofReal t⁻¹
  let f (A : Finset Site) := d * ‖markResidual L β θ (A : Set Site)‖ₑ
  have ht : 0 < t := by dsimp [t]; positivity
  have htd : d ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by dsimp [t]; linarith))
  have he (A : Set Site) : finLift f A = d * ‖markResidual L β θ A‖ₑ := by
    by_cases h : A.Finite
    · obtain ⟨F, rfl⟩ := h.exists_finset_coe
      exact finLift_coe _ F
    · rw [← aux36_finLift_residual_norm θ A]
      simp [finLift, h]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro A x
    simpa only [add_comm x] using Auxiliary227.finLift_image f (fun F z => by
      unfold f
      rw [aux36_residual_norm_translate hL hb]) A x
  · intro A
    exact (mul_le_of_le_one_left' htd).trans (by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (aux36_mark_bound hL hb hG k hk A))
  · simp_rw [he, mul_pow]
    rw [Auxiliary214.volumeBiased_const_mul' L β (d ^ 2) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    have hv : volumeBiased L β (fun A => ‖markResidual L β θ A‖ₑ ^ 2) ≤
        ENNReal.ofReal (C₀ * jₕ) := hVar
    refine (mul_le_mul_right hv _).trans ?_
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr ht.le), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos ht)]
    dsimp [t]
    nlinarith [mul_nonneg hjₕ.le (sq_nonneg C₀), mul_nonneg hjₕ.le hC₀.le]
  · intro A
    rw [he, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
      ENNReal.ofReal_one, one_mul]

private theorem aux36_pair_add {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Auxiliary1304.Test) :
    Auxiliary1304.pair L β (fun A D => f A D + g A D) = Auxiliary1304.pair L β f + Auxiliary1304.pair L β g := by
  unfold Auxiliary1304.pair
  rw [← ENNReal.add_div]
  congr 1
  simp only [mul_add]
  exact Auxiliary45.rootBracket_pair_add hb
    (fun A D => (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞) * mergeRate L A D * f A D)
    (fun A D => (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞) * mergeRate L A D * g A D)

private theorem aux36_pair_scale {L : ℕ} {β : ℝ≥0} {t : ℝ≥0∞} (ht : t ≠ ⊤)
    (f : Auxiliary1304.Test) : Auxiliary1304.pair L β (fun A D => t * f A D) = t * Auxiliary1304.pair L β f := by
  unfold Auxiliary1304.pair rootBracket
  simp_rw [show ∀ (x y : ℝ≥0∞), x * (t * y) = t * (x * y) from fun x y => mul_left_comm x t y,
    ENNReal.tsum_mul_left, mul_div_assoc]
  rw [lintegral_const_mul' _ _ ht, mul_div_assoc]

private theorem aux36_wave_pair {L : ℕ} {β : ℝ≥0} {C₀ jₕ C : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hC₀ : 0 < C₀) (hjₕ : 0 < jₕ) (hjₕ₁ : jₕ ≤ 1) (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1)
    (hVar : markVariance L β (Auxiliary541.angle k) ≤ ENNReal.ofReal (C₀ * jₕ))
    (hForce : ∀ f : Finset Site → ℝ≥0∞,
      (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
      (∀ A : Finset Site, f A ≤ ENNReal.ofReal (3 / flowG L β)) →
      volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal jₕ →
        Auxiliary1304.pair L β (fun A D => finLift f D * Auxiliary1304.loss L β 1 A D) ≤
            ENNReal.ofReal (C * jₕ ^ (1 + 1 / 200 : ℝ)) ∧
        Auxiliary1304.pair L β (fun A D => Auxiliary1304.loss L β 1 D A * Auxiliary1304.loss L β 1 A D) ≤
            ENNReal.ofReal (C * jₕ ^ (1 + (1 / 250 : ℝ) / 8 / 4))) :
    Auxiliary1304.pair L β (Auxiliary1304.ht L β k) ≤
        ENNReal.ofReal ((2 + C₀) * max C 0 * jₕ ^ (1 + (1 / 250 : ℝ) / 8 / 4)) := by
  obtain ⟨f, htrans, hsize, hvar, he⟩ := aux36_scaled_residual hL hb hG hC₀ hjₕ k hk hVar
  obtain ⟨hf, hcross⟩ := hForce f htrans hsize hvar
  unfold Auxiliary1304.ht
  simp only [he, add_mul, mul_assoc]
  rw [aux36_pair_add hb, aux36_pair_scale ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right hf _) hcross).trans ?_
  have hpow := Real.rpow_le_rpow_of_exponent_ge hjₕ hjₕ₁
    (by norm_num : 1 + (1 / 250 : ℝ) / 8 / 4 ≤ 1 + 1 / 200)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  refine (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
    hpow (by positivity) hC)) _) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left C 0) (by positivity)))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

-- makes the positive part available before summing either contact label.
private theorem aux36_exposed_domain {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (u v : Site) (w : {x : Site // x ∉ F}) (p : ℕ+) :
    (∫⁻ ω, finLift (fun C => ENNReal.ofReal (Auxiliary1300.loss L β F p C u v))
      (clusterOff F ω w) ∂percolationMeasure L β) ≤
    (∫⁻ ω, finLift (fun C => ENNReal.ofReal (Auxiliary1300.positive L β F 1 p C u v))
      (clusterOff F ω w) ∂percolationMeasure L β) +
    (∫⁻ ω, finLift (fun C => ENNReal.ofReal (Auxiliary1300.positive L β F p 1 C v u))
      (clusterOff F ω w) ∂percolationMeasure L β) := by
  have hCond : Auxiliary270.CondInd L β := fun C x _ hE => cluster_conditioning_indep L β C x hE
  obtain ⟨hfirst, hsecond, _, hQ, hbalance⟩ := Auxiliary271.triple_identity hb hCond F
    (fun C m _ x => Auxiliary558.offMoment_union_le L β F C.val m x)
    (fun U s t hs ht x y => Auxiliary47.offDeficit_nonneg hb U s t hs ht x y) w 1 p le_rfl p.pos u v
  let q := offDeficit L β F 1 p u v
  let qC := fun C : Finset Site => offDeficit L β (F ∪ C) 1 p u v
  let π := fun C : Auxiliary270.ExteriorSet F => Auxiliary270.prb L β F w C
  let Q := ∑' C, π C * ENNReal.ofReal (qC C.val)
  let E := ∑' C, π C * ENNReal.ofReal (q - qC C.val)
  have hQ' : Q ≠ ⊤ := hQ
  have hq (C : Finset Site) : 0 ≤ qC C ∧ qC C ≤ q :=
    ⟨Auxiliary47.offDeficit_nonneg hb _ 1 p le_rfl p.pos u v,
      (exterior_deficit_domain_order_on_lattice L β hb F (F ∪ C) Finset.subset_union_left).1 1 p u v⟩
  have hz : E + Q = ENNReal.ofReal q := by
    simp only [E, Q, ← tsum_add, ← mul_add,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (hq _).2) (hq _).1, sub_add_cancel,
      ENNReal.tsum_mul_right, π, Auxiliary271.prb_sum_one hb F w, one_mul]
  have hE : E ≠ ⊤ := ne_top_of_le_ne_top (hz ▸ ENNReal.ofReal_ne_top) le_self_add
  have hreal : E.toReal = q - Q.toReal := by
    have he := congrArg ENNReal.toReal hz
    rw [ENNReal.toReal_add hE hQ', ENNReal.toReal_ofReal ((hq ∅).1.trans (hq ∅).2)] at he
    linarith
  have hplus (s t : ℕ+) (x y : Site) (C : Auxiliary270.ExteriorSet F) :
      ENNReal.ofReal (Auxiliary1300.positive L β F s t C.val x y) =
        Auxiliary270.restoredVolume s C.val x * (offMoment L β F t y - offMoment L β (F ∪ C.val) t y) := by
    have hm := Auxiliary558.offMoment_union_le L β F C.val t y
    have hfin := (Auxiliary47.offMoment_lt_top hb F t y).ne
    by_cases hx : x ∈ C.val
    · simp only [Auxiliary1300.positive, Auxiliary270.restoredVolume, hx, ite_true,
        momentDeletionIncrement, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ← ENNReal.toReal_sub_of_le hm hfin,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin tsub_le_self)]
    · simp [Auxiliary1300.positive, Auxiliary270.restoredVolume, hx]
  simp only [clusterOff_of_notMem w.property, Auxiliary558.lintegral_finLift_cluster hb F w, hplus]
  change E ≤ _
  apply (ENNReal.toReal_le_toReal hE (ENNReal.add_ne_top.mpr ⟨hfirst, hsecond⟩)).mp
  rw [hreal]
  exact hbalance.trans_le (sub_le_self _ ENNReal.toReal_nonneg)

private theorem aux36_domain_identity {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (b c : Site) :
    Auxiliary1300.Identity L β F b c := by
  intro p
  unfold Auxiliary1300.summed
  simp only [← tsum_add]
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => tsum_le_tsum fun w => ?_
  rw [← mul_add]
  by_cases hw : w ∈ F
  · simp [Auxiliary1300.JF, hw]
  · exact mul_le_mul_right (aux36_exposed_domain hb F u v ⟨w, hw⟩ p) _

private theorem aux36_domain_cap {n L : ℕ} [NeZero n] {β : ℝ≥0} {α : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hS : 0 < switchingFactor L β) (hlam : 0 < flowLambda L β) :
    Auxiliary1304.cap L β n α (Auxiliary1300.D L β 1) /
      ENNReal.ofReal (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3)) ≤
        2 * ENNReal.ofReal (flowLambda L β ^ (-((n - 1 : ℕ) : ℝ) * α)) *
          Auxiliary1304.pair L β (fun A B => (mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)) *
            Auxiliary1304.loss L β 1 A B) := by
  let H := flowG L β * chiReal L β
  let g := ENNReal.ofReal H
  let t (A B : Set Site) := (mergeRate L A B / g) * Auxiliary1304.loss L β 1 A B
  have hχ := Auxiliary214.chiReal_pos' hb
  have hζ := Auxiliary214.zetaReal_pos' hb
  have hH := mul_pos hG hχ
  have hg0 : g ≠ 0 := (ENNReal.ofReal_pos.mpr hH).ne'
  have hsw := aux36_capped_switch (n := n) α hG hχ hS
  have hEst : Auxiliary1304.Estimate L β 2 1 (Auxiliary1300.D L β 1) t := by
    intro F hF
    have hin (B : Finset Site) (hd : Disjoint F B) :
        Auxiliary1299.incSum L β F B 1 = g * F.card * Auxiliary1304.loss L β 1 F B := by
      have h := exterior_deletion_loss_nonneg hL hb F B hd 1 le_rfl
      simpa only [Auxiliary1304.loss, finLift_coe, PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one, g, H]
        using Auxiliary1299.inc_eq hH hζ hF B 1 h.1 h.2.2.1
    have hsum := Auxiliary1299.sum_scalar_le hb F 1 (by
      unfold Auxiliary1299.triple
      simp only [← tsum_add]
      refine tsum_le_tsum fun u => tsum_le_tsum fun v => tsum_le_tsum fun w => ?_
      rw [← mul_add]
      by_cases hw : w ∈ F
      · have he : ∀ ω, clusterOff F ω w = ((∅ : Finset Site) : Set Site) :=
          fun ω => by simpa only [Finset.coe_empty] using clusterOff_of_mem hw ω
        simp_rw [he, finLift_coe]
        simp [momentDeletionIncrement]
      · exact mul_le_mul_right (aux36_exposed_domain hb F u v ⟨w, hw⟩ 1) _)
    let R (B : Finset Site) := (B.card : ℝ≥0∞) * t F B
    have hrow : Auxiliary1299.row L β F R = Auxiliary1304.row L β t F := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
      refine tsum_congr fun B => ?_
      obtain ⟨x, hx, hxB⟩ := B.property
      have hB : B.val = clusterOff F ω x := hxB.trans (clusterOff_of_notMem hx ω).symm
      have hf : B.val.Finite := hB.symm ▸ ((hω x).subset (Auxiliary47.clusterOff_subset_cluster F ω x))
      obtain ⟨S, hS⟩ := hf.exists_finset_coe
      rw [← hS, finLift_coe]
      simp only [R, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      ac_rfl
    change _ ≤ 2 * ENNReal.ofReal (H ^ 2 * 1) * F.card * Auxiliary1304.row L β t F
    rw [mul_one, ENNReal.ofReal_pow hH.le, ← hrow]
    refine hsum.trans ?_
    rw [← one_mul (Auxiliary1299.row L β F _)]
    apply Auxiliary1299.row_mono
    intro B hd
    simp only [PNat.val_ofNat, pow_one, hin B hd, R, t, one_mul]
    have he : mergeRate L F B = (mergeRate L F B / g) * g :=
      (ENNReal.div_mul_cancel hg0 ENNReal.ofReal_ne_top).symm
    conv_lhs => rw [he]
    change _ ≤ 2 * g ^ 2 * F.card * _
    apply le_of_eq
    ring
  simpa only [mul_one, H, g, t] using
    Auxiliary1304.normalize hb hG hlam hsw (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one hEst

private theorem aux36_remainder_norm {n L : ℕ} [NeZero n] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (w : Auxiliary580.Config → Auxiliary659.Weight n) (hw : ∀ ω A b c, w ω A b c ≤ 1)
    (hm : ∀ A b c, Measurable fun ω => w ω A b c) (k : Space) :
    ‖Auxiliary659.err L β w k‖ₑ ≤ Auxiliary1100.path L β (Auxiliary1100.hcost L β k (n := n)) := by
  obtain ⟨q, hq, hrep⟩ := Auxiliary659.average L β hw hm
  rw [Auxiliary659.err_eq hL hb hrep hq hw hm k, Auxiliary1100.path_eq hb]
  unfold Auxiliary580.br rootBracketComplex
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  have hfin := hω 0
  have hvol : Auxiliary1100.vol ω ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have htop : Auxiliary1100.vol ω ≠ ⊤ := by exact_mod_cast hfin.encard_lt_top.ne
  have hp : 0 < (Auxiliary1100.vol ω).toReal := ENNReal.toReal_pos hvol htop
  simp only [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le,
    ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_toReal htop]
  apply ENNReal.div_le_div_right
  unfold F16.pathSum Auxiliary1100.total Auxiliary1100.arg
  rw [show (cluster ω 0) = (hfin.toFinset : Set Site) from hfin.coe_toFinset.symm, finLift_coe]
  rw [ofReal_norm]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun A => ?_)
  rw [Complex.real_smul, eNorm_mul]
  refine mul_le_mul' (Auxiliary580.ecast_le _) ?_
  unfold Auxiliary659.total Auxiliary1100.row
  refine (eNorm_sum_le ..).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (eNorm_sum_le ..).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [ENNReal.coe_one, one_mul, eNorm_mul, show ‖(q A.val b c : ℂ)‖ₑ = (q A.val b c : ℝ≥0∞) by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]]
  refine (mul_le_of_le_one_left' (by exact_mod_cast hq A.val b c)).trans ?_
  unfold Auxiliary659.label
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun u => ?_)
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun v => ?_)
  rw [eNorm_mul, ← ofReal_norm, ← Complex.ofReal_mul, Complex.norm_of_nonneg
    (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))]
  apply mul_le_mul_right
  simpa only [Auxiliary659.first, Auxiliary1100.rule, Auxiliary1100.change, Auxiliary1100.cut, Auxiliary1100.rH, Auxiliary659.domain,
    Auxiliary1100.d, Auxiliary580.rh, Auxiliary580.vol, Auxiliary1100.gx, Auxiliary580.gx, Auxiliary580.μ, Auxiliary659.rate, id_eq, ite_true] using
      Auxiliary1100.h_bound hL hb (0 : Fin n) k id (fun _ => rfl) true A.val u v

private theorem aux36_root_tail {n L : ℕ} [NeZero n] {β : ℝ≥0} {α D : ℝ} (s : ℕ)
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hS : 0 < switchingFactor L β) (hlam : 0 < flowLambda L β) (hD : 0 < D)
    (hpoly : Auxiliary541.raw L β s (n - 1) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
      ENNReal.ofReal D) (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1) :
    Auxiliary1300.tailSum L β α (n - 1) (fun F b c => ENNReal.ofReal (Auxiliary541.errH L β k F b c)) ≤
      ENNReal.ofReal (8 * D * (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3)) *
        (flowG L β)⁻¹ * flowLambda L β ^ (((s + 2 : ℕ) : ℝ) * α)) := by
  let P := D / flowLambda L β ^ (1 / 2 : ℝ)
  have hP : 0 < P := div_pos hD (Real.rpow_pos_of_pos hlam _)
  have he : P * flowLambda L β ^ (1 - (1 / 2 : ℝ)) = D := by
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlam _).ne'
  have hpoly' := hpoly.trans_eq (congrArg ENNReal.ofReal he.symm)
  have hχ := Auxiliary214.chiReal_pos' hb
  have hζ := Auxiliary214.zetaReal_pos' hb
  have ho : Auxiliary541.Order L β := fun F p q x y =>
    ((exterior_deficits_nonneg_and_domain_order L β hb F F Subset.rfl).1 p q x y).2.2.2.2.2
  have ht := Auxiliary541.bound_all hb hG hχ hζ hlam hS n α s (by norm_num : (0 : ℝ) < 8)
    hP (le_refl (8 * P)) hpoly' 1 zero_lt_one
    (fun F b c => ENNReal.ofReal (Auxiliary541.errH L β k F b c)) (by
      intro F b c
      rw [mul_one]
      exact (Auxiliary541.boundH hL hb hG ho le_rfl F b c k hk).trans
        (mul_le_mul_right (Auxiliary541.h_majorant hζ F b c) _))
  have hsum : Auxiliary1300.tailSum L β α (n - 1) (fun F b c => ENNReal.ofReal (Auxiliary541.errH L β k F b c)) =
      Auxiliary541.tailSum L β α (n - 1) (fun F b c => ENNReal.ofReal (Auxiliary541.errH L β k F b c)) := by
    unfold Auxiliary1300.tailSum Auxiliary541.tailSum rootBracket
    apply lintegral_congr
    intro ω
    congr 1
    apply congrFun
    congr 1
    funext F
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    split <;> simp [mul_assoc, *]
  rw [hsum]
  refine ht.trans_eq ?_
  unfold Auxiliary541.targetBound P
  rw [mul_one, Real.rpow_add hlam]
  field_simp [(Real.rpow_pos_of_pos hlam (1 / 2 : ℝ)).ne']

private theorem aux36_domain_tail {n L : ℕ} [NeZero n] {β : ℝ≥0} {α D : ℝ} (s : ℕ)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hS : 0 < switchingFactor L β) (hlam : 0 < flowLambda L β) (hD : 0 < D)
    (hpoly : Auxiliary1300.raw L β s (n - 1) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      ENNReal.ofReal D) :
    Auxiliary1300.tailSum L β α (n - 1) (Auxiliary1300.D L β 1) ≤
      ENNReal.ofReal (4 * D * (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3)) *
        (flowG L β)⁻¹ * flowLambda L β ^ ((s : ℝ) * α)) := by
  let P := D / flowLambda L β ^ (1 / 2 : ℝ)
  have hP : 0 < P := div_pos hD (Real.rpow_pos_of_pos hlam _)
  have he : P * flowLambda L β ^ (1 - (1 / 2 : ℝ)) = D := by
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlam _).ne'
  have hpoly' := hpoly.trans_eq (congrArg ENNReal.ofReal he.symm)
  have hζ := Auxiliary214.zetaReal_pos' hb
  have ht := Auxiliary1300.bound_tail hb hG (Auxiliary214.chiReal_pos' hb) hζ hlam hS n α s hP hpoly'
    zero_lt_one (Auxiliary1300.majorants hb hζ (aux36_domain_identity hb)).1
  refine ht.trans_eq ?_
  unfold P
  rw [mul_one, Real.rpow_add hlam]
  field_simp [(Real.rpow_pos_of_pos hlam (1 / 2 : ℝ)).ne']

open Auxiliary2977.PathErrorMajorantsAfterTruncationChoice in
private theorem aux36_remainder_split {n L : ℕ} [NeZero n] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (w : Auxiliary580.Config → Auxiliary659.Weight n) (hw : ∀ ω A b c, w ω A b c ≤ 1)
    (hm : ∀ A b c, Measurable fun ω => w ω A b c) (k : Space)
    (hk : ‖k‖ * corrLength L β ≤ 1) (α : ℝ) :
    let f := fun F b c => ENNReal.ofReal (Auxiliary541.errH L β k F b c)
    ‖Auxiliary659.err L β w k‖ₑ ≤ (Auxiliary1304.cap L β n α f + Auxiliary1300.tailSum L β α (n - 1) f) +
      Auxiliary536.chordTotal (n := n) L β 1 (fun _ => 1) +
      (Auxiliary1304.cap L β n α (Auxiliary1300.D L β 1) + Auxiliary1300.tailSum L β α (n - 1) (Auxiliary1300.D L β 1)) := by
  intro f
  have h := wave_bound (n := n) hL hb₀ hb k α
  rw [totalPath_fin hb, show waveTest L β k = f from funext fun F =>
    funext fun b => funext fun c => wave_eq hL hb k hk F b c] at h
  simp only [contacts, Auxiliary1100.ct, splitCost] at h
  refine (aux36_remainder_norm hL hb w hw hm k).trans ?_
  simpa only [Auxiliary1100.path, Auxiliary1100.row, ENNReal.coe_one, one_mul] using h

private theorem aux36_capped_power {α c₀ jₕ lam B : ℝ} {n : ℕ} [NeZero n]
    (hα : α = Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.alpha n)
    (hc₀ : 0 < c₀) (hjₕ : 0 < jₕ) (hj₁ : jₕ ≤ 1) (hl : c₀ * jₕ ≤ lam)
    (hB : 0 ≤ B) :
    2 * ENNReal.ofReal (lam ^ (-((n - 1 : ℕ) : ℝ) * α)) *
      ENNReal.ofReal (B * jₕ ^ (1 + Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.ca)) ≤
      ENNReal.ofReal ((2 * B * c₀ ^ (-((n - 1 : ℕ) : ℝ) * α)) *
        jₕ ^ (1 + Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.ca / 2)) := by
  subst α
  let a := Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.alpha n
  let c := Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.ca
  let t := -((n - 1 : ℕ) : ℝ) * a
  have ht : t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
    (Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.alpha_pos n).le
  have hp : lam ^ t ≤ c₀ ^ t * jₕ ^ t := by
    rw [← Real.mul_rpow hc₀.le hjₕ.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ hjₕ) hl ht
  have hg : 1 + c / 2 ≤ t + (1 + c) := by
    have h := Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.gain n
    have hg : 0 ≤ Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.gamma := by norm_num
    dsimp [t, a, c]
    linarith
  change 2 * ENNReal.ofReal (lam ^ t) * ENNReal.ofReal (B * jₕ ^ (1 + c)) ≤ _
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg ((mul_pos hc₀ hjₕ).trans_le hl).le _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * (c₀ ^ t * jₕ ^ t) * (B * jₕ ^ (1+c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
    _ = (2 * B * c₀ ^ t) * jₕ ^ (t + (1 + c)) := by rw [Real.rpow_add hjₕ t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hjₕ hj₁ hg) (by positivity)

private theorem aux36_tail_power {K₀ C₀ jₕ lam t : ℝ}
    (hC₀ : 0 < C₀) (hjₕ : 0 < jₕ) (hj₁ : jₕ ≤ 1)
    (hlam : 0 < lam) (hl : lam ≤ C₀ * jₕ) (ht : 0 ≤ t) (hk : K₀ + 2 ≤ t) :
    jₕ ^ (-K₀) * lam ^ t ≤ C₀ ^ t * jₕ ^ (2 : ℝ) := by
  have hp : lam ^ t ≤ C₀ ^ t * jₕ ^ t := by
    rw [← Real.mul_rpow hC₀.le hjₕ.le]
    exact Real.rpow_le_rpow hlam.le hl ht
  calc
    _ ≤ jₕ ^ (-K₀) * (C₀ ^ t * jₕ ^ t) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = C₀ ^ t * jₕ ^ (-K₀ + t) := by rw [Real.rpow_add hjₕ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hjₕ hj₁ (by linarith)) (by positivity)

open Auxiliary2977.PathErrorMajorantsAfterTruncationChoice in
private theorem aux36_small_remainder {n L : ℕ} [NeZero n] {β : ℝ≥0}
    (s : ℕ) {K₀ c₀ C₀ jₕ Rw Rd Dw Dd Ch : ℝ}
    (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : c₀ ≤ flowG L β) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hjₕ : 0 < jₕ) (hj₁ : jₕ ≤ 1)
    (hl : c₀ * jₕ ≤ flowLambda L β) (hu : flowLambda L β ≤ C₀ * jₕ)
    (hs : K₀ + 2 ≤ (s : ℝ) * alpha n)
    (hRw : 0 ≤ Rw) (hRd : 0 ≤ Rd) (hDw : 0 < Dw) (hDd : 0 < Dd) (hCh : 0 ≤ Ch)
    (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1)
    (hW : Auxiliary1304.pair L β (Auxiliary1304.ht L β k) ≤ ENNReal.ofReal (Rw * jₕ ^ (1 + ca)))
    (hD : Auxiliary1304.pair L β (fun A B => (mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)) *
      Auxiliary1304.loss L β 1 A B) ≤ ENNReal.ofReal (Rd * jₕ ^ (1 + ca)))
    (hP₁ : Auxiliary541.raw L β s (n - 1) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
      ENNReal.ofReal (Dw * jₕ ^ (-K₀)))
    (hP₂ : Auxiliary1300.raw L β s (n - 1) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      ENNReal.ofReal (Dd * jₕ ^ (-K₀)))
    (hC : Auxiliary536.chordTotal (n := n) L β 1 (fun _ => 1) ≤ ENNReal.ofReal
      (Ch * flowG L β * chiReal L β * cycleUnitU L β (n + 1) * jₕ ^ (1 / 4000 : ℝ)))
    (w : Auxiliary580.Config → Auxiliary659.Weight n) (hw : ∀ ω A b c, w ω A b c ≤ 1)
    (hm : ∀ A b c, Measurable fun ω => w ω A b c) :
    let t := -((n - 1 : ℕ) : ℝ) * alpha n
    let P := 2 * (Rw + Rd) * c₀ ^ t +
      (8 * Dw * C₀ ^ (((s + 2 : ℕ) : ℝ) * alpha n) + 4 * Dd * C₀ ^ ((s : ℝ) * alpha n)) / c₀
    ‖Auxiliary659.err L β w k‖ₑ ≤ ENNReal.ofReal
      ((P / c₀ + Ch) * (flowG L β * chiReal L β * cycleUnitU L β (n + 1)) * jₕ ^ (ca / 2)) := by
  intro t P
  let A := flowG L β ^ (n + 2) * chiReal L β ^ (n + 3)
  let U := flowG L β * chiReal L β * cycleUnitU L β (n + 1)
  let e : ℝ := 1 + ca / 2
  have hGPos := hc₀.trans_le hG
  have hχ := Auxiliary214.chiReal_pos' hb
  have hA : 0 < A := by unfold A; positivity
  have hlPos := (mul_pos hc₀ hjₕ).trans_le hl
  have hU : 0 < U := by
    unfold U
    rw [unit_eq]
    exact mul_pos hlPos hA
  have hS : 0 < switchingFactor L β := Auxiliary631.switchingFactor_pos hL hb₀
  have hsmall : e ≤ 2 := by norm_num [e, ca]
  have unpack (x : ℝ≥0∞) (B : ℝ) (hB : 0 ≤ B)
      (h : x / ENNReal.ofReal A ≤ ENNReal.ofReal B) :
      x ≤ ENNReal.ofReal (A * B) := by
    rw [mul_comm, ENNReal.ofReal_mul hB]
    exact (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top).symm.trans_le
      (mul_le_mul_left h _)
  have hcap₁ := aux36_wave_cap (n := n) (α := alpha n) hL hb₀ hb hGPos hlPos k
  have hcap₂ := aux36_domain_cap (n := n) (α := alpha n) hL hb hGPos hS hlPos
  have hcap (x : ℝ≥0∞) (B : ℝ) (hB : 0 ≤ B)
      (h : x / ENNReal.ofReal A ≤ 2 * ENNReal.ofReal (flowLambda L β ^ t) *
        ENNReal.ofReal (B * jₕ ^ (1 + ca))) :
      x ≤ ENNReal.ofReal (A * (2 * B * c₀ ^ t) * jₕ ^ e) := by
    have hh := unpack x ((2 * B * c₀ ^ t) * jₕ ^ e) (by positivity)
      (h.trans (aux36_capped_power (n := n) rfl hc₀ hjₕ hj₁ hl hB))
    simpa only [mul_assoc] using hh
  have htailPow (D v p : ℝ) (hD : 0 ≤ D) (hv : 0 ≤ v) (hp : 0 ≤ p)
      (hkp : K₀ + 2 ≤ p) :
      v * (D * jₕ ^ (-K₀)) * A * (flowG L β)⁻¹ * flowLambda L β ^ p ≤
        A * (v * D * C₀ ^ p / c₀) * jₕ ^ e := by
    have ht := aux36_tail_power hC₀ hjₕ hj₁ hlPos hu hp hkp
    have hi : (flowG L β)⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hG
    have he := Real.rpow_le_rpow_of_exponent_ge hjₕ hj₁ hsmall
    calc
      _ = A * (v * D) * ((flowG L β)⁻¹ * (jₕ ^ (-K₀) * flowLambda L β ^ p)) := by ring
      _ ≤ A * (v * D) * (c₀⁻¹ * (C₀ ^ p * jₕ ^ e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hi
          (ht.trans (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity) (by positivity))
          (by positivity)
      _ = _ := by ring
  have hroot := aux36_root_tail (n := n) (α := alpha n) s hL hb hGPos hS hlPos
    (mul_pos hDw (Real.rpow_pos_of_pos hjₕ _)) hP₁ k hk
  have hdom := aux36_domain_tail (n := n) (α := alpha n) s hb hGPos hS hlPos
    (mul_pos hDd (Real.rpow_pos_of_pos hjₕ _)) hP₂
  have ha := (alpha_pos n).le
  have hs' : (s : ℝ) * alpha n ≤ ((s + 2 : ℕ) : ℝ) * alpha n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right s 2) ha
  have hr := hroot.trans (ENNReal.ofReal_le_ofReal (htailPow Dw 8 _ hDw.le (by norm_num)
    (by positivity) (hs.trans hs')))
  have hd := hdom.trans (ENNReal.ofReal_le_ofReal (htailPow Dd 4 _ hDd.le (by norm_num)
    (by positivity) hs))
  have hwc := hcap _ Rw hRw (hcap₁.trans (mul_le_mul_right hW _))
  have hdc := hcap _ Rd hRd (hcap₂.trans (mul_le_mul_right hD _))
  have hCc : Auxiliary536.chordTotal (n := n) L β 1 (fun _ => 1) ≤
      ENNReal.ofReal (Ch * U * jₕ ^ (ca / 2)) := by
    refine hC.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = Ch * U * jₕ ^ (1 / 4000 : ℝ) := by unfold U; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hjₕ hj₁ (by norm_num [ca])) (mul_nonneg hCh hU.le)
  refine (aux36_remainder_split hL hb₀ hb w hw hm k hk (alpha n)).trans ?_
  refine (add_le_add (add_le_add (add_le_add hwc hr) hCc) (add_le_add hdc hd)).trans ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hP : 0 ≤ P := by unfold P; positivity
  have hAU : A * jₕ ≤ U / c₀ := by
    apply (le_div_iff₀ hc₀).mpr
    unfold U
    rw [unit_eq]
    calc
      _ = (c₀ * jₕ) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hA.le
  rw [show jₕ ^ e = jₕ * jₕ ^ (ca / 2) by rw [Real.rpow_add hjₕ, Real.rpow_one]]
  calc
    _ = (P * (A * jₕ) + Ch * U) * jₕ ^ (ca / 2) := by unfold P; ring
    _ ≤ (P * (U / c₀) + Ch * U) * jₕ ^ (ca / 2) := by gcongr
    _ = _ := by ring

end Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
