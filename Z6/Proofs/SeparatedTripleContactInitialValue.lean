module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import PercLib.Models.NormalizedSmallIntensity
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import Z6.Bridge.Sharpness
import Z6.Foundations.TreeGraphBounds

/-! # Separated triple contacts: initial value -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary243

/-- The Poisson mark identity for the capped volume. -/
theorem cap_eq (M₀ : ℝ) (hM : 0 < M₀) (A : Finset (Fin 6 → ℤ)) :
    ENNReal.ofReal (M₀ * (1 - Real.exp (-(A.card : ℝ) / M₀))) =
      ENNReal.ofReal M₀ *
        (Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal)))
          {n : A → ℕ | ∃ i : A, 0 < n i} := by
  set μ : Measure (A → ℕ) :=
    Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal)) with hμ
  have hcompl : {n : A → ℕ | ∃ i : A, 0 < n i}ᶜ = Set.pi Set.univ (fun _ : A => ({0} : Set ℕ)) := by
    ext n
    simp [Set.mem_pi, Nat.pos_iff_ne_zero]
  have hmeas : MeasurableSet (Set.pi Set.univ (fun _ : A => ({0} : Set ℕ))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_singleton 0
  have hS : {n : A → ℕ | ∃ i : A, 0 < n i} = (Set.pi Set.univ (fun _ : A => ({0} : Set ℕ)))ᶜ := by
    rw [← hcompl, compl_compl]
  have hprob : μ {n : A → ℕ | ∃ i : A, 0 < n i} =
      1 - ENNReal.ofReal (Real.exp (-(M₀⁻¹ * A.card))) := by
    rw [hS, prob_compl_eq_one_sub hmeas, hμ, Measure.pi_pi]
    simp only [ProbabilityTheory.poissonMeasure_singleton, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
    congr 2
    rw [Real.toNNReal_of_nonneg (inv_nonneg.mpr hM.le)]
    simp only [NNReal.coe_mk, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hle : Real.exp (-(M₀⁻¹ * A.card)) ≤ 1 := by
    have : 0 ≤ M₀⁻¹ * A.card := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [hprob, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul hM.le]
  congr 2
  rw [neg_div, div_eq_inv_mul]

section Port
open Set

theorem flowG_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < flowG L β := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [flowG]
  apply div_pos _ (sq_pos_of_pos hχ)
  by_cases hp : 0 < β
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds (show 0 < (β : ℝ) from hp))]
    open PercLib.Percolation.Bond in
    have hdiag : ∀ x, Bridge.boxKernel L s(x, x) = 0 := by
      intro x
      simp [Bridge.boxKernel_mk, interaction]
    open PercLib.Percolation.Bond in
    have hnonzero : Bridge.boxKernel L ≠ 0 := by
      intro hz
      have he := congrArg (fun k => k s((0 : Fin 6 → ℤ), Pi.single 0 1)) hz
      rw [Bridge.boxKernel_mk, sub_zero] at he
      exact (Real.toNNReal_pos.mpr (Foundations.interaction_single_pos hL)).ne' he
    have hder := (PercLib.Percolation.Bond.strictMonoOn_and_deriv_pos_toReal_chi_of_transitive
        (Bridge.boxKernel L) hdiag hnonzero (Bridge.boxKernel_transitive L)
        (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ)).2
    have hd := hder (β : ℝ) (by
      refine ⟨hp, ?_⟩
      simpa only [Real.toNNReal_coe, ← Bridge.criticalIntensity_eq_rootCriticalIntensity] using hβ)
    have heq : chiReal L = fun b : ℝ => (PercLib.Percolation.Bond.chi
        (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0).toReal := by
      funext b
      rw [chiReal, Bridge.susceptibility_eq_chi]
    rwa [heq]
  have hz : β = 0 := le_antisymm (not_lt.mp hp) bot_le
  subst β
  change 0 < derivWithin (chiReal L) (Ici 0) 0
  open PercLib.Percolation.Bond in
  have hrow : ∀ v : Fin 6 → ℤ,
      rowSum (fun e => (Bridge.boxKernel L e : ℝ≥0∞)) v = 1 := by
    intro v
    classical
    rw [rowSum_def]
    have hs : Summable (fun w : Fin 6 → ℤ => interaction L (w - v)) :=
      (Equiv.subRight v).summable_iff.mpr (Bridge.summable_interaction L)
    calc
      (∑' w : Fin 6 → ℤ, if w = v then 0 else (Bridge.boxKernel L s(v, w) : ℝ≥0∞))
          = ∑' w : Fin 6 → ℤ, ENNReal.ofReal (interaction L (w - v)) :=
            tsum_congr fun w => by
              split_ifs with h
              · subst w
                simp [interaction]
              · simp [← ENNReal.ofReal_coe_nnreal, Bridge.coe_boxKernel_mk]
      _ = ENNReal.ofReal (∑' w : Fin 6 → ℤ, interaction L (w - v)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun w => Bridge.interaction_nonneg L _) hs).symm
      _ = 1 := by
        have ht : (∑' w : Fin 6 → ℤ, interaction L (w - v)) =
            ∑' w : Fin 6 → ℤ, interaction L w := (Equiv.subRight v).tsum_eq _
        rw [ht, Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  have hzero : chiReal L 0 = 1 := by
    simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  have hd : HasDerivWithinAt (chiReal L) 1 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp
    rw [hset]
    have hlo : Tendsto (fun x : ℝ => 1 - x / 2) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun x : ℝ => 1 - x / 2) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hhi : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun x : ℝ => (1 - x)⁻¹) 0 := by fun_prop (disch := norm_num)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 - x / 2 ≤ slope (chiReal L) 0 x ∧
        slope (chiReal L) 0 x ≤ (1 - x)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with x hx hx1
      have hx0 : 0 < x := hx
      obtain ⟨_, h1, h2⟩ := PercLib.Models.NormalizedSmallIntensity.toReal_chi_bounds
        (Bridge.boxKernel L) hrow hx0.le hx1 0
      rw [← Bridge.susceptibility_eq_chi] at h1 h2
      change _ ≤ chiReal L x at h1
      change chiReal L x ≤ _ at h2
      rw [slope_def_field, hzero, sub_zero, le_div_iff₀ hx0, div_le_iff₀ hx0]
      constructor
      · nlinarith
      · have hmul := inv_mul_cancel₀ (sub_ne_zero.mpr hx1.ne')
        nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hb.mono fun _ => And.left)
      (hb.mono fun _ => And.right)
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))]
  norm_num

end Port

/-- Finite power of a double series. -/
theorem tsum_pi_prod {A B : Type*} (f : A → B → ℝ≥0∞) (n : ℕ) :
    ∑' u : Fin n → A, ∑' v : Fin n → B, ∏ i, f (u i) (v i) = (∑' a, ∑' b, f a b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).tsum_eq]
    simp only [Fin.consEquiv_apply]
    rw [tsum_prod']
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ (a : A) (u : Fin n → A), ∑' v : Fin (n + 1) → B,
        f a (v 0) * ∏ i : Fin n, f (u i) (v i.succ) =
        ∑' b : B, f a b * ∑' v : Fin n → B, ∏ i : Fin n, f (u i) (v i) := by
      intro a u
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => B)).tsum_eq]
      rw [tsum_prod']
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      refine tsum_congr fun b => ?_
      rw [ENNReal.tsum_mul_left]
    simp only [this]
    rw [pow_succ', ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_right]
    simp only [← ENNReal.tsum_mul_left]
    rw [tsum_comm]

/-- The separated triples of the statement. -/
noncomputable def tri (L : ℕ) (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
    if Function.Injective (fun i => cluster ω (u i)) ∧
        Function.Injective (fun i => cluster ω (v i)) then
      ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0

/-- The count of the statement. -/
noncomputable def cnt (L : ℕ) (βy b : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ p, (∑' B : {B : Set (Fin 6 → ℤ) //
        B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
      F p.1 (cluster (fun e => p.1 e || p.2 e) 0) B) /
      ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)
    ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))) /
    ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)

theorem tri_le (L : ℕ) (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) :
    tri L ω A B ≤ mergeRate L A B ^ 3 := by
  unfold tri
  calc _ ≤ ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
        ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) := by
        refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
        split_ifs
        · exact le_rfl
        · exact bot_le
    _ = _ := by
        rw [tsum_pi_prod (fun (a : A) (b : B) => ENNReal.ofReal (interaction L (b.1 - a.1))) 3]
        rfl

theorem percolationMeasure_zero (L : ℕ) :
    percolationMeasure L 0 = Measure.dirac (fun _ : Bond => false) := by
  have h0 : ∀ q : unitInterval, (q : ℝ) = 0 →
      ProbabilityTheory.bernoulliMeasure true false q = Measure.dirac false := by
    intro q hq
    have : q = 0 := Subtype.ext hq
    rw [this]
    simp
  rw [← Measure.infinitePi_dirac (fun _ : Bond => false)]
  unfold percolationMeasure
  congr 1
  funext e
  exact h0 _ (by simp)

theorem tri_zero (L : ℕ) (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) (hA : A = cluster ω 0) :
    tri L ω A B = 0 := by
  subst hA
  unfold tri
  refine tsum_eq_zero_iff.2 fun u => tsum_eq_zero_iff.2 fun v => ?_
  rw [ite_eq_right_iff]
  intro h
  exfalso
  obtain ⟨hinj, -⟩ := h
  have h : cluster ω (u 0) = cluster ω (u 1) := by
    rw [cluster_eq_of_mem (u 0).2, cluster_eq_of_mem (u 1).2]
  exact absurd (hinj h) (by decide)

theorem cnt_self (L : ℕ) (βy : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ ω A B, tri L ω A B = 0 → F ω A B = 0) : cnt L βy βy F = 0 := by
  unfold cnt
  rw [tsub_self, percolationMeasure_zero]
  have hae : ∀ᵐ p ∂(percolationMeasure L βy).prod (Measure.dirac (fun _ : Bond => false)),
      p.2 = fun _ => false := by
    have : ∀ᵐ q ∂(Measure.dirac (fun _ : Bond => false)), q = fun _ => false :=
      ae_dirac_iff (measurableSet_singleton _) |>.2 rfl
    exact (Measure.quasiMeasurePreserving_snd).ae this
  have hint : (∫⁻ p, (∑' B : {B : Set (Fin 6 → ℤ) //
        B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
      F p.1 (cluster (fun e => p.1 e || p.2 e) 0) B) /
      ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞)
    ∂(percolationMeasure L βy).prod (Measure.dirac (fun _ : Bond => false))) = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [hae] with p hp
    have hl : (fun e => p.1 e || p.2 e) = p.1 := by
      funext e
      simp [hp]
    have h0 : ∀ B : {B : Set (Fin 6 → ℤ) //
        B ∈ clusters (fun e => p.1 e || p.2 e) ∧ B ≠ cluster (fun e => p.1 e || p.2 e) 0},
        F p.1 (cluster (fun e => p.1 e || p.2 e) 0) B = 0 := by
      intro B
      refine hF _ _ _ ?_
      exact tri_zero L p.1 _ _ (congrArg (fun ω => cluster ω 0) hl)
    simp [h0]
  rw [hint, ENNReal.zero_div]

theorem weight_sum {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin 6 → ℤ)) :
    ∑' x, ENNReal.ofReal (attachWeight L A x) = A.card := by
  have hrow (a : Fin 6 → ℤ) :
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq _
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem mergeRate_le_card {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin 6 → ℤ))
    (B : Set (Fin 6 → ℤ)) : mergeRate L (A : Set (Fin 6 → ℤ)) B ≤ A.card := by
  have h := Auxiliary49.mergeRate_finite_left L A B
  calc mergeRate L (A : Set (Fin 6 → ℤ)) B = ∑' x : B, ENNReal.ofReal (attachWeight L A x) := h
    _ ≤ ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) :=
      tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun x => ENNReal.ofReal (attachWeight L A x))
    _ = A.card := weight_sum hL A

/-- The integrand of the numerator of `total`, as a function of the late configuration. -/
noncomputable def Phi (L : ℕ) (ω : Bond → Bool) : ℝ≥0∞ :=
  (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((cluster ω 0).encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
      mergeRate L (cluster ω 0) B ^ 3) / ((cluster ω 0).encard : ℝ≥0∞)

/-- The first exterior row off a finite cluster. -/
noncomputable def Qrow (L : ℕ) (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C

/-- A measurable majorant of `Phi`. -/
noncomputable def Psi (L : ℕ) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' A : Finset (Fin 6 → ℤ), {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
    (fun ω => (A.card : ℝ≥0∞) ^ 2 * Qrow L A ω) ω

theorem phi_le {L : ℕ} (hL : 1 ≤ L) (ω : Bond → Bool)
    (hf : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤) : Phi L ω ≤ Psi L ω := by
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro htop
    exact hf (by rw [htop]; rfl)
  set A := hfin.toFinset with hAdef
  have hA : cluster ω 0 = (A : Set (Fin 6 → ℤ)) := (Set.Finite.coe_toFinset hfin).symm
  have hcard : ((cluster ω 0).encard : ℝ≥0∞) = (A.card : ℝ≥0∞) := by
    rw [hA, Set.encard_coe_eq_coe_finsetCard]
    simp
  have hne0 : (A.card : ℝ≥0∞) ≠ 0 := by
    have := one_le_encard_cluster ω
    rw [hcard] at this
    exact (zero_lt_one.trans_le this).ne'
  have hAtop : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hterm : (A.card : ℝ≥0∞) ^ 2 * Qrow L A ω ≤ Psi L ω := by
    refine le_trans ?_ (le_tsum (fun A : Finset (Fin 6 → ℤ) => {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
    (fun ω => (A.card : ℝ≥0∞) ^ 2 * Qrow L A ω) ω) A)
    rw [Set.indicator_of_mem (by simpa using hA)]
  refine le_trans ?_ hterm
  let e : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0} ≃ clustersOff A ω :=
    Equiv.subtypeEquivRight (fun B => by
      rw [Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA, hA]
      exact Iff.rfl)
  have hsum : (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (A.card : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (A : Set (Fin 6 → ℤ)) B ^ 3) =
      ∑' C : clustersOff A ω, (A.card : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (A : Set (Fin 6 → ℤ)) C ^ 3 :=
    e.tsum_eq (fun C : clustersOff A ω => (A.card : ℝ≥0∞) *
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L (A : Set (Fin 6 → ℤ)) C ^ 3)
  have hPhi : Phi L ω = (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (A.card : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (A : Set (Fin 6 → ℤ)) B ^ 3) / (A.card : ℝ≥0∞) := by
    unfold Phi
    rw [hcard]
    congr 2
    funext B
    rw [congrArg (fun S : Set (Fin 6 → ℤ) => mergeRate L S B.1) hA]
  rw [hPhi, hsum]
  refine ENNReal.div_le_of_le_mul ?_
  unfold Qrow
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun C => ?_
  have hW := mergeRate_le_card hL A (C : Set (Fin 6 → ℤ))
  have hW3 : mergeRate L (A : Set (Fin 6 → ℤ)) C ^ 3 ≤
      (A.card : ℝ≥0∞) ^ 2 * mergeRate L (A : Set (Fin 6 → ℤ)) C := by
    calc _ = mergeRate L (A : Set (Fin 6 → ℤ)) C ^ 2 * mergeRate L (A : Set (Fin 6 → ℤ)) C := by
          ring
      _ ≤ _ := by gcongr
  calc (A.card : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (A : Set (Fin 6 → ℤ)) C ^ 3
      ≤ (A.card : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ((A.card : ℝ≥0∞) ^ 2 * mergeRate L (A : Set (Fin 6 → ℤ)) C) := by gcongr
    _ = _ := by ring

theorem measurable_qrow (L : ℕ) (A : Finset (Fin 6 → ℤ)) : Measurable (Qrow L A) :=
  Auxiliary57.measurable_exterior_first_rate L A

theorem qrow_closeAt (L : ℕ) (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    Qrow L A (closeAt A ω) = Qrow L A ω := by
  unfold Qrow
  rw [Auxiliary49.clustersOff_closeAt A ω]

theorem term_eq (L : ℕ) (b : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    ∫⁻ ω, {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => (A.card : ℝ≥0∞) ^ 2 * Qrow L A ω) ω ∂percolationMeasure L b =
      ((A.card : ℝ≥0∞) ^ 2 * attachMoment L b A 1) *
        percolationMeasure L b {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))} := by
  have hcond := fun (E : Set (Bond → Bool)) (hE : MeasurableSet E) =>
    cluster_conditioning_indep L b A 0 hE
  have hf : Measurable (fun η => (A.card : ℝ≥0∞) ^ 2 * Qrow L A η) :=
    measurable_const.mul (measurable_qrow L A)
  have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L b A 0 hcond _ hf
  have hl : ∀ ω, {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => (A.card : ℝ≥0∞) ^ 2 * Qrow L A ω) ω =
      (A.card : ℝ≥0∞) ^ 2 * Qrow L A (closeAt A ω) *
        {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases hc : cluster ω 0 = (A : Set (Fin 6 → ℤ))
    · simp [Set.indicator, hc, qrow_closeAt]
    · simp [Set.indicator, hc]
  rw [lintegral_congr hl, h]
  simp only [qrow_closeAt]
  have hq : ∫⁻ ω, Qrow L A ω ∂percolationMeasure L b = attachMoment L b A 1 :=
    Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L b A
  rw [lintegral_const_mul _ (measurable_qrow L A), hq]

theorem lintegral_psi_lt_top {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∫⁻ ω, Psi L ω ∂percolationMeasure L b < ⊤ := by
  let μ := percolationMeasure L b
  have hm : ∀ A : Finset (Fin 6 → ℤ), Measurable
      ({η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => (A.card : ℝ≥0∞) ^ 2 * Qrow L A ω)) := fun A =>
    (measurable_const.mul (measurable_qrow L A)).indicator (measurableSet_cluster_eq 0 _)
  have h1 : ∫⁻ ω, Psi L ω ∂μ = ∑' A : Finset (Fin 6 → ℤ), ∫⁻ ω,
      {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => (A.card : ℝ≥0∞) ^ 2 * Qrow L A ω) ω ∂μ := by
    unfold Psi
    exact lintegral_tsum fun A => (hm A).aemeasurable
  have h2 : ∀ A : Finset (Fin 6 → ℤ), ∫⁻ ω,
      {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => (A.card : ℝ≥0∞) ^ 2 * Qrow L A ω) ω ∂μ ≤
      ∫⁻ ω, {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun _ => (A.card : ℝ≥0∞) ^ 3 * susceptibility L b) ω ∂μ := by
    intro A
    rw [term_eq, lintegral_indicator_const (measurableSet_cluster_eq 0 _)]
    have := Auxiliary49.attachMoment_one_le hL b A
    calc ((A.card : ℝ≥0∞) ^ 2 * attachMoment L b A 1) * μ {η | cluster η 0 = (A : Set (Fin 6 → ℤ))}
        ≤ ((A.card : ℝ≥0∞) ^ 2 * (A.card * susceptibility L b)) *
          μ {η | cluster η 0 = (A : Set (Fin 6 → ℤ))} := by gcongr
      _ = _ := by ring
  have h3 : ∑' A : Finset (Fin 6 → ℤ), ∫⁻ ω,
      {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun _ => (A.card : ℝ≥0∞) ^ 3 * susceptibility L b) ω ∂μ =
      ∫⁻ ω, ∑' A : Finset (Fin 6 → ℤ),
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (fun _ => (A.card : ℝ≥0∞) ^ 3 * susceptibility L b) ω ∂μ := by
    symm
    exact lintegral_tsum fun A =>
      (measurable_const.indicator (measurableSet_cluster_eq 0 _)).aemeasurable
  have h4 : ∫⁻ ω, ∑' A : Finset (Fin 6 → ℤ),
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (fun _ => (A.card : ℝ≥0∞) ^ 3 * susceptibility L b) ω ∂μ =
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 3 * susceptibility L b ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
    have hfin : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hω (by rw [htop]; rfl)
    obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (Fin 6 → ℤ), cluster ω 0 = (A₀ : Set (Fin 6 → ℤ)) :=
      ⟨hfin.toFinset, (Set.Finite.coe_toFinset hfin).symm⟩
    have hcard : ((cluster ω 0).encard : ℝ≥0∞) = (A₀.card : ℝ≥0∞) := by
      rw [hA₀, Set.encard_coe_eq_coe_finsetCard]
      simp
    rw [tsum_eq_single A₀]
    · rw [Set.indicator_of_mem (by simpa using hA₀), hcard]
    · intro A hA'
      refine Set.indicator_of_notMem (fun h => hA' ?_) _
      simp only [Set.mem_ofPred_eq] at h
      rw [← Finset.coe_inj, ← hA₀, h]
  have h5 : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 3 * susceptibility L b ∂μ < ⊤ := by
    rw [lintegral_mul_const _ (measurable_encard_cluster.pow_const 3)]
    exact ENNReal.mul_lt_top (volumeMoment_lt_top hb 3) (susceptibility_lt_top hb)
  rw [h1]
  exact lt_of_le_of_lt (le_trans (tsum_le_tsum h2) (h3.le.trans h4.le)) h5

theorem measurable_psi (L : ℕ) : Measurable (Psi L) := by
  unfold Psi
  exact Measurable.tsum fun A =>
    (measurable_const.mul (measurable_qrow L A)).indicator (measurableSet_cluster_eq 0 _)

theorem measurable_late : Measurable
    (fun p : (Bond → Bool) × (Bond → Bool) => fun e : Bond => p.1 e || p.2 e) := by
  refine measurable_pi_iff.2 fun e => ?_
  have h1 : Measurable (fun p : (Bond → Bool) × (Bond → Bool) => (p.1 e, p.2 e)) :=
    ((measurable_pi_apply e).comp measurable_fst).prodMk
      ((measurable_pi_apply e).comp measurable_snd)
  exact (measurable_of_countable (fun q : Bool × Bool => q.1 || q.2)).comp h1

theorem num_lt_top {L : ℕ} (hL : 1 ≤ L) {βy b : ℝ≥0} (hyb : βy ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∫⁻ p, Phi L (fun e => p.1 e || p.2 e)
      ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy)) < ⊤ := by
  have hmap := Auxiliary59.superposition_law L βy b hyb
  have hae : ∀ᵐ p ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy)),
      ((cluster (fun e => p.1 e || p.2 e) 0).encard : ℝ≥0∞) ≠ ⊤ := by
    refine ae_of_ae_map (p := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤)
      measurable_late.aemeasurable ?_
    rw [hmap]
    exact ae_encard_cluster_ne_top hb
  calc _ ≤ ∫⁻ p, Psi L (fun e => p.1 e || p.2 e)
        ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with p hp
        exact phi_le hL _ hp
    _ = ∫⁻ ω, Psi L ω ∂percolationMeasure L b := by
        rw [← hmap, lintegral_map (measurable_psi L) measurable_late]
    _ < ⊤ := lintegral_psi_lt_top hL hb

theorem cnt_total_lt_top {L : ℕ} (hL : 1 ≤ L) {βy b : ℝ≥0} (hyb : βy ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) :
    cnt L βy b (fun _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
      (mergeRate L A B) ^ 3) < ⊤ := by
  have hχ : 0 < chiReal L b :=
    chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hb)
  unfold cnt
  refine ENNReal.div_lt_top (num_lt_top hL hyb hb).ne ?_
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem cnt_mono (L : ℕ) (βy b : ℝ≥0)
    (F F' : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (h : ∀ ω A B, F ω A B ≤ F' ω A B) : cnt L βy b F ≤ cnt L βy b F' := by
  unfold cnt
  refine ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _
  exact ENNReal.div_le_div_right (tsum_le_tsum fun B => h _ _ _) _

end Auxiliary243

/-- The two-time clock law uses independent increments. Independent Poisson marks on disjoint clusters
are averaged using their exact product b(a)b(a′). Nonnegativity of the real difference is the
inequality between the finite counts. -/
theorem separated_triple_contact_initial_value (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
          let h (b : ℝ≥0) := count b (fun ω A B =>
            cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          (∀ A : Finset (Fin 6 → ℤ),
            let marks := Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal))
            cap A.card = ENNReal.ofReal M₀ * marks {n | ∃ i : A, 0 < n i}) ∧
          h βy = 0 ∧ ∀ b ∈ Set.Icc βy β, separated b ≤ total b ∧ ns b + separated b = total b ∧ total b < ⊤ := by
  have _h1 := hδ
  have _h2 := hc₀
  have _h3 := hc₀₁
  refine ⟨1, fun L hL T _ β hβ hs ht => ?_⟩
  intro d κ ι₀ κM x y M₀ βy hβy hχy joint late triples count cap h separated total ns
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβ0 : 0 < (β : ℝ) := by
    rcases (NNReal.coe_nonneg β).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have hz : (β : ℝ) = 0 := h0.symm
      have hs0 : 0 < entryS0 L := by
        unfold entryS0
        have := one_le_entryR hL
        positivity
      have h1 : chiReal L (β : ℝ) = 1 := by
        rw [hz]
        simp [chiReal, Bridge.susceptibility_eq_chi,
          PercLib.Percolation.Bond.chi_intensity_zero]
      have h2 : flowTime L (β : ℝ) = 0 := by
        rw [flowTime, h1, Real.log_one]
      linarith
  have hd : 0 < d := flowLambda_pos hL hβ0 hβ'
  have hM : 0 < M₀ :=
    mul_pos (zero_lt_one.trans_le (one_le_zetaReal hβ')) (Real.rpow_pos_of_pos hd _)
  refine ⟨fun A => Auxiliary243.cap_eq M₀ hM A, ?_, ?_⟩
  · show Auxiliary243.cnt L βy βy (fun ω A B =>
      cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B) = 0
    refine Auxiliary243.cnt_self L βy _ fun ω A B h0 => ?_
    show cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * Auxiliary243.tri L ω A B = 0
    rw [h0, mul_zero]
  · intro b hb
    obtain ⟨hyb, hbβ⟩ := hb
    have hbcrit : (b : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hbβ) hβ
    have hG : 0 < flowG L b := Auxiliary243.flowG_pos hL hbcrit
    have hle : Auxiliary243.cnt L βy b (fun ω A B =>
        (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * Auxiliary243.tri L ω A B) ≤
        Auxiliary243.cnt L βy b (fun _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
          (mergeRate L A B) ^ 3) :=
      Auxiliary243.cnt_mono L βy b _ _ fun ω A B => by
        gcongr
        exact Auxiliary243.tri_le L ω A B
    have htop := Auxiliary243.cnt_total_lt_top hL hyb hbcrit hG
    refine ⟨hle, ?_, htop⟩
    show Auxiliary243.cnt L βy b (fun _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
          (mergeRate L A B) ^ 3) -
        Auxiliary243.cnt L βy b (fun ω A B =>
        (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * Auxiliary243.tri L ω A B) +
        Auxiliary243.cnt L βy b (fun ω A B =>
        (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * Auxiliary243.tri L ω A B) =
        Auxiliary243.cnt L βy b (fun _ A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
          (mergeRate L A B) ^ 3)
    exact tsub_add_cancel_of_le hle

end Z6
