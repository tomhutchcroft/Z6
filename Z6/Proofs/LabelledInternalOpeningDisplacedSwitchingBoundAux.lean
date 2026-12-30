module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Foundations.Rerooting
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.ClockGeneratorInternalBondBoundAux7
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Displaced internal-bond switching: the switching chain for a general weight

The single-bond switching chain of `clk:generator#internal-bond`, for a general nonnegative weight
`W F b c` of the seed set and the two endpoints in place of the unit deficit. The weight only needs
to be translation covariant.
-/

@[expose] public section

open MeasureTheory Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2581
open TreeWitnesses

open Classical in
/-- The weight of one `(b, c, d, e)` configuration in the opening bound, for the weight `W`. -/
noncomputable def tm (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (ω : Bond → Bool)
    (b c : Site) (d e : Bond) : ℝ≥0∞ :=
  if c ∈ cluster ω b ∧ d ∈ Auxiliary631.jset ω b c e ∧ ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b) then
    ENNReal.ofReal (bondRate L e) * finLift (fun F => W F b c) (cluster ω b)
  else 0

/-- The weight of one root `b`. -/
noncomputable def Zf (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (ω : Bond → Bool)
    (b : Site) : ℝ≥0∞ :=
  ∑' c, ∑' d, ∑' e, tm L W ω b c d e

open Classical in
theorem tsum_d_tm (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (ω : Bond → Bool)
    (b c : Site) (e : Bond) (hcb : c ∈ cluster ω b) :
    ∑' d, tm L W ω b c d e =
      if ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b) then
        ENNReal.ofReal (bondRate L e) * finLift (fun F => W F b c) (cluster ω b) *
          ((Auxiliary631.jset ω b c e).ncard : ℝ≥0∞) else 0 := by
  have hfin : (Auxiliary631.jset ω b c e).Finite := (pivotalBonds_finite hcb).subset fun d hd => hd.1
  by_cases hE : ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b)
  · rw [Auxiliary631.ite_pos' hE]
    have : ∀ d, tm L W ω b c d e = (Auxiliary631.jset ω b c e).indicator (fun _ =>
        ENNReal.ofReal (bondRate L e) * finLift (fun F => W F b c) (cluster ω b)) d := by
      intro d
      unfold tm
      by_cases hd : d ∈ Auxiliary631.jset ω b c e
      · rw [Auxiliary631.ite_pos' ⟨hcb, hd, hE.1, hE.2⟩, Set.indicator_of_mem hd]
      · rw [Auxiliary631.ite_neg' (fun h => hd h.2.1), Set.indicator_of_notMem hd]
    have h2 : ((Auxiliary631.jset ω b c e).encard : ℝ≥0∞) = ((Auxiliary631.jset ω b c e).ncard : ℝ≥0∞) := by
      rw [← hfin.cast_ncard_eq]; rfl
    rw [tsum_congr this, ← tsum_subtype (Auxiliary631.jset ω b c e) (fun _ =>
      ENNReal.ofReal (bondRate L e) * finLift (fun F => W F b c) (cluster ω b)),
      ENNReal.tsum_set_const, h2, mul_comm]
  · rw [Auxiliary631.ite_neg' hE]
    refine tsum_eq_zero_iff.2 fun d => ?_
    unfold tm
    simp [hE]

theorem measurable_tm (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (b c : Site)
    (d e : Bond) : Measurable fun ω => tm L W ω b c d e := by
  classical
  unfold tm
  refine Measurable.ite ?_ ?_ measurable_const
  · have h1 := Auxiliary631.measurableSet_mem_cluster_at c b
    have h2 := Auxiliary631.ms_jset b c d e
    have h3 : MeasurableSet {ω : Bond → Bool | ω e = false} :=
      measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    have h4 : MeasurableSet {ω : Bond → Bool | ∀ u ∈ e.val, u ∈ cluster ω b} := by
      have : {ω : Bond → Bool | ∀ u ∈ e.val, u ∈ cluster ω b} =
          ⋂ u, {ω | u ∈ e.val → u ∈ cluster ω b} := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun u =>
        Auxiliary631.ms_const_imp _ (Auxiliary631.measurableSet_mem_cluster_at u b)
    exact h1.inter (h2.inter (h3.inter h4))
  · exact ((Auxiliary631.measurable_finLift _).comp (Bridge.measurable_cluster b)).const_mul _

theorem measurable_Zf (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (b : Site) :
    Measurable fun ω => Zf L W ω b := by
  unfold Zf
  exact Measurable.tsum fun c => Measurable.tsum fun d => Measurable.tsum fun e =>
    measurable_tm L W b c d e

/-- Translation covariance of a weight. -/
def Covariant (W : Finset Site → Site → Site → ℝ≥0∞) : Prop :=
  ∀ (F : Finset Site) (b c a : Site), W (F.image (· + a)) (b + a) (c + a) = W F b c

theorem tm_shift (L : ℕ) {W : Finset Site → Site → Site → ℝ≥0∞} (hW : Covariant W) (a : Site)
    (ω : Bond → Bool) (b c : Site) (d e : Bond) :
    tm L W (shiftConfig a ω) (b + a) (c + a) (bondTranslate a d) (bondTranslate a e) =
      tm L W ω b c d e := by
  classical
  unfold tm
  have hc := add_mem_cluster_shiftConfig_iff a ω b c
  have hj := Auxiliary631.jset_shift a ω b c d e
  have hall : (∀ u ∈ (bondTranslate a e).val, u ∈ cluster (shiftConfig a ω) (b + a)) ↔
      ∀ u ∈ e.val, u ∈ cluster ω b := by
    constructor
    · intro h u hu
      exact (add_mem_cluster_shiftConfig_iff a ω b u).1
        (h _ ((Auxiliary631.mem_bondTranslate_val a e u).2 hu))
    · intro h u' hu'
      obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hu'
      exact (add_mem_cluster_shiftConfig_iff a ω b u).2 (h u hu)
  have hfl : finLift (fun F => W F (b + a) (c + a)) (cluster (shiftConfig a ω) (b + a)) =
      finLift (fun F => W F b c) (cluster ω b) := by
    rw [cluster_shiftConfig]
    exact Auxiliary631.finLift_image a _ _ (fun F => hW F b c a) _
  rw [shiftConfig_apply_bondTranslate, hfl, Auxiliary631.bondRate_bondTranslate]
  exact if_congr (and_congr hc (and_congr hj (and_congr Iff.rfl hall))) rfl rfl

theorem Zf_shift (L : ℕ) {W : Finset Site → Site → Site → ℝ≥0∞} (hW : Covariant W) (a : Site)
    (ω : Bond → Bool) (b : Site) :
    Zf L W (shiftConfig a ω) (b + a) = Zf L W ω b := by
  unfold Zf
  have h1 := (Equiv.addRight a).tsum_eq
    (fun c' => ∑' d', ∑' e', tm L W (shiftConfig a ω) (b + a) c' d' e')
  rw [← h1]
  refine tsum_congr fun c => ?_
  have h2 := (bondTranslate a).tsum_eq
    (fun d' => ∑' e', tm L W (shiftConfig a ω) (b + a) (Equiv.addRight a c) d' e')
  rw [← h2]
  refine tsum_congr fun d => ?_
  have h3 := (bondTranslate a).tsum_eq
    (fun e' => tm L W (shiftConfig a ω) (b + a) (Equiv.addRight a c) (bondTranslate a d) e')
  rw [← h3]
  exact tsum_congr fun e => tm_shift L hW a ω b c d e

/-- The root weight of the merged pair at the root `b`. -/
noncomputable def Zp (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (ω : Bond → Bool)
    (b : Site) : ℝ≥0∞ :=
  open Classical in
  ∑' c, if c ∉ cluster ω b then
    mergeRate L (cluster ω b) (cluster ω c) ^ 2 *
      finLift (fun F => W F b c) (cluster ω b ∪ cluster ω c)
    else 0

/-- The weight of the pair `(c, d)` at the root `0`. -/
noncomputable def fcd (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (c : Site) (d : Bond)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' e, tm L W ω 0 c d e

open Classical in
/-- The switched weight of the pair `(c, d)`. -/
noncomputable def gcd (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (c : Site) (d : Bond)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  if ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
      ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v) then
    ENNReal.ofReal (bondRate L d) * fcd L W c d (Function.update ω d true) else 0

theorem measurable_fcd (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (c : Site) (d : Bond) :
    Measurable (fcd L W c d) :=
  Measurable.tsum fun e => measurable_tm L W 0 c d e

theorem measurable_gcd (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (c : Site) (d : Bond) :
    Measurable (gcd L W c d) := by
  classical
  unfold gcd
  exact Measurable.ite (Auxiliary631.ms_cond c d)
    (((measurable_fcd L W c d).comp (Auxiliary631.measurable_update_const d true)).const_mul _)
    measurable_const

open Classical in
theorem fcd_eq_ite (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (c : Site) (d : Bond)
    (ω : Bond → Bool) :
    fcd L W c d ω = if d ∈ pivotalBonds ω 0 c then fcd L W c d ω else 0 := by
  by_cases h : d ∈ pivotalBonds ω 0 c
  · rw [Auxiliary631.ite_pos' h]
  · rw [Auxiliary631.ite_neg' h]
    unfold fcd
    refine tsum_eq_zero_iff.2 fun e => ?_
    unfold tm
    rw [Auxiliary631.ite_neg']
    intro hh
    exact h hh.2.1.1

theorem step_cd (hS : Auxiliary631.SwitchInput) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (W : Finset Site → Site → Site → ℝ≥0∞)
    (c : Site) (d : Bond) :
    ∫⁻ ω, fcd L W c d ω ∂percolationMeasure L β ≤
      (ENNReal.ofReal (switchingFactor L β))⁻¹ *
        ∫⁻ ω, gcd L W c d ω ∂percolationMeasure L β := by
  classical
  have hfun : ∫⁻ ω, fcd L W c d ω ∂percolationMeasure L β =
      ∫⁻ ω, (if d ∈ pivotalBonds ω 0 c then fcd L W c d ω else 0) ∂percolationMeasure L β :=
    lintegral_congr fun ω => fcd_eq_ite L W c d ω
  by_cases hd : bondRate L d = entryJ L
  · have hsw := Auxiliary631.switch_pair hS hL hβ0 hβ d hd 0 c (fcd L W c d) (measurable_fcd L W c d)
    have hs0 : ENNReal.ofReal (switchingFactor L β) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Auxiliary631.switchingFactor_pos hL hβ0)).ne'
    have hg : ∫⁻ ω, gcd L W c d ω ∂percolationMeasure L β =
        ENNReal.ofReal (entryJ L) * ∫⁻ ω, (if ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
          ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)
          then fcd L W c d (Function.update ω d true) else 0) ∂percolationMeasure L β := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      unfold gcd
      rw [hd]
      split_ifs <;> simp
    rw [hfun, hg, hsw, ← mul_assoc, ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
  · have h0 : ∫⁻ ω, (if d ∈ pivotalBonds ω 0 c then fcd L W c d ω else 0)
        ∂percolationMeasure L β = 0 := by
      have hae : ∀ᵐ ω ∂percolationMeasure L β,
          (if d ∈ pivotalBonds ω 0 c then fcd L W c d ω else 0) = 0 := by
        filter_upwards [Auxiliary631.ae_closed_of_rate_ne (β := β) d hd] with ω h
        rw [Auxiliary631.ite_neg']
        intro hp
        have := hp.1
        rw [h] at this
        exact Bool.false_ne_true this
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [hfun, h0]
    exact bot_le

open Classical in
theorem tm_switched_le (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) {ω : Bond → Bool}
    {c : Site} {d : Bond}
    (hcond : ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
      ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)) (e : Bond) :
    tm L W (Function.update ω d true) 0 c d e ≤
      (if ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
        ENNReal.ofReal (bondRate L e) else 0) *
        finLift (fun F => W F 0 c) (cluster ω 0 ∪ cluster ω c) := by
  obtain ⟨hd0, hne, u0, hu0, v0, hv0, hdv⟩ := hcond
  have hmerge : cluster (Function.update ω d true) 0 = cluster ω 0 ∪ cluster ω c :=
    Auxiliary631.cluster_update_true_merge hdv hu0 hv0
  have hω : Function.update ω d false = ω := by
    funext x
    by_cases hx : x = d
    · subst hx; simp [hd0]
    · simp [Function.update_of_ne hx]
  unfold tm
  by_cases hP : c ∈ cluster (Function.update ω d true) 0 ∧
      d ∈ Auxiliary631.jset (Function.update ω d true) 0 c e ∧ Function.update ω d true e = false ∧
      ∀ u ∈ e.val, u ∈ cluster (Function.update ω d true) 0
  · obtain ⟨hc, hjs, hωe, hall⟩ := hP
    obtain ⟨u, hu, v, hv, h1, h2⟩ := hjs.2
    rw [Function.update_idem, hω] at h1 h2
    have hvB : v ∈ cluster ω c := by
      have := hall v hv
      rw [hmerge] at this
      rcases this with h | h
      · exact absurd h h2
      · exact h
    have hP' : ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c :=
      ⟨u, hu, v, hv, h1, hvB⟩
    rw [Auxiliary631.ite_pos' ⟨hc, ⟨hjs.1, hjs.2⟩, hωe, hall⟩, Auxiliary631.ite_pos' hP', hmerge]
  · rw [Auxiliary631.ite_neg' hP]
    exact bot_le

theorem fcd_switched_le (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) {ω : Bond → Bool}
    {c : Site} {d : Bond}
    (hcond : ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
      ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)) :
    fcd L W c d (Function.update ω d true) ≤
      mergeRate L (cluster ω 0) (cluster ω c) *
        finLift (fun F => W F 0 c) (cluster ω 0 ∪ cluster ω c) := by
  classical
  unfold fcd
  calc ∑' e, tm L W (Function.update ω d true) 0 c d e
      ≤ ∑' e : Bond, (if ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
        ENNReal.ofReal (bondRate L e) else 0) *
        finLift (fun F => W F 0 c) (cluster ω 0 ∪ cluster ω c) :=
        tsum_le_tsum fun e => tm_switched_le L W hcond e
    _ = (∑' e : Bond, (if ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
        ENNReal.ofReal (bondRate L e) else 0)) *
        finLift (fun F => W F 0 c) (cluster ω 0 ∪ cluster ω c) := ENNReal.tsum_mul_right
    _ ≤ _ := by
        gcongr
        exact Auxiliary631.sum_bonds_between_le L _ _ (Auxiliary631.cluster_disjoint_of_ne hcond.2.1)

open Classical in
theorem tsum_gcd_le (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (ω : Bond → Bool)
    (c : Site) :
    ∑' d, gcd L W c d ω ≤ if c ∉ cluster ω 0 then
      mergeRate L (cluster ω 0) (cluster ω c) ^ 2 *
        finLift (fun F => W F 0 c) (cluster ω 0 ∪ cluster ω c) else 0 := by
  classical
  by_cases hc : c ∈ cluster ω 0
  · rw [Auxiliary631.ite_neg' (not_not.2 hc)]
    refine le_of_eq (tsum_eq_zero_iff.2 fun d => ?_)
    unfold gcd
    rw [Auxiliary631.ite_neg']
    exact fun h => h.2.1 (cluster_eq_of_mem hc).symm
  · rw [Auxiliary631.ite_pos' hc]
    set M := mergeRate L (cluster ω 0) (cluster ω c)
    set X := finLift (fun F => W F 0 c) (cluster ω 0 ∪ cluster ω c)
    have hne : cluster ω 0 ≠ cluster ω c := (Auxiliary631.cluster_ne_iff ω 0 c).2 hc
    calc ∑' d, gcd L W c d ω
        ≤ ∑' d : Bond, (if ∃ u ∈ d.val, ∃ v ∈ d.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
            ENNReal.ofReal (bondRate L d) else 0) * (M * X) := by
          refine tsum_le_tsum fun d => ?_
          unfold gcd
          by_cases hcond : ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
              ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)
          · rw [Auxiliary631.ite_pos' hcond]
            have hP : ∃ u ∈ d.val, ∃ v ∈ d.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c := by
              obtain ⟨u, hu, v, hv, h⟩ := hcond.2.2
              have h1 : u ∈ d.val := by rw [h]; exact Sym2.mem_mk_left _ _
              have h2 : v ∈ d.val := by rw [h]; exact Sym2.mem_mk_right _ _
              exact ⟨u, h1, v, h2, hu, hv⟩
            rw [Auxiliary631.ite_pos' hP]
            exact mul_le_mul_right (fcd_switched_le L W hcond) _
          · rw [Auxiliary631.ite_neg' hcond]; exact bot_le
      _ = (∑' d : Bond, (if ∃ u ∈ d.val, ∃ v ∈ d.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
            ENNReal.ofReal (bondRate L d) else 0)) * (M * X) := ENNReal.tsum_mul_right
      _ ≤ M * (M * X) := by
          gcongr
          exact Auxiliary631.sum_bonds_between_le L _ _ (Auxiliary631.cluster_disjoint_of_ne hne)
      _ = M ^ 2 * X := by ring

theorem lintegral_Zf_le (hS : Auxiliary631.SwitchInput) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (W : Finset Site → Site → Site → ℝ≥0∞) :
    ∫⁻ ω, Zf L W ω 0 ∂percolationMeasure L β ≤
      (ENNReal.ofReal (switchingFactor L β))⁻¹ *
        ∫⁻ ω, Zp L W ω 0 ∂percolationMeasure L β := by
  set μ := percolationMeasure L β
  set s := (ENNReal.ofReal (switchingFactor L β))⁻¹
  have hZ : ∀ ω, Zf L W ω 0 = ∑' c, ∑' d, fcd L W c d ω := fun ω => rfl
  calc ∫⁻ ω, Zf L W ω 0 ∂μ = ∑' c, ∑' d, ∫⁻ ω, fcd L W c d ω ∂μ := by
        simp_rw [hZ]
        rw [lintegral_tsum fun c =>
          (Measurable.tsum fun d => measurable_fcd L W c d).aemeasurable]
        refine tsum_congr fun c => ?_
        rw [lintegral_tsum fun d => (measurable_fcd L W c d).aemeasurable]
    _ ≤ ∑' c, ∑' d, s * ∫⁻ ω, gcd L W c d ω ∂μ :=
        tsum_le_tsum fun c => tsum_le_tsum fun d =>
          step_cd hS hL hβ0 hβ W c d
    _ = s * ∫⁻ ω, ∑' c, ∑' d, gcd L W c d ω ∂μ := by
        rw [lintegral_tsum fun c =>
            (Measurable.tsum fun d => measurable_gcd L W c d).aemeasurable,
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        rw [lintegral_tsum fun d => (measurable_gcd L W c d).aemeasurable,
          ← ENNReal.tsum_mul_left]
    _ ≤ s * ∫⁻ ω, Zp L W ω 0 ∂μ := by
        gcongr with ω
        exact tsum_le_tsum fun c => tsum_gcd_le L W ω c

theorem measurable_Zp (L : ℕ) (W : Finset Site → Site → Site → ℝ≥0∞) (b : Site) :
    Measurable fun ω => Zp L W ω b := by
  unfold Zp
  refine Measurable.tsum fun c => Measurable.ite
    (Auxiliary631.measurableSet_mem_cluster_at c b).compl ?_ measurable_const
  have h1 : Measurable fun ω : Bond → Bool =>
      mergeRate L (cluster ω b) (cluster ω c) :=
    (Auxiliary631.measurable_mergeRate' L).comp
      ((Bridge.measurable_cluster b).prodMk (Bridge.measurable_cluster c))
  have h2 : Measurable fun ω : Bond → Bool =>
      finLift (fun F => W F b c) (cluster ω b ∪ cluster ω c) :=
    (Auxiliary631.measurable_finLift _).comp ((Bridge.measurable_cluster b).union
      (Bridge.measurable_cluster c))
  exact (h1.pow_const 2).mul h2

theorem Zp_shift (L : ℕ) {W : Finset Site → Site → Site → ℝ≥0∞} (hW : Covariant W) (a : Site)
    (ω : Bond → Bool) (b : Site) :
    Zp L W (shiftConfig a ω) (b + a) = Zp L W ω b := by
  classical
  unfold Zp
  have h1 := (Equiv.addRight a).tsum_eq (fun c' =>
    if c' ∉ cluster (shiftConfig a ω) (b + a) then
      mergeRate L (cluster (shiftConfig a ω) (b + a)) (cluster (shiftConfig a ω) c') ^ 2 *
        finLift (fun F => W F (b + a) c')
          (cluster (shiftConfig a ω) (b + a) ∪ cluster (shiftConfig a ω) c') else 0)
  rw [← h1]
  refine tsum_congr fun c => ?_
  have hmem : c + a ∈ cluster (shiftConfig a ω) (b + a) ↔ c ∈ cluster ω b :=
    add_mem_cluster_shiftConfig_iff a ω b c
  simp only [Equiv.coe_addRight]
  by_cases hc : c ∈ cluster ω b
  · have h1' := hmem.2 hc
    simp only [h1', hc, not_true_eq_false, ↓reduceIte]
  · have hn : c + a ∉ cluster (shiftConfig a ω) (b + a) := fun h => hc (hmem.1 h)
    simp only [hn, hc, not_false_eq_true, ↓reduceIte]
    rw [cluster_shiftConfig, cluster_shiftConfig, ← Set.image_union, Auxiliary45.mergeRate_shift]
    congr 1
    exact Auxiliary631.finLift_image a _ _ (fun F => hW F b c a) _

end Auxiliary2581
end Z6
