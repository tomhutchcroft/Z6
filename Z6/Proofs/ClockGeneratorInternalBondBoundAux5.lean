module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux4

/-!
# Internal-bond opening bound: auxiliary lemmas 5

Applying the switching input bond by bond: the root weight `Zf` is bounded by `1 /
switchingFactor` times the root weight `Zp` of the merged pair.
-/

@[expose] public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary631
open TreeWitnesses

theorem switchingFactor_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β) :
    0 < switchingFactor L β := by
  unfold switchingFactor
  have hJ := entryJ_pos hL
  have hx : 0 < (β : ℝ) * entryJ L := mul_pos (by exact_mod_cast hβ0) hJ
  have := Real.add_one_lt_exp hx.ne'
  exact div_pos hJ (by linarith)

/-- The root weight of the merged pair at the root `b`. -/
noncomputable def Zp (L : ℕ) (β : ℝ≥0) (ω : Bond → Bool) (b : Site) : ℝ≥0∞ :=
  open Classical in
  ∑' c, if c ∉ cluster ω b then
    mergeRate L (cluster ω b) (cluster ω c) ^ 2 *
      ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b ∪ cluster ω c))
    else 0

/-- The weight of the pair `(c, d)` at the root `0`. -/
noncomputable def fcd (L : ℕ) (β : ℝ≥0) (c : Site) (d : Bond) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' e, tm L β ω 0 c d e

open Classical in
/-- The switched weight of the pair `(c, d)`. -/
noncomputable def gcd (L : ℕ) (β : ℝ≥0) (c : Site) (d : Bond) (ω : Bond → Bool) : ℝ≥0∞ :=
  if ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
      ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v) then
    ENNReal.ofReal (bondRate L d) * fcd L β c d (Function.update ω d true) else 0

theorem measurable_fcd (L : ℕ) (β : ℝ≥0) (c : Site) (d : Bond) : Measurable (fcd L β c d) :=
  Measurable.tsum fun e => measurable_tm L β 0 c d e

theorem cluster_ne_iff (ω : Bond → Bool) (x y : Site) :
    cluster ω x ≠ cluster ω y ↔ y ∉ cluster ω x := by
  constructor
  · intro h hy; exact h (cluster_eq_of_mem hy).symm
  · intro h he; exact h (he ▸ mem_cluster_self ω y)

theorem ms_cond (c : Site) (d : Bond) :
    MeasurableSet {ω : Bond → Bool | ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
      ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)} := by
  have : {ω : Bond → Bool | ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
      ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)} =
      {ω | ω d = false} ∩ ({ω | c ∈ cluster ω 0}ᶜ ∩ ⋃ u, ⋃ v, {ω : Bond → Bool |
        d.val = s(u, v) ∧ (u ∈ cluster ω 0 ∧ v ∈ cluster ω c)}) := by
    ext ω
    simp only [cluster_ne_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iUnion]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨u, hu, v, hv, h⟩; exact ⟨u, v, h, hu, hv⟩
    · rintro ⟨u, v, h, hu, hv⟩; exact ⟨u, hu, v, hv, h⟩
  rw [this]
  refine (measurableSet_eq_fun (measurable_pi_apply d) measurable_const).inter
    ((measurableSet_mem_cluster_at c 0).compl.inter
      (MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_))
  exact ms_const_and _ ((measurableSet_mem_cluster_at u 0).inter (measurableSet_mem_cluster_at v c))

theorem measurable_gcd (L : ℕ) (β : ℝ≥0) (c : Site) (d : Bond) : Measurable (gcd L β c d) := by
  classical
  unfold gcd
  exact Measurable.ite (ms_cond c d)
    (((measurable_fcd L β c d).comp (measurable_update_const d true)).const_mul _) measurable_const

open Classical in
theorem fcd_eq_ite (L : ℕ) (β : ℝ≥0) (c : Site) (d : Bond) (ω : Bond → Bool) :
    fcd L β c d ω = if d ∈ pivotalBonds ω 0 c then fcd L β c d ω else 0 := by
  by_cases h : d ∈ pivotalBonds ω 0 c
  · rw [ite_pos' h]
  · rw [ite_neg' h]
    unfold fcd
    refine tsum_eq_zero_iff.2 fun e => ?_
    unfold tm
    rw [ite_neg']
    intro hh
    exact h hh.2.1.1

theorem step_cd (hS : SwitchInput) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : Site) (d : Bond) :
    ∫⁻ ω, fcd L β c d ω ∂percolationMeasure L β ≤
      (ENNReal.ofReal (switchingFactor L β))⁻¹ * ∫⁻ ω, gcd L β c d ω ∂percolationMeasure L β := by
  classical
  have hfun : ∫⁻ ω, fcd L β c d ω ∂percolationMeasure L β =
      ∫⁻ ω, (if d ∈ pivotalBonds ω 0 c then fcd L β c d ω else 0) ∂percolationMeasure L β :=
    lintegral_congr fun ω => fcd_eq_ite L β c d ω
  by_cases hd : bondRate L d = entryJ L
  · have hsw := switch_pair hS hL hβ0 hβ d hd 0 c (fcd L β c d) (measurable_fcd L β c d)
    have hs0 : ENNReal.ofReal (switchingFactor L β) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (switchingFactor_pos hL hβ0)).ne'
    have hg : ∫⁻ ω, gcd L β c d ω ∂percolationMeasure L β =
        ENNReal.ofReal (entryJ L) * ∫⁻ ω, (if ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
          ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)
          then fcd L β c d (Function.update ω d true) else 0) ∂percolationMeasure L β := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      unfold gcd
      rw [hd]
      split_ifs <;> simp
    rw [hfun, hg, hsw, ← mul_assoc, ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
  · have h0 : ∫⁻ ω, (if d ∈ pivotalBonds ω 0 c then fcd L β c d ω else 0) ∂percolationMeasure L β
        = 0 := by
      have hae : ∀ᵐ ω ∂percolationMeasure L β,
          (if d ∈ pivotalBonds ω 0 c then fcd L β c d ω else 0) = 0 := by
        filter_upwards [ae_closed_of_rate_ne (β := β) d hd] with ω h
        rw [ite_neg']
        intro hp
        have := hp.1
        rw [h] at this
        exact Bool.false_ne_true this
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [hfun, h0]
    exact bot_le

theorem cluster_disjoint_of_ne {ω : Bond → Bool} {x y : Site} (h : cluster ω x ≠ cluster ω y) :
    Disjoint (cluster ω x) (cluster ω y) :=
  Set.disjoint_left.2 fun _ hx hy => h ((cluster_eq_of_mem hx).symm.trans (cluster_eq_of_mem hy))

open Classical in
theorem tm_switched_le (L : ℕ) (β : ℝ≥0) {ω : Bond → Bool} {c : Site} {d : Bond}
    (hcond : ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
      ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)) (e : Bond) :
    tm L β (Function.update ω d true) 0 c d e ≤
      (if ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
        ENNReal.ofReal (bondRate L e) else 0) *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 0 c)
          (cluster ω 0 ∪ cluster ω c)) := by
  obtain ⟨hd0, hne, u0, hu0, v0, hv0, hdv⟩ := hcond
  have hmerge : cluster (Function.update ω d true) 0 = cluster ω 0 ∪ cluster ω c :=
    cluster_update_true_merge hdv hu0 hv0
  have hω : Function.update ω d false = ω := by
    funext x
    by_cases hx : x = d
    · subst hx; simp [hd0]
    · simp [Function.update_of_ne hx]
  unfold tm
  by_cases hP : c ∈ cluster (Function.update ω d true) 0 ∧
      d ∈ jset (Function.update ω d true) 0 c e ∧ Function.update ω d true e = false ∧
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
    rw [ite_pos' ⟨hc, ⟨hjs.1, hjs.2⟩, hωe, hall⟩, ite_pos' hP', hmerge]
  · rw [ite_neg' hP]
    exact bot_le

theorem fcd_switched_le (L : ℕ) (β : ℝ≥0) {ω : Bond → Bool} {c : Site} {d : Bond}
    (hcond : ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
      ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)) :
    fcd L β c d (Function.update ω d true) ≤
      mergeRate L (cluster ω 0) (cluster ω c) *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 0 c)
          (cluster ω 0 ∪ cluster ω c)) := by
  classical
  unfold fcd
  calc ∑' e, tm L β (Function.update ω d true) 0 c d e
      ≤ ∑' e : Bond, (if ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
        ENNReal.ofReal (bondRate L e) else 0) *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 0 c)
          (cluster ω 0 ∪ cluster ω c)) := tsum_le_tsum fun e => tm_switched_le L β hcond e
    _ = (∑' e : Bond, (if ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
        ENNReal.ofReal (bondRate L e) else 0)) *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 0 c)
          (cluster ω 0 ∪ cluster ω c)) := ENNReal.tsum_mul_right
    _ ≤ _ := by
        gcongr
        exact sum_bonds_between_le L _ _ (cluster_disjoint_of_ne hcond.2.1)

open Classical in
theorem tsum_gcd_le (L : ℕ) (β : ℝ≥0) (ω : Bond → Bool) (c : Site) :
    ∑' d, gcd L β c d ω ≤ if c ∉ cluster ω 0 then
      mergeRate L (cluster ω 0) (cluster ω c) ^ 2 *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 0 c)
          (cluster ω 0 ∪ cluster ω c)) else 0 := by
  classical
  by_cases hc : c ∈ cluster ω 0
  · rw [ite_neg' (not_not.2 hc)]
    refine le_of_eq (tsum_eq_zero_iff.2 fun d => ?_)
    unfold gcd
    rw [ite_neg']
    exact fun h => h.2.1 (cluster_eq_of_mem hc).symm
  · rw [ite_pos' hc]
    set W := mergeRate L (cluster ω 0) (cluster ω c)
    set X := ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 0 c)
          (cluster ω 0 ∪ cluster ω c))
    have hne : cluster ω 0 ≠ cluster ω c := (cluster_ne_iff ω 0 c).2 hc
    calc ∑' d, gcd L β c d ω
        ≤ ∑' d : Bond, (if ∃ u ∈ d.val, ∃ v ∈ d.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
            ENNReal.ofReal (bondRate L d) else 0) * (W * X) := by
          refine tsum_le_tsum fun d => ?_
          unfold gcd
          by_cases hcond : ω d = false ∧ cluster ω 0 ≠ cluster ω c ∧
              ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω c, d.val = s(u, v)
          · rw [ite_pos' hcond]
            have hP : ∃ u ∈ d.val, ∃ v ∈ d.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c := by
              obtain ⟨u, hu, v, hv, h⟩ := hcond.2.2
              have h1 : u ∈ d.val := by rw [h]; exact Sym2.mem_mk_left _ _
              have h2 : v ∈ d.val := by rw [h]; exact Sym2.mem_mk_right _ _
              exact ⟨u, h1, v, h2, hu, hv⟩
            rw [ite_pos' hP]
            exact mul_le_mul_right (fcd_switched_le L β hcond) _
          · rw [ite_neg' hcond]; exact bot_le
      _ = (∑' d : Bond, (if ∃ u ∈ d.val, ∃ v ∈ d.val, u ∈ cluster ω 0 ∧ v ∈ cluster ω c then
            ENNReal.ofReal (bondRate L d) else 0)) * (W * X) := ENNReal.tsum_mul_right
      _ ≤ W * (W * X) := by
          gcongr
          exact sum_bonds_between_le L _ _ (cluster_disjoint_of_ne hne)
      _ = W ^ 2 * X := by ring

theorem lintegral_Zf_le (hS : SwitchInput) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∫⁻ ω, Zf L β ω 0 ∂percolationMeasure L β ≤
      (ENNReal.ofReal (switchingFactor L β))⁻¹ * ∫⁻ ω, Zp L β ω 0 ∂percolationMeasure L β := by
  set μ := percolationMeasure L β
  set s := (ENNReal.ofReal (switchingFactor L β))⁻¹
  have hZ : ∀ ω, Zf L β ω 0 = ∑' c, ∑' d, fcd L β c d ω := fun ω => rfl
  calc ∫⁻ ω, Zf L β ω 0 ∂μ = ∑' c, ∑' d, ∫⁻ ω, fcd L β c d ω ∂μ := by
        simp_rw [hZ]
        rw [lintegral_tsum fun c => (Measurable.tsum fun d => measurable_fcd L β c d).aemeasurable]
        refine tsum_congr fun c => ?_
        rw [lintegral_tsum fun d => (measurable_fcd L β c d).aemeasurable]
    _ ≤ ∑' c, ∑' d, s * ∫⁻ ω, gcd L β c d ω ∂μ :=
        tsum_le_tsum fun c => tsum_le_tsum fun d => step_cd hS hL hβ0 hβ c d
    _ = s * ∫⁻ ω, ∑' c, ∑' d, gcd L β c d ω ∂μ := by
        rw [lintegral_tsum fun c => (Measurable.tsum fun d => measurable_gcd L β c d).aemeasurable,
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        rw [lintegral_tsum fun d => (measurable_gcd L β c d).aemeasurable, ← ENNReal.tsum_mul_left]
    _ ≤ s * ∫⁻ ω, Zp L β ω 0 ∂μ := by
        gcongr with ω
        exact tsum_le_tsum fun c => tsum_gcd_le L β ω c

end Auxiliary631
end Z6
