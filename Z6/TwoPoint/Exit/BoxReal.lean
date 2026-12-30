module

public import Z6.TwoPoint.Exit.Box
public import Z6.TwoPoint.Library
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# The box exit bound for real expectations
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Exit

theorem exitCharge_eq {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hle : β ≤ γ) (R : ℕ) (B : Finset Pt)
    (y : Pt) : exitCharge L β γ R y (B : Set Pt) = (hE L β γ R B y).toReal := by
  have hfin := hE_ne_top hL β γ R B y
  rw [hE] at hfin ⊢
  rw [exitCharge, finLift_coe, ENNReal.toReal_add (ENNReal.add_ne_top.1 hfin).1
    (ENNReal.add_ne_top.1 hfin).2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (kappa_nonneg L hle),
    ENNReal.tsum_toReal_eq fun v => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (pE_le_one L γ R B v y))]
  congr 1
  · split_ifs <;> simp
  congr 1
  have hs (u : Pt) : Summable fun v : Pt => interaction L (v - u) * boxTau L γ R B v y := by
    refine summable_of_ne_finset_zero (s := (Finset.Icc (fun _ : Fin 6 => -(L : ℤ))
      (fun _ => (L : ℤ))).image (· + u)) fun z hz => ?_
    rw [Bridge.interaction_eq_zero_of_notMem L (z - u) fun h => hz ?_, zero_mul]
    exact Finset.mem_image.2 ⟨z - u, h, sub_add_cancel z u⟩
  rw [← Summable.tsum_finsetSum fun u _ => hs u]
  refine tsum_congr fun v => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L B v), attachWeight,
    Finset.sum_mul]
  rfl

/-- The charge of the exposed earlier cluster, as a countable sum. -/
def charge (L : ℕ) (β γ : ℝ≥0) (R : ℕ) (A : Finset Pt) (x y : Pt) (ω : Config) : ℝ≥0∞ :=
  ∑' B : Finset Pt, (Auxiliary108.exitEvent A x B x).indicator (fun _ => hE L β γ R B y) ω

theorem charge_fin {L : ℕ} (β γ : ℝ≥0) (R : ℕ) {A : Finset Pt} {x : Pt} (y : Pt) (hx : x ∉ A)
    {ω : Config} {B : Finset Pt} (hB : clusterOff A ω x = (B : Set Pt)) :
    charge L β γ R A x y ω = hE L β γ R B y := by
  have hxB : x ∈ B := by
    have : x ∈ (B : Set Pt) := by
      rw [← hB, clusterOff_of_notMem hx]
      exact mem_cluster_self _ _
    exact this
  rw [charge, tsum_eq_single B, Set.indicator_of_mem (show ω ∈ Auxiliary108.exitEvent A x B x from
    ⟨hB, hxB⟩)]
  intro C hC
  refine Set.indicator_of_notMem (fun h : ω ∈ Auxiliary108.exitEvent A x C x => hC ?_) _
  exact Finset.coe_injective (h.1.symm.trans hB)

theorem charge_inf {L : ℕ} (β γ : ℝ≥0) (R : ℕ) {A : Finset Pt} {x : Pt} (y : Pt)
    {ω : Config} (hB : ¬ (clusterOff A ω x).Finite) : charge L β γ R A x y ω = 0 := by
  rw [charge, tsum_eq_zero_iff]
  intro C
  refine Set.indicator_of_notMem (fun h : ω ∈ Auxiliary108.exitEvent A x C x => hB ?_) _
  rw [h.1]
  exact C.finite_toSet

theorem charge_toReal {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hle : β ≤ γ) (R : ℕ) {A : Finset Pt}
    {x : Pt} (y : Pt) (hx : x ∉ A) (ω : Config) :
    exitCharge L β γ R y (clusterOff A ω x) = (charge L β γ R A x y ω).toReal := by
  by_cases h : (clusterOff A ω x).Finite
  · have hB : clusterOff A ω x = (h.toFinset : Set Pt) := h.coe_toFinset.symm
    rw [charge_fin β γ R y hx hB, ← exitCharge_eq hL hle, ← hB]
  · rw [charge_inf β γ R y h, exitCharge, finLift, dite_eq_right h, ENNReal.toReal_zero]

theorem measurable_charge (L : ℕ) (β γ : ℝ≥0) (R : ℕ) (A : Finset Pt) (x y : Pt) :
    Measurable (charge L β γ R A x y) :=
  Measurable.tsum fun B => measurable_const.indicator
    (Auxiliary108.measurable_exitEvent A x B x)

theorem lintegral_charge (L : ℕ) (β γ : ℝ≥0) (R : ℕ) (A : Finset Pt) (x y : Pt) :
    ∫⁻ ω, charge L β γ R A x y ω ∂percolationMeasure L β =
      ∑' B : Finset Pt, percolationMeasure L β (Auxiliary108.exitEvent A x B x) *
        hE L β γ R B y := by
  unfold charge
  rw [lintegral_tsum fun B => (measurable_const.indicator
    (Auxiliary108.measurable_exitEvent A x B x)).aemeasurable]
  exact tsum_congr fun B => by
    rw [lintegral_indicator_const (Auxiliary108.measurable_exitEvent A x B x), mul_comm]

theorem lintegral_charge_ne_top {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hs : Subcritical L β) (R : ℕ)
    (A : Finset Pt) (x y : Pt) (hx : x ∉ A) :
    ∫⁻ ω, charge L β γ R A x y ω ∂percolationMeasure L β ≠ ⊤ := by
  have hm : Measurable fun ω : Config => ((clusterOff A ω x).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (measurable_clusterOff A x)
  have hb (ω : Config) : charge L β γ R A x y ω ≤
      1 + ENNReal.ofReal (kappa L β γ) * ((clusterOff A ω x).encard : ℝ≥0∞) := by
    by_cases h : (clusterOff A ω x).Finite
    · have hB : clusterOff A ω x = (h.toFinset : Set Pt) := h.coe_toFinset.symm
      have hcard : (clusterOff A ω x).encard = h.toFinset.card := by
        rw [← Set.encard_coe_eq_coe_finsetCard, ← hB]
      rw [charge_fin β γ R y hx hB, hcard]
      simpa using hE_le hL β γ R h.toFinset y
    · rw [charge_inf β γ R y h]
      exact bot_le
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ hm]
  have h := offMoment_one_le_susceptibility L β A x hx
  simp only [offMoment, pow_one] at h
  have h' := ne_top_of_le_ne_top (susceptibility_lt_top hs).ne h
  refine ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top ENNReal.ofReal_ne_top h'⟩

/-- Source: `tp:boxexit`. -/
theorem boxExit_real {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hs : Subcritical L β) (hle : β ≤ γ)
    (A : Finset Pt) (R : ℕ) (x y : Pt) (hx : x ∉ A) :
    Integrable (fun ω => exitCharge L β γ R y (clusterOff A ω x)) (percolationMeasure L β) ∧
      boxTau L γ R A x y ≤
        ∫ ω, exitCharge L β γ R y (clusterOff A ω x) ∂percolationMeasure L β := by
  have hf := lintegral_charge_ne_top (γ := γ) hL hs R A x y hx
  have hm := (measurable_charge L β γ R A x y).aemeasurable (μ := percolationMeasure L β)
  simp_rw [charge_toReal hL hle R y hx]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hf, ?_⟩
  rw [integral_toReal hm (ae_lt_top' hm hf)]
  refine ENNReal.toReal_mono hf ?_
  rw [lintegral_charge]
  exact boxExitE hL hs hle A R x y hx

end Z6.TwoPoint.Exit
end
