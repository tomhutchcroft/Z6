module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux6
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux5
import Z6.Foundations.TwoPoint
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
import Z6.Evolution.DeficitPositivityAux

/-!
# The domain-loss term: box-to-lattice limit

The generic root machinery of `Aux5` is restated for an abstract pair functional of the seed
configuration and the seed, bounded by the root weight `|K_0|² + |K_0|` times `|K_0|`, and local
in the window. A bounded clock test times a contact family of growth `|U|` is such a functional.
The domain-loss contact family has this growth: the clusters off `U` are disjoint, so their merger
rates with `U` sum to at most `|U|`. Off the exit of the clusters met by the bonds out of `U`, the
window and the lattice see the same clusters, and the contact sums converge
(`contact_tendsto_ball`).
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

/-! ### Generic root terms of a pair functional -/

theorem rootFunAt_shift_gen (P P' : (Bond → Bool) → Finset Site → ℂ) (r : Site)
    (hP : ∀ η F, P' (shiftConfig r η) (F.image (· + r)) = P η F) (η : Bond → Bool) :
    rootFunAt r P' (shiftConfig r η) = rootFun P η := by
  have hK : cluster (shiftConfig r η) r = (· + r) '' cluster η 0 := by
    simpa using cluster_shiftConfig r η 0
  by_cases hfin : (cluster η 0).Finite
  · obtain ⟨F, hF⟩ : ∃ F : Finset Site, cluster η 0 = (F : Set Site) :=
      ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
    have hK' : cluster (shiftConfig r η) r = ((F.image (· + r) : Finset Site) : Set Site) := by
      rw [hK, hF, Finset.coe_image]
    rw [rootFun_coe _ hF]
    simp only [rootFunAt, hK', finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_natCast,
      Finset.card_image_of_injective _ (add_left_injective r), hP]
  · have hinf : ¬ (cluster (shiftConfig r η) r).Finite := by
      rw [hK]
      exact fun h => hfin (h.of_finite_image (add_left_injective r).injOn)
    simp [rootFunAt, rootFun, finLift, hfin, hinf]

section pairFun

variable {L : ℕ} {β₂ : ℝ≥0} {K : ℝ}

theorem pf_integrable_box (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (P : (Bond → Bool) → Finset Site → ℂ)
    (hP : ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) → ‖P η F‖ ≤ K * (F.card ^ 2 + F.card) * F.card)
    (D : Finset Site) :
    Integrable (fun ω => rootFun P (Auxiliary818.window D ω)) (percolationMeasure L β) := by
  refine ⟨(measurable_window_comp D _).aestronglyMeasurable, ?_⟩
  show ∫⁻ ω, ‖rootFun P (Auxiliary818.window D ω)‖ₑ ∂percolationMeasure L β < ⊤
  exact lt_of_le_of_lt (lintegral_mono fun ω => (enorm_rootFun_le P hP _).trans
    (mul_le_mul_right (rootWeight_mono (Auxiliary818.window_le D ω)) _))
    (lintegral_bound_lt_top hβ₂ hβ _)

theorem pf_norm_integral_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hK0 : 0 ≤ K)
    {β : ℝ≥0} (hβ : β ≤ β₂) (G : (Bond → Bool) → ℂ)
    (hG : ∀ ω, ‖G ω‖ₑ ≤ ENNReal.ofReal K * rootWeight ω) :
    ‖∫ ω, G ω ∂percolationMeasure L β‖ ≤ K * (rootWeightBound L β₂).toReal := by
  have h := norm_le_toReal_of_enorm_le (z := ∫ ω, G ω ∂percolationMeasure L β)
    (B := ENNReal.ofReal K * rootWeightBound L β₂)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rootWeightBound_ne_top hβ₂))
    ((eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hG).trans (by
      rw [lintegral_const_mul _ measurable_rootWeight]
      exact mul_le_mul_right (lintegral_rootWeight_le L hβ) _)))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at h

variable (Pb : ℝ≥0 → Finset Site → (Bond → Bool) → Finset Site → ℂ)
  (Pl : ℝ≥0 → (Bond → Bool) → Finset Site → ℂ)

theorem pf_tendsto
    (hloc : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) → F ⊆ B → F ⊆ D →
        ‖Pb β D (Auxiliary818.window D η) F - Pl β η F‖ ≤ ε * (F.card ^ 2 + F.card) * F.card)
    {β : ℝ≥0} (hβ : β ≤ β₂) (ω : Bond → Bool) (hfin : (cluster ω 0).Finite) :
    Tendsto (fun D : Finset Site => rootFun (Pb β D) (Auxiliary818.window D ω)) atTop
      (𝓝 (rootFun (Pl β) ω)) := by
  obtain ⟨F, hK⟩ : ∃ F : Finset Site, cluster ω 0 = (F : Set Site) :=
    ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set X : ℝ := (F.card : ℝ) ^ 2 + F.card
  have hX : 0 ≤ X := by positivity
  have hδ : 0 < ε / (2 * (X + 1)) := by positivity
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp ((hloc F _ hδ).and (eventually_ge_atTop F))
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨hc, hFD⟩ := hD₀ D hD
  have hsub : cluster ω 0 ⊆ (D : Set Site) := hK ▸ (by exact_mod_cast hFD)
  have hW : cluster (Auxiliary818.window D ω) 0 = (F : Set Site) := by
    rw [Auxiliary818.cluster_window_eq D ω 0 hsub, hK]
  rw [dist_eq_norm]
  have h := norm_rootFun_sub_le (Pb β D) (Pl β) hW hK (hc β hβ ω F hK le_rfl hFD)
  have h2 := mul_div_two_mul_succ_le hX hε
  calc _ ≤ _ := h
    _ = X * (ε / (2 * (X + 1))) := by ring
    _ < ε := by linarith

theorem pf_integrable_lat (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hPl : ∀ β ≤ β₂, ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) →
      ‖Pl β η F‖ ≤ K * (F.card ^ 2 + F.card) * F.card)
    (hloc : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) → F ⊆ B → F ⊆ D →
        ‖Pb β D (Auxiliary818.window D η) F - Pl β η F‖ ≤ ε * (F.card ^ 2 + F.card) * F.card)
    {β : ℝ≥0} (hβ : β ≤ β₂) :
    Integrable (fun ω => rootFun (Pl β) ω) (percolationMeasure L β) := by
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  have hm : AEStronglyMeasurable (fun ω => rootFun (Pl β) ω) (percolationMeasure L β) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n ω => rootFun (Pb β (Auxiliary818.boxSites n)) (Auxiliary818.window (Auxiliary818.boxSites n) ω))
      (fun n => (measurable_window_comp _ _).aestronglyMeasurable) ?_
    filter_upwards [ae_encard_cluster_ne_top hβc] with ω hω
    have hfin : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro h
      exact hω (by rw [h]; rfl)
    exact (pf_tendsto Pb Pl hloc hβ ω hfin).comp tendsto_boxSites
  refine ⟨hm, ?_⟩
  show ∫⁻ ω, ‖rootFun (Pl β) ω‖ₑ ∂percolationMeasure L β < ⊤
  exact lt_of_le_of_lt (lintegral_mono fun ω => enorm_rootFun_le _ (hPl β hβ) ω)
    (lintegral_bound_lt_top hβ₂ hβ _)

/-- **The generic root term converges**, uniformly on `[0, β₂]`, along finite windows. -/
theorem pf_root_tendsto (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hK0 : 0 ≤ K)
    (hPb : ∀ β ≤ β₂, ∀ (D : Finset Site) (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) →
      ‖Pb β D η F‖ ≤ K * (F.card ^ 2 + F.card) * F.card)
    (hPl : ∀ β ≤ β₂, ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) →
      ‖Pl β η F‖ ≤ K * (F.card ^ 2 + F.card) * F.card)
    (hloc : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) → F ⊆ B → F ⊆ D →
        ‖Pb β D (Auxiliary818.window D η) F - Pl β η F‖ ≤ ε * (F.card ^ 2 + F.card) * F.card)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ‖∫ ω, rootFun (Pb β D) (Auxiliary818.window D ω) ∂percolationMeasure L β -
        ∫ ω, rootFun (Pl β) ω ∂percolationMeasure L β‖ ≤ ε := by
  set W := (rootWeightBound L β₂).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hδ : 0 < ε / (2 * (W + 1)) := by positivity
  have hη : 0 < ε / (2 * (4 * K + 1)) := by positivity
  obtain ⟨R₁, hR₁⟩ := uniform_exit hβ₂ 1 (ε := ENNReal.ofReal (ε / (2 * (4 * K + 1))))
    (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨R₂, hR₂⟩ := uniform_exit hβ₂ 2 (ε := ENNReal.ofReal (ε / (2 * (4 * K + 1))))
    (ENNReal.ofReal_pos.mpr hη)
  set R := max R₁ R₂
  filter_upwards [hloc (supBall 0 R) _ hδ, eventually_ge_atTop (supBall 0 R)]
    with D hc hD β hβ
  rw [← integral_sub (pf_integrable_box hβ₂ hβ (Pb β D) (hPb β hβ D) D)
    (pf_integrable_lat Pb Pl hβ₂ hPl hloc hβ)]
  refine (norm_le_toReal_of_enorm_le ENNReal.ofReal_ne_top ?_).trans
    (ENNReal.toReal_ofReal hε.le).le
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hpt (ω : Bond → Bool) :
      ‖rootFun (Pb β D) (Auxiliary818.window D ω) - rootFun (Pl β) ω‖ₑ ≤
        ENNReal.ofReal (ε / (2 * (W + 1))) * rootWeight ω +
          (exitSet 0 R).indicator (fun ω => ENNReal.ofReal (2 * K) * rootWeight ω) ω := by
    by_cases hex : ω ∈ exitSet 0 R
    · rw [Set.indicator_of_mem hex]
      refine le_add_left ?_
      calc _ ≤ _ := eNorm_sub_le
        _ ≤ ENNReal.ofReal K * rootWeight ω + ENNReal.ofReal K * rootWeight ω :=
          add_le_add ((enorm_rootFun_le _ (hPb β hβ D) _).trans
            (mul_le_mul_right (rootWeight_mono (Auxiliary818.window_le D ω)) _))
            (enorm_rootFun_le _ (hPl β hβ) ω)
        _ = ENNReal.ofReal (2 * K) * rootWeight ω := by
          rw [two_mul, ENNReal.ofReal_add hK0 hK0, add_mul]
    · rw [Set.indicator_of_notMem hex, add_zero]
      have hsub : cluster ω 0 ⊆ (supBall 0 R : Set Site) := cluster_subset_supBall hex
      have hfin : (cluster ω 0).Finite := (supBall 0 R).finite_toSet.subset hsub
      obtain ⟨F, hK⟩ : ∃ F : Finset Site, cluster ω 0 = (F : Set Site) :=
        ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
      have hFB : F ⊆ supBall 0 R := by
        rw [← Finset.coe_subset, ← hK]
        exact hsub
      have hsubD : cluster ω 0 ⊆ (D : Set Site) := hK ▸ (by exact_mod_cast hFB.trans hD)
      have hWc : cluster (Auxiliary818.window D ω) 0 = (F : Set Site) := by
        rw [Auxiliary818.cluster_window_eq D ω 0 hsubD, hK]
      have h := norm_rootFun_sub_le (Pb β D) (Pl β) hWc hK
        (hc β hβ ω F hK hFB (hFB.trans hD))
      rw [← ofReal_norm, rootWeight_coe hK, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_rootWeight.const_mul _),
    lintegral_const_mul _ measurable_rootWeight,
    lintegral_indicator (measurableSet_exitSet 0 R),
    lintegral_const_mul _ measurable_rootWeight]
  have h1 : ∫⁻ ω, rootWeight ω ∂percolationMeasure L β ≤ ENNReal.ofReal W := by
    rw [hW, ENNReal.ofReal_toReal (rootWeightBound_ne_top hβ₂)]
    exact lintegral_rootWeight_le L hβ
  have h2 : ∫⁻ ω in exitSet 0 R, rootWeight ω ∂percolationMeasure L β ≤
      ENNReal.ofReal (2 * (ε / (2 * (4 * K + 1)))) := by
    rw [show (fun ω => rootWeight ω) = fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2 +
      ((cluster ω 0).encard : ℝ≥0∞) from rfl,
      lintegral_add_left ((measurable_encard_cluster 0).pow_const 2), two_mul,
      ENNReal.ofReal_add hη.le hη.le]
    refine add_le_add (hR₂ R (le_max_right _ _) β hβ 0) ?_
    simpa only [pow_one] using hR₁ R (le_max_left _ _) β hβ 0
  calc _ ≤ ENNReal.ofReal (ε / (2 * (W + 1))) * ENNReal.ofReal W +
        ENNReal.ofReal (2 * K) * ENNReal.ofReal (2 * (ε / (2 * (4 * K + 1)))) :=
        add_le_add (by gcongr) (by gcongr)
    _ = ENNReal.ofReal (W * (ε / (2 * (W + 1))) + 4 * K * (ε / (2 * (4 * K + 1)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        have h3 := mul_div_two_mul_succ_le hW0 hε
        have h4 := mul_div_two_mul_succ_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK0) hε
        linarith

theorem pf_average_tendsto (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hK0 : 0 ≤ K)
    (hPb : ∀ β ≤ β₂, ∀ (D : Finset Site) (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) →
      ‖Pb β D η F‖ ≤ K * (F.card ^ 2 + F.card) * F.card)
    (hPl : ∀ β ≤ β₂, ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) →
      ‖Pl β η F‖ ≤ K * (F.card ^ 2 + F.card) * F.card)
    (hloc : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) → F ⊆ B → F ⊆ D →
        ‖Pb β D (Auxiliary818.window D η) F - Pl β η F‖ ≤ ε * (F.card ^ 2 + F.card) * F.card)
    (hshift : ∀ β D (r : Site) η F,
      Pb β (D.image (· + r)) (shiftConfig r η) (F.image (· + r)) = Pb β D η F) :
    TendstoUniformlyOn (fun n (β : ℝ≥0) => ((boxSet n).card : ℂ)⁻¹ * ∑ r ∈ boxSet n,
        ∫ ω, rootFunAt r (Pb β (boxSet n)) (Auxiliary818.window (boxSet n) ω) ∂percolationMeasure L β)
      (fun β => ∫ ω, rootFun (Pl β) ω ∂percolationMeasure L β) atTop (Set.Iic β₂) := by
  have hsh (β : ℝ≥0) (D : Finset Site) (r : Site) :
      ∫ ω, rootFunAt r (Pb β (D.image (· + r))) (Auxiliary818.window (D.image (· + r)) ω)
        ∂percolationMeasure L β =
        ∫ ω, rootFun (Pb β D) (Auxiliary818.window D ω) ∂percolationMeasure L β := by
    rw [← (measurePreserving_shiftConfig L β r).integral_comp' (fun ω =>
      rootFunAt r (Pb β (D.image (· + r))) (Auxiliary818.window (D.image (· + r)) ω))]
    simp only [window_shift]
    exact integral_congr_ae (ae_of_all _ fun ω =>
      rootFunAt_shift_gen (Pb β D) (Pb β (D.image (· + r))) r
        (fun η F => hshift β D r η F) _)
  have hbox (n : ℕ) (β : ℝ≥0) (r : Site) :
      ∫ ω, rootFunAt r (Pb β (boxSet n)) (Auxiliary818.window (boxSet n) ω) ∂percolationMeasure L β =
        ∫ ω, rootFun (Pb β ((boxSet n).image (· - r)))
          (Auxiliary818.window ((boxSet n).image (· - r)) ω) ∂percolationMeasure L β := by
    have hS : boxSet n = ((boxSet n).image (· - r)).image (· + r) := by
      have hid : ((· + r) ∘ (· - r) : Site → Site) = id := funext fun x => sub_add_cancel x r
      rw [Finset.image_image, hid, Finset.image_id]
    conv_lhs => rw [hS]
    exact hsh β _ r
  set W := (rootWeightBound L β₂).toReal
  have hM : ∀ t ∈ Set.Iic β₂, ∀ D,
      ‖∫ ω, rootFun (Pb t D) (Auxiliary818.window D ω) ∂percolationMeasure L t -
        ∫ ω, rootFun (Pl t) ω ∂percolationMeasure L t‖ ≤ 2 * (K * W) := by
    intro t ht D
    refine (norm_sub_le _ _).trans ?_
    have h1 := pf_norm_integral_le hβ₂ hK0 ht _ fun ω => (enorm_rootFun_le _ (hPb t ht D) _).trans
      (mul_le_mul_right (rootWeight_mono (Auxiliary818.window_le D ω)) _)
    have h2 := pf_norm_integral_le hβ₂ hK0 ht _ fun ω => enorm_rootFun_le _ (hPl t ht) ω
    linarith
  have hfD : TendstoUniformlyOn
      (fun D t => ∫ ω, rootFun (Pb t D) (Auxiliary818.window D ω) ∂percolationMeasure L t)
      (fun t => ∫ ω, rootFun (Pl t) ω ∂percolationMeasure L t) atTop (Set.Iic β₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [pf_root_tendsto Pb Pl hβ₂ hK0 hPb hPl hloc (half_pos hε)] with D hD t ht
    rw [dist_eq_norm, norm_sub_rev]
    exact (hD t ht).trans_lt (half_lt_self hε)
  have h := uniform_box_average
    (fun t D => ∫ ω, rootFun (Pb t D) (Auxiliary818.window D ω) ∂percolationMeasure L t)
    (fun t => ∫ ω, rootFun (Pl t) ω ∂percolationMeasure L t) _ hM hfD
  refine h.congr (Eventually.of_forall fun n t _ => ?_)
  simp only [hbox]
  rfl

end pairFun

/-! ### A bounded test against a contact family of linear growth -/

theorem norm_gPair_le_lin {ψ : ℕ → ℂ} {Bψ K : ℝ} (hψ : ∀ N, ‖ψ N‖ ≤ Bψ) (hK0 : 0 ≤ K)
    {C : Finset Site → Site → Site → ℂ} (hC : ∀ U b c, ‖C U b c‖ ≤ K * U.card)
    (η : Bond → Bool) (F : Finset Site) :
    ‖gPair C ψ η F‖ ≤ (Bψ * K) * (F.card ^ 2 + F.card) * F.card := by
  have hBψ : 0 ≤ Bψ := (norm_nonneg _).trans (hψ 0)
  have h := norm_sum_sum_le F (fun b c => ψ (pivotalDist η b c) * C F b c)
    (C := Bψ * (K * F.card)) fun b _ c _ => by
      rw [norm_mul]
      exact mul_le_mul (hψ _) (hC F b c) (norm_nonneg _) hBψ
  refine h.trans ?_
  have hn : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have : Bψ * (K * F.card) * F.card ^ 2 = (Bψ * K) * (F.card ^ 2) * F.card := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg hBψ hK0)) hn

/-- Locality of a bounded test against a converging contact family. -/
theorem gPair_loc {β₂ : ℝ≥0} {ψ : ℕ → ℂ} {Bψ : ℝ} (hψ : ∀ N, ‖ψ N‖ ≤ Bψ)
    (bC : ℝ≥0 → Finset Site → Finset Site → Site → Site → ℂ)
    (lC : ℝ≥0 → Finset Site → Site → Site → ℂ)
    (hconv : ∀ (B : Finset Site) (ε : ℝ), 0 < ε → ∀ᶠ D : Finset Site in atTop,
      ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂, ‖bC β D U b c - lC β U b c‖ ≤ ε)
    (B : Finset Site) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) → F ⊆ B → F ⊆ D →
        ‖gPair (bC β D) ψ (Auxiliary818.window D η) F - gPair (lC β) ψ η F‖ ≤
          ε * (F.card ^ 2 + F.card) * F.card := by
  have hBψ : 0 ≤ Bψ := (norm_nonneg _).trans (hψ 0)
  have hδ : 0 < ε / (Bψ + 1) := by positivity
  filter_upwards [hconv B _ hδ] with D hD β hβ η F hK hFB hFD
  have hsub : cluster η 0 ⊆ (D : Set Site) := hK ▸ (by exact_mod_cast hFD)
  have h := norm_sum_sum_le F (fun b c => ψ (pivotalDist η b c) * (bC β D F b c - lC β F b c))
    (C := Bψ * (ε / (Bψ + 1))) fun b hb c hc => by
      rw [norm_mul]
      exact mul_le_mul (hψ _) (hD F hFB b (hFB hb) c (hFB hc) β hβ) (norm_nonneg _) hBψ
  have heq : gPair (bC β D) ψ (Auxiliary818.window D η) F - gPair (lC β) ψ η F =
      ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist η b c) * (bC β D F b c - lC β F b c) := by
    simp only [gPair, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => ?_
    have hb' : cluster η b ⊆ (D : Set Site) := by
      rw [cluster_eq_of_mem (hK ▸ (by exact_mod_cast hb : b ∈ (F : Set Site)))]
      exact hsub
    rw [pivotalDist_window_eq' D η b c hb', ← mul_sub]
  rw [heq]
  refine h.trans ?_
  have hn : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have h1 : Bψ * (ε / (Bψ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc Bψ * (ε / (Bψ + 1)) * F.card ^ 2 ≤ ε * F.card ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ε * (F.card ^ 2 + F.card) * F.card := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rcases Nat.eq_zero_or_pos F.card with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ F.card := by exact_mod_cast h0
          nlinarith

/-! ### Disjoint clusters: merger rates with `U` sum to at most `|U|` -/

theorem ofReal_interaction_tsum_le (L : ℕ) (a : Site) :
    ∑' z : Site, ENNReal.ofReal (interaction L (z - a)) ≤ 1 := by
  have hs : Summable fun z : Site => interaction L (z - a) :=
    (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => Bridge.interaction_nonneg L _) hs]
  refine ENNReal.ofReal_le_one.mpr ?_
  have h := (Equiv.subRight a).tsum_eq (fun z => interaction L z)
  simp only [Equiv.subRight_apply] at h
  rw [h]
  exact Auxiliary336.tsum_interaction_le_one' L

/-- Merger rates of `U` with a family of pairwise disjoint sets sum to at most `|U|`. -/
theorem tsum_mergeRate_disjoint_le (L : ℕ) (U : Finset Site) {ι : Type*} (c : ι → Set Site)
    (hc : ∀ i j z, z ∈ c i → z ∈ c j → i = j) :
    ∑' i, mergeRate L (U : Set Site) (c i) ≤ U.card := by
  classical
  have h1 (a : Site) : ∑' i, ∑' z : c i, ENNReal.ofReal (interaction L ((z : Site) - a)) ≤ 1 := by
    calc _ = ∑' i, ∑' z : Site,
          (c i).indicator (fun z => ENNReal.ofReal (interaction L (z - a))) z :=
          tsum_congr fun i => tsum_subtype (c i) (fun z => ENNReal.ofReal (interaction L (z - a)))
      _ = ∑' z : Site, ∑' i,
          (c i).indicator (fun z => ENNReal.ofReal (interaction L (z - a))) z := tsum_comm
      _ ≤ ∑' z : Site, ENNReal.ofReal (interaction L (z - a)) := by
          refine tsum_le_tsum fun z => ?_
          by_cases h : ∃ i, z ∈ c i
          · obtain ⟨i₀, hi₀⟩ := h
            rw [tsum_eq_single i₀ fun j hj => Set.indicator_of_notMem
              (fun hz => hj (hc j i₀ z hz hi₀)) _]
            exact Set.indicator_le_self _ _ z
          · push Not at h
            simp [Set.indicator_of_notMem (h _)]
      _ ≤ 1 := ofReal_interaction_tsum_le L a
  calc ∑' i, mergeRate L (U : Set Site) (c i)
      = ∑' a : (U : Set Site), ∑' i, ∑' z : c i,
          ENNReal.ofReal (interaction L ((z : Site) - a)) := by
        simp only [mergeRate]
        exact tsum_comm
    _ ≤ ∑' _a : (U : Set Site), (1 : ℝ≥0∞) := tsum_le_tsum fun a => h1 a
    _ = U.card := by simp

theorem clustersOff_eq_of_mem {U : Finset Site} {η : Bond → Bool} {C C' : Set Site}
    (hC : C ∈ clustersOff U η) (hC' : C' ∈ clustersOff U η) {z : Site} (hz : z ∈ C)
    (hz' : z ∈ C') : C = C' := by
  obtain ⟨x, -, rfl⟩ := hC
  obtain ⟨x', -, rfl⟩ := hC'
  rw [← cluster_eq_of_mem hz, ← cluster_eq_of_mem hz']

theorem tsum_mergeRate_clustersOff_le (L : ℕ) (U : Finset Site) (η : Bond → Bool) :
    ∑' C : clustersOff U η, mergeRate L (U : Set Site) C ≤ U.card :=
  tsum_mergeRate_disjoint_le L U (fun C : clustersOff U η => (C : Set Site))
    fun i j _ hi hj => Subtype.ext (clustersOff_eq_of_mem i.2 j.2 hi hj)

open Classical in
/-- A finite set as a cluster off `U`, or the empty set. -/
noncomputable def offSet (U : Finset Site) (η : Bond → Bool) (C : Finset Site) : Set Site :=
  if (C : Set Site) ∈ clustersOff U η then (C : Set Site) else ∅

open Classical in
theorem mergeRate_offSet (L : ℕ) (U : Finset Site) (η : Bond → Bool) (C : Finset Site) :
    mergeRate L (U : Set Site) (offSet U η C) =
      if (C : Set Site) ∈ clustersOff U η then mergeRate L (U : Set Site) C else 0 := by
  unfold offSet
  split_ifs <;> simp [mergeRate]

theorem tsum_mergeRate_offSet_le (L : ℕ) (U : Finset Site) (η : Bond → Bool) :
    ∑' C : Finset Site, mergeRate L (U : Set Site) (offSet U η C) ≤ U.card := by
  classical
  refine tsum_mergeRate_disjoint_le L U _ fun i j z hi hj => ?_
  unfold offSet at hi hj
  split_ifs at hi hj with h1 h2
  · exact Finset.coe_injective (clustersOff_eq_of_mem h1 h2 hi hj)
  all_goals first
    | exact absurd hi (Set.notMem_empty z)
    | exact absurd hj (Set.notMem_empty z)

theorem sum_toReal_mergeRate_le (L : ℕ) (U : Finset Site) (η : Bond → Bool)
    (S : Finset (Finset Site)) (hS : ∀ C ∈ S, (C : Set Site) ∈ clustersOff U η) :
    ∑ C ∈ S, (mergeRate L (U : Set Site) (C : Set Site)).toReal ≤ U.card := by
  classical
  have h : ∑ C ∈ S, mergeRate L (U : Set Site) (C : Set Site) ≤ U.card := by
    calc ∑ C ∈ S, mergeRate L (U : Set Site) (C : Set Site)
        = ∑ C ∈ S, mergeRate L (U : Set Site) (offSet U η C) :=
          Finset.sum_congr rfl fun C hC => by rw [mergeRate_offSet, ite_eq_left (hS C hC)]
      _ ≤ ∑' C, mergeRate L (U : Set Site) (offSet U η C) := sum_le_tsum S
      _ ≤ U.card := tsum_mergeRate_offSet_le L U η
  rw [← ENNReal.toReal_sum fun C _ => mergeRate_ne_top L _ _]
  have := (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr fun C _ => mergeRate_ne_top L _ _)
    (ENNReal.natCast_ne_top _)).mpr h
  simpa using this

theorem tsum_enorm_ite_le (L : ℕ) (U : Finset Site) (η : Bond → Bool) (P : Finset Site → Prop)
    {dP : DecidablePred P}
    (hP : ∀ C, P C → (C : Set Site) ∈ clustersOff U η) (x : Finset Site → ℂ) {M : ℝ}
    (hx : ∀ C, P C → ‖x C‖ ≤ M) :
    ∑' C : Finset Site,
      ‖if P C then ((mergeRate L (U : Set Site) (C : Set Site)).toReal : ℂ) * x C else 0‖ₑ ≤
      ENNReal.ofReal M * U.card := by
  calc _ ≤ ∑' C : Finset Site, ENNReal.ofReal M * mergeRate L (U : Set Site) (offSet U η C) :=
        tsum_le_tsum fun C => ?_
    _ = ENNReal.ofReal M * ∑' C, mergeRate L (U : Set Site) (offSet U η C) := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr; exact tsum_mergeRate_offSet_le L U η
  by_cases h : P C
  · rw [ite_eq_left h, mergeRate_offSet, ite_eq_left (hP C h), eNorm_mul, mul_comm]
    refine mul_le_mul' ?_ ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hx C h)
    · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
  · rw [ite_eq_right h]
    simp

/-! ### The domain-loss contact families -/

open Classical in
/-- The free-box domain-loss integrand at a window configuration. -/
noncomputable def dBoxSum (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (b c : Site)
    (η : Bond → Bool) : ℂ :=
  ∑ C ∈ D.powerset.filter (fun C : Finset Site => (C : Set Site) ∈ clustersOff U η),
    ((mergeRate L (U : Set Site) (C : Set Site)).toReal : ℂ) *
      (boxContact L β D U f b c - boxContact L β D (U ∪ C) f b c)

/-- The free-box domain-loss contact family. -/
noncomputable def dBoxC (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (b c : Site) :
    ℂ :=
  ∫ ω, dBoxSum L β f D U b c (Auxiliary818.window D ω) ∂percolationMeasure L β

/-- The lattice domain-loss integrand. -/
noncomputable def dLatSum (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (U : Finset Site) (b c : Site)
    (η : Bond → Bool) : ℂ :=
  ∑' C : clustersOff U η, ((mergeRate L (U : Set Site) C).toReal : ℂ) *
    finLift (fun A => latContact L β U f b c - latContact L β (U ∪ A) f b c) C

/-- The lattice domain-loss contact family. -/
noncomputable def dLatC (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (U : Finset Site) (b c : Site) : ℂ :=
  ∫ ω, dLatSum L β f U b c ω ∂percolationMeasure L β

theorem boxDomainLoss_eq (L : ℕ) (φ : ℕ → ℂ) (n : ℕ) (f : Site → ℂ) (β : ℝ≥0) :
    boxDomainLoss L φ n f β = ((boxSet n).card : ℂ)⁻¹ * ∑ r ∈ boxSet n,
      ∫ ω, rootFunAt r (gPair (dBoxC L β f (boxSet n)) φ) (Auxiliary818.window (boxSet n) ω)
        ∂percolationMeasure L β := by
  rfl

theorem labelledDomainLoss_eq (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (φ : ℕ → ℂ) :
    labelledDomainLoss L β f φ =
      ∫ ω, rootFun (gPair (dLatC L β f) φ) ω ∂percolationMeasure L β := by
  rfl

section dterm

variable {L : ℕ} {β₂ : ℝ≥0} {f : Site → ℂ}

theorem norm_dBoxSum_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (D U : Finset Site) (b c : Site) (η : Bond → Bool) :
    ‖dBoxSum L β f D U b c η‖ ≤ 2 * (labelBound L β₂).toReal * U.card := by
  classical
  set K₀ := (labelBound L β₂).toReal
  have hK₀ : 0 ≤ K₀ := ENNReal.toReal_nonneg
  have hx (C : Finset Site) :
      ‖boxContact L β D U f b c - boxContact L β D (U ∪ C) f b c‖ ≤ 2 * K₀ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_boxContact_le hβ₂ hβ D U hf b c
    have := norm_boxContact_le hβ₂ hβ D (U ∪ C) hf b c
    linarith
  unfold dBoxSum
  calc _ ≤ ∑ C ∈ D.powerset.filter (fun C : Finset Site => (C : Set Site) ∈ clustersOff U η),
        (mergeRate L (U : Set Site) (C : Set Site)).toReal * (2 * K₀) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hx C) ENNReal.toReal_nonneg
    _ = 2 * K₀ * ∑ C ∈ D.powerset.filter (fun C : Finset Site =>
          (C : Set Site) ∈ clustersOff U η), (mergeRate L (U : Set Site) (C : Set Site)).toReal := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ 2 * K₀ * U.card := mul_le_mul_of_nonneg_left (sum_toReal_mergeRate_le L U η _
          fun C hC => (Finset.mem_filter.mp hC).2) (by positivity)

theorem norm_dLatSum_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site) (b c : Site) (η : Bond → Bool) :
    ‖dLatSum L β f U b c η‖ ≤ 2 * (labelBound L β₂).toReal * U.card := by
  set K₀ := (labelBound L β₂).toReal
  have hK₀ : 0 ≤ K₀ := ENNReal.toReal_nonneg
  have hx (A : Finset Site) :
      ‖latContact L β U f b c - latContact L β (U ∪ A) f b c‖ ≤ 2 * K₀ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_latContact_le hβ₂ hβ U hf b c
    have := norm_latContact_le hβ₂ hβ (U ∪ A) hf b c
    linarith
  have hterm (C : clustersOff U η) :
      ‖((mergeRate L (U : Set Site) C).toReal : ℂ) *
        finLift (fun A => latContact L β U f b c - latContact L β (U ∪ A) f b c) C‖ₑ ≤
        ENNReal.ofReal (2 * K₀) * mergeRate L (U : Set Site) C := by
    rw [eNorm_mul, mul_comm]
    refine mul_le_mul' ?_ ?_
    · by_cases hfin : (C : Set Site).Finite
      · simp only [finLift, hfin, dite_true]
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hx _)
      · simp [finLift, hfin]
    · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
  have h : ‖dLatSum L β f U b c η‖ₑ ≤ ENNReal.ofReal (2 * K₀) * U.card := by
    unfold dLatSum
    refine eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum hterm).trans ?_)
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact tsum_mergeRate_clustersOff_le L U η
  refine (norm_le_toReal_of_enorm_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.natCast_ne_top _)) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]

theorem integrable_dBoxSum (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (D U : Finset Site) (b c : Site) :
    Integrable (fun ω => dBoxSum L β f D U b c (Auxiliary818.window D ω)) (percolationMeasure L β) :=
  Integrable.of_bound (measurable_window_comp D _).aestronglyMeasurable _
    (ae_of_all _ fun _ => norm_dBoxSum_le hβ₂ hβ hf D U b c _)

theorem integrable_dLatSum (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site) (b c : Site) :
    Integrable (fun ω => dLatSum L β f U b c ω) (percolationMeasure L β) := by
  refine Integrable.of_bound ?_ _ (ae_of_all _ fun ω => norm_dLatSum_le hβ₂ hβ hf U b c ω)
  unfold dLatSum
  exact (Auxiliary45.measurable_tsum_clustersOff_complex U (fun B => ((mergeRate L (U : Set Site) B).toReal : ℂ) *
    finLift (fun A => latContact L β U f b c - latContact L β (U ∪ A) f b c) B)
    fun B hB => by simp [finLift, hB]).aestronglyMeasurable

theorem norm_dBoxC_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (D U : Finset Site) (b c : Site) :
    ‖dBoxC L β f D U b c‖ ≤ 2 * (labelBound L β₂).toReal * U.card :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω =>
    norm_dBoxSum_le hβ₂ hβ hf D U b c _)).trans (by simp)

theorem norm_dLatC_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site) (b c : Site) :
    ‖dLatC L β f U b c‖ ≤ 2 * (labelBound L β₂).toReal * U.card :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω =>
    norm_dLatSum_le hβ₂ hβ hf U b c ω)).trans (by simp)

end dterm

/-! ### Translation invariance of the box domain-loss family -/

theorem integral_window_shift (L : ℕ) (β : ℝ≥0) (D : Finset Site) (r : Site)
    (Φ : (Bond → Bool) → ℂ) :
    ∫ ω, Φ (Auxiliary818.window (D.image (· + r)) ω) ∂percolationMeasure L β =
      ∫ ω, Φ (shiftConfig r (Auxiliary818.window D ω)) ∂percolationMeasure L β := by
  rw [← (measurePreserving_shiftConfig L β r).integral_comp'
    (fun ω => Φ (Auxiliary818.window (D.image (· + r)) ω))]
  simp only [window_shift]

theorem dBoxSum_shift (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (r b c : Site)
    (η : Bond → Bool) :
    dBoxSum L β f (D.image (· + r)) (U.image (· + r)) (b + r) (c + r) (shiftConfig r η) =
      dBoxSum L β f D U b c η := by
  classical
  have hinj : Function.Injective (fun A : Finset Site => A.image (· + r)) :=
    Finset.image_injective (add_left_injective r)
  unfold dBoxSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.powerset_image,
    Finset.sum_image fun A _ B _ h => hinj h]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hW : mergeRate L ((U.image (· + r) : Finset Site) : Set Site)
      ((C.image (· + r) : Finset Site) : Set Site) =
        mergeRate L (U : Set Site) (C : Set Site) := by
    rw [Finset.coe_image, Finset.coe_image, Auxiliary45.mergeRate_shift]
  simp only [Auxiliary2976.AlternatingCycleLocalPathTestBound.mem_clustersOff_shift, hW,
    ← Finset.image_union, boxContact_shift]

theorem dBoxC_shift (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (r b c : Site) :
    dBoxC L β f (D.image (· + r)) (U.image (· + r)) (b + r) (c + r) = dBoxC L β f D U b c := by
  unfold dBoxC
  rw [integral_window_shift L β D r
    (dBoxSum L β f (D.image (· + r)) (U.image (· + r)) (b + r) (c + r))]
  simp only [dBoxSum_shift]

/-- Two cluster sums against the merger rates with `U` that agree on the clusters met by `U`
differ by at most the merger mass `|U|` times the termwise gap. -/
theorem norm_tsum_ite_sub_le (L : ℕ) (U : Finset Site) (η₁ η₂ : Bond → Bool)
    (P Q : Finset Site → Prop) {dP : DecidablePred P} {dQ : DecidablePred Q}
    (hP : ∀ C, P C → (C : Set Site) ∈ clustersOff U η₁)
    (hQ : ∀ C, Q C → (C : Set Site) ∈ clustersOff U η₂)
    (hPQ : ∀ C : Finset Site, mergeRate L (U : Set Site) (C : Set Site) ≠ 0 → (P C ↔ Q C))
    (x y : Finset Site → ℂ) {M M' : ℝ} (hM : 0 ≤ M) (hx : ∀ C, ‖x C‖ ≤ M')
    (hy : ∀ C, ‖y C‖ ≤ M')
    (hxy : ∀ C, Q C → mergeRate L (U : Set Site) (C : Set Site) ≠ 0 → ‖x C - y C‖ ≤ M) :
    ‖(∑' C : Finset Site,
        if P C then ((mergeRate L (U : Set Site) (C : Set Site)).toReal : ℂ) * x C else 0) -
      ∑' C : Finset Site,
        if Q C then ((mergeRate L (U : Set Site) (C : Set Site)).toReal : ℂ) * y C else 0‖ ≤
      M * U.card := by
  have hsx := summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
    (tsum_enorm_ite_le L U η₁ P (dP := dP) hP x (fun C _ => hx C)))
  have hsy := summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
    (tsum_enorm_ite_le L U η₂ Q (dP := dQ) hQ y (fun C _ => hy C)))
  rw [← hsx.tsum_sub hsy]
  have hterm (C : Finset Site) :
      ‖(if P C then ((mergeRate L (U : Set Site) (C : Set Site)).toReal : ℂ) * x C else 0) -
        (if Q C then ((mergeRate L (U : Set Site) (C : Set Site)).toReal : ℂ) * y C else 0)‖ₑ ≤
        ENNReal.ofReal M * mergeRate L (U : Set Site) (offSet U η₂ C) := by
    by_cases hm : mergeRate L (U : Set Site) (C : Set Site) = 0
    · simp [hm]
    · by_cases hq : Q C
      · rw [ite_eq_left ((hPQ C hm).mpr hq), ite_eq_left hq, ← mul_sub, eNorm_mul,
          mergeRate_offSet, ite_eq_left (hQ C hq), mul_comm]
        refine mul_le_mul' ?_ ?_
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hxy C hq hm)
        · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      · rw [ite_eq_right (fun h => hq ((hPQ C hm).mp h)), ite_eq_right hq]
        simp
  have h2 : ∑' C : Finset Site, ENNReal.ofReal M * mergeRate L (U : Set Site) (offSet U η₂ C) ≤
      ENNReal.ofReal M * U.card := by
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact tsum_mergeRate_offSet_le L U η₂
  have h := eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum hterm).trans h2)
  refine (norm_le_toReal_of_enorm_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.natCast_ne_top _)) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_natCast]

end Auxiliary2343
end Z6
