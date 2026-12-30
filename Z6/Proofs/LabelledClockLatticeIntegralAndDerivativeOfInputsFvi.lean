module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux9
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux7
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux9
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux

/-!
# The labelled clock identity on the lattice from the finite-volume identity

The finite-volume identity of the free box `Λ_n` is differentiated term by term in the
box-to-lattice limit. The phased bracket, the switching term, the merger source, the domain loss
and the internal opening converge by `Aux5` to `Aux9`. The two attachment terms are treated here:
conditioning on the root cluster off the seed turns the cluster sums against the merger rates into
sums over single sites next to the root cluster, and off the exits of these clusters the window
and the lattice integrands agree up to the converging one-point label sums.
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

theorem finLift_card (K : Set Site) :
    finLift (fun B : Finset Site => (B.card : ℝ)) K = ((K.encard : ℝ≥0∞)).toReal := by
  by_cases hK : K.Finite
  · obtain ⟨F, rfl⟩ := hK.exists_finset_coe
    simp [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
  · simp [finLift, hK, Set.Infinite.encard_eq hK]

theorem lat_int {L : ℕ} (hL : 1 ≤ L) {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site)
    (x y : {v : Site // v ∉ U}) :
    Integrable (fun ω => labelledRootAttachment L β U ω x y f) (percolationMeasure L β) := by
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  refine (append_int hL hβc U x (fun A B => ∑ w ∈ B, ∑' y' : Site, f (y' - w) *
    (((twoPointOff L β U y y').toReal - (twoPointOff L β (U ∪ A) y y').toReal : ℝ) : ℂ))
    (C := 2 * (susceptibility L β₂).toReal) (by positivity) fun A B => ?_).1
  rw [pow_one]
  refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl fun w _ =>
    latL_sub hβc hf U (U ∪ A) y w)) ?_
  exact norm_hL_le hβ₂ hβ hf U (U ∪ A) y B

/-- The weight of a root cluster, against its size and its exit. -/
theorem phi_pt {L : ℕ} (hL : 1 ≤ L) {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {x : Site} {R r : ℕ} {δ χ : ℝ} (hδ : 0 ≤ δ) (hχ : 0 ≤ χ)
    (hexit : ∀ s, ∫⁻ ω in exitSet s r, ((cluster ω s).encard : ℝ≥0∞) ∂percolationMeasure L β ≤
      ENNReal.ofReal δ) (U : Finset Site) (ω : Bond → Bool) :
    ENNReal.ofReal ‖finLift (fun A => Auxiliary545.T L β (U ∪ A) A
      (fun B => (gX x R (R + L + r) δ χ A B : ℂ))) (clusterOff U ω x)‖ ≤
      ENNReal.ofReal (2 * δ * (volumeMoment L β₂ 1).toReal + 4 * χ * δ) *
          (cluster ω x).encard +
        ENNReal.ofReal ((2 * δ + 4 * χ) * (volumeMoment L β₂ 1).toReal) *
          (exitSet x R).indicator (fun ω => ((cluster ω x).encard : ℝ≥0∞)) ω := by
  classical
  by_cases hK : (clusterOff U ω x).Finite
  · obtain ⟨F, hF⟩ := hK.exists_finset_coe
    have hFK : (F.card : ℝ≥0∞) ≤ (cluster ω x).encard := by
      have h := Set.encard_le_encard
        (show (F : Set Site) ⊆ cluster ω x from hF ▸ Auxiliary47.clusterOff_subset_cluster U ω x)
      rw [Set.encard_coe_eq_coe_finsetCard] at h
      exact_mod_cast h
    rw [← hF, finLift_coe]
    by_cases hFR : F ⊆ supBall x R
    · refine le_add_right ((ENNReal.ofReal_le_ofReal (norm_T_gX_le hβ₂ hβ hδ hχ hδ hexit U F
        hFR)).trans ?_)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
      exact mul_le_mul_right hFK _
    · have hE : ω ∈ exitSet x R := by
        by_contra hE
        refine hFR fun z hz => ?_
        have hz' : z ∈ clusterOff U ω x := by rw [← hF]; exact_mod_cast hz
        have := cluster_subset_supBall hE (Auxiliary47.clusterOff_subset_cluster U ω x hz')
        exact_mod_cast this
      refine le_add_left ?_
      rw [Set.indicator_of_mem hE]
      have h := (Auxiliary545.series hL hβ₂ hβ (U ∪ F) F (f := fun B => (gX x R (R + L + r) δ χ F B : ℂ))
        (by positivity : 0 ≤ 2 * δ + 4 * χ) (norm_gX_le x R (R + L + r) hδ hχ F)).2
      refine (ENNReal.ofReal_le_ofReal h).trans ?_
      rw [show (2 * δ + 4 * χ) * (Auxiliary545.sz F * Auxiliary545.M L β₂ 1) =
          F.card * ((2 * δ + 4 * χ) * (volumeMoment L β₂ 1).toReal) by
          simp only [Auxiliary545.sz, Auxiliary545.M]; ring,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
      exact mul_le_mul_right hFK _
  · simp [finLift, hK]

/-- The exit term of the pointwise comparison. -/
theorem bad_pt {x : Site} {R : ℕ} (U : Finset Site) (ω : Bond → Bool) :
    ENNReal.ofReal (finLift (fun A : Finset Site =>
      if A ⊆ supBall x R then (0 : ℝ) else (A.card : ℝ) ^ 2) (clusterOff U ω x)) ≤
      (exitSet x R).indicator (fun ω => ((cluster ω x).encard : ℝ≥0∞) ^ 2) ω := by
  classical
  by_cases hK : (clusterOff U ω x).Finite
  · obtain ⟨F, hF⟩ := hK.exists_finset_coe
    rw [← hF, finLift_coe]
    split_ifs with hFR
    · simp
    · have hE : ω ∈ exitSet x R := by
        by_contra hE
        refine hFR fun z hz => ?_
        have hz' : z ∈ clusterOff U ω x := by rw [← hF]; exact_mod_cast hz
        have := cluster_subset_supBall hE (Auxiliary47.clusterOff_subset_cluster U ω x hz')
        exact_mod_cast this
      have hFK : (F.card : ℝ≥0∞) ≤ (cluster ω x).encard := by
        have h := Set.encard_le_encard
          (show (F : Set Site) ⊆ cluster ω x from hF ▸ Auxiliary47.clusterOff_subset_cluster U ω x)
        rw [Set.encard_coe_eq_coe_finsetCard] at h
        exact_mod_cast h
      rw [Set.indicator_of_mem hE, ← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]
      exact pow_le_pow_left₀ (zero_le) hFK 2
  · simp [finLift, hK]

/-- The window attachment integrand converges to the lattice one in mean, uniformly on `[0, β₂]`. -/
theorem xI_tendsto {L : ℕ} (hL : 1 ≤ L) {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site) (x y : {v : Site // v ∉ U})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ‖(∫ ω, xBoxI L β f D U x y (Auxiliary818.window D ω) ∂percolationMeasure L β) -
        ∫ ω, labelledRootAttachment L β U ω x y f ∂percolationMeasure L β‖ ≤ ε := by
  classical
  set χ := (susceptibility L β₂).toReal
  set M₁ := (volumeMoment L β₂ 1).toReal
  have hχ : 0 ≤ χ := ENNReal.toReal_nonneg
  have hM₁ : 0 ≤ M₁ := ENNReal.toReal_nonneg
  have hm : volumeMoment L β₂ 1 ≠ ⊤ := (volumeMoment_lt_top hβ₂ 1).ne
  set K := 2 * M₁ * M₁ + 4 * χ * M₁ + (2 + 4 * χ) * M₁ + 2 * χ + 1
  have hK : 0 < K := by positivity
  set δ := min 1 (ε / K)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hK)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : δ * K ≤ ε := by
    have := min_le_right 1 (ε / K)
    calc δ * K ≤ ε / K * K := mul_le_mul_of_nonneg_right this hK.le
      _ = ε := div_mul_cancel₀ ε hK.ne'
  obtain ⟨R1, hR1⟩ := uniform_exit hβ₂ 1 (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨R2, hR2⟩ := uniform_exit hβ₂ 2 (ENNReal.ofReal_pos.mpr hδ)
  set R := max R1 R2
  set r := R1
  set R₂ := R + L + r
  have hRR : R ≤ R₂ := by omega
  have hlab := (Filter.eventually_all_finset ((supBall (x : Site) R).powerset ×ˢ
    supBall (x : Site) R₂)).mpr fun p _ =>
      (boxL_tendsto hβ₂ hf U (y : Site) p.2 hδ).and
        (boxL_tendsto hβ₂ hf (U ∪ p.1) (y : Site) p.2 hδ)
  filter_upwards [eventually_ge_atTop (supBall (x : Site) R₂), hlab] with D hD hlabD β hβ
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  set μ := percolationMeasure L β
  have hexit1 (s : Site) : ∫⁻ ω in exitSet s r, ((cluster ω s).encard : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal δ := by simpa using hR1 r le_rfl β hβ s
  have hlab' : ∀ A ⊆ supBall (x : Site) R, ∀ w ∈ supBall (x : Site) R₂,
      ‖boxL L β f D U y w - latL L β f U y w‖ ≤ δ ∧
        ‖boxL L β f D (U ∪ A) y w - latL L β f (U ∪ A) y w‖ ≤ δ := fun A hA w hw =>
    have h := hlabD (A, w) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA, hw⟩)
    ⟨h.1 β hβ, h.2 β hβ⟩
  set bad : (Bond → Bool) → ℝ := fun ω => finLift (fun A : Finset Site =>
    if A ⊆ supBall (x : Site) R then (0 : ℝ) else (A.card : ℝ) ^ 2) (clusterOff U ω x)
  set g := gX x R R₂ δ χ
  have hg0 : ∀ A B, 0 ≤ g A B := fun A B => by
    simp only [g, gX]; split_ifs <;> positivity
  have hgC : ∀ A B, g A B ≤ (2 * δ + 4 * χ) * B.card := fun A B => by
    simp only [g, gX]; rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    split_ifs <;> nlinarith
  obtain ⟨hSi, hSe⟩ := siteSum_integral hL hβc U x g (by positivity) hg0 hgC
  have hbadi : Integrable bad μ := Auxiliary545.lint hβc (C := 1) (k := 2) zero_le_one
    (fun B => by
      simp only [Auxiliary545.sz]; split_ifs <;> simp) U x
  have hLi := lat_int hL hβ₂ hβ hf U x y
  have hpt : ∀ᵐ ω ∂μ, ‖xBoxI L β f D U x y (Auxiliary818.window D ω) -
      labelledRootAttachment L β U ω x y f‖ ≤ siteSum L U x g ω + 2 * χ * bad ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβc] with ω hω
    exact xI_pointwise hβ₂ hβ hf D U x y hδ.le hRR hD hlab' ω hω
  have hBi : Integrable (fun ω => xBoxI L β f D U x y (Auxiliary818.window D ω)) μ := by
    refine Integrable.mono' ((hSi.add (hbadi.const_mul (2 * χ))).add hLi.norm)
      (measurable_window_comp D (xBoxI L β f D U x y)).aestronglyMeasurable ?_
    filter_upwards [hpt] with ω hω
    have := norm_le_insert' (xBoxI L β f D U x y (Auxiliary818.window D ω))
      (labelledRootAttachment L β U ω x y f)
    simp only [Pi.add_apply]
    linarith
  have hmeas : Measurable fun ω : Bond → Bool => ((cluster ω (x : Site)).encard : ℝ≥0∞) :=
    measurable_encard_cluster x
  have hm1 : ∫⁻ ω, ((cluster ω (x : Site)).encard : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal M₁ := by
    rw [ENNReal.ofReal_toReal hm]
    simpa [volumeMoment] using lintegral_pow_le L hβ (x : Site) 1
  have hE1 : ∫⁻ ω in exitSet (x : Site) R, ((cluster ω (x : Site)).encard : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal δ := by simpa using hR1 R (le_max_left _ _) β hβ x
  have hE2 : ∫⁻ ω in exitSet (x : Site) R, ((cluster ω (x : Site)).encard : ℝ≥0∞) ^ 2 ∂μ ≤
      ENNReal.ofReal δ := hR2 R (le_max_right _ _) β hβ x
  set a := 2 * δ * M₁ + 4 * χ * δ
  set b := (2 * δ + 4 * χ) * M₁
  have hS : ∫ ω, siteSum L U x g ω ∂μ ≤ a * M₁ + b * δ := by
    have h1 : ∫ ω, siteSum L U x g ω ∂μ ≤ ‖((∫ ω, siteSum L U x g ω ∂μ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    rw [hSe] at h1
    refine h1.trans ((norm_integral_le_lintegral_norm _).trans
      (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_))
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal a * (cluster ω (x : Site)).encard +
          ENNReal.ofReal b * (exitSet (x : Site) R).indicator
            (fun ω => ((cluster ω (x : Site)).encard : ℝ≥0∞)) ω) ∂μ :=
          lintegral_mono fun ω => phi_pt hL hβ₂ hβ hδ.le hχ hexit1 U ω
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal M₁ + ENNReal.ofReal b * ENNReal.ofReal δ := by
          rw [lintegral_add_left (hmeas.const_mul _), lintegral_const_mul _ hmeas,
            lintegral_const_mul _ (hmeas.indicator (measurableSet_exitSet _ R)),
            lintegral_indicator (measurableSet_exitSet _ R)]
          exact add_le_add (mul_le_mul_right hm1 _) (mul_le_mul_right hE1 _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hbad0 : ∀ ω, 0 ≤ bad ω := fun ω => by
    by_cases hK : (clusterOff U ω x).Finite
    · obtain ⟨F, hF⟩ := hK.exists_finset_coe
      simp only [bad]
      rw [← hF, finLift_coe]
      split_ifs <;> positivity
    · simp [bad, finLift, hK]
  have hB : ∫ ω, bad ω ∂μ ≤ δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hbad0) hbadi.1]
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ((lintegral_mono fun ω => bad_pt U ω).trans ?_)
    rw [lintegral_indicator (measurableSet_exitSet _ R)]
    exact hE2
  calc _ = ‖∫ ω, (xBoxI L β f D U x y (Auxiliary818.window D ω) -
        labelledRootAttachment L β U ω x y f) ∂μ‖ := by rw [integral_sub hBi hLi]
    _ ≤ ∫ ω, ‖xBoxI L β f D U x y (Auxiliary818.window D ω) -
        labelledRootAttachment L β U ω x y f‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (siteSum L U x g ω + 2 * χ * bad ω) ∂μ :=
        integral_mono_ae (hBi.sub hLi).norm (hSi.add (hbadi.const_mul _)) hpt
    _ = ∫ ω, siteSum L U x g ω ∂μ + 2 * χ * ∫ ω, bad ω ∂μ := by
        rw [integral_add hSi (hbadi.const_mul _), integral_const_mul]
    _ ≤ a * M₁ + b * δ + 2 * χ * δ := add_le_add hS (mul_le_mul_of_nonneg_left hB (by positivity))
    _ ≤ ε := by
        have : a * M₁ + b * δ + 2 * χ * δ ≤ δ * K := by
          simp only [a, b, K]; nlinarith [mul_nonneg hδ.le hM₁, mul_nonneg hχ hM₁,
            mul_nonneg (mul_nonneg hδ.le hM₁) hδ.le, mul_nonneg (mul_nonneg hδ.le hM₁) (sub_nonneg.mpr hδ1)]
        linarith

/-! ### The attachment contact families -/

/-- The free-box attachment contact family. -/
noncomputable def xBoxC (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (b c : Site) :
    ℂ :=
  ∑ x ∈ D \ U, ∑ y ∈ D \ U, (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
    ∫ ω, xBoxI L β f D U x y (Auxiliary818.window D ω) ∂percolationMeasure L β

/-- The lattice attachment contact family. -/
noncomputable def xLatC (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (U : Finset Site) (b c : Site) : ℂ :=
  ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
    (interaction L ((x : Site) - b) : ℂ) * (interaction L ((y : Site) - c) : ℂ) *
      ∫ ω, labelledRootAttachment L β U ω x y f ∂percolationMeasure L β

theorem boxAttachX_eq (L : ℕ) (φ : ℕ → ℂ) (n : ℕ) (f : Site → ℂ) (β : ℝ≥0) :
    boxAttachX L φ n f β = ((boxSet n).card : ℂ)⁻¹ * ∑ r ∈ boxSet n,
      ∫ ω, rootFunAt r (gPair (xBoxC L β f (boxSet n)) φ) (Auxiliary818.window (boxSet n) ω)
        ∂percolationMeasure L β := by
  rfl

theorem labelledAttachmentX_eq (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (φ : ℕ → ℂ) :
    labelledAttachmentX L β f φ =
      ∫ ω, rootFun (gPair (xLatC L β f) φ) ω ∂percolationMeasure L β := by
  rfl

/-- The lattice attachment expectation as a function of two sites. -/
noncomputable def latG (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (U : Finset Site) (x y : Site) : ℂ :=
  if h : x ∉ U ∧ y ∉ U then
    ∫ ω, labelledRootAttachment L β U ω ⟨x, h.1⟩ ⟨y, h.2⟩ f ∂percolationMeasure L β
  else 0

theorem xLatC_eq (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (U : Finset Site) (b c : Site) :
    xLatC L β f U b c = ∑ x ∈ supBall b L \ U, ∑ y ∈ supBall c L \ U,
      (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) * latG L β f U x y := by
  unfold xLatC
  have h0 (x y : {v : Site // v ∉ U}) :
      ∫ ω, labelledRootAttachment L β U ω x y f ∂percolationMeasure L β =
        latG L β f U x y := by
    rw [latG, dite_eq_left ⟨x.2, y.2⟩]
  simp_rw [h0]
  have h1 (x : Site) : ∑' y : {v : Site // v ∉ U}, (interaction L (x - b) : ℂ) *
      (interaction L ((y : Site) - c) : ℂ) * latG L β f U x y =
      (interaction L (x - b) : ℂ) * ∑ y ∈ supBall c L \ U,
        (interaction L (y - c) : ℂ) * latG L β f U x y := by
    simp_rw [mul_assoc]
    rw [tsum_mul_left, tsum_notMem_interaction L U c (fun y => latG L β f U x y)]
  simp_rw [h1]
  rw [tsum_notMem_interaction L U b (fun x => ∑ y ∈ supBall c L \ U,
    (interaction L (y - c) : ℂ) * latG L β f U x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem xBoxC_eq (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (b c : Site)
    (hb : supBall b L ⊆ D) (hc : supBall c L ⊆ D) :
    xBoxC L β f D U b c = ∑ x ∈ supBall b L \ U, ∑ y ∈ supBall c L \ U,
      (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
        ∫ ω, xBoxI L β f D U x y (Auxiliary818.window D ω) ∂percolationMeasure L β := by
  unfold xBoxC
  have h1 (x : Site) : ∑ y ∈ D \ U, (interaction L (x - b) : ℂ) *
      (interaction L (y - c) : ℂ) * ∫ ω, xBoxI L β f D U x y (Auxiliary818.window D ω)
        ∂percolationMeasure L β =
      (interaction L (x - b) : ℂ) * ∑ y ∈ supBall c L \ U,
        (interaction L (y - c) : ℂ) * ∫ ω, xBoxI L β f D U x y (Auxiliary818.window D ω)
          ∂percolationMeasure L β := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_sdiff_interaction L D U c hc (fun y => ∫ ω,
      xBoxI L β f D U x y (Auxiliary818.window D ω) ∂percolationMeasure L β)]
  simp_rw [h1]
  rw [sum_sdiff_interaction L D U b hb (fun x => ∑ y ∈ supBall c L \ U,
    (interaction L (y - c) : ℂ) * ∫ ω, xBoxI L β f D U x y (Auxiliary818.window D ω)
      ∂percolationMeasure L β)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **The attachment contact families converge**, uniformly on `[0, β₂]`, over the deleted sets and
contacts inside a fixed ball. -/
theorem xC_tendsto_ball {L : ℕ} (hL : 1 ≤ L) {β₂ : ℝ≥0}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1)
    (B : Finset Site) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂,
      ‖xBoxC L β f D U b c - xLatC L β f U b c‖ ≤ ε := by
  classical
  set W := B.biUnion fun b => supBall b L
  have hall := (Filter.eventually_all_finset (B.powerset ×ˢ W ×ˢ W)).mpr fun p _ =>
    show ∀ᶠ D : Finset Site in atTop, ∀ h : p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1, ∀ β ≤ β₂,
        ‖(∫ ω, xBoxI L β f D p.1 p.2.1 p.2.2 (Auxiliary818.window D ω) ∂percolationMeasure L β) -
          ∫ ω, labelledRootAttachment L β p.1 ω ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩ f
            ∂percolationMeasure L β‖ ≤ ε from by
      by_cases h : p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1
      · filter_upwards [xI_tendsto hL hβ₂ hf p.1 ⟨p.2.1, h.1⟩ ⟨p.2.2, h.2⟩ hε] with D hD _
        exact hD
      · exact Eventually.of_forall fun D h' => absurd h' h
  filter_upwards [eventually_ge_atTop W, hall] with D hD hDall U hU b hb c hc β hβ
  have hbW : supBall b L ⊆ W := Finset.subset_biUnion_of_mem (fun b => supBall b L) hb
  have hcW : supBall c L ⊆ W := Finset.subset_biUnion_of_mem (fun b => supBall b L) hc
  rw [xBoxC_eq L β f D U b c (hbW.trans hD) (hcW.trans hD), xLatC_eq]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine norm_sum_interaction_le L _ _ b c _ hε.le fun x hx y hy => ?_
  have hxU := (Finset.mem_sdiff.mp hx).2
  have hyU := (Finset.mem_sdiff.mp hy).2
  rw [latG, dite_eq_left ⟨hxU, hyU⟩]
  exact hDall (U, x, y) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hU,
    Finset.mem_product.mpr ⟨hbW (Finset.mem_sdiff.mp hx).1, hcW (Finset.mem_sdiff.mp hy).1⟩⟩)
    ⟨hxU, hyU⟩ β hβ

/-! ### Uniform bounds and translation invariance of the attachment families -/

theorem int_lift_le {L : ℕ} {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {g : Finset Site → E} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hg : ∀ B, ‖g B‖ ≤ C * Auxiliary545.sz B ^ k) (U : Finset Site) (x : Site) :
    ∫ ω, ‖finLift g (clusterOff U ω x)‖ ∂percolationMeasure L β ≤
      C * (volumeMoment L β₂ k).toReal := by
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  have hm := (volumeMoment_lt_top hβ₂ k).ne
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
    (Auxiliary545.lint hβc hC hg U x).norm.1]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hpt (ω : Bond → Bool) : ENNReal.ofReal ‖finLift g (clusterOff U ω x)‖ ≤
      ENNReal.ofReal C * ((cluster ω x).encard : ℝ≥0∞) ^ k := by
    by_cases hK : (clusterOff U ω x).Finite
    · obtain ⟨F, hF⟩ := hK.exists_finset_coe
      have hFK : (F.card : ℝ≥0∞) ≤ (cluster ω x).encard := by
        have h := Set.encard_le_encard
          (show (F : Set Site) ⊆ cluster ω x from hF ▸ Auxiliary47.clusterOff_subset_cluster U ω x)
        rw [Set.encard_coe_eq_coe_finsetCard] at h
        exact_mod_cast h
      rw [← hF, finLift_coe]
      refine (ENNReal.ofReal_le_ofReal (hg F)).trans ?_
      rw [ENNReal.ofReal_mul hC, Auxiliary545.sz, ← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]
      exact mul_le_mul_right (pow_le_pow_left₀ zero_le hFK k) _
    · simp [finLift, hK]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal C * ((cluster ω x).encard : ℝ≥0∞) ^ k
        ∂percolationMeasure L β := lintegral_mono hpt
    _ = ENNReal.ofReal C * ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k
        ∂percolationMeasure L β :=
        lintegral_const_mul _ ((measurable_encard_cluster x).pow_const k)
    _ ≤ ENNReal.ofReal C * volumeMoment L β₂ k :=
        mul_le_mul_right (by simpa [volumeMoment] using lintegral_pow_le L hβ x k) _
    _ = _ := by rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hm]

theorem norm_latG_le {L : ℕ} (hL : 1 ≤ L) {β₂ β : ℝ≥0}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hβ : β ≤ β₂) {f : Site → ℂ}
    (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site) (x y : Site) :
    ‖latG L β f U x y‖ ≤ 2 * (susceptibility L β₂).toReal * (volumeMoment L β₂ 1).toReal *
      (volumeMoment L β₂ 1).toReal := by
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  set χ := (susceptibility L β₂).toReal
  have hχ : 0 ≤ χ := ENNReal.toReal_nonneg
  unfold latG
  split_ifs with h
  · have hH : ∀ A B, ‖∑ w ∈ B, ∑' y' : Site, f (y' - w) *
        (((twoPointOff L β U y y').toReal - (twoPointOff L β (U ∪ A) y y').toReal : ℝ) : ℂ)‖ ≤
        2 * χ * Auxiliary545.sz B ^ 1 := fun A B => by
      rw [pow_one]
      refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl fun w _ =>
        latL_sub hβc hf U (U ∪ A) y w)) ?_
      exact norm_hL_le hβ₂ hβ hf U (U ∪ A) y B
    have he := (append_int hL hβc U ⟨x, h.1⟩ _ (by positivity) hH).2
    refine le_of_eq_of_le (congrArg norm he) ((norm_integral_le_integral_norm _).trans ?_)
    refine int_lift_le hβ₂ hβ (k := 1) (C := 2 * χ * (volumeMoment L β₂ 1).toReal)
      (by positivity) (fun A => ?_) U x
    have := (Auxiliary545.series hL hβ₂ hβ (U ∪ A) A (by positivity) (hH A)).2
    simp only [Auxiliary545.M] at this
    rw [pow_one]
    linarith
  · simp only [norm_zero]
    positivity

theorem norm_xBoxInt_le {L : ℕ} (hL : 1 ≤ L) {β₂ β : ℝ≥0}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hβ : β ≤ β₂) {f : Site → ℂ}
    (hf : ∀ d, ‖f d‖ ≤ 1) (D U : Finset Site) (x : {v : Site // v ∉ U}) (y : Site) :
    ‖∫ ω, xBoxI L β f D U x y (Auxiliary818.window D ω) ∂percolationMeasure L β‖ ≤
      2 * (susceptibility L β₂).toReal * ((volumeMoment L β₂ 2).toReal +
        (volumeMoment L β₂ 1).toReal * (volumeMoment L β₂ 1).toReal) := by
  classical
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  set χ := (susceptibility L β₂).toReal
  have hχ : 0 ≤ χ := ENNReal.toReal_nonneg
  set M₁ := (volumeMoment L β₂ 1).toReal
  have hM₁ : 0 ≤ M₁ := ENNReal.toReal_nonneg
  set μ := percolationMeasure L β
  set bad2 : (Bond → Bool) → ℝ := fun ω =>
    finLift (fun B : Finset Site => (B.card : ℝ) ^ 2) (clusterOff U ω x)
  have hb2 : ∀ B : Finset Site, ‖(B.card : ℝ) ^ 2‖ ≤ 1 * Auxiliary545.sz B ^ 2 := fun B => by
    simp [Auxiliary545.sz]
  have hbi : Integrable bad2 μ := Auxiliary545.lint hβc zero_le_one hb2 U x
  obtain ⟨hSi, hSe⟩ := siteSum_integral hL hβc U x (fun _ B => (B.card : ℝ)) zero_le_one
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => by rw [one_mul])
  have hS : ∫ ω, siteSum L U x (fun _ B => (B.card : ℝ)) ω ∂μ ≤ M₁ * M₁ := by
    have h1 : ∫ ω, siteSum L U x (fun _ B => (B.card : ℝ)) ω ∂μ ≤
        ‖((∫ ω, siteSum L U x (fun _ B => (B.card : ℝ)) ω ∂μ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    rw [hSe] at h1
    refine h1.trans ((norm_integral_le_integral_norm _).trans ?_)
    refine int_lift_le hβ₂ hβ (k := 1) (C := M₁) hM₁ (fun A => ?_) U x
    have := (Auxiliary545.series hL hβ₂ hβ (U ∪ A) A (f := fun B => ((B.card : ℝ) : ℂ)) (k := 1)
      zero_le_one (fun B => by simp [Auxiliary545.sz])).2
    simp only [Auxiliary545.M, one_mul] at this
    rw [pow_one, mul_comm]
    exact this
  have hB2 : ∫ ω, bad2 ω ∂μ ≤ (volumeMoment L β₂ 2).toReal := by
    refine (integral_mono hbi hbi.norm fun ω => Real.le_norm_self _).trans ?_
    simpa using int_lift_le hβ₂ hβ zero_le_one hb2 U x
  have hpt : ∀ᵐ ω ∂μ, ‖xBoxI L β f D U x y (Auxiliary818.window D ω)‖ ≤
      2 * χ * (bad2 ω + siteSum L U x (fun _ B => (B.card : ℝ)) ω) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβc] with ω hω
    obtain ⟨F, hF⟩ := ((hω x).subset (Auxiliary47.clusterOff_subset_cluster U ω x)).exists_finset_coe
    have e1 : bad2 ω = F.card ^ 2 := by simp only [bad2]; rw [← hF, finLift_coe]
    have e2 : siteSum L U x (fun _ B => (B.card : ℝ)) ω = ∑ c ∈ nbr L U F,
        attachWeight L F c * ((clusterOff U ω c).encard : ℝ≥0∞).toReal := by
      rw [siteSum, ← hF, finLift_coe]
      simp only [finLift_card]
    rw [e1, e2]
    exact norm_xBoxI_le hβ₂ hβ hf D U y x.2 ω hω hF.symm
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) ((hbi.add hSi).const_mul _) hpt).trans ?_)
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hbi hSi]
  exact mul_le_mul_of_nonneg_left (add_le_add hB2 hS) (by positivity)

theorem norm_xBoxC_le {L : ℕ} (hL : 1 ≤ L) {β₂ β : ℝ≥0}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hβ : β ≤ β₂) {f : Site → ℂ}
    (hf : ∀ d, ‖f d‖ ≤ 1) (D U : Finset Site) (b c : Site) :
    ‖xBoxC L β f D U b c‖ ≤ 2 * (susceptibility L β₂).toReal * ((volumeMoment L β₂ 2).toReal +
        (volumeMoment L β₂ 1).toReal * (volumeMoment L β₂ 1).toReal) :=
  norm_sum_interaction_le L _ _ b c _ (by positivity) fun x hx y _ =>
    norm_xBoxInt_le hL hβ₂ hβ hf D U ⟨x, (Finset.mem_sdiff.mp hx).2⟩ y

theorem norm_xLatC_le {L : ℕ} (hL : 1 ≤ L) {β₂ β : ℝ≥0}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hβ : β ≤ β₂) {f : Site → ℂ}
    (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site) (b c : Site) :
    ‖xLatC L β f U b c‖ ≤ 2 * (susceptibility L β₂).toReal * ((volumeMoment L β₂ 2).toReal +
        (volumeMoment L β₂ 1).toReal * (volumeMoment L β₂ 1).toReal) := by
  rw [xLatC_eq]
  refine norm_sum_interaction_le L _ _ b c _ (by positivity) fun x _ y _ =>
    (norm_latG_le hL hβ₂ hβ hf U x y).trans ?_
  have h2 : 0 ≤ (volumeMoment L β₂ 2).toReal := ENNReal.toReal_nonneg
  have hχ : 0 ≤ (susceptibility L β₂).toReal := ENNReal.toReal_nonneg
  nlinarith

theorem norm_gPair_le_const {ψ : ℕ → ℂ} {Bψ K : ℝ} (hψ : ∀ N, ‖ψ N‖ ≤ Bψ) (hK0 : 0 ≤ K)
    {C : Finset Site → Site → Site → ℂ} (hC : ∀ U b c, ‖C U b c‖ ≤ K)
    (η : Bond → Bool) (F : Finset Site) :
    ‖gPair C ψ η F‖ ≤ (Bψ * K) * (F.card ^ 2 + F.card) * F.card := by
  have hBψ : 0 ≤ Bψ := (norm_nonneg _).trans (hψ 0)
  have h := norm_sum_sum_le F (fun b c => ψ (pivotalDist η b c) * C F b c)
    (C := Bψ * K) fun b _ c _ => by
      rw [norm_mul]
      exact mul_le_mul (hψ _) (hC F b c) (norm_nonneg _) hBψ
  refine h.trans ?_
  have hn : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have hBK : 0 ≤ Bψ * K := mul_nonneg hBψ hK0
  have : (F.card : ℝ) ^ 2 ≤ (F.card ^ 2 + F.card) * F.card := by nlinarith
  calc Bψ * K * (F.card : ℝ) ^ 2 ≤ Bψ * K * ((F.card ^ 2 + F.card) * F.card) :=
        mul_le_mul_of_nonneg_left this hBK
    _ = _ := by ring

theorem finLift_image_add {E : Type} [Zero E] (h : Finset Site → E) (r : Site) (K : Set Site) :
    finLift h ((· + r) '' K) = finLift (fun A => h (A.image (· + r))) K := by
  classical
  by_cases hK : K.Finite
  · obtain ⟨F, rfl⟩ := hK.exists_finset_coe
    rw [← Finset.coe_image, finLift_coe, finLift_coe]
  · have hK' : ¬ ((· + r) '' K).Finite := fun h' =>
      hK (h'.of_finite_image (add_left_injective r).injOn)
    rw [finLift, dite_eq_right hK', finLift, dite_eq_right hK]

theorem xBoxI_shift (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (r x y : Site)
    (η : Bond → Bool) :
    xBoxI L β f (D.image (· + r)) (U.image (· + r)) (x + r) (y + r) (shiftConfig r η) =
      xBoxI L β f D U x y η := by
  classical
  have hinj : Function.Injective (fun A : Finset Site => A.image (· + r)) :=
    Finset.image_injective (add_left_injective r)
  have hsinj : Function.Injective ((· + r) '' · : Set Site → Set Site) :=
    Set.image_injective.mpr (add_left_injective r)
  unfold xBoxI
  rw [Auxiliary276.clusterOff_shiftConfig, finLift_image_add]
  congr 1
  funext A
  rw [Finset.sum_filter, Finset.sum_filter, Finset.powerset_image,
    Finset.sum_image fun A _ B _ h => hinj h]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hW : mergeRate L ((A.image (· + r) : Finset Site) : Set Site)
      ((C.image (· + r) : Finset Site) : Set Site) =
        mergeRate L (A : Set Site) (C : Set Site) := by
    rw [Finset.coe_image, Finset.coe_image, Auxiliary45.mergeRate_shift]
  have hne : ((C.image (· + r) : Finset Site) : Set Site) ≠
      ((A.image (· + r) : Finset Site) : Set Site) ↔ (C : Set Site) ≠ (A : Set Site) := by
    rw [Finset.coe_image, Finset.coe_image]
    exact hsinj.ne_iff
  have hP (V : Finset Site) (y' : Site) :
      percolationMeasure L β {ω | Auxiliary818.window (D.image (· + r)) ω ∈
        {ω | y' + r ∈ clusterOff (V.image (· + r)) ω (y + r)}} =
      percolationMeasure L β {ω | Auxiliary818.window D ω ∈ {ω | y' ∈ clusterOff V ω y}} := by
    have h := measure_window_shift L β D r (fun η =>
      y' + r ∈ clusterOff (V.image (· + r)) η (y + r))
    simp only [mem_clusterOff_shift] at h
    exact h
  simp only [Auxiliary2976.AlternatingCycleLocalPathTestBound.mem_clustersOff_shift, hne, hW]
  split_ifs
  · congr 1
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [add_sub_add_right_eq_sub, ← Finset.image_union, hP, hP]
  · rfl

theorem xBoxC_shift (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (r b c : Site) :
    xBoxC L β f (D.image (· + r)) (U.image (· + r)) (b + r) (c + r) = xBoxC L β f D U b c := by
  simp only [xBoxC]
  rw [← Finset.image_sdiff D U (add_left_injective r),
    Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, integral_window_shift L β D r]
  simp only [xBoxI_shift]

/-- **The limits (X) and (Y)**: the attachment term at a displacement weight of norm at most one, on
an open window `Ioo c e` inside `[0, β₂]`, `β₂ < β_c`. -/
theorem box_limit_X {L : ℕ} (hL : 1 ≤ L) {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (φ : ℕ → ℂ)
    (hφ : BddAbove (Set.range fun N => ‖φ N‖)) {c e : ℝ}
    (hce : ∀ t ∈ Set.Ioo c e, t.toNNReal ≤ β₂) :
    TendstoUniformlyOn (fun n (t : ℝ) => boxAttachX L φ n f t.toNNReal)
      (fun t => labelledAttachmentX L t.toNNReal f φ) atTop (Set.Ioo c e) := by
  obtain ⟨B, hB⟩ := hφ
  have hB' : ∀ N, ‖φ N‖ ≤ B := fun N => hB ⟨N, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  have hK : 0 ≤ 2 * (susceptibility L β₂).toReal * ((volumeMoment L β₂ 2).toReal +
      (volumeMoment L β₂ 1).toReal * (volumeMoment L β₂ 1).toReal) := by positivity
  have h := pf_average_tendsto (fun β D => gPair (xBoxC L β f D) φ)
    (fun β => gPair (xLatC L β f) φ) hβ₂ (mul_nonneg hB0 hK)
    (fun β hβ D η F _ => norm_gPair_le_const hB' hK
      (fun U b c => norm_xBoxC_le hL hβ₂ hβ hf D U b c) η F)
    (fun β hβ η F _ => norm_gPair_le_const hB' hK
      (fun U b c => norm_xLatC_le hL hβ₂ hβ hf U b c) η F)
    (fun B' ε hε => gPair_loc hB' _ _ (fun B'' ε' hε' => xC_tendsto_ball hL hβ₂ hf B'' ε' hε')
      B' ε hε)
    (fun β D r η F => gPair_shift _ _ φ r (fun U b c => xBoxC_shift L β f D U r b c) η F)
  have h2 := (h.comp Real.toNNReal).mono fun t ht => hce t ht
  refine (h2.congr (Eventually.of_forall fun n t _ => ?_)).congr_right fun t _ => ?_
  · exact (boxAttachX_eq L φ n f t.toNNReal).symm
  · exact (labelledAttachmentX_eq L t.toNNReal f φ).symm

end Auxiliary2343

set_option linter.unusedVariables false in
theorem labelled_clock_lattice_integral_and_derivative_of_inputs
    (h_labelled_clock_finite_volume_generator_identity : ∀ (L : ℕ) (hL : 1 ≤ L)
      (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
      (n : ℕ),
        open Classical in
        let θ := F19.rescaledTorusFrequency 1 k
        let phase : Site → ℂ := fun d => mFourier d θ
        let box : Finset Site := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
        let cfg : (Bond → Bool) → Bond → Bool := fun ω e =>
          if ∀ u ∈ (e : Bond).1, u ∈ box then ω e else false
        let P (t : ℝ≥0) (S : Set (Bond → Bool)) : ℝ :=
          (percolationMeasure L t {ω | cfg ω ∈ S}).toReal
        let E (t : ℝ≥0) (Φ : (Bond → Bool) → ℂ) : ℂ :=
          ∫ ω : Bond → Bool, Φ (cfg ω) ∂percolationMeasure L t
        let τ (t : ℝ≥0) (U : Finset Site) (x y : Site) : ℝ := P t {ω | y ∈ clusterOff U ω x}
        let D (t : ℝ≥0) (U : Finset Site) (x x' y y' : Site) : ℝ :=
          τ t U x x' * τ t U y y' -
            P t {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x}
        let g (t : ℝ≥0) (U : Finset Site) (f : Site → ℂ) (b c : Site) : ℂ :=
          ∑ x ∈ box \ U, ∑ y ∈ box \ U,
            (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
              ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (D t U x x' y y' : ℂ)
        let bracket (t : ℝ≥0) (Ψ : (Bond → Bool) → Finset Site → ℂ) : ℂ :=
          (box.card : ℂ)⁻¹ * ∑ r ∈ box, E t fun ω =>
            finLift (Ψ ω) (cluster ω r) / (((cluster ω r).encard : ℝ≥0∞).toReal : ℂ)
        let μ (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * g t F phase b c
        let source (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
            ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
              (P t {ω' | (A : Set Site) ∈ clustersOff F ω' ∧ (A' : Set Site) ∈ clustersOff F ω'} *
                attachWeight L A b * attachWeight L A' c *
                  (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
                ∑ x' ∈ A, ∑ y' ∈ A', phase (y' - x')
        let attachX (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
            ∑ x ∈ box \ F, ∑ y ∈ box \ F,
              (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
                E t fun ω' => finLift (fun A =>
                  ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
                      (C : Set Site) ∈ clustersOff F ω' ∧ (C : Set Site) ≠ (A : Set Site)),
                    ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) *
                      ∑ w ∈ C, ∑ y' ∈ box,
                        f (y' - w) * ((τ t F y y' - τ t (F ∪ A) y y' : ℝ) : ℂ))
                  (clusterOff F ω' x)
        let domainLoss (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
            E t fun ω' =>
              ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
                  (C : Set Site) ∈ clustersOff F ω'),
                ((mergeRate L (F : Set Site) (C : Set Site)).toReal : ℂ) *
                  (g t F f b c - g t (F ∪ C) f b c)
        let internal (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
          bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F,
            (∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
              (bondRate L e : ℂ) *
                (ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c))) *
              g t F f b c
        let rawDrift (t : ℝ≥0) : ℂ :=
          (switchingFactor L t : ℂ) * μ t (clockGeneratorTest φ) + source t φ +
            attachX t phase φ + attachX t (fun z => phase (-z)) φ -
            domainLoss t phase φ + internal t phase φ
        ∀ β : ℝ≥0, 0 < β → HasDerivAt (fun b : ℝ => μ b.toNNReal φ) (rawDrift β) (β : ℝ))
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let Λ (b : ℝ) := derivWithin logTau (Set.Ici 0) b
    let R (b : ℝ) :=
      let β := b.toNNReal
      labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
        (2 * Λ b : ℝ) * clockLabelledH L β phase φ -
        labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ
    let rhs (b : ℝ) :=
      let β := b.toNNReal
      (2 * Λ b : ℝ) * μ b + (switchingFactor L β : ℂ) *
        labelledPhasedClockH L β θ (clockGeneratorTest φ) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k + R b
    (∀ β ∈ Set.Icc β₁ β₂,
      0 < chiReal L β * phi L β θ ∧ DifferentiableWithinAt ℝ logTau (Set.Ici 0) β ∧
      (∀ ψ ∈ [φ, clockGeneratorTest φ],
        Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
          phase (p.2.2.2 - p.2.2.1) * ψ p.2.1) (clockLabelledMeasure L β) ∧
        labelledPhasedClockH L β θ ψ = clockLabelledH L β phase ψ) ∧
      Integrable (fun p : ℕ × ℕ × Site =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
        (F18.sourceLaw L β) ∧
      HasDerivWithinAt μ (rhs β) (Set.Ici 0) β) ∧
    ContinuousOn rhs (Set.Icc (β₁ : ℝ) (β₂ : ℝ)) ∧
    IntervalIntegrable rhs volume (β₁ : ℝ) (β₂ : ℝ) ∧
    μ β₂ - μ β₁ = ∫ b in (β₁ : ℝ)..(β₂ : ℝ), rhs b := by
  refine Auxiliary2343.target_of_fvi_and_box_limits h_labelled_clock_finite_volume_generator_identity
    hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ fun β hβ => ?_
  obtain ⟨β₃, h23, h3c⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ₂
  have h23' : (β₂ : ℝ) < β₃ := by exact_mod_cast ENNReal.coe_lt_coe.mp h23
  have hβ0 : 0 < β := hβ₁.trans_le hβ.1
  have hββ₂ : (β : ℝ) ≤ β₂ := by exact_mod_cast hβ.2
  obtain ⟨c, e, hc, hcβ, hβe, hS, hμ⟩ :=
    Auxiliary2343.exists_window_mu_S h3c k φ hφ hβ0 (hβ.2.trans (le_of_lt (by exact_mod_cast h23')))
  set e' := min e (β₃ : ℝ)
  have hsub : Set.Ioo c e' ⊆ Set.Ioo c e := Set.Ioo_subset_Ioo_right (min_le_left _ _)
  have hce : ∀ t ∈ Set.Ioo c e', t.toNNReal ≤ β₃ := fun t ht => by
    rw [Real.toNNReal_le_iff_le_coe]
    exact ht.2.le.trans (min_le_right _ _)
  have hβe' : (β : ℝ) < e' := lt_min hβe (by linarith)
  have hf : ∀ d, ‖(fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) d‖ ≤ 1 :=
    fun d => Auxiliary2343.norm_phase_le _ d
  have hf' : ∀ d, ‖(fun z => mFourier (-z) (F19.rescaledTorusFrequency 1 k)) d‖ ≤ 1 :=
    fun d => Auxiliary2343.norm_phase_le _ (-d)
  exact Auxiliary2343.box_limits_of_terms hL k φ β hc hcβ hβe' (hS.mono hsub)
    (Auxiliary2343.box_limit_src hL h3c k φ hφ hc hce) (Auxiliary2343.box_limit_X hL h3c hf φ hφ hce)
    (Auxiliary2343.box_limit_X hL h3c hf' φ hφ hce) (Auxiliary2343.box_limit_D h3c k φ hφ hce)
    (Auxiliary2343.box_limit_I h3c k φ hφ hce) fun t ht => hμ t (hsub ht)

end Z6
