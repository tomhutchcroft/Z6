module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.ClockExteriorVolumeIncreasingCapSplitAux
import Z6.Proofs.ClockExteriorDisplacementCapAndTail
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.CovarianceSign
import Z6.Bridge.Law

/-!
# Increasing split of the exterior squared volume

Split `a^2 = a min(a, Λζ) + a (a - Λζ)_+` into two increasing tests. Both exterior deficits are
nonnegative (condition on the first root cluster, domain monotonicity for the second factor); the
capped deficit is bounded by its same-cluster term (Harris), which gives the capped closure; the
cube of the normalized volume has bounded biased expectation.
-/

public section

open MeasureTheory
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary701

theorem cap_key (Λ ζ : ℝ) (hΛ : 0 < Λ) (hζ : 0 < ζ) (n : ℕ) :
    ENNReal.ofReal (Λ * ζ) * ((Real.toNNReal (min ((n : ℝ) / ζ) Λ / Λ) : ℝ≥0) : ℝ≥0∞) =
      min (n : ℝ≥0∞) (ENNReal.ofReal (Λ * ζ)) := by
  change ENNReal.ofReal (Λ * ζ) * ENNReal.ofReal (min ((n : ℝ) / ζ) Λ / Λ) = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  have h : Λ * ζ * (min ((n : ℝ) / ζ) Λ / Λ) = min (n : ℝ) (Λ * ζ) := by
    have e : Λ * ζ * (min ((n : ℝ) / ζ) Λ / Λ) = ζ * min ((n : ℝ) / ζ) Λ := by
      field_simp
    rw [e, mul_min_of_nonneg _ _ hζ.le, mul_div_cancel₀ _ hζ.ne', mul_comm ζ Λ]
  rw [h, ENNReal.ofReal_min, ENNReal.ofReal_natCast]

/-- The same-cluster term of the capped test is at most `Λζ` times the capped closure mark. -/
theorem same_le_cap {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Λ : ℝ) (hΛ : 0 < Λ) (hζ : 0 < zetaReal L β) (U : Finset Site) (x y : Site) :
    ∫⁻ ω in {ω | y ∈ clusterOff U ω x},
        ((clusterOff U ω x).encard : ℝ≥0∞) * (((clusterOff U ω x).encard : ℝ≥0∞) *
          min ((clusterOff U ω x).encard : ℝ≥0∞) (ENNReal.ofReal (Λ * zetaReal L β)))
        ∂percolationMeasure L β ≤
      ENNReal.ofReal (Λ * zetaReal L β) *
        ∫⁻ ω in {ω | y ∈ clusterOff U ω x},
          finLift (fun A : Finset Site => ∑ _u ∈ A, ∑ _v ∈ A,
            ((Real.toNNReal (min (normalizedVolume L β A) Λ / Λ) : ℝ≥0) : ℝ≥0∞))
            (clusterOff U ω x) ∂percolationMeasure L β := by
  classical
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure; infer_instance
  set μ := percolationMeasure L β with hμ
  have hMx : ∫⁻ ω, ((clusterOff U ω x).encard : ℝ≥0∞) ∂μ ≠ ⊤ := by
    have := Auxiliary47.offMoment_lt_top hβ U 1 x
    unfold offMoment at this
    simpa using this.ne
  have hfx : ∀ᵐ ω ∂μ, ((clusterOff U ω x).encard : ℝ≥0∞) < ⊤ :=
    ae_lt_top (measurable_volume U x) hMx
  have hSm : MeasurableSet {ω : Config | y ∈ clusterOff U ω x} :=
    (Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem y)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hSm,
    ← lintegral_indicator hSm]
  refine lintegral_mono_ae (hfx.mono fun ω hω => ?_)
  by_cases hωS : ω ∈ {ω : Config | y ∈ clusterOff U ω x}
  · rw [Set.indicator_of_mem hωS, Set.indicator_of_mem hωS]
    have hfin : (clusterOff U ω x).Finite := by
      rw [← Set.encard_lt_top_iff]
      exact_mod_cast hω
    have hK : clusterOff U ω x = ↑hfin.toFinset := (hfin.coe_toFinset).symm
    rw [hK, finLift_coe]
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.sum_const,
      nsmul_eq_mul]
    rw [Auxiliary703.normalizedVolume_coe, ← cap_key Λ _ hΛ hζ]
    exact le_of_eq (by ring)
  · rw [Set.indicator_of_notMem hωS, Set.indicator_of_notMem hωS]

theorem interaction_support_finite (L : ℕ) (b : Site) :
    {x : Site | interaction L (x - b) ≠ 0}.Finite := by
  have hfin : ((fun z : Site => z + b) ''
      (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-(L : ℤ)) L)).Finite :=
    (Set.Finite.pi fun _ => Set.finite_Icc _ _).image _
  refine hfin.subset fun x hx => ?_
  refine ⟨x - b, ?_, sub_add_cancel x b⟩
  intro i _
  have h : (x - b ≠ 0 ∧ ∀ j, |(x - b) j| ≤ (L : ℤ)) := by
    by_contra h
    exact hx (by simp only [interaction, h, ite_false])
  exact abs_le.mp (h.2 i)

theorem summable_of_finite_site {F : Finset Site} {s : Set Site} (hs : s.Finite)
    (f : {x : Site // x ∉ F} → ℝ) (hf : ∀ x, f x ≠ 0 → x.val ∈ s) : Summable f := by
  have hfin : (Subtype.val ⁻¹' s : Set {x : Site // x ∉ F}).Finite :=
    hs.preimage Subtype.val_injective.injOn
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx => ?_
  by_contra h
  exact hx (by simpa using hf x h)

theorem contactSum_add (L : ℕ) (U : Finset Site) (b c : Site) (f g h : Site → Site → ℝ)
    (hfg : ∀ x y, x ∉ U → y ∉ U → h x y = f x y + g x y) :
    F18.contactSum L U b c h = F18.contactSum L U b c f + F18.contactSum L U b c g := by
  unfold F18.contactSum
  have hin : ∀ (x : {x : Site // x ∉ U}) (k : Site → Site → ℝ),
      Summable (fun y : {y : Site // y ∉ U} =>
        interaction L (x.val - b) * interaction L (y.val - c) * k x.val y.val) := fun x k =>
    summable_of_finite_site (interaction_support_finite L c) _ (fun y hy => by
      by_contra h0
      apply hy
      have h1 : interaction L (y.val - c) = 0 := not_not.mp h0
      rw [h1]; ring)
  have hout : ∀ k : Site → Site → ℝ, Summable (fun x : {x : Site // x ∉ U} =>
      ∑' y : {y : Site // y ∉ U},
        interaction L (x.val - b) * interaction L (y.val - c) * k x.val y.val) := fun k =>
    summable_of_finite_site (interaction_support_finite L b) _ (fun x hx => by
      by_contra h0
      apply hx
      have h1 : interaction L (x.val - b) = 0 := not_not.mp h0
      simp [h1])
  rw [← (hout f).tsum_add (hout g)]
  refine tsum_congr fun x => ?_
  rw [← (hin x f).tsum_add (hin x g)]
  refine tsum_congr fun y => ?_
  rw [hfg x.val y.val x.2 y.2]
  ring

theorem cap_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (U : Finset Site) (y : Site) :
    ∫⁻ ω, (fun a : ℝ≥0∞ => a * min a c) ((clusterOff U ω y).encard : ℝ≥0∞)
      ∂percolationMeasure L β < ⊤ :=
  lintegral_lt_top_of_le_mul hβ U y (fun a : ℝ≥0∞ => a * min a c) c hc fun _ =>
    (mul_le_mul' le_rfl (min_le_right _ _)).trans_eq (mul_comm _ _)

theorem tail_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (c : ℝ≥0∞) (U : Finset Site) (y : Site) :
    ∫⁻ ω, (fun a : ℝ≥0∞ => a * (a - c)) ((clusterOff U ω y).encard : ℝ≥0∞)
      ∂percolationMeasure L β < ⊤ :=
  lintegral_lt_top_of_le_sq hβ U y (fun a : ℝ≥0∞ => a * (a - c)) fun a => by
    rw [sq]
    exact mul_le_mul' le_rfl tsub_le_self

/-- The deficit of the squared volume is the sum of the two split deficits. -/
theorem offDeficit_split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (U : Finset Site) (x y : Site) (hx : x ∉ U) :
    offDeficit L β U 1 2 x y =
      ((offMoment L β U 1 x).toReal *
          (∫⁻ ω, (fun a : ℝ≥0∞ => a * min a c) ((clusterOff U ω y).encard : ℝ≥0∞)
            ∂percolationMeasure L β).toReal -
        (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
          ((clusterOff U ω x).encard : ℝ≥0∞) *
            (fun a : ℝ≥0∞ => a * min a c) ((clusterOff U ω y).encard : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) +
      ((offMoment L β U 1 x).toReal *
          (∫⁻ ω, (fun a : ℝ≥0∞ => a * (a - c)) ((clusterOff U ω y).encard : ℝ≥0∞)
            ∂percolationMeasure L β).toReal -
        (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
          ((clusterOff U ω x).encard : ℝ≥0∞) *
            (fun a : ℝ≥0∞ => a * (a - c)) ((clusterOff U ω y).encard : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) := by
  have hf1 := cap_finite hβ c hc U y
  have hf2 := tail_finite hβ c U y
  obtain ⟨hI1, -⟩ := deficit_nonneg hβ hcond U x y hx _ (hcap_mono c) hf1
  obtain ⟨hI2, -⟩ := deficit_nonneg hβ hcond U x y hx _ (htail_mono c) hf2
  have m1 := measurable_volume_comp _ (hcap_mono c).measurable U y
  have m2 := measurable_volume_comp _ (htail_mono c).measurable U y
  have e1 : offMoment L β U 2 y =
      (∫⁻ ω, (fun a : ℝ≥0∞ => a * min a c) ((clusterOff U ω y).encard : ℝ≥0∞)
        ∂percolationMeasure L β) +
      ∫⁻ ω, (fun a : ℝ≥0∞ => a * (a - c)) ((clusterOff U ω y).encard : ℝ≥0∞)
        ∂percolationMeasure L β := by
    unfold offMoment
    rw [← lintegral_add_left m1]
    exact lintegral_congr fun ω => sq_split c _
  have e2 : (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) ^ 1 * ((clusterOff U ω y).encard : ℝ≥0∞) ^ 2
          ∂percolationMeasure L β) =
      (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) *
          (fun a : ℝ≥0∞ => a * min a c) ((clusterOff U ω y).encard : ℝ≥0∞)
          ∂percolationMeasure L β) +
      ∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
        ((clusterOff U ω x).encard : ℝ≥0∞) *
          (fun a : ℝ≥0∞ => a * (a - c)) ((clusterOff U ω y).encard : ℝ≥0∞)
          ∂percolationMeasure L β := by
    rw [← lintegral_add_left (f := fun ω => ((clusterOff U ω x).encard : ℝ≥0∞) *
      (fun a : ℝ≥0∞ => a * min a c) ((clusterOff U ω y).encard : ℝ≥0∞))
      ((measurable_volume U x).mul m1)]
    refine lintegral_congr fun ω => ?_
    simp only [pow_one]
    rw [sq_split c, mul_add]
  have hI1' := hI1.ne
  have hI2' := hI2.ne
  have hH1 := hf1.ne
  have hH2 := hf2.ne
  unfold offDeficit
  rw [e1, e2, ENNReal.toReal_add hH1 hH2, ENNReal.toReal_add hI1' hI2']
  ring

theorem ofReal_tsum_le_tsum_ofReal {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]
    exact bot_le

theorem offDeficit_split' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (U : Finset Site) (x y : Site) (hx : x ∉ U) :
    offDeficit L β U 1 2 x y =
      deficitFn L β (fun a : ℝ≥0∞ => a * min a c) U x y +
        deficitFn L β (fun a : ℝ≥0∞ => a * (a - c)) U x y :=
  offDeficit_split hβ hcond c hc U x y hx

theorem contactSum_nonneg (L : ℕ) (U : Finset Site) (b c : Site) (f : Site → Site → ℝ)
    (hf : ∀ x y, x ∉ U → y ∉ U → 0 ≤ f x y) : 0 ≤ F18.contactSum L U b c f :=
  tsum_nonneg fun x => tsum_nonneg fun y =>
    mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
      (hf _ _ x.2 y.2)

theorem seedClockSum_add {α : Type*} [MeasurableSpace α] (L : ℕ) (β : ℝ≥0)
    (k k1 k2 : Finset Site → Finset Bond → Site → Site → ℕ → Measure α)
    (h : ∀ F E b c N, k F E b c N = k1 F E b c N + k2 F E b c N) :
    F18.seedClockSum L β k = F18.seedClockSum L β k1 + F18.seedClockSum L β k2 := by
  unfold F18.seedClockSum
  rw [Measure.sum_add_sum]
  congr 1
  funext F
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Measure.sum_add_sum]
  congr 1
  funext N
  rw [h, smul_add]

theorem clockMuK_split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    clockMuK L β =
      F18.seedClockSum L β (fun U _ b c' N =>
        ENNReal.ofReal (F18.contactSum L U b c'
          (deficitFn L β (fun a : ℝ≥0∞ => a * min a c) U)) • Measure.dirac N) +
      F18.seedClockSum L β (fun U _ b c' N =>
        ENNReal.ofReal (F18.contactSum L U b c'
          (deficitFn L β (fun a : ℝ≥0∞ => a * (a - c)) U)) • Measure.dirac N) := by
  unfold clockMuK
  refine seedClockSum_add L β _ _ _ fun F E b c' N => ?_
  have hsum : F18.contactSum L F b c' (offDeficit L β F 1 2) =
      F18.contactSum L F b c' (deficitFn L β (fun a : ℝ≥0∞ => a * min a c) F) +
        F18.contactSum L F b c' (deficitFn L β (fun a : ℝ≥0∞ => a * (a - c)) F) :=
    contactSum_add L F b c' _ _ _ fun x y hx _ => offDeficit_split' hβ hcond c hc F x y hx
  have h1 := contactSum_nonneg L F b c' (deficitFn L β (fun a : ℝ≥0∞ => a * min a c) F)
    fun x y hx _ => (deficit_nonneg hβ hcond F x y hx _ (hcap_mono c) (cap_finite hβ c hc F y)).2
  have h2 := contactSum_nonneg L F b c' (deficitFn L β (fun a : ℝ≥0∞ => a * (a - c)) F)
    fun x y hx _ => (deficit_nonneg hβ hcond F x y hx _ (htail_mono c) (tail_finite hβ c F y)).2
  change ENNReal.ofReal (F18.contactSum L F b c' (offDeficit L β F 1 2)) • Measure.dirac N = _
  rw [hsum, ENNReal.ofReal_add h1 h2, add_smul]

/-- The same-cluster closure of the capped deficit. -/
theorem contactSum_cap_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (Λ : ℝ) (hΛ : 0 < Λ) (hζ : 0 < zetaReal L β) (F : Finset Site) (b c : Site) :
    ENNReal.ofReal (F18.contactSum L F b c
        (deficitFn L β (fun a : ℝ≥0∞ => a * min a (ENNReal.ofReal (Λ * zetaReal L β))) F)) ≤
      ENNReal.ofReal (Λ * zetaReal L β) *
        ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
          ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
            ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
              finLift (fun A : Finset Site => ∑ _u ∈ A, ∑ _v ∈ A,
                ((Real.toNNReal (min (normalizedVolume L β A) Λ / Λ) : ℝ≥0) : ℝ≥0∞))
                (clusterOff F ω x) ∂percolationMeasure L β := by
  set cc := ENNReal.ofReal (Λ * zetaReal L β) with hcc
  have hccT : cc ≠ ⊤ := ENNReal.ofReal_ne_top
  set D := deficitFn L β (fun a : ℝ≥0∞ => a * min a cc) F with hD
  have hdef : ∀ x y : Site, x ∉ F → y ∉ F →
      (∫⁻ ω in {ω | clusterOff F ω x ≠ clusterOff F ω y},
        ((clusterOff F ω x).encard : ℝ≥0∞) *
          (fun a : ℝ≥0∞ => a * min a cc) ((clusterOff F ω y).encard : ℝ≥0∞)
            ∂percolationMeasure L β) < ⊤ ∧ 0 ≤ D x y := fun x y hx _ =>
    deficit_nonneg hβ hcond F x y hx _ (hcap_mono cc) (cap_finite hβ cc hccT F y)
  have hbound : ∀ x y : Site, x ∉ F → y ∉ F → ENNReal.ofReal (D x y) ≤
      cc * ∫⁻ ω in {ω | y ∈ clusterOff F ω x},
        finLift (fun A : Finset Site => ∑ _u ∈ A, ∑ _v ∈ A,
          ((Real.toNNReal (min (normalizedVolume L β A) Λ / Λ) : ℝ≥0) : ℝ≥0∞))
          (clusterOff F ω x) ∂percolationMeasure L β := by
    intro x y hx hy
    have h1 := deficit_le_same hβ F x y hx hy (fun a : ℝ≥0∞ => a * min a cc) (hcap_mono cc) cc hccT
      (fun a => (mul_le_mul' le_rfl (min_le_right _ _)).trans_eq (mul_comm _ _)) (hdef x y hx hy).1.ne
    exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_toReal_le.trans
      (same_le_cap hβ Λ hΛ hζ F x y))
  have hJ : ∀ (x y : {x : Site // x ∉ F}), 0 ≤ interaction L (x.val - b) *
      interaction L (y.val - c) :=
    fun x y => mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
  have hnn : ∀ (x y : {x : Site // x ∉ F}),
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) * D x.val y.val := fun x y =>
    mul_nonneg (hJ x y) (hdef _ _ x.2 y.2).2
  unfold F18.contactSum
  calc _ ≤ ∑' x : {x : Site // x ∉ F}, ENNReal.ofReal (∑' y : {y : Site // y ∉ F},
          interaction L (x.val - b) * interaction L (y.val - c) * D x.val y.val) :=
        ofReal_tsum_le_tsum_ofReal _ fun x => tsum_nonneg fun y => hnn x y
    _ ≤ ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F}, ENNReal.ofReal
          (interaction L (x.val - b) * interaction L (y.val - c) * D x.val y.val) :=
        tsum_le_tsum fun x => ofReal_tsum_le_tsum_ofReal _ fun y => hnn x y
    _ ≤ ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
          cc * (ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
            ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
              finLift (fun A : Finset Site => ∑ _u ∈ A, ∑ _v ∈ A,
                ((Real.toNNReal (min (normalizedVolume L β A) Λ / Λ) : ℝ≥0) : ℝ≥0∞))
                (clusterOff F ω x) ∂percolationMeasure L β) := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        rw [ENNReal.ofReal_mul (hJ x y)]
        calc _ ≤ ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (cc * ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
                finLift (fun A : Finset Site => ∑ _u ∈ A, ∑ _v ∈ A,
                  ((Real.toNNReal (min (normalizedVolume L β A) Λ / Λ) : ℝ≥0) : ℝ≥0∞))
                  (clusterOff F ω x) ∂percolationMeasure L β) := by
              gcongr
              exact hbound x.val y.val x.2 y.2
          _ = _ := by ring
    _ = cc * ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
          ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
            ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
              finLift (fun A : Finset Site => ∑ _u ∈ A, ∑ _v ∈ A,
                ((Real.toNNReal (min (normalizedVolume L β A) Λ / Λ) : ℝ≥0) : ℝ≥0∞))
                (clusterOff F ω x) ∂percolationMeasure L β := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_left]

theorem closure_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (Λ : ℝ) (hΛ : 0 < Λ) (hζ : 0 < zetaReal L β) (hU : 0 < cycleUnitU L β 2)
    (φ : ℕ → ℝ≥0∞) :
    (∫⁻ N, φ N ∂(F18.seedClockSum L β fun U _ b c N =>
        ENNReal.ofReal (F18.contactSum L U b c
          (deficitFn L β (fun a : ℝ≥0∞ => a * min a (ENNReal.ofReal (Λ * zetaReal L β))) U)) •
          Measure.dirac N)) / ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β) ≤
      ENNReal.ofReal Λ * ∫⁻ N, φ N ∂(F18.seedClockSum L β fun U _ b c N =>
        let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
          ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
            (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
              finLift (fun A : Finset Site => ∑ _u ∈ A, ∑ _v ∈ A,
                ((Real.toNNReal (min (normalizedVolume L β A) Λ / Λ) : ℝ≥0) : ℝ≥0∞))
                (clusterOff U ω x) ∂percolationMeasure L β)
        (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N) := by
  have hcancel : ENNReal.ofReal (cycleUnitU L β 2) * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hU.le, mul_inv_cancel₀ hU.ne', ENNReal.ofReal_one]
  refine ENNReal.div_le_of_le_mul ?_
  unfold F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  rw [mul_comm (ENNReal.ofReal Λ * _) (ENNReal.ofReal (cycleUnitU L β 2 * zetaReal L β)),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun F => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun E _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun N => ?_
  have h1 := contactSum_cap_le hβ hcond Λ hΛ hζ F b c
  set w := ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
          ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
            ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
              finLift (fun A : Finset Site => ∑ _u ∈ A, ∑ _v ∈ A,
                ((Real.toNNReal (min (normalizedVolume L β A) Λ / Λ) : ℝ≥0) : ℝ≥0∞))
                (clusterOff F ω x) ∂percolationMeasure L β with hw
  set m := F18.seedClockMass L β F E b c N
  calc m * (ENNReal.ofReal (F18.contactSum L F b c
        (deficitFn L β (fun a : ℝ≥0∞ => a * min a (ENNReal.ofReal (Λ * zetaReal L β))) F)) * φ N)
      ≤ m * ((ENNReal.ofReal (Λ * zetaReal L β) * w) * φ N) := by gcongr
    _ = (ENNReal.ofReal (cycleUnitU L β 2) * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) *
          (m * ((ENNReal.ofReal (Λ * zetaReal L β) * w) * φ N)) := by
        rw [hcancel, one_mul]
    _ = _ := by
        rw [ENNReal.ofReal_mul hU.le, ENNReal.ofReal_mul hΛ.le]
        ring

end Auxiliary701

open Auxiliary701 in
theorem clock_exterior_volume_increasing_cap_split_of_inputs
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ Λ : ℝ, 1 ≤ Λ →
        let ζ := zetaReal L β
        let capSize := ENNReal.ofReal (Λ * ζ)
        let hcap (a : ℝ≥0∞) := a * min a capSize
        let htail (a : ℝ≥0∞) := a * (a - capSize)
        let volume (U : Finset Site) (ω : Bond → Bool) (x : Site) :=
          ((clusterOff U ω x).encard : ℝ≥0∞)
        let deficit (h : ℝ≥0∞ → ℝ≥0∞) (U : Finset Site) (x y : Site) :=
          (offMoment L β U 1 x).toReal *
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β).toReal -
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β).toReal
        let μ (h : ℝ≥0∞ → ℝ≥0∞) := F18.seedClockSum L β fun U _ b c N =>
          ENNReal.ofReal (F18.contactSum L U b c (deficit h U)) • Measure.dirac N
        let cap (A : Finset Site) (_ _ : Site) :=
          Real.toNNReal (min (normalizedVolume L β A) Λ / Λ)
        let capClosure := F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
        0 < ζ ∧ 0 < cycleUnitU L β 2 ∧
        Monotone hcap ∧ Monotone htail ∧
        (∀ a : ℕ, (a : ℝ≥0∞) ^ 2 = hcap a + htail a) ∧
        (∀ (U : Finset Site) (x y : Site), x ∉ U → y ∉ U →
          offMoment L β U 1 x < ⊤ ∧
          (∀ h ∈ [hcap, htail],
            (∫⁻ ω, h (volume U ω y) ∂percolationMeasure L β) < ⊤ ∧
            (∫⁻ ω in {ω | clusterOff U ω x ≠ clusterOff U ω y},
              volume U ω x * h (volume U ω y) ∂percolationMeasure L β) < ⊤ ∧
            0 ≤ deficit h U x y)) ∧
        clockMuK L β = μ hcap + μ htail ∧
        (∀ φ : ℕ → ℝ≥0∞,
          (∫⁻ N, φ N ∂μ hcap) / ENNReal.ofReal (cycleUnitU L β 2 * ζ) ≤
            ENNReal.ofReal Λ * (∫⁻ N, φ N ∂capClosure)) ∧
        (∀ A : Finset Site, let Z := normalizedVolume L β A
          Λ * (Z ^ 2 * min Z Λ / Λ) ≤ Z ^ 3) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 3)) ≤
          ENNReal.ofReal C := by
  obtain ⟨C, hC, L₁, hL₁⟩ :=
    h_stopped_normalized_volume_moments 4 δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  refine ⟨C, hC, max L₁ 1, fun L hL T hE hS β hβ hs hT Λ hΛ => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLL : L₁ ≤ L := le_trans (le_max_left _ _) hL
  obtain ⟨-, hζ, hU⟩ := Auxiliary703.stopped_pos hL1 hE hβ hs hT
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hcond : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E) :=
    fun A x E hE => h_cluster_conditioning_indep L β A x E hE
  intro ζ capSize hcap htail volume deficit μ cap capClosure
  have hc : capSize ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨hζ, hU, hcap_mono capSize, htail_mono capSize, fun a => sq_split capSize _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro U x y hx hy
    refine ⟨Auxiliary47.offMoment_lt_top hβ U 1 x, ?_⟩
    intro h hh
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
    rcases hh with rfl | rfl
    · have hf := cap_finite hβ capSize hc U y
      obtain ⟨hI, hd⟩ := deficit_nonneg hβ hcond U x y hx _ (hcap_mono capSize) hf
      exact ⟨hf, hI, hd⟩
    · have hf := tail_finite hβ capSize U y
      obtain ⟨hI, hd⟩ := deficit_nonneg hβ hcond U x y hx _ (htail_mono capSize) hf
      exact ⟨hf, hI, hd⟩
  · exact clockMuK_split hβ hcond capSize hc
  · intro φ
    exact closure_le hβ hcond Λ hΛ0 hζ hU φ
  · intro A Z
    have hZ : 0 ≤ Z := div_nonneg ENNReal.toReal_nonneg hζ.le
    have e : Λ * (Z ^ 2 * min Z Λ / Λ) = Z ^ 2 * min Z Λ := by
      field_simp
    rw [e]
    calc Z ^ 2 * min Z Λ ≤ Z ^ 2 * Z := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg Z)
      _ = Z ^ 3 := by ring
  · obtain ⟨-, hz, hbias⟩ := hL₁ L hLL T hE β hβ hs hT 4 (by norm_num) le_rfl
    have hfun : (fun A : Set Site => ENNReal.ofReal (normalizedVolume L β A ^ 3)) =
        fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (4 - 1) := by
      funext A
      have hZ : 0 ≤ normalizedVolume L β A :=
        div_nonneg ENNReal.toReal_nonneg hζ.le
      rw [ENNReal.ofReal_pow hZ]
    rw [hfun, hbias]
    exact ENNReal.ofReal_le_ofReal hz

end Z6
