module

public import Mathlib
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import all Z6.Proofs.PhasedPathRemainderCurvatureBoundAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux

/-!
# Weighted series for the phased path remainder

A nonnegative series on lattice displacements allows a weighted mass bound to control the
physical-frequency derivatives. The Bochner integrations in the path use countable Fubini under
the same bound.
-/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

private abbrev Site := Fin 6 → ℤ

private noncomputable def aux36_weight (m : ℕ) (ξ : ℝ) (z : Site) :=
  ENNReal.ofReal ((1 + ‖latticeEuclid z‖ / ξ) ^ m)

private theorem aux36_weight_one (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (z : Site) :
    1 ≤ aux36_weight m ξ z := by
  rw [aux36_weight]
  exact ENNReal.one_le_ofReal.mpr
    (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hξ.le)))

private theorem aux36_weight_phase {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (z : Site) :
    Ctrl m ξ (fun k => F16.latticePhase k z) (aux36_weight m ξ z) := by
  apply (phase hξ m z).mono
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    (max_le (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hξ.le))
      (le_add_of_nonneg_left zero_le_one)) _

private noncomputable def aux36_mass (m : ℕ) (ξ : ℝ) (a : Site → ℝ≥0∞) :=
  ∑' z, a z * aux36_weight m ξ z

private noncomputable def aux36_series (a : Site → ℝ≥0∞) (k : Space) :=
  ∑' z, (a z).toReal * F16.latticePhase k z

private theorem aux36_tsum_ctrl {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (a : Site → ℝ≥0∞) : Ctrl m ξ (aux36_series a) (aux36_mass m ξ a) := by
  exact ctrl_sum fun z => (aux36_weight_phase (m := m) hξ z).scale (a z)

private theorem aux36_mass_one_le {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (a : Site → ℝ≥0∞) :
    ∑' z, a z ≤ aux36_mass m ξ a :=
  tsum_le_tsum fun z => le_mul_of_one_le_right zero_le (aux36_weight_one m hξ z)

private theorem aux36_series_sum {ι : Type*} {a : ι → Site → ℝ≥0∞}
    {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (h : (∑' i, aux36_mass m ξ (a i)) ≠ ⊤) (k : Space) :
    (∑' i, aux36_series (a i) k) = aux36_series (fun z => ∑' i, a i z) k := by
  have hf : (∑' i, ∑' z, a i z) ≠ ⊤ := ne_top_of_le_ne_top h
    (tsum_le_tsum fun i => aux36_mass_one_le hξ (a i))
  have he (z : Site) : (∑' i, a i z) ≠ ⊤ := ne_top_of_le_ne_top hf
    (tsum_le_tsum fun i => le_tsum (a i) z)
  have hs : Summable fun p : ι × Site => ((a p.1 p.2).toReal : ℂ) * F16.latticePhase k p.2 := by
    apply Summable.of_eNorm
    have hmass : (∑' p : ι × Site, a p.1 p.2) ≠ ⊤ :=
      (tsum_prod' (f := fun p : ι × Site => a p.1 p.2)).trans_ne hf
    refine (lt_of_le_of_lt (tsum_le_tsum fun p => ?_) hmass.lt_top).ne
    rw [eNorm_mul, show ‖F16.latticePhase k p.2‖ₑ = 1 by
      rw [← ofReal_norm]; simp [F16.latticePhase], mul_one]
    exact Auxiliary580.ecast_le _
  unfold aux36_series
  rw [← hs.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [tsum_mul_right, ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top (he z) (le_tsum (fun i => a i z) i))]
  rw [Complex.ofReal_tsum]

private theorem aux36_series_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → Site → ℝ≥0∞} {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (hm : ∀ z, Measurable fun ω => a ω z)
    (h : (∫⁻ ω, aux36_mass m ξ (a ω) ∂μ) ≠ ⊤) (k : Space) :
    (∫ ω, aux36_series (a ω) k ∂μ) = aux36_series (fun z => ∫⁻ ω, a ω z ∂μ) k := by
  have hF : (∑' z, ∫⁻ ω, a ω z ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun z => (hm z).aemeasurable)]
    exact ne_top_of_le_ne_top h (lintegral_mono fun ω => aux36_mass_one_le hξ (a ω))
  have hFin (z : Site) : (∫⁻ ω, a ω z ∂μ) ≠ ⊤ := (ENNReal.lt_top_of_tsum_ne_top hF z).ne
  unfold aux36_series
  rw [integral_tsum (f := fun (z : Site) (ω : α) => ((a ω z).toReal : ℂ) * F16.latticePhase k z)
    (fun z => ((Complex.measurable_ofReal.comp
      ((hm z).ennreal_toReal)).mul_const _).aestronglyMeasurable)]
  · refine tsum_congr fun z => ?_
    rw [integral_mul_const, integral_complex_ofReal,
      integral_toReal (hm z).aemeasurable (ae_lt_top (hm z) (hFin z))]
  · refine ne_top_of_le_ne_top hF (tsum_le_tsum fun z => lintegral_mono fun ω => ?_)
    rw [eNorm_mul, show ‖F16.latticePhase k z‖ₑ = 1 by
      rw [← ofReal_norm]; simp [F16.latticePhase], mul_one]
    exact Auxiliary580.ecast_le _

private structure aux36_Form {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (ξ : ℝ)
    (f : Ω → Space → ℂ) (b : Ω → ℝ≥0∞) where
  coefficient : Ω → Site → ℝ≥0∞
  measurable_coefficient : ∀ z, Measurable fun ω => coefficient ω z
  mass_le : ∀ ω, aux36_mass m ξ (coefficient ω) ≤ b ω
  apply_eq : ∀ ω, b ω ≠ ⊤ → f ω = aux36_series (coefficient ω)

private theorem aux36_mass_tsum {ι : Type*} (a : ι → Site → ℝ≥0∞) (m : ℕ) (ξ : ℝ) :
    aux36_mass m ξ (fun z => ∑' i, a i z) = ∑' i, aux36_mass m ξ (a i) := by
  unfold aux36_mass
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]

private theorem aux36_mass_mul (a : Site → ℝ≥0∞) (m : ℕ) (ξ : ℝ) (d : ℝ≥0∞) :
    aux36_mass m ξ (fun z => d * a z) = d * aux36_mass m ξ a := by
  simp only [aux36_mass, mul_assoc, ENNReal.tsum_mul_left]

private theorem aux36_mass_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : Ω → Site → ℝ≥0∞) (ha : ∀ z, Measurable (a · z)) (m : ℕ) (ξ : ℝ) :
    aux36_mass m ξ (fun z => ∫⁻ ω, a ω z ∂μ) = ∫⁻ ω, aux36_mass m ξ (a ω) ∂μ := by
  unfold aux36_mass
  have he (z : Site) := lintegral_mul_const (μ := μ) (aux36_weight m ξ z) (ha z)
  simp_rw [← he]
  exact (lintegral_tsum (fun z => ((ha z).mul_const _).aemeasurable)).symm

private noncomputable def aux36_Form.tsum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {f : ι → Ω → Space → ℂ} {b : ι → Ω → ℝ≥0∞} (h : ∀ i, aux36_Form m ξ (f i) (b i)) :
    aux36_Form m ξ (fun ω k => ∑' i, f i ω k) (fun ω => ∑' i, b i ω) := by
  refine ⟨fun ω z => ∑' i, (h i).coefficient ω z,
    fun z => Measurable.tsum fun i => (h i).measurable_coefficient z, ?_, ?_⟩
  · intro ω
    rw [aux36_mass_tsum]
    exact tsum_le_tsum fun i => (h i).mass_le ω
  · intro ω hb
    funext k
    calc
      _ = ∑' i, aux36_series ((h i).coefficient ω) k := tsum_congr fun i =>
        congrFun ((h i).apply_eq ω (ENNReal.lt_top_of_tsum_ne_top hb i).ne) k
      _ = _ := aux36_series_sum hξ (ne_top_of_le_ne_top hb (tsum_le_tsum fun i => (h i).mass_le ω)) k

private noncomputable def aux36_Form.cast_mul {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ξ : ℝ}
    {f : Ω → Space → ℂ} {b d : Ω → ℝ≥0∞} (hd : Measurable d) (h : aux36_Form m ξ f b) :
    aux36_Form m ξ (fun ω k => ((d ω).toReal : ℂ) * f ω k) (fun ω => d ω * b ω) := by
  refine ⟨fun ω z => d ω * h.coefficient ω z, fun z => hd.mul (h.measurable_coefficient z), ?_, ?_⟩
  · intro ω
    rw [aux36_mass_mul]
    exact mul_le_mul_right (h.mass_le ω) _
  · intro ω hb
    by_cases hzero : d ω = 0
    · funext k; simp [hzero, aux36_series]
    have hb' : b ω ≠ ⊤ := by rintro e; exact hb (e ▸ ENNReal.mul_top hzero)
    rw [h.apply_eq ω hb']
    funext k
    simp only [aux36_series, ENNReal.toReal_mul, Complex.ofReal_mul, mul_assoc, tsum_mul_left]

private noncomputable def aux36_Form.of_phase {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ξ : ℝ}
    (z : Site) :
    aux36_Form m ξ (fun _ : Ω => fun k => F16.latticePhase k z) (fun _ => aux36_weight m ξ z) := by
  classical
  refine ⟨fun _ x => if x = z then 1 else 0, fun _ => measurable_const, ?_, ?_⟩
  · intro ω
    unfold aux36_mass
    rw [tsum_eq_single z (fun y hy => by simp [hy])]
    simp
  · intro ω _
    funext k
    unfold aux36_series
    rw [tsum_eq_single z (fun y hy => by simp [hy])]
    simp

private noncomputable def aux36_Form.of_const {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ξ : ℝ}
    {f : Space → ℂ} {b : ℝ≥0∞}
    (h : aux36_Form m ξ (fun _ : Unit => f) (fun _ => b)) :
    aux36_Form m ξ (fun _ : Ω => f) (fun _ => b) :=
  ⟨fun _ => h.coefficient (), fun _ => measurable_const, fun _ => h.mass_le (),
    fun _ => h.apply_eq ()⟩

private theorem aux36_Form.eval {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ξ : ℝ}
    {f : Ω → Space → ℂ} {b : Ω → ℝ≥0∞}
    (hf : aux36_Form m ξ f b) (hξ : 0 < ξ) (ω : Ω) :
    Ctrl m ξ (f ω) (b ω) := fun h => by
  rw [hf.apply_eq ω h]
  exact ((aux36_tsum_ctrl hξ (hf.coefficient ω)).mono (hf.mass_le ω)) h

private noncomputable def aux36_Form.integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {ξ : ℝ}
    {f : Ω → Space → ℂ} {b : Ω → ℝ≥0∞} (hf : aux36_Form m ξ f b)
    (hξ : 0 < ξ) (hb : Measurable b) :
    aux36_Form m ξ (fun _ : Unit => fun k => ∫ ω, f ω k ∂μ) (fun _ => ∫⁻ ω, b ω ∂μ) := by
  refine ⟨fun _ z => ∫⁻ ω, hf.coefficient ω z ∂μ, fun _ => measurable_const, ?_, ?_⟩
  · intro u
    rw [aux36_mass_integral _ hf.measurable_coefficient]
    exact lintegral_mono hf.mass_le
  · intro _ h
    have he : ∀ᵐ ω ∂μ, f ω = aux36_series (hf.coefficient ω) :=
      (ae_lt_top hb h).mono fun ω hω => hf.apply_eq ω hω.ne
    funext k
    rw [integral_congr_ae (he.mono fun ω hω => congrFun hω k)]
    exact aux36_series_integral hξ hf.measurable_coefficient
      (ne_top_of_le_ne_top h (lintegral_mono hf.mass_le)) k

private noncomputable def aux36_Form.mono {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ξ : ℝ}
    {f : Ω → Space → ℂ} {a b : Ω → ℝ≥0∞}
    (hf : aux36_Form m ξ f a) (h : ∀ ω, a ω ≤ b ω) : aux36_Form m ξ f b :=
  ⟨hf.coefficient, hf.measurable_coefficient, fun ω => (hf.mass_le ω).trans (h ω),
    fun ω hb => hf.apply_eq ω (ne_top_of_le_ne_top hb (h ω))⟩

private noncomputable def aux36_Form.finsetSum {Ω ι : Type*} [MeasurableSpace Ω]
    {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (s : Finset ι)
    {f : ι → Ω → Space → ℂ} {b : ι → Ω → ℝ≥0∞}
    (hf : ∀ i ∈ s, aux36_Form m ξ (f i) (b i)) :
    aux36_Form m ξ (fun ω k => ∑ i ∈ s, f i ω k) (fun ω => ∑ i ∈ s, b i ω) := by
  letI : Fintype s := Finset.Subtype.fintype s
  have ef (ω : Ω) (k : Space) : (∑' i : s, f i.val ω k) = ∑ i ∈ s, f i ω k := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort s (fun i => f i ω k)
  have eb (ω : Ω) : (∑' i : s, b i.val ω) = ∑ i ∈ s, b i ω := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort s (fun i => b i ω)
  simpa only [ef, eb] using aux36_Form.tsum (ι := s) hξ (fun i => hf i.val i.property)

private noncomputable def aux36_Form.indicator {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ξ : ℝ}
    {f : Ω → Space → ℂ} {b : Ω → ℝ≥0∞} {s : Set Ω} (hs : MeasurableSet s)
    (hf : aux36_Form m ξ f b) :
    aux36_Form m ξ (fun ω k => s.indicator (fun ω => f ω k) ω) (s.indicator b) := by
  refine ⟨fun ω z => s.indicator (hf.coefficient · z) ω,
    fun z => (hf.measurable_coefficient z).indicator hs, ?_, ?_⟩
  · intro ω
    by_cases h : ω ∈ s
    · simpa only [indicator_of_mem h] using hf.mass_le ω
    · simp [indicator_of_notMem h, aux36_mass]
  · intro ω hb
    by_cases h : ω ∈ s
    · simpa only [indicator_of_mem h] using hf.apply_eq ω (by simpa only [indicator_of_mem h] using hb)
    · funext k
      simp [indicator_of_notMem h, aux36_series]

private noncomputable def aux36_coeff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ξ : ℝ}
    (d : Ω → ℝ) (hd : ∀ ω, 0 ≤ d ω) (hm : Measurable d) (z : Site) :
    aux36_Form m ξ (fun ω k => F16.latticePhase k z * (d ω : ℂ))
      (fun ω => ENNReal.ofReal (d ω) * aux36_weight m ξ z) := by
  simpa only [ENNReal.toReal_ofReal (hd _), mul_comm] using
    (aux36_Form.of_phase (Ω := Ω) (m := m) (ξ := ξ) z).cast_mul hm.ennreal_ofReal

private noncomputable def aux36_deficit_cost (L : ℕ) (β : ℝ≥0) (m : ℕ) (ξ : ℝ)
    (U : Finset Site) (u v : Site) :=
  ∑' z, ∑' y, ENNReal.ofReal (vertexDeficit L β U u z v y) * aux36_weight m ξ (y - z)

private noncomputable def aux36_deficit_form {L : ℕ} {β : ℝ≥0} {m : ℕ} {ξ : ℝ}
    (hξ : 0 < ξ) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) :
    aux36_Form m ξ (fun _ : Unit => fun k =>
      ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ))
      (fun _ => aux36_deficit_cost L β m ξ U u v) :=
  aux36_Form.tsum hξ fun z => aux36_Form.tsum hξ fun y =>
    aux36_coeff (fun _ => vertexDeficit L β U u z v y) (fun _ =>
      ((exterior_deficits_nonneg_and_domain_order L β hb U U Subset.rfl).2 u z v y).1)
      measurable_const (y - z)

private noncomputable def aux36_path_budget {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0)
    (cost : Auxiliary580.T n → Site → Site → ℝ≥0∞) := Auxiliary1100.path L β cost

private theorem aux36_path_ctrl {n L m : ℕ} [NeZero n] {β : ℝ≥0} {ξ : ℝ} (hξ : 0 < ξ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (w : Auxiliary580.Config → Auxiliary659.Weight n) (hw : ∀ ω A b c, w ω A b c ≤ 1)
    (hm : ∀ A b c, Measurable fun ω => w ω A b c)
    (f : ∀ A : Auxiliary580.T n, Auxiliary580.Out (pathUnion A) → Auxiliary580.Out (pathUnion A) → Space → ℂ)
    (cost : Auxiliary580.T n → Site → Site → ℝ≥0∞)
    (hf : ∀ A u v, aux36_Form m ξ (fun _ : Unit => f A u v) (fun _ => cost A u v)) :
    Ctrl m ξ (fun k => Auxiliary659.path L β w (fun A u v => f A u v k)) (aux36_path_budget L β cost) := by
  let a (ω : Auxiliary580.Config) (A : Auxiliary580.T n) :=
    (Auxiliary580.valid A).indicator (fun _ => pathWeight L A / ((A 0).card : ℝ≥0∞)) ω
  let g (A : Auxiliary580.T n) (ω : Auxiliary580.Config) (k : Space) := Auxiliary659.total L (w ω) (fun A u v => f A u v k) A
  have hinner (A : Auxiliary580.T n) (b c : Site) :
      aux36_Form m ξ (fun _ : Auxiliary580.Config => fun k => Auxiliary659.label L b c (fun u v => f A u v k))
        (fun _ => Auxiliary1100.ct L (pathUnion A) b c (cost A)) := by
    unfold Auxiliary659.label Auxiliary1100.ct
    apply aux36_Form.tsum hξ
    intro u
    apply aux36_Form.tsum hξ
    intro v
    have hpos := mul_nonneg (Bridge.interaction_nonneg L (u.val - b)) (Bridge.interaction_nonneg L (v.val - c))
    simpa only [ENNReal.toReal_ofReal hpos, Complex.ofReal_mul] using
      ((hf A u v).of_const (Ω := Auxiliary580.Config)).cast_mul
        (d := fun _ => ENNReal.ofReal (interaction L (u.val - b) * interaction L (v.val - c)))
        measurable_const
  have hg (A : Auxiliary580.T n) : aux36_Form m ξ (g A) (fun _ => Auxiliary1100.row L cost A) := by
    unfold g Auxiliary659.total Auxiliary1100.row
    apply aux36_Form.finsetSum hξ
    intro b _
    apply aux36_Form.finsetSum hξ
    intro c _
    have he (ω : Auxiliary580.Config) : (((w ω A b c : ℝ≥0∞).toReal : ℝ) : ℂ) =
        (w ω A b c : ℂ) := by simp
    have z := (hinner A b c).cast_mul (d := fun ω => (w ω A b c : ℝ≥0∞)) (hm A b c).coe_nnreal_ennreal
    have hh := z.mono fun ω => mul_le_mul_left (ENNReal.coe_le_coe.mpr (hw ω A b c)) _
    simpa only [he] using hh
  have ha (A : Auxiliary580.T n) : Measurable (a · A) :=
    measurable_const.indicator (Auxiliary580.valid_meas A)
  let test (ω : Auxiliary580.Config) := ∑' A, a ω A * Auxiliary1100.row L cost A
  have ht : Measurable test := Measurable.tsum fun A => (ha A).mul_const _
  have hi := (aux36_Form.tsum hξ fun A => (hg A).cast_mul (ha A)).integral hξ ht
    (μ := percolationMeasure L β)
  have hE (k : Space) :
      Auxiliary659.path L β w (fun A u v => f A u v k) =
        ∫ ω, ∑' A, ((a ω A).toReal : ℂ) * g A ω k ∂percolationMeasure L β := by
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    let S := {A : Auxiliary580.T n | ω ∈ Auxiliary580.valid A}
    have hsum : (∑' A, ((a ω A).toReal : ℂ) * g A ω k) =
        ∑' A : S, ((a ω A.val).toReal : ℂ) * g A.val ω k := by
      symm
      apply tsum_subtype_eq_of_support_subset (s := S) (f := fun A => ((a ω A).toReal : ℂ) * g A ω k)
      intro A hne
      by_contra hn
      change ω ∉ Auxiliary580.valid A at hn
      exact hne (by simp [a, indicator_of_notMem hn])
    obtain ⟨K, hK⟩ := (hω 0).exists_finset_coe
    rw [hsum]
    change finLift _ (cluster ω 0) / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) = _
    rw [← hK, finLift_coe, tsum_div_const.symm]
    have hs : S = {A : Auxiliary580.T n | (fun i => (A i : Set Site)) ∈ cycleTuples n ω K} := by
      simp only [S, Auxiliary580.valid, hK, mem_ofPred_eq]
    rw [hs]
    refine tsum_congr fun A => ?_
    have ha' : ω ∈ Auxiliary580.valid A.val := by
      change (fun i => (A.val i : Set Site)) ∈ cycleTuples n ω (cluster ω 0)
      rw [← hK]
      exact A.property
    have h0 : A.val 0 = K := Finset.coe_inj.mp (ha'.2.2.trans hK.symm)
    dsimp only [a]
    rw [indicator_of_mem ha', h0, ENNReal.toReal_div, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_eq_mul_div]
  have hcost : (∫⁻ ω, test ω ∂percolationMeasure L β) ≤ aux36_path_budget L β cost := by
    rw [aux36_path_budget, Auxiliary1100.path_eq hβ]
    apply lintegral_mono
    intro ω
    let S := {A : Auxiliary580.T n | ω ∈ Auxiliary580.valid A}
    have he : test ω = ∑' A : S, a ω A.val * Auxiliary1100.row L cost A.val := by
      symm
      apply tsum_subtype_eq_of_support_subset (s := S) (f := fun A => a ω A * Auxiliary1100.row L cost A)
      intro A hne
      by_contra hn
      change ω ∉ Auxiliary580.valid A at hn
      exact hne (by simp [a, indicator_of_notMem hn])
    rw [he]
    simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro A
    have ha' : ω ∈ Auxiliary580.valid A.val := A.property
    dsimp only [a]
    rw [indicator_of_mem ha']
    have hv : Auxiliary1100.vol ω = ((A.val 0).card : ℝ≥0∞) := by
      unfold Auxiliary1100.vol
      rw [← ha'.2.2, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    rw [hv, div_eq_mul_inv]
    exact le_of_eq (by ac_rfl)
  simp_rw [hE]
  exact (hi.eval hξ ()).mono hcost

end Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
