module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.EntryWalkCriticalIntensityLowerBound
import Z6.Model.CriticalFinite
import Z6.Assembly.ChiDivergence
import Z6.Proofs.StoppedLogAmplitudeTriangularDerivativeIdentities
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Integrating the triangular derivative identities

An absolutely bounded error can be integrated by adding a positive majorant, taking limits of two
increasing primitives, then subtracting. The envelope keeps separate exponents for the scalar and
the spatial remainder.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology ContDiff RealInnerProductSpace
open scoped ComplexConjugate

namespace Z6

namespace Auxiliary2988.CorrectedLogAmplitudeCoordinatesConverge

open Set intervalIntegral

variable {a c : ℝ} {f g m : ℝ → ℝ}

/-- Uniform upper bounds on the integrals starting at the entry point. -/
def MassBound (a c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ b ∈ Ico a c, IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) ≤ B

theorem MassBound.add (hf : MassBound a c f) (hg : MassBound a c g) :
    MassBound a c (fun x => f x + g x) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A + B, fun b hb => ?_⟩
  obtain ⟨hi, hu⟩ := hA b hb
  obtain ⟨hj, hv⟩ := hB b hb
  exact ⟨hi.add hj, (integral_add hi hj).trans_le (add_le_add hu hv)⟩

theorem MassBound.scale (hf : MassBound a c f) {r : ℝ} (hr : 0 ≤ r) :
    MassBound a c (fun x => r * f x) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨r * A, fun b hb => ?_⟩
  obtain ⟨hi, hu⟩ := hA b hb
  exact ⟨hi.const_mul r, (intervalIntegral.integral_const_mul r f).trans_le (mul_le_mul_of_nonneg_left hu hr)⟩

private theorem eventually_ge_nhdsWithin (h : a < c) : ∀ᶠ b in 𝓝[<] c, a ≤ b :=
  (eventually_ge_nhds h).filter_mono nhdsWithin_le_nhds

theorem MassBound.limit (hf : MassBound a c f) (hac : a < c)
    (hn : ∀ x ∈ Ico a c, 0 ≤ f x) :
    ∃ A : ℝ, Tendsto (fun b => ∫ x in a..b, f x) (𝓝[<] c) (𝓝 A) := by
  obtain ⟨B, hB⟩ := hf
  let F (b : ℝ) := ∫ x in a..b, f x
  have hu : BddAbove (F '' Ico a c) := ⟨B, by
    rintro _ ⟨b, hb, rfl⟩
    exact (hB b hb).2⟩
  have hne := (nonempty_Ico.mpr hac).image F
  have he : ∀ᶠ b in 𝓝[<] c, b ∈ Ico a c :=
    (eventually_ge_nhdsWithin hac).and self_mem_nhdsWithin
  refine ⟨sSup (F '' Ico a c), tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨_, ⟨b, hb, rfl⟩, hby⟩ := exists_lt_of_lt_csSup hne hy
    filter_upwards [he, eventually_ge_nhdsWithin hb.2] with t ht hbt
    have hi := (hB b hb).1
    have hj := hi.symm.trans (hB t ht).1
    refine hby.trans_le ?_
    unfold F
    rw [← integral_add_adjacent_intervals hi hj]
    exact le_add_of_nonneg_right (integral_nonneg hbt fun x hx =>
      hn x ⟨hb.1.trans hx.1, hx.2.trans_lt ht.2⟩)
  · filter_upwards [he] with b hb
    exact lt_of_le_of_lt (le_csSup hu (mem_image_of_mem F hb)) hy

theorem limit_of_deriv (hac : a < c) (hf : ∀ x ∈ Ico a c, DifferentiableAt ℝ f x)
    (hg : ∀ b ∈ Ico a c, IntervalIntegrable g volume a b)
    {J : ℝ} (hj : Tendsto (fun b => ∫ x in a..b, g x) (𝓝[<] c) (𝓝 J))
    (hm : MassBound a c m) (he : ∀ x ∈ Ico a c, |deriv f x - g x| ≤ m x) :
    ∃ l : ℝ, Tendsto f (𝓝[<] c) (𝓝 l) := by
  let r (x : ℝ) := deriv f x - g x
  have hi (b) (hb : b ∈ Ico a c) : IntervalIntegrable r volume a b := by
    obtain ⟨_, h⟩ := hm
    refine (h b hb).1.mono_fun' ?_ ?_
    · rw [uIoc_of_le hb.1]
      exact (measurable_deriv f).aestronglyMeasurable.sub (hg b hb).1.aestronglyMeasurable
    · rw [uIoc_of_le hb.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (Real.norm_eq_abs _).trans_le (he x ⟨hx.1.le, hx.2.trans_lt hb.2⟩)
  have hr : MassBound a c r := by
    obtain ⟨B, hB⟩ := hm
    refine ⟨B, fun b hb => ⟨hi b hb, ?_⟩⟩
    refine (integral_mono_on hb.1 (hi b hb) (hB b hb).1 ?_).trans (hB b hb).2
    exact fun x hx => (abs_le.mp (he x ⟨hx.1, hx.2.trans_lt hb.2⟩)).2
  obtain ⟨A, hA⟩ := hm.limit hac fun x hx => (abs_nonneg _).trans (he x hx)
  obtain ⟨B, hB⟩ := (hm.add hr).limit hac fun x hx =>
    by rw [add_comm]; exact neg_le_iff_add_nonneg.mp (abs_le.mp (he x hx)).1
  refine ⟨B - A + J + f a, (((hB.sub hA).add hj).add_const (f a)).congr' ?_⟩
  filter_upwards [eventually_ge_nhdsWithin hac, self_mem_nhdsWithin] with b hab hbc
  have hb : b ∈ Ico a c := ⟨hab, hbc⟩
  obtain ⟨_, h⟩ := hm
  have hd : IntervalIntegrable (deriv f) volume a b := by
    simpa only [r, Pi.add_def, sub_add_cancel] using (hi b hb).add (hg b hb)
  rw [integral_add (h b hb).1 (hi b hb)]
  unfold r
  rw [integral_sub hd (hg b hb), integral_deriv_eq_sub _ hd]
  · ring
  · rw [uIcc_of_le hab]
    exact fun x hx => hf x ⟨hx.1, hx.2.trans_lt hb.2⟩

variable {L : ℕ}

theorem subcritical (hL : 1 ≤ L) (ha : 0 ≤ a) {x : ℝ}
    (hx : x ∈ Ico a (criticalIntensity L).toReal) :
    ENNReal.ofReal x < criticalIntensity L :=
  ((Auxiliary774.mem_carrier_iff hL).mp ⟨ha.trans hx.1, hx.2⟩).2

theorem after_entry (hL : 1 ≤ L) (ha : 0 ≤ a) (ht : flowTime L a = entryS0 L)
    {x : ℝ} (hx : x ∈ Ico a (criticalIntensity L).toReal) :
    entryS0 L ≤ flowTime L x :=
  ht.ge.trans (Auxiliary774.flowTime_le_of_le hL ha hx.1 (subcritical hL ha hx))

theorem h_mass (hL : 1 ≤ L) (ha : 0 ≤ a) (ht : flowTime L a = entryS0 L)
    (hi : IntegrableOn f {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧
      entryS0 L ≤ flowTime L b}) :
    MassBound a (criticalIntensity L).toReal f := by
  let I := Ico a (criticalIntensity L).toReal
  have h : IntegrableOn f I := hi.mono_set fun x hx =>
    ⟨ha.trans hx.1, subcritical hL ha hx, after_entry hL ha ht hx⟩
  refine ⟨∫ x in I, |f x|, fun b hb => ?_⟩
  have hs : Ioc a b ⊆ I := fun _ hx => ⟨hx.1.le, hx.2.trans_lt hb.2⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).2 (h.mono_set hs), ?_⟩
  refine (le_abs_self _).trans ((abs_integral_le_integral_abs hb.1).trans ?_)
  rw [integral_of_le hb.1]
  exact setIntegral_mono_set h.abs (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ hx => hs hx)

theorem clock_limit (hL : 1 ≤ L) (ha : 0 ≤ a) (ht : flowTime L a = entryS0 L)
    (hac : a < (criticalIntensity L).toReal) (d : ℝ≥0 → ℝ) {J : ℝ}
    (hj : Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t d) atTop (𝓝 J))
    (k : ℝ) :
    Tendsto (fun b => ∫ x in a..b, k * (flowLambda L x * d x.toNNReal *
      (flowG L x * chiReal L x))) (𝓝[<] (criticalIntensity L).toReal) (𝓝 (k * J)) := by
  have htend := Real.tendsto_log_atTop.comp (chi_divergence hL).2.2
  refine ((hj.comp htend).const_mul k).congr' ?_
  filter_upwards [eventually_ge_nhdsWithin hac, self_mem_nhdsWithin] with b h1 h2
  change k * F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) d = _
  rw [← ht, Auxiliary774.wti_eq_integral hL d ha h1 (subcritical hL ha ⟨h1, h2⟩),
    intervalIntegral.integral_const_mul]

theorem power_mass (hL : 1 ≤ L) (ha : 0 ≤ a) (e : ℝ)
    (hpos : ∀ x ∈ Ico a (criticalIntensity L).toReal, 0 < flowLambda L x)
    (hi : ∀ b ∈ Ico a (criticalIntensity L).toReal,
      IntervalIntegrable (fun x => flowLambda L x ^ (1 + e) * (flowG L x * chiReal L x))
        volume a b ∧
      F18.weightedTimeIntegral L (flowTime L a) (flowTime L b)
        (fun u => flowLambda L u ^ e) ≤ flowLambda L a ^ e / (10 * e)) :
    MassBound a (criticalIntensity L).toReal
      (fun x => flowLambda L x ^ (1 + e) * (flowG L x * chiReal L x)) := by
  refine ⟨flowLambda L a ^ e / (10 * e), fun b hb => ⟨(hi b hb).1, ?_⟩⟩
  have h := (hi b hb).2
  rw [Auxiliary774.wti_eq_integral hL _ ha hb.1 (subcritical hL ha hb)] at h
  refine le_trans (le_of_eq (integral_congr ?_)) h
  rw [uIcc_of_le hb.1]
  intro x hx
  dsimp only
  rw [Real.coe_toNNReal _ (ha.trans hx.1),
    Real.rpow_add (hpos x ⟨hx.1, hx.2.trans_lt hb.2⟩), Real.rpow_one]

/-- Envelope for the three right hand sides after moving the conditionally
convergent terms to the left. The variables A and B bound the scalar and spatial
residues, respectively. -/
theorem triangular {l h d x g v u rg rv rs A B G V S : ℝ}
    (hl : 0 < l) (hrate : |g| + |v| + |u| ≤ 10 * l)
    (ha : |rg| + |rv| ≤ A) (hb : |rs| ≤ B)
    (hg : G = -2 * l * h + rg)
    (hv : V = -6 * l * (h + d) + rv + 2 * rg - g * v - v ^ 2 / 3)
    (hs : S = -2 * l * x + rs + rg / 6 - g * u - u ^ 2) :
    let E := 6 * (l * |h|) + 2 * A + B + 200 * l ^ 2
    |G - 0 * (l * 0)| ≤ E ∧ |V - -6 * (l * d)| ≤ E ∧ |S - -2 * (l * x)| ≤ E := by
  intro E
  have hn := mul_nonneg hl.le (abs_nonneg h)
  have hh := abs_le.mp (show |l * h| ≤ l * |h| by rw [abs_mul, abs_of_pos hl])
  have quad (z : ℝ) (hz : |z| ≤ 10 * l) :
      -(100 * l ^ 2) ≤ g * z ∧ g * z ≤ 100 * l ^ 2 ∧ z ^ 2 ≤ 100 * l ^ 2 := by
    have hg' : |g| ≤ 10 * l := by linarith only [hrate, abs_nonneg v, abs_nonneg u]
    have hgz : |g * z| ≤ 100 * l ^ 2 := by
      rw [abs_mul, show 100 * l ^ 2 = 10 * l * (10 * l) by ring]
      exact mul_le_mul hg' hz (abs_nonneg _) (by positivity)
    exact ⟨(abs_le.mp hgz).1, (abs_le.mp hgz).2, by nlinarith [sq_abs z, abs_nonneg z]⟩
  have qv := quad v (by linarith only [hrate, abs_nonneg g, abs_nonneg u])
  have qu := quad u (by linarith only [hrate, abs_nonneg g, abs_nonneg v])
  have h1 := abs_le.mp (le_refl |rg|)
  have h2 := abs_le.mp (le_refl |rv|)
  have h3 := abs_le.mp hb
  unfold E
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [hg, hv, hs, ha, h1, h2, h3, qv, qu, hn, hh, sq_nonneg l, sq_nonneg u,
      sq_nonneg v]

theorem one_limit (hL : 1 ≤ L) (ha : 0 < a) (ht : flowTime L a = entryS0 L)
    (hac : a < (criticalIntensity L).toReal) (d : ℝ≥0 → ℝ) (k : ℝ)
    (hi : ∀ b ∈ Ico a (criticalIntensity L).toReal,
      IntervalIntegrable (fun x => flowLambda L x * d x.toNNReal *
        (flowG L x * chiReal L x)) volume a b)
    {J : ℝ} (hj : Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t d) atTop (𝓝 J))
    (hm : MassBound a (criticalIntensity L).toReal
      (fun b => m b * (flowG L b * chiReal L b)))
    (he : ∀ x ∈ Ico a (criticalIntensity L).toReal,
      DifferentiableWithinAt ℝ f (Ici 0) x ∧
      |timeDeriv L f x - k * (flowLambda L x * d x.toNNReal)| ≤ m x) :
    ∃ l : ℝ, Tendsto f (𝓝[<] (criticalIntensity L).toReal) (𝓝 l) := by
  refine limit_of_deriv hac (fun x hx =>
    (he x hx).1.differentiableAt (Ici_mem_nhds (ha.trans_le hx.1)))
    (fun b hb => (hi b hb).const_mul k) (clock_limit hL ha.le ht hac d hj k) hm ?_
  intro x hx
  have hc := subcritical hL ha.le hx
  have hpos := ha.trans_le hx.1
  have hJ := mul_pos (Auxiliary774.flowG_pos' hL hpos.le hc) (chiReal_pos hc)
  have h := mul_le_mul_of_nonneg_right (he x hx).2 hJ.le
  rw [← abs_of_pos hJ, ← abs_mul, abs_of_pos hJ, sub_mul,
    timeDeriv_eq _ hpos.le hc, derivWithin_of_mem_nhds (Ici_mem_nhds hpos),
    div_mul_cancel₀ _ hJ.ne', mul_assoc k] at h
  exact h

theorem exp_limit {U r p : ℝ → ℝ} {z : ℝ}
    (hu : ∀ᶠ x in 𝓝[<] c, 0 < U x)
    (hr : Tendsto r (𝓝[<] c) (𝓝 0))
    (hz : Tendsto (fun x => Real.log (U x) + r x + p x) (𝓝[<] c) (𝓝 z)) :
    Tendsto (fun x => U x * Real.exp (p x)) (𝓝[<] c) (𝓝 (Real.exp z)) := by
  rw [← sub_zero z]
  refine (hz.sub hr).rexp.congr' ?_
  filter_upwards [hu] with x hx
  rw [show Real.log (U x) + r x + p x - r x = Real.log (U x) + p x by ring,
    Real.exp_add, Real.exp_log hx]

theorem rates_zero {l v u : ℝ → ℝ} {s : ℝ} (hac : a < c)
    (ht : Tendsto (flowTime L) (𝓝[<] c) atTop)
    (h : ∀ x ∈ Ico a c, s + 10 * (flowTime L x - entryS0 L) ≤ (l x)⁻¹ ∧
      |v x| + |u x| ≤ 10 * l x) :
    Tendsto v (𝓝[<] c) (𝓝 0) ∧ Tendsto u (𝓝[<] c) (𝓝 0) := by
  have he : ∀ᶠ x in 𝓝[<] c, x ∈ Ico a c :=
    (eventually_ge_nhdsWithin hac).and self_mem_nhdsWithin
  have hl : Tendsto (fun x => (l x)⁻¹) (𝓝[<] c) atTop := by
    refine tendsto_atTop_mono' _ (he.mono fun x hx => (h x hx).1)
      (tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by norm_num) ?_))
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(entryS0 L)) ht
  have hl' : Tendsto (fun x => 10 * l x) (𝓝[<] c) (𝓝 0) := by
    simpa only [Function.comp_def, inv_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hl).const_mul 10
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall
      fun x => abs_nonneg _) (he.mono fun x hx =>
        (le_add_of_nonneg_right (abs_nonneg _)).trans (h x hx).2) hl'
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall
      fun x => abs_nonneg _) (he.mono fun x hx =>
        (le_add_of_nonneg_left (abs_nonneg _)).trans (h x hx).2) hl'

theorem finish (hL : 1 ≤ L)
    (hH : IntegrableOn (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b) *
      |clockDiscrepancyH L b.toNNReal|)
      {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b})
    (hD : ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b) *
        clockDiscrepancyD L b.toNNReal) volume (β₀ : ℝ) (βt : ℝ))
    (hX : ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      IntervalIntegrable (fun b : ℝ => flowLambda L b * spatialClockDiscrepancy L b.toNNReal *
        (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ))
    {Jd Jx : ℝ} (hd : Tendsto (clockIntegralD L (entryS0 L)) atTop (𝓝 Jd))
    (hx : Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t
      (spatialClockDiscrepancy L)) atTop (𝓝 Jx))
    (hp : ∀ e : ℝ, 0 < e → ∀ βs βt : ℝ≥0, βs ≤ βt →
      (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βs →
      IntervalIntegrable (fun b : ℝ => flowLambda L b ^ (1 + e) *
        (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
      F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt)
        (fun b => flowLambda L b ^ e) ≤ flowLambda L βs ^ e / (10 * e))
    (hr : ∀ β₀ β : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L → (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β →
      (flowLambda L β₀)⁻¹ + 10 * (flowTime L β - entryS0 L) ≤ (flowLambda L β)⁻¹)
    {A B p q : ℝ} (hA : 0 < A) (hB : 0 < B) (hp₀ : 0 < p) (hq₀ : 0 < q)
    (hpt : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β →
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      let G (b : ℝ) := Real.log (flowG L b) + 3 * ell b
      let V (b : ℝ) := Real.log (flowV L b) + vRate L b + 6 * ell b
      let S (b : ℝ) := Real.log (flowS L b) + uRate L b + ell b / 2
      let l := flowLambda L β
      let E := 6 * (l * |clockDiscrepancyH L β|) + 2 * (A * l ^ (1 + p)) +
        B * l ^ (1 + q) + 200 * l ^ 2
      0 < l ∧ 0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
      |vRate L β| + |uRate L β| ≤ 10 * l ∧
      (∀ f ∈ [G, V, S], DifferentiableWithinAt ℝ f (Ici 0) β) ∧
      |timeDeriv L G β - 0 * (l * 0)| ≤ E ∧
      |timeDeriv L V β - -6 * (l * clockDiscrepancyD L β)| ≤ E ∧
      |timeDeriv L S β - -2 * (l * spatialClockDiscrepancy L β)| ≤ E) :
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      let F := 𝓝[<] βc
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ aG aV aS : ℝ, 0 < aG ∧ 0 < aV ∧ 0 < aS ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowG L β) + 3 * ell β) F (𝓝 (Real.log aG)) ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowV L β) + vRate L β + 6 * ell β) F (𝓝 (Real.log aV)) ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowS L β) + uRate L β + ell β / 2) F (𝓝 (Real.log aS)) ∧
        Tendsto (fun β : ℝ≥0 => flowG L β * Real.exp (3 * ell β)) F (𝓝 aG) ∧
        Tendsto (fun β : ℝ≥0 => flowV L β * Real.exp (6 * ell β)) F (𝓝 aV) ∧
        Tendsto (fun β : ℝ≥0 => flowS L β * Real.exp (ell β / 2)) F (𝓝 aS) := by
  let βc := (criticalIntensity L).toNNReal
  let c := (criticalIntensity L).toReal
  have hc : criticalIntensity L = βc := (ENNReal.coe_toNNReal (criticalIntensity_lt_top L hL).ne).symm
  have hpos : 0 < βc := ENNReal.coe_pos.mp (hc ▸ (entry_walk_critical_intensity_lower_bound L).2)
  have hc0 : 0 < c := NNReal.coe_pos.mpr hpos
  have htime : Tendsto (flowTime L) (𝓝[<] c) atTop :=
    Real.tendsto_log_atTop.comp (chi_divergence hL).2.2
  obtain ⟨b, hb0, hbc, hb⟩ := ((eventually_ge_nhdsWithin hc0).and
    (Eventually.and self_mem_nhdsWithin (htime.eventually (eventually_ge_atTop (entryS0 L))))).exists
  obtain ⟨a, ha, ht⟩ := Auxiliary774.exists_start hL hb0
    ((Auxiliary774.mem_carrier_iff hL).mp ⟨hb0, hbc⟩).2 hb
  have hac : a < c := ha.2.trans_lt hbc
  have ha0 := Auxiliary777.pos_of_entry hL ha.1 ht.ge
  have hca := subcritical hL ha.1 (x := a) ⟨le_rfl, hac⟩
  have hta : flowTime L a.toNNReal = entryS0 L := by rwa [Real.coe_toNNReal _ ha.1]
  let I := Ico a c
  have hx0 {x} (h : x ∈ I) := ha.1.trans h.1
  have hxc {x} (h : x ∈ I) : ENNReal.ofReal x < criticalIntensity L := subcritical hL ha.1 h
  have hxt {x} (h : x ∈ I) := after_entry hL ha.1 ht h
  have pt (x) (h : x ∈ I) := by
    have hz := hxt h
    rw [← Real.coe_toNNReal _ (hx0 h)] at hz
    have hz' := hpt x.toNNReal (hxc h) hz
    dsimp only at hz'
    rw [Real.coe_toNNReal _ (hx0 h)] at hz'
    exact hz'
  have he : ∀ᶠ x in 𝓝[<] c, x ∈ I :=
    (eventually_ge_nhdsWithin hac).and self_mem_nhdsWithin
  obtain ⟨hv, hu⟩ := rates_zero (l := flowLambda L) (v := vRate L) (u := uRate L)
      (s := (flowLambda L a)⁻¹) hac htime (by
    intro x h
    have hz := hxt h
    rw [← Real.coe_toNNReal _ (hx0 h)] at hz
    have hrec := hr a.toNNReal x.toNNReal hca hta (hxc h) hz
    rw [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ (hx0 h)] at hrec
    exact ⟨hrec, (pt x h).2.2.2.2.1⟩)
  have powBound (e : ℝ) (he' : 0 < e) := power_mass hL ha.1 e (fun x h => (pt x h).1) (by
    intro x h
    have hz := hp e he' a.toNNReal x.toNNReal (Real.toNNReal_le_toNNReal h.1) (hxc h) hta.ge
    rwa [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ (hx0 h)] at hz)
  let m (x : ℝ) :=
    6 * (flowLambda L x * |clockDiscrepancyH L x.toNNReal|) +
    2 * (A * flowLambda L x ^ (1 + p)) + B * flowLambda L x ^ (1 + q) + 200 * flowLambda L x ^ 2
  have hm : MassBound a c (fun x => m x * (flowG L x * chiReal L x)) := by
    have h1 := (h_mass hL ha.1 ht hH).scale (by norm_num : (0 : ℝ) ≤ 6)
    have h2 := ((powBound p hp₀).scale hA.le).scale (by norm_num : (0 : ℝ) ≤ 2)
    have h3 := (powBound q hq₀).scale hB.le
    have h4 := (powBound 1 one_pos).scale (by norm_num : (0 : ℝ) ≤ 200)
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num] at h4
    simp only [Real.rpow_natCast] at h4
    convert ((h1.add h2).add h3).add h4 using 1
    ext x
    unfold m
    ring
  let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
  let G (b : ℝ) := Real.log (flowG L b) + 3 * ell b
  let V (b : ℝ) := Real.log (flowV L b) + vRate L b + 6 * ell b
  let S (b : ℝ) := Real.log (flowS L b) + uRate L b + ell b / 2
  have h0 : Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t (fun _ => 0))
      atTop (𝓝 0) := by simp [F18.weightedTimeIntegral]
  obtain ⟨zG, hzG⟩ := one_limit (f := G) hL ha0 ht hac (fun _ => 0) 0
    (by intros; simp) h0 hm (by
      intro x h
      obtain ⟨-, -, -, -, -, hd', hg, -⟩ := pt x h
      exact ⟨hd' G (by simp [G, ell]), hg⟩)
  obtain ⟨zV, hzV⟩ := one_limit (f := V) hL ha0 ht hac (clockDiscrepancyD L) (-6) (by
    intro x h
    have hz := hD a.toNNReal x.toNNReal (Real.toNNReal_le_toNNReal h.1) (hxc h) hta
    rw [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ (hx0 h)] at hz
    simpa only [mul_right_comm (flowLambda L _) (flowG L _ * chiReal L _)] using hz)
    hd hm (by
      intro x h
      obtain ⟨-, -, -, -, -, hd', -, hv', -⟩ := pt x h
      exact ⟨hd' V (by simp [V, ell]), hv'⟩)
  obtain ⟨zS, hzS⟩ := one_limit (f := S) hL ha0 ht hac (spatialClockDiscrepancy L) (-2) (by
    intro x h
    have hz := hX a.toNNReal x.toNNReal (Real.toNNReal_le_toNNReal h.1) (hxc h) hta
    rwa [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ (hx0 h)] at hz)
    hx hm (by
      intro x h
      obtain ⟨-, -, -, -, -, hd', -, -, hs⟩ := pt x h
      exact ⟨hd' S (by simp [S, ell]), hs⟩)
  have hG := exp_limit (U := flowG L) (r := fun _ => 0) (p := fun x => 3 * ell x)
    (z := zG) (he.mono fun x h => (pt x h).2.1) tendsto_const_nhds
    (by simpa only [add_zero] using hzG)
  have hV := exp_limit (U := flowV L) (p := fun x => 6 * ell x)
    (he.mono fun x h => (pt x h).2.2.1) hv hzV
  have hS := exp_limit (U := flowS L) (p := fun x => ell x / 2)
    (he.mono fun x h => (pt x h).2.2.2.1) hu hzS
  have coe : Tendsto (fun b : ℝ≥0 => (b : ℝ)) (𝓝[<] βc) (𝓝[<] c) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((NNReal.continuous_coe.tendsto βc).mono_left nhdsWithin_le_nhds)
      (mem_of_superset self_mem_nhdsWithin fun _ h => NNReal.coe_lt_coe.mpr h)
  refine ⟨βc, hc, hpos, ?_, Real.exp zG, Real.exp zV, Real.exp zS, Real.exp_pos _,
    Real.exp_pos _, Real.exp_pos _, ?_⟩
  · intro b t hbt ht' hb
    exact Auxiliary777.weight_integrable hL b.coe_nonneg (NNReal.coe_le_coe.mpr hbt)
      (by simpa using ht') hb
  · simp only [Real.log_exp]
    exact ⟨hzG.comp coe, hzV.comp coe, hzS.comp coe, hG.comp coe, hV.comp coe, hS.comp coe⟩

end Auxiliary2988.CorrectedLogAmplitudeCoordinatesConverge

end Z6
