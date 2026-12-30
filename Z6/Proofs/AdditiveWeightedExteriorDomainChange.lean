module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux

/-!
# Weighted exterior domain change

The exposure identity gives an equality of real integrals for each triple of sites. Domain order
makes the loss nonnegative, so the additive equality passes to arbitrary weighted sums in the
extended nonnegative reals.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary560

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Func := Finset Site → ℝ

variable {L : ℕ} {β : ℝ≥0}

noncomputable section

private def obs (G : Finset Site) (x : Site) (f : Func) (ω : Config) : ℝ :=
  finLift f (clusterOff G ω x)

private def m (μ : Measure Config) (G : Finset Site) (x : Site) (f : Func) : ℝ :=
  ∫ ω, obs G x f ω ∂μ

private def distObs (u v : Site) (φ ψ : Func) (G : Finset Site) (ω : Config) : ℝ :=
  if clusterOff G ω u ≠ clusterOff G ω v then obs G u φ ω * obs G v ψ ω else 0

private def D (μ : Measure Config) (u v : Site) (φ ψ : Func) (G : Finset Site) : ℝ :=
  ∫ ω, distObs u v φ ψ G ω ∂μ

private def inc (μ : Measure Config) (F : Finset Site) (u : Site) (φ : Func) (C : Finset Site) :=
  m μ F u φ - m μ (F ∪ C) u φ

private def hit (x : Site) (f : Func) (C : Finset Site) := if x ∈ C then f C else 0

private def avg (μ : Measure Config) (F : Finset Site) (w : Site) (f : Func) :=
  ∫⁻ ω, finLift (fun C => ENNReal.ofReal (f C)) (clusterOff F ω w) ∂μ

private theorem obs_meas (F : Finset Site) (x : Site) (f : Func) :
    Measurable (obs F x f) :=
  (Auxiliary52.meas_finLift f).comp (Auxiliary47.measurable_clusterOff' F x)

private theorem obs_nn {f : Func} (hf : ∀ C, 0 ≤ f C) (F : Finset Site) (x : Site) :
    0 ≤ obs F x f := by
  intro ω
  change 0 ≤ finLift f _
  unfold finLift
  split
  · exact hf _
  · exact le_rfl

private theorem avg_eq {μ : Measure Config} {F : Finset Site} {w : Site} {f : Func}
    (hi : Integrable (obs F w f) μ) (hn : ∀ C, 0 ≤ f C) :
    avg μ F w f = ENNReal.ofReal (m μ F w f) := by
  rw [m, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (obs_nn hn F w))]
  apply lintegral_congr
  intro ω
  simp only [obs, finLift]
  split <;> simp

private theorem bounded {μ : Measure Config} [IsFiniteMeasure μ] {f : Func} {B : ℝ}
    (F : Finset Site) (w : Site) (hB : 0 ≤ B) (hf : ∀ C, 0 ≤ f C ∧ f C ≤ B) :
    Integrable (obs F w f) μ := by
  refine (integrable_const B).mono' (obs_meas F w f).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (obs_nn (fun C => (hf C).1) F w ω)]
  unfold obs finLift
  split
  · exact (hf _).2
  · exact hB

-- As in PairNormalizedContactMoment.ae_clusterOff_finite, use the full cluster.
private theorem ae_fin (hβ : (β : ℝ≥0∞) < criticalIntensity L) (G : Finset Site) (x : Site) :
    ∀ᵐ ω ∂percolationMeasure L β, (clusterOff G ω x).Finite :=
  (Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hω =>
    (hω x).subset (Auxiliary47.clusterOff_subset_cluster G ω x)

private structure Good (μ : Measure Config) (φ : Func) : Prop where
  mono : Monotone φ
  empty : φ ∅ = 0
  int : ∀ G x, Integrable (obs G x φ) μ

variable {μ : Measure Config} {φ ψ : Func}

private theorem Good.nn (h : Good μ φ) (C : Finset Site) : 0 ≤ φ C :=
  h.empty ▸ h.mono (Finset.empty_subset C)

private theorem Good.mean_nn (h : Good μ φ) (F : Finset Site) (u : Site) : 0 ≤ m μ F u φ :=
  integral_nonneg (obs_nn h.nn F u)

private theorem Good.mean_le (h : Good (percolationMeasure L β) φ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F C : Finset Site) (u : Site) :
    m (percolationMeasure L β) (F ∪ C) u φ ≤ m (percolationMeasure L β) F u φ := by
  apply integral_mono_ae (h.int _ _) (h.int _ _)
  filter_upwards [ae_fin hβ F u, ae_fin hβ (F ∪ C) u] with ω hu hc
  simp only [obs, finLift, dite_eq_left hu, dite_eq_left hc]
  apply h.mono
  intro x hx
  exact hu.mem_toFinset.mpr (Auxiliary558.clusterOff_union_subset F C ω u (hc.mem_toFinset.mp hx))

private theorem Good.inc_bounds (h : Good (percolationMeasure L β) φ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (u : Site) (C : Finset Site) :
    0 ≤ inc (percolationMeasure L β) F u φ C ∧
    inc (percolationMeasure L β) F u φ C ≤ m (percolationMeasure L β) F u φ :=
  ⟨sub_nonneg.mpr (h.mean_le hβ F C u), sub_le_self _ (h.mean_nn _ _)⟩

private theorem Good.hit_bounds (h : Good μ φ) (u : Site) (C : Finset Site) :
    0 ≤ hit u φ C ∧ hit u φ C ≤ φ C := by
  unfold hit
  split <;> simp [h.nn C]

private theorem Good.first_int (h : Good μ φ) (F : Finset Site) (w u : Site)
    {g : Func} {B : ℝ} (hg : ∀ C, 0 ≤ g C ∧ g C ≤ B) :
    Integrable (obs F w (fun C => hit u φ C * g C)) μ := by
  refine ((h.int F w).mul_const B).mono' (obs_meas _ _ _).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  simp only [obs, finLift, Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg (mul_nonneg (h.hit_bounds _ _).1 (hg _).1)]
    exact mul_le_mul (h.hit_bounds _ _).2 (hg _).2 (hg _).1 (h.nn _)
  · simp

private theorem D_nn (h : Good μ φ) (k : Good μ ψ) (G : Finset Site) (u v : Site) :
    0 ≤ D μ u v φ ψ G := by
  apply integral_nonneg
  intro ω
  change 0 ≤ distObs _ _ _ _ _ _
  unfold distObs
  split
  · exact mul_nonneg (obs_nn h.nn G u ω) (obs_nn k.nn G v ω)
  · exact le_rfl

private theorem avg_balance {F : Finset Site} {w : Site} {f g a b : Func}
    (hf : Integrable (obs F w f) μ) (hg : Integrable (obs F w g) μ)
    (ha : Integrable (obs F w a) μ) (hb : Integrable (obs F w b) μ)
    (nf : ∀ C, 0 ≤ f C) (ng : ∀ C, 0 ≤ g C) (na : ∀ C, 0 ≤ a C) (nb : ∀ C, 0 ≤ b C)
    (he : m μ F w f = m μ F w a + m μ F w b - m μ F w g) :
    avg μ F w f + avg μ F w g = avg μ F w a + avg μ F w b := by
  rw [avg_eq hf nf, avg_eq hg ng, avg_eq ha na, avg_eq hb nb]
  unfold m
  rw [← ENNReal.ofReal_add (integral_nonneg (obs_nn nf F w)) (integral_nonneg (obs_nn ng F w)),
    ← ENNReal.ofReal_add (integral_nonneg (obs_nn na F w)) (integral_nonneg (obs_nn nb F w))]
  exact congrArg ENNReal.ofReal (eq_sub_iff_add_eq.mp he)

/-- The part of the single-vertex identity needed after projecting its last conjunct. -/
private def Balance (μ : Measure Config) (F : Finset Site) (w u v : Site) (φ ψ : Func) : Prop :=
  let d := inc μ F u φ
  let e := inc μ F v ψ
  let q := fun G => m μ G u φ * m μ G v ψ - D μ u v φ ψ G
  (∀ C, Integrable (obs (F ∪ C) u φ) μ ∧ Integrable (obs (F ∪ C) v ψ) μ ∧
    Integrable (distObs u v φ ψ (F ∪ C)) μ) →
  Integrable (obs F w (fun C => d C * e C)) μ →
  Integrable (obs F w (fun C => hit u φ C * e C)) μ →
  Integrable (obs F w (fun C => hit v ψ C * d C)) μ →
  Integrable (obs F w (fun C => D μ u v φ ψ (F ∪ C))) μ →
  m μ F w (fun C => q F - q (F ∪ C)) =
    m μ F w (fun C => hit u φ C * e C) + m μ F w (fun C => hit v ψ C * d C) -
      m μ F w (fun C => d C * e C)

/-- Domain order bounds both the loss and the distinct-cluster mean after deletion.
This supplies the remaining integrability conditions for the exposure identity. -/
private theorem single (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (w u v : Site) (h : Good (percolationMeasure L β) φ)
    (k : Good (percolationMeasure L β) ψ)
    (hD : ∀ G, Integrable (distObs u v φ ψ G) (percolationMeasure L β))
    (hexp : Balance (percolationMeasure L β) F w u v φ ψ)
    (q : Finset Site → ℝ)
    (hq : ∀ G, q G = m (percolationMeasure L β) G u φ * m (percolationMeasure L β) G v ψ -
      D (percolationMeasure L β) u v φ ψ G)
    (hord : ∀ C, 0 ≤ q (F ∪ C) ∧ q (F ∪ C) ≤ q F) :
    let μ := percolationMeasure L β
    let d := inc μ F u φ
    let e := inc μ F v ψ
    avg μ F w (fun C => q F - q (F ∪ C)) + avg μ F w (fun C => d C * e C) =
      avg μ F w (fun C => hit u φ C * e C) + avg μ F w (fun C => hit v ψ C * d C) := by
  let μ := percolationMeasure L β
  have hd := h.inc_bounds hβ F u
  have he := k.inc_bounds hβ F v
  have hB := mul_nonneg (h.mean_nn F u) (k.mean_nn F v)
  have hp : Integrable (obs F w (fun C => inc μ F u φ C * inc μ F v ψ C)) μ :=
    bounded F w hB fun C => ⟨mul_nonneg (hd C).1 (he C).1,
      mul_le_mul (hd C).2 (he C).2 (he C).1 (h.mean_nn F u)⟩
  have ha := h.first_int F w u he
  have hb := k.first_int F w v hd
  have hdi : Integrable (obs F w (fun C => D μ u v φ ψ (F ∪ C))) μ := by
    refine bounded F w hB fun C => ⟨D_nn h k _ _ _, ?_⟩
    have hn := (hord C).1
    rw [hq] at hn
    exact (sub_nonneg.mp hn).trans (mul_le_mul (h.mean_le hβ F C u) (k.mean_le hβ F C v)
      (k.mean_nn _ _) (h.mean_nn _ _))
  have hn : 0 ≤ q F := (hord ∅).1.trans (hord ∅).2
  have hi : Integrable (obs F w (fun C => q F - q (F ∪ C))) μ :=
    bounded F w hn fun C => ⟨sub_nonneg.mpr (hord C).2, sub_le_self _ (hord C).1⟩
  refine avg_balance hi hp ha hb (fun C => sub_nonneg.mpr (hord C).2)
    (fun C => mul_nonneg (hd C).1 (he C).1)
    (fun C => mul_nonneg (h.hit_bounds u C).1 (he C).1)
    (fun C => mul_nonneg (k.hit_bounds v C).1 (hd C).1) ?_
  simp only [hq]
  exact hexp (fun C => ⟨h.int _ _, k.int _ _, hD _⟩) hp ha hb hdi

private theorem finish {loss cross left right : ℝ≥0∞} (h : loss + cross = left + right) :
    loss + cross = left + right ∧ loss ≤ left + right ∧
    (left + right < ⊤ → loss.toReal = left.toReal + right.toReal - cross.toReal) := by
  refine ⟨h, le_trans le_self_add h.le, fun hf => ?_⟩
  have hf' : loss + cross < ⊤ := h.symm ▸ hf
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hf'.ne le_self_add)
    (ne_top_of_le_ne_top hf'.ne le_add_self),
    ENNReal.toReal_add (ne_top_of_le_ne_top hf.ne le_self_add)
    (ne_top_of_le_ne_top hf.ne le_add_self)] at he
  exact eq_sub_iff_add_eq.mpr he

private theorem weighted (μ : Measure Config) (F : Finset Site) (j₁ j₂ j₃ : Site → ℝ≥0)
    (q : Finset Site → Site → Site → ℝ) (a b d e : Finset Site → Site → ℝ)
    (hs : ∀ u v w, avg μ F w (fun C => q F u v - q (F ∪ C) u v) +
        avg μ F w (fun C => d C u * e C v) =
      avg μ F w (fun C => a C u * e C v) + avg μ F w (fun C => b C v * d C u)) :
    let summed (f : Finset Site → Site → Site → ℝ) :=
      ∑' u : Site, ∑' v : Site, ∑' w : Site,
        (j₁ u : ℝ≥0∞) * (j₂ v : ℝ≥0∞) * (j₃ w : ℝ≥0∞) * avg μ F w (fun C => f C u v)
    let loss := summed (fun C u v => q F u v - q (F ∪ C) u v)
    let left := summed (fun C u v => a C u * e C v)
    let right := summed (fun C u v => b C v * d C u)
    let cross := summed (fun C u v => d C u * e C v)
    loss + cross = left + right ∧ loss ≤ left + right ∧
    (left + right < ⊤ → loss.toReal = left.toReal + right.toReal - cross.toReal) := by
  apply finish
  dsimp only
  rw [← tsum_add, ← tsum_add]
  refine tsum_congr fun u => ?_
  rw [← tsum_add, ← tsum_add]
  refine tsum_congr fun v => ?_
  rw [← tsum_add, ← tsum_add]
  refine tsum_congr fun w => ?_
  rw [← mul_add, ← mul_add, hs]

/- The two observables in the power case. -/
private def power (s : ℕ+) : Func := fun C => (C.card : ℝ) ^ (s : ℕ)

private theorem real_integrals {f : Config → ℝ} {g : Config → ℝ≥0∞}
    (hg : Measurable g) (ht : (∫⁻ ω, g ω ∂μ) < ⊤)
    (he : f =ᵐ[μ] fun ω => (g ω).toReal) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = (∫⁻ ω, g ω ∂μ).toReal :=
  ⟨(integrable_toReal_of_lintegral_ne_top hg.aemeasurable ht.ne).congr he.symm,
    (integral_congr_ae he).trans (integral_toReal hg.aemeasurable
      (ae_lt_top' hg.aemeasurable ht.ne))⟩

private theorem power_ae (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Finset Site) (u : Site) (s : ℕ+) :
    obs G u (power s) =ᵐ[percolationMeasure L β]
      fun ω => (((clusterOff G ω u).encard : ℝ≥0∞) ^ (s : ℕ)).toReal := by
  filter_upwards [ae_fin hβ G u] with ω hω
  simp [obs, finLift, hω, power, hω.encard_eq_coe_toFinset_card]

private theorem power_integrals (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Finset Site) (u : Site) (s : ℕ+) :
    Integrable (obs G u (power s)) (percolationMeasure L β) ∧
    m (percolationMeasure L β) G u (power s) = (offMoment L β G s u).toReal := by
  have hm : Measurable fun ω : Config => ((clusterOff G ω u).encard : ℝ≥0∞) ^ (s : ℕ) :=
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' G u)).pow_const _
  exact real_integrals hm (Auxiliary47.offMoment_lt_top hβ G s u) (power_ae hβ G u s)

private theorem power_good (hβ : (β : ℝ≥0∞) < criticalIntensity L) (s : ℕ+) :
    Good (percolationMeasure L β) (power s) := by
  refine ⟨?_, ?_, fun G u => (power_integrals hβ G u s).1⟩
  · intro A B hAB
    unfold power
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Finset.card_le_card hAB)) _
  · simp [power, zero_pow s.pos.ne']

private theorem power_distinct (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Finset Site) (u v : Site) (s p : ℕ+) :
    Integrable (distObs u v (power s) (power p) G) (percolationMeasure L β) ∧
    D (percolationMeasure L β) u v (power s) (power p) G =
      (Auxiliary271.Dis L β G s p u v).toReal := by
  refine real_integrals (Auxiliary271.measurable_Phi G s p u v)
    (Auxiliary271.Dis_lt_top hβ G s p s.pos p.pos u v) ?_
  filter_upwards [power_ae hβ G u s, power_ae hβ G v p] with ω hu hv
  simp only [distObs, Auxiliary271.Phi, hu, hv]
  split <;> simp [ENNReal.toReal_mul]

private theorem power_deficit (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u v : Site) (s p : ℕ+) (G : Finset Site) :
    offDeficit L β G s p u v =
      m (percolationMeasure L β) G u (power s) * m (percolationMeasure L β) G v (power p) -
        D (percolationMeasure L β) u v (power s) (power p) G := by
  rw [Auxiliary271.offDeficit_eq, (power_integrals hβ G u s).2, (power_integrals hβ G v p).2,
    (power_distinct hβ G u v s p).2]

private theorem power_inc (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (u : Site) (s : ℕ+) (C : Finset Site) :
    inc (percolationMeasure L β) F u (power s) C = momentDeletionIncrement L β F C s u := by
  rw [inc, (power_integrals hβ F u s).2, (power_integrals hβ (F ∪ C) u s).2]
  rfl

/- For marked roots, both integrals are probabilities of measurable events. -/
private def mark (z : Site) : Func := fun C => if z ∈ C then 1 else 0

private theorem event_integrals [IsFiniteMeasure μ] {f : Config → ℝ} {A : Set Config}
    (hA : MeasurableSet A) (he : ∀ᵐ ω ∂μ, f ω = if ω ∈ A then 1 else 0) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = (μ A).toReal := by
  have h : f =ᵐ[μ] A.indicator (1 : Config → ℝ) := by
    filter_upwards [he] with ω hω
    simp only [Set.indicator_apply, Pi.one_apply, hω]
  exact ⟨((integrable_const (1 : ℝ)).indicator hA).congr h.symm,
    (integral_congr_ae h).trans (integral_indicator_one hA)⟩

private theorem mark_ae (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Finset Site) (u z : Site) :
    ∀ᵐ ω ∂percolationMeasure L β, obs G u (mark z) ω =
      if z ∈ clusterOff G ω u then 1 else 0 := by
  filter_upwards [ae_fin hβ G u] with ω hω
  simp [obs, finLift, hω, mark]

private theorem mark_integrals (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Finset Site) (u z : Site) :
    Integrable (obs G u (mark z)) (percolationMeasure L β) ∧
    m (percolationMeasure L β) G u (mark z) = (twoPointOff L β G u z).toReal := by
  have hm : MeasurableSet {ω : Config | z ∈ clusterOff G ω u} :=
    (Auxiliary47.measurable_clusterOff' G u) (measurableSet_mem z)
  exact event_integrals hm (mark_ae hβ G u z)

private theorem mark_good (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    Good (percolationMeasure L β) (mark z) := by
  refine ⟨?_, by simp [mark], fun G u => (mark_integrals hβ G u z).1⟩
  intro A B hAB
  by_cases h : z ∈ A
  · simp [mark, h, hAB h]
  · simp [mark, h]
    split <;> simp

private theorem mark_distinct (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Finset Site) (u z v y : Site) :
    Integrable (distObs u v (mark z) (mark y) G) (percolationMeasure L β) ∧
    D (percolationMeasure L β) u v (mark z) (mark y) G =
      (percolationMeasure L β {ω | z ∈ clusterOff G ω u ∧ y ∈ clusterOff G ω v ∧
        v ∉ clusterOff G ω u}).toReal := by
  refine event_integrals (Auxiliary47.measurable_off_pair G u v z y) ?_
  filter_upwards [mark_ae hβ G u z, mark_ae hβ G v y] with ω hu hv
  simp only [distObs, hu, hv]
  by_cases hz : z ∈ clusterOff G ω u
  · by_cases hy : y ∈ clusterOff G ω v
    · simp [hz, hy, Auxiliary47.clusterOff_ne_iff_not_mem_of_marks G ω u v z y hz hy]
    · simp [hy]
  · simp [hz]

private theorem mark_deficit (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u z v y : Site) (G : Finset Site) :
    vertexDeficit L β G u z v y =
      m (percolationMeasure L β) G u (mark z) * m (percolationMeasure L β) G v (mark y) -
        D (percolationMeasure L β) u v (mark z) (mark y) G := by
  rw [vertexDeficit, ENNReal.toReal_mul, (mark_integrals hβ G u z).2,
    (mark_integrals hβ G v y).2, (mark_distinct hβ G u z v y).2]

private theorem mark_inc (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (u z : Site) (C : Finset Site) :
    inc (percolationMeasure L β) F u (mark z) C =
      (twoPointOff L β F u z).toReal - (twoPointOff L β (F ∪ C) u z).toReal := by
  rw [inc, (mark_integrals hβ F u z).2, (mark_integrals hβ (F ∪ C) u z).2]

private theorem mark_hit (u z : Site) (C : Finset Site) :
    hit u (mark z) C = if u ∈ C ∧ z ∈ C then 1 else 0 := by
  by_cases h : u ∈ C <;> simp [hit, mark, h]

end
end Auxiliary560

open Auxiliary560

set_option linter.unusedVariables false in
/-- Expand the three vertex weights before summing over the exposed cluster. For arbitrary
nonnegative weights the subtracted term is moved to the left in ℝ≥0∞. This is an equality whenever
the right-hand positive terms are finite. -/
theorem additive_weighted_exterior_domain_change_of_inputs
    (h_exterior_domain_change_at_exposed_vertex :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (F : Finset (Fin 6 → ℤ)) (w u v : Fin 6 → ℤ)
        (φ ψ : Finset (Fin 6 → ℤ) → ℝ) (hφ : Monotone φ) (hψ : Monotone ψ)
        (hφ₀ : φ ∅ = 0) (hψ₀ : ψ ∅ = 0),
        let μ := percolationMeasure L β
        let obs (G : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) :=
          fun ω => finLift f (clusterOff G ω x)
        let m (G : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) :=
          ∫ ω, obs G x f ω ∂μ
        let distinct (G : Finset (Fin 6 → ℤ)) := fun ω =>
          if clusterOff G ω u ≠ clusterOff G ω v then obs G u φ ω * obs G v ψ ω else 0
        let D (G : Finset (Fin 6 → ℤ)) := ∫ ω, distinct G ω ∂μ
        let expose := fun (f : Finset (Fin 6 → ℤ) → ℝ) ω => finLift f (clusterOff F ω w)
        let inc (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) (C : Finset (Fin 6 → ℤ)) :=
          m F x f - m (F ∪ C) x f
        let hit (x : Fin 6 → ℤ) (f : Finset (Fin 6 → ℤ) → ℝ) (C : Finset (Fin 6 → ℤ)) :=
          if x ∈ C then f C else 0
        let pair := fun C => inc u φ C * inc v ψ C
        let first := fun C => hit u φ C * inc v ψ C
        let second := fun C => hit v ψ C * inc u φ C
        (∀ C : Finset (Fin 6 → ℤ), Integrable (obs (F ∪ C) u φ) μ ∧
          Integrable (obs (F ∪ C) v ψ) μ ∧ Integrable (distinct (F ∪ C)) μ) →
        Integrable (expose pair) μ → Integrable (expose first) μ → Integrable (expose second) μ →
        Integrable (expose (fun C => D (F ∪ C))) μ →
        Integrable (expose (inc u φ)) μ ∧ Integrable (expose (inc v ψ)) μ ∧
        (∫ ω, expose (inc u φ) ω ∂μ) =
          (∫ ω in {ω | w ∈ clusterOff F ω u}, obs F u φ ω ∂μ) ∧
        (∫ ω, expose (inc v ψ) ω ∂μ) =
          (∫ ω in {ω | w ∈ clusterOff F ω v}, obs F v ψ ω ∂μ) ∧
        (∫ ω, expose (fun C => m F u φ * m F v ψ - m (F ∪ C) u φ * m (F ∪ C) v ψ) ω ∂μ) =
          m F v ψ * (∫ ω, expose (inc u φ) ω ∂μ) +
            m F u φ * (∫ ω, expose (inc v ψ) ω ∂μ) - (∫ ω, expose pair ω ∂μ) ∧
        D F - (∫ ω, expose (fun C => D (F ∪ C)) ω ∂μ) =
          (∫ ω, expose (fun C => hit u φ C * m (F ∪ C) v ψ +
            hit v ψ C * m (F ∪ C) u φ) ω ∂μ) ∧
        (∫ ω, expose (fun C => (m F u φ * m F v ψ - D F) -
          (m (F ∪ C) u φ * m (F ∪ C) v ψ - D (F ∪ C))) ω ∂μ) =
          (∫ ω, expose first ω ∂μ) + (∫ ω, expose second ω ∂μ) - (∫ ω, expose pair ω ∂μ))
    (h_exterior_deficits_nonneg_and_domain_order :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (U U' : Finset (Fin 6 → ℤ)) (hUU' : U ⊆ U'),
        let μ := percolationMeasure L β
        (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
          let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
            ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
          offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
          0 ≤ offDeficit L β U' p q u v ∧
          offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
          offDeficit L β U p q u v ≤ common.toReal) ∧
        ∀ u z v y : Fin 6 → ℤ,
          0 ≤ vertexDeficit L β U' u z v y ∧
          vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
          vertexDeficit L β U u z v y ≤
            (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
              y ∈ clusterOff U ω u}).toReal)
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ)) (j₁ j₂ j₃ : (Fin 6 → ℤ) → ℝ≥0) :
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let claim (q : Finset Site → Site → Site → ℝ)
        (a b d e : Finset Site → Site → ℝ) :=
      let summed (f : Finset Site → Site → Site → ℝ) :=
        ∑' u : Site, ∑' v : Site, ∑' w : Site,
          (j₁ u : ℝ≥0∞) * (j₂ v : ℝ≥0∞) * (j₃ w : ℝ≥0∞) *
            ∫⁻ ω, finLift (fun C => ENNReal.ofReal (f C u v)) (clusterOff F ω w) ∂μ
      let loss := summed (fun C u v => q F u v - q (F ∪ C) u v)
      let left := summed (fun C u v => a C u * e C v)
      let right := summed (fun C u v => b C v * d C u)
      let cross := summed (fun C u v => d C u * e C v)
      loss + cross = left + right ∧ loss ≤ left + right ∧
      (left + right < ⊤ → loss.toReal = left.toReal + right.toReal - cross.toReal)
    (∀ s p : ℕ+, claim (fun U => offDeficit L β U s p)
      (fun C u => if u ∈ C then (C.card : ℝ) ^ (s : ℕ) else 0)
      (fun C v => if v ∈ C then (C.card : ℝ) ^ (p : ℕ) else 0)
      (fun C => momentDeletionIncrement L β F C s)
      (fun C => momentDeletionIncrement L β F C p)) ∧
    ∀ z y : Site, claim (fun U u v => vertexDeficit L β U u z v y)
      (fun C u => if u ∈ C ∧ z ∈ C then 1 else 0)
      (fun C v => if v ∈ C ∧ y ∈ C then 1 else 0)
      (fun C u => (twoPointOff L β F u z).toReal - (twoPointOff L β (F ∪ C) u z).toReal)
      (fun C v => (twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ C) v y).toReal) := by
  intro Site μ claim
  have expose (w u v : Site) (φ ψ : Func) (h : Good μ φ) (k : Good μ ψ) :
      Balance μ F w u v φ ψ := by
    intro hi hp ha hb hd
    exact (h_exterior_domain_change_at_exposed_vertex L β hβ F w u v φ ψ
      h.mono k.mono h.empty k.empty hi hp ha hb hd).2.2.2.2.2.2
  have order (C : Finset Site) :=
    h_exterior_deficits_nonneg_and_domain_order L β hβ F (F ∪ C) Finset.subset_union_left
  constructor
  · intro s p
    refine weighted μ F j₁ j₂ j₃ (fun U => offDeficit L β U s p)
      (fun C u => if u ∈ C then (C.card : ℝ) ^ (s : ℕ) else 0)
      (fun C v => if v ∈ C then (C.card : ℝ) ^ (p : ℕ) else 0)
      (fun C => momentDeletionIncrement L β F C s)
      (fun C => momentDeletionIncrement L β F C p) ?_
    intro u v w
    have ho (C : Finset Site) : 0 ≤ offDeficit L β (F ∪ C) s p u v ∧
        offDeficit L β (F ∪ C) s p u v ≤ offDeficit L β F s p u v := by
      have h := ((order C).1 s p u v).2.2.2
      exact ⟨h.1, h.2.1⟩
    have eq := single hβ F w u v (power_good hβ s) (power_good hβ p)
      (fun G => (power_distinct hβ G u v s p).1)
      (expose w u v _ _ (power_good hβ s) (power_good hβ p))
      (fun G => offDeficit L β G s p u v) (power_deficit hβ u v s p) ho
    simp only [power_inc hβ] at eq
    exact eq
  · intro z y
    refine weighted μ F j₁ j₂ j₃ (fun U u v => vertexDeficit L β U u z v y)
      (fun C u => if u ∈ C ∧ z ∈ C then 1 else 0)
      (fun C v => if v ∈ C ∧ y ∈ C then 1 else 0)
      (fun C u => (twoPointOff L β F u z).toReal - (twoPointOff L β (F ∪ C) u z).toReal)
      (fun C v => (twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ C) v y).toReal) ?_
    intro u v w
    have ho (C : Finset Site) : 0 ≤ vertexDeficit L β (F ∪ C) u z v y ∧
        vertexDeficit L β (F ∪ C) u z v y ≤ vertexDeficit L β F u z v y := by
      have h := (order C).2 u z v y
      exact ⟨h.1, h.2.1⟩
    have eq := single hβ F w u v (mark_good hβ z) (mark_good hβ y)
      (fun G => (mark_distinct hβ G u z v y).1)
      (expose w u v _ _ (mark_good hβ z) (mark_good hβ y))
      (fun G => vertexDeficit L β G u z v y) (mark_deficit hβ u z v y) ho
    simp only [mark_inc hβ, mark_hit] at eq
    exact eq

end Z6
