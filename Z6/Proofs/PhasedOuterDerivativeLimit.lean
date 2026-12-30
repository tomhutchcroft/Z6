module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import Z6.Proofs.PhasedOuterIntegrabilityAux
import Z6.Evolution.Generator

/-!
# Outer intensity derivative of the phased path deficit

The finite partition generator gives each projected derivative. The normalized window sums
converge uniformly on compact subcritical intervals by recentering the path at a site of its first
cluster.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6
namespace Auxiliary878
noncomputable section
open Auxiliary877
open Auxiliary839 (cube)
variable {L n : ℕ} {β c : ℝ≥0} [NeZero n]

private def chordTest (L : ℕ) (β : ℝ≥0) (k : Wave) (q : Projection) (n : ℕ) [NeZero n] : Test :=
  fun P => ∑ A ∈ finiteTuples n P, finitePhasedScore L β k q A (pathUnion A) *
    ∑ j, ∑ l, if j < l then (mergeRate L (A j) (A l)).toReal else 0

private def growthTest (L : ℕ) (β : ℝ≥0) (k : Wave) (q : Projection) (n : ℕ) [NeZero n] : Test :=
  fun P => ∑ A ∈ finiteTuples n P, ∑ B ∈ P.filter (fun B => ∀ l, A l ≠ B),
    (∑ j, (mergeRate L (A j) B).toReal) * (finitePhasedScore L β k q A (pathUnion A ∪ B) -
      finitePhasedScore L β k q A (pathUnion A))

private theorem chord_repr (L : ℕ) (β : ℝ≥0) (k : Wave) (q : Projection) :
    Represents L q (fun _ _ => chord L β k) (chordTest L β k q n) (n := n) := by
  intro D ω
  refine Finset.sum_congr rfl fun A _ => ?_
  have h (a : ℂ) (r : ℝ) : q (a * (r : ℂ)) = r * q a := by
    rw [mul_comm,← Complex.real_smul,map_smul,smul_eq_mul]
  simp only [chord,h,value,endpoint,chords,Finset.sum_filter,finitePhasedScore]
  ring

private theorem growth_repr (hL : 1 ≤ L) (β : ℝ≥0) (k : Wave) (q : Projection) :
    Represents L q (growth (n := n) L β k) (growthTest L β k q n) := by
  intro D ω
  refine Finset.sum_congr rfl fun A ha => ?_
  have hm := mem_finiteTuples.mp ha
  have hd : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
    (windowPartition_ok (D := D) (Equiv.refl _) ω).2 _ (hm.1 i) _ (hm.1 j) (hm.2.ne hij)
  rw [growth,off_part L D ω A ha,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [path_union_rate L hL A hd,← Complex.real_smul,map_smul,smul_eq_mul,changeEnd,
    map_sub,value,endpoint,endpoint,finitePhasedScore,finitePhasedScore]
  ring

private theorem sum_integrable (L : ℕ) (b : ℝ≥0) (D : Block) (T : Test) :
    Integrable (fun ω => T (part D ω)) (percolationMeasure L b) := by
  let e := windowBond (D := D) (Equiv.refl _)
  let F := fun ω : Config => ω ∘ e
  let H := fun η : Auxiliary27.Bond D → Bool => T ((Auxiliary27.partition η).map
    ⟨_, Finset.map_injective (windowEmbedding (D := D) (Equiv.refl _))⟩)
  have hm : Measurable F := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact (integrable_map_measure (μ := percolationMeasure L b)
    (Measurable.of_discrete (f := H)).aestronglyMeasurable hm.aemeasurable).mp
      Integrable.of_finite

private theorem flux_avg (L : ℕ) (β : ℝ≥0) (k : Wave) (q : Projection) (r m : ℕ) (t : ℝ) :
    avg L (finitePhasedFlux L β k q r) m t =
      ((r+1 : ℕ) : ℝ) * avg L (finitePhasedValue L β k q (r+1)) m t -
        avg L (chordTest L β k q (r+1)) m t + avg L (growthTest L β k q (r+1)) m t := by
  let B := finitePhasedValue L β k q (r+1)
  let C := chordTest L β k q (r+1)
  let G := growthTest L β k q (r+1)
  let a := ((r+1 : ℕ) : ℝ)
  let D := cube m
  have hi := sum_integrable L t.toNNReal D
  change ((∫ ω, a * B (part D ω) - C (part D ω) + G (part D ω) ∂percolationMeasure L t.toNNReal) /
    (D.card : ℝ)) = a * avg L B m t - avg L C m t + avg L G m t
  have hs : Integrable (fun ω => a * B (part D ω) - C (part D ω))
      (percolationMeasure L t.toNNReal) := ((hi B).const_mul a).sub (hi C)
  rw [integral_add hs (hi G),
    integral_sub ((hi B).const_mul a) (hi C),integral_const_mul,add_div,sub_div,mul_div_assoc]
  rfl

private theorem avg_cont (L : ℕ) (T : Test) (m : ℕ) (c : ℝ≥0) :
    ContinuousOn (avg L T m) (Icc 0 (c : ℝ)) := by
  intro t ht
  have h := window_generator (fun X hF hD => @merger_generator_deriv X hF hD)
    (D := cube m) (Equiv.refl _) L T ht.1
  exact ((h.div_const ((cube m).card : ℝ)).mono Icc_subset_Ici_self).continuousWithinAt

private theorem window_deriv (hL : 1 ≤ L) (β : ℝ≥0) (k : Wave) (q : Projection) (r m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (avg L (finitePhasedValue L β k q r) m)
      (avg L (finitePhasedFlux L β k q r) m t) (Ici 0) t :=
  finite_phased_cutoff_derivative (D := cube m) (Equiv.refl _) hL β k q
    (window_generator (fun X hF hD => @merger_generator_deriv X hF hD) _ _ _ ht)

private abbrev limitFilter (b c : ℝ≥0) :=
  (atTop : Filter ℕ) ×ˢ 𝓝[Icc 0 (c : ℝ)] (b : ℝ)

private theorem joint {T : Test} {f : ℝ → ℝ} (hbc : β ≤ c)
    (h : TendstoUniformlyOn (avg L T) f atTop (Icc 0 (c : ℝ))) :
    Tendsto (fun a : ℕ × ℝ => avg L T a.1 a.2) (limitFilter β c) (𝓝 (f (β : ℝ))) := by
  have hf := h.continuousOn (Frequently.of_forall (fun m => avg_cont L T m c))
  have hu : TendstoUniformlyOn (fun a : ℕ × ℝ => avg L T a.1) f (limitFilter β c)
      (Icc 0 (c : ℝ)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  exact hu.tendsto_comp (hf _ ⟨β.coe_nonneg,hbc⟩) tendsto_snd

private def bracket (L : ℕ) (f : Path n → ℂ) (b : ℝ) :=
  rootBracketComplex L b.toNNReal (F16.pathSum L n f)

private theorem fixed_limit (hL : 1 ≤ L) (hc0 : 0 < c) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (q : Projection) (f : Path n → ℂ)
    (hs : Covariant (fun _ _ => f)) {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (hb : Poly C p f)
    (T : Test) (hT : Represents L q (fun _ _ => f) T) :
    TendstoUniformlyOn (avg L T) (fun t => q (bracket L f t)) atTop (Icc 0 (c : ℝ)) := by
  refine (score_limit hL hc0 hc q (fun _ _ => f) (fun _ _ => measurable_const) hs
    (by intro _ _ _ _ _ _ _ _ _; rfl) hC p (fun _ _ => hb) T hT).congr_right ?_
  intro t _
  simp only [full,row_eq,bracket,rootBracketComplex]

private theorem value_limit (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc0 : 0 < c) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (k : Wave) (q : Projection) (r : ℕ) :
    TendstoUniformlyOn (avg L (finitePhasedValue L β k q r))
      (fun t => q (bracket L (value (n := r+1) L β k) t)) atTop (Icc 0 (c : ℝ)) :=
  fixed_limit hL hc0 hc q _ (fun _ _ z A => value_cov L β k z A) (sq_nonneg (chiReal L β)) 2
    (fun _ _ ha => endpoint_bound hL hβ k ha _) _ (fun _ _ => rfl)

private def slope (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (k : Wave) :=
  (n : ℂ) * phasedPathDeficit L β (n+1) k -
    rootBracketComplex L β (F16.pathSum L n (chord L β k)) +
    rootBracketComplex L β (F16.pathSum L n (domainTerm L β k))

private theorem flux_limit (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hbc : β < c) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (k : Wave) (q : Projection) (r : ℕ) :
    Tendsto (fun a : ℕ × ℝ => avg L (finitePhasedFlux L β k q r) a.1 a.2)
      (limitFilter β c) (𝓝 (q (slope L β (r+1) k))) := by
  have hc0 := lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ β) hbc
  have hv := joint hbc.le (value_limit hL hβ hc0 hc k q (r+1))
  have hh := joint hbc.le (fixed_limit hL hc0 hc q (chord (n := r+1) L β k)
    (fun _ _ z A => chord_cov L β k z A) (by positivity) 3 (chord_bound hL hβ k)
    _ (chord_repr L β k q))
  have hg := joint hbc.le (score_limit hL hc0 hc q (growth (n := r+1) L β k)
    (growth_meas L β k) (growth_cov L β k) (growth_local L β k)
    (by positivity) 3 (growth_bound hL hβ k) _ (growth_repr hL β k q))
  have h := ((hv.const_mul ((r+1 : ℕ) : ℝ)).sub hh).add hg
  have hq (m : ℕ) (v : ℂ) : q ((m : ℂ) * v) = (m : ℝ) * q v := by
    rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  simp only [bracket,Real.toNNReal_coe,growth_mean hL hβ k] at h
  simp only [flux_avg,slope,map_add,map_sub,hq]
  exact h

private theorem projected (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Wave) (q : Projection) (r : ℕ) :
    HasDerivWithinAt (fun t => q (bracket L (value (n := r+1) L β k) t))
      (q (slope L β (r+1) k)) (Ici 0) (β : ℝ) := by
  obtain ⟨c,hbc,hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hbc' : β < c := ENNReal.coe_lt_coe.mp hbc
  have hb : (β : ℝ) ∈ Icc 0 (c : ℝ) := ⟨β.coe_nonneg,hbc'.le⟩
  have hs : Icc (0 : ℝ) (c : ℝ) ∈ 𝓝[Ici 0] (β : ℝ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (β : ℝ) < c from hbc')))
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ hs
  exact cutoff_derivative_limit atTop (convex_Icc ..) hb
    (avg L (finitePhasedValue L β k q r)) (avg L (finitePhasedFlux L β k q r)) _ _
    (fun m _ ht => (window_deriv hL β k q r m ht.1).mono Icc_subset_Ici_self)
    (fun _ ht => (value_limit hL hβ (lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ β) hbc') hc k q r).tendsto_at ht)
    (flux_limit hL hβ hbc' hc k q r)

private theorem complex_deriv {f : ℝ → ℂ} {d : ℂ} {b : ℝ}
    (h : ∀ q : Projection, HasDerivWithinAt (fun t => q (f t)) (q d) (Ici 0) b) :
    HasDerivWithinAt f d (Ici 0) b := by
  have hh := (h Complex.reCLM).ofReal_comp.add ((h Complex.imCLM).ofReal_comp.mul_const Complex.I)
  simpa only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im,Pi.add_def] using hh

end
end Auxiliary878

set_option linter.unusedVariables false in
theorem phased_deficit_path_outer_derivative_c3
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6)) :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let F (A : Fin n → Finset Site) (U : Finset Site) (k : Space) :=
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let Ch (k : Space) (A : Fin n → Finset Site) := F A (pathUnion A) k * (chordRates A : ℂ)
    let DD (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
        finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let outer (b : ℝ) :=
      rootBracketComplex L b.toNNReal (F16.pathSum L n (fun A => F A (pathUnion A) k))
    HasDerivWithinAt outer ((n : ℂ) * phasedPathDeficit L β (n + 1) k -
      brH (Ch k) + brH (DD k)) (Ici 0) (β : ℝ) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    exact Auxiliary878.complex_deriv (f := Auxiliary878.bracket L (Auxiliary878.value (n := r+1) L β k))
      (d := Auxiliary878.slope L β (r+1) k) (fun q => Auxiliary878.projected hL hβ k q r)

end Z6
