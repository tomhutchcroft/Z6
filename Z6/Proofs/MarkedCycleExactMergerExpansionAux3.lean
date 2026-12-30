module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.MarkedCycleExactMergerExpansionAux2
public import Z6.Evolution.GeneratorAux
import Z6.Evolution.Generator
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # The box merger derivative and its lattice limit -/
public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

universe u

namespace Z6.Auxiliary1102

private def boxVertex {V : Type*} {n : ℕ} (ρ : V ≃ sites n) : V ↪ Site :=
  ρ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

private def boxBond {V : Type*} {n : ℕ} (ρ : V ≃ sites n) (e : Auxiliary27.Bond V) : Bond :=
  ⟨e.1.map (boxVertex ρ), (Sym2.isDiag_map (boxVertex ρ).injective).not.mpr e.2⟩

private theorem boxBond_injective {V : Type*} {n : ℕ} (ρ : V ≃ sites n) :
    Function.Injective (boxBond ρ) := fun _ _ h =>
  Subtype.ext (Sym2.map.injective (boxVertex ρ).injective (congrArg Subtype.val h))

private theorem box_cluster_eq {V : Type*} [Fintype V] {n : ℕ} (ρ : V ≃ sites n)
    (ω : Bond → Bool) (x : V) :
    cluster (boxConfig n ω) (boxVertex ρ x) =
      (Finset.map (boxVertex ρ) (Auxiliary27.classFinset (Auxiliary27.components (ω ∘ boxBond ρ)) x) : Set Site) := by
  classical
  let e := boxVertex ρ
  have he (v : V) : e v ∈ sites n := (ρ v).property
  have hstep (u v : V) (hne : u ≠ v) :
      boxConfig n ω ⟨s(e u, e v), Sym2.mk_isDiag_iff.not.mpr (e.injective.ne hne)⟩ =
        ω (boxBond ρ ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩) := by
    have h : ∀ a ∈ s(e u, e v), ∀ i, |a i| ≤ (n : ℤ) := by
      simp only [Sym2.mem_iff]
      rintro a (rfl | rfl)
      · exact (mem_sites n _).mp (he u)
      · exact (mem_sites n _).mp (he v)
    rw [boxConfig, ite_eq_left h]
    rfl
  rw [Finset.coe_map]
  ext y
  simp only [mem_image, Finset.mem_coe, Auxiliary27.mem_classFinset, Auxiliary27.components_iff]
  change Relation.ReflTransGen _ (e x) y ↔ ∃ z, Relation.ReflTransGen _ x z ∧ e z = y
  constructor
  · intro h
    induction h with
    | refl => exact ⟨x, .refl, rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨u, hu, rfl⟩ := ih
      obtain ⟨hne, hopen⟩ := hab
      have hb : b ∈ sites n := by
        by_contra h
        have h' : ¬ (∀ a ∈ s(e u, b), ∀ i, |a i| ≤ (n : ℤ)) :=
          fun hh => h ((mem_sites n b).mpr (hh b (Sym2.mem_mk_right _ _)))
        simp only [boxConfig, ite_eq_right h', Bool.false_eq_true] at hopen
      let v := ρ.symm ⟨b, hb⟩
      have hv : e v = b := by simp [e, boxVertex, v]
      have huv : u ≠ v := fun hh => hne ((congrArg e hh).trans hv)
      refine ⟨v, hu.tail ⟨Sym2.mk_isDiag_iff.not.mpr huv, ?_⟩, hv⟩
      rw [Function.comp_apply, ← hstep u v huv]
      exact (congrArg (boxConfig n ω) (Subtype.ext (congrArg (fun z => s(e u, z)) hv))).trans hopen
  · rintro ⟨v, hv, rfl⟩
    induction hv with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      obtain ⟨hn, hp⟩ := hab
      have hh := Sym2.mk_isDiag_iff.not.mp hn
      exact ih.tail ⟨e.injective.ne hh, (hstep a b hh).trans hp⟩

private theorem integral_box_config {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (ρ : V ≃ sites n)
    (L : ℕ) (β : ℝ≥0) (f : (Auxiliary27.Bond V → Bool) → ℝ) :
    (∫ ω, f (ω ∘ boxBond ρ) ∂percolationMeasure L β) =
      ∑ η, Auxiliary2965.finiteWeight (Auxiliary2965.restrictedRate L ρ) β η * f η := by
  classical
  let μ e := ProbabilityTheory.bernoulliMeasure true false (percolationProfile L β e)
  have hm : Measurable (fun ω : Bond → Bool => ω ∘ boxBond ρ) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [← integral_map hm.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    show (percolationMeasure L β).map (fun ω => ω ∘ boxBond ρ) =
      Measure.infinitePi (fun e => μ (boxBond ρ e)) from
      PercLib.Probability.infinitePi_map_comp_injective μ (boxBond_injective ρ),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.infinitePi_singleton, tprod_fintype,
    ENNReal.toReal_prod, Auxiliary2965.finiteWeight]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have hp := coe_percolationProfile L β (boxBond ρ e)
  have hrate : bondRate L (boxBond ρ e) = Auxiliary2965.restrictedRate L ρ e.1 := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b => simp [boxBond, boxVertex, bondRate, Auxiliary2965.restrictedRate, Bridge.coe_boxKernel_mk]
  rw [hrate, neg_mul] at hp
  change (μ (boxBond ρ e)).real {η e} = _
  cases hη : η e <;> simp [μ, hp]

private theorem partitionSites_mem {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ρ : V ≃ sites n) (ω : Bond → Bool) (A : Finset Site) :
    A ∈ (Auxiliary27.partition (ω ∘ boxBond ρ)).map (Finset.mapEmbedding (boxVertex ρ)).toEmbedding ↔
      A ⊆ sites n ∧ (A : Set Site) ∈ clusters (boxConfig n ω) := by
  classical
  let η := ω ∘ boxBond ρ
  have hpart : Auxiliary27.partition η =
      Finset.univ.image (Auxiliary27.classFinset (Auxiliary27.components η)) := by
    rw [Auxiliary27.partition_eq_draft]
    congr 1
    funext x
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Auxiliary27.mem_classFinset, Auxiliary27.components_iff]
    rfl
  rw [hpart, Finset.mem_map]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨fun y hy => ?_, ⟨boxVertex ρ x, box_cluster_eq ρ ω x⟩⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy
    exact (ρ v).property
  · rintro ⟨hs, x, hx⟩
    have hmem : x ∈ sites n := hs (Finset.mem_coe.mp (hx ▸ mem_cluster_self (boxConfig n ω) x))
    let v := ρ.symm ⟨x, hmem⟩
    have hv : boxVertex ρ v = x := by simp [boxVertex, v]
    refine ⟨Auxiliary27.classFinset (Auxiliary27.components η) v, ⟨v, rfl⟩, Finset.coe_injective ?_⟩
    exact (box_cluster_eq ρ ω v).symm.trans (hv ▸ hx)

private theorem box_tupleSum_finite {V : Type*} [Fintype V] [DecidableEq V] {n r : ℕ}
    (ρ : V ≃ sites n) (ω : Bond → Bool) (g : (Fin r → Finset Site) → ℝ≥0∞) :
    tupleSum (boxScore n g) (boxConfig n ω) =
      ∑ A ∈ finiteTuples r ((Auxiliary27.partition (ω ∘ boxBond ρ)).map
        (Finset.mapEmbedding (boxVertex ρ)).toEmbedding), g A := by
  classical
  rw [sum_eq_tsum_indicator]
  unfold tupleSum
  refine tsum_congr fun A => ?_
  have hmem : A ∈ finiteTuples r ((Auxiliary27.partition (ω ∘ boxBond ρ)).map
      (Finset.mapEmbedding (boxVertex ρ)).toEmbedding) ↔
      (∀ j, A j ⊆ sites n) ∧ boxConfig n ω ∈ tupleEvent A := by
    simp_rw [mem_finiteTuples, partitionSites_mem, tupleEvent, Set.mem_ofPred_eq, forall_and]
    have hi : Function.Injective (fun j => (A j : Set Site)) ↔ Function.Injective A :=
      ⟨fun h _ _ hv => h (congrArg (fun A : Finset Site => (A : Set Site)) hv), fun h => Finset.coe_injective.comp h⟩
    rw [hi]
    tauto
  simp only [Set.indicator_apply, Finset.mem_coe, hmem, boxScore]
  split_ifs <;> simp_all

@[expose] noncomputable def finiteGenerator {V : Type*} [DecidableEq V]
    (J : Sym2 V → ℝ) (f : Finset (Finset V) → ℝ) (P : Finset (Finset V)) : ℝ :=
  (1 / 2) * ∑ p ∈ P.offDiag, (∑ x ∈ p.1, ∑ y ∈ p.2, J s(x, y)) *
    (f (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) - f P)

noncomputable def boxMoment {r : ℕ} (L n : ℕ) (b : ℝ)
    (W : (Fin r → Finset Site) → ℝ≥0∞) : ℝ :=
  (∫⁻ ω, tupleSum (boxScore n W) (boxConfig n ω) ∂percolationMeasure L b.toNNReal).toReal

private theorem boxMoment_eq_finite {V : Type*} [Fintype V] [DecidableEq V] {n r : ℕ}
    (L : ℕ) (ρ : V ≃ sites n) (b : ℝ) (W : (Fin r → Finset Site) → ℝ≥0∞)
    (hW : ∀ A, W A ≠ ⊤) :
    boxMoment L n b W =
      ∑ η, Auxiliary2965.finiteWeight (Auxiliary2965.restrictedRate L ρ) b.toNNReal η *
        ∑ A ∈ finiteTuples r ((Auxiliary27.partition η).map (Finset.mapEmbedding (boxVertex ρ)).toEmbedding),
          (W A).toReal := by
  classical
  let f (η : Auxiliary27.Bond V → Bool) : ℝ≥0∞ :=
    ∑ A ∈ finiteTuples r ((Auxiliary27.partition η).map (Finset.mapEmbedding (boxVertex ρ)).toEmbedding), W A
  have hf (η) : f η ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => hW _
  let μ := percolationMeasure L b.toNNReal
  have he : (∫⁻ ω, tupleSum (boxScore n W) (boxConfig n ω) ∂μ) =
      ∫⁻ ω, f (ω ∘ boxBond ρ) ∂μ :=
    lintegral_congr fun ω => box_tupleSum_finite ρ ω W
  have hfin : (∫⁻ ω, f (ω ∘ boxBond ρ) ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => ∑ η, f η) fun ω =>
      Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ _))
    rw [lintegral_const]
    rw [measure_univ, mul_one]
    exact ENNReal.sum_ne_top.mpr (fun η _ => hf η)
  have hm : Measurable (fun ω : Bond → Bool => ω ∘ boxBond ρ) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  unfold boxMoment
  have hmf : AEMeasurable (fun ω => f (ω ∘ boxBond ρ)) μ :=
    ((show Measurable f from Measurable.of_discrete).comp hm).aemeasurable
  rw [he, ← integral_toReal hmf (ae_lt_top' hmf hfin)]
  exact (integral_box_config ρ L b.toNNReal (fun η => (f η).toReal)).trans (by
    simp only [f, ENNReal.toReal_sum (fun A _ => hW A)])

private theorem boxMoment_continuous {n r : ℕ} (L : ℕ) (W : (Fin r → Finset Site) → ℝ≥0∞)
    (hW : ∀ A, W A ≠ ⊤) : Continuous (fun b => boxMoment L n b W) := by
  classical
  simp_rw [boxMoment_eq_finite L (Equiv.refl (sites n)) _ W hW]
  apply continuous_finsetSum
  intro η _
  refine Continuous.mul ?_ continuous_const
  unfold Auxiliary2965.finiteWeight
  apply continuous_finsetProd
  intro e _
  split_ifs <;> fun_prop

private theorem finiteRates_eq_mergeRate {V : Type*} {n : ℕ} (L : ℕ) (ρ : V ≃ sites n)
    (A B : Finset V) :
    (∑ a ∈ A, ∑ b ∈ B, Auxiliary2965.restrictedRate L ρ s(a,b)) =
      (mergeRate L (A.map (boxVertex ρ) : Finset Site)
        (B.map (boxVertex ρ) : Finset Site)).toReal := by
  classical
  rw [mergeRate_finsets, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), Finset.sum_map]
  simp_rw [ENNReal.toReal_ofReal (attachWeight_nonneg L _ _), attachWeight, Finset.sum_map]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [Auxiliary2965.restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk]
    rfl

private theorem boxGenerator_eq_site {V : Type*} [DecidableEq V] {n : ℕ}
    (L : ℕ) (ρ : V ≃ sites n) (f : Finset (Finset Site) → ℝ) (P : Finset (Finset V)) :
    let e := (Finset.mapEmbedding (boxVertex ρ)).toEmbedding
    let π := P.map e
    finiteGenerator (Auxiliary2965.restrictedRate L ρ) (fun Q => f (Q.map e)) P =
      (1 / 2 : ℝ) * ∑ p ∈ π.offDiag, (mergeRate L p.1 p.2).toReal *
        (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π) := by
  classical
  intro e π
  unfold finiteGenerator
  congr 1
  have he₁ (p : Finset V × Finset V) : (e.prodMap e) p = (e p.1, e p.2) := rfl
  have he : π.offDiag = P.offDiag.map (e.prodMap e) := by
    ext ⟨U,V⟩
    simp only [Finset.mem_offDiag, Finset.mem_map, he₁, Prod.mk.injEq, π]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hne⟩
      exact ⟨(u,v), ⟨hu, hv, fun h => hne (congrArg e h)⟩, ⟨rfl,rfl⟩⟩
    · rintro ⟨⟨u,v⟩, ⟨hu,hv,hne⟩, h⟩
      have h₁ : e u = U := h.1
      have h₂ : e v = V := h.2
      exact ⟨⟨u,hu,h₁⟩, ⟨v,hv,h₂⟩, h₁ ▸ h₂ ▸ (e.injective.ne hne)⟩
  rw [he, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [finiteRates_eq_mergeRate]
  simp only [he₁]
  rw [Finset.map_insert, Finset.map_erase, Finset.map_erase]
  have hmap : e (p.1 ∪ p.2) = e p.1 ∪ e p.2 := Finset.map_union _ _
  rw [hmap]
  rfl

structure ConnectedScore (L : ℕ) where
  rank : ℕ
  rank_ne_zero : NeZero rank
  degree : ℕ
  weight : (Fin rank → Finset Site) → ℝ≥0∞
  connected : ∀ A, weight A ≠ 0 → @connectedTuple rank rank_ne_zero L A
  polynomial : ∀ A (M : ℕ), (∀ j, (A j).card ≤ M) → weight A ≤ (M : ℝ≥0∞) ^ degree

private theorem ConnectedScore.finite {L : ℕ} (g : ConnectedScore L)
    (A : Fin g.rank → Finset Site) : g.weight A ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    (g.polynomial A (∑ j, (A j).card) (fun j => Finset.single_le_sum
      (f := fun i => (A i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))

structure TruncationEstimates (L : ℕ) (β₂ : ℝ≥0) where
  same_cluster : ∀ (n k : ℕ) (x : Site) (ω : Bond → Bool),
    (∀ i, |x i| + k + L ≤ (n : ℤ)) →
    (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (k : ℤ)) →
    cluster (boxConfig n ω) x = cluster ω x
  c : ℝ
  C : ℝ
  hc : 0 < c
  hC : 0 ≤ C
  radius : ∀ β : ℝ≥0, β ≤ β₂ → ∀ k : ℕ,
    percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (k : ℝ) ≤ ‖y‖} ≤
      ENNReal.ofReal (C * Real.exp (-(c * k)))

@[expose] noncomputable def latticeMoment {r : ℕ} (L : ℕ) (b : ℝ)
    (W : (Fin r → Finset Site) → ℝ≥0∞) : ℝ :=
  (∫⁻ ω, tupleSum W ω ∂percolationMeasure L b.toNNReal).toReal

theorem ConnectedScore.exhaustion {L : ℕ} {β₂ : ℝ≥0}
    (h : TruncationEstimates L β₂) (g : ConnectedScore L) :
    (∀ (β : ℝ≥0), β ≤ β₂ → (∫⁻ ω, tupleSum g.weight ω ∂percolationMeasure L β) < ⊤) ∧
      TendstoUniformlyOn (fun n b => boxMoment L n b g.weight)
        (fun b => latticeMoment L b g.weight) atTop (Icc (0 : ℝ) (β₂ : ℝ)) := by
  let _ := g.rank_ne_zero
  exact box_exhaustion β₂ h.same_cluster h.c h.C h.hc h.hC h.radius g.weight
    g.connected g.polynomial

private theorem tendstoUniformlyOn_finite_sum {ι : Type*} (S : Finset ι) {U : Set ℝ}
    {F : ι → ℕ → ℝ → ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, TendstoUniformlyOn (F i) (f i) atTop U) :
    TendstoUniformlyOn (fun n b => ∑ i ∈ S, F i n b) (fun b => ∑ i ∈ S, f i b) atTop U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simp [hε]
  | insert i S hi ih =>
    have hs := (h i (Finset.mem_insert_self i S)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    change TendstoUniformlyOn (fun n b => F i n b + ∑ j ∈ S, F j n b)
      (fun b => f i b + ∑ j ∈ S, f j b) atTop U at hs
    simpa only [Finset.sum_insert hi] using hs

private theorem derivative_from_box_scores {L : ℕ} {β₂ : ℝ≥0}
    (htr : TruncationEstimates L β₂) {ι : Type*} (S : Finset ι)
    (g : ConnectedScore L) (terms : ι → ConnectedScore L) (coeff : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht₂ : t < (β₂ : ℝ))
    (hd : ∀ n x, 0 ≤ x → HasDerivWithinAt (fun b => boxMoment L n b g.weight)
      (∑ i ∈ S, coeff i * boxMoment L n x (terms i).weight) (Ici 0) x) :
    HasDerivWithinAt (fun b => latticeMoment L b g.weight)
      (∑ i ∈ S, coeff i * latticeMoment L t (terms i).weight) (Ici 0) t := by
  refine limit_derivative (G := fun n x => ∑ i ∈ S, coeff i * boxMoment L n x (terms i).weight)
    (g := fun x => ∑ i ∈ S, coeff i * latticeMoment L x (terms i).weight)
    ht ht₂ ?_ (fun n x hx => hd n x hx.1)
    (fun x hx => (g.exhaustion htr).2.tendsto_at hx) ?_
  · intro n
    exact (continuous_finsetSum _ fun i _ =>
      (boxMoment_continuous L (terms i).weight (terms i).finite).const_mul _).continuousOn
  · apply tendstoUniformlyOn_finite_sum
    intro i _
    exact Real.uniformContinuous_const_mul.comp_tendstoUniformlyOn ((terms i).exhaustion htr).2

private noncomputable def partitionMoment {r : ℕ}
    (W : (Fin r → Finset Site) → ℝ≥0∞) (P : Finset (Finset Site)) : ℝ :=
  ∑ A ∈ finiteTuples r P, (W A).toReal

@[expose] def BoxGeneratorLaw {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (L : ℕ) (ρ : V ≃ sites n) : Prop :=
  let J := Auxiliary2965.restrictedRate L ρ
  ∀ (f : Finset (Finset V) → ℝ) (t : ℝ), 0 ≤ t →
    HasDerivAt (fun b => ∑ η : Auxiliary27.Bond V → Bool, Auxiliary2965.finiteWeight J b η * f (Auxiliary27.partition η))
      (∑ η : Auxiliary27.Bond V → Bool, Auxiliary2965.finiteWeight J t η * finiteGenerator J f (Auxiliary27.partition η)) t

private theorem box_scores_derivative {V : Type*} [Fintype V] [DecidableEq V] {n L : ℕ}
    (ρ : V ≃ sites n) (hLaw : BoxGeneratorLaw L ρ) {ι : Type*} (S : Finset ι)
    (g : ConnectedScore L) (terms : ι → ConnectedScore L) (coeff : ι → ℝ)
    (hgen : ∀ P : Finset (Finset Site), (∀ U ∈ P, ∀ V ∈ P, U ≠ V → Disjoint U V) →
      (∀ U ∈ P, U.Nonempty) →
      (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, (mergeRate L p.1 p.2).toReal *
        (partitionMoment g.weight (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) -
          partitionMoment g.weight P)) =
        ∑ i ∈ S, coeff i * partitionMoment (terms i).weight P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun b => boxMoment L n b g.weight)
      (∑ i ∈ S, coeff i * boxMoment L n t (terms i).weight) (Ici 0) t := by
  classical
  let e := (Finset.mapEmbedding (boxVertex ρ)).toEmbedding
  let P (η : Auxiliary27.Bond V → Bool) := (Auxiliary27.partition η).map e
  let J := Auxiliary2965.restrictedRate L ρ
  let f (Q : Finset (Finset V)) := partitionMoment g.weight (Q.map e)
  have hpt (η : Auxiliary27.Bond V → Bool) :
      finiteGenerator J f (Auxiliary27.partition η) =
        ∑ i ∈ S, coeff i * partitionMoment (terms i).weight (P η) := by
    rw [show finiteGenerator J f (Auxiliary27.partition η) = _ from
      boxGenerator_eq_site L ρ (partitionMoment g.weight) (Auxiliary27.partition η)]
    let ω := Function.extend (boxBond ρ) η (fun _ => false)
    have hη : ω ∘ boxBond ρ = η := Function.extend_comp (boxBond_injective ρ) η (fun _ => false)
    have hmem (U : Finset Site) (hU : U ∈ P η) :
        (U : Set Site) ∈ clusters (boxConfig n ω) :=
      ((partitionSites_mem ρ ω U).mp (by simpa only [P, hη] using hU)).2
    apply hgen
    · intro U hU V hV hUV
      apply Finset.disjoint_left.mpr
      intro x hxU hxV
      obtain ⟨u, hu⟩ := hmem U hU
      obtain ⟨v, hv⟩ := hmem V hV
      have hux : x ∈ cluster (boxConfig n ω) u := by rw [hu]; exact hxU
      have hvx : x ∈ cluster (boxConfig n ω) v := by rw [hv]; exact hxV
      exact hUV (Finset.coe_injective (hu.symm.trans ((cluster_eq_of_mem hux).symm.trans
        ((cluster_eq_of_mem hvx).trans hv))))
    · intro U hU
      obtain ⟨x, hx⟩ := hmem U hU
      exact ⟨x, Finset.mem_coe.mp (hx ▸ mem_cluster_self (boxConfig n ω) x)⟩
  have hexp {b : ℝ} (hb : 0 ≤ b) (q : ConnectedScore L) :
      boxMoment L n b q.weight =
        ∑ η, Auxiliary2965.finiteWeight J b η * partitionMoment q.weight (P η) := by
    rw [boxMoment_eq_finite L ρ b q.weight q.finite, Real.coe_toNNReal b hb]
    rfl
  have hderiv := hLaw f t ht
  have hd : HasDerivWithinAt (fun b => ∑ η, Auxiliary2965.finiteWeight J b η * f (Auxiliary27.partition η))
      (∑ η, Auxiliary2965.finiteWeight J t η * finiteGenerator J f (Auxiliary27.partition η)) (Ici 0) t :=
    hderiv.hasDerivWithinAt
  refine (hd.congr_deriv ?_).congr_of_mem (fun b hb => hexp hb g) ht
  simp_rw [hpt, hexp ht, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun η _ => by ring

@[expose] noncomputable def attachmentScore {r : ℕ} [NeZero r] (L : ℕ)
    (a : Fin r → ℕ) (j : Fin r) (m : ℕ) (D : Fin (r + 1) → Finset Site) : ℝ≥0∞ :=
  cycleScore L a (Fin.init D) * (mergeRate L (D j.castSucc) (D (Fin.last r)) *
    (D (Fin.last r)).card ^ m)

theorem attachmentScore_connected {L r : ℕ} [NeZero r] (a : Fin r → ℕ)
    (j : Fin r) (m : ℕ) (D : Fin (r + 1) → Finset Site)
    (h : attachmentScore L a j m D ≠ 0) : connectedTuple L D := by
  have h₁ : cycleScore L a (Fin.init D) ≠ 0 := fun h₀ => h (by simp [attachmentScore, h₀])
  have h₂ : mergeRate L (D j.castSucc) (D (Fin.last r)) ≠ 0 :=
    fun h₀ => h (by simp [attachmentScore, h₀])
  have hc := rootedProduct_connected (L := L) (Fin.init D) (fun h₀ => h₁ (by simp [cycleScore, h₀]))
  refine ⟨by simpa only [Fin.init, Fin.castSucc_zero'] using hc.1, fun k => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) k
  · intro _
    exact ⟨j.castSucc, Fin.castSucc_lt_last j, contact_near h₂⟩
  · intro hi
    have hin : i ≠ 0 := fun h => hi (by simp [h])
    obtain ⟨u, hu, x, hx, y, hy, hL⟩ := hc.2 i hin
    exact ⟨u.castSucc, hu, x, hx, y, hy, hL⟩

theorem attachmentScore_bound {L r : ℕ} [NeZero r] (hL : 1 ≤ L) (a : Fin r → ℕ)
    (j : Fin r) (m : ℕ) (D : Fin (r + 1) → Finset Site)
    (M : ℕ) (hM : ∀ k, (D k).card ≤ M) :
    attachmentScore L a j m D ≤ (M : ℝ≥0∞) ^ (r + (∑ k, a k) + (1 + m)) := by
  rw [attachmentScore, pow_add, pow_add (m := 1), pow_one]
  gcongr
  · exact cycleScore_bound hL a (Fin.init D) M (fun k => hM k.castSucc)
  · exact (Auxiliary243.mergeRate_le_card hL _ _).trans (by exact_mod_cast hM j.castSucc)
  · exact_mod_cast hM (Fin.last r)

@[expose] def reduceMark {r : ℕ} (a : Fin r → ℕ) (j : Fin r) (k : ℕ) : Fin r → ℕ :=
  Function.update a j (a j - k)

private theorem cycleScore_reduce {L r d : ℕ} [NeZero r]
    (m : Fin d → Fin r) (A : Fin r → Finset Site) (j : Fin r) (k : ℕ) :
    cycleScore L (reduceMark (markVector (List.ofFn m)) j k) A =
      rootedProduct L 0 A * ((A j).card : ℝ≥0∞) ^ (markVector (List.ofFn m) j - k) *
        ∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ≥0∞) := by
  classical
  rw [cycleScore, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j,
      ((A i).card : ℝ≥0∞) ^ reduceMark (markVector (List.ofFn m)) j k i) =
      ∏ v ∈ Finset.univ.filter (fun v => m v ≠ j), ((A (m v)).card : ℝ≥0∞) := by
    calc
      _ = ∏ i ∈ Finset.univ.erase j, ((A i).card : ℝ≥0∞) ^ markVector (List.ofFn m) i := by
        exact Finset.prod_congr rfl fun i hi => by rw [reduceMark, Function.update_of_ne
          (Finset.ne_of_mem_erase hi)]
      _ = _ := by
        simp_rw [markVector, List.count_ofFn, ← Finset.prod_const]
        rw [Finset.prod_fiberwise_eq_prod_filter']
        simp
  rw [he, reduceMark, Function.update_self]
  ac_rfl

private theorem growthScore_eq_attachment {L r d : ℕ} [NeZero r]
    (m : Fin d → Fin r) (j : Fin r) (A : Fin r → Finset Site) (B : Finset Site)
    (hm : markVector (List.ofFn m) j ≤ 2) :
    let a := markVector (List.ofFn m)
    growthScore L m j A B =
      (a j : ℝ) * (attachmentScore L (reduceMark a j 1) j 1 (Fin.snoc A B)).toReal +
        if a j = 2 then (attachmentScore L (reduceMark a j 2) j 2 (Fin.snoc A B)).toReal else 0 := by
  classical
  dsimp only [growthScore]
  rw [mark_attachment_increment _ _ hm]
  simp only [attachmentScore, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc, cycleScore_reduce,
    ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow, ENNReal.toReal_natCast, pow_one]
  split_ifs with h
  · rw [h, Nat.sub_self, pow_zero]
    ring
  · ring

@[expose] def splitPosition {r d : ℕ} (m : Fin d → Fin r) (j : Fin r) (S : Finset (Fin d))
    (v : Fin d) : Fin (r + 1) :=
  if m v < j then (m v).castSucc
  else if j < m v then (m v).succ
  else if v ∈ S then j.succ else j.castSucc

@[expose] noncomputable def cycleTerm {r : ℕ} [NeZero r] {L : ℕ}
    (hL : 1 ≤ L) (a : Fin r → ℕ) : ConnectedScore L where
  rank := r
  rank_ne_zero := inferInstance
  degree := r + ∑ j, a j
  weight := cycleScore L a
  connected := fun A h => rootedProduct_connected A (fun hA => h (by simp [cycleScore, hA]))
  polynomial := cycleScore_bound hL a

@[expose] noncomputable def attachmentTerm {r : ℕ} [NeZero r] {L : ℕ}
    (hL : 1 ≤ L) (a : Fin r → ℕ) (j : Fin r) (k : ℕ) : ConnectedScore L where
  rank := r + 1
  rank_ne_zero := inferInstance
  degree := r + (∑ l, a l) + (1 + k)
  weight := attachmentScore L a j k
  connected := attachmentScore_connected a j k
  polynomial := attachmentScore_bound hL a j k

@[expose] noncomputable def chordTerm {r : ℕ} [NeZero r] {L : ℕ}
    (hL : 1 ≤ L) (a : Fin r → ℕ) (i j : Fin r) : ConnectedScore L where
  rank := r
  rank_ne_zero := inferInstance
  degree := r + (∑ l, a l) + 1
  weight := fun A => cycleScore L a A * mergeRate L (A i) (A j)
  connected := fun A h => (cycleTerm hL a).connected A (fun hA => h (mul_eq_zero.mpr (Or.inl hA)))
  polynomial := fun A M hM => by
    rw [pow_succ]
    gcongr
    · exact cycleScore_bound hL a A M hM
    · exact (Auxiliary243.mergeRate_le_card hL _ _).trans (by exact_mod_cast hM i)

abbrev SplitChoice {r d : ℕ} (m : Fin d → Fin r) :=
  Σ j : Fin r, ↥(Finset.univ.filter (fun v => m v = j)).powerset

abbrev FluxIndex {r d : ℕ} (m : Fin d → Fin r) :=
  SplitChoice m ⊕ ((Fin r × Fin 2) ⊕ (Fin r × Fin r))

@[expose] noncomputable def fluxTerm {r d : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L)
    (m : Fin d → Fin r) : FluxIndex m → ConnectedScore L :=
  Sum.elim (fun q => cycleTerm hL (markVector (List.ofFn (splitPosition m q.1 q.2.val))))
    (Sum.elim (fun q => attachmentTerm hL (reduceMark (markVector (List.ofFn m)) q.1 (q.2.val + 1))
      q.1 (q.2.val + 1)) (fun q => chordTerm hL (markVector (List.ofFn m)) q.1 q.2))

@[expose] noncomputable def fluxCoefficient {r d : ℕ} (m : Fin d → Fin r) : FluxIndex m → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun q => if q.2 = 0 then (markVector (List.ofFn m) q.1 : ℝ)
    else if markVector (List.ofFn m) q.1 = 2 then 1 else 0)
      (fun q => if q.1 < q.2 then -1 else 0))

private theorem partition_flux_sum {r d : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L)
    (m : Fin d → Fin r) (P : Finset (Finset Site))
    (hm : ∀ j, markVector (List.ofFn m) j ≤ 2) :
    let a := markVector (List.ofFn m)
    (∑ q : FluxIndex m, fluxCoefficient m q * partitionMoment (fluxTerm hL m q).weight P) =
      (∑ j : Fin r, ∑ A ∈ finiteTuples (r+1) P,
        (∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
          cycleScore L (markVector (List.ofFn (splitPosition m j S))) A).toReal) +
      (∑ j, ∑ A ∈ finiteTuples r P,
        ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), growthScore L m j A V) -
      (∑ A ∈ finiteTuples r P, (cycleScore L a A).toReal *
        ∑ j, ∑ k, if j < k then (mergeRate L (A j) (A k)).toReal else 0) := by
  classical
  intro a
  have hs (j : Fin r) :
      (∑ q : ↥(Finset.univ.filter (fun v => m v = j)).powerset,
        partitionMoment (cycleTerm hL (markVector (List.ofFn (splitPosition m j q.val)))).weight P) =
        ∑ A ∈ finiteTuples (r+1) P,
          (∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
            cycleScore L (markVector (List.ofFn (splitPosition m j S))) A).toReal := by
    simp only [partitionMoment, cycleTerm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    let f (S : Finset (Fin d)) := cycleScore L (markVector (List.ofFn (splitPosition m j S))) A
    change (∑ x : ↥(Finset.univ.filter (fun v => m v = j)).powerset, (f x.val).toReal) = _
    change _ = (∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset, f S).toReal
    rw [ENNReal.toReal_sum (f := f) (fun S _ => (cycleTerm hL
      (markVector (List.ofFn (splitPosition m j S)))).finite A)]
    exact Finset.sum_attach (M := ℝ) _ (fun S => (f S).toReal)
  have hg (j : Fin r) (k : ℕ) :
      partitionMoment (attachmentTerm hL (reduceMark a j k) j k).weight P =
        ∑ A ∈ finiteTuples r P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
          (attachmentScore L (reduceMark a j k) j k (Fin.snoc A V)).toReal := by
    unfold partitionMoment
    change (∑ C ∈ finiteTuples (r+1) P, (attachmentScore L (reduceMark a j k) j k C).toReal) = _
    rw [← sum_cross_reindex P (Fin.last r)]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    congr 2
    funext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · rw [Fin.insertNth_apply_same, Fin.snoc_last]
    · rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove, Fin.succAbove_last, Fin.snoc_castSucc]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
    fluxCoefficient, fluxTerm, Sum.elim_inl, Sum.elim_inr, one_mul, hs]
  have h₁ : (∑ i : Fin r, ∑ k : Fin 2,
      (if k = 0 then (a i : ℝ) else if a i = 2 then 1 else 0) *
        partitionMoment (attachmentTerm hL (reduceMark a i (k.val+1)) i (k.val+1)).weight P) =
      ∑ j, ∑ A ∈ finiteTuples r P,
        ∑ V ∈ P.filter (fun V => ∀ k, A k ≠ V), growthScore L m j A V := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [hg j 1, hg j 2]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun V _ => ?_
    rw [growthScore_eq_attachment m j A V (hm j)]
    dsimp only [a]
    split_ifs <;> simp
  have h₂ : (∑ i : Fin r, ∑ j : Fin r, (if i < j then -1 else 0) *
      partitionMoment (chordTerm hL a i j).weight P) =
      -(∑ A ∈ finiteTuples r P, (cycleScore L a A).toReal *
        ∑ j, ∑ k, if j < k then (mergeRate L (A j) (A k)).toReal else 0) := by
    simp only [partitionMoment, chordTerm, ENNReal.toReal_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := finiteTuples r P)]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h₁, h₂, sub_eq_add_neg, add_assoc]

theorem exists_right_subcritical {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∃ β₂ : ℝ≥0, β < β₂ ∧ (β₂ : ℝ≥0∞) < criticalIntensity L := by
  obtain ⟨b, hbβ, hb⟩ := exists_between hβ
  have htop : b ≠ ⊤ := ne_top_of_lt hb
  refine ⟨b.toNNReal, ?_, ?_⟩
  · exact ENNReal.coe_lt_coe.mp (by rw [ENNReal.coe_toNNReal htop]; exact hbβ)
  · rwa [ENNReal.coe_toNNReal htop]

theorem lattice_flux_evaluate {r d : ℕ} [NeZero r] {L : ℕ}
    (hL : 1 ≤ L) (m : Fin d → Fin r) (β : ℝ≥0) :
    let a := markVector (List.ofFn m)
    (∑ i : FluxIndex m, fluxCoefficient m i * latticeMoment L β (fluxTerm hL m i).weight) =
      (∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        latticeMoment L β (cycleScore L (markVector (List.ofFn (splitPosition m j S))))) +
      (∑ j, ((a j : ℝ) * latticeMoment L β (attachmentScore L (reduceMark a j 1) j 1) +
        if a j = 2 then latticeMoment L β (attachmentScore L (reduceMark a j 2) j 2) else 0)) -
      (∑ i, ∑ j, if i < j then
        latticeMoment L β (fun A => cycleScore L a A * mergeRate L (A i) (A j)) else 0) := by
  classical
  intro a
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, fluxCoefficient,
    fluxTerm, Sum.elim_inl, Sum.elim_inr, one_mul, cycleTerm, attachmentTerm, chordTerm]
  have hs (j : Fin r) :
      (∑ q : ↥(Finset.univ.filter (fun v => m v = j)).powerset,
        latticeMoment L β (cycleScore L (markVector (List.ofFn (splitPosition m j q.val))))) =
      ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        latticeMoment L β (cycleScore L (markVector (List.ofFn (splitPosition m j S)))) :=
    Finset.sum_attach (M := ℝ) _ (fun S => latticeMoment L β
      (cycleScore L (markVector (List.ofFn (splitPosition m j S)))))
  simp_rw [hs, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    ite_true, ite_mul, one_mul, zero_mul, neg_one_mul,
    ← Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc, apply_ite (Neg.neg : ℝ → ℝ), neg_zero]
  rfl

private theorem finite_partition_flux {r d : ℕ} [NeZero r] {L : ℕ}
    (hL : 1 ≤ L) (hr : 2 ≤ r) (m : Fin d → Fin r) (hm : ∀ j, markVector (List.ofFn m) j ≤ 2)
    (P : Finset (Finset Site))
    (hP : ∀ U ∈ P, ∀ V ∈ P, U ≠ V → Disjoint U V) (hn : ∀ U ∈ P, U.Nonempty) :
    let g := cycleTerm hL (markVector (List.ofFn m))
    (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, (mergeRate L p.1 p.2).toReal *
      (partitionMoment g.weight (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) -
        partitionMoment g.weight P)) =
      ∑ i : FluxIndex m, fluxCoefficient m i * partitionMoment (fluxTerm hL m i).weight P := by
  classical
  intro g
  obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 2 := ⟨r - 2, by omega⟩
  rw [partition_flux_sum hL m P hm]
  exact finite_partition_expansion hL m P hP hn

theorem uncentered_marked_derivative {r d : ℕ} [NeZero r] {L : ℕ} {β₂ : ℝ≥0}
    (hL : 1 ≤ L) (hr : 2 ≤ r) (htr : TruncationEstimates L β₂)
    (hLaw : ∀ n, BoxGeneratorLaw L (Equiv.ulift.{u} : ULift.{u} (sites n) ≃ sites n))
    (m : Fin d → Fin r) (hm : ∀ j, markVector (List.ofFn m) j ≤ 2)
    (β : ℝ≥0) (hβ₂ : β < β₂) :
    let g := cycleTerm hL (markVector (List.ofFn m))
    HasDerivWithinAt (fun b => latticeMoment L b g.weight)
      (∑ i : FluxIndex m, fluxCoefficient m i * latticeMoment L β (fluxTerm hL m i).weight)
      (Ici 0) (β : ℝ) := by
  classical
  intro g
  refine derivative_from_box_scores htr Finset.univ g (fluxTerm hL m) (fluxCoefficient m)
    (NNReal.coe_nonneg β) (by exact_mod_cast hβ₂) fun n t ht => ?_
  exact box_scores_derivative Equiv.ulift (hLaw n) Finset.univ g (fluxTerm hL m)
    (fluxCoefficient m) (finite_partition_flux hL hr m hm) ht

end Z6.Auxiliary1102
