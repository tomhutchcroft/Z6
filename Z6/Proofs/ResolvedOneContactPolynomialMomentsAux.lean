module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivity
import Z6.Spatial.PivotalPathSwitchingAux

/-! # One-contact polynomial moments: configuration lemmas -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary530

/-- A cluster disjoint from `A` is unchanged by closing every bond at `A`. -/
theorem cluster_closeAt_eq_of_disjoint {ω : Bond → Bool} {A : Finset (Fin 6 → ℤ)}
    {c : Fin 6 → ℤ} (h : ∀ u ∈ cluster ω c, u ∉ A) :
    cluster (closeAt A ω) c = cluster ω c := by
  apply Set.Subset.antisymm
  · intro z hz
    exact isUpperSet_connection c z (Auxiliary13.closeAt_le A ω) hz
  · intro z hz
    change Relation.ReflTransGen _ c z at hz ⊢
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b d hpath hedge ih =>
      obtain ⟨hne, hopen⟩ := hedge
      have hb : b ∉ A := h b hpath
      have hd : d ∉ A := h d (Relation.ReflTransGen.tail hpath ⟨hne, hopen⟩)
      refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
      unfold closeAt
      rw [ite_eq_right]
      · exact hopen
      · rintro ⟨u, hu, humem⟩
        rcases Sym2.mem_iff.mp humem with rfl | rfl
        · exact hb hu
        · exact hd hu

theorem update_closeAt (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) :
    Function.update (closeAt A ω) e false = closeAt A (Function.update ω e false) := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp only [Function.update_self, closeAt]
    split_ifs <;> rfl
  · simp only [Function.update_of_ne h, closeAt]

/-- The pivotal bonds between two sites of a cluster off the root cluster are the same in the
configuration with every bond at the root cluster closed. -/
theorem pivotalBonds_closeAt (ω : Bond → Bool) (A : Finset (Fin 6 → ℤ))
    (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ))) {c : Fin 6 → ℤ} (hc : c ∉ A) (y : Fin 6 → ℤ) :
    pivotalBonds (closeAt A ω) c y = pivotalBonds ω c y := by
  have hdis : ∀ u ∈ cluster ω c, u ∉ A := fun u hu =>
    Auxiliary49.cluster_disjoint_of_root_cluster_eq ω A hA hc hu
  have hcl : cluster (closeAt A ω) c = cluster ω c := cluster_closeAt_eq_of_disjoint hdis
  ext e
  simp only [pivotalBonds, Set.mem_ofPred_eq]
  have hup : cluster (Function.update ω e false) c = cluster (closeAt A (Function.update ω e false)) c := by
    symm
    refine cluster_closeAt_eq_of_disjoint fun u hu => hdis u ?_
    exact cluster_mono (fun e' => by
      by_cases h : e' = e
      · subst h; simp
      · simp [Function.update_of_ne h]) c hu
  rw [update_closeAt, ← hup, hcl]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Bool.le_iff_imp.1 (Auxiliary13.closeAt_le A ω e) h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    by_contra hη
    have hη' : closeAt A ω e = false := by simpa using hη
    apply h3
    rw [hup, ← update_closeAt, Function.update_eq_self_iff.mpr hη'.symm, hcl]
    exact h2

/-- The weight `g` of the statement, with the polynomial of the shape `A` and the marked cluster
`F` of the one-contact pair law. -/
noncomputable def gfull (L : ℕ) (β : ℝ≥0) (j₁ j₂ j₃ j₄ : ℕ) (ω : Bond → Bool)
    (A F : Set (Fin 6 → ℤ)) (c y : Fin 6 → ℤ) : ℝ≥0∞ :=
  let q := (pivotalDist ω c y : ℝ) /
    (clockScale L β * Real.sqrt (normalizedVolume L β F))
  ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
    (1 + finLift (shapeSpread L β) A) ^ j₂ *
    (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)

/-- The polynomial of the shape `A`. -/
noncomputable def pw (L : ℕ) (β : ℝ≥0) (j₁ j₂ : ℕ) (A : Set (Fin 6 → ℤ)) : ℝ :=
  (1 + normalizedVolume L β A) ^ j₁ * (1 + finLift (shapeSpread L β) A) ^ j₂

/-- The part of `g ^ s` that depends on the marked cluster `F`. -/
noncomputable def gterm (L : ℕ) (β : ℝ≥0) (j₃ j₄ s : ℕ) (η : Bond → Bool)
    (F : Set (Fin 6 → ℤ)) (c y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + normalizedVolume L β F) ^ (s * j₃) *
    (1 + (pivotalDist η c y : ℝ) / (clockScale L β * Real.sqrt (normalizedVolume L β F))) ^ (s * j₄))

theorem gfull_pow (L : ℕ) (β : ℝ≥0) (j₁ j₂ j₃ j₄ s : ℕ) (ω : Bond → Bool)
    (A F : Set (Fin 6 → ℤ)) (c y : Fin 6 → ℤ)
    (hA : 0 ≤ pw L β j₁ j₂ A) (hF : 0 ≤ 1 + normalizedVolume L β F)
    (hq : 0 ≤ 1 + (pivotalDist ω c y : ℝ) /
      (clockScale L β * Real.sqrt (normalizedVolume L β F))) :
    gfull L β j₁ j₂ j₃ j₄ ω A F c y ^ s =
      ENNReal.ofReal (pw L β j₁ j₂ A ^ s) * gterm L β j₃ j₄ s ω F c y := by
  unfold gfull gterm pw at *
  simp only
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j₃ s, mul_comm j₄ s]
  ring

theorem tsum_interaction_attach (L : ℕ) (A : Finset (Fin 6 → ℤ)) (c : Fin 6 → ℤ) :
    (∑' b : (A : Set (Fin 6 → ℤ)), ENNReal.ofReal (interaction L (c - b))) =
      ENNReal.ofReal (attachWeight L A c) := by
  unfold attachWeight
  calc
    _ = ∑ a ∈ A, ENNReal.ofReal (interaction L (c - a)) := by
      simpa using (Finset.tsum_subtype A
        (fun a : Fin 6 → ℤ => ENNReal.ofReal (interaction L (c - a))))
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]

/-- The exterior sum of the part of `g ^ s` that depends on the marked cluster. -/
noncomputable def Qfun (L : ℕ) (β : ℝ≥0) (j₃ j₄ s : ℕ) (A : Finset (Fin 6 → ℤ))
    (η : Bond → Bool) : ℝ≥0∞ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
    ∑' y : cluster η x, gterm L β j₃ j₄ s η (cluster η x) x y

theorem pivotalDist_closeAt (ω : Bond → Bool) (A : Finset (Fin 6 → ℤ))
    (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ))) {c : Fin 6 → ℤ} (hc : c ∉ A) (y : Fin 6 → ℤ) :
    pivotalDist (closeAt A ω) c y = pivotalDist ω c y := by
  unfold pivotalDist
  rw [pivotalBonds_closeAt ω A hA hc y]

theorem sum_attach (L : ℕ) (A : Finset (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ))
    (Yc : (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' b : (A : Set (Fin 6 → ℤ)), ∑' c : B,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * Yc c) =
      ∑' c : B, ENNReal.ofReal (attachWeight L A c) * Yc c := by
  rw [tsum_comm]
  refine tsum_congr fun c => ?_
  rw [ENNReal.tsum_mul_right, tsum_interaction_attach]

theorem reduce_pointwise (L : ℕ) (β : ℝ≥0) (j₁ j₂ j₃ j₄ s : ℕ) (ω : Bond → Bool)
    (A : Finset (Fin 6 → ℤ)) (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ)))
    {K : Set (Fin 6 → ℤ)} (hK : K = (A : Set (Fin 6 → ℤ)))
    (hpw : 0 ≤ pw L β j₁ j₂ K) (hν : ∀ F : Set (Fin 6 → ℤ), 0 ≤ 1 + normalizedVolume L β F)
    (hκ : 0 ≤ clockScale L β) :
    (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ K},
      (K.encard : ℝ≥0∞) * ∑' b : K, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
          ∑' y : F.val, gfull L β j₁ j₂ j₃ j₄ ω K F c y ^ s) / (K.encard : ℝ≥0∞) =
      ENNReal.ofReal (pw L β j₁ j₂ (A : Set (Fin 6 → ℤ)) ^ s) *
        Qfun L β j₃ j₄ s A (closeAt A ω) := by
  subst hK
  have h0 : ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ≠ 0 := by
    have : (0 : Fin 6 → ℤ) ∈ (A : Set (Fin 6 → ℤ)) := hA ▸ mem_cluster_self ω 0
    have := Set.encard_pos.2 ⟨0, this⟩
    exact_mod_cast this.ne'
  have hI : ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ≠ ⊤ := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    simp
  rw [ENNReal.tsum_mul_left, mul_comm, ENNReal.mul_div_cancel_right h0 hI]
  let S : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun F => ∑' b : (A : Set (Fin 6 → ℤ)), ∑' c : F,
    ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
      ∑' y : F, gfull L β j₁ j₂ j₃ j₄ ω (A : Set (Fin 6 → ℤ)) F c y ^ s
  have h1 : (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ (A : Set (Fin 6 → ℤ))}, S F.val)
      = ∑' B : clustersOff A ω, S B.1 := by
    have := tsum_congr_set_coe S (Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA).symm
    exact this
  change (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ (A : Set (Fin 6 → ℤ))}, S F.val) = _
  rw [h1]
  have h2 : ∀ B : clustersOff A ω, S B.1 = ∑' x : B.1, ENNReal.ofReal (attachWeight L A x) *
      ∑' y : B.1, gfull L β j₁ j₂ j₃ j₄ ω (A : Set (Fin 6 → ℤ)) B.1 x y ^ s := fun B =>
    sum_attach L A B.1 fun c => ∑' y : B.1, gfull L β j₁ j₂ j₃ j₄ ω (A : Set (Fin 6 → ℤ)) B.1 c y ^ s
  simp_rw [h2]
  rw [Auxiliary49.tsum_clustersOff_vertices A ω (fun B x => ENNReal.ofReal (attachWeight L A x) *
    ∑' y : B, gfull L β j₁ j₂ j₃ j₄ ω (A : Set (Fin 6 → ℤ)) B x y ^ s)]
  unfold Qfun
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hx := x.2
  have hdis : ∀ u ∈ cluster ω x.1, u ∉ A := fun u hu =>
    Auxiliary49.cluster_disjoint_of_root_cluster_eq ω A hA hx hu
  have hcl : cluster (closeAt A ω) x.1 = cluster ω x.1 := cluster_closeAt_eq_of_disjoint hdis
  have h3 : ∀ y : cluster (closeAt A ω) x.1,
      gfull L β j₁ j₂ j₃ j₄ ω (A : Set (Fin 6 → ℤ)) (cluster (closeAt A ω) x.1) x.1 y ^ s =
      ENNReal.ofReal (pw L β j₁ j₂ (A : Set (Fin 6 → ℤ)) ^ s) *
        gterm L β j₃ j₄ s (closeAt A ω) (cluster (closeAt A ω) x.1) x.1 y := by
    intro y
    rw [gfull_pow L β j₁ j₂ j₃ j₄ s ω _ _ _ _ hpw (hν _)
      (by have := hκ; positivity)]
    unfold gterm
    rw [pivotalDist_closeAt ω A hA hx]
  simp_rw [h3, ENNReal.tsum_mul_left]
  ring

/-- Decomposition of a root-cluster bracket over the finite value of the root cluster, with
the independence of the exterior from the root cluster. -/
theorem lintegral_root_decomp {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β
        ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (Ψ : Finset (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞) (hΨ : ∀ A, Measurable (Ψ A))
    (R : (Bond → Bool) → ℝ≥0∞)
    (hR : ∀ (ω : Bond → Bool) (A : Finset (Fin 6 → ℤ)),
      cluster ω 0 = (A : Set (Fin 6 → ℤ)) → R ω = Ψ A (closeAt A ω)) :
    ∫⁻ ω, R ω ∂percolationMeasure L β =
      ∑' A : Finset (Fin 6 → ℤ), percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        ∫⁻ ω, Ψ A (closeAt A ω) ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  have hpoint : R =ᵐ[μ] fun ω => ∑' A : Finset (Fin 6 → ℤ),
      {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => Ψ A (closeAt A ω)) ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    have hc : cluster ω 0 = (hf.toFinset : Set (Fin 6 → ℤ)) := hf.coe_toFinset.symm
    rw [tsum_eq_single hf.toFinset]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; exact hc)]
      exact hR ω _ hc
    · intro A hA
      refine Set.indicator_of_notMem (fun h => hA ?_) _
      simp only [Set.mem_ofPred_eq] at h
      rw [← Finset.coe_inj, ← hc, h]
  have ht := lintegral_tsum (μ := μ) (f := fun (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => Ψ A (closeAt A ω)) ω)
    (fun A => (((hΨ A).comp (measurable_closeAt A)).indicator
      (measurableSet_cluster_eq 0 _)).aemeasurable)
  rw [lintegral_congr_ae hpoint, ht]
  refine tsum_congr fun A => ?_
  have hC : MeasurableSet {ω : Bond → Bool | cluster ω 0 = (A : Set (Fin 6 → ℤ))} :=
    measurableSet_cluster_eq 0 A
  have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0 (hcond A) (Ψ A) (hΨ A)
  have hleft : (∫⁻ ω, {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
        (fun ω => Ψ A (closeAt A ω)) ω ∂μ) =
      ∫⁻ ω, Ψ A (closeAt A ω) *
        {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
    refine lintegral_congr fun ω => ?_
    by_cases hc : cluster ω 0 = (A : Set (Fin 6 → ℤ)) <;> simp [Set.indicator, hc]
  rw [hleft, h, mul_comm]

theorem measurable_gterm (L : ℕ) (β : ℝ≥0) (j₃ j₄ s : ℕ) (x y : Fin 6 → ℤ) :
    Measurable fun η : Bond → Bool => gterm L β j₃ j₄ s η (cluster η x) x y := by
  have hnv : Measurable fun η : Bond → Bool => normalizedVolume L β (cluster η x) :=
    (ENNReal.measurable_toReal.comp
      (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x))).div_const _
  have hpd : Measurable fun η : Bond → Bool => (pivotalDist η x y : ℝ) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (Auxiliary107.pivotalDist_measurable x y)
  unfold gterm
  refine ENNReal.measurable_ofReal.comp ?_
  exact (((measurable_const.add hnv).pow_const _).mul
    ((measurable_const.add (hpd.div (measurable_const.mul hnv.sqrt))).pow_const _))

theorem measurable_tsum_gterm (L : ℕ) (β : ℝ≥0) (j₃ j₄ s : ℕ) (x : Fin 6 → ℤ) :
    Measurable fun η : Bond → Bool =>
      ∑' y : cluster η x, gterm L β j₃ j₄ s η (cluster η x) x y := by
  have h1 : ∀ η : Bond → Bool, ∑' y : cluster η x, gterm L β j₃ j₄ s η (cluster η x) x y =
      ∑' y, {η' : Bond → Bool | y ∈ cluster η' x}.indicator
        (fun η' => gterm L β j₃ j₄ s η' (cluster η' x) x y) η := by
    intro η
    rw [tsum_subtype (cluster η x) (fun y => gterm L β j₃ j₄ s η (cluster η x) x y)]
    refine tsum_congr fun y => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [h1]
  exact Measurable.tsum fun y => (measurable_gterm L β j₃ j₄ s x y).indicator
    ((Bridge.measurable_cluster x) (measurableSet_mem y))

theorem measurable_Qfun (L : ℕ) (β : ℝ≥0) (j₃ j₄ s : ℕ) (A : Finset (Fin 6 → ℤ)) :
    Measurable (Qfun L β j₃ j₄ s A) :=
  Measurable.tsum fun x => measurable_const.mul (measurable_tsum_gterm L β j₃ j₄ s x.1)

theorem shell_integrand_eq (L : ℕ) (β : ℝ≥0) (j₃ j₄ s : ℕ) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (hx : x ∉ A) (ω : Bond → Bool) :
    (∑' y : clusterOff A ω x,
        let Z := normalizedVolume L β (clusterOff A ω x)
        let ratio := scaledPivotalRatio L β (closeAt A ω) x ⟨y.val, y.property.2⟩
        ENNReal.ofReal ((1 + Z) ^ (s * j₃) * (1 + ratio) ^ (s * j₄))) =
      ∑' y : cluster (closeAt A ω) x,
        gterm L β j₃ j₄ s (closeAt A ω) (cluster (closeAt A ω) x) x y := by
  have hset : clusterOff A ω x = cluster (closeAt A ω) x := by
    ext y
    simp [clusterOff, hx]
  let f : (Fin 6 → ℤ) → ℝ≥0∞ := fun y => ENNReal.ofReal
    ((1 + normalizedVolume L β (clusterOff A ω x)) ^ (s * j₃) *
      (1 + (pivotalDist (closeAt A ω) x y : ℝ) /
        (clockScale L β * Real.sqrt (normalizedVolume L β (cluster (closeAt A ω) x)))) ^ (s * j₄))
  have h1 : (∑' y : clusterOff A ω x,
        let Z := normalizedVolume L β (clusterOff A ω x)
        let ratio := scaledPivotalRatio L β (closeAt A ω) x ⟨y.val, y.property.2⟩
        ENNReal.ofReal ((1 + Z) ^ (s * j₃) * (1 + ratio) ^ (s * j₄))) =
      ∑' y : clusterOff A ω x, f y.val := rfl
  rw [h1, tsum_congr_set_coe f hset]
  refine tsum_congr fun y => ?_
  simp only [f, gterm, hset]

/-- The exterior sum, integrated against percolation, is bounded by the shell bound. -/
theorem lintegral_Qfun_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (j₃ j₄ s : ℕ)
    (A : Finset (Fin 6 → ℤ)) (Kc : ℝ)
    (hshell : ∀ x : Fin 6 → ℤ, x ∉ A →
      ∫⁻ ω, ∑' y : cluster (closeAt A ω) x,
        gterm L β j₃ j₄ s (closeAt A ω) (cluster (closeAt A ω) x) x y
          ∂percolationMeasure L β ≤ ENNReal.ofReal Kc) :
    ∫⁻ ω, Qfun L β j₃ j₄ s A (closeAt A ω) ∂percolationMeasure L β ≤
      (A.card : ℝ≥0∞) * ENNReal.ofReal Kc := by
  unfold Qfun
  rw [lintegral_tsum (f := fun (x : {x : Fin 6 → ℤ // x ∉ A}) (ω : Bond → Bool) =>
    ENNReal.ofReal (attachWeight L A x) *
      ∑' y : cluster (closeAt A ω) x, gterm L β j₃ j₄ s (closeAt A ω) (cluster (closeAt A ω) x) x y)
    (fun x => (measurable_const.mul
      ((measurable_tsum_gterm L β j₃ j₄ s x.1).comp (measurable_closeAt A))).aemeasurable)]
  calc
    _ ≤ ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ENNReal.ofReal Kc := by
      refine tsum_le_tsum fun x => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (hshell x.1 x.2)
    _ = (∑' x : {x : Fin 6 → ℤ // x ∉ A}, ENNReal.ofReal (attachWeight L A x)) *
        ENNReal.ofReal Kc := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul' (Auxiliary47.attachWeight_tsum_le_card hL A) le_rfl

/-- The numerator of the one-contact weight, bounded through percolation off the root cluster. -/
theorem one_numerator_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β
        ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (j₁ j₂ j₃ j₄ s : ℕ) (Kc : ℝ)
    (hpw : ∀ A : Set (Fin 6 → ℤ), 0 ≤ pw L β j₁ j₂ A)
    (hν : ∀ F : Set (Fin 6 → ℤ), 0 ≤ 1 + normalizedVolume L β F)
    (hκ : 0 ≤ clockScale L β)
    (hshell : ∀ (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      ∫⁻ ω, ∑' y : clusterOff S ω u,
        (let Z := normalizedVolume L β (clusterOff S ω u)
        let ratio := scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩
        ENNReal.ofReal ((1 + Z) ^ (s * j₃) * (1 + ratio) ^ (s * j₄)))
        ∂percolationMeasure L β ≤ ENNReal.ofReal Kc) :
    rootBracket L β (fun ω A =>
      ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
            ∑' y : F.val, gfull L β j₁ j₂ j₃ j₄ ω A F c y ^ s) ≤
      ENNReal.ofReal Kc * ∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            ENNReal.ofReal (pw L β j₁ j₂ (A : Set (Fin 6 → ℤ)) ^ s)) := by
  have hdec := lintegral_root_decomp hβ hcond
    (fun A η => ENNReal.ofReal (pw L β j₁ j₂ (A : Set (Fin 6 → ℤ)) ^ s) *
      Qfun L β j₃ j₄ s A η)
    (fun A => measurable_const.mul (measurable_Qfun L β j₃ j₄ s A))
    (fun ω => (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ cluster ω 0},
        ((cluster ω 0).encard : ℝ≥0∞) * ∑' b : cluster ω 0, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
            ∑' y : F.val, gfull L β j₁ j₂ j₃ j₄ ω (cluster ω 0) F c y ^ s) /
        ((cluster ω 0).encard : ℝ≥0∞))
    (fun ω A hA => reduce_pointwise L β j₁ j₂ j₃ j₄ s ω A hA hA (hpw _) hν hκ)
  refine le_trans (le_of_eq hdec) ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hq := lintegral_Qfun_le hL β j₃ j₄ s A Kc (fun x hx => by
    have := hshell A x
    rwa [lintegral_congr (shell_integrand_eq L β j₃ j₄ s A x hx)] at this)
  rw [Set.encard_coe_eq_coe_finsetCard]
  calc
    _ ≤ percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
        (ENNReal.ofReal (pw L β j₁ j₂ (A : Set (Fin 6 → ℤ)) ^ s) *
          ((A.card : ℝ≥0∞) * ENNReal.ofReal Kc)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hq)
    _ = _ := by
      push_cast
      ring

/-! ### Moments of the polynomial of the shape -/

theorem one_add_pow_le (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
  by_cases h : x ≤ 1
  · calc (1 + x) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + x ^ m) := le_mul_of_one_le_right (by positivity)
        (by have := pow_nonneg hx m; linarith)
  · have h := not_le.mp h
    calc (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * x ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + x ^ m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem poly_bound (Z V : ℝ) (hZ : 0 ≤ Z) (hV : 0 ≤ V) (a b : ℕ) :
    (1 + Z) ^ a * (1 + V) ^ b ≤ 2 ^ (a + b + 2) * (1 + Z ^ (a + b + 1) + V ^ (a + b + 1)) := by
  set m := a + b + 1 with hm
  have h1 : (1 + Z) ^ a * (1 + V) ^ b ≤ (1 + Z) ^ m + (1 + V) ^ m := by
    rcases le_total Z V with h | h
    · have : (1 + Z) ^ a * (1 + V) ^ b ≤ (1 + V) ^ a * (1 + V) ^ b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) a) (by positivity)
      calc _ ≤ (1 + V) ^ a * (1 + V) ^ b := this
        _ = (1 + V) ^ (a + b) := (pow_add _ _ _).symm
        _ ≤ (1 + V) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · have : (1 + Z) ^ a * (1 + V) ^ b ≤ (1 + Z) ^ a * (1 + Z) ^ b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) b) (by positivity)
      calc _ ≤ (1 + Z) ^ a * (1 + Z) ^ b := this
        _ = (1 + Z) ^ (a + b) := (pow_add _ _ _).symm
        _ ≤ (1 + Z) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have h2 := one_add_pow_le Z hZ m
  have h3 := one_add_pow_le V hV m
  have h4 : (0 : ℝ) ≤ 2 ^ m := by positivity
  have h5 : (2 : ℝ) ^ (a + b + 2) = 2 ^ m * 2 := by rw [hm, pow_succ]
  rw [h5]
  nlinarith [pow_nonneg hZ m, pow_nonneg hV m]

theorem vb_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => F A + G A) = volumeBiased L β F + volumeBiased L β G := by
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ,
    ← ENNReal.add_div, ← tsum_add]
  congr 2
  funext A
  ring

theorem vb_mono (L : ℕ) (β : ℝ≥0) {F G : Set (Fin 6 → ℤ) → ℝ≥0∞} (h : ∀ A, F A ≤ G A) :
    volumeBiased L β F ≤ volumeBiased L β G := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => mul_le_mul' le_rfl (h _)) _

theorem shapeSpread_nonneg (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    0 ≤ shapeSpread L β A := by
  unfold shapeSpread
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    (mul_nonneg (by positivity) (xiSqReal_nonneg L β))

theorem finLift_shapeSpread_nonneg (L : ℕ) (β : ℝ≥0) (A : Set (Fin 6 → ℤ)) :
    0 ≤ finLift (shapeSpread L β) A := by
  unfold finLift
  split_ifs with h
  · exact shapeSpread_nonneg L β _
  · exact le_rfl

theorem pw_nonneg {L : ℕ} {β : ℝ≥0} (hζ : 0 ≤ zetaReal L β) (j₁ j₂ : ℕ)
    (A : Set (Fin 6 → ℤ)) : 0 ≤ pw L β j₁ j₂ A := by
  have h1 : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hζ
  have h2 := finLift_shapeSpread_nonneg L β A
  unfold pw
  positivity

/-- The spread of a shape, in the form of the spatial moment bound. -/
noncomputable def spreadLift (L : ℕ) (β : ℝ≥0) (m : ℕ) : Set (Fin 6 → ℤ) → ℝ≥0∞ :=
  finLift fun A : Finset (Fin 6 → ℤ) => ENNReal.ofReal
    ((((A.card : ℝ) ^ 2 * corrLength L β ^ 2)⁻¹ *
      ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ m)

theorem ofReal_spread_pow_le (L : ℕ) (β : ℝ≥0) (m : ℕ) (hm : 1 ≤ m) (A : Set (Fin 6 → ℤ)) :
    ENNReal.ofReal (finLift (shapeSpread L β) A ^ m) = spreadLift L β m A := by
  unfold spreadLift finLift
  split_ifs with h
  · congr 2
    unfold shapeSpread
    rw [corrLength_sq, div_eq_inv_mul]
  · simp [zero_pow (by omega : m ≠ 0)]

theorem moment_poly {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 ≤ zetaReal L β) (s j₁ j₂ : ℕ) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁)
    (h0 : volumeBiased L β (fun _ => 1) ≤ ENNReal.ofReal C₁)
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^
      (s * j₁ + s * j₂ + 1)) ≤ ENNReal.ofReal C₁)
    (hs : volumeBiased L β (spreadLift L β (s * j₁ + s * j₂ + 1)) ≤ ENNReal.ofReal C₂) :
    volumeBiased L β (fun A => ENNReal.ofReal (pw L β j₁ j₂ A ^ s)) ≤
      ENNReal.ofReal (2 ^ (s * j₁ + s * j₂ + 2) * (2 * C₁ + max C₂ 0)) := by
  set m := s * j₁ + s * j₂ + 1 with hmdef
  have hpt : ∀ A : Set (Fin 6 → ℤ), ENNReal.ofReal (pw L β j₁ j₂ A ^ s) ≤
      ENNReal.ofReal (2 ^ (s * j₁ + s * j₂ + 2)) *
        (1 + ENNReal.ofReal (normalizedVolume L β A) ^ m + spreadLift L β m A) := by
    intro A
    have hZ : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hζ
    have hV := finLift_shapeSpread_nonneg L β A
    have hb := poly_bound _ _ hZ hV (s * j₁) (s * j₂)
    have heq : pw L β j₁ j₂ A ^ s = (1 + normalizedVolume L β A) ^ (s * j₁) *
        (1 + finLift (shapeSpread L β) A) ^ (s * j₂) := by
      unfold pw
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s j₁, mul_comm s j₂]
    rw [heq]
    refine (ENNReal.ofReal_le_ofReal hb).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow hZ, ← ofReal_spread_pow_le L β m (by omega) A]
  refine (vb_mono L β hpt).trans ?_
  rw [volumeBiased_const_mul hβ, vb_add hβ, vb_add hβ]
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₁ + ENNReal.ofReal (max C₂ 0) :=
        add_le_add (add_le_add h0 hm) (hs.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    _ = _ := by
      rw [← ENNReal.ofReal_add hC₁ hC₁, ← ENNReal.ofReal_add (by positivity) (le_max_right _ _)]
      ring_nf

end Auxiliary530
end Z6

end
