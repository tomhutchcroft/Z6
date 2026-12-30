module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Law
import Z6.Foundations.TreeGraphBounds

/-!
# Exterior deficit domain order on the lattice

The finite order is applied to the active vertices in a common free box. For each fixed pair of
roots, box truncation and finite subcritical moments give convergence of the means and of the
distinct-cluster expectation.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

universe w

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private abbrev box (n : ℕ) : Finset Site :=
  Finset.Icc (fun _ => -(n : ℤ)) fun _ => (n : ℤ)

private theorem mem_box (n : ℕ) (a : Site) :
    a ∈ box n ↔ ∀ i, |a i| ≤ (n : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

private noncomputable def boxConfig (n : ℕ) (ω : Config) (e : Bond) : Bool :=
  if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false

private noncomputable def boxCluster (n : ℕ) (U : Finset Site) (ω : Config) (x : Site) : Set Site :=
  if x ∈ box n then clusterOff U (boxConfig n ω) x else ∅

private theorem measurable_boxConfig (n : ℕ) : Measurable (boxConfig n) := by
  refine measurable_pi_iff.mpr fun e => ?_
  unfold boxConfig
  split_ifs
  · exact measurable_pi_apply e
  · exact measurable_const

private theorem measurable_clusterOff' (U : Finset Site) (x : Site) :
    Measurable (fun ω => clusterOff U ω x) := by
  by_cases hx : x ∈ U
  · simp only [clusterOff_of_mem hx]
    exact measurable_const
  · simp only [clusterOff_of_notMem hx]
    exact (Bridge.measurable_cluster x).comp (measurable_closeAt U)

private theorem measurable_boxCluster (n : ℕ) (U : Finset Site) (x : Site) :
    Measurable (fun ω => boxCluster n U ω x) := by
  by_cases hx : x ∈ box n
  · simp only [boxCluster, hx, ite_true]
    exact (measurable_clusterOff' U x).comp (measurable_boxConfig n)
  · simp only [boxCluster, hx, ite_false]
    exact measurable_const

private theorem close_box_comm (n : ℕ) (U : Finset Site) (ω : Config) :
    closeAt U (boxConfig n ω) = boxConfig n (closeAt U ω) := by
  funext e
  by_cases hbox : ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) <;>
    by_cases hU : ∃ a ∈ U, a ∈ e.1 <;> simp [closeAt, boxConfig, hbox, hU]

private theorem box_edge (n : ℕ) (U : Finset Site) (ω : Config) (a b : Site)
    (hne : a ≠ b) :
    closeAt U (boxConfig n ω) ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true ↔
      (a ∈ box n ∧ a ∉ U) ∧ (b ∈ box n ∧ b ∉ U) ∧
        ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
  have hbox : (∀ c ∈ s(a, b), ∀ i, |c i| ≤ (n : ℤ)) ↔ a ∈ box n ∧ b ∈ box n := by
    rw [mem_box, mem_box]
    simp [Sym2.mem_iff, or_imp, forall_and]
  have hU : (∃ c ∈ U, c ∈ s(a, b)) ↔ a ∈ U ∨ b ∈ U := by
    simp [Sym2.mem_iff, and_or_left, exists_or]
  simp only [closeAt, boxConfig, hbox, hU]
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
    by_cases ha' : a ∈ box n <;> by_cases hb' : b ∈ box n <;> simp [ha, hb, ha', hb']

private abbrev Edges (Λ : Type*) := {e : Sym2 Λ // ¬ e.IsDiag}
-- Lift the box to the universe quantified over by the finite-volume premise.
private abbrev BoxSite (n : ℕ) := ULift.{w} (↥(box n))

private def boxEmbedding (n : ℕ) : BoxSite.{w} n ↪ Site :=
  ⟨fun x => x.down.val, fun _ _ h => ULift.ext (Subtype.ext h)⟩

private def embedBond (n : ℕ) : Edges (BoxSite.{w} n) ↪ Bond where
  toFun e := ⟨e.1.map (boxEmbedding n), (Sym2.isDiag_map (boxEmbedding n).injective).not.mpr e.2⟩
  inj' := fun _ _ h => Subtype.ext (Sym2.map.injective (boxEmbedding n).injective (congrArg Subtype.val h))

private def restrictConfig (n : ℕ) (ω : Config) (e : Edges (BoxSite.{w} n)) : Bool :=
  ω (embedBond n e)

private def active (n : ℕ) (U : Finset Site) : Finset (BoxSite.{w} n) :=
  Finset.univ.filter fun x => x.down.val ∉ U

private theorem active_mono {n : ℕ} {U U' : Finset Site} (h : U ⊆ U') :
    active n U' ⊆ active n U := by
  intro x hx
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact fun hxU => hx (h hxU)

open Classical in
private noncomputable def finiteCluster {Λ : Type*} [DecidableEq Λ] (S : Finset Λ)
    (ω : Edges Λ → Bool) (x : Λ) : Finset Λ :=
  S.filter fun y =>
    x ∈ S ∧ Relation.ReflTransGen
      (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ h : ¬ (s(a, b)).IsDiag, ω ⟨s(a, b), h⟩ = true) x y

private theorem coe_finiteCluster (n : ℕ) (U : Finset Site) (ω : Config) (x : BoxSite.{w} n) :
    ((finiteCluster (active n U) (restrictConfig n ω) x).map (boxEmbedding n) : Set Site) =
      boxCluster n U ω x.down.val := by
  classical
  ext y
  simp only [Finset.mem_coe, Finset.mem_map, finiteCluster, Finset.mem_filter, boxEmbedding,
    boxCluster, x.down.property, ite_true]
  by_cases hx : x.down.val ∈ U
  · simp [active, hx, clusterOff_of_mem hx]
  rw [clusterOff_of_notMem hx]
  have liftEdge {a b : BoxSite.{w} n} (h : a ∈ active n U ∧ b ∈ active n U ∧
      ∃ d : ¬ (s(a, b)).IsDiag, restrictConfig n ω ⟨s(a, b), d⟩ = true) :
      ∃ d : a.down.val ≠ b.down.val,
        closeAt U (boxConfig n ω) ⟨s(a.down.val, b.down.val), Sym2.mk_isDiag_iff.not.mpr d⟩ = true := by
    obtain ⟨ha, hb, d, ho⟩ := h
    have hd : a.down.val ≠ b.down.val := fun he =>
      d (Sym2.mk_isDiag_iff.mpr ((boxEmbedding n).injective he))
    refine ⟨hd, (box_edge n U ω _ _ hd).mpr ⟨⟨a.down.2, ?_⟩, ⟨b.down.2, ?_⟩, ho⟩⟩
    · simpa [active] using ha
    · simpa [active] using hb
  constructor
  · rintro ⟨v, ⟨_, _, hpath⟩, rfl⟩
    exact hpath.lift (fun z : BoxSite.{w} n => z.down.val) (fun _ _ => liftEdge)
  · intro hy
    change Relation.ReflTransGen _ x.down.val y at hy
    have hpath {z : Site} (hz : z ∈ cluster (closeAt U (boxConfig n ω)) x.down.val) :
        ∃ (w : BoxSite.{w} n), w ∈ active n U ∧
          Relation.ReflTransGen (fun a b => a ∈ active n U ∧ b ∈ active n U ∧
            ∃ d : ¬ (s(a, b)).IsDiag, restrictConfig n ω ⟨s(a, b), d⟩ = true) x w ∧
          w.down.val = z := by
      induction hz with
      | refl => exact ⟨x, by simpa [active], .refl, rfl⟩
      | @tail a b _ hedge ih =>
        obtain ⟨v, hv, hp, rfl⟩ := ih
        obtain ⟨d, ho⟩ := hedge
        obtain ⟨_, ⟨hb, hbU⟩, hbω⟩ := (box_edge n U ω _ _ d).mp ho
        let w : BoxSite.{w} n := ⟨⟨b, hb⟩⟩
        have hw : w ∈ active n U := by simpa [active, w]
        have d' : ¬ (s(v, w)).IsDiag :=
          Sym2.mk_isDiag_iff.not.mpr fun he => d (congrArg (boxEmbedding n) he)
        exact ⟨w, hw, hp.tail ⟨hv, hw, d', hbω⟩, rfl⟩
    obtain ⟨w, hw, hp, he⟩ := hpath hy
    exact ⟨w, ⟨hw, by simpa [active], hp⟩, he⟩

private noncomputable def boxIntensity (L : ℕ) (β : ℝ≥0) (n : ℕ)
    (e : Sym2 (BoxSite.{w} n)) : ℝ :=
  (β : ℝ) * (Bridge.boxKernel L (e.map (boxEmbedding n)) : ℝ)

-- The finite-volume weight at time zero with the zero intensity direction.
private noncomputable def boxWeight (L : ℕ) (β : ℝ≥0) (n : ℕ)
    (η : Edges (BoxSite.{w} n) → Bool) : ℝ :=
  ∏ e, if η e = true then 1 - Real.exp (-(boxIntensity L β n e.1 + 0 * 0))
    else Real.exp (-(boxIntensity L β n e.1 + 0 * 0))

private theorem box_law_singleton (L : ℕ) (β : ℝ≥0) (n : ℕ)
    (η : Edges (BoxSite.{w} n) → Bool) :
    ((percolationMeasure L β).map (restrictConfig n) {η}).toReal = boxWeight L β n η := by
  classical
  have hmeas : Measurable (restrictConfig n) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (embedBond n e)
  rw [Measure.map_apply hmeas (measurableSet_singleton _)]
  let t (e : Bond) : Set Bool := {b | ∀ j, embedBond n j = e → b = η j}
  have ht (j : Edges (BoxSite.{w} n)) : t (embedBond n j) = {η j} := by
    ext b
    exact ⟨fun h => h j rfl, fun h j' he => by
      obtain rfl := (embedBond n).injective he
      exact h⟩
  have hpre : restrictConfig n ⁻¹' {η} = Set.pi ↑(Finset.univ.map (embedBond n)) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      Finset.mem_univ, true_and, forall_exists_index]
    constructor
    · rintro rfl i j rfl
      rw [ht]
      rfl
    · intro h
      funext j
      have hj := h (embedBond n j) j rfl
      rwa [ht] at hj
  rw [hpre]
  unfold percolationMeasure boxWeight
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), Finset.prod_map,
    ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [ht]
  obtain ⟨j, hj⟩ := j
  induction j using Sym2.ind with
  | _ a b =>
    change (ProbabilityTheory.bernoulliMeasure true false _).real {η ⟨s(a, b), hj⟩} = _
    have hval : (embedBond n ⟨s(a, b), hj⟩).1 = s(a.down.val, b.down.val) := rfl
    rw [ProbabilityTheory.bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    have hI : boxIntensity L β n s(a, b) =
        (β : ℝ) * interaction L (b.down.val - a.down.val) := by
      unfold boxIntensity
      rw [Sym2.map_mk, Bridge.coe_boxKernel_mk]
      rfl
    cases η ⟨s(a, b), hj⟩ <;> simp [hval, hI, unitInterval.symm]

private theorem box_lintegral (L : ℕ) (β : ℝ≥0) (n : ℕ)
    (F : (Edges (BoxSite.{w} n) → Bool) → ℝ≥0∞) (hF : ∀ η, F η ≠ ⊤) :
    (∫⁻ ω, F (restrictConfig n ω) ∂percolationMeasure L β).toReal =
      ∑ η, boxWeight L β n η * (F η).toReal := by
  classical
  have hmeas : Measurable (restrictConfig n) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (embedBond n e)
  let μ := (percolationMeasure L β).map (restrictConfig n)
  have hμ (η : Edges (BoxSite.{w} n) → Bool) : μ {η} ≠ ⊤ := by
    rw [show μ = (percolationMeasure L β).map (restrictConfig n) by rfl,
      Measure.map_apply hmeas (measurableSet_singleton η)]
    exact measure_ne_top _ _
  rw [← lintegral_map (measurable_of_countable F) hmeas, lintegral_fintype]
  change (∑ η, F η * μ {η}).toReal = _
  rw [ENNReal.toReal_sum (fun η _ => ENNReal.mul_ne_top (hF η) (hμ η))]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [ENNReal.toReal_mul, box_law_singleton L β n η, mul_comm]

private noncomputable def volScore (k : ℕ) (A : Set Site) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) ^ k

private noncomputable def markScore (z : Site) (A : Set Site) : ℝ≥0∞ :=
  if z ∈ A then 1 else 0

private noncomputable def separated (f g : Set Site → ℝ≥0∞) (A B : Set Site) : ℝ≥0∞ :=
  if A ≠ B then f A * g B else 0

private noncomputable def deficit (L : ℕ) (β : ℝ≥0)
    (K : Config → Site → Set Site) (f g : Set Site → ℝ≥0∞) (u v : Site) : ℝ :=
  (∫⁻ ω, f (K ω u) ∂percolationMeasure L β).toReal *
    (∫⁻ ω, g (K ω v) ∂percolationMeasure L β).toReal -
    (∫⁻ ω, separated f g (K ω u) (K ω v) ∂percolationMeasure L β).toReal

open Classical in
private noncomputable def finiteDeficit {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (weight : (Edges Λ → Bool) → ℝ) (S : Finset Λ) (f g : Finset Λ → ℝ) (u v : Λ) : ℝ :=
  let K := finiteCluster S
  (∑ η, weight η * f (K η u)) * (∑ η, weight η * g (K η v)) -
    ∑ η, weight η * (if K η u ≠ K η v then f (K η u) * g (K η v) else 0)

private theorem box_deficit_sum (L : ℕ) (β : ℝ≥0) (n : ℕ) (U : Finset Site)
    (f g : Set Site → ℝ≥0∞) (u v : BoxSite.{w} n)
    (hf : ∀ A : Finset Site, f A ≠ ⊤) (hg : ∀ A : Finset Site, g A ≠ ⊤) :
    deficit L β (boxCluster n U) f g u.down.val v.down.val =
      finiteDeficit (boxWeight L β n) (active n U)
        (fun A => (f (↑(A.map (boxEmbedding n)))).toReal)
        (fun A => (g (↑(A.map (boxEmbedding n)))).toReal) u v := by
  classical
  let K := finiteCluster (active.{w} n U)
  let A (η : Edges (BoxSite.{w} n) → Bool) := (K η u).map (boxEmbedding n)
  let B (η : Edges (BoxSite.{w} n) → Bool) := (K η v).map (boxEmbedding n)
  have hA : (∫⁻ ω, f (boxCluster n U ω u.down.val) ∂percolationMeasure L β).toReal =
      ∑ η, boxWeight L β n η * (f (A η)).toReal := by
    simp only [← coe_finiteCluster n U _ u]
    exact box_lintegral L β n (fun η => f (A η)) (fun η => hf (A η))
  have hB : (∫⁻ ω, g (boxCluster n U ω v.down.val) ∂percolationMeasure L β).toReal =
      ∑ η, boxWeight L β n η * (g (B η)).toReal := by
    simp only [← coe_finiteCluster n U _ v]
    exact box_lintegral L β n (fun η => g (B η)) (fun η => hg (B η))
  have hS : (∫⁻ ω, separated f g (boxCluster n U ω u.down.val) (boxCluster n U ω v.down.val)
      ∂percolationMeasure L β).toReal =
      ∑ η, boxWeight L β n η *
        (if K η u ≠ K η v then (f (A η)).toReal * (g (B η)).toReal else 0) := by
    simp only [← coe_finiteCluster n U _ u, ← coe_finiteCluster n U _ v]
    have hF (η : Edges (BoxSite.{w} n) → Bool) : separated f g (A η) (B η) ≠ ⊤ := by
      unfold separated
      split_ifs
      · exact ENNReal.mul_ne_top (hf _) (hg _)
      · exact ENNReal.zero_ne_top
    rw [box_lintegral L β n (fun η => separated f g (A η) (B η)) hF]
    refine Finset.sum_congr rfl fun η _ => congrArg (boxWeight L β n η * ·) ?_
    have hinj : Function.Injective (fun C : Finset (BoxSite.{w} n) =>
        (↑(C.map (boxEmbedding n)) : Set Site)) :=
      Finset.coe_injective.comp (Finset.map_injective _)
    have he : (A η : Set Site) ≠ (B η : Set Site) ↔ K η u ≠ K η v := hinj.ne_iff
    simp only [separated, he, apply_ite ENNReal.toReal, ENNReal.toReal_mul, ENNReal.toReal_zero]
  unfold deficit
  rw [hA, hB, hS]
  rfl

private theorem volume_le_of_subset {A B : Set Site} (h : A ⊆ B) (k : ℕ) :
    volScore k A ≤ volScore k B :=
  pow_le_pow_left' (ENat.toENNReal_le.mpr (Set.encard_le_encard h)) k

private theorem measurable_volScore (k : ℕ) : Measurable (volScore k) :=
  Bridge.measurable_coe_encard.pow_const k

private theorem measurable_markScore (z : Site) : Measurable (markScore z) :=
  measurable_const.ite (measurableSet_mem z) measurable_const

private theorem markScore_le (z : Site) (A : Set Site) : markScore z A ≤ volScore 0 A := by
  unfold markScore
  split_ifs <;> simp [volScore]

private theorem separated_le {f g : Set Site → ℝ≥0∞} {p q : ℕ}
    (hf : ∀ A, f A ≤ volScore p A) (hg : ∀ A, g A ≤ volScore q A) (A B : Set Site) :
    separated f g A B ≤ volScore (p + q) A + volScore (p + q) B := by
  have hp : f A * g B ≤ volScore p A * volScore q B := mul_le_mul' (hf A) (hg B)
  unfold separated
  split_ifs
  · refine hp.trans ?_
    rcases le_total A.encard B.encard with h | h
    · have hp' : volScore p A ≤ volScore p B :=
        pow_le_pow_left' (ENat.toENNReal_le.mpr h) p
      refine (mul_le_mul' hp' (le_refl (volScore q B))).trans ?_
      simp only [volScore, ← pow_add]
      exact le_add_self
    · have hq' : volScore q B ≤ volScore q A :=
        pow_le_pow_left' (ENat.toENNReal_le.mpr h) q
      refine (mul_le_mul' (le_refl (volScore p A)) hq').trans ?_
      simp only [volScore, ← pow_add]
      exact le_self_add
  · exact zero_le

private theorem finite_integral_of_tail {μ : Measure Config} [IsFiniteMeasure μ]
    {F : Config → ℝ≥0∞} (hF : Measurable F) (M : ℕ)
    (hM : ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ F ω}, F ω ∂μ < ⊤) :
    ∫⁻ ω, F ω ∂μ < ⊤ := by
  let E := {ω | (M : ℝ≥0∞) ≤ F ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hF
  rw [← lintegral_add_compl F hE]
  refine ENNReal.add_lt_top.mpr ⟨hM, ?_⟩
  calc
    ∫⁻ ω in Eᶜ, F ω ∂μ ≤ ∫⁻ ω in Eᶜ, (M : ℝ≥0∞) ∂μ :=
      setLIntegral_mono measurable_const fun ω hω => le_of_not_ge hω
    _ < ⊤ := by simp [ENNReal.mul_lt_top]

private theorem root_moments_finite (L : ℕ) (β : ℝ≥0) (x : Site)
    (h0 : ∀ k, ∫⁻ ω, volScore k (cluster ω 0) ∂percolationMeasure L β < ⊤)
    (k : ℕ) : ∫⁻ ω, volScore k (cluster ω x) ∂percolationMeasure L β < ⊤ := by
  have heq := lintegral_cluster_add L β 0 x (volScore k)
  simp only [zero_add, volScore, (add_left_injective x).encard_image] at heq
  simpa only [volScore, heq] using h0 k

private theorem boxConfig_le (n : ℕ) (ω : Config) : boxConfig n ω ≤ ω := by
  intro e
  unfold boxConfig
  split_ifs
  · exact le_rfl
  · exact Bool.false_le _

private theorem boxCluster_subset (n : ℕ) (U : Finset Site) (ω : Config) (x : Site) :
    boxCluster n U ω x ⊆ cluster ω x := by
  by_cases hx : x ∈ box n
  · rw [boxCluster, ite_eq_left hx]
    exact fun _ h => cluster_mono ((Auxiliary13.closeAt_le U _).trans (boxConfig_le n ω)) x h.2
  · simp [boxCluster, hx]

private theorem clusterOff_subset (U : Finset Site) (ω : Config) (x : Site) :
    clusterOff U ω x ⊆ cluster ω x :=
  fun _ h => cluster_mono (Auxiliary13.closeAt_le U ω) x h.2

private theorem eventually_margin (L R : ℕ) (x : Site) :
    ∀ᶠ n : ℕ in atTop, ∀ i, |x i| + R + L ≤ (n : ℤ) := by
  let M := Finset.univ.sup fun i : Fin 6 => (x i).natAbs
  filter_upwards [eventually_ge_atTop (M + R + L)] with n hn i
  have hi : (x i).natAbs ≤ M := Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right hi R) L).trans hn

private theorem eventually_mem_box (x : Site) : ∀ᶠ n : ℕ in atTop, x ∈ box n := by
  filter_upwards [eventually_margin 0 0 x] with n hn
  exact (mem_box n x).mpr (by simpa using hn)

private theorem eventually_boxCluster (L : ℕ)
    (htrunc : ∀ (n R : ℕ) (x : Site) (ω : Config),
      (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
      cluster (boxConfig n ω) x = cluster ω x)
    (U : Finset Site) (x : Site) (ω : Config) (hfin : (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, boxCluster n U ω x = clusterOff U ω x := by
  let radius (y : Site) := Finset.univ.sup fun i : Fin 6 => (y i - x i).natAbs
  let R := hfin.toFinset.sup radius
  have hR (y : Site) (hy : y ∈ cluster ω x) (i : Fin 6) : |y i - x i| ≤ (R : ℤ) := by
    have hi : (y i - x i).natAbs ≤ radius y :=
      Finset.le_sup (f := fun j => (y j - x j).natAbs) (Finset.mem_univ i)
    have hyR : radius y ≤ R := Finset.le_sup (hfin.mem_toFinset.mpr hy)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi.trans hyR
  filter_upwards [eventually_margin L R x, eventually_mem_box x] with n hn hx
  by_cases hxU : x ∈ U
  · simp [boxCluster, hx, clusterOff_of_mem hxU]
  rw [boxCluster, ite_eq_left hx, clusterOff_of_notMem hxU, clusterOff_of_notMem hxU, close_box_comm]
  exact htrunc n R x (closeAt U ω) hn fun y hy =>
    hR y (cluster_mono (Auxiliary13.closeAt_le U ω) x hy)

private theorem measurableSet_clusters_eq {A B : Config → Set Site}
    (hA : Measurable A) (hB : Measurable B) : MeasurableSet {ω | A ω = B ω} := by
  have he : {ω | A ω = B ω} = ⋂ x : Site, {ω | x ∈ A ω ↔ x ∈ B ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact Set.ext_iff
  rw [he]
  exact MeasurableSet.iInter fun x => (hA (measurableSet_mem x)).iff (hB (measurableSet_mem x))

private theorem measurable_separated {f g : Set Site → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) {K : Config → Site → Set Site} (u v : Site)
    (hu : Measurable (fun ω => K ω u)) (hv : Measurable (fun ω => K ω v)) :
    Measurable (fun ω => separated f g (K ω u) (K ω v)) :=
  ((hf.comp hu).mul (hg.comp hv)).ite (measurableSet_clusters_eq hu hv).compl measurable_const

private theorem tendsto_toReal_lintegral {μ : Measure Config}
    {F : ℕ → Config → ℝ≥0∞} {f : Config → ℝ≥0∞} {bound : Config → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (hf : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, f ω = F n ω)
    (hbound : ∀ n ω, F n ω ≤ bound ω) (hlimBound : ∀ ω, f ω ≤ bound ω)
    (hfin : ∫⁻ ω, bound ω ∂μ < ⊤) :
    Tendsto (fun n => (∫⁻ ω, F n ω ∂μ).toReal) atTop (𝓝 (∫⁻ ω, f ω ∂μ).toReal) := by
  apply (ENNReal.continuousAt_toReal ((lintegral_mono hlimBound).trans_lt hfin).ne).tendsto.comp
  exact tendsto_lintegral_of_dominated_convergence bound hF
    (fun n => ae_of_all _ (hbound n)) hfin.ne
    (hf.mono fun ω heq => tendsto_const_nhds.congr' heq)

private theorem box_to_lattice_deficit (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u v : Site)
    (f g : Set Site → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (p q : ℕ) (hfvol : ∀ A, f A ≤ volScore p A) (hgvol : ∀ B, g B ≤ volScore q B)
    (hfin : ∀ x k, ∫⁻ ω, volScore k (cluster ω x) ∂percolationMeasure L β < ⊤)
    (hevent : ∀ x, ∀ᵐ ω ∂percolationMeasure L β,
      ∀ᶠ n in atTop, boxCluster n U ω x = clusterOff U ω x) :
    Tendsto (fun n => deficit L β (boxCluster n U) f g u v) atTop
      (𝓝 (deficit L β (clusterOff U) f g u v)) := by
  have left := tendsto_toReal_lintegral
    (fun n => hf.comp (measurable_boxCluster n U u))
    ((hevent u).mono fun ω h => h.mono fun n hn => by simp only [Function.comp_apply, hn])
    (fun n ω => (hfvol _).trans (volume_le_of_subset (boxCluster_subset n U ω u) p))
    (fun ω => (hfvol _).trans (volume_le_of_subset (clusterOff_subset U ω u) p))
    (hfin u p)
  have right := tendsto_toReal_lintegral
    (fun n => hg.comp (measurable_boxCluster n U v))
    ((hevent v).mono fun ω h => h.mono fun n hn => by simp only [Function.comp_apply, hn])
    (fun n ω => (hgvol _).trans (volume_le_of_subset (boxCluster_subset n U ω v) q))
    (fun ω => (hgvol _).trans (volume_le_of_subset (clusterOff_subset U ω v) q))
    (hfin v q)
  have disj := tendsto_toReal_lintegral
    (fun n => measurable_separated hf hg u v (measurable_boxCluster n U u)
      (measurable_boxCluster n U v))
    ((hevent u).mp ((hevent v).mono fun ω hv hu =>
      (hu.and hv).mono fun n hn => by rw [hn.1, hn.2]))
    (fun n ω => (separated_le hfvol hgvol _ _).trans
      (add_le_add (volume_le_of_subset (boxCluster_subset n U ω u) (p + q))
        (volume_le_of_subset (boxCluster_subset n U ω v) (p + q))))
    (fun ω => (separated_le hfvol hgvol _ _).trans
      (add_le_add (volume_le_of_subset (clusterOff_subset U ω u) (p + q))
        (volume_le_of_subset (clusterOff_subset U ω v) (p + q))))
    (by
      have hmeas : Measurable (fun ω => volScore (p + q) (cluster ω u)) :=
        (measurable_volScore (p + q)).comp (Bridge.measurable_cluster u)
      rw [lintegral_add_left hmeas]
      exact ENNReal.add_lt_top.mpr ⟨hfin u (p + q), hfin v (p + q)⟩)
  exact (left.mul right).sub disj

private theorem volScore_finset_ne_top (k : ℕ) (A : Finset Site) :
    volScore k A ≠ ⊤ := by simp [volScore]

private theorem markScore_finset_ne_top (z : Site) (A : Finset Site) :
    markScore z A ≠ ⊤ := by unfold markScore; split_ifs <;> simp

private theorem volScore_box_toReal (n k : ℕ) (A : Finset (BoxSite.{w} n)) :
    (volScore k (↑(A.map (boxEmbedding n)))).toReal = (A.card : ℝ) ^ k := by
  rw [volScore, Set.encard_coe_eq_coe_finsetCard, Finset.card_map]
  simp [ENNReal.toReal_pow]

private theorem markScore_box_toReal (n : ℕ) (z : BoxSite.{w} n) (A : Finset (BoxSite.{w} n)) :
    (markScore z.down.val (↑(A.map (boxEmbedding n)))).toReal = if z ∈ A then 1 else 0 := by
  have hmem : z.down.val ∈ (↑(A.map (boxEmbedding n)) : Set Site) ↔ z ∈ A := by
    change boxEmbedding n z ∈ A.map (boxEmbedding n) ↔ z ∈ A
    rw [Finset.mem_map]
    exact ⟨fun ⟨a, ha, haz⟩ => (boxEmbedding n).injective haz ▸ ha,
      fun hz => ⟨z, hz, rfl⟩⟩
  simp only [markScore, hmem, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]

private theorem deficit_volume (L : ℕ) (β : ℝ≥0) (U : Finset Site) (p q : ℕ) (u v : Site) :
    deficit L β (clusterOff U) (volScore p) (volScore q) u v = offDeficit L β U p q u v := by
  have hE : MeasurableSet {ω | clusterOff U ω u ≠ clusterOff U ω v} :=
    (measurableSet_clusters_eq (measurable_clusterOff' U u) (measurable_clusterOff' U v)).compl
  simp only [deficit, offDeficit, offMoment, ← lintegral_indicator hE, separated, volScore,
    Set.indicator, Set.mem_ofPred_eq]

private theorem lintegral_mark (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u z : Site) :
    (∫⁻ ω, markScore z (clusterOff U ω u) ∂percolationMeasure L β) = twoPointOff L β U u z := by
  exact lintegral_indicator_one (measurable_clusterOff' U u (measurableSet_mem z))

private theorem clusterOff_sep (U : Finset Site) (ω : Config) (u v y : Site)
    (hy : y ∈ clusterOff U ω v) :
    clusterOff U ω u ≠ clusterOff U ω v ↔ v ∉ clusterOff U ω u := by
  constructor
  · intro h hv
    refine h ?_
    rw [clusterOff_of_notMem hv.1, clusterOff_of_notMem hy.1]
    exact (cluster_eq_of_mem hv.2).symm
  · intro h heq
    apply h
    rw [heq, clusterOff_of_notMem hy.1]
    exact mem_cluster_self _ _

private theorem deficit_vertex (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u z v y : Site) :
    deficit L β (clusterOff U) (markScore z) (markScore y) u v =
      vertexDeficit L β U u z v y := by
  let E := {ω : Config | z ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω v ∧ v ∉ clusterOff U ω u}
  have hE : MeasurableSet E := (measurable_clusterOff' U u (measurableSet_mem z)).inter
    ((measurable_clusterOff' U v (measurableSet_mem y)).inter
      (measurable_clusterOff' U u (measurableSet_mem v)).compl)
  have hsep : (∫⁻ ω, separated (markScore z) (markScore y) (clusterOff U ω u) (clusterOff U ω v)
        ∂percolationMeasure L β) = percolationMeasure L β E := by
    rw [← lintegral_indicator_one hE]
    apply lintegral_congr
    intro ω
    by_cases hz : z ∈ clusterOff U ω u <;> by_cases hy : y ∈ clusterOff U ω v
    · simp [separated, markScore, hz, hy, clusterOff_sep U ω u v y hy, E, Set.indicator]
    all_goals simp [separated, markScore, hz, hy, E]
  rw [deficit, vertexDeficit, ENNReal.toReal_mul, lintegral_mark, lintegral_mark, hsep]

set_option linter.unusedVariables false in
/-- This records the lattice order obtained by exhaustion, with both kinds of root kernel. -/
theorem exterior_deficit_domain_order_on_lattice_of_inputs
    (h_finite_exterior_deficit_intensity_derivative :
    ∀ (Λ : Type w) (instF : Fintype Λ) (instD : DecidableEq Λ) (I H : Sym2 Λ → ℝ)
    (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) (u v : Λ),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun t ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(I e.1 + t * H e.1))
        else Real.exp (-(I e.1 + t * H e.1))
    let K : Finset Λ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Λ → Finset Λ := fun S ω x =>
      S.filter fun y =>
        x ∈ S ∧ Relation.ReflTransGen
          (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ h : ¬ (s(a, b)).IsDiag, ω ⟨s(a, b), h⟩ = true) x y
    let W (A B : Finset Λ) := ∑ a ∈ A, ∑ b ∈ B, H s(a, b)
    let claim (f g : Finset Λ → ℝ) :=
      let mean (t : ℝ) (S : Finset Λ) (x : Λ) (F : Finset Λ → ℝ) :=
        ∑ ω, weight t ω * F (K S ω x)
      let q (t : ℝ) (S : Finset Λ) :=
        mean t S u f * mean t S v g -
          ∑ ω, weight t ω * (if K S ω u ≠ K S ω v then f (K S ω u) * g (K S ω v) else 0)
      ∀ S : Finset Λ,
        let part (ω : {e : Sym2 Λ // ¬ e.IsDiag} → Bool) := S.image (K S ω)
        let a₁ := ∑ ω, weight 0 ω *
          ∑ F ∈ (part ω).erase (K S ω u),
            W (K S ω u) F * (f (K S ω u ∪ F) - f (K S ω u)) *
              (mean 0 S v g - if K S ω v ≠ K S ω u ∧ K S ω v ≠ F then g (K S ω v) else 0)
        let a₂ := ∑ ω, weight 0 ω *
          ∑ F ∈ (part ω).erase (K S ω v),
            W (K S ω v) F * (g (K S ω v ∪ F) - g (K S ω v)) *
              (mean 0 S u f - if K S ω u ≠ K S ω v ∧ K S ω u ≠ F then f (K S ω u) else 0)
        let a₃ := ∑ ω, weight 0 ω *
          (if K S ω u ≠ K S ω v then W (K S ω u) (K S ω v) * f (K S ω u) * g (K S ω v)
            else 0)
        0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧
        HasDerivWithinAt (fun t => q t S) (a₁ + a₂ + a₃) (Ici 0) 0 ∧
        ∀ S' ⊆ S, q 0 S' ≤ q 0 S
    (∀ p q : ℕ+, claim (fun A => (A.card : ℝ) ^ (p : ℕ))
      (fun A => (A.card : ℝ) ^ (q : ℕ))) ∧
    ∀ z y : Λ, claim (fun A => if z ∈ A then 1 else 0) (fun A => if y ∈ A then 1 else 0))
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U U' : Finset (Fin 6 → ℤ)) (hUU' : U ⊆ U') :
    (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ, offDeficit L β U' p q u v ≤ offDeficit L β U p q u v) ∧
    ∀ u z v y : Fin 6 → ℤ, vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y := by
  classical
  have hfin0 (k : ℕ) : ∫⁻ ω, volScore k (cluster ω 0) ∂percolationMeasure L β < ⊤ := by
    by_cases hL : 1 ≤ L
    · have hUI := (h_subcritical_uniform_integrability L hL β hβ).2.1 k
      obtain ⟨M, hM⟩ := ((tendsto_order.1 hUI).2 1 zero_lt_one).exists
      let tail (b : ℝ≥0) (_ : b ≤ β) :=
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ volScore k (cluster ω 0)},
          volScore k (cluster ω 0) ∂percolationMeasure L b
      have hle : tail β le_rfl ≤ ⨆ b, ⨆ hb, tail b hb := le_iSup₂ (f := tail) β le_rfl
      exact finite_integral_of_tail ((measurable_volScore k).comp (Bridge.measurable_cluster 0)) M
        ((hle.trans_lt hM).trans ENNReal.one_lt_top)
    · exact volumeMoment_lt_top hβ k
  have hfin (x : Site) (k : ℕ) := root_moments_finite L β x hfin0 k
  have htrunc (n R : ℕ) (x : Site) (ω : Config)
      (hm : ∀ i, |x i| + R + L ≤ (n : ℤ))
      (hr : ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) :
      cluster (boxConfig n ω) x = cluster ω x :=
    ((h_box_truncation L).1 n R x ω hm).2 hr
  have hexhaust (A : Finset Site) (x : Site) : ∀ᵐ ω ∂percolationMeasure L β,
      ∀ᶠ n in atTop, boxCluster n A ω x = clusterOff A ω x := by
    have hf := ae_lt_top ((measurable_volScore 1).comp (Bridge.measurable_cluster x)) (hfin x 1).ne
    filter_upwards [hf] with ω hω
    refine eventually_boxCluster L htrunc A x ω (Set.encard_lt_top_iff.mp ?_)
    have hω' : ((cluster ω x).encard : ℝ≥0∞) < ⊤ := by simpa [volScore] using hω
    exact ENat.toENNReal_lt.mp hω'
  have finiteOrder (n : ℕ) (u v : BoxSite.{w} n) :=
    h_finite_exterior_deficit_intensity_derivative (BoxSite.{w} n) inferInstance inferInstance
      (boxIntensity L β n) (fun _ => 0) (fun _ => by unfold boxIntensity; positivity)
      (fun _ => le_rfl) u v
  constructor
  · intro p q u v
    rw [← deficit_volume, ← deficit_volume]
    have hlim (A : Finset Site) := box_to_lattice_deficit L β A u v
      (volScore p) (volScore q) (measurable_volScore p) (measurable_volScore q)
      p q (fun _ => le_rfl) (fun _ => le_rfl) hfin (hexhaust A)
    refine le_of_tendsto_of_tendsto (hlim U') (hlim U) ?_
    filter_upwards [eventually_mem_box u, eventually_mem_box v] with n hu hv
    let a : BoxSite.{w} n := ⟨⟨u, hu⟩⟩
    let b : BoxSite.{w} n := ⟨⟨v, hv⟩⟩
    have h := ((finiteOrder n a b).1 p q (active n U)).2.2.2.2 (active n U')
      (active_mono hUU')
    change deficit L β (boxCluster n U') (volScore p) (volScore q) a.down.val b.down.val ≤
      deficit L β (boxCluster n U) (volScore p) (volScore q) a.down.val b.down.val
    rw [box_deficit_sum L β n U' _ _ a b (volScore_finset_ne_top _) (volScore_finset_ne_top _),
      box_deficit_sum L β n U _ _ a b (volScore_finset_ne_top _) (volScore_finset_ne_top _)]
    simp only [volScore_box_toReal]
    exact h
  · intro u z v y
    rw [← deficit_vertex, ← deficit_vertex]
    have hlim (A : Finset Site) := box_to_lattice_deficit L β A u v
      (markScore z) (markScore y) (measurable_markScore z) (measurable_markScore y)
      0 0 (markScore_le z) (markScore_le y) hfin (hexhaust A)
    refine le_of_tendsto_of_tendsto (hlim U') (hlim U) ?_
    filter_upwards [eventually_mem_box u, eventually_mem_box v, eventually_mem_box z,
      eventually_mem_box y] with n hu hv hz hy
    let a : BoxSite.{w} n := ⟨⟨u, hu⟩⟩
    let b : BoxSite.{w} n := ⟨⟨v, hv⟩⟩
    let c : BoxSite.{w} n := ⟨⟨z, hz⟩⟩
    let d : BoxSite.{w} n := ⟨⟨y, hy⟩⟩
    have h := ((finiteOrder n a b).2 c d (active n U)).2.2.2.2 (active n U')
      (active_mono hUU')
    change deficit L β (boxCluster n U') (markScore c.down.val) (markScore d.down.val) a.down.val b.down.val ≤
      deficit L β (boxCluster n U) (markScore c.down.val) (markScore d.down.val) a.down.val b.down.val
    rw [box_deficit_sum L β n U' _ _ a b (markScore_finset_ne_top _) (markScore_finset_ne_top _),
      box_deficit_sum L β n U _ _ a b (markScore_finset_ne_top _) (markScore_finset_ne_top _)]
    simp only [markScore_box_toReal]
    exact h

end Z6

end
