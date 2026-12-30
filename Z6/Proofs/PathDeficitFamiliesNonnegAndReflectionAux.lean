module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
import Z6.Proofs.PeelingActualContactPathsAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.TwoPoint.Translation

/-!
# Spatial mass of deficit paths

Bound the endpoint displacements by the pair moment of a single full cluster and use contact path
peeling for the remaining path sum. Relabel the configuration for reflection symmetry and exchange
the finite-mass Fourier sums with the root integral.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary554

noncomputable section
abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Tuple (n : ℕ) := Fin n → Finset Site
abbrev Wave := EuclideanSpace ℝ (Fin 6)
variable {L n : ℕ} {β : ℝ≥0}

@[expose] def wt (d : Site) := ENNReal.ofReal (1 + ‖latticeEuclid d‖ ^ 2)

def pairMass (K : Set Site) := ∑' z : K, ∑' y : K, wt (y.val - z.val)

theorem pairMass_shift (K : Set Site) (u : Site) : pairMass ((· + u) '' K) = pairMass K := by
  let e := Equiv.Set.image (· + u) K (add_left_injective u)
  unfold pairMass
  rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  rw [← e.tsum_eq]
  exact tsum_congr fun y => by
    change wt ((y.val + u) - (z.val + u)) = _
    rw [add_sub_add_right_eq_sub]

theorem pairMass_finite (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, pairMass (cluster ω 0) ∂percolationMeasure L β) < ⊤ := by
  refine Foundations.lintegral_lt_top_of_ball_bound hb _ (by norm_num : (1 : ℝ) ≤ 7) 14
    fun ω m hm => ?_
  let K := cluster ω 0
  let r := 2 * (m : ℝ) + 1
  have hr : 1 ≤ r := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : (K.encard : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ 6) := by
    refine (ENat.toENNReal_le.2 (Foundations.encard_le_of_forall_norm_lt hm)).trans_eq ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    simp [r]
  have hw (z y : K) : wt (y.val - z.val) ≤ ENNReal.ofReal (7 * r ^ 2) := by
    apply ENNReal.ofReal_le_ofReal
    have hs : ‖latticeEuclid (y.val - z.val)‖ ^ 2 ≤ ∑ _i : Fin 6, r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      simp only [latticeEuclid, PiLp.toLp_apply, Real.norm_eq_abs]
      have hy := Foundations.abs_le_of_norm_lt (hm y y.property) i
      have hz := Foundations.abs_le_of_norm_lt (hm z z.property) i
      have ha : |(y.val - z.val) i| ≤ 2 * (m : ℤ) + 1 := by
        rw [Pi.sub_apply, abs_le]
        have := abs_le.mp hy
        have := abs_le.mp hz
        constructor <;> omega
      unfold r
      exact_mod_cast ha
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    nlinarith
  calc pairMass K ≤ ∑' _z : K, ∑' _y : K, ENNReal.ofReal (7 * r ^ 2) :=
        tsum_le_tsum fun z => tsum_le_tsum (hw z)
    _ = (K.encard : ℝ≥0∞) * ((K.encard : ℝ≥0∞) * ENNReal.ofReal (7 * r ^ 2)) := by
      simp only [ENNReal.tsum_set_const]
    _ ≤ ENNReal.ofReal (r^6) * (ENNReal.ofReal (r^6) * ENNReal.ofReal (7 * r ^ 2)) := by
      gcongr
    _ = ENNReal.ofReal (7 * r ^ 14) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      ring_nf

def vertex (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u v z d : Site) :=
  ENNReal.ofReal (vertexDeficit L β U u z v (z+d))

def envelope (L : ℕ) (β : ℝ≥0) := ∫⁻ ω, pairMass (cluster ω 0) ∂percolationMeasure L β

theorem vertex_bound (U : Finset Site) (u v : Site)
    (h : ∀ z y, vertexDeficit L β U u z v y ≤
      (percolationMeasure L β {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
        y ∈ clusterOff U ω u}).toReal) :
    (∑' d, (∑' z, vertex L β U u v z d) * wt d) ≤ envelope L β := by
  let S (z y : Site) := {ω : Config | z ∈ cluster ω u ∧ y ∈ cluster ω u}
  let f (z y : Site) := (S z y).indicator (fun _ => wt (y - z))
  have hm (z y : Site) : MeasurableSet (S z y) :=
    (Bridge.measurable_cluster u (measurableSet_mem z)).inter (Bridge.measurable_cluster u (measurableSet_mem y))
  have hf (z y : Site) : Measurable (f z y) := measurable_const.indicator (hm z y)
  have he (ω : Config) : (∑' z, ∑' y, f z y ω) = pairMass (cluster ω u) := by
    unfold pairMass
    rw [tsum_subtype (cluster ω u) (fun z => ∑' y : cluster ω u, wt (y.val - z))]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ cluster ω u
    · rw [indicator_of_mem hz, tsum_subtype (cluster ω u) (fun y => wt (y-z))]
      exact tsum_congr fun y => by simp [f, S, indicator_apply, hz]
    · simp [f, S, hz]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  calc
    _ ≤ ∑' z, ∑' y, ∫⁻ ω, f z y ω ∂percolationMeasure L β := by
      refine tsum_le_tsum fun z => ?_
      conv_rhs => rw [← (Equiv.addLeft z).tsum_eq]
      refine tsum_le_tsum fun d => ?_
      simp only [Equiv.coe_addLeft, f, lintegral_indicator_const (hm _ _), add_sub_cancel_left]
      rw [mul_comm (wt d)]
      refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal (h z (z+d))).trans ?_) _
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono fun ω hω => ⟨Auxiliary47.clusterOff_subset_cluster U ω u hω.1,
        Auxiliary47.clusterOff_subset_cluster U ω u hω.2.2⟩
    _ = ∫⁻ ω, pairMass (cluster ω u) ∂percolationMeasure L β := by
      simp_rw [← he]
      rw [lintegral_tsum fun z => (Measurable.tsum (hf z)).aemeasurable]
      exact tsum_congr fun z => (lintegral_tsum fun y => (hf z y).aemeasurable).symm
    _ = envelope L β := by
      simpa only [zero_add, pairMass_shift, envelope] using lintegral_cluster_add L β 0 u pairMass

def att (L : ℕ) (A : Finset Site) (u : Site) := ENNReal.ofReal (attachWeight L A u)

theorem tsum_att (hL : 1 ≤ L) (A : Finset Site) :
    (∑' u, att L A u) = (A.card : ℝ≥0∞) := by
  have hrow (a : Site) : ∑' x : Site, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Site, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq (fun x : Site => ENNReal.ofReal (interaction L x))
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  simp only [att, attachWeight,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), hrow,
    Finset.sum_const, nsmul_eq_mul, mul_one]

def row (L : ℕ) (β : ℝ≥0) (A B U : Finset Site) (d : Site) :=
  ∑' u, att L A u * ∑' v, att L B v * ∑' z, vertex L β U u v z d

@[expose] def cost (f : Site → ℝ≥0∞) := ∑' d, f d * wt d

theorem cost_sum {ι : Type*} (w : ι → ℝ≥0∞) (f : ι → Site → ℝ≥0∞) :
    cost (fun d => ∑' i, w i * f i d) = ∑' i, w i * cost (f i) := by
  unfold cost
  simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]

@[expose] def Upper (L : ℕ) (β : ℝ≥0) := ∀ (U : Finset Site) (u z v y : Site),
    vertexDeficit L β U u z v y ≤
      (percolationMeasure L β {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
        y ∈ clusterOff U ω u}).toReal

theorem row_bound (hL : 1 ≤ L) (hu : Upper L β) (A B U : Finset Site) :
    cost (row L β A B U) ≤ A.card * (B.card * envelope L β) := by
  unfold row
  rw [cost_sum, ← tsum_att hL A, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => mul_le_mul_right ?_ _
  rw [cost_sum, ← tsum_att hL B, ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun v => mul_le_mul_right
    (vertex_bound U u v (fun z y => hu U u z v y)) _

private theorem mass_finite (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    Auxiliary151.mass L β m (fun _ => 1) < ⊤ := by
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  induction m with
  | zero =>
    rw [Auxiliary151.mass_zero hb (fun _ => 1)]
    simp only [volumeBiased, mul_one]
    rw [chiReal_coe] at hχ
    exact ENNReal.div_lt_top (susceptibility_lt_top hb).ne (ENNReal.toReal_pos_iff.mp hχ).1.ne'
  | succ m ih =>
    refine lt_of_le_of_lt (Auxiliary151.peel_right hL hb hG hχ m (fun _ => 1)) ?_
    have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (flowG L β)⁻¹)) ih
    rw [← Auxiliary151.mass_const_mul hb] at ht
    exact lt_of_le_of_lt (Auxiliary151.mass_mono fun p => mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (Auxiliary49.finLift_attachRate_one_bounds hL hb hG _).2) _) ht

theorem weight_succ (L : ℕ) (A : Tuple (n+1)) :
    pathWeight L A = ∏ i : Fin n, mergeRate L (A i.castSucc) (A i.succ) := by
  symm
  unfold pathWeight
  rw [Fin.rev_zero]
  refine Finset.prod_bij (fun i _ => i.castSucc) (fun i _ =>
    Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Fin.castSucc_injective _ h) ?_ ?_
  · intro j hj
    exact ⟨j.castPred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, by simp⟩
  · intro i _
    rw [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]

variable [NeZero n]

abbrev Paths (n : ℕ) [NeZero n] (ω : Config) :=
  {A : Tuple n // (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)}

def raw (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (ω : Config) (d : Site) :=
  ∑' A : Paths n ω, pathWeight L A.val *
    row L β (A.val 0) (A.val (Fin.rev 0)) (pathUnion A.val) d

def slice (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (ω : Config) (d : Site) :=
  raw L β n ω d / ((cluster ω 0).encard : ℝ≥0∞)

def mass (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (d : Site) :=
  ∫⁻ ω, slice L β n ω d ∂percolationMeasure L β

theorem slice_meas (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (d : Site) :
    Measurable (fun ω => slice L β n ω d) := by
  apply Measurable.div _ measurable_encard_cluster
  let S (A : Tuple n) := {ω : Config | (fun j => (A j : Set Site)) ∈
    cycleTuples n ω (cluster ω 0)}
  have hm (A : Tuple n) : MeasurableSet (S A) := by
    have he : S A = (⋂ j, ⋃ x : Site, {ω : Config | cluster ω x = (A j : Set Site)}) ∩
        {ω : Config | Function.Injective (fun j => (A j : Set Site))} ∩
        {ω : Config | cluster ω 0 = (A 0 : Set Site)} := by
      ext ω
      simp only [S, cycleTuples, clusters, mem_ofPred_eq, mem_range, mem_inter_iff,
        mem_iInter, mem_iUnion, and_assoc, eq_comm]
    rw [he]
    exact ((MeasurableSet.iInter fun j => MeasurableSet.iUnion fun x =>
      measurableSet_cluster_eq x (A j)).inter (MeasurableSet.const _)).inter
        (measurableSet_cluster_eq 0 (A 0))
  let g (A : Tuple n) := pathWeight L A * row L β (A 0) (A (Fin.rev 0)) (pathUnion A) d
  have hr (ω : Config) : raw L β n ω d = ∑' A, (S A).indicator (fun _ => g A) ω := by
    change (∑' A : {A : Tuple n // ω ∈ S A}, g A.val) = _
    refine (tsum_subtype {A : Tuple n | ω ∈ S A} g).trans ?_
    exact tsum_congr fun A => by simp [indicator_apply]
  simp_rw [hr]
  exact Measurable.tsum fun A => measurable_const.indicator (hm A)

theorem cost_slice (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (ω : Config) :
    cost (slice L β n ω) = cost (raw L β n ω) / ((cluster ω 0).encard : ℝ≥0∞) := by
  simp only [cost, slice, div_eq_mul_inv, mul_right_comm (raw L β n ω _), ENNReal.tsum_mul_right]

theorem cost_mass (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] :
    cost (mass L β n) = ∫⁻ ω, cost (slice L β n ω) ∂percolationMeasure L β := by
  unfold cost mass
  rw [lintegral_tsum (f := fun d ω => slice L β n ω d * wt d) fun d =>
    ((slice_meas L β n d).mul measurable_const).aemeasurable]
  exact tsum_congr fun d => (lintegral_mul_const _ (slice_meas L β n d)).symm

theorem cost_finite (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hu : Upper L β) (n : ℕ) [NeZero n] : cost (mass L β n) < ⊤ := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    let g (ω : Config) (p : cycleTuples (m+1) ω (cluster ω 0)) :=
      ((cluster ω 0).encard : ℝ≥0∞) * ((p.val (Fin.last m)).encard : ℝ≥0∞) *
        (∏ i : Fin m, mergeRate L (p.val i.castSucc) (p.val i.succ)) * 1
    let F (ω : Config) := (∑' p, g ω p) / ((cluster ω 0).encard : ℝ≥0∞)
    have hG := Auxiliary243.flowG_pos hL hb
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
    have hT : 0 < ENNReal.ofReal (cycleUnitT L β m) := by
      unfold cycleUnitT
      positivity
    have hF : (∫⁻ ω, F ω ∂percolationMeasure L β) < ⊤ := by
      have ht := ENNReal.mul_lt_top (mass_finite hL hb m)
        (show ENNReal.ofReal (cycleUnitT L β m) < ⊤ from ENNReal.ofReal_lt_top)
      unfold Auxiliary151.mass at ht
      rw [ENNReal.div_mul_cancel hT.ne' ENNReal.ofReal_ne_top] at ht
      exact ht
    have hc : envelope L β < ⊤ := pairMass_finite hb
    rw [cost_mass]
    refine lt_of_le_of_lt (lintegral_mono (g := fun ω => F ω * envelope L β) ?_) ?_
    · intro ω
      dsimp only [F]
      erw [cost_slice, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ _ (envelope L β)]
      apply mul_le_mul_left
      let e (A : Paths (m+1) ω) : cycleTuples (m+1) ω (cluster ω 0) :=
        ⟨fun j => A.val j, A.property⟩
      have hi : Function.Injective e := fun A B h => Subtype.ext (funext fun j =>
        Finset.coe_injective (congrFun (congrArg Subtype.val h) j))
      refine le_trans ?_ (mul_le_mul_left (tsum_comp_le_tsum_of_injective hi (g ω)) _)
      unfold raw
      erw [cost_sum, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun A => (mul_le_mul_right (row_bound hL hu _ _ _) _).trans_eq ?_
      have he : cluster ω 0 = (A.val 0 : Set Site) := A.property.2.2.symm
      simp only [g, e, he, weight_succ, Fin.rev_zero, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe]
      ring
    · rw [lintegral_mul_const' _ _ hc.ne]
      exact ENNReal.mul_lt_top hF hc

/-! ### Relabelling the rooted paths -/

private def mapBond (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) : Bond ≃ Bond where
  toFun b := ⟨b.1.map e, (Sym2.isDiag_map e.injective).not.mpr b.2⟩
  invFun b := ⟨b.1.map e.symm, (Sym2.isDiag_map e.symm.injective).not.mpr b.2⟩
  left_inv := by
    rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ x y => simp
  right_inv := by
    rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ x y => simp

private noncomputable def mapConfig (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) :
    (Bond → Bool) ≃ᵐ (Bond → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) (mapBond e)

private theorem mapConfig_apply (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) (h : x ≠ y) :
    mapConfig e ω ⟨s(e x, e y), Sym2.mk_isDiag_iff.not.mpr (e.injective.ne h)⟩ =
      ω ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) (mapBond e) ω
    ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩

private theorem mem_cluster_mapConfig (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) : e y ∈ cluster (mapConfig e ω) (e x) ↔ y ∈ cluster ω x := by
  have hadj (u v : Fin 6 → ℤ) :
      (∃ h : e u ≠ e v, mapConfig e ω ⟨s(e u, e v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
    constructor
    · rintro ⟨h, hω⟩
      have h' := fun huv => h (congrArg e huv)
      exact ⟨h', (mapConfig_apply e ω u v h').symm.trans hω⟩
    · rintro ⟨h, hω⟩
      exact ⟨e.injective.ne h, (mapConfig_apply e ω u v h).trans hω⟩
  simp only [cluster, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h' := Relation.ReflTransGen.lift
      (p := fun a b => ∃ h : a ≠ b, ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true)
      e.symm (fun u v huv => by
      apply (hadj (e.symm u) (e.symm v)).1
      simpa only [Equiv.apply_symm_apply] using huv) _ _ h
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h'
  · exact Relation.ReflTransGen.lift e (fun u v => (hadj u v).2) _ _

private theorem mapConfig_preserving (L : ℕ) (β : ℝ≥0) (e : Site ≃ Site)
    (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x)) :
    MeasurePreserving (mapConfig e) (percolationMeasure L β) (percolationMeasure L β) := by
  refine ⟨(mapConfig e).measurable, ?_⟩
  unfold percolationMeasure
  apply Eq.trans _ (Measure.infinitePi_map_piCongrLeft _ (mapBond e))
  congr 1
  exact congrArg Measure.infinitePi (funext fun ⟨b, hb⟩ => by
    induction b using Sym2.ind with
    | _ u v => simp only [mapBond, Equiv.coe_fn_mk, Sym2.map_mk, Sym2.lift_mk, hJ])

private theorem mem_relabel (e : Site ≃ Site) (A : Finset Site) (x : Site) :
    e x ∈ e.finsetCongr A ↔ x ∈ A := by
  rw [Equiv.finsetCongr_apply]
  exact Finset.mem_map' e.toEmbedding

private theorem closeAt_relabel (e : Site ≃ Site) (A : Finset Site) (ω : Bond → Bool) :
    closeAt (e.finsetCongr A) (mapConfig e ω) = mapConfig e (closeAt A ω) := by
  classical
  funext b
  obtain ⟨b, rfl⟩ := (mapBond e).surjective b
  obtain ⟨b, hb⟩ := b
  induction b using Sym2.ind with
  | _ x y =>
    have hxy := Sym2.mk_isDiag_iff.not.mp hb
    simp only [mapBond, Equiv.coe_fn_mk, Sym2.map_mk, closeAt, Sym2.mem_iff,
      and_or_left, exists_or, exists_eq_right, mem_relabel, mapConfig_apply e ω x y hxy]
    rw [mapConfig_apply e (closeAt A ω) x y hxy]
    simp only [closeAt, Sym2.mem_iff, and_or_left, exists_or, exists_eq_right]

private theorem twoPointOff_relabel (L : ℕ) (β : ℝ≥0) (e : Site ≃ Site)
    (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x))
    (A : Finset Site) (x y : Site) :
    twoPointOff L β (e.finsetCongr A) (e x) (e y) = twoPointOff L β A x y := by
  unfold twoPointOff
  have hm : MeasurableSet {ω | e y ∈ clusterOff (e.finsetCongr A) ω (e x)} :=
    Auxiliary47.measurable_clusterOff' _ _ (measurableSet_mem (e y))
  rw [← (mapConfig_preserving L β e hJ).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, clusterOff, mem_relabel, closeAt_relabel,
    mem_cluster_mapConfig]

private theorem vertex_relabel (L : ℕ) (β : ℝ≥0) (e : Site ≃ Site)
    (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x))
    (A : Finset Site) (u z v y : Site) :
    vertexDeficit L β (e.finsetCongr A) (e u) (e z) (e v) (e y) =
      vertexDeficit L β A u z v y := by
  unfold vertexDeficit
  rw [twoPointOff_relabel L β e hJ, twoPointOff_relabel L β e hJ]
  have hm (x y : Site) : MeasurableSet {ω | y ∈ clusterOff (e.finsetCongr A) ω x} :=
    Auxiliary47.measurable_clusterOff' _ _ (measurableSet_mem y)
  erw [← (mapConfig_preserving L β e hJ).measure_preimage
    ((hm (e u) (e z)).inter ((hm (e v) (e y)).inter (hm (e u) (e v)).compl)).nullMeasurableSet]
  congr 3
  ext ω
  simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, clusterOff, mem_relabel,
    closeAt_relabel, mem_cluster_mapConfig]

private theorem tuple_relabel (e : Site ≃ Site) (h0 : e 0 = 0) (ω : Config) (A : Tuple n) :
    (fun i => (A i : Set Site)) ∈ cycleTuples n ω (cluster ω 0) ↔
    (fun i => (e.finsetCongr (A i) : Set Site)) ∈
      cycleTuples n (mapConfig e ω) (cluster (mapConfig e ω) 0) := by
  have hc (x : Site) (B : Finset Site) :
      cluster (mapConfig e ω) (e x) = (e.finsetCongr B : Set Site) ↔
        cluster ω x = (B : Set Site) := by
    rw [Set.ext_iff, Set.ext_iff, e.surjective.forall]
    simp only [mem_cluster_mapConfig, Finset.mem_coe, mem_relabel]
  have hroot := hc 0 (A 0)
  rw [h0] at hroot
  have hmem (B : Finset Site) : (e.finsetCongr B : Set Site) ∈ clusters (mapConfig e ω) ↔
      (B : Set Site) ∈ clusters ω := by
    simp only [clusters, mem_range]
    rw [e.surjective.exists]
    simp only [hc]
  simp only [cycleTuples, mem_ofPred_eq, hmem, eq_comm (a := (e.finsetCongr (A 0) : Set Site)),
    hroot, Function.Injective, Finset.coe_inj, Equiv.apply_eq_iff_eq]
  exact and_congr_right fun _ => and_congr_right fun _ => eq_comm

private theorem sum_relabel (L : ℕ) (β : ℝ≥0) (e : Site ≃ Site)
    (h0 : e 0 = 0) (ha : ∀ x y, e (x+y) = e x + e y)
    (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x))
    (n : ℕ) [NeZero n] (ω : Config) (d : Site) :
    raw L β n (mapConfig e ω) (e d) = raw L β n ω d := by
  have hw (A : Finset Site) (x : Site) : att L (e.finsetCongr A) (e x) = att L A x := by
    simp only [att, attachWeight, Equiv.finsetCongr_apply, Finset.sum_map,
      Equiv.toEmbedding_apply, hJ]
  have hr (A B : Finset Site) :
      mergeRate L (e.finsetCongr A) (e.finsetCongr B) = mergeRate L A B := by
    rw [Auxiliary49.mergeRate_finite_left, Auxiliary49.mergeRate_finite_left]
    let E := e.subtypeEquiv (p := fun x => x ∈ B) (q := fun x => x ∈ e.finsetCongr B)
      (fun x => (mem_relabel e B x).symm)
    change (∑' x : {x // x ∈ e.finsetCongr B}, att L (e.finsetCongr A) x) = _
    rw [← E.tsum_eq]
    exact tsum_congr fun x => hw A x
  let E : Paths n ω ≃ Paths n (mapConfig e ω) :=
    (Equiv.arrowCongr (Equiv.refl (Fin n)) e.finsetCongr).subtypeEquiv
      (fun A => tuple_relabel e h0 ω A)
  unfold raw
  rw [← E.tsum_eq]
  refine tsum_congr fun A => ?_
  have hu : pathUnion (E A).val = e.finsetCongr (pathUnion A.val) := by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    change e x ∈ pathUnion (fun j => e.finsetCongr (A.val j)) ↔ _
    simp only [pathUnion, mem_relabel, Finset.mem_biUnion]
  rw [hu]
  have hp : pathWeight L (E A).val = pathWeight L A.val :=
    Finset.prod_congr rfl fun i _ => hr (A.val i) (A.val (finRotate n i))
  rw [hp]
  congr 1
  unfold row
  rw [← e.tsum_eq]
  refine tsum_congr fun u => ?_
  erw [hw (A.val 0), ← e.tsum_eq]
  congr 1
  refine tsum_congr fun v => ?_
  erw [hw (A.val (Fin.rev 0)), ← e.tsum_eq]
  congr 1
  exact tsum_congr fun z => by rw [vertex, ← ha, vertex_relabel L β e hJ, vertex]

theorem reflect_mass (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (d : Site) (i : Fin 6) :
    mass L β n (Function.update d i (-d i)) = mass L β n d := by
  let f (x : Site) := Function.update x i (-x i)
  have hi : Function.Involutive f := by
    intro x
    ext j
    by_cases h : j = i <;> simp [f, h]
  let e : Site ≃ Site := hi.toPerm
  have h0 : e 0 = 0 := by
    ext j
    by_cases h : j = i <;> simp [e, f, h]
  have ha (x y : Site) : e (x+y) = e x + e y := by
    ext j
    by_cases h : j = i <;> simp [e, f, h, add_comm]
  have hJ (x y : Site) : interaction L (e y - e x) = interaction L (y - x) := by
    have hz : e y - e x = 0 ↔ y - x = 0 := by simp [sub_eq_zero]
    have hb (j : Fin 6) : |(e y - e x) j| = |(y - x) j| := by
      by_cases h : j = i <;> simp [e, f, h, neg_add_eq_sub, abs_sub_comm]
    simp only [interaction, ne_eq, hz, hb]
  change mass L β n (e d) = _
  unfold mass
  rw [← (mapConfig_preserving L β e hJ).lintegral_comp (slice_meas L β n (e d))]
  refine lintegral_congr fun ω => ?_
  have hc : cluster (mapConfig e ω) 0 = e '' cluster ω 0 := by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image]
    simpa only [h0] using mem_cluster_mapConfig e ω 0 x
  rw [slice, sum_relabel L β e h0 ha hJ, hc, e.injective.encard_image]
  rfl

/-- The Fourier representation under a finite total mass assumption. -/
def Represents (f : Site → ℝ≥0∞) (g : Wave → ℂ) : Prop :=
  (∑' d, f d) ≠ ⊤ → ∀ k, g k = ∑' d, (f d).toReal * F16.latticePhase k d

theorem phase_norm (k : Wave) (d : Site) : ‖F16.latticePhase k d‖ = 1 := by
  simp [F16.latticePhase]

theorem rep_sum {ι : Type} (f : ι → Site → ℝ≥0∞) (g : ι → Wave → ℂ)
    (h : ∀ i, Represents (f i) (g i)) :
    Represents (fun d => ∑' i, f i d) (fun k => ∑' i, g i k) := by
  intro ht k
  have hf := ne_top_of_tsum_ne_top ht
  rw [tsum_comm] at ht
  have hi := ne_top_of_tsum_ne_top ht
  have hs : Summable (Function.uncurry (fun i d =>
      ((f i d).toReal : ℂ) * F16.latticePhase k d)) := by
    apply Summable.of_norm
    simp only [Function.uncurry, norm_mul, phase_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.summable_toReal (f := fun p : ι × Site => f p.1 p.2)
      (by rw [tsum_prod]; exact ht)
  simp_rw [fun i => h i (hi i) k]
  rw [← hs.tsum_comm]
  refine tsum_congr fun d => ?_
  rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (hf d)), Complex.ofReal_tsum,
    tsum_mul_right]

theorem rep_scale (c : ℝ≥0∞) {f : Site → ℝ≥0∞} {g : Wave → ℂ} (h : Represents f g) :
    Represents (fun d => c * f d) (fun k => c.toReal • g k) := by
  intro ht k
  by_cases hc : c = 0
  · simp [hc]
  have hf : (∑' d, f d) ≠ ⊤ := by
    intro he
    rw [ENNReal.tsum_mul_left, he, ENNReal.mul_top hc] at ht
    contradiction
  simp only [h hf k, Complex.real_smul, ENNReal.toReal_mul, Complex.ofReal_mul, mul_assoc,
    tsum_mul_left]

theorem att_nn (L : ℕ) (A : Finset Site) (x : Site) : 0 ≤ attachWeight L A x :=
  Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _

theorem rep_row (hn : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y)
    (A B U : Finset Site) : Represents (row L β A B U) (phasedPathEndDeficit L β A B U) := by
  have hz (u v z : Site) : Represents (vertex L β U u v z)
      (fun k => ∑' y, F16.latticePhase k (y-z) * (vertexDeficit L β U u z v y : ℂ)) := by
    intro _ k
    dsimp only
    conv_lhs => rw [← (Equiv.addLeft z).tsum_eq]
    exact tsum_congr fun d => by
      simp only [Equiv.coe_addLeft, add_sub_cancel_left, vertex, ENNReal.toReal_ofReal (hn _ _ _ _ _),
        mul_comm]
  have huv (u v : Site) := rep_sum _ _ (hz u v)
  have hu (u : Site) := rep_sum _ _ (fun v => rep_scale (att L B v) (huv u v))
  have he := rep_sum _ _ (fun u => rep_scale (att L A u) (hu u))
  unfold row phasedPathEndDeficit
  simpa only [att, ENNReal.toReal_ofReal (att_nn _ _ _),
    Complex.real_smul, Complex.ofReal_mul, mul_assoc, tsum_mul_left] using he

theorem mass_eq (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (d : Site) :
    (rootBracket L β fun ω K =>
      ∑' A : {A : Tuple n // (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
        pathWeight L A.val *
          ∑' u, ∑' v, ∑' z,
            ENNReal.ofReal (attachWeight L (A.val 0) u * attachWeight L (A.val (Fin.rev 0)) v *
              vertexDeficit L β (pathUnion A.val) u z v (z + d))) = mass L β n d := by
  simp only [mass, slice, raw, row, vertex, att, rootBracket, mul_assoc,
    ENNReal.ofReal_mul (att_nn _ _ _), ENNReal.tsum_mul_left]

theorem rep_slice (hn : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y)
    (n : ℕ) [NeZero n] (ω : Config) (hf : (cluster ω 0).Finite) :
    Represents (slice L β n ω) (fun k =>
      F16.pathSum L n (fun A =>
        phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) k) ω (cluster ω 0) /
          (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)) := by
  have he := rep_sum _ _ fun A : Paths n ω => rep_scale (pathWeight L A.val)
    (rep_row hn (A.val 0) (A.val (Fin.rev 0)) (pathUnion A.val))
  have hr := rep_scale ((cluster ω 0).encard : ℝ≥0∞)⁻¹ he
  have hl (f : Tuple n → ℂ) : F16.pathSum L n f ω (cluster ω 0) =
      ∑' A : Paths n ω, (pathWeight L A.val).toReal • f A.val := by
    unfold F16.pathSum Paths
    rw [← hf.coe_toFinset, finLift_coe]
  unfold slice raw
  have hd (x y : ℝ≥0∞) : x⁻¹ * y = y / x := by rw [div_eq_mul_inv, mul_comm]
  simpa only [hd, hl, ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div] using hr

theorem total_finite {f : Site → ℝ≥0∞} (hf : cost f < ⊤) : ∑' d, f d < ⊤ := by
  refine lt_of_le_of_lt (tsum_le_tsum fun d => le_mul_of_one_le_right' ?_) hf
  unfold wt
  rw [ENNReal.one_le_ofReal]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem fourier (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y)
    (ht : ∑' d, mass L β n d < ⊤) (k : Wave) :
    phasedPathDeficit L β n k = ∑' d, (mass L β n d).toReal * F16.latticePhase k d := by
  have hm := slice_meas L β n
  have hsum : (∫⁻ ω, ∑' d, slice L β n ω d ∂percolationMeasure L β) ≠ ⊤ := by
    rw [lintegral_tsum fun d => (hm d).aemeasurable]
    exact ht.ne
  let g (d : Site) (ω : Config) := ((slice L β n ω d).toReal : ℂ) * F16.latticePhase k d
  have hg (d : Site) : AEStronglyMeasurable (g d) (percolationMeasure L β) :=
    ((hm d).ennreal_toReal.complex_ofReal.mul measurable_const).aestronglyMeasurable
  have hg' : (∑' d, ∫⁻ ω, ‖g d ω‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ht.ne (tsum_le_tsum fun d => lintegral_mono fun ω => ?_)
    simp only [g, ← ofReal_norm, norm_mul, phase_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  calc
    _ = ∫ ω, ∑' d, g d ω ∂percolationMeasure L β := by
      apply integral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hb, ae_lt_top (Measurable.tsum hm) hsum]
        with ω hω htω
      have hf : (cluster ω 0).Finite := by
        rw [← Set.encard_ne_top_iff]
        intro h
        exact hω (by rw [h]; rfl)
      exact rep_slice hn n ω hf htω.ne k
    _ = _ := by
      rw [integral_tsum hg hg']
      refine tsum_congr fun d => ?_
      unfold g
      rw [integral_mul_const, integral_complex_ofReal, integral_toReal (hm d).aemeasurable
        (ae_lt_top (hm d) (ne_top_of_tsum_ne_top ht.ne d))]
      rfl

end
end Auxiliary554
end Z6
