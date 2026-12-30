module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Critical
import PercLib.Percolation.Bond.SusceptibilityDerivative
import PercLib.Percolation.Bond.FiniteSetCriterion

/-! # The first derivative tree bound in free boxes

We transfer the restricted connection event to the induced open graph. The two
orientations of each pivotal bond give the ordered tree sum. All estimates
are finite-volume estimates, including the reciprocal comparison before exhaustion.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary38

open PercLib.Percolation.Bond

private abbrev V := Fin 6 → ℤ
private abbrev box (n : ℕ) : Finset V :=
  Finset.Icc (fun _ => -(n : ℤ)) fun _ => (n : ℤ)

private theorem mem_box_iff (n : ℕ) (a : V) :
    a ∈ box n ↔ ∀ i, |a i| ≤ (n : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

open Classical in
private noncomputable def cfg (n : ℕ) (ω : Bond → Bool) (e : Bond) : Bool :=
  if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false

private theorem cfg_edge (n : ℕ) (ω : Config V) (a b : V) (h : a ≠ b) :
    cfg n (Bridge.toBondConfig ω) ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true ↔
      a ∈ box n ∧ b ∈ box n ∧ (openGraph ω).Adj a b := by
  classical
  rw [mem_box_iff, mem_box_iff]
  simp [cfg, openGraph_adj_iff, Bridge.toBondConfig_apply, h,
    and_assoc]

private abbrev event (S : Finset V) (x y : S) : Set (Config V) :=
  {ω | ((openGraph ω).induce (S : Set V)).Reachable x y}

private theorem mem_event (n : ℕ) (x y : box n) (ω : Config V) :
    y.val ∈ Z6.cluster (cfg n (Bridge.toBondConfig ω)) x.val ↔ ω ∈ event (box n) x y := by
  change Relation.ReflTransGen _ _ _ ↔ ((openGraph ω).induce _).Reachable x y
  constructor
  · intro h
    have liftPath {z : V} (p : z ∈ Z6.cluster (cfg n (Bridge.toBondConfig ω)) x.val) :
        ∃ hz : z ∈ box n, ((openGraph ω).induce ((box n : Finset V) : Set V)).Reachable x ⟨z,hz⟩ := by
      change Relation.ReflTransGen _ _ _ at p
      induction p with
      | refl => exact ⟨x.property, .rfl⟩
      | @tail a b _ edge ih =>
        obtain ⟨ha, path⟩ := ih
        obtain ⟨hne, ho⟩ := edge
        obtain ⟨_, hb, hab⟩ := (cfg_edge n ω a b hne).mp ho
        exact ⟨hb, path.trans (SimpleGraph.Adj.reachable (G := (openGraph ω).induce _)
          (u := ⟨a,ha⟩) (v := ⟨b,hb⟩) hab)⟩
    exact (liftPath h).choose_spec
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact .refl
    | @tail u v _ hadj ih =>
      have ha : (openGraph ω).Adj u.val v.val := hadj
      exact ih.tail ⟨ha.ne, (cfg_edge n ω _ _ ha.ne).mpr ⟨u.2, v.2, ha⟩⟩

private noncomputable abbrev profile (L : ℕ) (b : ℝ) := intensityProfile (Bridge.boxKernel L) b.toNNReal
private noncomputable abbrev tau (L n : ℕ) (x y : box n) (b : ℝ) : ℝ :=
  (law (profile L b)).real (event (box n) x y)

private theorem tau_eq (L n : ℕ) (x y : box n) (b : ℝ) :
    (percolationMeasure L b.toNNReal {ω | y.val ∈ Z6.cluster (cfg n ω) x.val}).toReal =
      tau L n x y b := by
  classical
  have hm : Measurable (cfg n) := by
    refine measurable_pi_iff.mpr fun e => ?_
    unfold cfg
    split_ifs
    · exact measurable_pi_apply e
    · exact measurable_const
  have hE : MeasurableSet {ω | y.val ∈ Z6.cluster (cfg n ω) x.val} :=
    ((Bridge.measurable_cluster x.val).comp hm) (measurableSet_mem y.val)
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig hE]
  congr 2
  ext ω
  exact mem_event n x y ω

private abbrev piv (S : Finset V) (x y : S) (e : Sym2 V) : Set (Config V) :=
  {ω | insert e ω ∈ event S x y ∧ ω \ {e} ∉ event S x y}

private noncomputable def rate (L n : ℕ) (x y : box n) (b : ℝ) : ℝ :=
  ∑ e ∈ (box n).sym2, ((Bridge.boxKernel L e : ℝ) * Real.exp (-b * Bridge.boxKernel L e)) *
    (law (profile L b)).real (piv (box n) x y e)

private theorem rate_cont (L n : ℕ) (x y : box n) : Continuous (rate L n x y) := by
  classical
  have hp : Continuous (profile L) :=
    (continuous_intensityProfile_pi _).comp continuous_real_toNNReal
  refine continuous_finsetSum _ fun e _ => Continuous.mul (by fun_prop) ?_
  have hdet : Continuous fun q : Sym2 V → unitInterval => law q (piv (box n) x y e) := by
    apply continuous_prodBernoulli_of_determined (box n).sym2
    intro ω η heq
    have hagree (a : V) (ha : a ∈ box n) (c : V) (hc : c ∈ box n) :
        s(a,c) ∈ ω ↔ s(a,c) ∈ η := by
      have hm : s(a,c) ∈ ((box n).sym2 : Set (Sym2 V)) := Finset.mk_mem_sym2_iff.mpr ⟨ha,hc⟩
      simpa only [mem_inter_iff, hm, and_true] using Set.ext_iff.mp heq s(a,c)
    apply and_congr
    · apply localConn_iff_of_agree
      intro a ha c hc
      simp only [mem_insert_iff, hagree a ha c hc]
    · apply not_congr
      apply localConn_iff_of_agree
      intro a ha c hc
      simp only [Set.mem_sdiff, hagree a ha c hc]
  exact continuous_iff_continuousAt.mpr fun b =>
    (ENNReal.continuousAt_toReal (measure_ne_top (law (profile L b)) (piv (box n) x y e))).tendsto.comp
      ((hdet.comp hp).tendsto b)

private theorem rate_bound (L n : ℕ) (x y : box n) (b : ℝ) (hb : 0 ≤ b) :
    rate L n x y b ≤ ∑ u : box n, ∑ v : box n,
      tau L n x u b * interaction L (v.val - u.val) * tau L n v y b := by
  classical
  let S := box n
  let J := Bridge.boxKernel L
  let τ (a c : S) := tau L n a c b
  let term (p : S × S) := τ x p.1 * (J s(p.1.val, p.2.val) : ℝ) * τ p.2 y
  let pairs := (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2)
  let key (p : S × S) := s(p.1.val, p.2.val)
  calc rate L n x y b ≤ ∑ e ∈ S.sym2, ∑ p ∈ pairs.filter (fun p => key p = e), term p := by
        refine Finset.sum_le_sum fun e he => ?_
        have ht := measureReal_pivotal_localConn_le S (profile L b) he x y
        have hexp : Real.exp (-b * J e) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (J e).coe_nonneg)
        calc _ ≤ (J e : ℝ) * (law (profile L b)).real (piv S x y e) := by
                  change (J e : ℝ) * Real.exp (-b * J e) * _ ≤ _
                  gcongr
                  exact mul_le_of_le_one_right (J e).coe_nonneg hexp
             _ ≤ _ := (mul_le_mul_of_nonneg_left ht (J e).coe_nonneg).trans_eq (by
                  rw [Finset.mul_sum, Finset.filter_filter]
                  apply Finset.sum_congr (by ext p; simp only [Finset.mem_filter, key])
                  intro p hp
                  have hkey : key p = e := (Finset.mem_filter.mp hp).2.2
                  rw [← hkey]
                  change (J (key p) : ℝ) * (τ x p.1 * τ p.2 y) = _
                  dsimp only [term, key]
                  ring)
    _ = ∑ p ∈ pairs, term p := Finset.sum_fiberwise_of_maps_to
        (fun p _ => Finset.mk_mem_sym2_iff.mpr ⟨p.1.property, p.2.property⟩) _
    _ ≤ ∑ p : S × S, term p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun p _ _ => mul_nonneg
          (mul_nonneg measureReal_nonneg (J _).coe_nonneg) measureReal_nonneg)
    _ = _ := by simp only [Fintype.sum_prod_type, term, J, Bridge.coe_boxKernel_mk, τ, S]

private theorem tau_deriv (L n : ℕ) (x y : box n) (b : ℝ) (hb : 0 ≤ b) :
    HasDerivWithinAt (tau L n x y) (rate L n x y b) (Ici 0) b :=
  law_localConn_hasDerivWithinAt (Bridge.boxKernel L) (box n) x y hb

private def origin (n : ℕ) : box n := ⟨0, (mem_box_iff n 0).2 (by simp)⟩

private instance (n : ℕ) : Nonempty (box n) := ⟨origin n⟩

private noncomputable def mass (L n : ℕ) (x : box n) (b : ℝ) : ℝ := ∑ y, tau L n x y b

private noncomputable def peak (L n : ℕ) (b : ℝ) : ℝ := ⨆ x, mass L n x b

private theorem mass_le_peak (L n : ℕ) (x : box n) (b : ℝ) :
    mass L n x b ≤ peak L n b := le_ciSup (finite_range (fun y => mass L n y b)).bddAbove x

private theorem peak_one (L n : ℕ) (b : ℝ) : 1 ≤ peak L n b := by
  let x := origin n
  have h : event (box n) x x = univ := Set.eq_univ_of_forall fun _ => SimpleGraph.Reachable.rfl
  calc 1 = tau L n x x b := by simp [tau, h]
       _ ≤ mass L n x b := Finset.single_le_sum (fun y _ => (measureReal_nonneg :
         0 ≤ tau L n x y b)) (Finset.mem_univ x)
       _ ≤ _ := mass_le_peak L n x b

private theorem row_bound (L n : ℕ) (u : V) :
    (∑ v : box n, interaction L (v.val - u)) ≤ 1 := by
  rw [Finset.sum_coe_sort (box n) (fun v => interaction L (v - u))]
  have hs := (Equiv.subRight u).summable_iff.mpr (Bridge.summable_interaction L)
  calc _ ≤ ∑' v : V, interaction L (v - u) :=
         hs.sum_le_tsum _ (fun _ _ => Bridge.interaction_nonneg L _)
       _ = ∑' v : V, interaction L v := (Equiv.subRight u).tsum_eq _
       _ ≤ 1 := by
         cases L with
         | zero => simp [interaction]
         | succ k =>
           rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) (by omega)]

private theorem mass_deriv (L n : ℕ) (x : box n) {b : ℝ} (hb : 0 ≤ b) :
    HasDerivWithinAt (mass L n x) (∑ y, rate L n x y b) (Ici 0) b :=
  HasDerivWithinAt.fun_sum fun y _ => tau_deriv L n x y b hb

private theorem mass_rate_bound (L n : ℕ) (x : box n) {b : ℝ} (hb : 0 ≤ b) :
    (∑ y, rate L n x y b) ≤ peak L n b * mass L n x b := by
  let τ (u v : box n) := tau L n u v b
  let J (u v : box n) := interaction L (v.val - u.val)
  have hτ (u v : box n) : 0 ≤ τ u v := measureReal_nonneg
  have hJ (u v : box n) : 0 ≤ J u v := Bridge.interaction_nonneg L _
  have hpeak := (zero_le_one.trans (peak_one L n b))
  calc _ ≤ ∑ y : box n, ∑ u : box n, ∑ v : box n, τ x u * J u v * τ v y :=
            Finset.sum_le_sum fun y _ => rate_bound L n x y b hb
       _ = ∑ u : box n, τ x u * ∑ v : box n, J u v * mass L n v b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            simp only [mass, Finset.mul_sum, τ, mul_assoc]
       _ ≤ ∑ u : box n, τ x u * peak L n b := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hτ x u)
            calc ∑ v : box n, J u v * mass L n v b ≤ ∑ v : box n, J u v * peak L n b :=
                   Finset.sum_le_sum fun v _ =>
                     mul_le_mul_of_nonneg_left (mass_le_peak L n v b) (hJ u v)
                 _ = (∑ v : box n, J u v) * peak L n b := (Finset.sum_mul ..).symm
                 _ ≤ _ := mul_le_of_le_one_left hpeak (row_bound L n u)
       _ = _ := by rw [← Finset.sum_mul, mul_comm]; rfl

private theorem peak_mono_beta (L n : ℕ) : MonotoneOn (peak L n) (Ici 0) := by
  intro a ha b hb hab
  apply ciSup_le
  intro x
  exact (Finset.sum_le_sum fun y _ => monotoneOn_law_localConn
    (Bridge.boxKernel L) (box n) x y ha hb hab).trans (mass_le_peak L n x b)

-- Choose a maximizing root at the right endpoint. Its susceptibility is smooth
-- even at a parameter where two different roots exchange the maximum.
private theorem peak_increment (L n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    peak L n v - peak L n u ≤ peak L n v ^ 2 * (v - u) := by
  obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x => mass L n x v)
  change mass L n x v = peak L n v at hx
  have hd (w : ℝ) (hw : w ∈ interior (Icc u v)) :
      HasDerivAt (mass L n x) (∑ y, rate L n x y w) w := by
    rw [interior_Icc] at hw
    have hw0 := hu.trans_lt hw.1
    exact (mass_deriv L n x hw0.le).hasDerivAt (Ici_mem_nhds hw0)
  have hc : ContinuousOn (mass L n x) (Icc u v) :=
    fun w hw => (mass_deriv L n x (hu.trans hw.1)).continuousWithinAt.mono
      (fun _ hz => hu.trans hz.1)
  have h := (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le hc
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (C := peak L n v ^ 2)
    (fun w hw => by
      rw [(hd w hw).deriv]
      rw [interior_Icc] at hw
      have hw0 := hu.trans hw.1.le
      have hm := peak_mono_beta L n hw0 (hu.trans huv) hw.2.le
      calc _ ≤ peak L n w * mass L n x w := mass_rate_bound L n x hw0
           _ ≤ peak L n v * peak L n v := mul_le_mul hm ((mass_le_peak L n x w).trans hm)
             (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (zero_le_one.trans (peak_one L n v))
           _ = _ := (sq _).symm)
    u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
  linarith only [h, hx, mass_le_peak L n x u]

-- The increment bound for the reciprocal has a quadratic remainder on each
-- subinterval. Subdivision removes that remainder on the whole interval.
private theorem peak_recip (L n : ℕ) :
    MonotoneOn (fun b => 1 / peak L n b + b) (Ici 0) := by
  intro s hs t ht hst
  have hb := sub_le_of_step_le (g := fun b => 1 / peak L n b) (A := 1)
    hst (sq_nonneg (peak L n t)) (fun u v hsu huv hvt => by
      have hu1 := peak_one L n u
      have hv1 := peak_one L n v
      have hu0 : 0 < peak L n u := by linarith
      have hv0 : 0 < peak L n v := by linarith
      have hdiff := peak_increment L n (le_trans hs hsu) huv
      have hm := peak_mono_beta L n (le_trans hs (hsu.trans huv)) ht hvt
      have hh : 0 ≤ v - u := sub_nonneg.mpr huv
      have hlip := hdiff.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hv0.le hm 2) hh)
      change 1 / peak L n u - 1 / peak L n v ≤ _
      rw [div_sub_div _ _ hu0.ne' hv0.ne', div_le_iff₀ (mul_pos hu0 hv0)]
      have haux : peak L n v ≤ peak L n u * (1 + peak L n t ^ 2 * (v - u)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (mul_nonneg (sq_nonneg (peak L n t)) hh)]
      have hmul := mul_le_mul_of_nonneg_right haux (mul_nonneg hv0.le hh)
      nlinarith only [hdiff, hmul])
  linarith

private theorem mass_ofReal (L n : ℕ) (x : box n) (b : ℝ) :
    ENNReal.ofReal (mass L n x b) = ∑ y : box n, law (profile L b) (event (box n) x y) := by
  rw [mass, ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_toReal (measure_ne_top _ _)

private theorem mass_integral (L n : ℕ) (x : box n) (b : ℝ) :
    ENNReal.ofReal (mass L n x b) =
    ∫⁻ ω, ((localCluster ω (box n) x.val).encard : ℝ≥0∞) ∂law (profile L b) := by
  rw [mass_ofReal, lintegral_encard_induce,
    tsum_eq_sum (s := box n) fun v hv => law_induce_conn_eq_zero_of_notMem (Or.inr hv),
    ← Finset.sum_coe_sort (box n) (fun v => law (profile L b) (localConn (box n) x.val v))]
  refine Finset.sum_congr rfl fun y _ => congrArg (law (profile L b)) ?_
  ext ω
  exact ⟨fun h => ⟨x.property, y.property, h⟩, fun ⟨_, _, h⟩ => h⟩

private theorem box_nested : Monotone (fun n => (box n : Set V)) := by
  intro m n hmn v hv
  exact (mem_box_iff n v).2 fun i => ((mem_box_iff m v).1 hv i).trans (by exact_mod_cast hmn)

private theorem peak_limit (L : ℕ) (b : ℝ) :
    Monotone (fun n => peak L n b) ∧
      Tendsto (fun n => ENNReal.ofReal (peak L n b)) atTop (𝓝 (susceptibility L b.toNNReal)) := by
  have hmono : Monotone (fun n => peak L n b) := by
    intro m n hmn
    apply ciSup_le
    intro x
    let y : box n := ⟨x.val, box_nested hmn x.property⟩
    refine le_trans ?_ (mass_le_peak L n y b)
    apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun _ _ => measureReal_nonneg))).mp
    change ENNReal.ofReal (mass L m x b) ≤ ENNReal.ofReal (mass L n y b)
    rw [mass_integral, mass_integral]
    exact lintegral_mono fun ω => ENat.toENNReal_le.mpr (Set.encard_le_encard
      (localCluster_mono_set ω (box_nested hmn) x.val))
  refine ⟨hmono, ?_⟩
  suffices h : (⨆ n, ENNReal.ofReal (peak L n b)) = susceptibility L b.toNNReal by
    rw [← h]
    exact tendsto_atTop_iSup (ENNReal.ofReal_mono.comp hmono)
  rw [Bridge.susceptibility_eq_chi]
  apply le_antisymm
  · apply iSup_le
    intro n
    obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x => mass L n x b)
    rw [peak, ← hx, mass_ofReal]
    exact (finiteChi_le_chi _ (box n) x).trans_eq
      (chi_eq_of_transitive _ (Bridge.boxKernel_transitive L) b.toNNReal x.val 0)
  · have cover (v : V) : ∃ n, v ∈ (box n : Set V) := by
      refine ⟨Finset.univ.sup (fun i => (v i).natAbs), (mem_box_iff _ v).2 fun i => ?_⟩
      have hi := Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)
      exact_mod_cast (Int.natCast_natAbs (v i)) ▸ (Int.ofNat_le.mpr hi)
    rw [chi_eq_iSup_lintegral_induce _ box_nested cover]
    refine iSup_mono fun n => ?_
    change (∫⁻ ω, ((localCluster ω (box n) (origin n).val).encard : ℝ≥0∞) ∂_) ≤ _
    rw [← mass_integral]
    exact ENNReal.ofReal_le_ofReal (mass_le_peak L n (origin n) b)

end Auxiliary38

open Auxiliary38

-- The derivative bound follows from the Russo and pivotal estimates in PercLib.
set_option linter.unusedVariables false in
/-- **Finite-volume first-derivative tree bound, at every intensity.** In the free box `Λ_n`, with
`τ_n(x,y) = P(x ↔ y in Λ_n)`, `χ_n(x) = ∑_(y ∈ Λ_n) τ_n(x,y)` and `f_n = max_(x ∈ Λ_n) χ_n(x)`:
each `τ_n(x,y)` is `C¹` in `β ≥ 0` with `∂_β τ_n(x,y) ≤ ∑_(u,v ∈ Λ_n) τ_n(x,u) J(v-u) τ_n(v,y)`;
hence `∂_β χ_n(x) ≤ f_n χ_n(x) ≤ f_n²`, `f_n ≥ 1`, `β ↦ 1/f_n(β) + β` is nondecreasing, and
`f_n(β)` increases in `n` to `χ(β) ∈ [1, ∞]`. -/
theorem finite_volume_tree_bound_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (L : ℕ) :
    let box : ℕ → Finset (Fin 6 → ℤ) := fun n =>
      Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    let τn : ℕ → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ := fun n x y b =>
      (percolationMeasure L b.toNNReal {ω | y ∈ cluster (cfg n ω) x}).toReal
    let χn : ℕ → (Fin 6 → ℤ) → ℝ → ℝ := fun n x b => ∑ y ∈ box n, τn n x y b
    let fn : ℕ → ℝ → ℝ := fun n b => ⨆ x : box n, χn n x b
    (∀ n, ∀ x ∈ box n, ∀ y ∈ box n, ∃ d : ℝ → ℝ, ContinuousOn d (Set.Ici 0) ∧
      ∀ b, 0 ≤ b → HasDerivWithinAt (τn n x y) (d b) (Set.Ici 0) b ∧
        d b ≤ ∑ u ∈ box n, ∑ v ∈ box n, τn n x u b * interaction L (v - u) * τn n v y b) ∧
    (∀ n, ∀ x ∈ box n, ∀ b, 0 ≤ b →
      derivWithin (χn n x) (Set.Ici 0) b ≤ fn n b * χn n x b ∧
        fn n b * χn n x b ≤ fn n b ^ 2) ∧
    (∀ n, ∀ b, 0 ≤ b → 1 ≤ fn n b) ∧
    (∀ n, MonotoneOn (fun b => 1 / fn n b + b) (Set.Ici 0)) ∧
    (∀ b, 0 ≤ b → Monotone (fun n => fn n b) ∧
      Tendsto (fun n => ENNReal.ofReal (fn n b)) atTop (𝓝 (susceptibility L b.toNNReal))) := by
  classical
  intro S mask T C F
  have hT (n : ℕ) (x y : box n) : T n x.val y.val = tau L n x y := by
    funext b
    exact tau_eq L n x y b
  have hC (n : ℕ) (x : box n) : C n x.val = mass L n x := by
    funext b
    change ∑ y ∈ box n, T n x.val y b = _
    rw [← Finset.sum_coe_sort (box n) (fun y => T n x.val y b)]
    exact Finset.sum_congr rfl fun y _ => congrFun (hT n x y) b
  have hF (n : ℕ) : F n = peak L n := by
    funext b
    exact iSup_congr fun x => congrFun (hC n x) b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx y hy
    let a : box n := ⟨x,hx⟩
    let c : box n := ⟨y,hy⟩
    refine ⟨rate L n a c, (rate_cont L n a c).continuousOn, fun b hb => ⟨?_, ?_⟩⟩
    · exact (hT n a c) ▸ tau_deriv L n a c b hb
    · change rate L n a c b ≤ ∑ u ∈ box n, ∑ v ∈ box n,
        T n x u b * interaction L (v - u) * T n v y b
      rw [← Finset.sum_coe_sort (box n) (fun u => ∑ v ∈ box n,
        T n x u b * interaction L (v - u) * T n v y b)]
      refine (rate_bound L n a c b hb).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
      rw [← Finset.sum_coe_sort (box n) (fun v => T n x u.val b *
        interaction L (v - u.val) * T n v y b)]
      exact Finset.sum_congr rfl fun v _ => by rw [← hT n a u, ← hT n v c]
  · intro n x hx b hb
    let a : box n := ⟨x,hx⟩
    change derivWithin (C n a.val) (Ici 0) b ≤ F n b * C n a.val b ∧ _
    rw [show x = a.val from rfl, hC n a, hF n,
      (mass_deriv L n a hb).derivWithin (uniqueDiffOn_Ici 0 b hb)]
    exact ⟨mass_rate_bound L n a hb, (mul_le_mul_of_nonneg_left (mass_le_peak L n a b)
      (zero_le_one.trans (peak_one L n b))).trans_eq (sq _).symm⟩
  · intro n b _
    rw [hF]
    exact peak_one L n b
  · intro n
    rw [hF]
    exact peak_recip L n
  · intro b _
    simpa only [hF] using peak_limit L b

end Z6
