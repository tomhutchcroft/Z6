module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux8
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux6
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux8
import Z6.Foundations.TwoPoint
import Z6.Bridge.Law
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import all Z6.Proofs.LabelledRhsContinuityAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux7
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux7
public import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.LabelledRhsContinuity

/-!
# The domain-loss and internal-opening limits (D) and (I)

Both domain-loss integrands are sums over finite sets `C` of the merger rate `W(U, C)` times a
contact difference, restricted to the clusters off `U` of the window, resp. of the lattice
configuration. A set with `W(U, C) ≠ 0` meets the `L`-neighbourhood of `U`; off the exit of the
clusters of these sites the two restrictions agree and `C` stays in a fixed ball, where the
contact sums converge. On the exit both integrands are at most `2 K |U|`. This gives the
hypothesis `hD` of `box_limits_of_terms`.

The internal-opening functional is the opening jump of the bounded clock test, of size at most `2
B |F|` (the opening rates inside `F` sum to at most `|F|`), times a contact sum. The jump only
sees bonds inside the root cluster, so the window does not change it. This gives the hypothesis
`hI`.
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

open Classical in
theorem dBoxSum_eq_tsum (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (b c : Site)
    (η : Bond → Bool) :
    dBoxSum L β f D U b c η = ∑' C : Finset Site,
      if C ⊆ D ∧ (C : Set Site) ∈ clustersOff U η then
        ((mergeRate L (U : Set Site) (C : Set Site)).toReal : ℂ) *
          (boxContact L β D U f b c - boxContact L β D (U ∪ C) f b c) else 0 := by
  unfold dBoxSum
  rw [Finset.sum_filter, tsum_eq_sum (s := D.powerset) fun C hC => by
    rw [Finset.mem_powerset] at hC
    simp [hC]]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.mem_powerset] at hC
  simp [hC]

open Classical in
theorem dLatSum_eq_tsum (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (U : Finset Site) (b c : Site)
    (η : Bond → Bool) :
    dLatSum L β f U b c η = ∑' C : Finset Site,
      if (C : Set Site) ∈ clustersOff U η then
        ((mergeRate L (U : Set Site) (C : Set Site)).toReal : ℂ) *
          (latContact L β U f b c - latContact L β (U ∪ C) f b c) else 0 := by
  unfold dLatSum
  let H := fun B : Set Site => ((mergeRate L (U : Set Site) B).toReal : ℂ) *
    finLift (fun A => latContact L β U f b c - latContact L β (U ∪ A) f b c) B
  let S := clustersOff U η
  refine (tsum_subtype S H).trans ?_
  have eq : S.indicator H = {B : Set Site | B.Finite}.indicator (S.indicator H) := by
    funext B
    by_cases h : B.Finite <;> simp [h, Set.indicator_apply, H, finLift]
  rw [eq, ← tsum_subtype]
  refine (Auxiliary45.finsetFiniteEquiv.tsum_eq (fun B => S.indicator H B.val)).symm.trans ?_
  refine tsum_congr fun B => ?_
  change S.indicator H (B : Set Site) = _
  simp [Set.indicator_apply, S, H, finLift_coe]

theorem exists_mem_of_mergeRate_ne_zero {L : ℕ} {U C : Finset Site}
    (h : mergeRate L (U : Set Site) (C : Set Site) ≠ 0) :
    ∃ u ∈ U, ∃ z ∈ C, z ∈ supBall u L := by
  by_contra hc
  push Not at hc
  apply h
  simp only [mergeRate, tsum_eq_zero_iff]
  intro u z
  rw [interaction_eq_zero_of_notMem_supBall L (hc u u.2 z z.2), ENNReal.ofReal_zero]

theorem mul_div_succ_le {X x : ℝ} (hX : 0 ≤ X) (hx : 0 ≤ x) : X * (x / (X + 1)) ≤ x := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Domain-loss contact families converge**, uniformly on `[0, β₂]`, over the deleted sets and
contacts inside a fixed ball. -/
theorem dC_tendsto_ball {L : ℕ} {β₂ : ℝ≥0} {f : Site → ℂ}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hf : ∀ d, ‖f d‖ ≤ 1)
    (B : Finset Site) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂,
      ‖dBoxC L β f D U b c - dLatC L β f U b c‖ ≤ ε := by
  classical
  set K₀ := (labelBound L β₂).toReal
  have hK₀ : 0 ≤ K₀ := ENNReal.toReal_nonneg
  set W := B.biUnion fun b => supBall b L
  set N : ℝ := (B.card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set a : ℝ := 4 * K₀ * N
  have ha : 0 ≤ a := by positivity
  set M₁ := ε / (2 * (N + 1))
  have hM₁ : 0 < M₁ := by positivity
  set δ := ε / (2 * (a + 1)) / (W.card + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨R, hR⟩ := uniform_exit_prob hβ₂ (ENNReal.ofReal_pos.mpr hδ)
  set WR := W.biUnion fun z => supBall z R
  filter_upwards [eventually_ge_atTop WR, contact_tendsto_ball hβ₂ hf (B ∪ WR) (half_pos hM₁)]
    with D hD hcon U hU b hb c hc β hβ
  have hD' : ∀ z ∈ W, supBall z R ⊆ D := fun z hz =>
    (Finset.subset_biUnion_of_mem (fun z => supBall z R) hz).trans hD
  have hUN : (U.card : ℝ) ≤ N := by
    simp only [N]
    exact_mod_cast Finset.card_le_card hU
  have hBad : (percolationMeasure L β).real (srcBad W R) ≤ W.card * δ := by
    have h1 : percolationMeasure L β (srcBad W R) ≤ ENNReal.ofReal (W.card * δ) := by
      have : srcBad W R = ⋃ z ∈ W, exitSet z R := by
        ext ω
        simp [srcBad]
      rw [this]
      refine (measure_biUnion_finset_le W _).trans ?_
      calc _ ≤ ∑ z ∈ W, ENNReal.ofReal δ := Finset.sum_le_sum fun z _ => hR R le_rfl β hβ z
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have hxb (C : Finset Site) :
      ‖boxContact L β D U f b c - boxContact L β D (U ∪ C) f b c‖ ≤ 2 * K₀ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_boxContact_le hβ₂ hβ D U hf b c
    have := norm_boxContact_le hβ₂ hβ D (U ∪ C) hf b c
    linarith
  have hxl (C : Finset Site) :
      ‖latContact L β U f b c - latContact L β (U ∪ C) f b c‖ ≤ 2 * K₀ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_latContact_le hβ₂ hβ U hf b c
    have := norm_latContact_le hβ₂ hβ (U ∪ C) hf b c
    linarith
  have hpt (ω : Bond → Bool) :
      ‖dBoxSum L β f D U b c (Auxiliary818.window D ω) - dLatSum L β f U b c ω‖ ≤
        M₁ * N + (srcBad W R).indicator (fun _ => a) ω := by
    by_cases hω : ω ∈ srcBad W R
    · rw [Set.indicator_of_mem hω]
      have h1 := norm_dBoxSum_le hβ₂ hβ hf D U b c (Auxiliary818.window D ω)
      have h2 := norm_dLatSum_le hβ₂ hβ hf U b c ω
      have h3 : 0 ≤ M₁ * N := by positivity
      have h4 : 2 * K₀ * U.card + 2 * K₀ * U.card ≤ a := by
        have := mul_le_mul_of_nonneg_left hUN (by positivity : (0 : ℝ) ≤ 4 * K₀)
        simp only [a]
        linarith
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ 2 * K₀ * U.card + 2 * K₀ * U.card := add_le_add h1 h2
        _ ≤ _ := by linarith
    · rw [Set.indicator_of_notMem hω, add_zero, dBoxSum_eq_tsum, dLatSum_eq_tsum]
      have hzW {C : Finset Site} (hm : mergeRate L (U : Set Site) (C : Set Site) ≠ 0) :
          ∃ z ∈ C, z ∈ W ∧ ω ∉ exitSet z R := by
        obtain ⟨u, hu, z, hzC, hzb⟩ := exists_mem_of_mergeRate_ne_zero hm
        have hz : z ∈ W := Finset.mem_biUnion.mpr ⟨u, hU hu, hzb⟩
        exact ⟨z, hzC, hz, fun h => hω ⟨z, hz, h⟩⟩
      refine le_trans (norm_tsum_ite_sub_le L U (Auxiliary818.window D ω) ω _ _
        (fun C (h : C ⊆ D ∧ (C : Set Site) ∈ clustersOff U (Auxiliary818.window D ω)) => h.2)
        (fun C (h : (C : Set Site) ∈ clustersOff U ω) => h) (fun C hm => by
          obtain ⟨z, hzC, hz, he⟩ := hzW hm
          exact window_clustersOff_iff hzC (hD' z hz) he) _ _ hM₁.le hxb hxl
        (fun C hC hm => by
          obtain ⟨z, hzC, hz, he⟩ := hzW hm
          have hCz : (C : Set Site) ⊆ supBall z R := by
            rw [← (Auxiliary93.mem_shape_event hzC).mp hC]
            exact (Auxiliary47.clusterOff_subset_cluster U ω z).trans (cluster_subset_supBall he)
          have hCW : C ⊆ B ∪ WR := fun y hy => Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨z, hz, by exact_mod_cast hCz hy⟩)
          have hUB : U ⊆ B ∪ WR := hU.trans Finset.subset_union_left
          have e1 := hcon U hUB b (Finset.mem_union_left _ hb) c (Finset.mem_union_left _ hc) β hβ
          have e2 := hcon (U ∪ C) (Finset.union_subset hUB hCW) b (Finset.mem_union_left _ hb) c
            (Finset.mem_union_left _ hc) β hβ
          have heq : boxContact L β D U f b c - boxContact L β D (U ∪ C) f b c -
              (latContact L β U f b c - latContact L β (U ∪ C) f b c) =
              (boxContact L β D U f b c - latContact L β U f b c) -
                (boxContact L β D (U ∪ C) f b c - latContact L β (U ∪ C) f b c) := by ring
          rw [heq]
          refine (norm_sub_le _ _).trans ?_
          linarith)) ?_
      exact mul_le_mul_of_nonneg_left hUN hM₁.le
  have hint1 := integrable_dBoxSum hβ₂ hβ hf D U b c
  have hint2 := integrable_dLatSum hβ₂ hβ hf U b c
  have hg : Integrable (fun ω => M₁ * N + (srcBad W R).indicator (fun _ => a) ω)
      (percolationMeasure L β) :=
    (integrable_const _).add ((integrable_const _).indicator (measurableSet_srcBad W R))
  unfold dBoxC dLatC
  rw [← integral_sub hint1 hint2]
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ hpt)).trans ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator (measurableSet_srcBad W R)),
    integral_const, integral_indicator_const _ (measurableSet_srcBad W R)]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have e1 : M₁ * N ≤ ε / 2 := by
    rw [mul_comm]
    exact mul_div_two_mul_succ_le hN hε
  have e2 : (percolationMeasure L β).real (srcBad W R) * a ≤ ε / 2 := by
    have h1 : (W.card : ℝ) * δ ≤ ε / (2 * (a + 1)) :=
      mul_div_succ_le (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ ε / (2 * (a + 1)) * a :=
          mul_le_mul_of_nonneg_right (hBad.trans h1) ha
      _ = a * (ε / (2 * (a + 1))) := mul_comm _ _
      _ ≤ ε / 2 := mul_div_two_mul_succ_le ha hε
  linarith

/-- **The limit (D)** on an open window `Ioo c e` inside `[0, β₂]`, `β₂ < β_c`, in the shape of the
hypothesis `hD` of `box_limits_of_terms`. -/
theorem box_limit_D {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
    {c e : ℝ} (hce : ∀ t ∈ Set.Ioo c e, t.toNNReal ≤ β₂) :
    TendstoUniformlyOn (fun n (t : ℝ) =>
        boxDomainLoss L φ n (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) t.toNNReal)
      (fun t => labelledDomainLoss L t.toNNReal
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) φ) atTop (Set.Ioo c e) := by
  obtain ⟨B, hB⟩ := hφ
  have hB' : ∀ N, ‖φ N‖ ≤ B := fun N => hB ⟨N, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  set θ := F19.rescaledTorusFrequency 1 k
  have hf : ∀ d, ‖(fun d => mFourier d θ) d‖ ≤ 1 := fun d => norm_phase_le θ d
  have hK : 0 ≤ 2 * (labelBound L β₂).toReal := by positivity
  have h := pf_average_tendsto (fun β D => gPair (dBoxC L β (fun d => mFourier d θ) D) φ)
    (fun β => gPair (dLatC L β (fun d => mFourier d θ)) φ) hβ₂ (mul_nonneg hB0 hK)
    (fun β hβ D η F _ => norm_gPair_le_lin hB' hK
      (fun U b c => norm_dBoxC_le hβ₂ hβ hf D U b c) η F)
    (fun β hβ η F _ => norm_gPair_le_lin hB' hK
      (fun U b c => norm_dLatC_le hβ₂ hβ hf U b c) η F)
    (fun B' ε hε => gPair_loc hB' _ _ (fun B'' ε' hε' => dC_tendsto_ball hβ₂ hf B'' ε' hε')
      B' ε hε)
    (fun β D r η F => gPair_shift _ _ φ r (fun U b c => dBoxC_shift L β _ D U r b c) η F)
  have h2 := (h.comp Real.toNNReal).mono fun t ht => hce t ht
  refine (h2.congr (Eventually.of_forall fun n t _ => ?_)).congr_right fun t _ => ?_
  · exact (boxDomainLoss_eq L φ n _ t.toNNReal).symm
  · exact (labelledDomainLoss_eq L t.toNNReal _ φ).symm

/-! ### The internal-opening term -/

theorem bondRate_nonneg' (L : ℕ) (e : Bond) : 0 ≤ bondRate L e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [bondRate, Sym2.lift_mk]
    exact Bridge.interaction_nonneg L _

/-- The opening rates of the bonds inside `F` sum to at most `|F|`. -/
theorem sum_bondRate_le (L : ℕ) (F : Finset Site) :
    ∑ e ∈ TreeWitnesses.toBonds F.sym2, bondRate L e ≤ F.card := by
  classical
  let g : Sym2 Site → ℝ := fun s => if h : s.IsDiag then 0 else bondRate L ⟨s, h⟩
  have hg0 (s : Sym2 Site) : 0 ≤ g s := by
    simp only [g]
    split_ifs
    · exact le_rfl
    · exact bondRate_nonneg' L _
  have hgxy (x y : Site) : g s(x, y) ≤ interaction L (y - x) := by
    simp only [g]
    split_ifs with h
    · exact Bridge.interaction_nonneg L _
    · simp [bondRate]
  calc ∑ e ∈ TreeWitnesses.toBonds F.sym2, bondRate L e
      = ∑ e ∈ TreeWitnesses.toBonds F.sym2, g e.1 :=
        Finset.sum_congr rfl fun e _ => by simp only [g, dite_eq_right e.2]
    _ = ∑ s ∈ (TreeWitnesses.toBonds F.sym2).image Subtype.val, g s :=
        (Finset.sum_image fun a _ b _ h => Subtype.ext h).symm
    _ ≤ ∑ s ∈ F.sym2, g s := Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
          exact TreeWitnesses.mem_toBonds.mp he) fun s _ _ => hg0 s
    _ ≤ ∑ p ∈ F ×ˢ F, g s(p.1, p.2) := by
        rw [Finset.sym2_eq_image]
        exact Finset.sum_image_le_of_nonneg fun s _ => hg0 s
    _ ≤ ∑ x ∈ F, ∑ y ∈ F, interaction L (y - x) := by
        rw [Finset.sum_product]
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hgxy x y
    _ ≤ ∑ _x ∈ F, (1 : ℝ) := Finset.sum_le_sum fun x _ => sum_interaction_le_one L F x
    _ = F.card := by simp

open Classical in
/-- The box opening jump of the clock test. -/
noncomputable def jumpBox (L : ℕ) (φ : ℕ → ℂ) (η : Bond → Bool) (F : Finset Site)
    (a c : Site) : ℂ :=
  ∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => η e = false),
    (bondRate L e : ℂ) * (φ (pivotalDist (Function.update η e true) a c) - φ (pivotalDist η a c))

theorem jumpBox_eq_tsum (L : ℕ) (φ : ℕ → ℂ) (η : Bond → Bool) (F : Finset Site) (a c : Site) :
    jumpBox L φ η F a c = ∑' e : {e : Bond // η e = false ∧ ∀ x ∈ e.1, x ∈ F},
      (bondRate L e : ℂ) *
        (φ (pivotalDist (Function.update η e true) a c) - φ (pivotalDist η a c)) := by
  rw [Auxiliary884.jump_eq]
  unfold jumpBox Auxiliary884.jumpSum
  rw [Finset.sum_filter]

theorem norm_jumpBox_le {L : ℕ} {φ : ℕ → ℂ} {B : ℝ} (hφ : ∀ N, ‖φ N‖ ≤ B) (η : Bond → Bool)
    (F : Finset Site) (a c : Site) : ‖jumpBox L φ η F a c‖ ≤ 2 * B * F.card := by
  classical
  unfold jumpBox
  calc _ ≤ ∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => η e = false),
        bondRate L e * (2 * B) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bondRate_nonneg' L e)]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (bondRate_nonneg' L e)
        linarith [hφ (pivotalDist (Function.update η e true) a c), hφ (pivotalDist η a c)]
    _ ≤ ∑ e ∈ TreeWitnesses.toBonds F.sym2, bondRate L e * (2 * B) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
          mul_nonneg (bondRate_nonneg' L e) (by linarith [(norm_nonneg _).trans (hφ 0)])
    _ = (∑ e ∈ TreeWitnesses.toBonds F.sym2, bondRate L e) * (2 * B) := by rw [Finset.sum_mul]
    _ ≤ F.card * (2 * B) := mul_le_mul_of_nonneg_right (sum_bondRate_le L F)
        (by linarith [(norm_nonneg _).trans (hφ 0)])
    _ = 2 * B * F.card := by ring

theorem jumpBox_shift (L : ℕ) (φ : ℕ → ℂ) (r : Site) (η : Bond → Bool) (F : Finset Site)
    (a c : Site) :
    jumpBox L φ (shiftConfig r η) (F.image (· + r)) (a + r) (c + r) = jumpBox L φ η F a c := by
  classical
  rw [jumpBox_eq_tsum, jumpBox_eq_tsum]
  have hiff (e : Bond) : (η e = false ∧ ∀ x ∈ e.1, x ∈ F) ↔
      (shiftConfig r η (bondTranslate r e) = false ∧
        ∀ x ∈ (bondTranslate r e).1, x ∈ F.image (· + r)) := by
    rw [shiftConfig_apply_bondTranslate]
    refine and_congr_right fun _ => ?_
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y => simp only [bondTranslate_mk, Sym2.forall_mem_pair, mem_image_add_iff]
  rw [← ((bondTranslate r).subtypeEquiv hiff).tsum_eq]
  refine tsum_congr fun e => ?_
  have hup : Function.update (shiftConfig r η) (bondTranslate r e.1) true =
      shiftConfig r (Function.update η e.1 true) := by
    funext e'
    obtain ⟨a', rfl⟩ := (bondTranslate r).surjective e'
    by_cases h : a' = e.1 <;> simp [h, shiftConfig_apply_bondTranslate]
  simp only [Equiv.subtypeEquiv_apply, hup, pivotal_shift', Auxiliary631.bondRate_bondTranslate]

/-- The box internal-opening pair functional. -/
noncomputable def iBox (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (φ : ℕ → ℂ) (D : Finset Site)
    (η : Bond → Bool) (F : Finset Site) : ℂ :=
  ∑ a ∈ F, ∑ c ∈ F, jumpBox L φ η F a c * boxContact L β D F f a c

/-- The lattice internal-opening pair functional. -/
noncomputable def iLat (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (φ : ℕ → ℂ) (η : Bond → Bool)
    (F : Finset Site) : ℂ :=
  ∑ a ∈ F, ∑ c ∈ F,
    (∑' e : {e : Bond // η e = false ∧ ∀ x ∈ e.1, x ∈ F},
      (bondRate L e : ℂ) *
        (φ (pivotalDist (Function.update η e true) a c) - φ (pivotalDist η a c))) *
      latContact L β F f a c

theorem boxInternal_eq (L : ℕ) (φ : ℕ → ℂ) (n : ℕ) (f : Site → ℂ) (β : ℝ≥0) :
    boxInternal L φ n f β = ((boxSet n).card : ℂ)⁻¹ * ∑ r ∈ boxSet n,
      ∫ ω, rootFunAt r (iBox L β f φ (boxSet n)) (Auxiliary818.window (boxSet n) ω)
        ∂percolationMeasure L β := by
  rfl

theorem labelledInternalOpening_eq (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (φ : ℕ → ℂ) :
    labelledInternalOpening L β f φ =
      ∫ ω, rootFun (iLat L β f φ) ω ∂percolationMeasure L β := by
  rfl

section iterm

variable {L : ℕ} {β₂ : ℝ≥0} {f : Site → ℂ} {φ : ℕ → ℂ} {B : ℝ}

theorem norm_iBox_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (hφ : ∀ N, ‖φ N‖ ≤ B) (D : Finset Site) (η : Bond → Bool)
    (F : Finset Site) :
    ‖iBox L β f φ D η F‖ ≤
      (2 * B * (labelBound L β₂).toReal) * (F.card ^ 2 + F.card) * F.card := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hφ 0)
  have hK₀ : 0 ≤ (labelBound L β₂).toReal := ENNReal.toReal_nonneg
  unfold iBox
  have h := norm_sum_sum_le F (fun a c => jumpBox L φ η F a c * boxContact L β D F f a c)
    (C := 2 * B * F.card * (labelBound L β₂).toReal) fun a _ c _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_jumpBox_le hφ η F a c) (norm_boxContact_le hβ₂ hβ D F hf a c)
        (norm_nonneg _) (by positivity)
  refine h.trans ?_
  have hn : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have : 2 * B * F.card * (labelBound L β₂).toReal * F.card ^ 2 =
      (2 * B * (labelBound L β₂).toReal) * F.card ^ 2 * F.card := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hn

theorem iLat_eq (β : ℝ≥0) (η : Bond → Bool) (F : Finset Site) :
    iLat L β f φ η F = ∑ a ∈ F, ∑ c ∈ F, jumpBox L φ η F a c * latContact L β F f a c := by
  unfold iLat
  simp only [jumpBox_eq_tsum]

theorem norm_iLat_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (hφ : ∀ N, ‖φ N‖ ≤ B) (η : Bond → Bool) (F : Finset Site) :
    ‖iLat L β f φ η F‖ ≤
      (2 * B * (labelBound L β₂).toReal) * (F.card ^ 2 + F.card) * F.card := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hφ 0)
  have hK₀ : 0 ≤ (labelBound L β₂).toReal := ENNReal.toReal_nonneg
  rw [iLat_eq]
  have h := norm_sum_sum_le F (fun a c => jumpBox L φ η F a c * latContact L β F f a c)
    (C := 2 * B * F.card * (labelBound L β₂).toReal) fun a _ c _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_jumpBox_le hφ η F a c) (norm_latContact_le hβ₂ hβ F hf a c)
        (norm_nonneg _) (by positivity)
  refine h.trans ?_
  have hn : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have : 2 * B * F.card * (labelBound L β₂).toReal * F.card ^ 2 =
      (2 * B * (labelBound L β₂).toReal) * F.card ^ 2 * F.card := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hn

theorem iBox_loc (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hf : ∀ d, ‖f d‖ ≤ 1)
    (hφ : ∀ N, ‖φ N‖ ≤ B) (B' : Finset Site) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) → F ⊆ B' → F ⊆ D →
        ‖iBox L β f φ D (Auxiliary818.window D η) F - iLat L β f φ η F‖ ≤
          ε * (F.card ^ 2 + F.card) * F.card := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hφ 0)
  have hδ : 0 < ε / (2 * B + 1) := by positivity
  filter_upwards [contact_tendsto_ball hβ₂ hf B' hδ] with D hD β hβ η F hK hFB hFD
  have hagree (a : Site) (ha : a ∈ F) (c : Site) :
      jumpBox L φ (Auxiliary818.window D η) F a c = jumpBox L φ η F a c := by
    rw [jumpBox_eq_tsum, jumpBox_eq_tsum, Auxiliary884.jump_eq, Auxiliary884.jump_eq]
    refine Auxiliary884.jump_agree (Auxiliary818.window_le D η) le_rfl ?_ hK ha L φ c
    intro x hx y hy _
    have hx' : x ∈ D := hFD (by rw [← Finset.mem_coe, ← hK]; exact hx)
    have hy' : y ∈ D := hFD (by rw [← Finset.mem_coe, ← hK]; exact hy)
    simp [Auxiliary818.window, hx', hy']
  have heq : iBox L β f φ D (Auxiliary818.window D η) F - iLat L β f φ η F =
      ∑ a ∈ F, ∑ c ∈ F, jumpBox L φ η F a c *
        (boxContact L β D F f a c - latContact L β F f a c) := by
    rw [iLat_eq]
    unfold iBox
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c _ => ?_
    rw [hagree a ha c, mul_sub]
  rw [heq]
  have hn : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have h := norm_sum_sum_le F (fun a c => jumpBox L φ η F a c *
      (boxContact L β D F f a c - latContact L β F f a c))
    (C := 2 * B * F.card * (ε / (2 * B + 1))) fun a ha c hc => by
      rw [norm_mul]
      exact mul_le_mul (norm_jumpBox_le hφ η F a c) (hD F hFB a (hFB ha) c (hFB hc) β hβ)
        (norm_nonneg _) (by positivity)
  refine h.trans ?_
  have h1 : 2 * B * (ε / (2 * B + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc 2 * B * F.card * (ε / (2 * B + 1)) * F.card ^ 2 =
        (2 * B * (ε / (2 * B + 1))) * (F.card ^ 2 * F.card) := by ring
    _ ≤ ε * (F.card ^ 2 * F.card) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ε * (F.card ^ 2 + F.card) * F.card := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hn) hε.le

end iterm

theorem iBox_shift (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (φ : ℕ → ℂ) (D : Finset Site) (r : Site)
    (η : Bond → Bool) (F : Finset Site) :
    iBox L β f φ (D.image (· + r)) (shiftConfig r η) (F.image (· + r)) = iBox L β f φ D η F := by
  unfold iBox
  rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [jumpBox_shift, boxContact_shift]

/-- **The limit (I)** on an open window `Ioo c e` inside `[0, β₂]`, `β₂ < β_c`, in the shape of the
hypothesis `hI` of `box_limits_of_terms`. -/
theorem box_limit_I {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖))
    {c e : ℝ} (hce : ∀ t ∈ Set.Ioo c e, t.toNNReal ≤ β₂) :
    TendstoUniformlyOn (fun n (t : ℝ) =>
        boxInternal L φ n (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) t.toNNReal)
      (fun t => labelledInternalOpening L t.toNNReal
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) φ) atTop (Set.Ioo c e) := by
  obtain ⟨B, hB⟩ := hφ
  have hB' : ∀ N, ‖φ N‖ ≤ B := fun N => hB ⟨N, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  set θ := F19.rescaledTorusFrequency 1 k
  have hf : ∀ d, ‖(fun d => mFourier d θ) d‖ ≤ 1 := fun d => norm_phase_le θ d
  have hK : 0 ≤ 2 * B * (labelBound L β₂).toReal := by positivity
  have h := pf_average_tendsto (fun β D => iBox L β (fun d => mFourier d θ) φ D)
    (fun β => iLat L β (fun d => mFourier d θ) φ) hβ₂ hK
    (fun β hβ D η F _ => norm_iBox_le hβ₂ hβ hf hB' D η F)
    (fun β hβ η F _ => norm_iLat_le hβ₂ hβ hf hB' η F)
    (fun B' ε hε => iBox_loc hβ₂ hf hB' B' ε hε)
    (fun β D r η F => iBox_shift L β _ φ D r η F)
  have h2 := (h.comp Real.toNNReal).mono fun t ht => hce t ht
  refine (h2.congr (Eventually.of_forall fun n t _ => ?_)).congr_right fun t _ => ?_
  · exact (boxInternal_eq L φ n _ t.toNNReal).symm
  · exact (labelledInternalOpening_eq L t.toNNReal _ φ).symm

/-! ### The attachment term (X): site sums and the pointwise comparison -/

theorem ofReal_finLift (h : Finset Site → ℝ) (K : Set Site) :
    ((finLift h K : ℝ) : ℂ) = finLift (fun C => (h C : ℂ)) K := by
  by_cases hK : K.Finite
  · obtain ⟨F, rfl⟩ := hK.exists_finset_coe
    simp [finLift_coe]
  · simp [finLift, hK]

/-- The real site sum of a cluster weight `g` at the root cluster of `x` off `U`. -/
noncomputable def siteSum (L : ℕ) (U : Finset Site) (x : Site)
    (g : Finset Site → Finset Site → ℝ) (ω : Bond → Bool) : ℝ :=
  finLift (fun A => ∑ c ∈ nbr L U A, attachWeight L A c * finLift (g A) (clusterOff U ω c))
    (clusterOff U ω x)

theorem siteSum_eq (L : ℕ) (U : Finset Site) (x : {v : Site // v ∉ U})
    (g : Finset Site → Finset Site → ℝ) (ω : Bond → Bool) :
    (siteSum L U x g ω : ℂ) = finLift (fun A =>
      ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ ↑A},
        ((mergeRate L A B).toReal : ℂ) * finLift (fun C => (g A C : ℂ)) B)
      (clusterOff U ω x) := by
  classical
  rw [siteSum, ofReal_finLift]
  by_cases hK : (clusterOff U ω x).Finite
  · obtain ⟨F, hF⟩ := hK.exists_finset_coe
    rw [← hF, finLift_coe, finLift_coe, lat_tsum_eq]
    refine Eq.trans ?_ ((site_form L U F ω (mem_clustersOff_self x.2 hF.symm) (fun _ => True)
      (fun C => (g F C : ℂ))).symm.trans (tsum_congr fun C => by congr))
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ofReal_finLift]
  · simp [finLift, hK]

theorem siteSum_integral {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (x : {v : Site // v ∉ U})
    (g : Finset Site → Finset Site → ℝ) {C : ℝ} (hC : 0 ≤ C) (hg0 : ∀ A B, 0 ≤ g A B)
    (hg : ∀ A B, g A B ≤ C * B.card) :
    Integrable (siteSum L U x g) (percolationMeasure L b) ∧
      ((∫ ω, siteSum L U x g ω ∂percolationMeasure L b : ℝ) : ℂ) =
        ∫ ω, finLift (fun A => Auxiliary545.T L b (U ∪ A) A (fun B => (g A B : ℂ)))
          (clusterOff U ω x) ∂percolationMeasure L b := by
  have hH : ∀ A B, ‖(g A B : ℂ)‖ ≤ C * Auxiliary545.sz B ^ 1 := fun A B => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hg0 A B), pow_one]
    exact hg A B
  obtain ⟨hi, he⟩ := append_int hL hb U x (fun A B => (g A B : ℂ)) hC hH
  have hfun : (fun ω => (siteSum L U x g ω : ℂ)) = fun ω => finLift (fun A =>
      ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ ↑A},
        ((mergeRate L A B).toReal : ℂ) * finLift (fun C => (g A C : ℂ)) B)
      (clusterOff U ω x) := funext fun ω => siteSum_eq L U x g ω
  have hi' : Integrable (fun ω => (siteSum L U x g ω : ℂ)) (percolationMeasure L b) :=
    hfun ▸ hi
  refine ⟨by simpa using hi'.re, ?_⟩
  rw [← integral_complex_ofReal, hfun, he]

theorem clusterOff_window_eq' (S U : Finset Site) (ω : Bond → Bool) (x : Site)
    (hS : clusterOff U ω x ⊆ (S : Set Site)) :
    clusterOff U (Auxiliary818.window S ω) x = clusterOff U ω x := by
  by_cases hx : x ∈ U
  · simp [clusterOff_of_mem hx]
  · rw [clusterOff_of_notMem hx] at hS
    rw [clusterOff_of_notMem hx, clusterOff_of_notMem hx, ← window_closeAt_comm]
    exact Auxiliary818.cluster_window_eq S _ x hS

theorem supBall_mono {x : Site} {R R' : ℕ} (h : R ≤ R') : supBall x R ⊆ supBall x R' :=
  fun _ hy => mem_supBall.mpr fun i => (mem_supBall.mp hy i).trans (by exact_mod_cast h)

theorem norm_hB_le {L : ℕ} {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (D U V : Finset Site) (y : Site)
    (C : Finset Site) [Decidable (C ⊆ D)] :
    ‖if C ⊆ D then ∑ w ∈ C, (boxL L β f D U y w - boxL L β f D V y w) else 0‖ ≤
      2 * (susceptibility L β₂).toReal * C.card := by
  have hχ : 0 ≤ (susceptibility L β₂).toReal := ENNReal.toReal_nonneg
  split_ifs
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ w ∈ C, 2 * (susceptibility L β₂).toReal := Finset.sum_le_sum fun w _ => by
          have h1 := norm_boxL_le (f := f) hβ₂ hβ hf D U y w
          have h2 := norm_boxL_le (f := f) hβ₂ hβ hf D V y w
          exact (norm_sub_le _ _).trans (by linarith)
      _ = 2 * (susceptibility L β₂).toReal * C.card := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  · simp only [norm_zero]
    positivity

theorem norm_hL_le {L : ℕ} {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (U V : Finset Site) (y : Site)
    (C : Finset Site) :
    ‖∑ w ∈ C, (latL L β f U y w - latL L β f V y w)‖ ≤
      2 * (susceptibility L β₂).toReal * C.card := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ w ∈ C, 2 * (susceptibility L β₂).toReal := Finset.sum_le_sum fun w _ => by
        have h1 := norm_latL_le (f := f) hβ₂ hβ hf U y w
        have h2 := norm_latL_le (f := f) hβ₂ hβ hf V y w
        exact (norm_sub_le _ _).trans (by linarith)
    _ = 2 * (susceptibility L β₂).toReal * C.card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

open Classical in
/-- The cluster weight of the comparison: `|B| (2 ε₁ + 4 χ)`, without the `4 χ` when both
clusters stay in their balls. -/
noncomputable def gX (x : Site) (R R₂ : ℕ) (ε₁ χ : ℝ) (A B : Finset Site) : ℝ :=
  B.card * (2 * ε₁ + 4 * χ * (if A ⊆ supBall x R ∧ B ⊆ supBall x R₂ then 0 else 1))

open Classical in
/-- **Pointwise comparison** of the window and lattice attachment integrands. -/
theorem xI_pointwise {L : ℕ} {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (D U : Finset Site)
    (x y : {v : Site // v ∉ U}) {R R₂ : ℕ} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hRR : R ≤ R₂) (hD : supBall x R₂ ⊆ D)
    (hlab : ∀ A ⊆ supBall x R, ∀ w ∈ supBall x R₂,
      ‖boxL L β f D U y w - latL L β f U y w‖ ≤ ε₁ ∧
        ‖boxL L β f D (U ∪ A) y w - latL L β f (U ∪ A) y w‖ ≤ ε₁)
    (ω : Bond → Bool) (hfin : ∀ z, (cluster ω z).Finite) :
    ‖xBoxI L β f D U x y (Auxiliary818.window D ω) - labelledRootAttachment L β U ω x y f‖ ≤
      siteSum L U x (gX x R R₂ ε₁ (susceptibility L β₂).toReal) ω +
        2 * (susceptibility L β₂).toReal * finLift (fun A =>
          if A ⊆ supBall x R then 0 else (A.card : ℝ) ^ 2) (clusterOff U ω x) := by
  set χ := (susceptibility L β₂).toReal
  have hχ : 0 ≤ χ := ENNReal.toReal_nonneg
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  have hoff (z : Site) : (clusterOff U ω z).Finite :=
    (hfin z).subset (Auxiliary47.clusterOff_subset_cluster U ω z)
  obtain ⟨F, hF⟩ := (hoff x).exists_finset_coe
  rw [siteSum, ← hF, finLift_coe, finLift_coe]
  by_cases hFR : F ⊆ supBall x R
  · rw [ite_eq_left hFR, mul_zero, add_zero]
    have hFD : F ⊆ D := hFR.trans ((supBall_mono hRR).trans hD)
    have hwin : clusterOff U (Auxiliary818.window D ω) x = (F : Set Site) := by
      rw [clusterOff_window_eq' D U ω x (by rw [← hF]; exact_mod_cast hFD)]
      exact hF.symm
    rw [xBoxI_site L β f D U (y : Site) x.2 _ hwin, xLatI_site hβc hf U x y ω hF.symm,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (attachWeight_nonneg L F c)]
    refine mul_le_mul_of_nonneg_left ?_ (attachWeight_nonneg L F c)
    obtain ⟨G, hG⟩ := (hoff c).exists_finset_coe
    have hGw : ((clusterOff U (Auxiliary818.window D ω) c).encard : ℝ≥0∞).toReal ≤ G.card := by
      have h := Set.encard_le_encard (clusterOff_window_subset D U ω c)
      rw [← hG, Set.encard_coe_eq_coe_finsetCard] at h
      have h' : (clusterOff U (Auxiliary818.window D ω) c).encard ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
      calc _ ≤ ((G.card : ℕ∞) : ℝ≥0∞).toReal :=
            ENNReal.toReal_mono (by simp) (by exact_mod_cast h)
        _ = G.card := by simp
    rw [← hG, finLift_coe, finLift_coe]
    by_cases hGR : G ⊆ supBall x R₂
    · have hwc : clusterOff U (Auxiliary818.window D ω) c = (G : Set Site) := by
        rw [clusterOff_window_eq' D U ω c (by rw [← hG]; exact_mod_cast hGR.trans hD)]
        exact hG.symm
      rw [hwc, finLift_coe, ite_eq_left (hGR.trans hD), gX, ite_eq_left ⟨hFR, hGR⟩, mul_zero, add_zero,
        ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ w ∈ G, 2 * ε₁ := Finset.sum_le_sum fun w hw => by
            obtain ⟨h1, h2⟩ := hlab F hFR w (hGR hw)
            have e : boxL L β f D U y w - boxL L β f D (U ∪ F) y w -
                (latL L β f U y w - latL L β f (U ∪ F) y w) =
                (boxL L β f D U y w - latL L β f U y w) -
                  (boxL L β f D (U ∪ F) y w - latL L β f (U ∪ F) y w) := by ring
            rw [e]
            exact (norm_sub_le _ _).trans (by linarith)
        _ = G.card * (2 * ε₁) := by rw [Finset.sum_const, nsmul_eq_mul]
    · rw [gX, ite_eq_right fun h => hGR h.2, mul_one]
      have hb := norm_finLift_le (h := fun C => if C ⊆ D then
        ∑ w ∈ C, (boxL L β f D U y w - boxL L β f D (U ∪ F) y w) else 0) (a := 2 * χ)
        (by positivity) (fun C => norm_hB_le hβ₂ hβ hf D U (U ∪ F) y C)
        (clusterOff U (Auxiliary818.window D ω) c)
      have hl := norm_hL_le hβ₂ hβ hf U (U ∪ F) (y : Site) G (f := f)
      have hG0 : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
      refine (norm_sub_le _ _).trans ?_
      have : 2 * χ * ((clusterOff U (Auxiliary818.window D ω) c).encard : ℝ≥0∞).toReal ≤
          2 * χ * G.card := mul_le_mul_of_nonneg_left hGw (by positivity)
      nlinarith
  · rw [ite_eq_right hFR]
    have h1 := norm_xBoxI_le hβ₂ hβ hf D U (y : Site) x.2 ω hfin hF.symm
    have h2 := norm_xLatI_le hβ₂ hβ hf U x y ω hF.symm
    have h3 : 4 * χ * ∑ c ∈ nbr L U F, attachWeight L F c *
        ((clusterOff U ω c).encard : ℝ≥0∞).toReal ≤ ∑ c ∈ nbr L U F, attachWeight L F c *
          finLift (gX x R R₂ ε₁ χ F) (clusterOff U ω c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      obtain ⟨G, hG⟩ := (hoff c).exists_finset_coe
      rw [← hG, finLift_coe, gX, ite_eq_right fun h => hFR h.1, Set.encard_coe_eq_coe_finsetCard]
      have hJ := attachWeight_nonneg L F c
      have hG0 : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
      have e : ((G.card : ℕ∞) : ℝ≥0∞).toReal = G.card := by simp
      rw [e]
      nlinarith [mul_nonneg (mul_nonneg hJ hG0) hε₁]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ ≤ _ := by nlinarith

theorem norm_gX_le (x : Site) (R R₂ : ℕ) {ε₁ χ : ℝ} (hε₁ : 0 ≤ ε₁) (hχ : 0 ≤ χ)
    (A B : Finset Site) : ‖(gX x R R₂ ε₁ χ A B : ℂ)‖ ≤ (2 * ε₁ + 4 * χ) * Auxiliary545.sz B ^ 1 := by
  classical
  rw [Complex.norm_real, Real.norm_of_nonneg (by unfold gX; split_ifs <;> positivity), pow_one,
    gX, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  split_ifs <;> nlinarith

/-- One site of the conditioned weight: `2 ε₁ 𝔼|K| + 4 χ 𝔼[|K|; exit]`. -/
theorem norm_integral_gX_le {L : ℕ} {β₂ β : ℝ≥0} (hβ : β ≤ β₂) {x s : Site} {R r : ℕ}
    {ε₁ χ δ : ℝ} (hε₁ : 0 ≤ ε₁) (hχ : 0 ≤ χ) (hδ : 0 ≤ δ)
    (hexit : ∫⁻ ω in exitSet s r, ((cluster ω s).encard : ℝ≥0∞) ∂percolationMeasure L β ≤
      ENNReal.ofReal δ)
    (V A : Finset Site) (hA : A ⊆ supBall x R) (hs : s ∈ supBall x (R + L))
    (hm : volumeMoment L β₂ 1 ≠ ⊤) :
    ‖∫ ω, finLift (fun B => (gX x R (R + L + r) ε₁ χ A B : ℂ)) (clusterOff V ω s)
      ∂percolationMeasure L β‖ ≤ 2 * ε₁ * (volumeMoment L β₂ 1).toReal + 4 * χ * δ := by
  classical
  set μ := percolationMeasure L β
  set E := exitSet s r
  have hm1 : ∫⁻ ω, ((cluster ω s).encard : ℝ≥0∞) ∂μ ≤ volumeMoment L β₂ 1 := by
    simpa [volumeMoment] using lintegral_pow_le L hβ s 1
  have hpt (ω : Bond → Bool) :
      ENNReal.ofReal ‖finLift (fun B => (gX x R (R + L + r) ε₁ χ A B : ℂ)) (clusterOff V ω s)‖ ≤
        ENNReal.ofReal (2 * ε₁) * (cluster ω s).encard +
          ENNReal.ofReal (4 * χ) * E.indicator (fun ω => ((cluster ω s).encard : ℝ≥0∞)) ω := by
    by_cases hK : (clusterOff V ω s).Finite
    · obtain ⟨B, hB⟩ := hK.exists_finset_coe
      have hBK : (B.card : ℝ≥0∞) ≤ (cluster ω s).encard := by
        have h := Set.encard_le_encard
          (show (B : Set Site) ⊆ cluster ω s from hB ▸ Auxiliary47.clusterOff_subset_cluster V ω s)
        rw [Set.encard_coe_eq_coe_finsetCard] at h
        exact_mod_cast h
      rw [← hB, finLift_coe, Complex.norm_real, Real.norm_of_nonneg
        (by unfold gX; split_ifs <;> positivity), gX]
      split_ifs with hAB
      · rw [mul_zero, add_zero, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact le_add_right (by rw [mul_comm]; exact mul_le_mul_right hBK _)
      · have hE : ω ∈ E := by
          by_contra hE
          refine hAB ⟨hA, fun z hz => ?_⟩
          have hzK : z ∈ cluster ω s :=
            Auxiliary47.clusterOff_subset_cluster V ω s (hB ▸ (by exact_mod_cast hz))
          have h1 := mem_supBall.mp (by exact_mod_cast cluster_subset_supBall hE hzK :
            z ∈ supBall s r)
          have h2 := mem_supBall.mp hs
          refine mem_supBall.mpr fun i => ?_
          have := abs_sub_le (z i) (s i) (x i)
          push_cast at h1 h2 ⊢
          linarith [h1 i, h2 i]
        rw [Set.indicator_of_mem hE, mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
        exact add_le_add (by rw [mul_comm]; exact mul_le_mul_right hBK _)
          (by rw [mul_comm]; exact mul_le_mul_right hBK _)
    · simp [finLift, hK]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hmeas : Measurable fun ω : Bond → Bool => ((cluster ω s).encard : ℝ≥0∞) :=
    measurable_encard_cluster s
  calc _ ≤ (ENNReal.ofReal (2 * ε₁) * volumeMoment L β₂ 1 +
        ENNReal.ofReal (4 * χ) * ENNReal.ofReal δ).toReal := by
        refine ENNReal.toReal_mono (by finiteness) ((lintegral_mono hpt).trans ?_)
        rw [lintegral_add_left (hmeas.const_mul _), lintegral_const_mul _ hmeas,
          lintegral_const_mul _ (hmeas.indicator (measurableSet_exitSet s r)),
          lintegral_indicator (measurableSet_exitSet s r)]
        exact add_le_add (mul_le_mul_right hm1 _) (mul_le_mul_right hexit _)
    _ = _ := by
        rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hδ]

/-- The conditioned weight of a root cluster inside its ball. -/
theorem norm_T_gX_le {L : ℕ} {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {x : Site} {R r : ℕ} {ε₁ χ δ : ℝ} (hε₁ : 0 ≤ ε₁) (hχ : 0 ≤ χ) (hδ : 0 ≤ δ)
    (hexit : ∀ s, ∫⁻ ω in exitSet s r, ((cluster ω s).encard : ℝ≥0∞) ∂percolationMeasure L β ≤
      ENNReal.ofReal δ) (U A : Finset Site) (hA : A ⊆ supBall x R) :
    ‖Auxiliary545.T L β (U ∪ A) A (fun B => (gX x R (R + L + r) ε₁ χ A B : ℂ))‖ ≤
      A.card * (2 * ε₁ * (volumeMoment L β₂ 1).toReal + 4 * χ * δ) := by
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  have hm : volumeMoment L β₂ 1 ≠ ⊤ := (volumeMoment_lt_top hβ₂ 1).ne
  rw [Auxiliary545.siteT hβc (U ∪ A) A _ fun s _ => Auxiliary545.lint hβc (by positivity)
    (norm_gX_le x R (R + L + r) hε₁ hχ A) (U ∪ A) s]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ s ∈ Auxiliary545.sites L (U ∪ A) A, attachWeight L A s *
        (2 * ε₁ * (volumeMoment L β₂ 1).toReal + 4 * χ * δ) := Finset.sum_le_sum fun s _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (attachWeight_nonneg L A s)]
        by_cases hJ : attachWeight L A s = 0
        · rw [hJ, zero_mul, zero_mul]
        · obtain ⟨a, ha, has⟩ := exists_mem_supBall_of_attachWeight_ne_zero hJ
          refine mul_le_mul_of_nonneg_left (norm_integral_gX_le hβ hε₁ hχ hδ (hexit s) (U ∪ A) A
            hA (mem_supBall.mpr fun i => ?_) hm) (attachWeight_nonneg L A s)
          have h1 := mem_supBall.mp has i
          have h2 := mem_supBall.mp (hA ha) i
          have := abs_sub_le (s i) (a i) (x i)
          rw [abs_sub_comm] at h1
          push_cast at h1 h2 ⊢
          linarith
    _ = (∑ s ∈ Auxiliary545.sites L (U ∪ A) A, attachWeight L A s) *
        (2 * ε₁ * (volumeMoment L β₂ 1).toReal + 4 * χ * δ) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_attachWeight_le L A _) (by positivity)

end Auxiliary2343
end Z6
