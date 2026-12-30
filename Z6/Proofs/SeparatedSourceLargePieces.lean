module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedGrowthLowerBound

import Z6.Proofs.SeparatedSourceLargePiecesAux

/-! # Large-piece source from middle pivotal cuts -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary1008
private theorem parameters (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T →
      ∀ βy : ℝ≥0, chiReal L βy = chiReal L β * flowLambda L β ^ (2 * (11 / 5000 : ℝ)) →
      ∀ b ∈ Set.Icc βy β,
        0 < flowLambda L β ∧ (1 / 2 : ℝ) ≤ b ∧ 0 < flowG L b ∧
        2 ≤ ⌈(flowG L b * chiReal L b / rate L b) * flowLambda L β ^ (23 / 1000 : ℝ)⌉₊ := by
  obtain ⟨Lrec, hrec⟩ := stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₁
  obtain ⟨c, hc, Lg, hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  let cg : ℝ := min c (1 / 2)
  have hcg : 0 < cg := lt_min hc (by norm_num)
  let C : ℝ := max 1 (c₀⁻¹ + 22)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (tendsto_log_rangeCount.eventually_ge_atTop (max 8 (max (2 * Real.log C) (4 * Real.log (4 / cg)))))
  refine ⟨max 1 (max N (max Lrec Lg)), by simp, ?_⟩
  intro L hL T H β hβ ht hT βy hy b hb
  simp only [max_le_iff] at hL
  obtain ⟨hL, hNL, hLr, hLg⟩ := hL
  let t := flowTime L β
  let D : ℝ := rangeCount L
  have hD : (1 : ℝ) ≤ D := by
    change (1 : ℝ) ≤ (rangeCount L : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (rangeCount_pos hL))
  have hlog := hN L hNL
  simp only [max_le_iff] at hlog
  have hraw := ht
  rw [entryS0_eq] at hraw
  have hloghalf : Real.log D ≤ t / 2 := by nlinarith [sq_nonneg (Real.log D)]
  have hlogt : Real.log D ≤ t := by linarith [hlog.1]
  have htlarge : 8 ≤ t := hlog.1.trans hlogt
  have hDexp : D ≤ Real.exp (t / 2) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hD)]
    exact Real.exp_le_exp.mpr hloghalf
  have htC : C ≤ Real.exp (t / 2) := by
    have hC : 0 < C := zero_lt_one.trans_le (le_max_left 1 _)
    rw [← Real.exp_log hC]
    apply Real.exp_le_exp.mpr
    linarith [hlog.2.1.trans hlogt]
  have hcexp : 11 * t ≤ 22 * Real.exp (t / 2) := by
    linarith [Real.add_one_le_exp (t / 2)]
  have hbound : c₀⁻¹ * D + 11 * t ≤ Real.exp t := calc
    _ ≤ C * Real.exp (t / 2) := by
      have h₁ := mul_le_mul_of_nonneg_left hDexp (inv_nonneg.mpr hc₀.le)
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right 1 (c₀⁻¹ + 22))
        (Real.exp_pos (t / 2)).le
      linarith
    _ ≤ Real.exp (t / 2) * Real.exp (t / 2) :=
      mul_le_mul_of_nonneg_right htC (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨b₀, hb₀h, hb₀β, hb₀t⟩ := Auxiliary269.exists_entry_time hL hβ ht
  let b0 : ℝ≥0 := ⟨b₀, by linarith⟩
  have h0β : b0 ≤ β := hb₀β
  have h0c : (b0 : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr h0β).trans_lt hβ
  have h0t : flowTime L b0 = entryS0 L := hb₀t
  have h0early := H.2 b0 h0c (by rw [h0t]; linarith [Auxiliary269.one_le_entryS0 hL]) h0t.le
  have hlow (a : ℝ≥0) (ha : a ≤ β) (hat : entryS0 L ≤ flowTime L a)
      (ha' : 0 < (a : ℝ)) : Real.exp (-t) ≤ flowLambda L a := by
    have hasub := (ENNReal.coe_le_coe.mpr ha).trans_lt hβ
    have ham := Auxiliary269.time_mono ha (susceptibility_lt_top hβ).ne
    have hl := flowLambda_pos hL ha' (by simpa using hasub)
    have h0 := h0early.2.1
    have h00 := mul_pos hc₀ (entryJ_pos hL)
    have h0inv : (flowLambda L b0)⁻¹ ≤ c₀⁻¹ * D := by
      simpa [D, entryJ, mul_inv, mul_comm] using (inv_anti₀ h00 h0)
    have hcut := (hrec L hLr T H b0 h0c h0t a hasub hat (ham.trans hT)).2
    have h11 : (21 / 2 + δ) * (flowTime L a - entryS0 L) ≤ 11 * t := by
      calc
        _ ≤ 11 * (flowTime L a - entryS0 L) := by
          gcongr
          exact (show 21 / 2 + δ ≤ 11 by linarith [H.1.2.1])
        _ ≤ _ := by linarith [Auxiliary269.one_le_entryS0 hL]
    have hi : (flowLambda L a)⁻¹ ≤ Real.exp t :=
      (hcut.trans (add_le_add h0inv h11)).trans hbound
    rw [Real.exp_neg]
    simpa using (inv_anti₀ (inv_pos.mpr hl) hi)
  have hβ0 : 0 < (β : ℝ) := by linarith [hb₀β, hb₀h]
  have hd := flowLambda_pos hL hβ0 (by simpa using hβ)
  have hdt := hlow β le_rfl ht hβ0
  have hytime : flowTime L βy = t + (2 * (11 / 5000 : ℝ)) * Real.log (flowLambda L β) := by
    change Real.log (chiReal L βy) = _
    rw [hy, Real.log_mul (chiReal_pos (by simpa using hβ)).ne'
      (Real.rpow_pos_of_pos hd _).ne', Real.log_rpow hd]
    rfl
  have htneg : -t ≤ Real.log (flowLambda L β) := by
    simpa using Real.log_le_log (Real.exp_pos (-t)) hdt
  have hbt := Auxiliary269.time_mono hb.1 (susceptibility_lt_top
    ((ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ)).ne
  have hbt' : 3 * t / 4 ≤ flowTime L b := by
    rw [hytime] at hbt
    linarith
  have hbsub : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
  have hbT := (Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne).trans hT
  have hhalf : entryS0 L / 2 ≤ flowTime L b := by linarith
  have hbG : (1 / 2 : ℝ) ≤ b ∧ cg * Real.exp (-(0.287 : ℝ) * t) ≤ flowG L b := by
    by_cases hentry : flowTime L b ≤ entryS0 L
    · obtain ⟨hG, _, _, hb0, _⟩ := H.2 b hbsub hhalf hentry
      refine ⟨hb0, le_trans ?_ hG⟩
      have hle : Real.exp (-(0.287 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact (mul_le_of_le_one_right hcg.le hle).trans (min_le_right _ _)
    · have hpost := le_of_lt (lt_of_not_ge hentry)
      obtain ⟨_, hhalf', hbβ, _⟩ := Auxiliary269.exists_entry_time hL hbsub hpost
      have hb0 : (1 / 2 : ℝ) ≤ b := hhalf'.trans hbβ
      have hdl := hlow b hb.2 hpost (by linarith)
      have hG := (hg L hLg T H b0 h0c h0t b hbsub hpost hbT).2.2
      refine ⟨hb0, le_trans ?_ hG⟩
      calc
        _ = cg * (Real.exp (-t)) ^ (0.287 : ℝ) := by
          rw [show -(0.287 : ℝ) * t = -t * 0.287 by ring, Real.exp_mul]
        _ ≤ _ := mul_le_mul (min_le_left _ _)
          (Real.rpow_le_rpow (Real.exp_pos _).le hdl (by norm_num))
          (Real.rpow_nonneg (Real.exp_pos _).le _) hc.le
  have hgb : 0 < flowG L b := (mul_pos hcg (Real.exp_pos _)).trans_le hbG.2
  have hr := rate_bounds hL hbG.1
  have hχ : Real.exp (3 * t / 4) ≤ chiReal L b := by
    rw [← exp_flowTime (by simpa using hbsub)]
    exact Real.exp_le_exp.mpr hbt'
  have hdp : Real.exp (-(23 / 1000 : ℝ) * t) ≤ flowLambda L β ^ (23 / 1000 : ℝ) := by
    rw [show -(23 / 1000 : ℝ) * t = -t * (23 / 1000) by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hdt (by norm_num)
  refine ⟨hd, hbG.1, hgb, (Nat.add_one_le_ceil_iff (n := 1)).2 ?_⟩
  norm_num only [Nat.cast_one]
  have hexp : 4 / cg ≤ Real.exp (t / 4) := by
    rw [← Real.exp_log (div_pos (by norm_num) hcg)]
    exact Real.exp_le_exp.mpr (by linarith [hlog.2.2.trans hlogt])
  calc
    (1 : ℝ) < (cg / 2) * Real.exp (t / 4) := by
      have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ cg / 2 by positivity)
      have htwo : cg / 2 * (4 / cg) = 2 := by field_simp; ring
      linarith
    _ ≤ (cg / 2) * Real.exp ((3 / 4 - 0.287 - 23 / 1000) * t) := by
      gcongr
      linarith
    _ = (cg * Real.exp (-(0.287 : ℝ) * t) * Real.exp (3 * t / 4) / 2) *
        Real.exp (-(23 / 1000 : ℝ) * t) := by
      rw [show (3 / 4 - 0.287 - 23 / 1000 : ℝ) * t =
        -(0.287 : ℝ) * t + 3 * t / 4 + -(23 / 1000 : ℝ) * t by ring]
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      have hprod : 0 ≤ flowG L b * chiReal L b :=
        mul_nonneg hgb.le (chiReal_pos (by simpa using hbsub)).le
      have hmul := mul_le_mul hbG.2 hχ (Real.exp_pos _).le hgb.le
      have hquot := (div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)).trans
        (div_le_div_of_nonneg_left hprod hr.1 hr.2)
      exact mul_le_mul hquot hdp (Real.exp_pos _).le (div_nonneg hprod hr.1.le)

private theorem cluster_at {ω : Config} {C : Set Site} (hC : C ∈ clusters ω)
    {u : Site} (hu : u ∈ C) : cluster ω u = C := by
  obtain ⟨z, rfl⟩ := hC
  exact cluster_eq_of_mem hu

private noncomputable def capMass (M : ℝ) (A : Set Site) : ℝ≥0∞ :=
  ENNReal.ofReal (M * (1 - Real.exp (-(mass A).toReal / M)))

private noncomputable def contactTerm (L m : ℕ) (R : ℝ) (ω σ : Config)
    (A B C : Set Site) : ℝ≥0∞ :=
  ∑' u : Fin 3 → (A ∪ C : Set Site), ∑' v : Fin 3 → B, ∑' s : C,
    if (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C ∧
        Function.Injective (fun i => cluster ω (u i)) ∧
        Function.Injective (fun i => cluster ω (v i)) ∧
        (m ≤ pivotalDist σ (u 2) s ∧ ¬ small m R σ (u 2) s) then
      (∑' t : A, J L (s.1 - t.1)) * ∏ i, J L ((v i).1 - (u i).1)
    else 0
private noncomputable def row (L m : ℕ) (R M : ℝ) (ω σ : Config) (A B : Set Site) : ℝ≥0∞ :=
  ∑' C : {C : Set Site // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B},
    capMass M (A ∪ C.1) * capMass M B * contactTerm L m R ω σ A B C.1

private noncomputable def rowBound (L m : ℕ) (R : ℝ) (A B : Finset Site) (σ : Config) :
    ℝ≥0∞ :=
  mass B * mergeRate L A B ^ 2 *
    ∑' t : (A : Set Site), ∑' v : (B : Set Site),
      connectionWeight L m R (closeAt (A ∪ B) σ) t v

private theorem rowBound_measurable (L m : ℕ) (R : ℝ) (A B : Finset Site) :
    Measurable (rowBound L m R A B) := by
  unfold rowBound
  exact (Measurable.tsum fun t : (A : Set Site) => Measurable.tsum fun v : (B : Set Site) =>
    (connectionWeight_measurable L m R t v).comp (measurable_closeAt (A ∪ B))).const_mul _

private theorem row_bound {L m : ℕ} {R M : ℝ} (hL : 1 ≤ L) (hm : 2 ≤ m) (hR : 0 < R)
    (hcap : ∀ A, capMass M A ≤ ENNReal.ofReal M) (hcap' : ∀ A, capMass M A ≤ mass A)
    (ω σ : Config) (hsupp : ∀ e, σ e = true → bondRate L e = entryJ L)
    (A' B' : Finset Site) (hA : (A' : Set Site) ∈ clusters σ) (hB : (B' : Set Site) ∈ clusters σ) :
    row L m R M ω σ A' B' ≤ ENNReal.ofReal M * rowBound L m R A' B' σ := by
  classical
  let A : Set Site := A'
  let B : Set Site := B'
  let CSet := {C : Set Site // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B}
  let filterU (C : CSet) : Set (Fin 3 → (A ∪ C.val : Set Site)) :=
    {u | (u 0).val ∈ A ∧ (u 1).val ∈ A ∧ (u 2).val ∈ C.val}
  let D (C : CSet) := (filterU C) × ((Fin 3 → B) × (↥C.val × A))
  let T := (A × B) × ((A × B) × ((A × B) × (Site × Site)))
  let f : (Σ C, D C) → T := fun ⟨_, u, v, s, t⟩ =>
    ((⟨u.val 0, u.property.1⟩, v 0), (⟨u.val 1, u.property.2.1⟩, v 1),
      (t, v 2), ((u.val 2).val, s.val))
  have hf : Function.Injective f := by
    rintro ⟨C, u, v, s, t⟩ ⟨C', u', v', s', t'⟩ he
    have hu2 : (u.val 2).val = (u'.val 2).val := congrArg (fun r : T => r.2.2.2.1) he
    have hcc : C = C' := Subtype.ext
      ((cluster_at C.property.1 u.property.2.2).symm.trans
        (hu2 ▸ cluster_at C'.property.1 u'.property.2.2))
    subst C'
    have hu : u = u' := Subtype.ext (funext fun i => Subtype.ext (by
      fin_cases i
      · exact congrArg (fun r : T => r.1.1.val) he
      · exact congrArg (fun r : T => r.2.1.1.val) he
      · exact hu2))
    have hv : v = v' := funext fun i => by
      fin_cases i
      · exact congrArg (fun r : T => r.1.2) he
      · exact congrArg (fun r : T => r.2.1.2) he
      · exact congrArg (fun r : T => r.2.2.1.2) he
    have hs : s = s' := Subtype.ext (congrArg (fun r : T => r.2.2.2.2) he)
    have ht : t = t' := congrArg (fun r : T => r.2.2.1.1) he
    rw [hu, hv, hs, ht]
  let j (p : A × B) := J L (p.2.val - p.1.val)
  let W (p : T) :=
    j p.1 * (j p.2.1 *
      ((J L (p.2.2.1.2.val - p.2.2.2.1) * J L (p.2.2.2.2 - p.2.2.1.1.val)) *
        largeWeight L m R (closeAt (A' ∪ B') σ) p.2.2.2.1 p.2.2.2.2))
  have hrow (C : CSet) : contactTerm L m R ω σ A B C.val ≤ ∑' r : D C, W (f ⟨C, r⟩) := by
    unfold contactTerm
    let cutW (u : Fin 3 → (A ∪ C.val : Set Site)) (v : Fin 3 → B) (s : C.val) (t : A) :=
      J L ((v 0).val - (u 0).val) * (J L ((v 1).val - (u 1).val) *
        ((J L ((v 2).val - (u 2).val) * J L (s.val - t.val)) *
          largeWeight L m R (closeAt (A' ∪ B') σ) (u 2) s))
    have heq : (∑' r : D C, W (f ⟨C, r⟩)) =
        ∑' u : filterU C, ∑' v : Fin 3 → B, ∑' s : C.val, ∑' t : A, cutW u v s t := by
      change (∑' r : (filterU C) × ((Fin 3 → B) × (↥C.val × A)), _) = _
      simp_rw [tsum_prod']
      rfl
    rw [heq, tsum_subtype (filterU C) (fun u => ∑' v : Fin 3 → B, ∑' s : C.val, ∑' t : A, cutW u v s t)]
    refine tsum_le_tsum fun u => ?_
    by_cases huu : u ∈ filterU C
    · rw [Set.indicator_of_mem huu]
      refine tsum_le_tsum fun v => tsum_le_tsum fun s => ?_
      split_ifs with ht
      · simp only [Fin.prod_univ_three, ← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun t => ?_
        have hC := cluster_at C.property.1 ht.2.2.1
        have hout (z : Site) (hz : z ∈ cluster σ (u 2)) : z ∉ A' ∪ B' := by
          rw [hC] at hz
          intro h
          rcases Finset.mem_union.mp h with h | h
          · exact C.property.2.1 ((cluster_at C.property.1 hz).symm.trans (cluster_at hA h))
          · exact C.property.2.2 ((cluster_at C.property.1 hz).symm.trans (cluster_at hB h))
        have hcut := one_le_largeWeight hL hm hR hsupp (A' ∪ B') (u 2) s
          (hC.symm ▸ s.property) hout ht.2.2.2.2.2.1 ht.2.2.2.2.2.2
        dsimp only [cutW]
        calc
          _ = (J L ((v 0).val - (u 0).val) * (J L ((v 1).val - (u 1).val) *
              (J L ((v 2).val - (u 2).val) * J L (s.val - t.val)))) * 1 := by
            rw [mul_one]; ac_rfl
          _ ≤ (J L ((v 0).val - (u 0).val) * (J L ((v 1).val - (u 1).val) *
              (J L ((v 2).val - (u 2).val) * J L (s.val - t.val)))) *
                largeWeight L m R (closeAt (A' ∪ B') σ) (u 2) s := mul_le_mul' le_rfl hcut
          _ = _ := by ac_rfl
      · exact zero_le
    · rw [Set.indicator_of_notMem huu]
      refine tsum_eq_zero_iff.mpr (fun v => tsum_eq_zero_iff.mpr (fun s => ?_)) |>.le
      exact ite_eq_right (fun h => huu ⟨h.1, h.2.1, h.2.2.1⟩)
  have hW : ∑' p : T, W p =
      mergeRate L A B ^ 2 *
        ∑' t : A, ∑' v : B, connectionWeight L m R (closeAt (A' ∪ B') σ) t v := by
    have hj : (∑' p : A × B, j p) = mergeRate L A B := by
      rw [tsum_prod']
      rfl
    change (∑' p : (A × B) × ((A × B) × ((A × B) × (Site × Site))), W p) = _
    simp_rw [tsum_prod']
    change (∑' a : A, ∑' b : B, ∑' a' : A, ∑' b' : B,
      ∑' t : A, ∑' v : B, ∑' u : Site, ∑' s : Site,
        j (a, b) * (j (a', b') * ((J L (v.val - u) * J L (s - t.val)) *
          largeWeight L m R (closeAt (A' ∪ B') σ) u s))) = _
    simp_rw [ENNReal.tsum_mul_left]
    change (∑' a : A, ∑' b : B, j (a, b) *
      ∑' a' : A, ∑' b' : B, j (a', b') *
        ∑' t : A, ∑' v : B, connectionWeight L m R (closeAt (A' ∪ B') σ) t v) = _
    simp_rw [ENNReal.tsum_mul_right]
    simp only [tsum_prod'] at hj
    rw [hj, pow_two, mul_assoc]
  unfold row rowBound
  calc
    _ ≤ ∑' C : CSet, (ENNReal.ofReal M * mass B) * ∑' r : D C, W (f ⟨C, r⟩) :=
      tsum_le_tsum fun C => mul_le_mul' (mul_le_mul' (hcap (A ∪ C.val)) (hcap' B)) (hrow C)
    _ = (ENNReal.ofReal M * mass B) * ∑' r : (Σ C, D C), W (f r) := by
      rw [tsum_sigma', ENNReal.tsum_mul_left]
    _ ≤ (ENNReal.ofReal M * mass B) * ∑' p : T, W p :=
      mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hf W)
    _ = ENNReal.ofReal M * (mass B * mergeRate L A B ^ 2 * _) := by
      rw [hW]
      ac_rfl

private noncomputable def rootOf (B : Finset Site) : Site :=
  if h : B.Nonempty then h.choose else 0

private theorem rootOf_mem {B : Finset Site} (h : B.Nonempty) : rootOf B ∈ B := by
  unfold rootOf
  rw [dite_eq_left h]
  exact h.choose_spec

private def pairEvent (A B : Finset Site) : Set Config :=
  {σ | B ≠ A ∧ cluster σ 0 = (A : Set Site) ∧ cluster σ (rootOf B) = (B : Set Site)}

private theorem pairEvent_measurable (A B : Finset Site) : MeasurableSet (pairEvent A B) := by
  classical
  by_cases h : B = A
  · simp [pairEvent, h]
  · have he : pairEvent A B = {ω | cluster ω 0 = (A : Set Site)} ∩
        {ω | cluster ω (rootOf B) = (B : Set Site)} := by
      ext ω
      simp [pairEvent, h]
    rw [he]
    exact (measurableSet_cluster_eq 0 A).inter (measurableSet_cluster_eq (rootOf B) B)

private abbrev Partners (σ : Config) :=
  {B : Set Site // B ∈ clusters σ ∧ B ≠ cluster σ 0}

private theorem partner_finite {σ : Config} (hfin : ∀ x, (cluster σ x).Finite)
    (B : Partners σ) : B.val.Finite := by
  obtain ⟨x, hx⟩ := B.property.1
  exact hx ▸ hfin x

private theorem pair_event_sum (σ : Config) (hfin : ∀ x, (cluster σ x).Finite)
    (F : Finset Site → Finset Site → ℝ≥0∞) :
    ∑' A : Finset Site, ∑' B : Finset Site, (pairEvent A B).indicator (fun _ => F A B) σ =
      ∑' B : Partners σ, F (hfin 0).toFinset (partner_finite hfin B).toFinset := by
  classical
  let A := (hfin 0).toFinset
  have hA : (A : Set Site) = cluster σ 0 := (hfin 0).coe_toFinset
  rw [tsum_eq_single A]
  · let P := {B : Finset Site | σ ∈ pairEvent A B}
    let f : P → Partners σ := fun B => ⟨B.val,
      ⟨rootOf B.val, B.property.2.2⟩, fun h => B.property.1 (Finset.coe_inj.mp (h.trans hA.symm))⟩
    have hf : Function.Bijective f := by
      refine ⟨fun B C h => Subtype.ext (Finset.coe_inj.mp (congrArg Subtype.val h)), ?_⟩
      intro B
      let C := (partner_finite hfin B).toFinset
      have hC : (C : Set Site) = B.val := (partner_finite hfin B).coe_toFinset
      obtain ⟨x, hx⟩ := B.property.1
      have hxC : x ∈ C := by rw [← Finset.mem_coe, hC, ← hx]; exact mem_cluster_self σ x
      have hB : σ ∈ pairEvent A C :=
        ⟨fun he => B.property.2 (hC.symm.trans ((congrArg (fun S : Finset Site => (S : Set Site)) he).trans hA)),
          hA.symm, by rw [hC]; exact cluster_at B.property.1 (hC ▸ rootOf_mem ⟨x, hxC⟩)⟩
      exact ⟨⟨C, hB⟩, Subtype.ext hC⟩
    let e := Equiv.ofBijective f hf
    trans ∑' B : P, F A B.val
    · rw [tsum_subtype P]
      refine tsum_congr fun B => ?_
      by_cases h : σ ∈ pairEvent A B <;> simp [P, h]
    · rw [← e.tsum_eq]
      refine tsum_congr fun B => ?_
      have he : (e B).val = (B.val : Set Site) := rfl
      rw [show (partner_finite hfin (e B)).toFinset = B.val from
        Finset.coe_inj.mp ((partner_finite hfin (e B)).coe_toFinset.trans he)]
  · intro C hC
    refine tsum_eq_zero_iff.mpr fun B => Set.indicator_of_notMem ?_ _
    exact fun (h : σ ∈ pairEvent C B) => hC (Finset.coe_inj.mp (h.2.1.symm.trans hA.symm))

private noncomputable def pairUnit (L : ℕ) (A B : Set Site) : ℝ≥0∞ :=
  mass A * mass B ^ 2 * mergeRate L A B ^ 2

private theorem condition_pair {L m : ℕ} {b : ℝ≥0} {R : ℝ} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L b)
    (hr : 0 < rate L b) (hsw : SwitchOne L b) (A B : Finset Site) :
    ∫⁻ σ, (pairEvent A B).indicator (fun σ => rowBound L m R A B σ / mass A) σ
        ∂percolationMeasure L b ≤
      ∫⁻ σ, (pairEvent A B).indicator (fun _ => sourceFactor L m b R * (pairUnit L A B / mass A)) σ
        ∂percolationMeasure L b := by
  classical
  let μ := percolationMeasure L b
  let U := A ∪ B
  let K (σ : Config) := (mass B * mergeRate L A B ^ 2 *
    ∑' t : (A : Set Site), ∑' v : (B : Set Site), connectionWeight L m R σ t v) / mass A
  have hK : Measurable K :=
    ((Measurable.tsum fun t : (A : Set Site) => Measurable.tsum fun v : (B : Set Site) =>
      connectionWeight_measurable L m R t v).const_mul _).div_const _
  have hm := pairEvent_measurable A B
  by_cases ha : 0 ∈ A
  swap
  · have hz : pairEvent A B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun σ h =>
      ha (show 0 ∈ (A : Set Site) from h.2.1 ▸ mem_cluster_self σ 0)
    simp [hz]
  by_cases hB : B.Nonempty
  swap
  · have hz : pairEvent A B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun σ h =>
      hB ⟨rootOf B, show rootOf B ∈ (B : Set Site) from h.2.2 ▸ mem_cluster_self σ (rootOf B)⟩
    simp [hz]
  by_cases hne : B = A
  · simp [pairEvent, hne]
  have hmap : (μ.restrict (pairEvent A B)).map (closeAt U) =
      μ (pairEvent A B) • μ.map (closeAt U) := by
    simpa [pairEvent, hne] using Auxiliary59.pair_cluster_conditioned_exterior L b A B 0 (rootOf B) ha (rootOf_mem hB)
  rw [lintegral_indicator hm, lintegral_indicator_const hm]
  change (∫⁻ σ in pairEvent A B, K (closeAt U σ) ∂μ) ≤ _
  rw [← lintegral_map hK (measurable_closeAt U), hmap, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hK (measurable_closeAt U), mul_comm (sourceFactor L m b R * _)]
  apply mul_le_mul' le_rfl
  let S (σ : Config) := ∑' t : (A : Set Site), ∑' v : (B : Set Site),
    connectionWeight L m R (closeAt U σ) t v
  have hS : Measurable S := Measurable.tsum fun t => Measurable.tsum fun v =>
    (connectionWeight_measurable L m R t v).comp (measurable_closeAt U)
  change (∫⁻ σ, (mass B * mergeRate L A B ^ 2 * S σ) / mass A ∂μ) ≤ _
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (hS.const_mul _), lintegral_const_mul _ hS]
  have hsum : (∫⁻ σ, S σ ∂μ) ≤ mass A * (mass B * sourceFactor L m b R) := by
    have hw (t : (A : Set Site)) (v : (B : Set Site)) :
        Measurable fun σ => connectionWeight L m R (closeAt U σ) t v :=
      (connectionWeight_measurable L m R t v).comp (measurable_closeAt U)
    unfold S
    rw [lintegral_tsum (fun t => (Measurable.tsum (hw t)).aemeasurable)]
    simp_rw [lintegral_tsum (fun v => (hw _ v).aemeasurable)]
    calc
      _ ≤ ∑' _t : (A : Set Site), ∑' _v : (B : Set Site), sourceFactor L m b R :=
        tsum_le_tsum fun t => tsum_le_tsum fun v => connectionWeight_integral hL hb hξ hr hsw U t v
      _ = _ := by simp only [ENNReal.tsum_set_const, mass]
  refine (mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl).trans_eq ?_
  unfold pairUnit
  rw [pow_two (mass B)]
  ac_rfl

private theorem coupled_bound {L m : ℕ} {βy b : ℝ≥0} {R M : ℝ}
    (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (hy : βy ≤ b)
    (hξ : 0 < corrLength L b) (hr : 0 < rate L b) (hm : 2 ≤ m) (hR : 0 < R)
    (hsw : SwitchOne L b)
    (hcap : ∀ A, capMass M A ≤ ENNReal.ofReal M) (hcap' : ∀ A, capMass M A ≤ mass A) :
    let late (p : Config × Config) := fun e => p.1 e || p.2 e
    (∫⁻ p, let A := cluster (late p) 0
      (∑' B : Partners (late p), row L m R M p.1 (late p) A B) / mass A
      ∂(percolationMeasure L βy).prod (percolationMeasure L (b - βy))) ≤
      ENNReal.ofReal M * (sourceFactor L m b R * rootBracket L b (fun σ A =>
        ∑' B : {B : Set Site // B ∈ clusters σ ∧ B ≠ A}, pairUnit L A B)) := by
  classical
  intro late
  let μ := percolationMeasure L b
  let ν := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
  let F (σ : Config) := ∑' A : Finset Site, ∑' B : Finset Site,
    (pairEvent A B).indicator (fun η => rowBound L m R A B η / mass A) σ
  let V (σ : Config) := ∑' A : Finset Site, ∑' B : Finset Site,
    (pairEvent A B).indicator (fun _ => pairUnit L A B / mass A) σ
  have hF : Measurable F := Measurable.tsum fun A => Measurable.tsum fun B =>
    ((rowBound_measurable L m R A B).div_const _).indicator (pairEvent_measurable A B)
  have hV : Measurable V := Measurable.tsum fun A => Measurable.tsum fun B =>
    measurable_const.indicator (pairEvent_measurable A B)
  have hmap : ν.map late = μ := Auxiliary59.superposition_law L βy b hy
  have hl : Measurable late := Auxiliary243.measurable_late
  have hq : QuasiMeasurePreserving late ν μ := ⟨hl.aemeasurable, hmap.absolutelyContinuous⟩
  have hpt :
      ∀ᵐ p ∂ν, (∑' B : Partners (late p), row L m R M p.1 (late p) (cluster (late p) 0) B) /
        mass (cluster (late p) 0) ≤ ENNReal.ofReal M * F (late p) := by
    filter_upwards [hq.ae (Auxiliary45.ae_all_clusters_finite hb), hq.ae (ae_supported L b)] with p hf hs
    let Fp (A B : Finset Site) := rowBound L m R A B (late p) / mass A
    have heq : F (late p) = ∑' A : Finset Site, ∑' B : Finset Site,
        (pairEvent A B).indicator (fun _ => Fp A B) (late p) := by
      refine tsum_congr fun A => tsum_congr fun B => ?_
      simp only [Set.indicator_apply, Fp]
    rw [heq, pair_event_sum (late p) hf Fp, ← ENNReal.tsum_mul_left,
      div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun B => ?_
    dsimp only [Fp]
    have hA := (hf 0).coe_toFinset
    have hB := (partner_finite hf B).coe_toFinset
    have hrow := row_bound hL hm hR hcap hcap' p.1 (late p) hs (hf 0).toFinset
      (partner_finite hf B).toFinset (hA.symm ▸ ⟨0, rfl⟩) (hB.symm ▸ B.property.1)
    rw [hA, hB] at hrow
    exact (mul_le_mul' hrow le_rfl).trans_eq (by rw [div_eq_mul_inv, hA]; ac_rfl)
  have hsum : (∫⁻ σ, F σ ∂μ) ≤ sourceFactor L m b R * ∫⁻ σ, V σ ∂μ := by
    let c := sourceFactor L m b R
    rw [← lintegral_const_mul _ hV]
    unfold F V
    simp_rw [← ENNReal.tsum_mul_left]
    have hme (A B : Finset Site) :=
      (measurable_const.indicator (pairEvent_measurable A B) : Measurable
        ((pairEvent A B).indicator (fun _ => pairUnit L A B / mass A)))
    have hmF (A B : Finset Site) :=
      ((rowBound_measurable L m R A B).div_const (mass A)).indicator (pairEvent_measurable A B)
    rw [lintegral_tsum (fun A => (Measurable.tsum fun B => hmF A B).aemeasurable),
      lintegral_tsum (fun A => (Measurable.tsum fun B => (hme A B).const_mul c).aemeasurable)]
    simp_rw [lintegral_tsum (fun B => (hmF _ B).aemeasurable),
      lintegral_tsum (fun B => ((hme _ B).const_mul c).aemeasurable)]
    refine tsum_le_tsum fun A => tsum_le_tsum fun B => (condition_pair hL hb hξ hr hsw A B).trans_eq ?_
    refine lintegral_congr fun σ => ?_
    by_cases h : σ ∈ pairEvent A B <;> simp [h, c]
  have hVeq : (∫⁻ σ, V σ ∂μ) =
      rootBracket L b (fun σ A => ∑' B : {B : Set Site // B ∈ clusters σ ∧ B ≠ A}, pairUnit L A B) := by
    unfold rootBracket
    refine lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hb).mono fun σ hf => ?_)
    dsimp only [V]
    rw [pair_event_sum σ hf, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun B => by rw [(hf 0).coe_toFinset, (partner_finite hf B).coe_toFinset]; rfl
  refine (lintegral_mono_ae hpt).trans ?_
  rw [← lintegral_map (hF.const_mul _) hl, hmap, lintegral_const_mul _ hF, ← hVeq]
  exact mul_le_mul' le_rfl hsum

end Auxiliary1008

set_option linter.unusedVariables false in
/-- The large-piece event is the complement of a small middle cut when the singleton path has at least
mS pivotals. -/
theorem separated_source_large_pieces_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (h_separated_triple_contact_initial_value : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
          let h (b : ℝ≥0) := count b (fun ω A B =>
            cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          (∀ A : Finset (Fin 6 → ℤ),
            let marks := Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal))
            cap A.card = ENNReal.ofReal M₀ * marks {n | ∃ i : A, 0 < n i}) ∧
          h βy = 0 ∧ ∀ b ∈ Set.Icc βy β, separated b ≤ total b ∧ ns b + separated b = total b ∧ total b < ⊤)
    (h_separated_triple_transport_parameters : ∀ (L : ℕ) (β b : ℝ≥0),
        let d := flowLambda L β
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let x := chiReal L β
        let y := x * d ^ (2 * (11/5000) : ℝ)
        chiReal L b ∈ Set.Icc y x →
        ∃ (mV mS : ℕ) (RV RS : ℝ), mV = ⌈n b / 100⌉₊ ∧
          mS = ⌈n b * d ^ (23/1000 : ℝ)⌉₊ ∧
          RV = zetaReal L b * d ^ (2/100000 : ℝ) ∧
          RS = zetaReal L b * d ^ (2*(23/1000) + 2/100000 : ℝ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
        let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
        let switch (b : ℝ≥0) := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
        let I_J (b : ℝ≥0) := ∫⁻ θ : UnitAddTorus (Fin 6),
          (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
            ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b
        let pairYZ (b : ℝ≥0) :=
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b) *
                  (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)))) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let bracket (b : ℝ≥0)
              (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            ∫⁻ p, let A := cluster (late p) 0
                  (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                    F p.1 (late p) A B) / (A.encard : ℝ≥0∞) ∂joint b
          let cap (A : Set (Fin 6 → ℤ)) := ENNReal.ofReal
            (M₀ * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / M₀)))
          let sourceTerm (b : ℝ≥0) (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop) :=
            open Classical in
            6 * bracket b (fun ω σ A B =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B},
                cap (A ∪ C.1) * cap B *
                  ∑' u : Fin 3 → (A ∪ C.1 : Set (Fin 6 → ℤ)),
                  ∑' v : Fin 3 → B, ∑' s : C.1,
                    if (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C.1 ∧
                        Function.Injective (fun i => cluster ω (u i)) ∧
                        Function.Injective (fun i => cluster ω (v i)) ∧ test σ (u 2) s then
                      (∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))) *
                        ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1))
                    else 0)
          ∀ b ∈ Set.Icc βy β,
            let smallCut (σ : Bond → Bool) (u s : Fin 6 → ℤ) :=
              ∃ e ∈ pivotalBonds σ u s,
                let side (g : Bond) := cluster (Function.update σ g false) u
                let rank := ({g ∈ pivotalBonds σ u s | side g ⊆ side e} : Set Bond).ncard
                mS b ≤ 3 * rank ∧ 3 * rank ≤ 2 * mS b ∧
                ((side e).encard : ℝ≥0∞) ⊓
                  ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) ≤ ENNReal.ofReal (RS b)
            sourceTerm b (fun σ u s => mS b ≤ pivotalDist σ u s ∧ ¬ smallCut σ u s) ≤
              ENNReal.ofReal (24 * M₀ /
                (switch b * mS b * RS b ^ 2 * corrLength L b ^ 6) *
                (flowG L b ^ 2 * chiReal L b ^ 3 * zetaReal L b)) *
                (volumeMoment L b 2) ^ 2 * I_J b * pairYZ b := by
  classical
  obtain ⟨Lscale, hLscale, hscale⟩ := Auxiliary1008.parameters δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Lsetup, hsetup⟩ := h_separated_triple_contact_initial_value δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨max Lscale Lsetup, ?_⟩
  intro L hL T H β hβ ht hT d κ ι₀ κM x y M₀ n mS RS switch I_J pairYZ βy hyβ hy
    joint late bracket cap sourceTerm b hb smallCut
  have hL' := hLscale.trans ((le_max_left _ _).trans hL)
  have hbsub : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
  have hbsub' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hbsub
  have hbχ := chiReal_pos hbsub'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hbsub')
  obtain ⟨hd, hhalf, hG, hm⟩ := hscale L ((le_max_left _ _).trans hL) T H β hβ ht hT βy hy b hb
  have hb0r : 0 < (b : ℝ) := by linarith
  have hb0 : 0 < b := by exact_mod_cast hb0r
  have hξ := Auxiliary92.corrLength_pos hL' hb0r hbsub
  have hr := (Auxiliary1008.rate_bounds hL' hhalf).1
  have hχmono (a c : ℝ≥0) (hac : a ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L) :
      chiReal L a ≤ chiReal L c := by
    simp only [chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top hc).ne (susceptibility_mono L hac)
  obtain ⟨_, m, _, R, _, hmEq, _, hREq⟩ := h_separated_triple_transport_parameters L β b
    ⟨show y ≤ chiReal L b from hy ▸ hχmono βy b hb.1 hbsub, hχmono b β hb.2 hβ⟩
  have hm' : 2 ≤ m := hmEq.symm ▸ hm
  have hR : 0 < R := by rw [hREq]; exact mul_pos hζ (Real.rpow_pos_of_pos hd _)
  have hM : 0 < M₀ := mul_pos (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ)))
    (Real.rpow_pos_of_pos hd _)
  have hcap (A : Set Auxiliary1008.Site) : Auxiliary1008.capMass M₀ A ≤ ENNReal.ofReal M₀ := by
    by_cases hfin : A.Finite
    · obtain ⟨S, rfl⟩ := hfin.exists_finset_coe
      have hc : ENNReal.ofReal (M₀ * (1 - Real.exp (-(S.card : ℝ) / M₀))) =
          ENNReal.ofReal M₀ * (Measure.pi (fun _ : S => ProbabilityTheory.poissonMeasure
            (M₀⁻¹.toNNReal))) {n | ∃ i : S, 0 < n i} :=
        (hsetup L ((le_max_right _ _).trans hL) T H β hβ ht hT βy hyβ hy).1 S
      rw [Auxiliary1008.capMass, Auxiliary1008.mass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast, hc]
      exact (mul_le_mul' le_rfl (prob_le_one : _ ≤ (1 : ℝ≥0∞))).trans_eq (mul_one _)
    · simp [Auxiliary1008.capMass, Auxiliary1008.mass, Set.encard_eq_top_iff.mpr hfin]
  have hcap' (A : Set Auxiliary1008.Site) : Auxiliary1008.capMass M₀ A ≤ Auxiliary1008.mass A := by
    unfold Auxiliary1008.capMass
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(Auxiliary1008.mass A).toReal / M₀)) hM.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ hM.ne'] at h
    linarith
  have hsw : Auxiliary1008.SwitchOne L b := by
    intro e he G hG
    have hout (ω : Auxiliary1008.Config) : (fun f => if f ∈ ({e} : Finset Bond) then true else ω f) =
        Function.update ω e true := by
      funext f
      by_cases hf : f = e <;> simp [hf, Function.update_of_ne]
    have h := ((h_switching_lemma L hL' b hb0 hbsub).1 {e}
      (fun f hf => (Finset.mem_singleton.mp hf).symm ▸ he) G hG).2
    simp_rw [hout] at h
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, Auxiliary1008.rate] using h
  let N : ℝ := flowG L b ^ 2 * chiReal L b ^ 3 * zetaReal L b
  have hn : 0 < N := by dsimp [N]; positivity
  have hN_eq : ENNReal.ofReal (flowG L b * chiReal L b) * ENNReal.ofReal (zetaReal L b) *
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2) = ENNReal.ofReal N := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [N]
    ring
  let raw := rootBracket L b (fun σ A =>
    ∑' B : {B : Set Auxiliary1008.Site // B ∈ clusters σ ∧ B ≠ A}, Auxiliary1008.pairUnit L A B)
  have hraw : pairYZ b = raw / ENNReal.ofReal N := by
    have hterm (A B : Set Auxiliary1008.Site) :
        Auxiliary1008.mass A * Auxiliary1008.mass B * mergeRate L A B *
          (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b) *
              (Auxiliary1008.mass B / ENNReal.ofReal (zetaReal L b))) =
        Auxiliary1008.pairUnit L A B * (ENNReal.ofReal (flowG L b * chiReal L b) *
          ENNReal.ofReal (zetaReal L b))⁻¹ := by
      simp only [Auxiliary1008.pairUnit, pow_two, div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
      ac_rfl
    simp only [Auxiliary1008.mass] at hterm
    have hd (a z : ℝ≥0∞) :
        a * (ENNReal.ofReal (flowG L b * chiReal L b) * ENNReal.ofReal (zetaReal L b))⁻¹ / z =
          a / z * (ENNReal.ofReal (flowG L b * chiReal L b) * ENNReal.ofReal (zetaReal L b))⁻¹ := by
      simp only [div_eq_mul_inv]
      ac_rfl
    simp only [pairYZ, hterm, rootBracket, raw]
    simp_rw [ENNReal.tsum_mul_right, hd]
    have hme : AEMeasurable (fun σ : Auxiliary1008.Config =>
        (∑' B : Auxiliary1008.Partners σ, Auxiliary1008.pairUnit L (cluster σ 0) B) /
          ((cluster σ 0).encard : ℝ≥0∞)) (percolationMeasure L b) :=
      (Auxiliary45.aemeasurable_pair_row hbsub (Auxiliary1008.pairUnit L)).div measurable_encard_cluster.aemeasurable
    rw [lintegral_mul_const'' _ hme]
    simp only [div_eq_mul_inv]
    rw [mul_assoc, ← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)), hN_eq]
  have hnraw : raw = ENNReal.ofReal N * pairYZ b := by
    rw [hraw, mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top]
  have hbound := Auxiliary1008.coupled_bound (m := m) (M := M₀) hL' hbsub hb.1 hξ hr hm' hR hsw hcap hcap'
  have hmdef : m = mS b := hmEq
  have hRdef : R = RS b := by
    rw [hREq]
    change zetaReal L b * d ^ (2 * (23 / 1000) + 2 / 100000 : ℝ) = _
    rw [show (2 * (23 / 1000) + 2 / 100000 : ℝ) = 2 * (23 / 1000) + 2 * ι₀ by norm_num [ι₀]]
  have hEq : sourceTerm b (fun σ u s => mS b ≤ pivotalDist σ u s ∧ ¬ smallCut σ u s) =
      6 * (∫⁻ p, let A := cluster (late p) 0
        (∑' B : Auxiliary1008.Partners (late p), Auxiliary1008.row L m R M₀ p.1 (late p) A B) / Auxiliary1008.mass A
          ∂joint b) := by
    simp only [hmdef, hRdef, sourceTerm, bracket, cap, Auxiliary1008.row, Auxiliary1008.contactTerm,
      Auxiliary1008.capMass, Auxiliary1008.mass, Auxiliary1008.J, Auxiliary1008.small, Auxiliary1008.middle, Auxiliary1008.rank, Auxiliary1008.side, Auxiliary1008.Partners, smallCut, and_assoc]
    congr 1
    refine lintegral_congr fun p => ?_
    congr 1
    refine tsum_congr fun B => tsum_congr fun C => ?_
    congr 1
    exact tsum_congr fun u => tsum_congr fun v => tsum_congr fun s => by split_ifs <;> rfl
  rw [hEq]
  refine (mul_le_mul' le_rfl hbound).trans_eq ?_
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcf : (6 : ℝ≥0∞) * ENNReal.ofReal M₀ *
      (ENNReal.ofReal (4 / ((m : ℝ) * R ^ 2)) / ENNReal.ofReal (Auxiliary1008.rate L b)) *
      (ENNReal.ofReal N / ENNReal.ofReal (corrLength L b ^ 6)) =
      ENNReal.ofReal (24 * M₀ / (Auxiliary1008.rate L b * m * R ^ 2 * corrLength L b ^ 6) * N) := by
    rw [← ENNReal.ofReal_div_of_pos hr, ← ENNReal.ofReal_div_of_pos (by positivity)]
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp; ring
  change 6 * (ENNReal.ofReal M₀ * (Auxiliary1008.sourceFactor L m b R * raw)) = _
  rw [hnraw, Auxiliary1008.sourceFactor, ← hmdef, ← hRdef]
  change _ = ENNReal.ofReal (24 * M₀ / (Auxiliary1008.rate L b * m * R ^ 2 * corrLength L b ^ 6) * N) *
    (volumeMoment L b 2) ^ 2 * Auxiliary1008.IJ L b * pairYZ b
  rw [← hcf]
  simp only [div_eq_mul_inv]
  ac_rfl

end Z6
