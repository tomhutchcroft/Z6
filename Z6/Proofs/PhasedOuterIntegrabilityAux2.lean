module

public import Z6.Defs.Sec7
import Z6.Foundations.UniformIntegrability
import Z6.External.Russo
public import Z6.Evolution.GeneratorAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Local estimates for rooted deficit paths -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary877
abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Path (n : ℕ) := Fin n → Finset Site
open Auxiliary839 (cube moved near)
private theorem mem_cube {r : ℕ} {x : Site} :
    x ∈ cube r ↔ ∀ i, |x i| ≤ (r : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩
private theorem cube_le {r s : ℕ} (h : r ≤ s) : cube r ⊆ cube s :=
  fun _ hx => mem_cube.mpr fun i => (mem_cube.mp hx i).trans (Int.ofNat_le.mpr h)

@[expose] noncomputable def window (L n r : ℕ) := cube ((n + 1) * (r + L + 1))

@[expose] def good (L n r : ℕ) (ω : Config) : Prop :=
  ∀ a ∈ window L n r, cluster ω a ⊆ moved a (cube r)
private theorem good_measurable (L n r : ℕ) : MeasurableSet {ω | good L n r ω} := by
  apply measurableSet_setOfPred.mpr
  unfold good
  exact Measurable.forall fun a => Measurable.imp measurable_const
    (Measurable.forall fun b => Measurable.imp ((Bridge.measurable_cluster a).mem) measurable_const)
private theorem cluster_within {L n r s : ℕ} {ω η : Config} (hg : good L n r ω)
    (hη : η ≤ ω) {a : Site} (ha : a ∈ cube s) (hs : s ≤ (n + 1) * (r + L + 1)) :
    cluster η a ⊆ cube (s + r) := by
  intro b hb
  have hc := hg a (cube_le hs ha) (cluster_mono hη a hb)
  change b ∈ (fun t : Site => t + a) '' (cube r : Set Site) at hc
  obtain ⟨t, ht, rfl⟩ := hc
  apply mem_cube.mpr
  intro i
  push_cast
  exact (abs_add_le (t i) (a i)).trans (by linarith [mem_cube.mp ht i, mem_cube.mp ha i])
private theorem near_within {L r : ℕ} {V : Set Site} (hV : V ⊆ cube r) :
    near L V ⊆ cube (r + L) := by
  rintro y ⟨x, hx, hy⟩
  apply mem_cube.mpr
  intro i
  rw [Nat.cast_add]
  calc
    |y i| = |(y - x) i + x i| := by simp
    _ ≤ |(y - x) i| + |x i| := abs_add_le _ _
    _ ≤ _ := by linarith [hy i, mem_cube.mp (hV hx) i]
private theorem rate_contact {L : ℕ} {A B : Set Site}
    (h : mergeRate L A B ≠ 0) : ∃ b ∈ B, b ∈ near L A := by
  by_contra hb
  apply h
  unfold mergeRate
  refine tsum_eq_zero_iff.2 fun a => tsum_eq_zero_iff.2 fun b => ?_
  rw [interaction_eq_ite, ite_eq_right, ENNReal.ofReal_zero]
  intro hi
  exact hb ⟨b, b.2, a, a.2, hi.2⟩

abbrev pathOccurs {n : ℕ} [NeZero n] (η : Config) (A : Path n) :=
  (fun j => (A j : Set Site)) ∈ cycleTuples n η (cluster η 0)

theorem path_in_core {L n r : ℕ} [NeZero n] {ω η : Config} (hg : good L n r ω)
    (hη : η ≤ ω) {A : Path n} (hA : pathOccurs η A)
    (hw : pathWeight L A ≠ 0) (j : Fin n) : A j ⊆ cube (n * (r + L + 1)) := by
  let d := r + L + 1
  have step (i : ℕ) (hi : i < n) : A ⟨i, hi⟩ ⊆ cube ((i + 1) * d) := by
    induction i with
    | zero =>
      intro x hx
      have he : (⟨0, hi⟩ : Fin n) = 0 := Fin.ext (by simp)
      rw [he] at hx
      have hx' : x ∈ cluster η 0 := by rw [← hA.2.2]; exact hx
      have ht : (0 : Site) ∈ cube 0 := mem_cube.mpr (by simp)
      apply cube_le (show 0 + r ≤ (0 + 1) * d by dsimp [d]; omega)
      exact cluster_within hg hη ht (Nat.zero_le _) hx'
    | succ i ih =>
      let l : Fin n := ⟨i, by omega⟩
      have hlast : l ≠ Fin.rev 0 := by
        intro h
        have hh := congrArg Fin.val h
        simp only [l, Fin.val_rev, Fin.val_zero] at hh
        omega
      have hrot : finRotate n l = ⟨i + 1, hi⟩ := by
        rw [finRotate_apply]
        apply Fin.ext
        simpa only [Fin.val_add, Fin.val_one', l, Nat.add_mod_mod] using Nat.mod_eq_of_lt hi
      have hcontact : mergeRate L (A l) (A ⟨i + 1, hi⟩) ≠ 0 := by
        rw [← hrot]
        intro hz
        exact hw (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlast, Finset.mem_univ _⟩) hz)
      obtain ⟨a, ha, hnear⟩ := rate_contact hcontact
      have hnear' := near_within (V := (A l : Set Site)) (ih l.isLt) hnear
      obtain ⟨z, hz⟩ := hA.1 ⟨i+1, hi⟩
      change cluster η z = (A ⟨i+1, hi⟩ : Set Site) at hz
      intro x hx
      have ha' : a ∈ cluster η z := by rw [hz]; exact ha
      have hx' : x ∈ cluster η a := by rw [cluster_eq_of_mem ha', hz]; exact hx
      have hnext : (i + 1) * d + L + r ≤ (i + 1 + 1) * d := by
        rw [Nat.add_mul (i+1) 1, Nat.one_mul]
        dsimp [d]
        omega
      have hs : (i + 1) * d + L ≤ (n + 1) * d :=
        (Nat.le_add_right _ _).trans (hnext.trans (Nat.mul_le_mul_right _ (by omega)))
      exact cube_le hnext (cluster_within hg hη hnear' hs hx')
  exact (step j.val j.isLt).trans (cube_le (Nat.mul_le_mul_right _ (by omega)))

theorem path_within {L n r : ℕ} [NeZero n] {ω η : Config} (hg : good L n r ω)
    (hη : η ≤ ω) {A : Path n} (hA : pathOccurs η A)
    (hw : pathWeight L A ≠ 0) (j : Fin n) : A j ⊆ window L n r :=
  (path_in_core hg hη hA hw j).trans (cube_le (Nat.mul_le_mul_right _ (by omega)))

theorem path_row_eq {n : ℕ} [NeZero n] (L : ℕ) (F : Path n → ℂ) (η : Config) :
    F16.pathSum L n F η (cluster η 0) =
      ∑' A : Path n, if pathOccurs η A then (pathWeight L A).toReal • F A else 0 := by
  classical
  change _ = ∑' A, ({A : Path n | pathOccurs η A} : Set (Path n)).indicator
    (fun A => (pathWeight L A).toReal • F A) A
  rw [← tsum_subtype]
  unfold F16.pathSum finLift
  split
  · rename_i h
    let e : {A : Path n // (fun j => (A j : Set Site)) ∈ cycleTuples n η h.toFinset} ≃
        {A : Path n // pathOccurs η A} :=
      Equiv.subtypeEquivRight fun A => by rw [Set.Finite.coe_toFinset]
    exact e.tsum_eq (fun A => (pathWeight L A.1).toReal • F A.1)
  · rename_i h
    have hempty : IsEmpty {A : Path n // pathOccurs η A} :=
      ⟨fun A => h ((show (A.1 0 : Set Site) = cluster η 0 from A.2.2.2) ▸
        (A.1 0).finite_toSet)⟩
    simp

theorem measurable_path_row {n : ℕ} [NeZero n] (L : ℕ) (F : Path n → ℂ) :
    Measurable (fun η : Config =>
      F16.pathSum L n F η (cluster η 0) / (((cluster η 0).encard : ℝ≥0∞).toReal : ℂ)) := by
  classical
  have h (A : Path n) : MeasurableSet {η | pathOccurs η A} := by
    apply measurableSet_setOfPred.mpr
    refine Measurable.and (Measurable.forall fun j => ?_) (measurable_const.and ?_)
    · apply measurableSet_setOfPred.mp
      change MeasurableSet {η : Config | ∃ x, cluster η x = (A j : Set Site)}
      rw [show {η : Config | ∃ x, cluster η x = (A j : Set Site)} =
        ⋃ x : Site, {η : Config | cluster η x = (A j : Set Site)} by ext η; simp]
      exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
    · apply measurableSet_setOfPred.mp
      simpa only [eq_comm] using measurableSet_cluster_eq 0 (A 0)
  simp_rw [path_row_eq]
  exact (Measurable.tsum fun A => measurable_const.indicator (h A)).div
    (Complex.continuous_ofReal.measurable.comp
      (ENNReal.measurable_toReal.comp measurable_encard_cluster))
private theorem path_weight_le {L n : ℕ} [NeZero n] (hL : 1 ≤ L) {A : Path n}
    {Q : Finset Site} (hQ : 1 ≤ Q.card) (hA : ∀ j, A j ⊆ Q) :
    (pathWeight L A).toReal ≤ (Q.card : ℝ)^n := by
  have hrate (j : Fin n) : mergeRate L (A j) (A (finRotate n j)) ≤ (Q.card : ℝ≥0∞) :=
    (Auxiliary243.mergeRate_le_card hL _ _).trans (by exact_mod_cast Finset.card_le_card (hA j))
  have hprod : pathWeight L A ≤ (Q.card : ℝ≥0∞)^n := by
    unfold pathWeight
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase (Fin.rev (0 : Fin n)), (Q.card : ℝ≥0∞) :=
        Finset.prod_le_prod fun j _ => hrate j
      _ ≤ ∏ _j : Fin n, (Q.card : ℝ≥0∞) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset _ _) fun _ _ _ => by
          exact_mod_cast hQ
      _ = _ := by simp
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (by finiteness) hprod

theorem path_row_bound {L n r : ℕ} [NeZero n] (hL : 1 ≤ L) {ω η : Config}
    (hg : good L n r ω) (hη : η ≤ ω) (F : Path n → ℂ) {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hF : ∀ (Q : Finset Site) (A : Path n), (∀ j, A j ⊆ Q) → ‖F A‖ ≤ C * (Q.card : ℝ)^p) :
    ‖F16.pathSum L n F η (cluster η 0) / (((cluster η 0).encard : ℝ≥0∞).toReal : ℂ)‖ ≤
      C * ((window L n r).card : ℝ)^(n+n+p) := by
  classical
  let Q := window L n r
  have h0 : (0 : Site) ∈ Q := mem_cube.mpr (fun i => by
    change |(0 : ℤ)| ≤ _
    simp only [abs_zero]
    positivity)
  have hQ := Finset.card_pos.mpr ⟨0, h0⟩
  let S : Finset (Path n) :=
    Fintype.piFinset fun _ : Fin n => Q.image (fun x => (Auxiliary45.finiteCluster x η).getD ∅)
  let term (A : Path n) := if pathOccurs η A then (pathWeight L A).toReal • F A else 0
  have hsz : S.card ≤ Q.card^n := by
    simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left Finset.card_image_le _
  have hS (A : Path n) (hA : pathOccurs η A) (hW : pathWeight L A ≠ 0) : A ∈ S := by
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨x, hx⟩ := hA.1 j
    change cluster η x = (A j : Set Site) at hx
    have hx' : x ∈ (A j : Set Site) := hx ▸ mem_cluster_self _ _
    refine Finset.mem_image.mpr ⟨x, path_within hg hη hA hW j hx', ?_⟩
    have hf : (cluster η x).Finite := hx ▸ (A j).finite_toSet
    simp only [Auxiliary45.finiteCluster, dite_eq_left hf, Option.getD_some]
    exact Finset.coe_injective (hf.coe_toFinset.trans hx)
  have hzero (A : Path n) (hA : A ∉ S) : term A = 0 := by
    by_cases h : pathOccurs η A
    · have hz : pathWeight L A = 0 := not_not.mp (fun hn => hA (hS A h hn))
      simp [term, h, hz]
    · exact ite_eq_right h
  have ht (A : Path n) : ‖term A‖ ≤ C * (Q.card : ℝ)^(n+p) := by
    by_cases hA : pathOccurs η A
    · by_cases hW : pathWeight L A = 0
      · simp [term, hA, hW, mul_nonneg hC]
      rw [show term A = _ from ite_eq_left hA, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg, pow_add]
      have hs := path_within hg hη hA hW
      calc
        _ ≤ (Q.card : ℝ)^n * (C * (Q.card : ℝ)^p) :=
          mul_le_mul (path_weight_le hL hQ hs) (hF Q A hs) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · simp [term, hA, mul_nonneg hC]
  have hdenom : ‖(((cluster η 0).encard : ℝ≥0∞).toReal : ℂ)‖⁻¹ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hf : (cluster η 0).Finite
    · have hn : 1 ≤ hf.toFinset.card := Finset.card_pos.mpr
        ⟨0, hf.mem_toFinset.mpr (mem_cluster_self _ _)⟩
      rw [hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    · rw [Set.encard_eq_top_iff.mpr hf]
      simp
  rw [norm_div, div_eq_mul_inv, path_row_eq]
  change ‖∑' A, term A‖ * _ ≤ _
  rw [tsum_eq_sum hzero]
  calc
    _ ≤ ‖∑ A ∈ S, term A‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)
    _ ≤ (S.card : ℝ) * (C * (Q.card : ℝ)^(n+p)) := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := S) (fun A _ => ht A)
    _ ≤ (Q.card : ℝ)^n * (C * (Q.card : ℝ)^(n+p)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsz) (by positivity)
    _ = _ := by rw [pow_add, pow_add]; ring
private theorem cube_card (r : ℕ) : (cube r).card = (2*r+1)^6 := by
  change (Finset.Icc (fun _ : Fin 6 => -(r : ℤ)) (fun _ : Fin 6 => (r : ℤ))).card = _
  rw [Pi.card_Icc]
  simp only [Int.card_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private def outside (r : ℕ) (x : Site) : Set Config :=
  {ω | ¬ cluster ω x ⊆ moved x (cube r)}
private theorem outside_measurable (r : ℕ) (x : Site) : MeasurableSet (outside r x) := by
  apply measurableSet_setOfPred.mpr
  exact (Measurable.forall fun _ => Measurable.imp (Bridge.measurable_cluster x).mem
    measurable_const).not
private theorem outside_prob (L : ℕ) (β : ℝ≥0) (r : ℕ) (x : Site) :
    percolationMeasure L β (outside r x) ≤
      percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (r : ℝ) ≤ ‖y‖} := by
  have hpre : (shiftConfig x) ⁻¹' (outside r x) = outside r 0 := by
    ext ω
    change (¬ cluster (shiftConfig x ω) x ⊆ moved x (cube r)) ↔
      (¬ cluster ω 0 ⊆ moved 0 (cube r))
    have h := cluster_shiftConfig x ω (0 : Site)
    simp only [zero_add] at h
    rw [h]
    change (¬ (· + x) '' cluster ω 0 ⊆ (· + x) '' (cube r : Set Site)) ↔
      (¬ cluster ω 0 ⊆ (· + (0 : Site)) '' (cube r : Set Site))
    rw [Set.image_subset_image_iff (add_left_injective x)]
    simp
  rw [← (measurePreserving_shiftConfig L β x).measure_preimage
    (outside_measurable r x).nullMeasurableSet, hpre]
  apply measure_mono
  intro ω hω
  have hf : ¬ cluster ω 0 ⊆ (cube r : Set Site) := by simpa [outside, moved] using hω
  obtain ⟨y, hy, hfar⟩ := Set.not_subset.mp hf
  obtain ⟨i, hi⟩ := not_forall.mp ((not_congr mem_cube).mp hfar)
  refine ⟨y, hy, le_trans ?_ (norm_le_pi_norm _ i)⟩
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast le_of_lt (lt_of_not_ge hi)
private theorem window_bad {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    ∃ a > 0, ∃ C ≥ 0, ∀ r,
      percolationMeasure L β {ω | ¬ good L n r ω} ≤
        ((window L n r).card : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-(a*r))) := by
  obtain ⟨a, ha, C, hc⟩ := (subcritical_uniform_integrability hL hβ).1
  refine ⟨a, ha, max C 0, le_max_right _ _, fun r => ?_⟩
  have he : {ω | ¬ good L n r ω} = ⋃ x ∈ window L n r, outside r x := by
    ext ω
    simp [good, outside, not_forall]
  rw [he]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ window L n r, ENNReal.ofReal (max C 0 * Real.exp (-(a*r))) :=
      Finset.sum_le_sum fun x _ => (outside_prob L β r x).trans
        (((hc β le_rfl).2.2 r).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)))
    _ = _ := by simp

private noncomputable def radiusBound (L n p : ℕ) (ω : Config) : ℝ≥0∞ :=
  ((window L n 0).card : ℝ≥0∞)^p +
    ∑' r : ℕ, {η | ¬ good L n r η}.indicator
      (fun _ => ((window L n (r+1)).card : ℝ≥0∞)^p) ω
private theorem measurable_bad (L n r : ℕ) : MeasurableSet {ω | ¬ good L n r ω} :=
  (good_measurable L n r).compl
private theorem radiusBound_measurable (L n p : ℕ) : Measurable (radiusBound L n p) := by
  unfold radiusBound
  let f (r : ℕ) (ω : Config) := {η | ¬ good L n r η}.indicator
    (fun _ => ((window L n (r+1)).card : ℝ≥0∞)^p) ω
  have hf : Measurable (fun ω => ∑' r, f r ω) := Measurable.tsum fun r =>
    measurable_const.indicator (measurable_bad L n r)
  exact (measurable_const (a := ((window L n 0).card : ℝ≥0∞)^p)).add hf
private theorem card_bound_integral {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n p : ℕ) :
    let μ := percolationMeasure L β
    (∀ᵐ ω ∂μ, ∃ r, good L n r ω) ∧
      ∫⁻ ω, radiusBound L n p ω ∂μ < ⊤ := by
  classical
  intro μ
  obtain ⟨a, ha, C, hC, hb⟩ := window_bad hL hβ n
  have hs (p : ℕ) : (∑' r, ((window L n (r+1)).card : ℝ≥0∞)^p *
      μ {ω | ¬ good L n r ω}) < ⊤ := by
    let B : ℝ := 2 * (n+1) * (L+3) + 1
    let q := 6*(p+1)
    let f (r : ℕ) : ℝ := (C * B^q) * (((r : ℝ)+1)^q * Real.exp (-(a*r)))
    have hf₀ := (Real.summable_pow_mul_exp_neg_nat_mul q ha).comp_injective Nat.succ_injective
    have hf : Summable f := by
      convert hf₀.mul_left (C * B^q * Real.exp a) using 1
      funext r
      simp only [f, Function.comp_apply, Nat.cast_succ]
      rw [show -a * ((r : ℝ)+1) = -(a*r) - a by ring, Real.exp_sub]
      field_simp
    have hfn (r : ℕ) : 0 ≤ f r := by dsimp [f, B]; positivity
    refine lt_of_le_of_lt (b := ∑' r, ENNReal.ofReal (f r)) ?_ ?_
    · refine tsum_le_tsum fun r => ?_
      have hQr : (window L n r).card ≤ (window L n (r+1)).card :=
        Finset.card_le_card (cube_le (Nat.mul_le_mul_left _ (by omega)))
      have hg : ((window L n (r+1)).card : ℝ)^(p+1) ≤ (B*((r : ℝ)+1))^q := by
        rw [window, cube_card, Nat.cast_pow, ← pow_mul]
        apply pow_le_pow_left₀ (by positivity)
        dsimp [B]
        push_cast
        nlinarith [show 0 ≤ (2 * (n+1) * (L+2) * r : ℝ) by positivity]
      calc
        _ ≤ ((window L n (r+1)).card : ℝ≥0∞)^(p+1) *
              ENNReal.ofReal (C * Real.exp (-(a*r))) := by
          rw [pow_succ, mul_assoc]
          exact mul_le_mul' le_rfl ((hb r).trans (mul_le_mul'
            (show ((window L n r).card : ℝ≥0∞) ≤ (window L n (r+1)).card by exact_mod_cast hQr) le_rfl))
        _ = ENNReal.ofReal (((window L n (r+1)).card : ℝ)^(p+1) * (C * Real.exp (-(a*r)))) := by
          rw [ENNReal.ofReal_mul (p := ((window L n (r+1)).card : ℝ)^(p+1)) (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          simpa only [f, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_right hg (show 0 ≤ C * Real.exp (-(a*r)) by positivity)
    · rw [← ENNReal.ofReal_tsum_of_nonneg hfn hf]
      exact ENNReal.ofReal_lt_top
  constructor
  · rw [ae_iff]
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (by simpa using (hs 0).ne))
    exact fun r => measure_mono fun _ h hr => h ⟨r, hr⟩
  · unfold radiusBound
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_tsum fun r => (measurable_const.indicator (measurable_bad L n r)).aemeasurable]
    simp_rw [lintegral_indicator_const (measurable_bad L n _)]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _), hs p⟩
private theorem good_with_bound {L n : ℕ} {ω : Config}
    (hω : ∃ r, good L n r ω) (p : ℕ) :
    ∃ r, good L n r ω ∧ (((window L n r).card : ℝ≥0∞)^p ≤ radiusBound L n p ω) := by
  refine ⟨Nat.find hω, Nat.find_spec hω, ?_⟩
  unfold radiusBound
  rcases he : Nat.find hω with _ | r
  · exact self_le_add_right ..
  · have hr : ¬ good L n r ω := Nat.find_min hω (by omega)
    refine le_add_left ((le_tsum (fun j : ℕ => {η | ¬ good L n j η}.indicator
      (fun _ => ((window L n (j+1)).card : ℝ≥0∞)^p) ω) r).trans_eq' ?_)
    exact Set.indicator_of_mem hr _

theorem integrable_path_row {L n : ℕ} [NeZero n] (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Path n → ℂ) {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hF : ∀ (Q : Finset Site) (A : Path n), (∀ j, A j ⊆ Q) → ‖F A‖ ≤ C * (Q.card : ℝ)^p) :
    Integrable
      (fun η => F16.pathSum L n F η (cluster η 0) /
        (((cluster η 0).encard : ℝ≥0∞).toReal : ℂ)) (percolationMeasure L β) := by
  obtain ⟨hg, hI⟩ := card_bound_integral hL hβ n (n+n+p)
  have hm := radiusBound_measurable L n (n+n+p)
  apply ((integrable_toReal_of_lintegral_ne_top hm.aemeasurable hI.ne).const_mul C).mono'
    (measurable_path_row L F).aestronglyMeasurable
  filter_upwards [hg, ae_lt_top hm hI.ne] with ω hω htop
  obtain ⟨r, hr, hb⟩ := good_with_bound hω (n+n+p)
  have hi := ENNReal.toReal_mono htop.ne hb
  simp only [ENNReal.toReal_pow, ENNReal.toReal_natCast] at hi
  exact (path_row_bound hL hr le_rfl F hC p hF).trans (mul_le_mul_of_nonneg_left hi hC)
open Auxiliary839 (cut cut_le thin thin_le)
open PercLib.Probability (prodBernoulli)

/-- Uniform convergence of free-window means for polynomially bounded observables
which agree once the window contains the exploration in a dominating configuration. -/
theorem cutoff_means_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {L : ℕ} (hL : 1 ≤ L) {c : ℝ≥0} (hc0 : 0 < c) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (n p : ℕ) {C : ℝ} (hC : 0 ≤ C) (f : Config → E) (fD : Finset Site → Config → E)
    (hm : Measurable f) (hmD : ∀ D, Measurable (fD D))
    (hbound : ∀ {r σ η}, good L n r σ → η ≤ σ → ‖f η‖ ≤ C * ((window L n r).card : ℝ)^p)
    (hboundD : ∀ D {r σ η}, good L n r σ → η ≤ σ →
      ‖fD D η‖ ≤ C * ((window L n r).card : ℝ)^p)
    (hEq : ∀ {D r σ η}, good L n r σ → η ≤ σ → window L n r ⊆ D → fD D η = f η) :
    TendstoUniformlyOn (fun D b => ∫ η, fD D η ∂percolationMeasure L b.toNNReal)
      (fun b : ℝ => ∫ η, f η ∂percolationMeasure L b.toNNReal) atTop (Icc 0 (c : ℝ)) := by
  classical
  let μ := percolationMeasure L c
  let M (σ : Config) := C * (radiusBound L n p σ).toReal
  let B (D : Finset Site) (σ : Config) :=
    if ∃ r, good L n r σ ∧ window L n r ⊆ D then 0 else 2 * M σ
  have hMeasM : Measurable M :=
    (ENNReal.measurable_toReal.comp (radiusBound_measurable L n p)).const_mul _
  have hpos (σ : Config) : 0 ≤ M σ := mul_nonneg hC ENNReal.toReal_nonneg
  obtain ⟨hGood, hfin⟩ := card_bound_integral hL hc n p
  have hM : Integrable M μ :=
    (integrable_toReal_of_lintegral_ne_top (radiusBound_measurable L n p).aemeasurable hfin.ne).const_mul C
  have hMeasB (D : Finset Site) : Measurable (B D) :=
    Measurable.ite (measurableSet_setOfPred.mpr (Measurable.exists fun r =>
      (measurableSet_setOfPred.mp (good_measurable L n r)).and measurable_const))
      measurable_const (hMeasM.const_mul _)
  have hBD (D : Finset Site) (σ : Config) : ‖B D σ‖ ≤ 2*M σ := by
    unfold B
    split
    · simpa using mul_nonneg zero_le_two (hpos σ)
    · rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (hpos σ))]
  have hBI (D : Finset Site) : Integrable (B D) μ :=
    (hM.const_mul 2).mono' (hMeasB D).aestronglyMeasurable (ae_of_all _ (hBD D))
  have hlim : Tendsto (fun D => ∫ σ, B D σ ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := Config) (μ := μ) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun σ => 2*M σ)
      (Eventually.of_forall fun D => (hMeasB D).aestronglyMeasurable)
      (Eventually.of_forall fun D => ae_of_all _ (hBD D)) (hM.const_mul 2)
    filter_upwards [hGood] with σ ⟨r, hr⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (window L n r)] with D hD
    exact (ite_eq_left (Exists.intro r ⟨hr,hD⟩)).symm
  have hR : ∀ᵐ σ ∂μ, ∃ r, good L n r σ ∧
      ((window L n r).card : ℝ)^p ≤ (radiusBound L n p σ).toReal := by
    filter_upwards [hGood, ae_lt_top (radiusBound_measurable L n p) hfin.ne] with σ hσ hfinσ
    obtain ⟨r, hr, hr'⟩ := good_with_bound hσ p
    exact ⟨r, hr, by simpa only [ENNReal.toReal_pow, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono hfinσ.ne hr'⟩
  obtain ⟨q, _, _, _, hq⟩ := Auxiliary839.parameter_curve hL 0 c (by exact_mod_cast hc0)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with D hD b hb
  obtain ⟨hqI, hq_eq⟩ := hq b (by simpa using hb)
  let s : unitInterval := ⟨q b,hqI⟩
  let ν := prodBernoulli (fun _ : Bond => s)
  have hmp := Auxiliary839.thin_law L c b.toNNReal s (by simpa [s] using hq_eq)
  let η (p : Config × Set Bond) := thin p.1 p.2
  have hη (p : Config × Set Bond) : η p ≤ p.1 := thin_le _ _
  have hbAE := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hR
  have hbn : ∀ᵐ p ∂μ.prod ν, ‖fD D (η p)‖ ≤ M p.1 ∧ ‖f (η p)‖ ≤ M p.1 := by
    filter_upwards [hbAE] with a ⟨r, hr, hr'⟩
    exact ⟨(hboundD D hr (hη a)).trans (mul_le_mul_of_nonneg_left hr' hC),
      (hbound hr (hη a)).trans (mul_le_mul_of_nonneg_left hr' hC)⟩
  have hi := (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable hM
  have h₁ : Integrable (fun a => fD D (η a)) (μ.prod ν) :=
    hi.mono' ((hmD D).comp hmp.measurable).aestronglyMeasurable (hbn.mono fun _ h => h.1)
  have h₂ : Integrable (fun a => f (η a)) (μ.prod ν) :=
    hi.mono' (hm.comp hmp.measurable).aestronglyMeasurable (hbn.mono fun _ h => h.2)
  rw [dist_comm, dist_eq_norm, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmD D).aestronglyMeasurable, integral_map hmp.measurable.aemeasurable
      hm.aestronglyMeasurable]
  change ‖(∫ a, fD D (η a) ∂μ.prod ν) - (∫ a, f (η a) ∂μ.prod ν)‖ < ε
  rw [← integral_sub h₁ h₂]
  have hdiff : ∀ᵐ a ∂μ.prod ν, ‖fD D (η a) - f (η a)‖ ≤ B D a.1 := by
    filter_upwards [hbn] with a ha
    unfold B
    split
    · rename_i he
      obtain ⟨r, hr, hDr⟩ := he
      rw [hEq hr (hη a) hDr, sub_self, norm_zero]
    · exact (norm_sub_le ..).trans ((add_le_add ha.1 ha.2).trans_eq (two_mul _).symm)
  refine (norm_integral_le_of_norm_le
    ((measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable (hBI D)) hdiff).trans_lt ?_
  have hfsty := integral_map (μ := μ.prod ν)
    (measurable_fst : Measurable (Prod.fst : Config × Set Bond → Config)).aemeasurable
    (hMeasB D).aestronglyMeasurable
  rw [(measurePreserving_fst (μ := μ) (ν := ν)).map_eq] at hfsty
  exact hfsty ▸ hD

theorem tuple_exterior_conditioning (L : ℕ) (β : ℝ≥0) {n : ℕ}
    (A : Path n) (x : Fin n → Site) (hx : ∀ j, x j ∈ A j) (f : Config → ℂ)
    (hf : Measurable f) :
    let U := pathUnion A
    let E : Set Config := ⋂ j, {ω | cluster ω (x j) = (A j : Set Site)}
    (∫ ω in E, f (closeAt U ω) ∂percolationMeasure L β) =
      ((percolationMeasure L β) E).toReal •
        ∫ ω, f (closeAt U ω) ∂percolationMeasure L β := by
  intro U E
  let μ := percolationMeasure L β
  let T := Auxiliary150.touching U
  have hE : MeasurableSet E := MeasurableSet.iInter fun j => measurableSet_cluster_eq (x j) _
  have hdE : Auxiliary150.determined T E := by
    intro ω η hag
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun j => Auxiliary59.cluster_eq_of_agree_touching (A j) (x j) (hx j) ω η ?_
    rintro e ⟨a, ha, he⟩
    exact hag e ⟨a, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩, he⟩
  have hmap : (μ.restrict E).map (closeAt U) = μ E • μ.map (closeAt U) := by
    ext S hS
    rw [Measure.map_apply (measurable_closeAt U) hS, smul_apply,
      Measure.map_apply (measurable_closeAt U) hS,
      Measure.restrict_apply (hS.preimage (measurable_closeAt U)), inter_comm, smul_eq_mul]
    rw [show μ = bernoulliPi (percolationProfile L β) from percolationMeasure_eq_bernoulliPi L β]
    apply Auxiliary150.bernoulli_inter _ disjoint_compl_right hE (hS.preimage (measurable_closeAt U)) hdE
    intro ω η hag
    have h : closeAt U ω = closeAt U η := by
      funext e
      by_cases he : e ∈ T
      · simp only [closeAt, (show ∃ a ∈ U, a ∈ e.1 from he), ite_true]
      · simpa only [closeAt, (show ¬ ∃ a ∈ U, a ∈ e.1 from he), ite_false] using hag e he
    simp only [Set.mem_preimage, h]
  rw [← integral_map (measurable_closeAt U).aemeasurable hf.aestronglyMeasurable, hmap,
    integral_smul_measure, integral_map (measurable_closeAt U).aemeasurable hf.aestronglyMeasurable]
open PercLib.Probability.FiniteProfile
/-- Projection onto a finite family of distinct bonds gives the finite expectation polynomial. -/
theorem finite_projection_expectation {I : Type*} [Fintype I] (e : I ↪ Bond)
    (L : ℕ) (b : ℝ) (hb : 0 ≤ b) (f : (I → Bool) → ℝ) :
    (∫ ω, f (ω ∘ e) ∂percolationMeasure L b.toNNReal) =
      expectation (fun i => 1 - Real.exp (-b * bondRate L (e i))) f := by
  let p (i : I) := percolationProfile L b.toNNReal (e i)
  have hr : Measurable (fun (ω : Config) => ω ∘ e) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hm : Measurable f := Measurable.of_discrete
  have hproj : (percolationMeasure L b.toNNReal).map (fun ω => ω ∘ e) = bernoulliPi p := by
    rw [percolationMeasure_eq_bernoulliPi, bernoulliPi, bernoulliPi]
    exact Measure.map_infinitePi_infinitePi_of_inj e.injective
  have he (ω : I → Bool) : toSet ω = openSetEquiv I ω := by
    ext i
    exact (mem_openSetEquiv ω i).symm
  rw [← integral_map hr.aemeasurable hm.aestronglyMeasurable, hproj]
  calc
    _ = ∫ s, f ((openSetEquiv I).symm s) ∂prodBernoulli p := by
      simpa only [MeasurableEquiv.symm_apply_apply] using
        MeasurePreserving.integral_comp'
          (f := openSetEquiv I) ⟨(openSetEquiv I).measurable, map_openSetEquiv_bernoulliPi p⟩
          (fun s => f ((openSetEquiv I).symm s))
    _ = expectation (fun i => 1 - Real.exp (-b * bondRate L (e i))) f := by
      rw [integral_prodBernoulli_eq_expectation]
      simp only [he, MeasurableEquiv.symm_apply_apply, p, coe_percolationProfile, Real.coe_toNNReal _ hb, neg_mul]

def windowEmbedding {V : Type*} {D : Finset Site} (ρ : V ≃ D) : V ↪ Site :=
  ⟨fun x => (ρ x : Site), Subtype.val_injective.comp ρ.injective⟩

def windowBond {V : Type*} {D : Finset Site} (ρ : V ≃ D) : Auxiliary27.Bond V ↪ Bond where
  toFun e := ⟨Sym2.map (windowEmbedding ρ) e.1,
    fun h => e.2 ((Sym2.isDiag_map (windowEmbedding ρ).injective).mp h)⟩
  inj' := fun _ _ h =>
    Subtype.ext (Sym2.map.injective (windowEmbedding ρ).injective (congrArg Subtype.val h))
theorem windowBond_rate {V : Type*} {D : Finset Site} (L : ℕ) (ρ : V ≃ D) (e : Auxiliary27.Bond V) :
    bondRate L (windowBond ρ e) = Auxiliary2965.restrictedRate L ρ e.1 := by
  rcases e with ⟨e, h⟩
  induction e using Sym2.ind with
  | _ x y => exact (Bridge.coe_boxKernel_mk L _ _).symm
theorem window_cluster {V : Type*} {D : Finset Site} (ρ : V ≃ D) (ω : Config) (x : V) :
    cluster (cut D ω) (windowEmbedding ρ x) =
      windowEmbedding ρ '' {y : V | Auxiliary27.components (ω ∘ windowBond ρ) x y} := by
  classical
  ext z
  constructor
  · intro h
    change Relation.ReflTransGen _ _ _ at h
    induction h with
    | refl => exact ⟨x, (Auxiliary27.components_iff _ _ _).mpr .refl, rfl⟩
    | @tail a b _ h ih =>
      obtain ⟨y, hy, rfl⟩ := ih
      obtain ⟨hne, ho⟩ := h
      have hb : b ∈ D := by
        by_contra hn
        have hn' : ¬ ∀ z ∈ s(windowEmbedding ρ y, b), z ∈ (D : Set Site) :=
          fun he => hn (he b (Sym2.mem_mk_right _ _))
        exact Bool.false_ne_true (by simpa only [cut, hn', ite_false] using ho)
      let u := ρ.symm ⟨b, hb⟩
      have hub : windowEmbedding ρ u = b := congrArg Subtype.val (ρ.apply_symm_apply _)
      have hnd : ¬ (s(y, u)).IsDiag := Sym2.mk_isDiag_iff.not.mpr fun he =>
        hne ((congrArg (windowEmbedding ρ) he).trans hub)
      refine ⟨u, (Auxiliary27.components_iff _ _ _).mpr
        (((Auxiliary27.components_iff _ _ _).mp hy).tail ⟨hnd, ?_⟩), hub⟩
      have hh : ∀ a ∈ s(windowEmbedding ρ y, b), a ∈ (D : Set Site) := by
        intro a ha
        rcases Sym2.mem_iff.mp ha with rfl | rfl
        exacts [(ρ y).2, hb]
      change (if (∀ a ∈ s(windowEmbedding ρ y,b), a ∈ (D : Set Site)) then
        ω ⟨s(windowEmbedding ρ y,b), _⟩ else false) = true at ho
      rw [ite_eq_left hh] at ho
      change ω (windowBond ρ ⟨s(y,u),hnd⟩) = true
      convert ho using 2
      apply Subtype.ext
      exact congrArg (fun z => s(windowEmbedding ρ y,z)) hub
  · rintro ⟨y, hy, rfl⟩
    change Relation.ReflTransGen _ (windowEmbedding ρ x) (windowEmbedding ρ y)
    refine Relation.ReflTransGen.lift (windowEmbedding ρ) ?_ x y ((Auxiliary27.components_iff _ _ _).mp hy)
    intro a b hab
    obtain ⟨hne, ho⟩ := hab
    refine ⟨fun h => hne (Sym2.mk_isDiag_iff.mpr ((windowEmbedding ρ).injective h)), ?_⟩
    have hh : ∀ z ∈ s(windowEmbedding ρ a, windowEmbedding ρ b), z ∈ (D : Set Site) := by
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      exacts [(ρ a).2, (ρ b).2]
    let e := windowBond ρ ⟨s(a,b), hne⟩
    change (if (∀ z ∈ s(windowEmbedding ρ a, windowEmbedding ρ b), z ∈ (D : Set Site))
      then ω e else false) = true
    rwa [ite_eq_left hh]
open Classical in
@[expose] noncomputable def windowPartition {V : Type*} [Fintype V] [DecidableEq V]
    {D : Finset Site} (ρ : V ≃ D) (ω : Config) : Finset (Finset Site) :=
  (Auxiliary27.partition (ω ∘ windowBond ρ)).map ⟨_, Finset.map_injective (windowEmbedding ρ)⟩
theorem windowPartition_mem {V : Type*} [Fintype V] [DecidableEq V] {D : Finset Site}
    (ρ : V ≃ D) (ω : Config) (A : Finset Site) :
    A ∈ windowPartition ρ ω ↔ ∃ x ∈ D, cluster (cut D ω) x = (A : Set Site) := by
  classical
  let B (x : V) := (Finset.univ.filter fun y => Auxiliary27.components (ω ∘ windowBond ρ) x y).map
    (windowEmbedding ρ)
  have hB (x : V) : (B x : Set Site) = cluster (cut D ω) (windowEmbedding ρ x) := by
    rw [window_cluster]
    ext a
    simp [B]
  constructor
  · intro h
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨_, (ρ x).2, (hB x).symm⟩
  · rintro ⟨x, hx, hA⟩
    let x' := ρ.symm ⟨x, hx⟩
    have he : B x' = A := Finset.coe_injective ((hB x').trans
      ((congrArg (cluster (cut D ω) ∘ Subtype.val) (ρ.apply_symm_apply _)).trans hA))
    exact Finset.mem_map.mpr ⟨_, Finset.mem_image.mpr ⟨x', Finset.mem_univ _, rfl⟩, he⟩
theorem windowPartition_ok {V : Type*} [Fintype V] [DecidableEq V] {D : Finset Site}
    (ρ : V ≃ D) (ω : Config) :
    (∀ A ∈ windowPartition ρ ω, A.Nonempty) ∧
      ∀ A ∈ windowPartition ρ ω, ∀ B ∈ windowPartition ρ ω, A ≠ B → Disjoint A B := by
  constructor
  · intro A h
    obtain ⟨x, _, hx⟩ := (windowPartition_mem ρ ω A).mp h
    exact ⟨x, by rw [← Finset.mem_coe, ← hx]; exact mem_cluster_self _ _⟩
  · intro A hA B hB hne
    obtain ⟨x, _, hx⟩ := (windowPartition_mem ρ ω A).mp hA
    obtain ⟨y, _, hy⟩ := (windowPartition_mem ρ ω B).mp hB
    exact Finset.disjoint_left.mpr fun z hz hz' => hne (Finset.coe_injective
      (hx.symm.trans ((cluster_eq_of_mem (hx.symm ▸ (show z ∈ (A : Set Site) from hz))).symm.trans
        ((cluster_eq_of_mem (hy.symm ▸ (show z ∈ (B : Set Site) from hz'))).trans hy))))
theorem window_pair_rate {V : Type*} {D : Finset Site} (L : ℕ) (ρ : V ≃ D) (A B : Finset V) :
    let e := windowEmbedding ρ
    (mergeRate L (A.map e : Finset Site) (B.map e : Finset Site)).toReal =
      ∑ a ∈ A, ∑ b ∈ B, Auxiliary2965.restrictedRate L ρ s(a, b) := by
  intro e
  have h := Finset.tsum_subtype (B.map e)
    (fun y => ENNReal.ofReal (attachWeight L (A.map e) y))
  rw [congrArg ENNReal.toReal ((Auxiliary49.mergeRate_finite_left L (A.map e) _).trans h),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (attachWeight_nonneg L _ _), attachWeight, Finset.sum_map,
    Auxiliary2965.restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk]
  exact Finset.sum_comm
theorem finite_projection_derivative {I : Type*} [Fintype I] (e : I ↪ Bond)
    (L : ℕ) (b : ℝ) (hb : 0 ≤ b) (f : (I → Bool) → ℝ) (d : ℝ)
    (h : HasDerivAt (fun t => expectation (fun i => 1 - Real.exp (-t * bondRate L (e i))) f) d b) :
    HasDerivWithinAt (fun t => ∫ ω, f (ω ∘ e) ∂percolationMeasure L t.toNNReal) d (Ici 0) b :=
  h.hasDerivWithinAt.congr (fun _ ht => finite_projection_expectation e L _ ht f)
    (finite_projection_expectation e L b hb f)
theorem window_generator.{u}
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    {V : Type u} [Fintype V] [DecidableEq V] {D : Finset Site} (ρ : V ≃ D)
    (L : ℕ) (f : Finset (Finset Site) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let G (π : Finset (Finset Site)) := (1 / 2 : ℝ) * ∑ p ∈ π.offDiag,
      (mergeRate L p.1 p.2).toReal * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivWithinAt (fun b => ∫ ω, f (windowPartition ρ ω) ∂percolationMeasure L b.toNNReal)
      (∫ ω, G (windowPartition ρ ω) ∂percolationMeasure L t.toNNReal) (Ici 0) t := by
  classical
  intro G
  let e := windowEmbedding ρ
  let m : Finset V ↪ Finset Site := ⟨_, Finset.map_injective e⟩
  let fV (π : Finset (Finset V)) := f (π.map m)
  let J := Auxiliary2965.restrictedRate L ρ
  have hG (π : Finset (Finset V)) : G (π.map m) = (1 / 2 : ℝ) * ∑ p ∈ π.offDiag,
      (∑ a ∈ p.1, ∑ b ∈ p.2, J s(a,b)) *
        (fV (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - fV π) := by
    apply congrArg ((1 / 2 : ℝ) * ·)
    refine (Finset.sum_bij (fun p _ => (m p.1, m p.2)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      simpa [Finset.mem_offDiag, m.injective.eq_iff] using hp
    · intro p hp q hq he
      exact Prod.ext (m.injective (congrArg Prod.fst he)) (m.injective (congrArg Prod.snd he))
    · rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb,hn⟩ := Finset.mem_offDiag.mp hp
      obtain ⟨a,ha',he⟩ := Finset.mem_map.mp ha
      obtain ⟨b,hb',hf⟩ := Finset.mem_map.mp hb
      refine ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha',hb',fun h => hn (he ▸ hf ▸ congrArg m h)⟩, ?_⟩
      exact Prod.ext he hf
    · intro p hp
      rw [← window_pair_rate L ρ]
      simp only [fV, Finset.map_insert, Finset.map_union, Finset.map_erase, m, Function.Embedding.coeFn_mk, e]
  have h := h_merger_generator_deriv V inferInstance inferInstance J (fun _ => NNReal.coe_nonneg _) fV t ht
  simp only [← Auxiliary27.partition_eq_draft, ← hG] at h
  let g (ω : Auxiliary27.Bond V → Bool) := G ((Auxiliary27.partition ω).map m)
  let q (b : ℝ) (i : Auxiliary27.Bond V) := 1 - Real.exp (-b * bondRate L (windowBond ρ i))
  have hs : HasDerivAt (fun b => expectation (q b) (fun ω => fV (Auxiliary27.partition ω))) (expectation (q t) g) t := by
    let VBool := Auxiliary27.Bond V → Bool
    let B : Fintype VBool := inferInstance
    have hu (a : Fintype VBool) : @Finset.univ VBool a = @Finset.univ VBool B :=
      congrArg (fun A => @Finset.univ VBool A) (Subsingleton.elim _ _)
    have hw (b : ℝ) (ω : Auxiliary27.Bond V → Bool) (a : ℝ) : a * weight (q b) ω =
        (∏ i, if ω i = true then 1 - Real.exp (-(b * J i.1)) else Real.exp (-(b * J i.1))) * a := by
      rw [mul_comm a]
      simp only [weight, q, windowBond_rate, sub_sub_cancel, neg_mul, J]
    simpa only [expectation, hw, g, hu] using h
  rw [← finite_projection_expectation (windowBond ρ) L t ht g] at hs
  exact finite_projection_derivative (windowBond ρ) L t ht _ _ hs
/-- Transfer a joint limit of finite-volume slopes to the limit of their primitives. -/
theorem cutoff_derivative_limit {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter ι) [l.NeBot] {S : Set ℝ} (hS : Convex ℝ S) {b : ℝ} (hb : b ∈ S)
    (f df : ι → ℝ → E) (F : ℝ → E) (d : E)
    (hf : ∀ i t, t ∈ S → HasDerivWithinAt (f i) (df i t) S t)
    (hlim : ∀ t ∈ S, Tendsto (fun i => f i t) l (𝓝 (F t)))
    (hdf : Tendsto (fun a : ι × ℝ => df a.1 a.2) (l ×ˢ 𝓝[S] b) (𝓝 d)) :
    HasDerivWithinAt F d S b := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨I, hI, U, hU, hIU⟩ := Filter.mem_prod_iff.mp (Metric.tendsto_nhds.mp hdf ε hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let V := Metric.ball b δ ∩ S
  have hbV : b ∈ V := ⟨Metric.mem_ball_self hδ, hb⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ))
    self_mem_nhdsWithin] with t ht
  apply le_of_tendsto (((hlim t ht.2).sub (hlim b hb)).sub_const ((t - b) • d)).norm
  filter_upwards [hI] with i hi
  have hder (x : ℝ) (hx : x ∈ V) :
      HasDerivWithinAt (fun y => f i y - y • d) (df i x - d) V x :=
    ((hf i x hx.2).mono inter_subset_right).sub (by simpa using (hasDerivWithinAt_id x V).smul_const d)
  have hbound (x) (hx : x ∈ V) : ‖df i x - d‖ ≤ ε := by
    have h := hIU (show (i,x) ∈ I ×ˢ U from ⟨hi, hsub hx⟩)
    simpa only [dist_eq_norm] using (show dist (df i x) d < ε from h).le
  simpa only [sub_smul, sub_sub_sub_comm] using
    ((convex_ball b δ).inter hS).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound hbV ht
end Z6.Auxiliary877
