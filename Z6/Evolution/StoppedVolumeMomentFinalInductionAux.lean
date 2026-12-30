/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Bootstrap/EntryMomentInductionBinomial.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Bootstrap/EntryMomentInductionInterpolation.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry

/-! # Final induction for the stopped normalized volume moments -/

public section

open MeasureTheory UnitAddTorus Set Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

namespace Auxiliary74

abbrev Site := Fin 6 → ℤ

@[expose] noncomputable def z (L : ℕ) (b : ℝ≥0) (k : ℕ) : ℝ :=
  (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))

@[expose] noncomputable def weight (L : ℕ) (b : ℝ≥0) (k : ℕ) (A : Set Site) : ℝ≥0∞ :=
  ENNReal.ofReal (normalizedVolume L b A) ^ k

@[expose] noncomputable def moment (L : ℕ) (b : ℝ≥0) (i j : ℕ) : ℝ≥0∞ :=
  rootBracket L b (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B *
        (weight L b i A * weight L b j B)) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2)

private theorem strip_root {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → Set Site → ℝ≥0∞) :
    rootBracket L b (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B * F A B) =
    ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (B.1.encard : ℝ≥0∞) * (mergeRate L (cluster ω 0) B * F (cluster ω 0) B)
      ∂percolationMeasure L b := by
  unfold rootBracket
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left, div_eq_mul_inv, mul_comm ((cluster ω 0).encard : ℝ≥0∞),
    mul_assoc, ENNReal.mul_inv_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω,
    mul_one]

private theorem meas_merge (L : ℕ) (x y : Site) :
    Measurable fun ω => mergeRate L (cluster ω x) (cluster ω y) := by
  classical
  let R (u v : Site) := ENNReal.ofReal (interaction L (v-u))
  have h (ω : Bond → Bool) :
      mergeRate L (cluster ω x) (cluster ω y) =
        ∑' u : Site, ∑' v : Site, if u ∈ cluster ω x ∧ v ∈ cluster ω y then R u v else 0 := by
    unfold mergeRate
    rw [tsum_subtype (cluster ω x) (fun u => ∑' v : cluster ω y, R u v)]
    refine tsum_congr fun u => ?_
    by_cases hu : u ∈ cluster ω x
    · rw [Set.indicator_of_mem hu, tsum_subtype (cluster ω y) (R u)]
      simp [Set.indicator, hu, R]
    · simp [Set.indicator, hu]
  simp_rw [h]
  exact Measurable.tsum fun u => Measurable.tsum fun v =>
    Measurable.ite (((Bridge.measurable_cluster x (measurableSet_mem u)).inter
      (Bridge.measurable_cluster y (measurableSet_mem v)))) measurable_const measurable_const

private theorem mergeRate_symm (L : ℕ) (A B : Set (Fin 6 → ℤ)) :
    mergeRate L A B = mergeRate L B A := by
  unfold mergeRate
  rw [tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  rw [← Bridge.interaction_neg L ((a : Fin 6 → ℤ) - b)]
  congr 1
  abel

private theorem mergeRate_shift (L : ℕ) (A B : Set (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) :
    mergeRate L ((· + x) '' A) ((· + x) '' B) = mergeRate L A B := by
  unfold mergeRate
  rw [tsum_image (fun a : Fin 6 → ℤ =>
    ∑' b : (· + x) '' B,
      ENNReal.ofReal (interaction L (b - a)))
    (add_left_injective x).injOn]
  refine tsum_congr fun a => ?_
  rw [tsum_image (fun b : Fin 6 → ℤ =>
    ENNReal.ofReal (interaction L (b - (a + x))))
    (add_left_injective x).injOn]
  simp only [add_sub_add_right_eq_sub]

private def clusterMemberEquiv (ω : Bond → Bool) :
    (Σ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω}, C.1) ≃ (Fin 6 → ℤ) where
  toFun p := p.2.1
  invFun y := ⟨⟨cluster ω y, ⟨y, rfl⟩⟩, ⟨y, mem_cluster_self ω y⟩⟩
  left_inv p := by
    rcases p with ⟨⟨C, hC⟩, ⟨y, hy⟩⟩
    have hCy : cluster ω y = C := by
      rcases hC with ⟨x, rfl⟩
      exact cluster_eq_of_mem hy
    cases hCy
    rfl
  right_inv _ := rfl

private theorem tsum_cluster_partition (ω : Bond → Bool)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' y : Fin 6 → ℤ, F (cluster ω y)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
        ((C.1.encard : ℝ≥0∞) * F C.1) := by
  calc
    (∑' y : Fin 6 → ℤ, F (cluster ω y)) =
        ∑' p : Σ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω}, C.1,
          F (cluster ω p.2.1) :=
      ((clusterMemberEquiv ω).tsum_eq (fun y => F (cluster ω y))).symm
    _ = ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
          ∑' y : C.1, F C.1 := by
      rw [tsum_sigma']
      refine tsum_congr fun C => tsum_congr fun y => ?_
      rcases C with ⟨C, ⟨x, rfl⟩⟩
      exact congrArg F (cluster_eq_of_mem y.2)
    _ = _ := by
      refine tsum_congr fun C => ?_
      exact ENNReal.tsum_set_const C.1 (F C.1)

private def neqClusterEquiv (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)) :
    {C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω} // C.1 ≠ A} ≃
      {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A} where
  toFun C := ⟨C.1.1, C.1.2, C.2⟩
  invFun C := ⟨⟨C.1, C.2.1⟩, C.2.2⟩
  left_inv C := by cases C; rfl
  right_inv C := by cases C; rfl

private theorem tsum_cluster_partition_except (ω : Bond → Bool)
    (A : Set (Fin 6 → ℤ)) (H : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' y : Fin 6 → ℤ, if cluster ω y = A then 0 else H (cluster ω y)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (C.1.encard : ℝ≥0∞) * H C.1 := by
  let S : Set {C : Set (Fin 6 → ℤ) // C ∈ clusters ω} := {C | C.1 ≠ A}
  calc
    (∑' y : Fin 6 → ℤ, if cluster ω y = A then 0 else H (cluster ω y)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
        (C.1.encard : ℝ≥0∞) * (if C.1 = A then 0 else H C.1) :=
      tsum_cluster_partition ω (fun C => if C = A then 0 else H C)
    (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
      (C.1.encard : ℝ≥0∞) * (if C.1 = A then 0 else H C.1)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
        S.indicator (fun C => (C.1.encard : ℝ≥0∞) * H C.1) C := by
      refine tsum_congr fun C => ?_
      by_cases h : C.1 = A <;> simp [S, h]
    _ = ∑' C : S, (C.1.1.encard : ℝ≥0∞) * H C.1.1 := by
      exact (tsum_subtype S (fun C => (C.1.encard : ℝ≥0∞) * H C.1)).symm
    _ = _ := by
      exact (neqClusterEquiv ω A).tsum_eq
        (fun C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A} =>
          (C.1.encard : ℝ≥0∞) * H C.1)

private theorem pair_mass_transport
    (H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hH : ∀ z A B, H ((· + z) '' A) ((· + z) '' B) = H A B)
    (hHm : ∀ x y : Fin 6 → ℤ,
      Measurable fun ω : Bond → Bool =>
        if cluster ω x = cluster ω y then 0 else H (cluster ω x) (cluster ω y))
    (L : ℕ) (β : ℝ≥0) :
    (∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * H (cluster ω 0) B.1 ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
        (A.1.encard : ℝ≥0∞) * H A.1 (cluster ω 0) ∂percolationMeasure L β := by
  let t : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun ω x y => if cluster ω x = cluster ω y then 0 else H (cluster ω x) (cluster ω y)
  have hinv : ∀ ω z x y, t (shiftConfig z ω) (z + x) (z + y) = t ω x y := by
    intro ω z x y
    have hi : Function.Injective (fun a : Fin 6 → ℤ => a + z) := fun _ _ h =>
      add_right_cancel h
    have heq : (cluster (shiftConfig z ω) (z + x) =
        cluster (shiftConfig z ω) (z + y)) ↔ cluster ω x = cluster ω y := by
      simp only [add_comm z, cluster_shiftConfig]
      exact hi.image_injective.eq_iff
    simp only [t, heq]
    by_cases hxy : cluster ω x = cluster ω y
    · simp only [hxy, ite_true]
    · simp only [hxy, ite_false]
      rw [show z + x = x + z by abel, show z + y = y + z by abel,
        cluster_shiftConfig, cluster_shiftConfig, hH]
  have h : (∫⁻ ω, ∑' y, t ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := by
    rw [lintegral_tsum fun y => (hHm 0 y).aemeasurable,
      lintegral_tsum fun x => (hHm x 0).aemeasurable]
    rw [← (Equiv.neg Site).tsum_eq (fun x => ∫⁻ ω, t ω x 0 ∂percolationMeasure L β)]
    apply tsum_congr
    intro y
    change _ = ∫⁻ ω, t ω (-y) 0 ∂percolationMeasure L β
    rw [← (measurePreserving_shiftConfig L β (-y)).lintegral_comp (hHm (-y) 0)]
    apply lintegral_congr
    intro ω
    simpa using (hinv ω (-y) 0 y).symm
  have hout (ω : Bond → Bool) :
      (∑' y, t ω 0 y) =
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          (B.1.encard : ℝ≥0∞) * H (cluster ω 0) B.1 := by
    calc
      (∑' y, t ω 0 y) =
          ∑' y, if cluster ω y = cluster ω 0 then 0 else H (cluster ω 0) (cluster ω y) := by
        refine tsum_congr fun y => ?_
        dsimp only [t]
        by_cases h : cluster ω 0 = cluster ω y
        · simp only [h, ite_true]
        · have hs : cluster ω y ≠ cluster ω 0 := fun h' => h h'.symm
          simp only [h, hs, ite_false]
      _ = _ := tsum_cluster_partition_except ω (cluster ω 0) (H (cluster ω 0))
  have hin (ω : Bond → Bool) :
      (∑' x, t ω x 0) =
        ∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
          (A.1.encard : ℝ≥0∞) * H A.1 (cluster ω 0) :=
    tsum_cluster_partition_except ω (cluster ω 0) (fun A => H A (cluster ω 0))
  calc
    (∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * H (cluster ω 0) B.1 ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' y, t ω 0 y ∂percolationMeasure L β := by
        apply lintegral_congr
        intro ω
        exact (hout ω).symm
    _ = ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := h
    _ = _ := by
      apply lintegral_congr
      intro ω
      exact hin ω

theorem moment_swap {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (i j : ℕ) : moment L b i j = moment L b j i := by
  classical
  let H (A B : Set Site) := mergeRate L A B * (weight L b i A * weight L b j B)
  have hshift : ∀ z A B, H ((· + z) '' A) ((· + z) '' B) = H A B := by
    intro z A B
    simp only [H, weight, normalizedVolume, mergeRate_shift, (add_left_injective z).injOn.encard_image]
  have hw (x : Site) (k : ℕ) : Measurable fun ω => weight L b k (cluster ω x) :=
    ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).ennreal_toReal.div_const
      _).ennreal_ofReal.pow_const k
  have hm (x y : Site) : Measurable fun ω =>
      if cluster ω x = cluster ω y then 0 else H (cluster ω x) (cluster ω y) :=
    Measurable.ite (show MeasurableSet {ω | cluster ω x = cluster ω y} from by
      have heq : {ω | cluster ω x = cluster ω y} = {ω | x ∈ cluster ω y} :=
        by
          ext ω
          change cluster ω x = cluster ω y ↔ x ∈ cluster ω y
          exact ⟨fun h => h ▸ mem_cluster_self ω x, cluster_eq_of_mem⟩
      rw [heq]
      exact Bridge.measurable_cluster y (measurableSet_mem x))
      measurable_const ((meas_merge L x y).mul ((hw x i).mul (hw y j)))
  unfold moment
  rw [strip_root hb (fun A B => weight L b i A * weight L b j B),
    strip_root hb (fun A B => weight L b j A * weight L b i B)]
  congr 1
  refine (pair_mass_transport H hshift hm L b).trans ?_
  apply lintegral_congr
  intro ω
  refine tsum_congr fun A => ?_
  dsimp only [H]
  rw [mergeRate_symm L A.1 (cluster ω 0), mul_comm (weight L b i A.1)]

private theorem crossing_le_diagonal {a b c d : ℝ≥0∞} (hab : a ≤ b) (hcd : c ≤ d) :
    a*d+b*c ≤ a*c+b*d := by
  obtain ⟨e,he⟩ := exists_add_of_le hab
  rw [he, add_mul, add_mul]
  calc
    _ = a*c+a*d+e*c := by ac_rfl
    _ ≤ a*c+a*d+e*d := by gcongr
    _ = _ := by ac_rfl

private theorem mixed_powers_le_endpoints (x y : ℝ≥0∞) (m n : ℕ) :
    x^(m+1)*y^(n+1) + x^(n+1)*y^(m+1) ≤
      x^(m+n+1)*y + x*y^(m+n+1) := by
  have h : x^m*y^n+y^m*x^n ≤ x^m*x^n+y^m*y^n := by
    rcases le_total x y with h | h
    · exact crossing_le_diagonal (pow_le_pow_left' h m) (pow_le_pow_left' h n)
    · simpa only [add_comm] using crossing_le_diagonal (pow_le_pow_left' h m) (pow_le_pow_left' h n)
  calc
    _ = (x*y)*(x^m*y^n+y^m*x^n) := by simp only [pow_succ]; ring
    _ ≤ (x*y)*(x^m*x^n+y^m*y^n) := by gcongr
    _ = _ := by simp only [pow_succ,pow_add]; ring

private noncomputable def density (L : ℕ) (b : ℝ≥0) (i j : ℕ)
    (ω : Bond → Bool) (y : Site) : ℝ≥0∞ :=
  if cluster ω y = cluster ω 0 then 0 else
    mergeRate L (cluster ω 0) (cluster ω y) *
      (weight L b i (cluster ω 0) * weight L b j (cluster ω y))

private theorem measurable_density (L : ℕ) (b : ℝ≥0) (i j : ℕ) (y : Site) :
    Measurable fun ω => density L b i j ω y := by
  have hw (x : Site) (k : ℕ) : Measurable fun ω => weight L b k (cluster ω x) :=
    ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).ennreal_toReal.div_const
      _).ennreal_ofReal.pow_const k
  have heq : {ω : Bond → Bool | cluster ω y = cluster ω 0} = {ω | y ∈ cluster ω 0} := by
    ext ω
    change cluster ω y = cluster ω 0 ↔ y ∈ cluster ω 0
    exact ⟨fun h => h ▸ mem_cluster_self ω y, cluster_eq_of_mem⟩
  exact Measurable.ite (heq ▸ Bridge.measurable_cluster 0 (measurableSet_mem y))
    measurable_const ((meas_merge L 0 y).mul ((hw 0 i).mul (hw y j)))

private theorem moment_density {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (i j : ℕ) : moment L b i j = (∫⁻ ω, ∑' y, density L b i j ω y ∂percolationMeasure L b) /
        ENNReal.ofReal (flowG L b * chiReal L b ^ 2) := by
  unfold moment
  rw [strip_root hb (fun A B => weight L b i A * weight L b j B)]
  congr 1
  apply lintegral_congr
  intro ω
  exact (tsum_cluster_partition_except ω (cluster ω 0) (fun B => mergeRate L (cluster ω 0) B * (weight L b i (cluster ω 0) * weight L b j B))).symm

theorem mixed_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (m n : ℕ) : moment L b (m+1) (n+1) ≤ moment L b (m+n+1) 1 := by
  let f (i j : ℕ) (ω : Bond → Bool) := ∑' y, density L b i j ω y
  have hm (i j : ℕ) : Measurable (f i j) := Measurable.tsum (measurable_density L b i j)
  have hle (ω : Bond → Bool) : f (m+1) (n+1) ω + f (n+1) (m+1) ω ≤
      f (m+n+1) 1 ω + f 1 (m+n+1) ω := by
    simp only [f, ← tsum_add]
    apply tsum_le_tsum
    intro y
    by_cases h : cluster ω y = cluster ω 0
    · simp [density, h]
    simp only [density, h, ite_false, ← mul_add, weight, pow_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mixed_powers_le_endpoints _ _ m n
  have h := lintegral_mono (μ := percolationMeasure L b) hle
  rw [lintegral_add_left (hm _ _), lintegral_add_left (hm _ _)] at h
  have hd := mul_le_mul_of_nonneg_right h (show 0 ≤ (ENNReal.ofReal (flowG L b * chiReal L b ^ 2))⁻¹ by positivity)
  simp only [add_mul] at hd
  simp only [← div_eq_mul_inv] at hd
  have hd' : moment L b (m+1) (n+1) + moment L b (n+1) (m+1) ≤
      moment L b (m+n+1) 1 + moment L b 1 (m+n+1) := by
    simpa only [moment_density hb] using hd
  rw [moment_swap hb (n+1) (m+1), moment_swap hb 1 (m+n+1), ← two_mul, ← two_mul] at hd'
  have hhalf := mul_le_mul_of_nonneg_left hd' (show 0 ≤ (2 : ℝ≥0∞)⁻¹ by positivity)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul] using hhalf

private theorem volumeBiased_normalizedVolume_pow {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ j) =
      ENNReal.ofReal ((volumeMoment L b (j + 1)).toReal / (chiReal L b * zetaReal L b ^ j)) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hζ : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hχ := chiReal_pos hb'
  let Z := ENNReal.ofReal (zetaReal L b) ^ j
  have hZ : Z ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L b (cluster ω 0)) ^ j ∂percolationMeasure L b) =
      volumeMoment L b (j + 1) / Z := by
    unfold volumeMoment
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
    simp only [normalizedVolume]
    rw [← ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg hζ.le), div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos hζ j), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω, ENNReal.ofReal_pow hζ.le, div_eq_mul_inv, ← mul_assoc, pow_succ']
  rw [volumeBiased, hint, ENNReal.ofReal_div_of_pos (mul_pos hχ (pow_pos hζ j)),
    ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_pow hζ.le, chiReal_coe,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hb _).ne,
    ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hZf : Z ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  change volumeMoment L b (j + 1) / Z / susceptibility L b =
    volumeMoment L b (j + 1) / (susceptibility L b * Z)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr hZf) (Or.inr hZ)]
  ac_rfl

set_option linter.unusedVariables false in
private theorem z_two {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    z L b 2 = 1 := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb')
  simp [z, volumeMoment_two, volumeSecondMoment_toReal_eq hb, hχ.ne', hζ.ne']

theorem z_nonneg {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    0 ≤ z L b k := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb')
  unfold z
  positivity

theorem one_le_z {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (hk : 1 ≤ k) : 1 ≤ z L b (k+1) := by
  let f (p : Set Site × Site) : ℝ := normalizedVolume L b p.1
  let μ := rootedLaw L b
  have : IsProbabilityMeasure μ := isProbabilityMeasure_rootedLaw hb
  have hf : Measurable f :=
    ((Bridge.measurable_coe_encard.comp measurable_fst).ennreal_toReal.div_const _)
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hpos (p) : 0 ≤ f p := div_nonneg ENNReal.toReal_nonneg hζ.le
  have hp (j : ℕ) : (∫⁻ p, ‖f p‖ₑ ^ j ∂μ) = ENNReal.ofReal (z L b (j+1)) := by
    simp_rw [Real.eNorm_eq_ofReal (hpos _)]
    rw [lintegral_rootedLaw_of_invariant hb _ (by
      intro A w x
      simp only [f, normalizedVolume, (add_left_injective x).injOn.encard_image])]
    exact volumeBiased_normalizedVolume_pow hb j
  have hn := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f)
    (show (1 : ℝ≥0∞) ≤ k by exact_mod_cast hk)
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast (by omega : k ≠ 0)) (by simp) hf.aestronglyMeasurable] at hn
  have hfirst := hp 1
  simp only [pow_one, z_two hb, ENNReal.ofReal_one] at hfirst
  rw [hfirst] at hn
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, hp] at hn
  have hr : 1 ≤ ENNReal.ofReal (z L b (k+1)) := by
    by_contra! h
    exact (not_lt_of_ge hn) (ENNReal.rpow_lt_one h (by positivity))
  exact (ENNReal.ofReal_le_ofReal_iff (z_nonneg hb _)).mp (by simpa using hr)

open Finset

theorem entryVolumeRank_binomial_forcing_upper (m n : ℕ) (hn : m+2≤n)
    (F : ℕ → ℝ) {P M : ℝ} (hM : 0 ≤ M)
    (h₀ : F 0 ≤ P) (hlast : F (m+1) ≤ P)
    (him : ∀ j ∈ range m, F (j+1) ≤ M) :
    (1/2:ℝ)*(∑ j ∈ range (m+2), ((m+3).choose (j+1):ℝ)*F j) ≤
      (m+3:ℕ)*P + (n:ℝ)*2^(n+1)*M := by
  let f (j : ℕ) : ℝ := ((m+3).choose (j+1):ℝ)*F j
  have hsplit : (∑ j ∈ range (m+2), f j) =
      (∑ j ∈ range m, f (j+1))+f 0+f (m+1) := by
    rw [sum_range_succ f (m+1),sum_range_succ' f m]
  have hbin : ∀ j, ((m+3).choose (j+1):ℝ) ≤ 2^(n+1) := by
    intro j
    exact_mod_cast (Nat.choose_le_two_pow (m+3) (j+1)).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+3≤n+1))
  have hmix : (∑ j ∈ range m, f (j+1)) ≤ (m:ℝ)*(2^(n+1)*M) := by
    calc
      _ ≤ ∑ _j ∈ range m, (2:ℝ)^(n+1)*M := by
        apply sum_le_sum
        intro j hj
        apply le_trans (mul_le_mul_of_nonneg_left (him j hj) (by positivity))
        exact mul_le_mul_of_nonneg_right (hbin _) hM
      _ = _ := by simp
  have h₁ : f 0 ≤ ((m+3:ℕ):ℝ)*P := by
    dsimp only [f]
    rw [Nat.zero_add,Nat.choose_one_right]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  have h₂ : f (m+1) ≤ ((m+3:ℕ):ℝ)*P := by
    dsimp only [f]
    rw [Nat.choose_succ_self_right]
    exact mul_le_mul_of_nonneg_left hlast (by positivity)
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast (by omega : m≤n)
  have hweight : 0 ≤ (2:ℝ)^(n+1)*M := mul_nonneg (by positivity) hM
  have hmn' := mul_le_mul_of_nonneg_right hmn hweight
  have hnonneg := mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) hweight
  change (1/2:ℝ)*(∑ j ∈ range (m+2), f j) ≤ _
  rw [hsplit]
  linarith only [hmix,h₁,h₂,hmn',hnonneg]

end Auxiliary74

end Z6

end
