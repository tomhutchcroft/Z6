module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry

/-!
# Estimates for the stopped crude volume moment induction

Endpoint symmetry follows by translating the root in the cluster pair sum. The scalar comparison
uses a constant upper barrier at each rank and the bounded entry moments as initial data.
-/

public section

open MeasureTheory UnitAddTorus Set Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

namespace Auxiliary71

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
      ∫⁻ ω, ∑' y, t ω y 0 ∂percolationMeasure L β := by
    rw [lintegral_tsum fun y => (hHm 0 y).aemeasurable,
      lintegral_tsum fun y => (hHm y 0).aemeasurable]
    rw [← (Equiv.neg Site).tsum_eq (fun y => ∫⁻ ω, t ω 0 y ∂percolationMeasure L β)]
    refine tsum_congr fun y => ?_
    change (∫⁻ ω, t ω 0 (-y) ∂_) = _
    rw [← (measurePreserving_shiftConfig L β (-y)).lintegral_comp (hHm 0 (-y))]
    apply lintegral_congr
    intro ω
    simpa using hinv ω (-y) y 0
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

private theorem z_two {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    z L b 2 = 1 := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb')
  simp [z, volumeMoment_two, volumeSecondMoment_toReal_eq hb, hχ.ne', hζ.ne']

theorem damping {k v e : ℝ} (hk : 3 ≤ k) (hv : -(1 / 16) ≤ v)
    (he : e ≤ 1 / 16) :
    (k - 2) / 2 ≤ 2 * k - 1 + (k - 1) * v - (k + 1) * (1 + e) := by
  nlinarith [mul_nonneg (show 0 ≤ k - 1 by linarith) (show 0 ≤ v + 1 / 16 by linarith),
    mul_nonneg (show 0 ≤ k + 1 by linarith) (sub_nonneg.mpr he)]

abbrev Sub (L : ℕ) (b : ℝ≥0) := (b : ℝ≥0∞) < criticalIntensity L

structure Evolution (L : ℕ) : Prop where
  finite : ∀ b, Sub L b → ∀ k, 1 ≤ k → ∀ i ∈ Finset.Icc 1 k,
    moment L b (i - 1) (k - i) < ⊤
  diff : ∀ b, Sub L b → ∀ k, 1 ≤ k →
    DifferentiableWithinAt ℝ (fun x : ℝ => z L x.toNNReal k) (Ici 0) (b : ℝ)
  eqn : ∀ b, Sub L b → ∀ k, 1 ≤ k →
    timeDeriv L (fun x => z L x.toNNReal k) b +
      (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L b) * z L b k =
      (∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (moment L b (i-1) (k-i)).toReal) / 2

theorem time_mono {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : susceptibility L b ≠ ⊤) : flowTime L a ≤ flowTime L b := by
  rw [flowTime_coe, flowTime_coe]
  have ha := (ne_top_of_le_ne_top hb (susceptibility_mono L hab))
  exact Real.log_le_log (ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_susceptibility L a)).ne'
    ha) (ENNReal.toReal_mono hb (susceptibility_mono L hab))

theorem entry_exists {L : ℕ} (ev : Evolution L) {b : ℝ≥0} (hb : Sub L b)
    (ht : entryS0 L ≤ flowTime L b) : ∃ a : ℝ≥0, a ≤ b ∧ flowTime L a = entryS0 L := by
  have hc : ContinuousOn (flowTime L) (Icc (0 : ℝ) b) := by
    intro x hx
    let u : ℝ≥0 := ⟨x, hx.1⟩
    have hu : Sub L u := (ENNReal.coe_le_coe.mpr (show u ≤ b from hx.2)).trans_lt hb
    have hχ : 0 < chiReal L x := chiReal_pos (by
      change ENNReal.ofReal (u : ℝ) < _
      rwa [ENNReal.ofReal_coe_nnreal])
    have hd : derivWithin (chiReal L) (Ici 0) x ≠ 0 := by
      intro hzero
      have hG : flowG L u = 0 := by change derivWithin _ _ x / _ = 0; rw [hzero, zero_div]
      have he := ev.eqn u hu 1 le_rfl
      have hz : z L u 1 = 1 := by
        rw [z, volumeMoment_one, ← chiReal_coe]
        have hχu : chiReal L u ≠ 0 := hχ.ne'
        simp [hχu]
      rw [timeDeriv_eq (β := (u : ℝ)) _ (show 0 ≤ (u : ℝ) from u.property)
        (show ENNReal.ofReal (u : ℝ) < criticalIntensity L by rwa [ENNReal.ofReal_coe_nnreal]), hG, hz] at he
      norm_num [moment, hG, ENNReal.toReal_div] at he
    exact ((differentiableWithinAt_of_derivWithin_ne_zero hd).log hχ.ne').continuousWithinAt.mono
      (fun _ hy => hy.1)
  have h0 : flowTime L (0 : ℝ) = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc b.2 hc
    (show entryS0 L ∈ Icc (flowTime L 0) (flowTime L b) from
      ⟨by rw [h0]; exact sq_nonneg (entryR L), ht⟩)
  exact ⟨⟨x, hx.1⟩, hx.2, he⟩

private theorem sqrt_estimate {d c G : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hG : c / 2 * d ^ (0.287 : ℝ) ≤ G) :
    Real.sqrt (d / G ^ 3) ≤ d ^ (0.0695 : ℝ) / Real.sqrt ((c/2)^3) := by
  -- The remaining exponent is (1 - 3 * 0.287) / 2.
  have hp := Real.rpow_pos_of_pos hd (0.0695 : ℝ)
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hpow : (d ^ (0.0695 : ℝ)) ^ 2 * (d ^ (0.287 : ℝ)) ^ 3 = d := by
    rw [← Real.rpow_natCast (d ^ (0.0695 : ℝ)), ← Real.rpow_natCast (d ^ (0.287 : ℝ)),
      ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    norm_num
  apply (Real.sqrt_le_left (by positivity)).2
  rw [div_pow, Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    d * (c / 2) ^ 3 = (d ^ (0.0695 : ℝ)) ^ 2 * (c / 2 * d ^ (0.287 : ℝ)) ^ 3 := by
      rw [mul_pow, ← mul_assoc, mul_right_comm _ ((c/2)^3), hpow]
    _ ≤ _ := by gcongr

theorem small_errors {W c Cw P : ℝ} (hW : 0 ≤ W) (hc : 0 < c) (hP : 0 < P) :
    ∃ η > (0 : ℝ), ∀ d ∈ Ioc 0 η,
      d < 1 / 160 ∧ Cw * d * Real.log (1/d) ≤ 1/2 ∧
      ∀ G, c / 2 * d ^ (0.287 : ℝ) ≤ G →
        P * (1 + W * Real.log (1/d)) * Real.sqrt (d/G^3) ≤ 1/16 := by
  let q := Real.sqrt ((c/2)^3)
  have hpow : Tendsto (fun d : ℝ => d ^ (0.0695 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (0.0695 : ℝ) ≠ 0)] using (((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr (by norm_num : 0 ≤ (0.0695 : ℝ)))
      ).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (0.0695 : ℝ))
  have hlog1 := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (1 : ℝ))
  have h1 : Tendsto (fun d : ℝ => -(Cw * (Real.log d * d))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlog1.const_mul Cw).neg
  have h2 : Tendsto (fun d : ℝ => P * (d ^ (0.0695 : ℝ) -
      W * (Real.log d * d ^ (0.0695 : ℝ))) / q) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hpow.sub (hlog.const_mul W)).const_mul P).div_const q)
  let S : Set ℝ := {d | d < 1/160 ∧ Cw * d * Real.log (1/d) ≤ 1/2 ∧
    ∀ G, c/2 * d ^ (0.287 : ℝ) ≤ G → P * (1 + W * Real.log (1/d)) * Real.sqrt (d/G^3) ≤ 1/16}
  suffices hS : S ∈ 𝓝[>] 0 by
    obtain ⟨η, hη, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hS
    exact ⟨η, hη, fun _ hd => h hd⟩
  filter_upwards [h1.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    h2.eventually_le_const (by norm_num : (0:ℝ) < 1/16),
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/160)),
    self_mem_nhdsWithin] with d hw he hd hdpos
  change 0 < d at hdpos
  change d < 1/160 at hd
  change d < 1/160 ∧ _ ∧ _
  refine ⟨hd, ?_, ?_⟩
  · rw [one_div, Real.log_inv]
    linarith only [hw]
  · intro G hG
    have hl : 0 ≤ Real.log (1/d) := Real.log_nonneg ((le_div_iff₀ hdpos).2 (by linarith))
    calc
      _ ≤ P * (1 + W * Real.log (1/d)) * (d ^ (0.0695 : ℝ) / q) :=
        mul_le_mul_of_nonneg_left (sqrt_estimate hdpos hc hG) (by positivity)
      _ = P * (d ^ (0.0695 : ℝ) - W * (Real.log d * d ^ (0.0695 : ℝ))) / q := by rw [one_div, Real.log_inv]; ring
      _ ≤ _ := he

theorem z_nonneg (L : ℕ) (b : ℝ≥0) (k : ℕ) : 0 ≤ z L b k := by
  unfold z zetaReal chiReal
  positivity

structure Interval (L n : ℕ) (a b : ℝ≥0) (g Q : ℝ) (K' : ℕ → ℝ) : Prop where
  sub : Sub L b
  ev : Evolution L
  scale_pos : 0 < g
  scale_le : g ≤ 1
  init : ∀ k, 1 ≤ k → z L a k ≤ K' k
  Gpos : ∀ x ∈ Icc a b, 0 < flowG L x
  pure : ∀ x ∈ Icc a b, ∀ k : ℕ, 3 ≤ k → k ≤ n → ∃ e : ℝ,
    (moment L x (k-1) 0).toReal ≤ (1 + e) * z L x k + Q ∧
    ((k : ℝ) - 2)/2 ≤ 2*(k : ℝ)-1+((k : ℝ)-1)*vRate L x - ((k : ℝ)+1)*(1+e)
  mixed : ∀ x ∈ Icc a b, ∀ i j : ℕ, 1 ≤ i → i < n → 1 ≤ j → j < n →
    (moment L x i j).toReal ≤ Q/g * z L x (i+1) * z L x (j+1) + Q

private noncomputable def binomSum (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, ((k+1).choose i : ℝ)

private theorem sum_bound {L k : ℕ} {x : ℝ≥0} (hx : Sub L x) (hk : 3 ≤ k)
    {V : ℝ} (hV : 0 ≤ V)
    (hm : ∀ i : ℕ, 1 < i → i < k → (moment L x (i-1) (k-i)).toReal ≤ V) :
    (∑ i ∈ Finset.Icc 1 k, ((k+1).choose i : ℝ) * (moment L x (i-1) (k-i)).toReal) / 2 ≤
      ((k : ℝ)+1) * (moment L x (k-1) 0).toReal + binomSum k * V := by
  let S := Finset.Icc 1 k
  let w := fun i => ((k+1).choose i : ℝ)
  let f := fun i => w i * (moment L x (i-1) (k-i)).toReal
  have h1 : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hK : k ∈ S.erase 1 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  let U := (S.erase 1).erase k
  have hmid : ∑ i ∈ U, f i ≤ binomSum k * V := by
    calc
      _ ≤ ∑ i ∈ U, w i * V := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hik, hi⟩ := Finset.mem_erase.mp hi
        obtain ⟨hi1, hi⟩ := Finset.mem_erase.mp hi
        obtain ⟨hi1', hik'⟩ := Finset.mem_Icc.mp hi
        exact mul_le_mul_of_nonneg_left (hm i (by omega) (by omega)) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ S, w i * V := Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset ..).trans (Finset.erase_subset ..)) (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) hV)
      _ = _ := (Finset.sum_mul ..).symm
  have hsplit : (∑ i ∈ U, f i) + f k + f 1 = ∑ i ∈ S, f i := by
    rw [Finset.sum_erase_add _ _ hK, Finset.sum_erase_add _ _ h1]
  have hf1 : f 1 = ((k : ℝ)+1) * (moment L x (k-1) 0).toReal := by
    simp [f, w, moment_swap hx 0 (k-1)]
  have hfk : f k = ((k : ℝ)+1) * (moment L x (k-1) 0).toReal := by
    simp [f, w, Nat.choose_succ_self_right]
  change (∑ i ∈ S, f i)/2 ≤ _
  rw [← hsplit, hf1, hfk]
  have hnonneg : 0 ≤ binomSum k * V := mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hV
  linarith

private theorem mixed_bound {L n k : ℕ} {a b x : ℝ≥0} {g Q D : ℝ} {K' : ℕ → ℝ}
    (ctx : Interval L n a b g Q K') (hQ : 0 < Q) (hx : x ∈ Icc a b) (hkn : k ≤ n)
    (ih : ∀ j, 2 ≤ j → j < k → z L x j ≤ D / g ^ (j-2))
    (i : ℕ) (hi : 1 < i) (hik : i < k) :
    (moment L x (i-1) (k-i)).toReal ≤ (Q*D^2+Q) / g ^ (k-2) := by
  have hg := ctx.scale_pos
  have hm := ctx.mixed x hx (i-1) (k-i) (by omega) (by omega) (by omega) (by omega)
  have h₁ := ih i (by omega) hik
  have h₂ := ih (k-i+1) (by omega) (by omega)
  rw [show i-1+1 = i by omega] at hm
  have hprod : g ^ (k-2) = g * g ^ (i-2) * g ^ (k-i+1-2) := by
    conv_lhs => rw [show k-2 = 1 + (i-2) + (k-i+1-2) by omega, pow_add, pow_add, pow_one]
  have hp : g^(k-2) ≤ 1 := pow_le_one₀ hg.le ctx.scale_le
  calc
    _ ≤ _ := hm
    _ ≤ Q/g * (D/g^(i-2)) * (D/g^(k-i+1-2)) + Q := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ Q/g by positivity)) h₂
        (z_nonneg ..) (mul_nonneg (by positivity) ((z_nonneg ..).trans h₁))) le_rfl
    _ = Q*D^2/g^(k-2) + Q := by rw [hprod]; field_simp
    _ ≤ (Q*D^2+Q)/g^(k-2) := by
      rw [add_div]
      gcongr
      exact (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right hQ.le hp)

private noncomputable def forcing (k : ℕ) (Q D : ℝ) : ℝ :=
  ((k : ℝ)+1)*Q + binomSum k * (Q*D^2+Q)

private theorem strict_slope {L n k : ℕ} {a b x : ℝ≥0} {g Q D B : ℝ} {K' : ℕ → ℝ}
    (ctx : Interval L n a b g Q K') (hQ : 0 < Q) (hk : 3 ≤ k) (hkn : k ≤ n)
    (hx : x ∈ Icc a b) (ih : ∀ j, 2 ≤ j → j < k → z L x j ≤ D / g ^ (j-2))
    (hB : 2 * forcing k Q D < B) (heq : z L x k = B/g^(k-2)) :
    timeDeriv L (fun u => z L u.toNNReal k) x < 0 := by
  have hg := ctx.scale_pos
  have hx' := (ENNReal.coe_le_coe.mpr hx.2).trans_lt ctx.sub
  obtain ⟨e, hp, hd⟩ := ctx.pure x hx k hk hkn
  have hz := z_nonneg L x k
  have hsum := sum_bound hx' hk (show 0 ≤ (Q*D^2+Q)/g^(k-2) by positivity)
    (mixed_bound ctx hQ hx hkn ih)
  have he := ctx.ev.eqn x hx' k (by omega)
  have hcoef : 0 ≤ (k : ℝ)+1 := by positivity
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' := mul_le_mul_of_nonneg_right hd hz
  have hp' := mul_le_mul_of_nonneg_left hp hcoef
  have ht : timeDeriv L (fun u => z L u.toNNReal k) x + (1/2)*z L x k ≤
      ((k : ℝ)+1)*Q + binomSum k * ((Q*D^2+Q)/g^(k-2)) := by
    nlinarith only [he, hsum, hd', hp', mul_nonneg (sub_nonneg.mpr hkr) hz]
  have hbound : ((k : ℝ)+1)*Q + binomSum k * ((Q*D^2+Q)/g^(k-2)) ≤ forcing k Q D / g^(k-2) := by
    calc
      _ ≤ ((k : ℝ)+1)*Q/g^(k-2) + binomSum k * ((Q*D^2+Q)/g^(k-2)) :=
        add_le_add
          ((le_div_iff₀ (by positivity)).2 (mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ hg.le ctx.scale_le))) le_rfl
      _ = _ := by unfold forcing; ring
  have hh : forcing k Q D / g^(k-2) < (1/2)*(B/g^(k-2)) := by
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  rw [heq] at ht
  linarith

-- At the proposed barrier the time derivative is strictly negative. Positivity
-- of the clock derivative transfers the comparison to the intensity interval.
private theorem rank_fence {L n k : ℕ} {a b : ℝ≥0} {g Q D B : ℝ} {K' : ℕ → ℝ}
    (ctx : Interval L n a b g Q K') (hQ : 0 < Q) (hk : 3 ≤ k) (hkn : k ≤ n)
    (ih : ∀ x ∈ Icc a b, ∀ j, 2 ≤ j → j < k → z L x j ≤ D / g ^ (j-2))
    (hB : 2 * forcing k Q D < B) (hKB : K' k ≤ B) (hB₀ : 0 ≤ B) :
    ∀ x ∈ Icc a b, z L x k ≤ B/g^(k-2) := by
  let f := fun u : ℝ => z L u.toNNReal k
  let S := Icc (a : ℝ) (b : ℝ)
  have hxab (u : ℝ) (hu : u ∈ S) : u.toNNReal ∈ Icc a b := by
    have hu₀ := a.2.trans hu.1
    exact ⟨by exact_mod_cast (show (a : ℝ) ≤ (u.toNNReal : ℝ) by rw [Real.coe_toNNReal _ hu₀]; exact hu.1),
      by exact_mod_cast (show (u.toNNReal : ℝ) ≤ (b : ℝ) by rw [Real.coe_toNNReal _ hu₀]; exact hu.2)⟩
  have hdiff (u : ℝ) (hu : u ∈ S) : DifferentiableWithinAt ℝ f (Ici 0) u := by
    have hx := hxab u hu
    have hd := ctx.ev.diff u.toNNReal ((ENNReal.coe_le_coe.mpr hx.2).trans_lt ctx.sub) k (by omega)
    rwa [Real.coe_toNNReal _ (a.2.trans hu.1)] at hd
  have hcont : ContinuousOn f S := fun u hu =>
    (hdiff u hu).continuousWithinAt.mono fun _ hy => a.2.trans hy.1
  let df := fun u => derivWithin f (Ici 0) u
  have hright (u : ℝ) (hu : u ∈ Ico (a : ℝ) (b : ℝ)) :
      HasDerivWithinAt f (df u) (Ici u) u :=
    ((hdiff u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt).mono (Ici_subset_Ici.mpr (a.2.trans hu.1))
  have hg := ctx.scale_pos
  have hstart : f a ≤ B/g^(k-2) := by
    dsimp [f]
    rw [Real.toNNReal_coe]
    exact (ctx.init k (by omega)).trans (hKB.trans ((le_div_iff₀ (by positivity)).2
      (mul_le_of_le_one_right hB₀ (pow_le_one₀ hg.le ctx.scale_le))))
  have hbounds := image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := df)
    (B := fun _ => B/g^(k-2)) (B' := fun _ => 0) hcont hright hstart
    (fun _ => hasDerivAt_const _ _) (fun u hu heq => by
      have hx := hxab u ⟨hu.1, hu.2.le⟩
      have hs := strict_slope ctx hQ hk hkn hx (ih u.toNNReal hx) hB heq
      have hsub := (ENNReal.coe_le_coe.mpr hx.2).trans_lt ctx.sub
      have hcrit : ENNReal.ofReal (u.toNNReal : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
      rw [timeDeriv_eq (β := (u.toNNReal : ℝ)) _ (NNReal.coe_nonneg _) hcrit] at hs
      have hpos := mul_pos (ctx.Gpos _ hx) (chiReal_pos hcrit)
      have := (div_lt_iff₀ hpos).mp hs
      simpa only [zero_mul, Real.coe_toNNReal _ (a.2.trans hu.1)] using this)
  intro x hx
  simpa [f] using hbounds (x := (x : ℝ)) (show (x : ℝ) ∈ S from hx)

theorem all_ranks (Q : ℝ) (hQ : 0 < Q) (K' : ℕ → ℝ) (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ L n a b g, Interval L n a b g Q K' →
      ∀ x ∈ Icc a b, ∀ k, 2 ≤ k → k ≤ m → k ≤ n → z L x k ≤ D / g ^ (k-2) := by
  induction m with
  | zero => exact ⟨1, by norm_num, fun _ _ _ _ _ _ _ _ _ hk hkm _ => by omega⟩
  | succ m ih =>
    obtain ⟨D, hD, ih⟩ := ih
    let B := max (max D 1) (max (K' (m+1)) (2 * forcing (m+1) Q D + 1))
    have hDB : D ≤ B := (le_max_left ..).trans (le_max_left ..)
    have h1B : 1 ≤ B := (le_max_right ..).trans (le_max_left ..)
    have hKB : K' (m+1) ≤ B := (le_max_left ..).trans (le_max_right ..)
    have hFB : 2 * forcing (m+1) Q D + 1 ≤ B := (le_max_right ..).trans (le_max_right ..)
    refine ⟨B, hD.trans_le hDB, ?_⟩
    intro L n a b g ctx x hx k hk hkm hkn
    have hg := ctx.scale_pos
    by_cases hle : k ≤ m
    · exact (ih L n a b g ctx x hx k hk hle hkn).trans (by gcongr)
    have heq : k = m+1 := by omega
    subst k
    by_cases htwo : m+1 = 2
    · rw [htwo, z_two ((ENNReal.coe_le_coe.mpr hx.2).trans_lt ctx.sub)]
      simpa using h1B
    exact rank_fence ctx hQ (by omega) hkn
      (fun y hy j hj hjm => ih L n a b g ctx y hy j hj (by omega) (by omega))
      (by linarith only [hFB]) hKB (hD.trans_le hDB).le x hx

end Auxiliary71

end Z6
