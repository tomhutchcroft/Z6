module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.DeficitPositivityAux

/-! # Pivotal volume moment bound -/

public section

open Classical
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private theorem measurable_pivotal_count (u v : Site) :
    Measurable (fun ω : Config => pivotalDist ω u v) := by
  have hc : MeasurableSet {ω : Config | v ∈ cluster ω u} :=
    (Bridge.measurable_cluster u) (measurableSet_mem v)
  unfold pivotalDist
  apply measurable_ncard.comp
  apply Measurable.of_mem
  intro e
  have hupdate : Measurable (fun ω : Config => Function.update ω e false) := by
    fun_prop
  apply measurableSet_setOfPred.1
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    (hc.inter (hc.preimage hupdate).compl)

private theorem measurable_marked_cluster (U : Finset Site) (u : Site) :
    MeasurableSet {p : Config × Site | p.2 ∈ clusterOff U p.1 u} := by
  apply Measurable.setOf
  apply measurable_from_prod_countable_left
  intro v
  exact measurableSet_setOfPred.1 ((Auxiliary47.measurable_clusterOff' U u) (measurableSet_mem v))

private noncomputable def markedMeasure (μ : Measure Config) (U : Finset Site) (u : Site) :
    Measure (Config × Site) :=
  (μ.prod Measure.count).restrict {p | p.2 ∈ clusterOff U p.1 u}

private theorem lintegral_markedMeasure (μ : Measure Config) (U : Finset Site) (u : Site)
    {F : Config × Site → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂markedMeasure μ U u) =
      ∫⁻ ω, ∑' v : clusterOff U ω u, F (ω, v) ∂μ := by
  rw [markedMeasure, ← lintegral_indicator (measurable_marked_cluster U u),
    lintegral_prod _ (hF.indicator (measurable_marked_cluster U u)).aemeasurable]
  simp only [lintegral_count]
  refine lintegral_congr fun ω => ?_
  exact (tsum_subtype (clusterOff U ω u) (fun v => F (ω, v))).symm

private theorem setLIntegral_markedMeasure (μ : Measure Config) (U : Finset Site) (u : Site)
    {F : Config × Site → ℝ≥0∞} (hF : Measurable F) {s : Set Config} (hs : MeasurableSet s) :
    (∫⁻ p in Prod.fst ⁻¹' s, F p ∂markedMeasure μ U u) =
      ∫⁻ ω in s, ∑' v : clusterOff U ω u, F (ω, v) ∂μ := by
  rw [← lintegral_indicator (hs.preimage measurable_fst),
    lintegral_markedMeasure μ U u (hF.indicator (hs.preimage measurable_fst)),
    ← lintegral_indicator hs]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ s
  · simp [hω]
  · simp [hω]

private theorem lintegral_markedMeasure_fst (μ : Measure Config) (U : Finset Site) (u : Site)
    {F : Config → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p.1 ∂markedMeasure μ U u) =
      ∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) * F ω ∂μ := by
  have hm : Measurable (fun p : Config × Site => F p.1) := hF.comp measurable_fst
  rw [lintegral_markedMeasure μ U u hm]
  refine lintegral_congr fun ω => ?_
  change (∑' _v : clusterOff U ω u, F ω) = _
  exact ENNReal.tsum_set_const (clusterOff U ω u) (F ω)

private theorem off_moment_le_volume_moment (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site)
    (k : ℕ) : offMoment L β U k u ≤ volumeMoment L β k := by
  calc
    offMoment L β U k u ≤ (∫⁻ ω, ((cluster ω u).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) := by
      apply lintegral_mono
      intro ω
      exact pow_le_pow_left' (ENat.toENNReal_le.2
        (Set.encard_le_encard (Auxiliary47.clusterOff_subset_cluster U ω u))) k
    _ = volumeMoment L β k := by
      simpa only [zero_add, (add_left_injective u).encard_image, volumeMoment] using
        (lintegral_cluster_add L β 0 u fun K => (K.encard : ℝ≥0∞) ^ k)

private theorem rpow_sq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem setLIntegral_pow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (j : ℕ)
    {X : α → ℝ≥0∞} (hX : Measurable X) (s : Set α) :
    (∫⁻ x in s, X x ^ j ∂μ) ≤
      (∫⁻ x in s, X x ^ (2 * j) ∂μ) ^ (1 / 2 : ℝ) * (μ s) ^ (1 / 2 : ℝ) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hconj
    (f := fun x => X x ^ j) (g := fun _ => 1) (hX.pow_const j).aemeasurable
    aemeasurable_const
  simpa only [Pi.mul_apply, mul_one, ENNReal.rpow_two, ← pow_mul', one_pow, lintegral_const,
    Measure.restrict_apply_univ, one_mul] using h

-- The first shell includes all smaller volumes; successive radii grow by a factor of four.
private theorem dyadic_moment_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (j : ℕ) {X Y : α → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (hYfin : ∀ᵐ x ∂μ, Y x ≠ ⊤) (χ z K : ℝ≥0∞)
    (hmass : μ univ ≤ χ) (hvol : (∫⁻ x, Y x ^ (j + 1) ∂μ) ≤ χ * z)
    (hmom : ∀ n : ℕ, (∫⁻ x in {x | Y x ≤ ((2 : ℝ≥0∞) ^ (n + 1)) ^ 2},
      X x ^ (2 * j) ∂μ) ≤ (K * ((2 : ℝ≥0∞) ^ n) ^ j) ^ 2 * χ) :
    (∫⁻ x, X x ^ j ∂μ) ≤ 2 * K * χ * (1 + z) ^ (1 / 2 : ℝ) := by
  let q : ℕ → ℝ≥0∞ := fun n => 2 ^ n
  let S : ℕ → Set α := fun n => {x | Y x ≤ q (n + 1) ^ 2} ∩
    {x | n = 0 ∨ q n ^ 2 < Y x}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    refine (measurableSet_le hY measurable_const).inter ?_
    by_cases hn : n = 0
    · simp [hn]
    · simpa only [hn, false_or] using measurableSet_lt (f := fun _ => q n ^ 2) measurable_const hY
  have hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ S n := by
    filter_upwards [hYfin] with x hx
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y x).toReal (show (1 : ℝ) < 4 by norm_num)
    have hex : ∃ n : ℕ, Y x ≤ q (n + 1) ^ 2 := by
      refine ⟨n, ?_⟩
      have hcast : (4 : ℝ≥0∞) ^ n = ENNReal.ofReal ((4 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        norm_num
      have hq : q (n + 1) ^ 2 = (4 : ℝ≥0∞) ^ n * 4 := by
        simp only [q]
        rw [← pow_mul, Nat.mul_comm (n + 1) 2, pow_mul]
        norm_num [pow_succ]
      rw [hq]
      calc
        Y x = ENNReal.ofReal (Y x).toReal := (ENNReal.ofReal_toReal hx).symm
        _ ≤ (4 : ℝ≥0∞) ^ n := hcast ▸ ENNReal.ofReal_le_ofReal hn.le
        _ ≤ (4 : ℝ≥0∞) ^ n * 4 := le_mul_of_one_le_right' (by norm_num)
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    by_cases hzero : Nat.find hex = 0
    · exact Or.inl hzero
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      refine Or.inr (lt_of_not_ge ?_)
      rw [hm]
      exact Nat.find_min hex (by omega : m < Nat.find hex)
  have hq0 (n : ℕ) : q n ≠ 0 := by simp [q]
  have hqt (n : ℕ) : q n ≠ ⊤ := ENNReal.pow_ne_top (by simp) (n := n)
  have htail (n : ℕ) : μ (S n) ≤ χ * (1 + z) * ((q n)⁻¹ ^ (j + 1)) ^ 2 := by
    by_cases hn : n = 0
    · subst n
      simpa [q, mul_add] using (measure_mono (subset_univ (S 0))).trans
        (hmass.trans (le_self_add : χ ≤ χ + χ * z))
    let d := ((q n)⁻¹ ^ (j + 1)) ^ 2
    have hcompare : ∀ x, (S n).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ d * Y x ^ (j + 1) := by
      intro x
      by_cases hx : x ∈ S n
      · have hlower : q n ^ 2 ≤ Y x := (hx.2.resolve_left hn).le
        rw [indicator_of_mem hx]
        calc
          (1 : ℝ≥0∞) = d * (q n ^ 2) ^ (j + 1) := by
            rw [show d = ((q n)⁻¹ ^ 2) ^ (j + 1) by
              simp only [d, ← pow_mul]; rw [Nat.mul_comm]]
            rw [← mul_pow, ← mul_pow, ENNReal.inv_mul_cancel (hq0 n) (hqt n), one_pow, one_pow]
          _ ≤ d * Y x ^ (j + 1) := mul_le_mul_right (pow_le_pow_left' hlower _) _
      · simp [hx]
    calc
      μ (S n) = ∫⁻ x, (S n).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
        (lintegral_indicator_one (hS n)).symm
      _ ≤ ∫⁻ x, d * Y x ^ (j + 1) ∂μ := lintegral_mono hcompare
      _ = d * (∫⁻ x, Y x ^ (j + 1) ∂μ) := lintegral_const_mul _ (hY.pow_const _)
      _ ≤ d * (χ * z) := mul_le_mul_right hvol _
      _ ≤ χ * (1 + z) * d := by
        rw [mul_comm d, mul_add, mul_one]
        exact mul_le_mul_left le_add_self _
  have hshell (n : ℕ) : (∫⁻ x in S n, X x ^ j ∂μ) ≤
      (K * χ * (1 + z) ^ (1 / 2 : ℝ)) * (2⁻¹ : ℝ≥0∞) ^ n := by
    have heven : (∫⁻ x in S n, X x ^ (2 * j) ∂μ) ≤ (K * q n ^ j) ^ 2 * χ :=
      (lintegral_mono_set (μ := μ) (f := fun x => X x ^ (2 * j))
        (fun _ hx => hx.1 : S n ⊆ {x | Y x ≤ q (n + 1) ^ 2})).trans (hmom n)
    refine (setLIntegral_pow_le μ j hX (S n)).trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow heven (by norm_num))
      (ENNReal.rpow_le_rpow (htail n) (by norm_num))).trans_eq ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num), rpow_sq_half]
    have hχ : χ ^ (1 / 2 : ℝ) * χ ^ (1 / 2 : ℝ) = χ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have hq : q n ^ j * (q n)⁻¹ ^ (j + 1) = (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (hq0 n) (hqt n),
        one_pow, one_mul]
      exact ENNReal.inv_pow
    calc
      _ = K * (χ ^ (1 / 2 : ℝ) * χ ^ (1 / 2 : ℝ)) * (1 + z) ^ (1 / 2 : ℝ) *
          (q n ^ j * (q n)⁻¹ ^ (j + 1)) := by ac_rfl
      _ = _ := by rw [hχ, hq]
  calc
    (∫⁻ x, X x ^ j ∂μ) ≤ ∫⁻ x, ∑' n, (S n).indicator (fun y => X y ^ j) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hcover] with x hx
      obtain ⟨n, hn⟩ := hx
      calc
        X x ^ j = (S n).indicator (fun y => X y ^ j) x := (indicator_of_mem hn (fun y => X y ^ j)).symm
        _ ≤ _ := le_tsum (fun i => (S i).indicator (fun y => X y ^ j) x) n
    _ = ∑' n, ∫⁻ x in S n, X x ^ j ∂μ := by
      rw [lintegral_tsum (fun n => ((hX.pow_const j).indicator (hS n)).aemeasurable)]
      exact tsum_congr fun n => lintegral_indicator (hS n) _
    _ ≤ ∑' n, (K * χ * (1 + z) ^ (1 / 2 : ℝ)) * (2⁻¹ : ℝ≥0∞) ^ n :=
      tsum_le_tsum hshell
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]; ac_rfl

private theorem real_pow_le_scaled_exp (k : ℕ) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x ^ k ≤ (a ^ k * (k.factorial : ℝ)) * Real.exp (x / a) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp (x / a) (div_nonneg hx ha.le) k)
  calc
    x ^ k = a ^ k * (x / a) ^ k := by rw [← mul_pow, mul_div_cancel₀ _ ha.ne']
    _ ≤ a ^ k * (Real.exp (x / a) * k.factorial) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem pivotal_volume_moment_bound_of_inputs
    (h_pivotal_truncated_exponential_bound :
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
              (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ) := by
  -- The same estimate applies at order zero.
  have _ : 0 < j := hj
  let K : ℝ := Real.sqrt (8 ^ (2 * j) * ((2 * j).factorial : ℝ) * (2 * Real.exp 1))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = 8 ^ (2 * j) * ((2 * j).factorial : ℝ) * (2 * Real.exp 1) :=
    Real.sq_sqrt (by positivity)
  refine ⟨2 * K, ?_⟩
  intro L hL β hβ U u hsub a z
  let μ := percolationMeasure L β
  let ν := markedMeasure μ U u
  let χ := susceptibility L β
  let ζ := zetaReal L β
  let Z := ENNReal.ofReal ζ
  have hζ : 1 ≤ ζ := one_le_zetaReal (by simpa only [ENNReal.ofReal_coe_nnreal] using hsub)
  have hζpos : 0 < ζ := zero_lt_one.trans_le hζ
  have hZ₀ : Z ≠ 0 := (ENNReal.ofReal_pos.2 hζpos).ne'
  have hZtop : Z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hχ₀ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχtop : χ ≠ ⊤ := (susceptibility_lt_top hsub).ne
  let V : Config → ℝ≥0∞ := fun ω => ((clusterOff U ω u).encard : ℝ≥0∞)
  let Y : Config × Site → ℝ≥0∞ := fun p => V p.1 / Z
  let t : Config × Site → ℝ := fun p => (β : ℝ) * a * pivotalDist (closeAt U p.1) u p.2
  let X : Config × Site → ℝ≥0∞ := fun p => ENNReal.ofReal (t p / Real.sqrt ζ)
  have hV : Measurable V := Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U u)
  have hY : Measurable Y := (hV.comp measurable_fst).div_const _
  have ha : 0 ≤ a := by
    change 0 ≤ entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    exact div_nonneg (entryJ_pos hL).le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg β.coe_nonneg (entryJ_pos hL).le)))
  have ht₀ (p : Config × Site) : 0 ≤ t p := by
    exact mul_nonneg (mul_nonneg β.coe_nonneg ha) (Nat.cast_nonneg _)
  have ht : Measurable t := by
    apply measurable_from_prod_countable_left
    intro v
    have hd : Measurable (fun ω => pivotalDist (closeAt U ω) u v) :=
      (measurable_pivotal_count u v).comp (measurable_closeAt U)
    have hcast : Measurable (fun m : ℕ => (m : ℝ)) := measurable_from_top
    exact measurable_const.mul (hcast.comp hd)
  have hX : Measurable X := (ht.div_const _).ennreal_ofReal
  have hOff : offMoment L β U 1 u ≤ χ :=
    (off_moment_le_volume_moment L β U u 1).trans_eq (volumeMoment_one L β)
  have hVint : (∫⁻ ω, V ω ∂μ) ≤ χ := by simpa only [V, μ, offMoment, pow_one] using hOff
  have hmass : ν univ ≤ χ := by
    have h := lintegral_markedMeasure_fst μ U u (measurable_const (a := (1 : ℝ≥0∞)))
    simp only [lintegral_const, one_mul, mul_one] at h
    exact h.trans_le hVint
  have hYfin : ∀ᵐ p ∂ν, Y p ≠ ⊤ := by
    have hf : ∀ᵐ ω ∂μ, V ω < ⊤ := ae_lt_top hV (hVint.trans_lt hχtop.lt_top).ne
    apply ae_mono Measure.restrict_le_self
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := Measure.count (α := Site))).ae hf] with p hp
    exact (ENNReal.div_lt_top hp.ne hZ₀).ne
  have hvol : (∫⁻ p, Y p ^ (j + 1) ∂ν) ≤ χ * z := by
    let F : Set Site → ℝ≥0∞ := fun A =>
      (A.encard : ℝ≥0∞) * ((A.encard : ℝ≥0∞) / Z) ^ (j + 1)
    have hF : Monotone F := by
      intro A B hAB
      have h := ENat.toENNReal_le.2 (Set.encard_le_encard hAB)
      exact mul_le_mul' h (pow_le_pow_left' (ENNReal.div_le_div_right h _) _)
    have htranslate := lintegral_cluster_add L β 0 u F
    simp only [zero_add, F, (add_left_injective u).encard_image] at htranslate
    have hroot : (∫⁻ ω, F (cluster ω 0) ∂μ) = χ * z := by
      change (∫⁻ ω, F (cluster ω 0) ∂μ) = χ * ((∫⁻ ω, F (cluster ω 0) ∂μ) / χ)
      exact (ENNReal.mul_div_cancel hχ₀ hχtop).symm
    have hnorm : Measurable fun ω => (V ω / Z) ^ (j + 1) :=
      (hV.div_const _).pow_const _
    change (∫⁻ p, (V p.1 / Z) ^ (j + 1) ∂markedMeasure μ U u) ≤ _
    rw [lintegral_markedMeasure_fst μ U u hnorm]
    calc
      (∫⁻ ω, F (clusterOff U ω u) ∂μ) ≤ (∫⁻ ω, F (cluster ω u) ∂μ) :=
        lintegral_mono fun ω => hF (Auxiliary47.clusterOff_subset_cluster U ω u)
      _ = (∫⁻ ω, F (cluster ω 0) ∂μ) := htranslate
      _ = χ * z := hroot
  have hmom (n : ℕ) : (∫⁻ p in {p | Y p ≤ ((2 : ℝ≥0∞) ^ (n + 1)) ^ 2},
      X p ^ (2 * j) ∂ν) ≤ (ENNReal.ofReal K * ((2 : ℝ≥0∞) ^ n) ^ j) ^ 2 * χ := by
    let d : ℝ := 2 ^ n
    let R : ℝ := ζ * (2 * d) ^ 2
    let B : ℝ := (8 * d) ^ (2 * j) * ((2 * j).factorial : ℝ)
    have hd : 0 < d := by dsimp [d]; positivity
    have hd₁ : 1 ≤ d := one_le_pow₀ (by norm_num)
    have hR : 2 ≤ R := by
      have h₁ : (2 : ℝ) ≤ 2 * d := by linarith
      have h₂ : (2 : ℝ) ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (by norm_num) h₁ _
      have h₃ : (2 * d) ^ 2 ≤ R := le_mul_of_one_le_left (by positivity) hζ
      linarith
    have hscale : 4 * Real.sqrt R = Real.sqrt ζ * (8 * d) := by
      dsimp only [R]
      rw [Real.sqrt_mul hζpos.le, Real.sqrt_sq (by positivity : 0 ≤ 2 * d)]
      ring
    have hcast : ENNReal.ofReal d = (2 : ℝ≥0∞) ^ n := by
      dsimp only [d]
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have hcastR : ENNReal.ofReal R = ((2 : ℝ≥0∞) ^ (n + 1)) ^ 2 * Z := by
      dsimp only [R]
      rw [ENNReal.ofReal_mul hζpos.le, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), hcast, pow_succ' (2 : ℝ≥0∞) n,
        show ENNReal.ofReal 2 = 2 by norm_num]
      exact mul_comm _ _
    let s : Set Config := {ω | V ω ≤ ENNReal.ofReal R}
    have hs : MeasurableSet s := measurableSet_le hV measurable_const
    have hcut : {p | Y p ≤ ((2 : ℝ≥0∞) ^ (n + 1)) ^ 2} = Prod.fst ⁻¹' s := by
      ext p
      change V p.1 / Z ≤ ((2 : ℝ≥0∞) ^ (n + 1)) ^ 2 ↔ V p.1 ≤ ENNReal.ofReal R
      rw [hcastR, ENNReal.div_le_iff_le_mul (Or.inl hZ₀) (Or.inl hZtop)]
    let E : Config × Site → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (t p / (4 * Real.sqrt R)))
    have hE : Measurable E := (ht.div_const _).exp.ennreal_ofReal
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have heven (p : Config × Site) : X p ^ (2 * j) ≤ ENNReal.ofReal B * E p := by
      have hdiv : t p / Real.sqrt ζ / (8 * d) = t p / (4 * Real.sqrt R) := by
        rw [hscale, div_div]
      dsimp only [X, E]
      rw [← ENNReal.ofReal_pow (div_nonneg (ht₀ p) (Real.sqrt_nonneg _)),
        ← ENNReal.ofReal_mul hB, ← hdiv]
      exact ENNReal.ofReal_le_ofReal
        (real_pow_le_scaled_exp _ (div_nonneg (ht₀ p) (Real.sqrt_nonneg _)) (by positivity))
    have hexp : (∫⁻ p in Prod.fst ⁻¹' s, E p ∂ν) ≤ ENNReal.ofReal (2 * Real.exp 1) * χ := by
      rw [setLIntegral_markedMeasure μ U u hE hs]
      exact (h_pivotal_truncated_exponential_bound L hL β hβ U u R hR).trans
        (mul_le_mul_right hOff _)
    have hcoef : B * (2 * Real.exp 1) = (K * d ^ j) ^ 2 := by
      dsimp only [B]
      rw [mul_pow K (d ^ j), hKsq, ← pow_mul, Nat.mul_comm j 2, mul_pow (8 : ℝ) d]
      ring
    rw [hcut]
    calc
      (∫⁻ p in Prod.fst ⁻¹' s, X p ^ (2 * j) ∂ν) ≤
          ∫⁻ p in Prod.fst ⁻¹' s, ENNReal.ofReal B * E p ∂ν := lintegral_mono heven
      _ = ENNReal.ofReal B * (∫⁻ p in Prod.fst ⁻¹' s, E p ∂ν) := lintegral_const_mul _ hE
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (2 * Real.exp 1) * χ) := mul_le_mul_right hexp _
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hB, hcoef,
          ENNReal.ofReal_pow (mul_nonneg hK (by positivity)), ENNReal.ofReal_mul hK,
          ENNReal.ofReal_pow hd.le, hcast]
  have hnormalized := dyadic_moment_bound ν j hX hY hYfin χ z (ENNReal.ofReal K) hmass hvol hmom
  have hsqrt_pow : (Real.sqrt ζ) ^ j = ζ ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hζpos.le]
    congr 1
    ring
  let T : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt ζ) ^ j)
  have hpoint (p : Config × Site) : ENNReal.ofReal (t p ^ j) = T * X p ^ j := by
    dsimp only [T, X]
    rw [← ENNReal.ofReal_pow (div_nonneg (ht₀ p) (Real.sqrt_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      mul_div_cancel₀ _ (Real.sqrt_pos.2 hζpos).ne']
  have htj : Measurable fun p => ENNReal.ofReal (t p ^ j) := (ht.pow_const j).ennreal_ofReal
  change (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (t (ω, v) ^ j) ∂μ) ≤ _
  rw [← lintegral_markedMeasure μ U u htj]
  simp_rw [hpoint]
  rw [lintegral_const_mul _ (hX.pow_const j)]
  refine (mul_le_mul_right hnormalized T).trans_eq ?_
  dsimp only [T]
  rw [hsqrt_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) * K),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
  dsimp only [χ, ζ]
  ac_rfl

end Z6

end
