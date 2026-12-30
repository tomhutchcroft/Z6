module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Proofs.ClockConnectionThinningInequality
import Z6.Proofs.ClockThinningInequalityFreeBoxLimitAux
import Z6.Proofs.ClockThinningInequalityFreeBoxLimitAux2
import Z6.Foundations.Rerooting
import Z6.Model.Monotonicity

/-!
# The free-box limit of the thinned connection

The observable `1(x in K_0) q^N(0,x)` and the box loss are bounded by one and by the squared
cluster volume. The box configurations converge to the lattice ones as soon as the cluster of the
origin (and of `x`) lies in the box, so dominated convergence passes to the limit; the
closed-pivotal series of the truncated two-point functions converge uniformly, which gives the
convergence of the box derivatives. Conditional on the box truncation and the uniform exponential
tails below the critical intensity; only the tails are used.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Use the free-box coupling of Sec. 2 at both intensities. Truncate the pair loss to roots in the
box. The two sides converge to the lattice expressions on the compact positive subcritical
interval. -/
theorem clock_thinning_inequality_free_box_limit_of_inputs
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
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    {L : ℕ} (hL : 1 ≤ L) {γ β : ℝ≥0}
    (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    open Classical in
    let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
    let q := p γ / p β
    let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
    let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
    let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
    let rhs (r : ℝ) :=
      w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
    let inside (m : ℕ) (u : Site) := ∀ i, |u i| ≤ (m : ℤ)
    let cfg (m : ℕ) (ω : Bond → Bool) : Bond → Bool := fun e =>
      if ∀ u ∈ e.val, inside m u then ω e else false
    let τbox (m : ℕ) (r : ℝ) : ℝ :=
      (percolationMeasure L r.toNNReal {ω | x ∈ cluster (cfg m ω) 0}).toReal
    let lossBox (m : ℕ) (r : ℝ) : ℝ :=
      (∫⁻ ω, (if inside m x ∧ cluster (cfg m ω) 0 ≠ cluster (cfg m ω) x then
        mergeRate L (cluster (cfg m ω) 0) (cluster (cfg m ω) x) ^ 2 else 0)
        ∂percolationMeasure L r.toNNReal).toReal
    let rhsBox (m : ℕ) (r : ℝ) :=
      w r * (lossBox m r - entryJ L * derivWithin (τbox m) (Set.Ici 0) r)
    Integrable f (percolationMeasure L β) ∧ IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
    (∀ m, Integrable (f ∘ cfg m) (percolationMeasure L β) ∧
      IntervalIntegrable (rhsBox m) volume (γ : ℝ) (β : ℝ) ∧
      ∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ), DifferentiableWithinAt ℝ (τbox m) (Set.Ici 0) r) ∧
    Tendsto (fun m => (∫ ω, f (cfg m ω) ∂percolationMeasure L β) - τbox m γ) atTop
      (𝓝 ((∫ ω, f ω ∂percolationMeasure L β) - τ γ)) ∧
    Tendsto (fun m => ∫ r in (γ : ℝ)..(β : ℝ), rhsBox m r) atTop
      (𝓝 (∫ r in (γ : ℝ)..(β : ℝ), rhs r)) := by
  classical
  intro p q τ f w rhs inside cfg τbox lossBox rhsBox
  have hg : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hgb : (γ : ℝ) ≤ β := NNReal.coe_le_coe.mpr hγβ
  have hJ : 0 < entryJ L := entryJ_pos hL
  have hcfg : ∀ m, cfg m = Auxiliary817.tr m := fun m => rfl
  have hf : f = Auxiliary1019.sc x q := rfl
  have hτbox : ∀ m, τbox m = Auxiliary817.fT L x m := fun m => rfl
  have hτ : τ = fun r : ℝ => (twoPoint L r.toNNReal x).toReal := rfl
  -- the thinning ratio lies in [0, 1]
  have hpos : ∀ r : ℝ≥0, 0 < r → 0 < p r := fun r hr =>
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (NNReal.coe_pos.mpr hr) hJ)))
  have hβpos : 0 < β := hγ.trans_le hγβ
  have hq0 : 0 ≤ q := div_nonneg (hpos γ hγ).le (hpos β hβpos).le
  have hq1 : q ≤ 1 := by
    refine (div_le_one (hpos β hβpos)).2 ?_
    show 1 - Real.exp (-((γ : ℝ) * entryJ L)) ≤ 1 - Real.exp (-((β : ℝ) * entryJ L))
    have := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hgb hJ.le))
    linarith
  have hβ' : ∀ r : ℝ, r ≤ β → ((r.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := fun r hr =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr)) hβ
  -- the observable
  have hfm : Measurable f := Auxiliary1019.measurable_score x q
  have hfb : ∀ ω, ‖f ω‖ ≤ 1 := fun ω => by
    rw [Real.norm_eq_abs]; exact Auxiliary1019.abs_score_le hq0 hq1 ω
  have hint : ∀ g : (Bond → Bool) → ℝ, Measurable g → (∀ ω, ‖g ω‖ ≤ 1) →
      Integrable g (percolationMeasure L β) := fun g hg hb =>
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hb)
  have hcm : ∀ m, Measurable (cfg m) := fun m => by
    rw [hcfg m]; exact Auxiliary1019.measurable_tr m
  have hfcm : ∀ m, Measurable (f ∘ cfg m) := fun m => hfm.comp (hcm m)
  -- the derivatives
  obtain ⟨γ', hβγ', hγ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hβ
  have hβγ'' : β < γ' := ENNReal.coe_lt_coe.1 hβγ'
  obtain ⟨⟨c, hc, C, hC⟩, -, -⟩ := h_subcritical_uniform_integrability L hL γ' hγ'
  have h3 : ∀ β' : ℝ≥0, β' ≤ γ' → ∀ n : ℕ,
      percolationMeasure L β' {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (max C 0 * Real.exp (-(c * n))) := fun β' hb n =>
    ((hC β' hb).2.2 n).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have hrγ : ∀ r : ℝ, r ≤ β → r < γ' := fun r hr =>
    lt_of_le_of_lt hr (NNReal.coe_lt_coe.2 hβγ'')
  have hder := fun (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ β) =>
    Auxiliary1019.hasDerivWithinAt_twoPoint hL hγ' x hc (le_max_right C 0) h3 h0 (hrγ r h1)
  set S : ℝ := ∑' e : Bond, (Auxiliary817.Mfun L γ' x e).toReal with hS
  have hgT : ∀ m (r : ℝ), r ≤ β → 0 ≤ Auxiliary817.gT L x m r ∧ Auxiliary817.gT L x m r ≤ S :=
    fun m r hr => Auxiliary1019.gT_bounds hL hγ' x m (hrγ r hr).le
  have hgL : ∀ r : ℝ, r ≤ β → 0 ≤ Auxiliary817.gL L x r ∧ Auxiliary817.gL L x r ≤ S :=
    fun r hr => Auxiliary1019.gL_bounds hL hγ' x (hrγ r hr).le
  have hDT : ∀ m (r : ℝ), 0 ≤ r → derivWithin (τbox m) (Set.Ici 0) r = Auxiliary817.gT L x m r :=
    fun m r hr => by
      rw [hτbox m]
      exact (Auxiliary817.russo_trunc L x m hr).derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hDτ : ∀ r : ℝ, 0 ≤ r → r ≤ β → derivWithin τ (Set.Ici 0) r = Auxiliary817.gL L x r :=
    fun r h0 h1 => by
      rw [hτ]
      exact (hder r h0 h1).1.derivWithin (uniqueDiffOn_Ici 0 r h0)
  -- the loss
  have hVfin : volumeMoment L β 2 ≠ ⊤ := (volumeMoment_lt_top hβ 2).ne
  have hmom : ∀ r : ℝ, r ≤ β →
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L r.toNNReal ≤
        volumeMoment L β 2 := fun r h1 =>
    lintegral_cluster_mono L (Real.toNNReal_le_iff_le_coe.2 h1)
      (Φ := fun A : Set Site => (A.encard : ℝ≥0∞) ^ 2)
      ((Bridge.measurable_coe_encard).pow_const 2)
      (fun A B hAB => pow_le_pow_left' (ENat.toENNReal_le.2 (Set.encard_le_encard hAB)) 2)
  set V : ℝ := (volumeMoment L β 2).toReal with hV
  have hbox_le : ∀ m (r : ℝ), r ≤ β →
      ∫⁻ ω, Auxiliary1019.boxInt L m x ω ∂percolationMeasure L r.toNNReal ≤ volumeMoment L β 2 :=
    fun m r h1 => (lintegral_mono fun ω => Auxiliary1019.boxInt_le L m x ω).trans (hmom r h1)
  have hloss_le : ∀ r : ℝ, r ≤ β →
      ∫⁻ ω, Auxiliary1019.lossInt L x ω ∂percolationMeasure L r.toNNReal ≤ volumeMoment L β 2 :=
    fun r h1 => (lintegral_mono fun ω => Auxiliary1019.lossInt_le L x ω).trans (hmom r h1)
  have hlossBox : ∀ m (r : ℝ), lossBox m r =
      (∫⁻ ω, Auxiliary1019.boxInt L m x ω ∂percolationMeasure L r.toNNReal).toReal := by
    intro m r
    show (∫⁻ ω, _ ∂_).toReal = _
    congr 1
    refine lintegral_congr fun ω => ?_
    simp only [Auxiliary1019.boxInt, Auxiliary1019.boxH, Auxiliary1019.lossInt, hcfg, inside]
    by_cases h1 : ∀ i, |x i| ≤ (m : ℤ) <;>
      by_cases h2 : cluster (Auxiliary817.tr m ω) 0 = cluster (Auxiliary817.tr m ω) x <;> simp [h1, h2]
  have hloss_eq : ∀ r : ℝ, r ≤ β → lossPDisp L r.toNNReal x =
      ∫⁻ ω, Auxiliary1019.lossInt L x ω ∂percolationMeasure L r.toNNReal :=
    fun r hr => Auxiliary1019.lossPDisp_eq (hβ' r hr) x
  have hlossLim : ∀ r : ℝ, r ≤ β →
      Tendsto (fun m => lossBox m r) atTop (𝓝 ((lossPDisp L r.toNNReal x).toReal)) := by
    intro r h1
    have h := Auxiliary1019.tendsto_boxInt (hβ' r h1) x
    rw [hloss_eq r h1]
    have hne : ∫⁻ ω, Auxiliary1019.lossInt L x ω ∂percolationMeasure L r.toNNReal ≠ ⊤ :=
      ne_top_of_le_ne_top hVfin (hloss_le r h1)
    have : (fun m => lossBox m r) =
        fun m => (∫⁻ ω, Auxiliary1019.boxInt L m x ω ∂percolationMeasure L r.toNNReal).toReal :=
      funext fun m => hlossBox m r
    rw [this]
    exact (ENNReal.tendsto_toReal hne).comp h
  -- bounds
  have hw : ∀ r ∈ Set.Icc (γ : ℝ) β, 0 ≤ w r ∧ w r ≤ w β := by
    intro r hr
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (Real.one_le_exp
      (mul_nonneg (by linarith [hr.1]) hJ.le))), mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩
    exact sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (by linarith [hr.2]) hJ.le)) 1
  have hwβ : 0 ≤ w β := (hw β ⟨hgb, le_rfl⟩).1
  set Bd : ℝ := w β * (V + entryJ L * S) with hBd
  have hbnd : ∀ r ∈ Set.Icc (γ : ℝ) β, ∀ A D : ℝ, 0 ≤ A → A ≤ V → 0 ≤ D → D ≤ S →
      ‖w r * (A - entryJ L * D)‖ ≤ Bd := by
    intro r hr A D hA1 hA2 hD1 hD2
    have h1 := mul_le_mul_of_nonneg_left hD2 hJ.le
    have h2 := mul_nonneg hJ.le hD1
    have h3 := mul_nonneg hJ.le (hD1.trans hD2)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw r hr).1]
    have hb : |A - entryJ L * D| ≤ V + entryJ L * S := abs_le.2 ⟨by linarith, by linarith⟩
    exact mul_le_mul (hw r hr).2 hb (abs_nonneg _) hwβ
  have hbound_box : ∀ m, ∀ r ∈ Set.Icc (γ : ℝ) β, ‖rhsBox m r‖ ≤ Bd := by
    intro m r hr
    have h0 : 0 ≤ r := (hg.trans_le hr.1).le
    show ‖w r * (lossBox m r - entryJ L * derivWithin (τbox m) (Set.Ici 0) r)‖ ≤ Bd
    rw [hDT m r h0, hlossBox]
    exact hbnd r hr _ _ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hVfin (hbox_le m r hr.2)) (hgT m r hr.2).1 (hgT m r hr.2).2
  have hbound_rhs : ∀ r ∈ Set.Icc (γ : ℝ) β, ‖rhs r‖ ≤ Bd := by
    intro r hr
    have h0 : 0 ≤ r := (hg.trans_le hr.1).le
    show ‖w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)‖ ≤ Bd
    rw [hDτ r h0 hr.2, hloss_eq r hr.2]
    exact hbnd r hr _ _ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hVfin (hloss_le r hr.2)) (hgL r hr.2).1 (hgL r hr.2).2
  -- measurability
  have hwc : Continuous w := by
    show Continuous fun r : ℝ => (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
    fun_prop
  have hmeasBox : ∀ m, AEStronglyMeasurable (rhsBox m)
      (volume.restrict (Set.Ioc (γ : ℝ) β)) := by
    intro m
    have hm : Measurable fun r : ℝ => w r *
        ((∫⁻ ω, Auxiliary1019.boxH L m x (Auxiliary817.tr m ω) ∂percolationMeasure L r.toNNReal).toReal -
          entryJ L * deriv (Auxiliary817.fT L x m) r) :=
      hwc.measurable.mul ((Auxiliary1019.measurable_boxIntegral L m (Auxiliary1019.boxH L m x)).sub
        (measurable_const.mul (measurable_deriv _)))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hg.trans hr.1
    show _ = w r * (lossBox m r - entryJ L * derivWithin (τbox m) (Set.Ici 0) r)
    rw [hlossBox, hτbox, derivWithin_of_mem_nhds (Ici_mem_nhds hr0)]
    rfl
  have hII : ∀ F : ℝ → ℝ, AEStronglyMeasurable F (volume.restrict (Set.Ioc (γ : ℝ) β)) →
      (∀ r ∈ Set.Icc (γ : ℝ) β, ‖F r‖ ≤ Bd) → IntervalIntegrable F volume (γ : ℝ) β := by
    intro F hF hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hgb]
    refine Integrable.of_bound (C := Bd) hF ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using
      hb r (Set.Ioc_subset_Icc_self hr)
  -- the pointwise limit of the right-hand sides
  have hlim : ∀ r ∈ Set.Icc (γ : ℝ) β, Tendsto (fun m => rhsBox m r) atTop (𝓝 (rhs r)) := by
    intro r hr
    have h0 : 0 ≤ r := (hg.trans_le hr.1).le
    have hT := (hder r h0 hr.2).2
    have hL' := hlossLim r hr.2
    have : (fun m => rhsBox m r) =
        fun m => w r * (lossBox m r - entryJ L * Auxiliary817.gT L x m r) :=
      funext fun m => by
        show w r * (lossBox m r - entryJ L * derivWithin (τbox m) (Set.Ici 0) r) = _
        rw [hDT m r h0]
    rw [this]
    show Tendsto _ _ (𝓝 (w r * ((lossPDisp L r.toNNReal x).toReal -
      entryJ L * derivWithin τ (Set.Ici 0) r)))
    rw [hDτ r h0 hr.2]
    exact (hL'.sub (hT.const_mul _)).const_mul _
  have hmeasRhs : AEStronglyMeasurable rhs (volume.restrict (Set.Ioc (γ : ℝ) β)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeasBox (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using
        hlim r (Set.Ioc_subset_Icc_self hr))
  refine ⟨hint f hfm hfb, hII rhs hmeasRhs hbound_rhs, fun m => ⟨hint (f ∘ cfg m) (hfcm m)
    (fun ω => hfb _), hII _ (hmeasBox m) (hbound_box m), ?_⟩, ?_, ?_⟩
  · intro r hr
    rw [hτbox]
    exact (Auxiliary817.russo_trunc L x m (hg.trans_le hr.1).le).differentiableWithinAt
  · have h1 : Tendsto (fun m => ∫ ω, f (cfg m ω) ∂percolationMeasure L β) atTop
        (𝓝 (∫ ω, f ω ∂percolationMeasure L β)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun m => (hfcm m).aestronglyMeasurable) (integrable_const _)
        (fun m => ae_of_all _ fun ω => hfb _) ?_
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω h0
      have hev := Auxiliary1019.eventually_score_tr (Auxiliary1019.finite_of_encard_enn_ne_top h0) x q
      exact tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)
    have h2 : Tendsto (fun m => τbox m γ) atTop (𝓝 (τ γ)) := Auxiliary817.tendsto_fT L x 0 γ
    exact h1.sub h2
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Bd)
      (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_)
      intervalIntegrable_const ?_
    · rw [Set.uIoc_of_le hgb]; exact hmeasBox m
    · refine ae_of_all _ fun r hr => ?_
      rw [Set.uIoc_of_le hgb] at hr
      exact hbound_box m r (Set.Ioc_subset_Icc_self hr)
    · refine ae_of_all _ fun r hr => ?_
      rw [Set.uIoc_of_le hgb] at hr
      exact hlim r (Set.Ioc_subset_Icc_self hr)

end Z6
