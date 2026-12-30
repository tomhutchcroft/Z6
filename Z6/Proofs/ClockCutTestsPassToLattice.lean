module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.ClockCutTestsPassToLatticeAux
public import Z6.Proofs.ClockCutTestsPassToLatticeAux2
import Z6.Bridge.Law
import Z6.Foundations.TwoPoint
import Z6.Foundations.TwoPoint.Translation

/-!
# Clock cut tests pass to the lattice

The free-box tests with a fixed set of selected bonds are integrable on the lattice and converge to
the lattice values; the switching identity for the selected bonds holds on the lattice. The
conditional theorem takes the two inputs of the statement as premises: `h_box_truncation` is not
used by the argument given here, since the box convergence is proved directly.
-/

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6.Auxiliary1016

/-- Integrability from a measurable function dominated by a function of finite integral. -/
theorem integrable_of_dom {μ : Measure (Bond → Bool)} {f : (Bond → Bool) → ℝ} {D : (Bond → Bool) → ℝ≥0∞}
    (hf : Measurable f) (hD : ∫⁻ ω, D ω ∂μ < ⊤) (h : ∀ ω, ‖f ω‖ₑ ≤ D ω) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono h) hD⟩

/-- Dominated convergence with an extended-nonnegative dominating function and a
configuration-wise eventually-constant limit. -/
theorem tendsto_of_dom {μ : Measure (Bond → Bool)} {F : ℕ → (Bond → Bool) → ℝ}
    {f : (Bond → Bool) → ℝ} {D : (Bond → Bool) → ℝ≥0∞} (hFm : ∀ m, Measurable (F m))
    (hD : Measurable D) (hDfin : ∫⁻ ω, D ω ∂μ < ⊤) (hb : ∀ m ω, ‖F m ω‖ₑ ≤ D ω)
    (hlim : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, F m ω = f ω) :
    Tendsto (fun m => ∫ ω, F m ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  have hDae : ∀ᵐ ω ∂μ, D ω < ⊤ := ae_lt_top hD hDfin.ne
  refine tendsto_integral_of_dominated_convergence (fun ω => (D ω).toReal)
    (fun m => (hFm m).aestronglyMeasurable) ?_ ?_ ?_
  · exact integrable_toReal_of_lintegral_ne_top hD.aemeasurable hDfin.ne
  · intro m
    filter_upwards [hDae] with ω hω
    refine (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 ?_
    rw [ofReal_norm]
    exact hb m ω
  · filter_upwards [hlim] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun m hm => hm.symm)

/-- Finite cluster-size moments at the root `0`, from the uniform integrability input. -/
theorem lintegral_encard_pow_zero_lt_top {L : ℕ} {β : ℝ≥0}
    (hUI : ∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β' : ℝ≥0) (_ : β' ≤ β),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β') atTop (𝓝 0)) (k : ℕ) :
    ∫⁻ ω, (((cluster ω 0).encard : ℕ∞) : ℝ≥0∞) ^ k ∂percolationMeasure L β < ⊤ := by
  have hE : Measurable fun ω : Bond → Bool => (((cluster ω 0).encard : ℕ∞) : ℝ≥0∞) ^ k :=
    (Measurable.of_discrete.comp
      (measurable_encard.comp (Bridge.measurable_cluster 0))).pow_const k
  obtain ⟨M, hM⟩ := ((tendsto_order.1 (hUI k)).2 1 one_pos).exists
  have h1 : ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
      ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β < 1 :=
    lt_of_le_of_lt (le_iSup₂ (f := fun (β' : ℝ≥0) (_ : β' ≤ β) =>
      ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β') β le_rfl) hM
  have hs : MeasurableSet {ω : Bond → Bool | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k} :=
    measurableSet_le measurable_const hE
  rw [← lintegral_add_compl _ hs]
  refine ENNReal.add_lt_top.2 ⟨h1.trans ENNReal.one_lt_top, ?_⟩
  calc ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k}ᶜ,
        ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β
      ≤ ∫⁻ _ in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k}ᶜ, (M : ℝ≥0∞)
          ∂percolationMeasure L β :=
        setLIntegral_mono measurable_const fun ω hω => le_of_lt (not_le.1 hω)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) (measure_lt_top _ _)

/-- Translation covariance of the cluster-size moments. -/
theorem lintegral_encard_pow_at (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) (k : ℕ) :
    ∫⁻ ω, (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ k ∂percolationMeasure L β =
      ∫⁻ ω, (((cluster ω 0).encard : ℕ∞) : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
  have h := lintegral_cluster_add L β 0 x (fun K => (((K.encard : ℕ∞)) : ℝ≥0∞) ^ k)
  simp only [zero_add] at h
  rw [h]
  refine lintegral_congr fun ω => ?_
  rw [(add_left_injective x).injOn.encard_image]

/-- The dominating function has finite integral. -/
theorem lintegral_domF_lt_top {L : ℕ} {β : ℝ≥0}
    (hUI : ∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β' : ℝ≥0) (_ : β' ≤ β),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β') atTop (𝓝 0))
    (C : ℝ) (a : ℕ) (x : Fin 6 → ℤ) :
    ∫⁻ ω, domF C a x ω ∂percolationMeasure L β < ⊤ := by
  have hpt : ∀ ω, domF C a x ω ≤
      (ENNReal.ofReal (C + 1) * 2 ^ a) * (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ (2 * a) := by
    intro ω
    unfold domF
    have hx : (1 : ℝ≥0∞) ≤ (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) := by
      have : (1 : ℕ∞) ≤ (cluster ω x).encard :=
        Set.one_le_encard_iff_nonempty.2 ⟨x, mem_cluster_self ω x⟩
      exact_mod_cast ENat.toENNReal_le.2 this
    have h1 : (1 : ℝ≥0∞) + (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ 2 ≤
        2 * (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ 2 := by
      have : (1 : ℝ≥0∞) ≤ (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ 2 := one_le_pow₀ hx
      calc (1 : ℝ≥0∞) + _ ≤ _ + _ := add_le_add this le_rfl
        _ = _ := (two_mul _).symm
    calc ENNReal.ofReal (C + 1) * (1 + (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ 2) ^ a
        ≤ ENNReal.ofReal (C + 1) * (2 * (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ 2) ^ a :=
          mul_le_mul' le_rfl (pow_le_pow_left' h1 a)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm 2 a, mul_assoc]
  have hc : (ENNReal.ofReal (C + 1) * 2 ^ a) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  calc ∫⁻ ω, domF C a x ω ∂percolationMeasure L β
      ≤ ∫⁻ ω, (ENNReal.ofReal (C + 1) * 2 ^ a) *
          (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ (2 * a) ∂percolationMeasure L β :=
        lintegral_mono hpt
    _ = (ENNReal.ofReal (C + 1) * 2 ^ a) *
          ∫⁻ ω, (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ (2 * a) ∂percolationMeasure L β :=
        lintegral_const_mul' _ _ hc
    _ < ⊤ := by
        rw [lintegral_encard_pow_at]
        exact ENNReal.mul_lt_top hc.lt_top (lintegral_encard_pow_zero_lt_top hUI _)

/-- Opening the bonds of `R` keeps a finite integral finite. -/
theorem lintegral_opened_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β) (R : Finset Bond)
    (hR : ∀ e ∈ R, bondRate L e = entryJ L) (G : (Bond → Bool) → ℝ≥0∞) (hG : Measurable G)
    (hfin : ∫⁻ ω, G ω ∂percolationMeasure L β < ⊤) :
    ∫⁻ ω, G (openedF R ω) ∂percolationMeasure L β < ⊤ := by
  classical
  have hpat := switching_pattern_lintegral (percolationProfile L β) R true G hG
  have hprob := switching_pattern_probability (percolationProfile L β) R true
  have hc : (bernoulliPi (percolationProfile L β)) {ω | ∀ e ∈ R, ω e = true} ≠ 0 := by
    rw [hprob]
    refine Finset.prod_ne_zero_iff.2 fun e he => ?_
    simp only [ite_true]
    refine ENNReal.coe_ne_zero.2 fun h0 => ?_
    have hr : ((unitInterval.toNNReal (percolationProfile L β e) : ℝ)) = 0 :=
      congrArg (fun z : ℝ≥0 => (z : ℝ)) h0
    rw [unitInterval.coe_toNNReal, coe_percolationProfile, hR e he] at hr
    have hbj : (0 : ℝ) < (β : ℝ) * entryJ L := mul_pos (NNReal.coe_pos.mpr hβ0) (entryJ_pos hL)
    have : Real.exp (-(β : ℝ) * entryJ L) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  have hle : ∫⁻ ω, (if ∀ e ∈ R, ω e = true then
        G (fun e => if e ∈ R then true else ω e) else 0) ∂bernoulliPi (percolationProfile L β) ≤
      ∫⁻ ω, G ω ∂percolationMeasure L β := by
    refine lintegral_mono fun ω => ?_
    by_cases h : ∀ e ∈ R, ω e = true
    · rw [ite_eq_left h]
      exact le_of_eq (congrArg G (openedF_eq_self h))
    · rw [ite_eq_right h]
      exact zero_le
  rw [hpat] at hle
  by_contra hcon
  have htop : ∫⁻ ω, G (openedF R ω) ∂percolationMeasure L β = ⊤ := not_lt_top_iff.1 hcon
  have : ∫⁻ ω, G (fun e => if e ∈ R then true else ω e) ∂bernoulliPi (percolationProfile L β) = ⊤ :=
    htop
  rw [this, ENNReal.mul_top hc] at hle
  exact absurd (lt_of_le_of_lt hle hfin) (lt_irrefl _)

/-- Almost every cluster of a root with a finite first moment is finite. -/
theorem ae_finite_cluster_of_lintegral {μ : Measure (Bond → Bool)} (τ : (Bond → Bool) → (Bond → Bool))
    (hτ : Measurable τ) (x : Fin 6 → ℤ)
    (hfin : ∫⁻ ω, (((cluster (τ ω) x).encard : ℕ∞) : ℝ≥0∞) ∂μ < ⊤) :
    ∀ᵐ ω ∂μ, (cluster (τ ω) x).Finite := by
  have hE : Measurable fun ω : Bond → Bool => (((cluster (τ ω) x).encard : ℕ∞) : ℝ≥0∞) :=
    Measurable.of_discrete.comp (measurable_encard.comp ((Bridge.measurable_cluster x).comp hτ))
  filter_upwards [ae_lt_top hE hfin.ne] with ω hω
  refine Set.encard_ne_top_iff.1 fun h => ?_
  rw [h] at hω
  simp at hω

/-- The switching identity for the real-valued tests. -/
theorem switching_real {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β) (R : Finset Bond)
    (hR : ∀ e ∈ R, bondRate L e = entryJ L) (x y : Fin 6 → ℤ) (ψ : ℕ → ℝ)
    (hit : Integrable (testF x y R ψ) (percolationMeasure L β))
    (hic : Integrable (closedF x y R ψ) (percolationMeasure L β)) :
    entryJ L ^ R.card * ∫ ω, closedF x y R ψ ω ∂percolationMeasure L β =
      switchingFactor L β ^ R.card * ∫ ω, testF x y R ψ ω ∂percolationMeasure L β := by
  have hmt := measurable_testF x y R ψ
  have hp := switching_rate_identity hL hβ0 R hR (fun ω => ENNReal.ofReal (testF x y R ψ ω))
    (ENNReal.measurable_ofReal.comp hmt)
  have hn := switching_rate_identity hL hβ0 R hR (fun ω => ENNReal.ofReal (-testF x y R ψ ω))
    (ENNReal.measurable_ofReal.comp hmt.neg)
  have hcp : ∀ ω, (if ∀ e ∈ R, ω e = false then
      ENNReal.ofReal (testF x y R ψ (fun e => if e ∈ R then true else ω e)) else 0) =
      ENNReal.ofReal (closedF x y R ψ ω) := by
    intro ω
    by_cases h : ∀ e ∈ R, ω e = false
    · rw [ite_eq_left h]
      unfold closedF
      rw [ite_eq_left h]
      rfl
    · rw [ite_eq_right h]
      unfold closedF
      rw [ite_eq_right h]
      simp
  have hcn : ∀ ω, (if ∀ e ∈ R, ω e = false then
      ENNReal.ofReal (-testF x y R ψ (fun e => if e ∈ R then true else ω e)) else 0) =
      ENNReal.ofReal (-closedF x y R ψ ω) := by
    intro ω
    by_cases h : ∀ e ∈ R, ω e = false
    · rw [ite_eq_left h]
      unfold closedF
      rw [ite_eq_left h]
      rfl
    · rw [ite_eq_right h]
      unfold closedF
      rw [ite_eq_right h]
      simp
  have htp : ∀ ω, (if ∀ e ∈ R, ω e = true then ENNReal.ofReal (testF x y R ψ ω) else 0) =
      ENNReal.ofReal (testF x y R ψ ω) := by
    intro ω
    by_cases h : ∀ e ∈ R, ω e = true
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, testF_eq_zero_of_not_open h]
      simp
  have htn : ∀ ω, (if ∀ e ∈ R, ω e = true then ENNReal.ofReal (-testF x y R ψ ω) else 0) =
      ENNReal.ofReal (-testF x y R ψ ω) := by
    intro ω
    by_cases h : ∀ e ∈ R, ω e = true
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, testF_eq_zero_of_not_open h]
      simp
  rw [lintegral_congr hcp, lintegral_congr htp] at hp
  rw [lintegral_congr hcn, lintegral_congr htn] at hn
  have hj : 0 ≤ entryJ L ^ R.card := pow_nonneg (entryJ_pos hL).le _
  have ha : 0 ≤ (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) ^ R.card :=
    pow_nonneg (div_nonneg (entryJ_pos hL).le (switching_factor_pos hL hβ0).le) _
  have hpr := congrArg ENNReal.toReal hp
  have hnr := congrArg ENNReal.toReal hn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hj,
    ENNReal.toReal_ofReal ha] at hpr hnr
  have hsw : switchingFactor L β = entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) := rfl
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hic,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hit, hsw, mul_sub, mul_sub, hpr, hnr]

/-- The core statement in terms of the explicit test functionals. -/
theorem core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hUI : ∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β' : ℝ≥0) (_ : β' ≤ β),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β') atTop (𝓝 0))
    (x y : Fin 6 → ℤ) (R : Finset Bond) (hR : ∀ e ∈ R, bondRate L e = entryJ L)
    (ψ : ℕ → ℝ) (a : ℕ) (C : ℝ) (hψ : ∀ N, |ψ N| ≤ C * (1 + (N : ℝ)) ^ a) :
    Integrable (testF x y R ψ) (percolationMeasure L β) ∧
    Integrable (closedF x y R ψ) (percolationMeasure L β) ∧
    (∀ m, Integrable (testF x y R ψ ∘ cfgT m) (percolationMeasure L β) ∧
      Integrable (closedF x y R ψ ∘ cfgT m) (percolationMeasure L β)) ∧
    Tendsto (fun m => ∫ ω, testF x y R ψ (cfgT m ω) ∂percolationMeasure L β) atTop
      (𝓝 (∫ ω, testF x y R ψ ω ∂percolationMeasure L β)) ∧
    Tendsto (fun m => ∫ ω, closedF x y R ψ (cfgT m ω) ∂percolationMeasure L β) atTop
      (𝓝 (∫ ω, closedF x y R ψ ω ∂percolationMeasure L β)) ∧
    entryJ L ^ R.card * ∫ ω, closedF x y R ψ ω ∂percolationMeasure L β =
      switchingFactor L β ^ R.card * ∫ ω, testF x y R ψ ω ∂percolationMeasure L β := by
  have hD := lintegral_domF_lt_top hUI C a x
  have hDo := lintegral_opened_lt_top hL hβ0 R hR (domF C a x) (measurable_domF C a x) hD
  have hit : Integrable (testF x y R ψ) (percolationMeasure L β) :=
    integrable_of_dom (measurable_testF x y R ψ) hD (norm_testF_le hψ x y R)
  have hic : Integrable (closedF x y R ψ) (percolationMeasure L β) :=
    integrable_of_dom (measurable_closedF x y R ψ) hDo (norm_closedF_le hψ x y R)
  have h1 : ∫⁻ ω, (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ∂percolationMeasure L β < ⊤ := by
    have := lintegral_encard_pow_at L β x 1
    simp only [pow_one] at this ⊢
    rw [this]
    simpa only [pow_one] using lintegral_encard_pow_zero_lt_top hUI 1
  have hmE : Measurable fun ω : Bond → Bool => (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) :=
    Measurable.of_discrete.comp (measurable_encard.comp (Bridge.measurable_cluster x))
  have h1o := lintegral_opened_lt_top hL hβ0 R hR _ hmE h1
  have hK : ∀ᵐ ω ∂percolationMeasure L β, (cluster ω x).Finite :=
    ae_finite_cluster_of_lintegral id measurable_id x h1
  have hKo : ∀ᵐ ω ∂percolationMeasure L β, (cluster (openedF R ω) x).Finite :=
    ae_finite_cluster_of_lintegral (openedF R) (measurable_openedF R) x h1o
  refine ⟨hit, hic, fun m => ⟨?_, ?_⟩, ?_, ?_, switching_real hL hβ0 R hR x y ψ hit hic⟩
  · exact integrable_of_dom ((measurable_testF x y R ψ).comp (measurable_cfgT m)) hD
      fun ω => (norm_testF_le hψ x y R _).trans (domF_mono C a x (cfgT_le m ω))
  · exact integrable_of_dom ((measurable_closedF x y R ψ).comp (measurable_cfgT m)) hDo
      fun ω => (norm_closedF_le hψ x y R _).trans
        (domF_mono C a x (openedF_mono R (cfgT_le m ω)))
  · refine tendsto_of_dom (D := domF C a x)
      (fun m => (measurable_testF x y R ψ).comp (measurable_cfgT m)) (measurable_domF C a x) hD
      (fun m ω => (norm_testF_le hψ x y R _).trans (domF_mono C a x (cfgT_le m ω))) ?_
    filter_upwards [hK] with ω hω
    obtain ⟨m0, hm0⟩ := exists_box_of_finite hω
    exact eventually_atTop.2 ⟨m0, fun m hm => testF_cfgT y R ψ (hm0 m hm)⟩
  · refine tendsto_of_dom (D := fun ω => domF C a x (openedF R ω))
      (fun m => (measurable_closedF x y R ψ).comp (measurable_cfgT m))
      ((measurable_domF C a x).comp (measurable_openedF R)) hDo
      (fun m ω => (norm_closedF_le hψ x y R _).trans
        (domF_mono C a x (openedF_mono R (cfgT_le m ω)))) ?_
    filter_upwards [hKo] with ω hω
    obtain ⟨m0, hm0⟩ := exists_box_of_finite hω
    obtain ⟨m1, hm1⟩ := exists_box_of_finset R
    exact eventually_atTop.2 ⟨max m0 m1, fun m hm =>
      closedF_cfgT y ψ (hm1 m ((le_max_right _ _).trans hm)) (hm0 m ((le_max_left _ _).trans hm))⟩

end Z6.Auxiliary1016

namespace Z6

/-- Conditional form of `clock_cut_tests_pass_to_lattice`: the premises are the statements of
`box_truncation` and `subcritical_uniform_integrability`. The second supplies the finite
cluster-size moments; the first is not needed by the argument. -/
theorem clock_cut_tests_pass_to_lattice_of_inputs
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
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
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x y : Site) (R : Finset Bond)
    (hR : ∀ e ∈ R, bondRate L e = entryJ L)
    (ψ : ℕ → ℝ) (a : ℕ) (C : ℝ) (hψ : ∀ N, |ψ N| ≤ C * (1 + (N : ℝ)) ^ a) :
    open Classical in
    let cfg (m : ℕ) (ω : Bond → Bool) : Bond → Bool := fun e =>
      if ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ) then ω e else false
    let opened (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let test (ω : Bond → Bool) : ℝ :=
      if y ∈ cluster ω x ∧ (↑R : Set Bond) ⊆ pivotalBonds ω x y then
        ψ (pivotalDist ω x y) else 0
    let closedTest (ω : Bond → Bool) : ℝ :=
      if ∀ e ∈ R, ω e = false then test (opened ω) else 0
    let μ := percolationMeasure L β
    Integrable test μ ∧ Integrable closedTest μ ∧
    (∀ m, Integrable (test ∘ cfg m) μ ∧ Integrable (closedTest ∘ cfg m) μ) ∧
    Tendsto (fun m => ∫ ω, test (cfg m ω) ∂μ) atTop (𝓝 (∫ ω, test ω ∂μ)) ∧
    Tendsto (fun m => ∫ ω, closedTest (cfg m ω) ∂μ) atTop (𝓝 (∫ ω, closedTest ω ∂μ)) ∧
    entryJ L ^ R.card * (∫ ω, closedTest ω ∂μ) =
      switchingFactor L β ^ R.card * (∫ ω, test ω ∂μ) := by
  have _hbox := h_box_truncation
  obtain ⟨-, hUI, -⟩ := h_subcritical_uniform_integrability L hL β hβ
  exact Auxiliary1016.core hL hβ0 hUI x y R hR ψ a C hψ

end Z6
