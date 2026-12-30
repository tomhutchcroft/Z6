module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Law
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Model.Monotonicity
import PercLib.Analysis.SpreadOutWalk.Defs

/-!
# First-derivative tree bound

Proof: for `β < β'` below `β_c`, the mean value theorem applied to each `τ_z` on `[β, β']` bounds
the increment `τ_z(β') - τ_z(β)` by `(β' - β)` times the pointwise pivotal bound `(J ⋆ τ ⋆ τ)(z)`
at `β'` (it is nondecreasing in the intensity). Summing over `z` with `∑ J = 1` gives `χ(β') -
χ(β) ≤ (β' - β) χ(β')²`; the right derivative of `χ` at `β` is then at most `χ(β)²` by continuity.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary814

open DiscreteConvolution

abbrev Pt := Fin 6 → ℤ

/-- The two-point function as a real function of a real intensity. -/
noncomputable abbrev tau (L : ℕ) (b : ℝ) (z : Pt) : ℝ := (twoPoint L b.toNNReal z).toReal

/-- The pointwise pivotal bound. -/
noncomputable abbrev S (L : ℕ) (b : ℝ) (z : Pt) : ℝ := (interaction L ⋆ᵣ₊ (tau L b ⋆ᵣ₊ tau L b)) z

private theorem conv_eq_tsum (f g : Pt → ℝ) (x : Pt) :
    (f ⋆ᵣ₊ g) x = ∑' y, f y * g (x - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : Pt ≃ DiscreteConvolution.addFiber x :=
    { toFun := fun y => ⟨(y, x - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, hab⟩ := ab
        have h : a + b = x := DiscreteConvolution.mem_addFiber.1 hab
        subst h
        simp }
  exact (e.tsum_eq fun ab => f ab.1.1 * g ab.1.2).symm

private theorem conv_nonneg {F G : Pt → ℝ} (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (z : Pt) :
    0 ≤ (F ⋆ᵣ₊ G) z := by
  rw [conv_eq_tsum]
  exact tsum_nonneg fun y => mul_nonneg (hF _) (hG _)

private theorem conv_summable_tsum {F G : Pt → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : Summable F) (hG : Summable G) :
    Summable (F ⋆ᵣ₊ G) ∧ ∑' z, (F ⋆ᵣ₊ G) z = (∑' x, F x) * ∑' x, G x := by
  let u : Pt × Pt → ℝ := fun p => F p.1 * G (p.2 - p.1)
  let e : Pt × Pt ≃ Pt × Pt :=
    { toFun := fun p => (p.1, p.1 + p.2)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hprod : Summable fun p : Pt × Pt => F p.1 * G p.2 := hF.mul_of_nonneg hG hF0 hG0
  have hu : Summable u := by
    rw [← e.summable_iff]
    refine hprod.congr fun p => ?_
    simp [u, e]
  have hus : Summable (u ∘ Prod.swap) := (Equiv.prodComm Pt Pt).summable_iff.mpr hu
  have hconv : (F ⋆ᵣ₊ G) = fun z => ∑' y, (u ∘ Prod.swap) (z, y) := by
    funext z
    rw [conv_eq_tsum]
    rfl
  rw [hconv]
  refine ⟨hus.prod, ?_⟩
  rw [← hus.tsum_prod]
  have h2 : ∑' p : Pt × Pt, (u ∘ Prod.swap) p = ∑' p : Pt × Pt, u p :=
    (Equiv.prodComm Pt Pt).tsum_eq u
  rw [h2, ← e.tsum_eq u]
  have : ∑' p : Pt × Pt, u (e p) = ∑' p : Pt × Pt, F p.1 * G p.2 := by
    refine tsum_congr fun p => ?_
    simp [u, e]
  rw [this]
  exact (tsum_mul_tsum_of_summable_norm (by simpa only [Real.norm_eq_abs] using hF.abs)
    (by simpa only [Real.norm_eq_abs] using hG.abs)).symm

private theorem tsum_interaction_eq_one {L : ℕ} (hL : 1 ≤ L) :
    ∑' z : Fin 6 → ℤ, interaction L z = 1 := by
  rw [Bridge.interaction_eq_boxStep]
  exact PercLib.Analysis.tsum_boxStep (by decide) hL

private theorem twoPoint_mono_intensity (L : ℕ) {β γ : ℝ≥0} (h : β ≤ γ) (x : Pt) :
    twoPoint L β x ≤ twoPoint L γ x := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem x)) ?_
  intro A B hAB
  by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · simp [Set.indicator_apply, hx]

private theorem tau_nonneg (L : ℕ) (b : ℝ) (z : Pt) : 0 ≤ tau L b z := ENNReal.toReal_nonneg

private theorem tau_mono (L : ℕ) {b b' : ℝ} (h : b ≤ b') (z : Pt) : tau L b z ≤ tau L b' z :=
  ENNReal.toReal_mono (twoPoint_ne_top L _ z) (twoPoint_mono_intensity L (Real.toNNReal_mono h) z)

private theorem summable_tau {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    Summable (tau L b) := summable_twoPoint_toReal hb

private theorem tsum_tau {L : ℕ} (b : ℝ) : ∑' z, tau L b z = chiReal L b := by
  simp only [tau, chiReal]
  rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L _), tsum_twoPoint]

def Facts (L : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
    DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) x ∧
    ∀ z : Pt, DifferentiableWithinAt ℝ (fun b => tau L b z) (Set.Ici 0) x ∧
      Summable (fun w => tau L x w * tau L x (z - w)) ∧
      Summable (fun w => interaction L w * (tau L x ⋆ᵣ₊ tau L x) (z - w)) ∧
      derivWithin (fun b => tau L b z) (Set.Ici 0) x ≤ S L x z

private theorem S_mono {L : ℕ} (hF : Facts L) {b b' : ℝ} (hb0 : 0 ≤ b) (hbb : b ≤ b')
    (hb : ENNReal.ofReal b < criticalIntensity L) (hb' : ENNReal.ofReal b' < criticalIntensity L)
    (z : Pt) : S L b z ≤ S L b' z := by
  have h0 := (hF b hb0 hb).2
  have h1 := (hF b' (hb0.trans hbb) hb').2
  have inner : ∀ u, (tau L b ⋆ᵣ₊ tau L b) u ≤ (tau L b' ⋆ᵣ₊ tau L b') u := fun u => by
    rw [conv_eq_tsum, conv_eq_tsum]
    exact Summable.tsum_le_tsum
      (fun y => mul_le_mul (tau_mono L hbb _) (tau_mono L hbb _) (tau_nonneg L _ _)
        (tau_nonneg L _ _)) (h0 u).2.1 (h1 u).2.1
  show (interaction L ⋆ᵣ₊ _) z ≤ (interaction L ⋆ᵣ₊ _) z
  rw [conv_eq_tsum, conv_eq_tsum]
  exact Summable.tsum_le_tsum
    (fun w => mul_le_mul_of_nonneg_left (inner _) (Bridge.interaction_nonneg L w))
    (h0 z).2.2.1 (h1 z).2.2.1

private theorem S_summable {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    Summable (S L b) ∧ ∑' z, S L b z = chiReal L b ^ 2 := by
  have hτ := summable_tau hb
  obtain ⟨h1, h2⟩ := conv_summable_tsum (tau_nonneg L b) (tau_nonneg L b) hτ hτ
  obtain ⟨h3, h4⟩ := conv_summable_tsum (Bridge.interaction_nonneg L)
    (conv_nonneg (tau_nonneg L b) (tau_nonneg L b)) (Bridge.summable_interaction L) h1
  refine ⟨h3, ?_⟩
  show ∑' z, (interaction L ⋆ᵣ₊ _) z = _
  rw [h4, h2, tsum_interaction_eq_one hL, tsum_tau, one_mul, sq]

/-- Mean value step: the increment of `τ_z` is at most `(β' - β)` times the bound at `β'`. -/
private theorem tau_increment {L : ℕ} (hF : Facts L) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (z : Pt) :
    tau L b z - tau L a z ≤ (b - a) * S L b z := by
  have hcrit : ∀ x : ℝ, x ≤ b → ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx) hb
  have hcont : ContinuousOn (fun x => tau L x z) (Set.Icc a b) := fun x hx =>
    (((hF x (ha.trans hx.1) (hcrit x hx.2)).2 z).1.continuousWithinAt).mono
      (fun y hy => ha.trans hy.1)
  have hdiff : DifferentiableOn ℝ (fun x => tau L x z) (Set.Ioo a b) := fun x hx =>
    (((hF x (ha.trans hx.1.le) (hcrit x hx.2.le)).2 z).1.differentiableAt
      (Ici_mem_nhds (ha.trans_lt hx.1))).differentiableWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (fun x => tau L x z) hab hcont hdiff
  have hc0 : 0 ≤ c := ha.trans hc.1.le
  have hcc := hcrit c hc.2.le
  have hder : deriv (fun x => tau L x z) c ≤ S L b z := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_lt hc.1))]
    exact ((hF c hc0 hcc).2 z).2.2.2.trans (S_mono hF hc0 hc.2.le hcc hb z)
  rw [hcd, div_le_iff₀ (sub_pos.2 hab)] at hder
  linarith

/-- The increment of `χ`. -/
private theorem chi_increment {L : ℕ} (hL : 1 ≤ L) (hF : Facts L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b - chiReal L a ≤ (b - a) * chiReal L b ^ 2 := by
  have ha' : ENNReal.ofReal a < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab.le) hb
  obtain ⟨hS, hS2⟩ := S_summable hL hb
  rw [← hS2, ← tsum_tau, ← tsum_tau, ← (summable_tau hb).tsum_sub (summable_tau ha'),
    ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun z => tau_increment hF ha hab hb z)
    ((summable_tau hb).sub (summable_tau ha')) (hS.mul_left _)

/-- The core: `χ' ≤ χ²` from the facts. -/
theorem core {L : ℕ} (hL : 1 ≤ L) (hF : Facts L) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ENNReal.ofReal β < criticalIntensity L) :
    DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
      derivWithin (chiReal L) (Set.Ici 0) β ≤ chiReal L β ^ 2 := by
  have hd := (hF β hβ0 hβ).1
  refine ⟨hd, ?_⟩
  have hsl : Tendsto (slope (chiReal L) β) (𝓝[>] β) (𝓝 (derivWithin (chiReal L) (Set.Ici 0) β)) := by
    have := hasDerivWithinAt_iff_tendsto_slope.1 hd.hasDerivWithinAt
    refine this.mono_left (nhdsWithin_mono _ ?_)
    intro y hy
    exact ⟨hβ0.trans hy.le, hy.ne'⟩
  have hcont : Tendsto (fun b => chiReal L b ^ 2) (𝓝[>] β) (𝓝 (chiReal L β ^ 2)) :=
    ((hd.continuousWithinAt.tendsto).mono_left
      (nhdsWithin_mono _ (fun y hy => hβ0.trans (le_of_lt hy)))).pow 2
  have hev : ∀ᶠ b in 𝓝[>] β, ENNReal.ofReal b < criticalIntensity L :=
    ((ENNReal.continuous_ofReal.tendsto β).eventually (gt_mem_nhds hβ)).filter_mono
      nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hsl hcont ?_
  filter_upwards [hev, self_mem_nhdsWithin] with b hb hbβ
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hbβ), mul_comm]
  exact chi_increment hL hF hβ0 hbβ hb

end Auxiliary814

/-- Conditional on the box truncation, the uniform integrability and the pivotal pointwise
inequalities (the box-to-lattice step is the termwise mean value argument below, which needs only
the last input). -/
theorem chi_deriv_le_chi_sq_of_inputs
    (_h_box_truncation : ∀ (L : ℕ),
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
    (_h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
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
    (h_entry_pivotal_pointwise_inequalities : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let J := interaction L
    let χ := chiReal L β
    let G := flowG L β
    let atom : (Fin 6 → ℤ) → ℝ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ) : ℕ → (Fin 6 → ℤ) → ℝ
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    let τ (b : ℝ) z := (twoPoint L b.toNNReal z).toReal
    let μ := normalizedTwoPoint L β
    0 < G ∧
    DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
    (∀ n : ℕ, Summable (convPow J n) ∧ Summable (convPow (τ β) n)) ∧
    (∀ z, let f := fun b => τ b z
      let fμ := fun b : ℝ => normalizedTwoPoint L b.toNNReal z
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ fμ (Set.Ici 0) β ∧
      Summable (fun w => τ β w * τ β (z - w)) ∧
      Summable (fun w => μ w * μ (z - w)) ∧
      Summable (fun w => J w * (τ β ⋆ᵣ₊ τ β) (z - w)) ∧
      Summable (fun w => J w * (μ ⋆ᵣ₊ μ) (z - w)) ∧
      derivWithin f (Set.Ici 0) β ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z ∧
      sigmaLaw L β z ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z ∧
      timeDeriv L fμ β ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z - μ z) ∧
    (∀ a r : ℕ, 1 ≤ r → ∀ z,
      let f := fun b => (convPow J a ⋆ᵣ₊ convPow (τ b) r) z
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
      Summable (fun w => convPow J (a + 1) w * convPow (τ β) (r + 1) (z - w)) ∧
      derivWithin f (Set.Ici 0) β / (G * χ ^ 2) ≤
        ((r : ℝ) / G) * (χ ^ 2)⁻¹ * (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (r + 1)) z))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
    derivWithin (chiReal L) (Set.Ici 0) β ≤ chiReal L β ^ 2 := by
  have hF : Auxiliary814.Facts L := by
    intro x hx0 hx
    have hb : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := hx
    have e : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
    obtain ⟨_, hχ, _, _, hz, _⟩ := h_entry_pivotal_pointwise_inequalities L hL x.toNNReal hb
    rw [e] at hχ
    refine ⟨hχ, fun z => ?_⟩
    obtain ⟨h1, _, h3, _, h5, _, h7, _⟩ := hz z
    rw [e] at h1 h3 h5 h7
    exact ⟨h1, h3, h5, h7⟩
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  exact Auxiliary814.core hL hF β.coe_nonneg hβ'

end Z6
