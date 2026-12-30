module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux2
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux3
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux4
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.FlowVariables

/-!
# The pivotal inequality and its normalized forms

The conditional theorem `entry_pivotal_pointwise_inequalities_of_inputs` takes the first merger
loss estimate `entry_first_merger_loss` as its one input. Its pointwise bound `∂_β τ ≤ J ⋆ τ ⋆ τ`
is converted to the real convolution, to the normalized and time forms by the quotient rule and
`∂_β χ = G χ²`, and to the convolution powers by differentiating the series termwise with a
summable bound, using that `τ` increases with the intensity.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary527

open DiscreteConvolution Set

theorem conv_const_mul_right (k : ℝ) (f g : Pt → ℝ) (z : Pt) :
    (f ⋆ᵣ₊ (fun x => k * g x)) z = k * (f ⋆ᵣ₊ g) z := by
  rw [conv_eq_tsum, conv_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun y => by ring

theorem conv_const_mul_both (k : ℝ) (f g : Pt → ℝ) (z : Pt) :
    ((fun x => k * f x) ⋆ᵣ₊ (fun x => k * g x)) z = k * k * (f ⋆ᵣ₊ g) z := by
  rw [conv_eq_tsum, conv_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun y => by ring

theorem summable_cpR {p : Pt → ℝ≥0∞} (hp : ∑' x, p x ≠ ⊤) (n : ℕ) :
    Summable (cpR (fun x => (p x).toReal) n) := by
  rw [cpR_eq hp]
  refine ENNReal.summable_toReal ?_
  rw [tsum_cpE]; exact ENNReal.pow_ne_top hp

theorem toReal_jE (L : ℕ) : (fun x => (jE L x).toReal) = interaction L := by
  funext x
  exact ENNReal.toReal_ofReal (Bridge.interaction_nonneg L x)

end Auxiliary527

open Auxiliary527 Set DiscreteConvolution

theorem entry_pivotal_pointwise_inequalities_of_inputs
    (h_entry_first_merger_loss : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let K2 := J ⋆ᵣ₊ τ2
      let upper := τ2 ⋆ᵣ₊ (fun z => τ z * K2 z)
      ∀ z, let f := fun b : ℝ => (twoPoint L b.toNNReal z).toReal
        let loss := (K2 z).toReal - derivWithin f (Set.Ici 0) β
        DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧ K2 z < ⊤ ∧ upper z < ⊤ ∧
          0 ≤ loss ∧ loss ≤ (upper z).toReal)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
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
        ((r : ℝ) / G) * (χ ^ 2)⁻¹ * (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (r + 1)) z) := by
  intro J χ G atom convPow τ μ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hB0 : (0 : ℝ) ≤ β := β.2
  have hFL : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal c < criticalIntensity L → ∀ z : Pt,
      DifferentiableWithinAt ℝ (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) (Set.Ici 0) c ∧
        dtau L c z ≤ ((jE L ⋆ᵣ₊ (tauE L c ⋆ᵣ₊ tauE L c)) z).toReal := by
    intro c hc0 hc z
    have hlt : (c.toNNReal : ℝ≥0∞) < criticalIntensity L := hc
    have h := h_entry_first_merger_loss L c.toNNReal hlt
    obtain ⟨hd, -, -, h0, -⟩ := h z
    rw [Real.coe_toNNReal c hc0] at hd h0
    exact ⟨hd, sub_nonneg.1 h0⟩
  have hcp : ∀ (K : Pt → ℝ) (n : ℕ), convPow K n = cpR K n := by
    intro K n; cases n <;> rfl
  have hGpos : 0 < G := Auxiliary243.flowG_pos hL hβ
  have hχpos : 0 < χ := chiReal_pos hβ'
  have hχne : χ ≠ 0 := hχpos.ne'
  have hGχ : derivWithin (chiReal L) (Ici 0) (β : ℝ) = G * χ ^ 2 := by
    have h' : chiReal L (β : ℝ) ≠ 0 := hχne
    simp only [G, χ, flowG]; field_simp
  have hchi : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) (β : ℝ) :=
    differentiableWithinAt_of_derivWithin_ne_zero (by rw [hGχ]; positivity)
  have hτ : ∑' x, tauE L (β : ℝ) x ≠ ⊤ := tsum_tauE_ne_top hβ'
  have hJ := tsum_jE_ne_top L
  have hτfun : ∀ b : ℝ, τ b = fun x => (tauE L b x).toReal := fun b => rfl
  have hJfun : J = fun x => (jE L x).toReal := (toReal_jE L).symm
  refine ⟨hGpos, hchi, hchi.log hχne, ?_, ?_, ?_⟩
  · intro n
    rw [hcp, hcp, hτfun, hJfun]
    exact ⟨summable_cpR hJ n, summable_cpR hτ n⟩
  · intro z f fμ
    have hd : DifferentiableWithinAt ℝ f (Ici 0) (β : ℝ) := (hFL β hB0 hβ' z).1
    have hμ : μ = fun x => χ⁻¹ * τ β x := by
      funext x
      simp only [μ, normalizedTwoPoint, τ, χ, Real.toNNReal_coe, div_eq_inv_mul]
    have hττ : (fun x => ((tauE L (β : ℝ) ⋆ᵣ₊ tauE L (β : ℝ)) x).toReal) = (τ β ⋆ᵣ₊ τ β) := by
      funext x
      exact conv_toReal (tauE_ne_top L _) (tauE_ne_top L _) x
    have hK2 : ((jE L ⋆ᵣ₊ (tauE L (β : ℝ) ⋆ᵣ₊ tauE L (β : ℝ))) z).toReal =
        (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z := by
      rw [conv_toReal (ne_top_of_tsum hJ) (ne_top_of_tsum (tsum_conv_ne_top hτ hτ)) z, hττ, hJfun]
    have hdtau : derivWithin f (Ici 0) (β : ℝ) ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z := by
      rw [← hK2]; exact (hFL β hB0 hβ' z).2
    have hμμ : (μ ⋆ᵣ₊ μ) = fun x => χ⁻¹ * χ⁻¹ * (τ β ⋆ᵣ₊ τ β) x := by
      funext x; rw [hμ]; exact conv_const_mul_both _ _ _ x
    have hJμμ : (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z = χ⁻¹ * χ⁻¹ * (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z := by
      rw [hμμ]; exact conv_const_mul_right _ _ _ z
    have hfμ : ∀ x ∈ Ici (0 : ℝ), fμ x = f x / chiReal L x := by
      intro x hx
      simp only [fμ, f, τ, normalizedTwoPoint, Real.coe_toNNReal x hx]
    have hσ : derivWithin f (Ici 0) (β : ℝ) / (G * χ ^ 2) ≤
        G⁻¹ * ((J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z) := by
      rw [hJμμ]
      calc _ ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z / (G * χ ^ 2) :=
            div_le_div_of_nonneg_right hdtau (by positivity)
        _ = _ := by field_simp
    have hsJ : Summable (fun w => J w * (τ β ⋆ᵣ₊ τ β) (z - w)) := by
      have := summable_conv_term hJ (tsum_conv_ne_top hτ hτ) z
      refine this.congr fun w => ?_
      rw [congrFun (toReal_jE L) w, congrFun hττ (z - w)]
    refine ⟨hd, ?_, summable_conv_term hτ hτ z, ?_, hsJ, ?_, hdtau, ?_, ?_⟩
    · exact (hd.div hchi hχne).congr hfμ (hfμ _ hB0)
    · refine ((summable_conv_term hτ hτ z).mul_right (χ⁻¹ * χ⁻¹)).congr fun w => ?_
      rw [hμ]; simp only [hτfun]; ring
    · rw [hμμ]
      refine (hsJ.mul_left (χ⁻¹ * χ⁻¹)).congr fun w => ?_
      show _ = J w * (χ⁻¹ * χ⁻¹ * (τ β ⋆ᵣ₊ τ β) (z - w))
      ring
    · exact hσ
    · have h1 : HasDerivWithinAt (fun b => f b / chiReal L b)
          ((derivWithin f (Ici 0) (β : ℝ) * χ - f (β : ℝ) * (G * χ ^ 2)) / χ ^ 2)
          (Ici 0) (β : ℝ) := by
        have := hd.hasDerivWithinAt.div hchi.hasDerivWithinAt hχne
        rwa [hGχ] at this
      have h2 := h1.congr hfμ (hfμ _ hB0)
      have hval := h2.derivWithin (uniqueDiffOn_Ici 0 (β : ℝ) hB0)
      rw [timeDeriv_eq fμ hB0 hβ', hval]
      have hμz : μ z = χ⁻¹ * f (β : ℝ) := by rw [hμ]
      have e : (derivWithin f (Ici 0) (β : ℝ) * χ - f (β : ℝ) * (G * χ ^ 2)) / χ ^ 2 / (G * χ) =
          derivWithin f (Ici 0) (β : ℝ) / (G * χ ^ 2) - χ⁻¹ * f (β : ℝ) := by
        field_simp
      rw [e, hμz]
      linarith
  · intro a r hr z f
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hderiv : HasDerivWithinAt f
        (∑' w, (cpE (jE L) a w).toReal * (dE L (β : ℝ) n (z - w)).toReal) (Ici 0) (β : ℝ) := by
      have hf : f = fun c : ℝ => (cpR (fun x => (jE L x).toReal) a ⋆ᵣ₊
          cpR (fun x => (tauE L c x).toReal) (n + 1)) z := by
        funext c
        show (convPow J a ⋆ᵣ₊ convPow (τ c) (n + 1)) z = _
        rw [hcp J a, hcp (τ c) (n + 1), hJfun]
        rfl
      rw [hf]
      exact hasDerivWithinAt_conv_cpE hFL a n hB0 hβ' z
    have hD := hderiv.derivWithin (uniqueDiffOn_Ici 0 (β : ℝ) hB0)
    have hbound := conv_dE_le hFL hB0 hβ' a n z
    have hX : ((cpE (jE L) (a + 1) ⋆ᵣ₊ cpE (tauE L (β : ℝ)) (n + 1 + 1)) z).toReal =
        (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (n + 1 + 1)) z := by
      rw [hcp J (a + 1), hcp (τ β) (n + 1 + 1), hJfun,
        conv_toReal (cpE_ne_top hJ _) (cpE_ne_top hτ _)]
      rw [← cpR_eq hJ, ← cpR_eq hτ]
      rfl
    refine ⟨hderiv.differentiableWithinAt, ?_, ?_⟩
    · have := summable_conv_term (f := cpE (jE L) (a + 1)) (g := cpE (tauE L (β : ℝ)) (n + 1 + 1))
        (by rw [tsum_cpE]; exact ENNReal.pow_ne_top hJ)
        (by rw [tsum_cpE]; exact ENNReal.pow_ne_top hτ) z
      refine this.congr fun w => ?_
      rw [hcp J (a + 1), hcp (τ β) (n + 1 + 1), hJfun, hτfun (β : ℝ), cpR_eq hJ, cpR_eq hτ]
    · rw [hD]
      calc _ ≤ (((n + 1 : ℕ) : ℝ) * ((cpE (jE L) (a + 1) ⋆ᵣ₊
              cpE (tauE L (β : ℝ)) (n + 1 + 1)) z).toReal) / (G * χ ^ 2) :=
            div_le_div_of_nonneg_right hbound (by positivity)
        _ = _ := by rw [hX]; field_simp

end Z6
