module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Sec9
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Bridge.Sharpness
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.MarkedTransformFactorizedEquationAux2
import Z6.Proofs.MarkedTransformFactorizedEquationAux3
import Z6.Proofs.MarkedTransformFactorizedEquationAux4
import Z6.Proofs.MarkedTransformFactorizedEquationAux6
import Z6.Proofs.MarkedTransformFactorizedEquationAux7
import Z6.Proofs.MarkedTransformFactorizedEquationAux8
import Z6.Proofs.MarkedTransformFactorizedEquationAux9

/-! # Marked transform factorized equation -/

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

public section

namespace Z6

private theorem beta_pos_of_entry {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : 0 ≤ b) (hs : entryS0 L ≤ flowTime L b) : 0 < b := by
  by_contra! h
  have hz : b = 0 := le_antisymm h hb
  have ht : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hspos : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  exact hspos.not_ge (by simpa only [hz, ht] using hs)

theorem marked_transform_factorized_equation_of_inputs_v2
    (h_marked_transform_merger_equation :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (n : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
        let F := fun b : ℝ => markedTransform L b.toNNReal h hh
        let parts := (univ : Finset (Fin (n + 2))).powerset.filter
          (fun I => 0 ∈ I ∧ Iᶜ.Nonempty)
        let Site := Fin 6 → ℤ
        let side := fun I (hI : I.Nonempty) => finLift (markedClusterTest L β h I hI)
        let test := fun (I : parts) (A B : Set Site) =>
          let hp := (mem_filter.mp I.property).2
          side I.1 ⟨0, hp.1⟩ A * side (I.1)ᶜ hp.2 B
        let weight := fun (A B : Set Site) =>
          (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B
        let term := fun I : parts =>
          rootBracketComplex L β (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              ((weight A B).toReal : ℂ) * test I A B) / ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)
        (∀ I : parts, rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, weight A B * ‖test I A B‖ₑ) < ⊤) ∧
        volumeMoment L β (n + 3) < ⊤ ∧ 0 < flowG L β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (β : ℝ) ∧
        HasDerivWithinAt F
          ((flowG L β * chiReal L β : ℝ) •
            ((∑ I : parts, term I) - (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * F β))
          (Set.Ici 0) (β : ℝ))
    (h_polynomial_covariant_merger_factorization :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
        ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          t₀ ≤ flowTime L β → ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
          ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
            (∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ 1 + normalizedVolume L β A ^ m ∧
              ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
            let X := fourierMark θ
            let inner := clusterInner L β
            ‖inner f (contactOperator L β g) - inner f X * inner X g‖ < ε)
    (h_scalar_fourier_profile_comparison :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          EntrySigmaFourthMoment Cσ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ θ : UnitAddTorus (Fin 6),
          let d := flowLambda L β
          let R := max 1 (torusFreqNorm θ * corrLength L β)
          R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
          let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
          let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
          let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
          let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
            (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
          |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
          |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
          ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (h_occupation_continuation_and_operator_limit :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
        let M := 4 * Bbar
        ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
        ∃ K K' : ℕ → ℝ,
        ∀ (ε ς τ W P wide : ℝ),
          0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
        ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
        ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
        ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
        ∀ Klook : ℝ, 0 ≤ Klook →
        ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
          0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
        ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
          radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
        ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
        ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
        ∃ Cfixed > (0 : ℝ),
        ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
          (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
          (∀ T ≥ entryS0 L,
            EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
              rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
              CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs
              Cfixed L T ∧
            ClockStoppedBounds L δ M (entryS0 L) T ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              flowTime L β ∈ Set.Icc (entryS0 L) T →
              flowB L β ≤ M / 2 ∧
              ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
                volumeMoment L β k < ⊤ ∧
                (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
          ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
              |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
              ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
                F22.operatorProfileError L β θ < ENNReal.ofReal ε')
    (h_eventually_bounded_volume_biased_moments :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ (t₀ C : ℝ), 0 < C ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
            ENNReal.ofReal C) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ),
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β →
        ∀ (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
          (∀ i, torusFreqNorm (h i) * corrLength L β ≤ R) →
          let F := fun b : ℝ => markedTransform L b.toNNReal h hh
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          let sub := fun (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) =>
            let g : Fin (I.card - 1 + 1) → UnitAddTorus (Fin 6) :=
              fun i => h ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm i)
            markedTransform L β (Fin.cons (-∑ i, g i) g) (by rw [Fin.sum_univ_succ]; simp)
          let forcing := ∑ I : parts,
            have hp := (mem_filter.mp I.property).2
            sub I.1 (le_trans (by decide : 1 ≤ 2) hp.2.1) *
              sub (I.1)ᶜ (le_trans (by decide : 1 ≤ 2) hp.2.2)
          let parallel := (∑ i, F22.psiAtFrequency L β (h i) : ℝ)
          0 < flowG L β ∧ DifferentiableWithinAt ℝ F (Set.Ici 0) (β : ℝ) ∧
          ‖(flowG L β * chiReal L β)⁻¹ • derivWithin F (Set.Ici 0) (β : ℝ) +
            (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * F β - (parallel • F β + forcing)‖ < ε := by
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, hCe, hCbd, K, K', hocc⟩ :=
    h_occupation_continuation_and_operator_limit (1e-8) 2 (by norm_num) le_rfl (by norm_num)
      (1e-10) (by norm_num) (by norm_num) 0
  obtain ⟨rankMax, -, -, -, γ, ce, -, -, hocc⟩ :=
    hocc 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r1, a1, r2, a2, -, -, -, -, hocc⟩ := hocc 0 0 0 0 1 le_rfl (0 : ℝ) le_rfl
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, hCfixed, Cmom, hCmom, L₀o, hL₀o, hocc⟩ :=
    hocc r1 a1 r2 a2 le_rfl le_rfl le_rfl le_rfl
  obtain ⟨C, hC, L₀s, hs⟩ := h_scalar_fourier_profile_comparison (1e-8) (4 * 2) c₀ K K'
    le_rfl hc₀ hc₀₁ Cσ
  obtain ⟨L₀p, hp⟩ := h_polynomial_covariant_merger_factorization
  obtain ⟨L₀m, hmo⟩ := h_eventually_bounded_volume_biased_moments
  refine ⟨max 1 (max L₀o (max L₀s (max L₀p L₀m))), ?_⟩
  intro L hL n hn R hR ε hε
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLo : L₀o ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLs : L₀s ≤ L := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) hL
  have hLp : L₀p ≤ L := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hL
  have hLm : L₀m ≤ L := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hL
  obtain ⟨-, hhist, -, hlim⟩ := hocc L hLo
  obtain ⟨t₁, C₁, hC₁, hm₁⟩ := hmo L hLm (n + 1)
  obtain ⟨t₂, C₂, hC₂, hm₂⟩ := hmo L hLm n
  set R₀ : ℝ := max 1 R with hR₀
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  set ε1 : ℝ := ε / 2 ^ (n + 3) with hε1def
  have hε1 : 0 < ε1 := by positivity
  set κ : ℝ := C₂ * C * C * R₀ ^ 4 + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set ε'' : ℝ := min ((ε1 / κ) ^ 2) ((4 / R₀) ^ 128) with hε''
  have hε''0 : 0 < ε'' := lt_min (by positivity) (by positivity)
  obtain ⟨t₄, ht₄s, ht₄⟩ := hlim R hR ε'' hε''0
  obtain ⟨t₃, ht₃⟩ := hp L hLp (n + 1) ((n + 2) * R) (by positivity) ε1 hε1
  refine ⟨max (max t₁ t₂) (max t₃ t₄), ?_⟩
  intro β hβ ht h hh hRh
  have ht1 : t₁ ≤ flowTime L β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2 : t₂ ≤ flowTime L β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht3 : t₃ ≤ flowTime L β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht4 : t₄ ≤ flowTime L β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hflow : entryS0 L ≤ flowTime L β := le_trans ht₄s ht4
  have hβpos : 0 < (β : ℝ) := beta_pos_of_entry hL1 β.coe_nonneg hflow
  have hd : 0 < flowLambda L β :=
    flowLambda_pos hL1 hβpos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hdsmall : flowLambda L β < ε'' := by
    have := (ht₄ β hβ ht4).1
    have h1 := abs_nonneg (uRate L β)
    have h2 := abs_nonneg (vRate L β)
    have h3 : flowLambda L β ≤ |flowLambda L β| := le_abs_self _
    linarith
  obtain ⟨hFull, -, -⟩ := hhist (flowTime L β) hflow
  have hEH := hFull.1
  have hSig := hFull.2.2.2.2.1
  have hdle1 : flowLambda L β ≤ (ε1 / κ) ^ 2 := ((hdsmall.trans_le (min_le_left _ _))).le
  have hdle2 : flowLambda L β ≤ (4 / R₀) ^ 128 := ((hdsmall.trans_le (min_le_right _ _))).le
  have hRle := Auxiliary807.le_four_rpow hR₀1 hd hdle2
  have hsqrt : Real.sqrt (flowLambda L β) ≤ ε1 / κ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hdle1⟩
  have hFv : ‖markedTransform L β h hh‖ ≤ C₂ := by
    rw [Auxiliary807.markedTransform_eq_em_erase L β n h hh]
    refine Auxiliary807.norm_em_le hβ h _ C₂ hC₂.le ?_
    have : (Finset.univ.erase (0 : Fin (n + 2))).card - 1 = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    rw [this]
    exact hm₂ β hβ ht2
  have hP : ∀ i, ‖((phi L β (-(h i)) : ℝ) : ℂ) - ((F22.psiAtFrequency L β (h i) : ℝ) : ℂ)‖ *
      ‖markedTransform L β h hh‖ ≤ ε1 := by
    intro i
    have hRi : max 1 (torusFreqNorm (-(h i)) * corrLength L β) ≤
        4 * flowLambda L β ^ (-(1 / 128 : ℝ)) := by
      refine le_trans ?_ hRle
      refine max_le_max le_rfl ?_
      rw [Auxiliary807.torusFreqNorm_neg]
      exact hRh i
    have hsc := hs L hLs (flowTime L β) hEH hSig β hβ hflow le_rfl (-(h i))
    dsimp only at hsc
    obtain ⟨-, h2, -, h4, h5, -⟩ := hsc hRi
    set x : ℝ := torusFreqNorm (-(h i)) * corrLength L β with hx
    have hψ : profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) x)) = (1 + x ^ 2 / 12)⁻¹ :=
      Auxiliary138.point_profile x
    have hψi : F22.psiAtFrequency L β (h i) = (1 + x ^ 2 / 12)⁻¹ := by
      rw [← hψ, F22.psiAtFrequency, hx, Auxiliary807.torusFreqNorm_neg]
    rw [hψi]
    rw [hψ] at h4 h5
    have hpos : 0 < (1 + x ^ 2 / 12)⁻¹ := by positivity
    have hφ : 0 < phi L β (-(h i)) := lt_of_lt_of_le (div_pos hpos hC) h4
    have hclose := Auxiliary807.phi_psi_close (by positivity : 0 ≤ x ^ 2 / 12) hφ hC h2 h5
    have hRR : max 1 x ≤ R₀ := by
      refine max_le_max le_rfl ?_
      rw [hx, Auxiliary807.torusFreqNorm_neg]
      exact hRh i
    have hd0 : 0 ≤ Real.sqrt (flowLambda L β) := Real.sqrt_nonneg _
    have hE : |phi L β (-(h i)) - (1 + x ^ 2 / 12)⁻¹| ≤ C * (C * R₀ ^ 4 * (ε1 / κ)) := by
      refine hclose.trans ?_
      have h1x : (0 : ℝ) ≤ max 1 x := le_trans zero_le_one (le_max_left _ _)
      have : (max 1 x) ^ 4 ≤ R₀ ^ 4 := pow_le_pow_left₀ h1x hRR 4
      gcongr
    have hnorm : ‖((phi L β (-(h i)) : ℝ) : ℂ) - (((1 + x ^ 2 / 12)⁻¹ : ℝ) : ℂ)‖ =
        |phi L β (-(h i)) - (1 + x ^ 2 / 12)⁻¹| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    calc _ ≤ C * (C * R₀ ^ 4 * (ε1 / κ)) * C₂ := by gcongr
      _ = (C₂ * C * C * R₀ ^ 4) * ε1 / κ := by ring
      _ ≤ κ * ε1 / κ := by
          gcongr
          rw [hκ]; linarith
      _ = ε1 := by field_simp
  have hint : ∀ J : Finset (Fin (n + 2)), (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ‖Auxiliary807.mt L β h J (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤ := fun J =>
    Auxiliary807.hint_of_moment hβ h J (n + 1) (by omega)
      (by simpa using Finset.card_le_univ J |>.trans (by simp)) C₁ (hm₁ β hβ ht1)
  have hm := h_marked_transform_merger_equation L hL1 β hβ n h hh
  dsimp only at hm
  obtain ⟨hfin0, -, hG, -, hderiv⟩ := hm
  intro F parts sub forcing parallel
  refine ⟨hG, hderiv.differentiableWithinAt, ?_⟩
  have hder := hderiv.derivWithin (uniqueDiffOn_Ici (0 : ℝ) (β : ℝ) β.coe_nonneg)
  have hGχ : (flowG L β * chiReal L β) ≠ 0 :=
    (mul_pos hG (Auxiliary214.chiReal_pos' hβ)).ne'
  have hFβ : F (β : ℝ) = markedTransform L β h hh := by simp [F]
  set partsM : Finset (Finset (Fin (n + 2))) := (univ : Finset (Fin (n + 2))).powerset.filter
    (fun I => 0 ∈ I ∧ Iᶜ.Nonempty) with hpartsM_def
  have hpartsM : ∀ I, I ∈ partsM ↔ 0 ∈ I ∧ Iᶜ.Nonempty := by
    intro I; simp [partsM]
  have hparts : ∀ I, I ∈ parts ↔ 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card := by
    intro I; simp [parts]
  have hξ : 0 ≤ corrLength L β := by unfold corrLength; exact Real.sqrt_nonneg _
  have hR'' : ∀ I : Finset (Fin (n + 2)),
      torusFreqNorm (-(∑ i ∈ I, h i)) * corrLength L β ≤ (n + 2) * R := by
    intro I
    rw [Auxiliary807.torusFreqNorm_neg]
    calc torusFreqNorm (∑ i ∈ I, h i) * corrLength L β
        ≤ (∑ i ∈ I, torusFreqNorm (h i)) * corrLength L β := by
          gcongr; exact Auxiliary807.torusFreqNorm_sum_le h I
      _ = ∑ i ∈ I, torusFreqNorm (h i) * corrLength L β := Finset.sum_mul _ _ _
      _ ≤ ∑ _i ∈ I, R := Finset.sum_le_sum fun i _ => hRh i
      _ = I.card * R := by simp
      _ ≤ (n + 2) * R := by
          gcongr
          have : I.card ≤ n + 2 := by simpa using Finset.card_le_univ I
          exact_mod_cast this
  have hfin1 : ∀ I : Finset (Fin (n + 2)), 0 ∈ I → Iᶜ.Nonempty →
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B) *
            ‖Auxiliary807.mt L β h I A * Auxiliary807.mt L β h Iᶜ B.1‖ₑ) < ⊤ := by
    intro I h0 hne
    have := hfin0 ⟨I, (hpartsM I).mpr ⟨h0, hne⟩⟩
    dsimp only at this
    convert this using 8
    congr 1
    · exact (congrFun (Auxiliary807.finLift_markedClusterTest L β h I ⟨0, h0⟩) _).symm
    · exact (congrFun (Auxiliary807.finLift_markedClusterTest L β h Iᶜ hne) _).symm
  have hcore := Auxiliary807.core_at hβ hG hn h hh hint (n + 1) le_rfl ((n + 2) * R) ε1 hε1
    (fun θ hθ f g hf hg hb => ht₃ β hβ ht3 θ hθ f g hf hg hb) hR'' hfin1
    (fun i => F22.psiAtFrequency L β (h i)) hP partsM parts hpartsM hparts
  have hder2 : derivWithin F (Set.Ici 0) (β : ℝ) =
      ((flowG L β * chiReal L β : ℝ) • (∑ I ∈ partsM, Auxiliary807.Tm L β h I -
        (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * markedTransform L β h hh)) := by
    have e1 : markedTransform L (β : ℝ).toNNReal h hh = markedTransform L β h hh := by simp
    rw [hder]
    simp only [e1]
    congr 2
    rw [← Finset.sum_coe_sort partsM (Auxiliary807.Tm L β h)]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold Auxiliary807.Tm
    congr 2
    funext ω A
    refine tsum_congr fun B => ?_
    congr 2
    · exact congrFun (Auxiliary807.finLift_markedClusterTest L β h I.1 _) _
    · exact congrFun (Auxiliary807.finLift_markedClusterTest L β h I.1ᶜ _) _
  have hforce : forcing = ∑ I ∈ parts, Auxiliary807.Em L β h I * Auxiliary807.Em L β h Iᶜ := by
    simp only [forcing]
    rw [← Finset.sum_coe_sort parts (fun I => Auxiliary807.Em L β h I * Auxiliary807.Em L β h Iᶜ)]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hp := (hparts I.1).mp I.2
    exact congrArg₂ (· * ·)
      (Auxiliary807.sub_eq_em L β h I.1 (le_trans (by decide : 1 ≤ 2) hp.2.1))
      (Auxiliary807.sub_eq_em L β h I.1ᶜ (le_trans (by decide : 1 ≤ 2) hp.2.2))
  rw [hder2, inv_smul_smul₀ hGχ, hFβ, hforce]
  have e : ∑ I ∈ partsM, Auxiliary807.Tm L β h I - (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) *
      markedTransform L β h hh + (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * markedTransform L β h hh -
      (parallel • markedTransform L β h hh +
        ∑ I ∈ parts, Auxiliary807.Em L β h I * Auxiliary807.Em L β h Iᶜ) =
      ∑ I ∈ partsM, Auxiliary807.Tm L β h I - ((∑ i, F22.psiAtFrequency L β (h i)) •
        markedTransform L β h hh + ∑ I ∈ parts, Auxiliary807.Em L β h I * Auxiliary807.Em L β h Iᶜ) := by
    simp only [parallel]
    ring
  rw [e]
  refine hcore.trans_eq ?_
  rw [hε1def]
  field_simp
  ring

end Z6
