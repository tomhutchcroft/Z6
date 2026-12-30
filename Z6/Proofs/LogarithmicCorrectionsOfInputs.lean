module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Sec8
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.ENatENNReal
public import Z6.Statements.CriticalIntensity
public import Z6.Statements.Susceptibility
public import Z6.Statements.VolumeSecondMoment
public import Z6.Statements.SpatialSecondMoment

/-! * `amp:amplitudes`;
* `amp:intensity`;
* `boot:continuation#subcritical-time-range`
(`Z6.subcritical_susceptibility_time_bijection_after_entry`);
* `main:amplitudes#beta-c-finite` (`Z6.criticalIntensity_lt_top`);
* `entry:walk#beta-c-lower-bound` (`Z6.entry_walk_critical_intensity_lower_bound`);
* the flow variables (`Z6.flow_variables`).

The paper assembles the theorem from the amplitude theorem (`G, V, S` in the time `t = log χ`, with
`C₄ c_V²/c_S³ = 2/21`) and its corollary (`χ, ζ, ξ` in `ε = β_c - β`) with the same constants. -/

public section

open MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Z6

namespace TopAmplitudes

/-- An asymptotic equivalence `f ~ c t^p` along a nontrivial filter on which `t → ∞`
determines the constant `c`. -/
private lemma const_eq_of_isEquivalent {α : Type*} {l : Filter α} [l.NeBot]
    {f t : α → ℝ} {p c c' : ℝ} (ht : Tendsto t l atTop)
    (h : f ~[l] fun x => c * t x ^ p) (h' : f ~[l] fun x => c' * t x ^ p) : c = c' := by
  have hpos : ∀ᶠ x in l, 0 < t x ^ p :=
    (ht.eventually_gt_atTop 0).mono fun x hx => Real.rpow_pos_of_pos hx p
  have e : (fun x => c * t x ^ p) ~[l] fun x => c' * t x ^ p := h.symm.trans h'
  have e2 := e.div (IsEquivalent.refl (u := fun x => t x ^ p))
  have h1 : (fun x => c * t x ^ p) / (fun x => t x ^ p) =ᶠ[l] fun _ => c :=
    hpos.mono fun x hx => by simp [hx.ne']
  have h2 : (fun x => c' * t x ^ p) / (fun x => t x ^ p) =ᶠ[l] fun _ => c' :=
    hpos.mono fun x hx => by simp [hx.ne']
  have e3 : (fun _ : α => c) ~[l] fun _ => c' := (e2.congr_left h1).congr_right h2
  exact (tendsto_const_nhds_iff.mp (e3.tendsto_nhds tendsto_const_nhds)).symm

end TopAmplitudes

open TopAmplitudes in
theorem logarithmic_corrections_of_inputs
    (h_amp_amplitudes :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        let F := 𝓝[<] βc
        (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => flowLambda L β) ~[F] (fun β => 2 / (21 * flowTime L β)) ∧
        continuumC4 * (cV ^ 2 / cS ^ 3) = 2 / 21)
    (h_amp_intensity :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        let F := 𝓝[<] βc
        let ε (β : ℝ≥0) := (βc : ℝ) - (β : ℝ)
        (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => chiReal L β) ~[F]
          (fun β => |Real.log (ε β)| ^ (2 / 7 : ℝ) / (cG * ε β)) ∧
        (fun β : ℝ≥0 => zetaReal L β) ~[F] (fun β => cV / (cG ^ 2 * (ε β) ^ 2)) ∧
        (fun β : ℝ≥0 => corrLength L β) ~[F]
          (fun β => Real.sqrt (cS / cG) * (ε β) ^ (-(1 / 2) : ℝ) *
            |Real.log (ε β)| ^ (5 / 42 : ℝ)))
    (h_subcritical_time_range :
    ∀ (L : ℕ), 1 ≤ L →
    ∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L ∧
      let I : Set ℝ≥0 := {β | β₀ ≤ β ∧ (β : ℝ≥0∞) < criticalIntensity L}
      let t : ℝ≥0 → ℝ := fun β => flowTime L β
      StrictMonoOn t I ∧ Set.BijOn t I (Set.Ici (entryS0 L)) ∧
      Tendsto (fun β : ℝ≥0 => (β : ℝ≥0∞)) (comap t atTop ⊓ 𝓟 I)
        (𝓝[<] (criticalIntensity L)))
    (h_beta_c_finite : ∀ (L : ℕ), 1 ≤ L → criticalIntensity L < ⊤)
    (h_beta_c_lower_bound : ∀ (L : ℕ),
    (1 : ℝ≥0∞) ≤ criticalIntensity L ∧ 0 < criticalIntensity L)
    (h_flow_variables : ∀ (L : ℕ) (β : ℝ≥0), 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
    susceptibility L β < ⊤ ∧ volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
    flowTime L β = Real.log (susceptibility L β).toReal ∧
    flowG L β = deriv (fun b : ℝ => (susceptibility L b.toNNReal).toReal) β /
      (susceptibility L β).toReal ^ 2 ∧
    flowV L β = (volumeSecondMoment L β).toReal / (susceptibility L β).toReal /
      (susceptibility L β).toReal ^ 2 ∧
    flowS L β = (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
      (susceptibility L β).toReal ∧
    flowLambda L β = 9 / (2 * Real.pi ^ 3) * (flowV L β ^ 2 / flowS L β ^ 3) ∧
    flowB L β = Real.sqrt (flowV L β) / flowG L β ∧
    gRate L β = deriv (fun b => Real.log (flowG L b)) β / (flowG L β * chiReal L β) ∧
    vRate L β = deriv (fun b => Real.log (flowV L b)) β / (flowG L β * chiReal L β) ∧
    uRate L β = deriv (fun b => Real.log (flowS L b)) β / (flowG L β * chiReal L β)) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        9 / (2 * Real.pi ^ 3) * (cV ^ 2 / cS ^ 3) = 2 / 21 ∧
        -- χ ~ |log ε|^(2/7) / (c_G ε), with ε = β_c - β
        (fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β))) ∧
        -- ζ = 𝔼|K|²/χ ~ c_V / (c_G² ε²)
        (fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2)) ∧
        -- ξ = (χ⁻¹ 𝔼 ∑_(x∈K) |x|²)^(1/2) ~ (c_S/c_G)^(1/2) ε^(-1/2) |log ε|^(5/42)
        (fun β : ℝ≥0 =>
            Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal))
          ~[𝓝[<] βc] (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
            |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ)) ∧
        -- G = ∂_β χ / χ² ~ c_G t^(-2/7), with t = log χ
        (fun β : ℝ≥0 =>
            deriv (fun b : ℝ => (susceptibility L b.toNNReal).toReal) β /
              (susceptibility L β).toReal ^ 2)
          ~[𝓝[<] βc] (fun β => cG * Real.log (susceptibility L β).toReal ^ (-(2 / 7) : ℝ)) ∧
        -- V = ζ / χ² ~ c_V t^(-4/7)
        (fun β : ℝ≥0 =>
            (volumeSecondMoment L β).toReal / (susceptibility L β).toReal /
              (susceptibility L β).toReal ^ 2)
          ~[𝓝[<] βc] (fun β => cV * Real.log (susceptibility L β).toReal ^ (-(4 / 7) : ℝ)) ∧
        -- S = ξ² / χ ~ c_S t^(-1/21)
        (fun β : ℝ≥0 =>
            (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
              (susceptibility L β).toReal)
          ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) := by
  obtain ⟨LA, hLA1, hA⟩ := h_amp_amplitudes
  obtain ⟨LI, -, hI⟩ := h_amp_intensity
  refine ⟨max LA LI, fun L hL => ?_⟩
  have hLA : LA ≤ L := le_trans (le_max_left _ _) hL
  have hLI : LI ≤ L := le_trans (le_max_right _ _) hL
  have hL1 : 1 ≤ L := le_trans hLA1 hLA
  -- `β_c` is finite (main:amplitudes#beta-c-finite) and positive
  -- (entry:walk#beta-c-lower-bound).
  obtain ⟨βc, hβc⟩ : ∃ βc : ℝ≥0, criticalIntensity L = βc :=
    ⟨_, (ENNReal.coe_toNNReal (h_beta_c_finite L hL1).ne).symm⟩
  have hβc0 : 0 < βc := by
    have h0 := (h_beta_c_lower_bound L).2
    rw [hβc] at h0
    exact_mod_cast h0
  obtain ⟨βA, hβA, -, cG, cV, cS, -, -, -, hA⟩ := hA L hLA
  obtain ⟨βI, hβI, -, dG, dV, dS, hdG, hdV, hdS, hI⟩ := hI L hLI
  obtain rfl : βA = βc := ENNReal.coe_injective (hβA.symm.trans hβc)
  obtain rfl : βI = βA := ENNReal.coe_injective (hβI.symm.trans hβA)
  obtain ⟨-, -, -, hAV, hAS, -, hC4⟩ := hA
  obtain ⟨-, -, hIG, hIV, hIS, hIchi, hIzeta, hIxi⟩ := hI
  have : (𝓝[<] βI).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hβc0⟩
  -- `t = log χ → ∞` as `β ↑ β_c` (boot:continuation#subcritical-time-range): `t` is strictly
  -- increasing on `[β₀, β_c)` and maps it onto `[s₀, ∞)`.
  have hAt : Tendsto (fun β : ℝ≥0 => flowTime L β) (𝓝[<] βI) atTop := by
    obtain ⟨β₀, -, -, hmono, hbij, -⟩ := h_subcritical_time_range L hL1
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨b, ⟨hb₀, hbc⟩, hbM⟩ :=
      hbij.surjOn (Set.mem_Ici.2 (le_max_right M (entryS0 L)))
    have hbβ : b < βI := by rw [hβA] at hbc; exact_mod_cast hbc
    have h1 : ∀ᶠ β : ℝ≥0 in 𝓝[<] βI, b < β := nhdsWithin_le_nhds (lt_mem_nhds hbβ)
    have h2 : ∀ᶠ β : ℝ≥0 in 𝓝[<] βI, β < βI := self_mem_nhdsWithin
    filter_upwards [h1, h2] with β hbβ' hβ
    have hβI : β₀ ≤ β ∧ (β : ℝ≥0∞) < criticalIntensity L :=
      ⟨hb₀.trans hbβ'.le, by rw [hβA]; exact_mod_cast hβ⟩
    have := hmono ⟨hb₀, hbc⟩ hβI hbβ'
    simp only at hbM this
    linarith [le_max_left M (entryS0 L)]
  have eV : cV = dV := const_eq_of_isEquivalent hAt hAV hIV
  have eS : cS = dS := const_eq_of_isEquivalent hAt hAS hIS
  subst eV eS
  have hev : ∀ᶠ β : ℝ≥0 in 𝓝[<] βI, 0 < β ∧ (β : ℝ≥0∞) < criticalIntensity L := by
    have h1 : ∀ᶠ β : ℝ≥0 in 𝓝[<] βI, 0 < β :=
      nhdsWithin_le_nhds (lt_mem_nhds hβc0)
    have h2 : ∀ᶠ β : ℝ≥0 in 𝓝[<] βI, β < βI := self_mem_nhdsWithin
    filter_upwards [h1, h2] with β hβ0 hβ
    exact ⟨hβ0, by rw [hβA]; exact_mod_cast hβ⟩
  have hFV := hev.mono fun β hβ => h_flow_variables L β hβ.1 hβ.2
  have hchi : (fun β : ℝ≥0 => chiReal L β) = fun β => (susceptibility L β).toReal :=
    funext fun β => by simp [chiReal]
  have hzeta : (fun β : ℝ≥0 => zetaReal L β) =
      fun β => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal :=
    funext fun β => by simp [zetaReal, chiReal]
  have hxi : (fun β : ℝ≥0 => corrLength L β) =
      fun β => Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal) :=
    funext fun β => by simp [corrLength, xiSqReal, chiReal]
  refine ⟨βI, hβA, hβc0, dG, cV, cS, hdG, hdV, hdS, hC4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hchi]; exact hIchi
  · rw [← hzeta]; exact hIzeta
  · rw [← hxi]; exact hIxi
  · refine (hIG.congr_left (hFV.mono fun β h => h.2.2.2.2.1)).congr_right ?_
    exact hFV.mono fun β h => by simp only [h.2.2.2.1]
  · refine (hIV.congr_left (hFV.mono fun β h => h.2.2.2.2.2.1)).congr_right ?_
    exact hFV.mono fun β h => by simp only [h.2.2.2.1]
  · refine (hIS.congr_left (hFV.mono fun β h => h.2.2.2.2.2.2.1)).congr_right ?_
    exact hFV.mono fun β h => by simp only [h.2.2.2.1]

end Z6

end
