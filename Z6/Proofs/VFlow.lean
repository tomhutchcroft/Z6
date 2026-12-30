module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.VFlowAux
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Bridge.Critical
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-!
# Evolution of `v = γ_V`

The twice differentiability of `χ` and `m₂` (the box-to-lattice transfer for these quantities) comes
from PercLib's analyticity of the cluster moments of a transitive finite-range model below
criticality, extended to the origin in `Z6.Proofs.VFlowAux` (the statement is on `[0, β_c)` with
one-sided derivatives at `0`). Of the inputs only the normalization `Ê D₁ = 1` of the moment
generator is used (it gives `G > 0`). With `c = χ`, `m = m₂` analytic near `β`: `v = m' c / (m c')
- 3` and `g = c c'' / c'^2 - 2`, and the flow equation is calculus.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary822

private noncomputable def m2R (L : ℕ) (b : ℝ) : ℝ := (volumeSecondMoment L b.toNNReal).toReal

private theorem chiR_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ 1
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  simp only [pow_one]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

private theorem m2R_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    m2R L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ 2
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  have hfin : volumeSecondMoment L b.toNNReal < ⊤ := volumeSecondMoment_lt_top hb
  have hχ : PercLib.Percolation.Bond.chi
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0 ≠ ⊤ := by
    rw [← Bridge.susceptibility_eq_chi]
    exact (susceptibility_lt_top hb).ne
  have hm : Measurable fun ω : PercLib.Percolation.Bond.Config (Fin 6 → ℤ) =>
      ((PercLib.Percolation.Bond.cluster ω 0).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (PercLib.Percolation.Bond.measurable_cluster 0)
  have hfin_ae : ∀ᵐ ω ∂PercLib.Percolation.Bond.law
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal),
      (PercLib.Percolation.Bond.cluster ω 0).Finite := by
    rw [ae_iff]
    exact PercLib.Percolation.Bond.law_cluster_infinite_eq_zero_of_chi_ne_top _ 0 hχ
  have hv := Bridge.volumeSecondMoment_eq L b.toNNReal
  have hlt : ∀ᵐ ω ∂PercLib.Percolation.Bond.law
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal),
      ((PercLib.Percolation.Bond.cluster ω 0).encard : ℝ≥0∞) ^ 2 < ⊤ :=
    ae_lt_top (hm.pow_const 2) (by rw [← hv]; exact hfin.ne)
  rw [m2R, hv, ← integral_toReal (hm.pow_const 2).aemeasurable hlt]
  apply integral_congr_ae
  filter_upwards [hfin_ae] with ω hω
  rw [ENNReal.toReal_pow, hω.encard_eq_coe]
  simp [Set.ncard_def]

private theorem Ico_mem {y b : ℝ} (hy : y ∈ Ico 0 b) : Ico 0 b ∈ 𝓝[Ici 0] y :=
  mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hy.2, fun _ hx => ⟨hx.2, hx.1⟩⟩

private theorem ev_eq {f g : ℝ → ℝ} {y b : ℝ} (hy : y ∈ Ico 0 b)
    (hfg : ∀ x ∈ Ico 0 b, f x = g x) : f =ᶠ[𝓝[Ici 0] y] g := by
  filter_upwards [Ico_mem hy] with x hx using hfg x hx

private theorem dw_eq {f g : ℝ → ℝ} {y b : ℝ} (hy : y ∈ Ico 0 b)
    (hfg : ∀ x ∈ Ico 0 b, f x = g x) (hg : DifferentiableAt ℝ g y) :
    derivWithin f (Ici 0) y = deriv g y :=
  ((ev_eq hy hfg).derivWithin_eq (hfg y hy)).trans
    (hg.derivWithin (uniqueDiffOn_Ici 0 y hy.1))

private theorem flowV_eq {L : ℕ} (x : ℝ) :
    flowV L x = m2R L x / chiReal L x ^ 3 := by
  simp only [flowV, zetaReal, m2R]
  rw [div_div]; ring_nf

private theorem core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hGpos : 0 < flowG L β) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
    timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
      (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2) - 3 * gRate L β := by
  intro m₂
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβ0 : (0 : ℝ) ≤ β := β.2
  obtain ⟨g1, b1, hb1, hbc1, han1, hge1⟩ := ext_moment L 1 hβ0 hβ'
  obtain ⟨g2, b2, hb2, hbc2, han2, hge2⟩ := ext_moment L 2 hβ0 hβ'
  set b := min b1 b2 with hb
  have hβb : (β : ℝ) < b := lt_min hb1 hb2
  have hβI : (β : ℝ) ∈ Ico 0 b := ⟨hβ0, hβb⟩
  have hcrit : ∀ x ∈ Ico 0 b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hx.2.le.trans (min_le_left _ _))) hbc1
  have hI1 : ∀ x ∈ Ico 0 b, x ∈ Ico 0 b1 := fun x hx => ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hI2 : ∀ x ∈ Ico 0 b, x ∈ Ico 0 b2 := fun x hx => ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have e1 : ∀ x ∈ Ico 0 b, chiReal L x = g1 x := fun x hx =>
    (chiR_eq (hcrit x hx)).trans (hge1 x (hI1 x hx)).symm
  have e2 : ∀ x ∈ Ico 0 b, m2R L x = g2 x := fun x hx =>
    (m2R_eq (hcrit x hx)).trans (hge2 x (hI2 x hx)).symm
  have a1 : ∀ x ∈ Ico 0 b, AnalyticAt ℝ g1 x := fun x hx => han1 x (hI1 x hx)
  have a2 : ∀ x ∈ Ico 0 b, AnalyticAt ℝ g2 x := fun x hx => han2 x (hI2 x hx)
  have cpos : ∀ x ∈ Ico 0 b, 0 < g1 x := fun x hx => by
    rw [← e1 x hx]; exact chiReal_pos (hcrit x hx)
  have mpos : ∀ x ∈ Ico 0 b, 0 < g2 x := fun x hx => by
    rw [← e2 x hx]
    have h1 := flowV_pos (hcrit x hx)
    rw [flowV_eq] at h1
    have h2 := chiReal_pos (hcrit x hx)
    have := (div_pos_iff_of_pos_right (pow_pos h2 3)).1 h1
    exact this
  -- derivatives on the interval
  have d1 : ∀ x ∈ Ico 0 b, derivWithin (chiReal L) (Ici 0) x = deriv g1 x := fun x hx =>
    dw_eq hx e1 (a1 x hx).differentiableAt
  have d2 : ∀ x ∈ Ico 0 b, derivWithin m₂ (Ici 0) x = deriv g2 x := fun x hx =>
    dw_eq hx (fun y hy => e2 y hy) (a2 x hx).differentiableAt
  have hG : ∀ x ∈ Ico 0 b, flowG L x = deriv g1 x / g1 x ^ 2 := fun x hx => by
    rw [flowG, d1 x hx, e1 x hx]
  have hlogc : ∀ x ∈ Ico 0 b, HasDerivAt (fun y => Real.log (g1 y))
      (deriv g1 x / g1 x) x := fun x hx =>
    (a1 x hx).differentiableAt.hasDerivAt.log (cpos x hx).ne'
  have dT : ∀ x ∈ Ico 0 b, derivWithin (flowTime L) (Ici 0) x = deriv g1 x / g1 x := fun x hx => by
    have := dw_eq (f := flowTime L) (g := fun y => Real.log (g1 y)) hx
      (fun y hy => by rw [flowTime, e1 y hy]) (hlogc x hx).differentiableAt
    rw [this, (hlogc x hx).deriv]
  -- the rate v
  have hlogV : ∀ x ∈ Ico 0 b, Real.log (flowV L x) = Real.log (g2 x) - 3 * Real.log (g1 x) :=
    fun x hx => by
      rw [flowV_eq, e1 x hx, e2 x hx, Real.log_div (mpos x hx).ne' (pow_pos (cpos x hx) 3).ne',
        Real.log_pow]
      norm_num
  have hlogVd : ∀ x ∈ Ico 0 b, HasDerivAt (fun y => Real.log (g2 y) - 3 * Real.log (g1 y))
      (deriv g2 x / g2 x - 3 * (deriv g1 x / g1 x)) x := fun x hx =>
    ((a2 x hx).differentiableAt.hasDerivAt.log (mpos x hx).ne').sub ((hlogc x hx).const_mul 3)
  let A : ℝ → ℝ := fun x => (deriv g2 x / g2 x - 3 * (deriv g1 x / g1 x)) / (deriv g1 x / g1 x)
  have vA : ∀ x ∈ Ico 0 b, vRate L x = A x := fun x hx => by
    have := dw_eq (f := fun y => Real.log (flowV L y))
      (g := fun y => Real.log (g2 y) - 3 * Real.log (g1 y)) hx
      (fun y hy => hlogV y hy) (hlogVd x hx).differentiableAt
    unfold vRate timeDeriv
    rw [this, (hlogVd x hx).deriv, dT x hx]
  -- values at β
  have hc : 0 < g1 β := cpos _ hβI
  have hm : 0 < g2 β := mpos _ hβI
  have hGβ : flowG L β = deriv g1 β / g1 β ^ 2 := hG _ hβI
  have hc'pos : 0 < deriv g1 β := by
    have h : 0 < deriv g1 β / g1 β ^ 2 := hGβ ▸ hGpos
    exact (div_pos_iff_of_pos_right (pow_pos hc 2)).1 h
  have hc'ne : deriv g1 β ≠ 0 := hc'pos.ne'
  have hd1 : HasDerivAt g1 (deriv g1 β) β := (a1 _ hβI).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt g2 (deriv g2 β) β := (a2 _ hβI).differentiableAt.hasDerivAt
  have hd1' : HasDerivAt (deriv g1) (deriv (deriv g1) β) β :=
    (a1 _ hβI).deriv.differentiableAt.hasDerivAt
  have hd2' : HasDerivAt (deriv g2) (deriv (deriv g2) β) β :=
    (a2 _ hβI).deriv.differentiableAt.hasDerivAt
  have hAd : HasDerivAt A _ (β : ℝ) :=
    (((hd2'.div hd2 hm.ne').sub ((hd1'.div hd1 hc.ne').const_mul 3)).div
      (hd1'.div hd1 hc.ne') (div_ne_zero hc'ne hc.ne'))
  -- g
  have hGd : HasDerivAt (fun x => Real.log (deriv g1 x / g1 x ^ 2)) _ (β : ℝ) :=
    (hd1'.div (hd1.pow 2) (pow_ne_zero 2 hc.ne')).log (div_ne_zero hc'ne (pow_ne_zero 2 hc.ne'))
  have hg : gRate L β = deriv (fun x => Real.log (deriv g1 x / g1 x ^ 2)) β /
      (deriv g1 β / g1 β) := by
    have := dw_eq (f := fun y => Real.log (flowG L y))
      (g := fun x => Real.log (deriv g1 x / g1 x ^ 2)) hβI
      (fun y hy => by rw [hG y hy]) hGd.differentiableAt
    unfold gRate timeDeriv
    rw [this, dT _ hβI]
  rw [hGd.deriv] at hg
  -- second derivative of m₂
  have hs2 : derivWithin (derivWithin m₂ (Ici 0)) (Ici 0) β = deriv (deriv g2) β :=
    dw_eq hβI (fun y hy => d2 y hy) hd2'.differentiableAt
  have hTd : timeDeriv L (vRate L) β = deriv A β / (deriv g1 β / g1 β) := by
    have := dw_eq (f := vRate L) (g := A) hβI vA hAd.differentiableAt
    unfold timeDeriv
    rw [this, dT _ hβI]
  have hv0 : vRate L β = A β := vA _ hβI
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [Ico_mem hβI] with y hy
    exact ((a2 y hy).differentiableAt.differentiableWithinAt).congr_of_eventuallyEq
      (ev_eq hy (fun x hx => e2 x hx)) (e2 y hy)
  · exact (hd2'.differentiableAt.differentiableWithinAt).congr_of_eventuallyEq
      (ev_eq hβI (fun y hy => d2 y hy)) (d2 _ hβI)
  · exact (hAd.differentiableAt.differentiableWithinAt).congr_of_eventuallyEq
      (ev_eq hβI vA) (vA _ hβI)
  · have hchi : chiReal L β = g1 β := e1 _ hβI
    have hm2 : m₂ β = g2 β := e2 _ hβI
    rw [hTd, hs2, hg, hAd.deriv, hv0, hGβ, hchi, hm2]
    simp only [A, Pi.pow_apply, Pi.div_apply, Pi.sub_apply]
    generalize deriv g1 β = c' at *
    generalize deriv (deriv g1) β = c'' at *
    generalize deriv g2 β = m' at *
    generalize deriv (deriv g2) β = m'' at *
    generalize g1 β = c at *
    generalize g2 β = m at *
    simp only [Nat.cast_ofNat]
    field_simp
    ring

end Auxiliary822

/-- Conditional form of `v_flow`: the four inputs are premises. -/
theorem v_flow_of_inputs
    (h_spatial_mass_identities : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (spatialSecondMoment L β).toReal = chiReal L β * xiSqReal L β ∧
      chiReal L β * xiSqReal L β = chiReal L β ^ 2 * flowS L β)
    (h_moment_generator : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
      (β : ℝ≥0∞) < criticalIntensity L →
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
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
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
    timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
      (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2) - 3 * gRate L β := by
  have _ := h_spatial_mass_identities
  have _ := h_box_truncation
  have _ := h_subcritical_uniform_integrability
  have hmean := (h_moment_generator L hL β hβ).2.1
  exact Auxiliary822.core hβ (Auxiliary49.flowG_pos_of_mean_one hβ hmean)

end Z6
