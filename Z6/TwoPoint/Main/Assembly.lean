module

public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Main.Differential
public import Z6.TwoPoint.Main.Final
public import Z6.TwoPoint.Main.Positive

/-!
# Assembly over large ranges

Source: `tp:crude`, `tp:upper`, `tp:integrate`, `main:two-point`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-- All conclusions at each large range, with the clock facts and the constants. -/
theorem eventually_all : ∀ᶠ L : ℕ in atTop, ∃ βc : ℝ≥0, ∃ cG cS C c η t₁ r₁ : ℝ,
    Clock L βc cG cS ∧ UpBound L βc C c η t₁ r₁ ∧ AdditiveForm L βc ∧ UniformBounds L βc := by
  filter_upwards [eventually_clock, differential_proof] with L ⟨βc, cG, cS, H⟩ ⟨a, ha, hd⟩
  obtain ⟨C, c, η, t₁, r₁, h1, h2, h3, h4, h5, h6⟩ :=
    hd (a / 2) ⟨by positivity, by linarith⟩
  have D : DiffBound L (a / 2) C c η t₁ r₁ := ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨C', c', t₁', hU⟩ := H.upper D
  have hA := H.additive (by positivity) D hU
  exact ⟨βc, cG, cS, C', c', η, t₁', r₁, H, hU, hA,
    H.bounds hU hA (tau_pos H.hL H.pos)⟩

theorem Clock.unique {L : ℕ} {βc βc' : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS)
    (h : criticalIntensity L = βc') : βc' = βc := by
  have := H.crit
  rw [h] at this
  exact ENNReal.coe_inj.1 this

/-! ### Public names -/

theorem rad_eq_sqrt (x : Pt) : Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2) = rad x := by
  rw [← rad_sq]
  exact Real.sqrt_sq (norm_nonneg _)

theorem corrLength_eq_sqrt (L : ℕ) (β : ℝ≥0) :
    Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal) =
      corrLength L β := by
  rw [corrLength, xiSqReal, chiReal, Real.toNNReal_coe]

theorem profileF_eq (z : ℝ) : 27 / Real.pi ^ 3 *
    ∫ s in Set.Ioi (0 : ℝ), s ^ (-3 : ℤ) * Real.exp (-3 / s - z ^ 2 * s) = profileF z := by
  rw [profileF, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : s ≠ 0 := (ne_of_gt hs)
  have hp := Real.pi_ne_zero
  have e1 : Real.exp (-3 / s - z ^ 2 * s) =
      Real.exp (-3 * 1 ^ 2 / s) * Real.exp (-(z ^ 2) * s) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : s ^ (-3 : ℤ) = (s ^ 3)⁻¹ := by
    rw [zpow_neg]; norm_cast
  simp only [heat]
  rw [e1, e2]
  field_simp
  norm_num

theorem gaugeU_eq {r : ℝ} (hr : 2 ≤ r) :
    gaugeU r = (2 : ℝ) ^ (1 / 21 : ℝ) * (Real.log r ^ (1 / 21 : ℝ) / r ^ 4) := by
  rw [gaugeU, Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))]
  ring

/-- The critical equivalent along all sites. -/
theorem Clock.crit_equiv {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS)
    (h : AdditiveForm L βc) :
    (fun x => tau L βc x) ~[cofinite] (fun x : Pt =>
      3 * 2 ^ (1 / 21 : ℝ) / (Real.pi ^ 3 * cS) * Real.log (rad x) ^ (1 / 21 : ℝ) /
        rad x ^ 4) := by
  refine (isEquivalent_iff_tendsto_one ?_).2
    ((H.crit_ratio h H.amp).mono_left rad_cofinite.le_comap)
  filter_upwards [rad_cofinite.eventually_ge_atTop 2] with x hx
  have h1 : 0 < rad x := by linarith
  have h2 : 0 < Real.log (rad x) := Real.log_pos (by linarith)
  have h3 := H.cS_pos
  have h4 := Real.pi_pos
  positivity

/-- The amplitude statement in public names. -/
theorem Clock.amp_public {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) :
    (fun β : ℝ≥0 => corrLength L β ^ 2 / (susceptibility L β).toReal)
      ~[𝓝[<] βc] (fun β => cS * Real.log (susceptibility L β).toReal ^ (-(1 / 21) : ℝ)) := by
  have h := H.amp.2
  simp only [flowTime_coe] at h
  refine h.congr_left (Eventually.of_forall fun β => ?_)
  simp only
  rw [flowS, corrLength_sq, chiReal_coe]

end Z6.TwoPoint.Main
end
