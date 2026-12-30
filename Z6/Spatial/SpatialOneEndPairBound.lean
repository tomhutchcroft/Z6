module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Evolution.FiniteVolumeTreeBound
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.Generator
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The one-ended spatial pair estimate

The marginal density and the seed bound control the change from the volume-biased mean.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

private theorem intensity_pos_of_time_pos {L : ℕ} {b : ℝ≥0}
    (ht : 0 < flowTime L b) : 0 < b := by
  by_contra! hb
  have hz : b = 0 := le_antisymm hb zero_le
  simp [hz, flowTime, chiReal, Bridge.susceptibility_eq_chi,
    PercLib.Percolation.Bond.chi_intensity_zero] at ht

/-- Pass the finite-volume monotonicity of the reciprocal susceptibility to the subcritical limit. -/
private theorem reciprocal_add_mono (L : ℕ) :
    MonotoneOn (fun b : ℝ => 1 / chiReal L b + b)
      {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  obtain ⟨_, _, hpos, hmono, hlim⟩ := finite_volume_tree_bound_of_inputs
    (fun (Λ : Type) _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
    (fun L b A x _ hE => cluster_conditioning_indep L b A x hE) L
  intro a ha b hb hab
  have hconv (x : ℝ) (hx : 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L) :=
    (ENNReal.tendsto_toReal (susceptibility_lt_top hx.2).ne).comp (hlim x hx.1).2
  have hlim' (x : ℝ) (hx : 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L) :=
    ((hconv x hx).inv₀ (chiReal_pos hx.2).ne').add (tendsto_const_nhds (x := x))
  simp only [one_div]
  apply le_of_tendsto_of_tendsto' (hlim' a ha) (hlim' b hb)
  intro n
  have h := hmono n ha.1 hb.1 hab
  simp only [Function.comp_def, ENNReal.toReal_ofReal (zero_le_one.trans (hpos n a ha.1)),
    ENNReal.toReal_ofReal (zero_le_one.trans (hpos n b hb.1)), ← one_div]
  exact h

private theorem flowG_le_one_of_pos {L : ℕ} {b : ℝ≥0} (hb₀ : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L b) :
    flowG L b ≤ 1 := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hb₀' : 0 < (b : ℝ) := by exact_mod_cast hb₀
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hnhds := Ioo_mem_nhds hb₀' hbc'
  have hm := (reciprocal_add_mono L).mono (s₂ := Set.Ioo 0 (c : ℝ)) (fun x hx => by
    refine ⟨hx.1.le, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt (by simpa using hc))
  have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hd := (Auxiliary2967.chi_deriv_of_pos hg hχ).hasDerivAt (Ici_mem_nhds hb₀')
  have hf : HasDerivAt (fun x : ℝ => 1 / chiReal L x + x) (1 - flowG L b) (b : ℝ) := by
    convert (hd.inv hχ.ne').add (hasDerivAt_id (b : ℝ)) using 1
    · funext x
      change 1 / chiReal L x + x = (chiReal L x)⁻¹ + x
      rw [one_div]
    · field_simp
      ring
  have h := hm.derivWithin_nonneg (x := (b : ℝ))
  rw [derivWithin_of_mem_nhds hnhds, hf.deriv] at h
  linarith

private theorem seedSpatialMoment_self {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) (A : Finset Site) :
    seedSpatialMoment L b b p A =
      ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ p) := by
  classical
  have hjoin (v : Site) : futureJoinProb L b b A v = if v ∈ A then 1 else 0 := by
    split_ifs with hv
    · exact Auxiliary57.futureJoinProb_of_mem L b b A hv
    · rw [Auxiliary57.futureJoinProb_eq_lintegral_hit L b b A hv]
      simp
  have hχ := (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
  have hχfin := (susceptibility_lt_top hb).ne
  unfold seedSpatialMoment
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hχ) (Or.inl hχfin), ← mul_assoc,
    ENNReal.mul_inv_cancel hχ hχfin, one_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => ?_)
  rw [sum_eq_tsum_indicator]
  refine tsum_congr fun v => ?_
  rw [hjoin]
  by_cases hv : v ∈ A <;> simp [hv]

private theorem volumeBiased_finLift_bound {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f g h : Finset Site → ℝ≥0∞) (a c : ℝ≥0∞) (ha : a ≠ ⊤) (hc : c ≠ ⊤)
    (hbound : ∀ A, A.Nonempty → f A ≤ a * g A + c * h A) :
    volumeBiased L b (finLift f) ≤
      a * volumeBiased L b (finLift g) + c * volumeBiased L b (finLift h) :=
  Auxiliary2967.vb_linear_bound hb (finLift f) (finLift g) (finLift h) a c ha hc
    (fun A hA => by simpa only [finLift_coe] using hbound A hA)

private theorem volumeBiased_abs_error {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (D : Finset Site → ℝ)
    {d : ℝ} (hd : 0 < d)
    (hvar : volumeBiased L b (finLift fun A => ENNReal.ofReal ((D A - 1) ^ 2)) ≤
      ENNReal.ofReal (2 * d)) :
    volumeBiased L b (finLift fun A => ENNReal.ofReal |D A - 1|) ≤
      ENNReal.ofReal (2 * Real.sqrt d) := by
  let r := Real.sqrt d
  have hr : 0 < r := Real.sqrt_pos.2 hd
  have hr₂ : r ^ 2 = d := Real.sq_sqrt hd.le
  have hcoef : 0 ≤ (2 * r)⁻¹ := by positivity
  have h := Auxiliary2967.vb_linear_bound hb (finLift fun A => ENNReal.ofReal |D A - 1|)
    (finLift fun A => ENNReal.ofReal ((D A - 1) ^ 2)) (fun _ => 1)
    (ENNReal.ofReal (2 * r)⁻¹) (ENNReal.ofReal r) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun A _ => by
      simp only [finLift_coe, mul_one, ← ENNReal.ofReal_mul hcoef,
        ← ENNReal.ofReal_add (mul_nonneg hcoef (sq_nonneg _)) hr.le]
      apply ENNReal.ofReal_le_ofReal
      rw [← sub_le_iff_le_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * r)]
      nlinarith only [sq_nonneg (|D A - 1| - r), sq_abs (D A - 1)])
  calc
    _ ≤ ENNReal.ofReal (2 * r)⁻¹ * ENNReal.ofReal (2 * d) + ENNReal.ofReal r := by
      rw [Auxiliary2967.vb_one hb, mul_one] at h
      exact h.trans (add_le_add (mul_le_mul_right hvar _) le_rfl)
    _ = ENNReal.ofReal (2 * r) := by
      rw [← ENNReal.ofReal_mul hcoef, ← ENNReal.ofReal_add (by positivity) hr.le]
      congr 1
      rw [← hr₂]
      field_simp
      ring

/-- Bound the change of mean caused by multiplying the seed moment by the pair marginal density. -/
private theorem one_end_comparison {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (D : Finset Site → ℝ) (H J : Finset Site → ℝ≥0∞)
    {G d C mt ms : ℝ} (hG : 0 < G) (hG₁ : G ≤ 1) (hd : 0 < d)
    (hC : 0 ≤ C) (hmt : 0 ≤ mt) (hms : 0 ≤ ms)
    (hD₀ : ∀ A, A.Nonempty → 0 ≤ D A)
    (hD₁ : ∀ A, A.Nonempty → D A ≤ G⁻¹)
    (hvar : volumeBiased L b (finLift fun A => ENNReal.ofReal ((D A - 1) ^ 2)) ≤
      ENNReal.ofReal (2 * d))
    (hH : volumeBiased L b (finLift H) = ENNReal.ofReal mt)
    (hJ : volumeBiased L b (finLift J) = ENNReal.ofReal ms)
    (hseed : ∀ A, A.Nonempty →
      H A ≤ ENNReal.ofReal (C / G) * (ENNReal.ofReal mt + J A)) :
    let err := (2 * C) * (Real.sqrt d / G * mt + ms / G ^ 2)
    let pair := volumeBiased L b (finLift fun A => ENNReal.ofReal (D A) * H A)
    pair ≤ ENNReal.ofReal (mt + err) ∧ ENNReal.ofReal (mt - err) ≤ pair := by
  let e := fun A => ENNReal.ofReal |D A - 1|
  let err := (2 * C) * (Real.sqrt d / G * mt + ms / G ^ 2)
  let pair := fun A => ENNReal.ofReal (D A) * H A
  let c := C / G
  have hc : 0 ≤ c := div_nonneg hC hG.le
  have herr₀ : 0 ≤ err := by positivity
  have habs := volumeBiased_abs_error hb D hd hvar
  have hinv : 1 ≤ G⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hG).2 (by simpa only [one_mul] using hG₁)
  have heCap (A : Finset Site) (hA : A.Nonempty) : e A ≤ ENNReal.ofReal (2 / G) := by
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, abs_le]
    constructor <;> linarith only [hD₀ A hA, hD₁ A hA, hinv]
  have hseedError :
      volumeBiased L b (finLift fun A => e A * H A) ≤ ENNReal.ofReal err := by
    calc
      _ ≤ ENNReal.ofReal (c * mt) * volumeBiased L b (finLift e) +
          ENNReal.ofReal (c * (2 / G)) * volumeBiased L b (finLift J) := by
        apply volumeBiased_finLift_bound hb _ _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        intro A hA
        calc
          _ ≤ e A * (ENNReal.ofReal c * (ENNReal.ofReal mt + J A)) :=
            mul_le_mul_right (hseed A hA) _
          _ = ENNReal.ofReal (c * mt) * e A +
              ENNReal.ofReal c * e A * J A := by
            rw [ENNReal.ofReal_mul hc]
            ring
          _ ≤ ENNReal.ofReal (c * mt) * e A +
              ENNReal.ofReal (c * (2 / G)) * J A := by
            rw [ENNReal.ofReal_mul (q := 2 / G) hc]
            exact add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right (heCap A hA) _) _)
      _ ≤ ENNReal.ofReal (c * mt) * ENNReal.ofReal (2 * Real.sqrt d) +
          ENNReal.ofReal (c * (2 / G)) * ENNReal.ofReal ms := by
        rw [hJ]
        exact add_le_add (mul_le_mul_right habs _) le_rfl
      _ = ENNReal.ofReal err := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hc hmt), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp [c, err]
        field_simp
  have hup : volumeBiased L b (finLift pair) ≤
      volumeBiased L b (finLift H) + volumeBiased L b (finLift fun A => e A * H A) := by
    suffices h : volumeBiased L b (finLift pair) ≤
        1 * volumeBiased L b (finLift H) + 1 * volumeBiased L b (finLift fun A => e A * H A) by
      simpa only [one_mul] using h
    apply volumeBiased_finLift_bound hb _ _ _ _ _ ENNReal.one_ne_top ENNReal.one_ne_top
    intro A _
    have h : ENNReal.ofReal (D A) ≤ 1 + e A := by
      rw [show e A = ENNReal.ofReal |D A - 1| from rfl,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (D A - 1)])
    simpa only [pair, add_mul, one_mul] using mul_le_mul_left h (H A)
  have hlo : volumeBiased L b (finLift H) ≤
      volumeBiased L b (finLift pair) + volumeBiased L b (finLift fun A => e A * H A) := by
    suffices h : volumeBiased L b (finLift H) ≤
        1 * volumeBiased L b (finLift pair) + 1 * volumeBiased L b (finLift fun A => e A * H A) by
      simpa only [one_mul] using h
    apply volumeBiased_finLift_bound hb _ _ _ _ _ ENNReal.one_ne_top ENNReal.one_ne_top
    intro A hA
    have h : 1 ≤ ENNReal.ofReal (D A) + e A := by
      rw [show e A = ENNReal.ofReal |D A - 1| from rfl,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hD₀ A hA) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [neg_abs_le (D A - 1)])
    simpa only [pair, add_mul, one_mul] using mul_le_mul_left h (H A)
  change volumeBiased L b (finLift pair) ≤ ENNReal.ofReal (mt + err) ∧
    ENNReal.ofReal (mt - err) ≤ volumeBiased L b (finLift pair)
  rw [hH] at hup hlo
  rw [ENNReal.ofReal_add hmt herr₀, ENNReal.ofReal_sub _ herr₀]
  exact ⟨hup.trans (add_le_add le_rfl hseedError),
    tsub_le_iff_right.mpr (hlo.trans (add_le_add le_rfl hseedError))⟩

set_option linter.unusedVariables false in
theorem spatial_one_end_pair_bound_of_inputs
    (h_spatial_reroot : ∀ (L : ℕ) (βs βt : ℝ≥0) (hst : βs < βt)
      (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        seedSpatialMoment L βs βt 0 A =
          susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
            ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
              ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
      volumeBiased L βs (finLift fun A =>
          ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
            ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
        ENNReal.ofReal (twoPointMoment L βs p) ∧
      volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
        ENNReal.ofReal (twoPointMoment L βt p))
    (h_spatial_seed_bound : ∀ (p : ℕ) (hp : 2 ≤ p)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          seedSpatialMoment L βs βt p A ≤
            ENNReal.ofReal (C / flowG L βs) * (ENNReal.ofReal (twoPointMoment L βt p) +
              (((A.card : ℝ≥0∞) ^ 2)⁻¹ * ∑ u ∈ A, ∑ u' ∈ A,
              ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p))))
    (h_crude_spatial_window_transport : ∀ (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
          entryS0 L / 2 ≤ flowTime L βs ∧ βs ≤ βt ∧
          (∀ F : Finset (Fin 6 → ℤ) → ℝ≥0∞,
            (rootBracket L βs (fun ω A =>
                ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                      F A') (B : Set (Fin 6 → ℤ))) A) /
              ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) =
              volumeBiased L βs (finLift fun A =>
                ENNReal.ofReal (attachRate L βs 1 A) * F A)) ∧
          volumeBiased L βs (finLift fun A => ENNReal.ofReal ((attachRate L βs 1 A - 1) ^ 2)) ≤
            ENNReal.ofReal (2 * flowLambda L βt) ∧
          (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L βs 1 A ≤ (flowG L βs)⁻¹) ∧
          volumeBiased L βs (finLift fun A =>
              ENNReal.ofReal (((seedSpatialMoment L βs βt 0 A).toReal - 1) ^ 2)) ≤
            ENNReal.ofReal ((C * (κ * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs)) ^ 2) ∧
          ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
            seedSpatialMoment L βs βt 0 A ≤ ENNReal.ofReal (1 + C / flowG L βs) ∧
              ENNReal.ofReal (1 - C / flowG L βs) ≤ seedSpatialMoment L βs βt 0 A)
    (p : ℕ) (hp : 2 ≤ p) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (twoPointMoment L βt p + C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 2)) ∧
        ENNReal.ofReal (twoPointMoment L βt p - C * (Real.sqrt (flowLambda L βt) / flowG L βs * twoPointMoment L βt p +
            twoPointMoment L βs p / flowG L βs ^ 2)) ≤
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt p A') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) := by
  obtain ⟨Cs, Ns, hseed⟩ := h_spatial_seed_bound p hp δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, Nw, hwindow⟩ := h_crude_spatial_window_transport κ hκ δ M c₀ K K' hc₀ hc₀1
  let C := max Cs 1
  have hC₁ : 1 ≤ C := le_max_right _ _
  have hC : 0 ≤ C := zero_le_one.trans hC₁
  refine ⟨2 * C, max 1 (max Ns Nw), ?_⟩
  intro L hL T hist βt hβt ht₀ htT βs htime
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨hs₀, hst, hmarginal, hvar, hcap, _⟩ :=
    hwindow L (by omega) T hist βt hβt ht₀ htT βs htime
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  have hs0pos : 0 < entryS0 L := by
    rw [entryS0]
    exact sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL₁))
  have hβs₀ := intensity_pos_of_time_pos (show 0 < flowTime L βs by linarith only [hs₀, hs0pos])
  have hβt₀ := NNReal.coe_pos.mpr (hβs₀.trans_le hst)
  have hd := flowLambda_pos hL₁ hβt₀ (by simpa using hβt)
  have hG := Auxiliary243.flowG_pos hL₁ hβs
  have hG₁ := flowG_le_one_of_pos hβs₀ hβs hG
  let D := attachRate L βs 1
  let H := seedSpatialMoment L βs βt p
  let J : Finset Site → ℝ≥0∞ := fun A =>
    ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)
  have hD₀ (A : Finset Site) : 0 ≤ D A := by
    unfold D attachRate
    exact div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hm (b : ℝ≥0) : 0 ≤ twoPointMoment L b p := by
    exact tsum_nonneg fun x => mul_nonneg (by positivity) (normalizedTwoPoint_nonneg L b x)
  have hmeans : volumeBiased L βs (finLift J) = ENNReal.ofReal (twoPointMoment L βs p) ∧
      volumeBiased L βs (finLift H) = ENNReal.ofReal (twoPointMoment L βt p) ∧
      (∀ A, A.Nonempty →
        H A ≤ ENNReal.ofReal (C / flowG L βs) * (ENNReal.ofReal (twoPointMoment L βt p) + J A)) := by
    rcases lt_or_eq_of_le hst with hlt | heq
    · obtain ⟨_, hJ, hH⟩ := h_spatial_reroot L βs βt hlt hβt p
      refine ⟨hJ, hH, fun A hA => ?_⟩
      exact (hseed L (by omega) T hist βs βt hlt hβt hs₀ htT A hA).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (le_max_left Cs 1) hG.le)) _)
    · subst βt
      obtain ⟨b, hbgt, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβs
      have hJ := (h_spatial_reroot L βs b (ENNReal.coe_lt_coe.mp hbgt) hb p).2.1
      have hHJ : H = J := funext (seedSpatialMoment_self hβs p)
      have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C / flowG L βs) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hG).2 (by simpa using hG₁.trans hC₁))
      refine ⟨hJ, hHJ.symm ▸ hJ, fun A _ => ?_⟩
      rw [hHJ]
      calc
        J A ≤ ENNReal.ofReal (twoPointMoment L βs p) + J A := le_add_self
        _ = 1 * (ENNReal.ofReal (twoPointMoment L βs p) + J A) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_left hone _
  obtain ⟨hJ, hH, hbound⟩ := hmeans
  rw [hmarginal H]
  exact one_end_comparison hβs D H J hG hG₁ hd hC (hm βt) (hm βs)
    (fun A _ => hD₀ A) hcap hvar hH hJ hbound

end Z6

end
