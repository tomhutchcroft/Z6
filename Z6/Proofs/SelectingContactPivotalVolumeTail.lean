module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivity
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux2
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Selecting contact pivotal volume tail

Conditional on the five input statements.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1005

abbrev Site := Fin 6 → ℤ

theorem measurable_markVal (A : Finset Site) (x v : Site) (nχ q : ℝ) :
    Measurable fun ω : Bond → Bool =>
      ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ q :=
  (ENNReal.measurable_ofReal.comp
    ((measurable_of_countable (fun n : ℕ => ((n : ℝ) / nχ))).comp
      ((Auxiliary107.pivotalDist_measurable x v).comp (measurable_closeAt A)))).pow_const q

theorem red1 (L : ℕ) (β : ℝ≥0) (A : Finset Site) (g : (Bond → Bool) → Site → Site → ℝ≥0∞)
    (hg : ∀ x v, Measurable fun ω => g ω x v) :
    ∫⁻ ω, ∑' C : clustersOff A ω, ∑' x : (C : Set Site),
        ENNReal.ofReal (attachWeight L A x) * ∑' v : (C : Set Site), g ω x v
        ∂percolationMeasure L β =
      ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ∑' v : clusterOff A ω x, g ω x v ∂percolationMeasure L β := by
  have h1 : ∀ ω : Bond → Bool, ∑' C : clustersOff A ω, ∑' x : (C : Set Site),
        ENNReal.ofReal (attachWeight L A x) * ∑' v : (C : Set Site), g ω x v =
      ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ∑' v : clusterOff A ω x, g ω x v := by
    intro ω
    rw [Auxiliary49.tsum_clustersOff_vertices A ω
      (fun C x => ENNReal.ofReal (attachWeight L A x) * ∑' v : C, g ω x v)]
    refine tsum_congr fun x => ?_
    rw [clusterOff_of_notMem x.2]
  simp_rw [h1]
  have hm : ∀ x : {x : Site // x ∉ A}, Measurable fun ω : Bond → Bool =>
      ∑' v : clusterOff A ω x, g ω x v := fun x =>
    Auxiliary529.measurable_tsum_clusterOff A x (fun y ω => g ω x y) (fun y => hg x y)
  rw [lintegral_tsum (fun x : {x : Site // x ∉ A} => (measurable_const.mul (hm x)).aemeasurable
    (μ := percolationMeasure L β) (f := fun ω => ENNReal.ofReal (attachWeight L A x) *
      ∑' v : clusterOff A ω x, g ω x v))]
  refine tsum_congr fun x => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem rpow_le_one_add_pow {y : ℝ≥0∞} {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : q ≤ m) :
    y ^ q ≤ 1 + y ^ m := by
  rcases le_total y 1 with h | h
  · exact (ENNReal.rpow_le_one h hq.le).trans le_self_add
  · refine le_add_left ?_
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_le h hm

theorem red2 (L : ℕ) (β : ℝ≥0) (A : Finset Site) (x : Site) (nχ q : ℝ) (hq : 0 < q)
    {m : ℕ} (hm : q ≤ m) :
    ∫⁻ ω, ∑' v : clusterOff A ω x,
        ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ q ∂percolationMeasure L β ≤
      offMoment L β A 1 x + ∫⁻ ω, ∑' v : clusterOff A ω x,
        ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ m ∂percolationMeasure L β := by
  have hmeas : Measurable fun ω : Bond → Bool => ∑' v : clusterOff A ω x,
      ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ m :=
    Auxiliary529.measurable_tsum_clusterOff A x
      (fun y ω => ENNReal.ofReal ((pivotalDist (closeAt A ω) x y : ℝ) / nχ) ^ m)
      (fun y => (ENNReal.measurable_ofReal.comp
        ((measurable_of_countable (fun n : ℕ => ((n : ℝ) / nχ))).comp
          ((Auxiliary107.pivotalDist_measurable x y).comp (measurable_closeAt A)))).pow_const m)
  calc _ ≤ ∫⁻ ω, (((clusterOff A ω x).encard : ℝ≥0∞) + ∑' v : clusterOff A ω x,
        ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ m) ∂percolationMeasure L β := by
        refine lintegral_mono fun ω => ?_
        calc _ ≤ ∑' v : clusterOff A ω x, (1 + ENNReal.ofReal
            ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ m) :=
              tsum_le_tsum fun v => rpow_le_one_add_pow hq hm
          _ = _ := by rw [tsum_add, ENNReal.tsum_set_const, mul_one]
    _ = _ := by
        rw [lintegral_add_right _ hmeas]
        simp only [offMoment, pow_one]

theorem red3 (L : ℕ) (β : ℝ≥0) (A : Finset Site) (x : Site) (a nχ : ℝ) (hnχ : 0 < nχ)
    (ha : 0 < a) (hD : 0 < (β : ℝ) * a * nχ) (m : ℕ) :
    ∫⁻ ω, ∑' v : clusterOff A ω x,
        ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ m ∂percolationMeasure L β =
      ENNReal.ofReal (((β : ℝ) * a * nχ)⁻¹ ^ m) * ∫⁻ ω, ∑' v : clusterOff A ω x,
        ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt A ω) x v) ^ m)
          ∂percolationMeasure L β := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  have hβ0 : (β : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hD
    exact lt_irrefl _ hD
  have hDi : 0 ≤ ((β : ℝ) * a * nχ)⁻¹ := inv_nonneg.2 hD.le
  have hr : (pivotalDist (closeAt A ω) x v : ℝ) / nχ =
      ((β : ℝ) * a * nχ)⁻¹ * ((β : ℝ) * a * pivotalDist (closeAt A ω) x v) := by
    field_simp
  have hβ1 : 0 ≤ (β : ℝ) * a * pivotalDist (closeAt A ω) x v := by positivity
  rw [hr, ← ENNReal.ofReal_pow (mul_nonneg hDi hβ1), mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hDi _)]

theorem key (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (nχ q Cx : ℝ)
    (hx : ∀ (A : Finset Site) (x : Site), x ∉ A →
      ∫⁻ ω, ∑' v : clusterOff A ω x,
        ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ q ∂percolationMeasure L β ≤
        susceptibility L β * ENNReal.ofReal Cx) :
    rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
      (A'.card : ℝ≥0∞) * ∫⁻ ω,
        ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
          ENNReal.ofReal (attachWeight L A' x) *
            ∑' v : (C : Set Site),
              ENNReal.ofReal ((pivotalDist (closeAt A' ω) x v : ℝ) / nχ) ^ q
        ∂percolationMeasure L β) A) ≤
      susceptibility L β * (susceptibility L β * ENNReal.ofReal Cx) := by
  have hS : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hT : ∀ A : Finset Site, ∫⁻ ω,
        ∑' C : clustersOff A ω, ∑' x : (C : Set Site),
          ENNReal.ofReal (attachWeight L A x) *
            ∑' v : (C : Set Site),
              ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ q
        ∂percolationMeasure L β ≤
      (A.card : ℝ≥0∞) * (susceptibility L β * ENNReal.ofReal Cx) := by
    intro A
    rw [red1 L β A (fun ω x v => ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / nχ) ^ q)
      (fun x v => measurable_markVal A x v nχ q)]
    calc _ ≤ ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
          (susceptibility L β * ENNReal.ofReal Cx) :=
          tsum_le_tsum fun x => mul_le_mul_right (hx A x.1 x.2) _
      _ = (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x)) *
          (susceptibility L β * ENNReal.ofReal Cx) := by rw [ENNReal.tsum_mul_right]
      _ ≤ _ := mul_le_mul_left (Auxiliary47.attachWeight_tsum_le_card hL A) _
  unfold rootBracket
  calc _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * (susceptibility L β * ENNReal.ofReal Cx)
        ∂percolationMeasure L β := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
        have hfin : (cluster ω 0).Finite := by
          rw [← Set.encard_ne_top_iff]
          intro h
          exact hω (by rw [h]; rfl)
        have e : cluster ω 0 = ((hfin.toFinset : Finset Site) : Set Site) :=
          (Set.Finite.coe_toFinset hfin).symm
        rw [e, finLift_coe, Set.encard_coe_eq_coe_finsetCard]
        simp only [ENat.toENNReal_coe]
        by_cases h0 : hfin.toFinset.card = 0
        · simp [h0]
        · have h0' : ((hfin.toFinset.card : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
          refine le_trans (le_of_eq ?_) (hT hfin.toFinset)
          rw [div_eq_mul_inv, mul_comm _ (_ ⁻¹), ← mul_assoc,
            ENNReal.inv_mul_cancel h0' (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top)]
        rfl

theorem real_bound {ζ M G χ β : ℝ} {m : ℕ} (hζ : 0 < ζ) (hG : 0 < G) (hχ : 0 < χ)
    (hβ : 1 / 2 ≤ β) (hB : Real.sqrt (ζ / χ ^ 2) / G ≤ M) :
    ((β * G * χ)⁻¹) ^ m * ζ ^ ((m : ℝ) / 2) ≤ (2 * |M|) ^ m := by
  have hβ0 : 0 < β := by linarith
  have hD : 0 < β * G * χ := by positivity
  have h1 : Real.sqrt ζ ≤ M * (G * χ) := by
    have h2 : Real.sqrt (ζ / χ ^ 2) = Real.sqrt ζ / χ := by
      rw [Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le]
    rw [h2, div_div, div_le_iff₀ (by positivity)] at hB
    linarith
  have h3 : Real.sqrt ζ / (β * G * χ) ≤ 2 * |M| := by
    rw [div_le_iff₀ hD]
    have : M * (G * χ) ≤ |M| * (G * χ) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
    have h4 : |M| * (G * χ) ≤ 2 * |M| * (β * G * χ) := by
      have : 0 ≤ |M| * (G * χ) := by positivity
      nlinarith
    linarith
  have h5 : ζ ^ ((m : ℝ) / 2) = Real.sqrt ζ ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hζ.le]
    congr 1
    ring
  rw [h5, ← mul_pow, ← div_eq_inv_mul]
  exact pow_le_pow_left₀ (by positivity) h3 m

theorem zbound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ' : ζ = zetaReal L β) (m : ℕ) :
    volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ (m + 1)) =
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (m + 2 - 1)) := by
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  congr 2
  simp only [normalizedVolume, ← hζ']
  rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal hω]

end Auxiliary1005

theorem selecting_contact_pivotal_volume_tail_of_inputs
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_ : 0 ≤ W) (_ : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_moment_generator : ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0)
      (_ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_ : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_pivotal_volume_moment_bound : ∀ (j : ℕ) (_ : 1 ≤ j),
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
            (1 + z) ^ (1 / 2 : ℝ))
    (q : ℝ) (hq : 0 < q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
              (A'.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                  ENNReal.ofReal (attachWeight L A' x) *
                    ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
          marked (fun ω _ _ x v => ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ) ^ q) ≤
            ENNReal.ofReal (C * G⁻¹) := by
  have _h1 := h_moment_generator
  have _h2 := h_cluster_conditioning_indep
  have _h3 := hδ
  classical
  set m : ℕ := max ⌈q⌉₊ 1 with hm
  have hqm : q ≤ m := (Nat.le_ceil q).trans (by exact_mod_cast le_max_left _ _)
  have hm1 : 1 ≤ m := le_max_right _ _
  obtain ⟨C1, hC1, L1, hL1⟩ := h_stopped_normalized_volume_moments (m + 2) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L2, hL2⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cp, hCp⟩ := h_pivotal_volume_moment_bound m hm1
  set Cx : ℝ := 1 + (2 * |M|) ^ m * |Cp| * (1 + C1) ^ (1 / 2 : ℝ) with hCx
  have hCxpos : 0 < Cx := by positivity
  refine ⟨Cx, hCxpos, max (max L1 L2) 1, ?_⟩
  intro L hL T hE β hβ hs1 hs2
  dsimp only
  have hL1' : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2' : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLpos : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχpos : 0 < chiReal L (β : ℝ) := chiReal_pos hβR
  have hζpos : 0 < zetaReal L (β : ℝ) := zero_lt_one.trans_le (one_le_zetaReal hβR)
  have hS0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨_, _, hwin⟩ := hL2 L hL2' T hE
  obtain ⟨hβhalf, _, _, hGc, _⟩ := hwin β hβ hhalf hs2
  have hβpos : 0 < (β : ℝ) := by linarith
  have hlam : 0 < flowLambda L β := flowLambda_pos hLpos hβpos hβR
  have hGpos : 0 < flowG L β :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hlam _)) hGc
  have hB : flowB L β ≤ M := by
    obtain ⟨_, _, _, hPB⟩ := hE.1
    exact (hPB β hβpos.le hβR hhalf hs2).2.2.2.2
  have hB' : Real.sqrt (zetaReal L β / chiReal L β ^ 2) / flowG L β ≤ M := hB
  have hz : volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) /
      ENNReal.ofReal (zetaReal L β)) ^ (m + 1)) ≤ ENNReal.ofReal C1 := by
    rw [Auxiliary1005.zbound hβ hζpos rfl m]
    obtain ⟨_, h2, h3⟩ := hL1 L hL1' T hE β hβ hs1 hs2 (m + 2) (by omega) le_rfl
    rw [h3]
    exact ENNReal.ofReal_le_ofReal h2
  have hz2 : (1 + volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) /
      ENNReal.ofReal (zetaReal L β)) ^ (m + 1))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((1 + C1) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc _ ≤ 1 + ENNReal.ofReal C1 := add_le_add_right hz _
      _ = ENNReal.ofReal (1 + C1) := by
        rw [ENNReal.ofReal_add (by norm_num) hC1.le, ENNReal.ofReal_one]
  have hJ : 0 < entryJ L := by
    unfold entryJ
    have : 0 < rangeCount L := by
      unfold rangeCount
      have h3 : 3 ^ 6 ≤ (2 * L + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    exact inv_pos.2 (by exact_mod_cast this)
  have hapos : 0 < entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) := by
    refine div_pos hJ ?_
    have := Real.add_one_lt_exp (mul_pos hβpos hJ).ne'
    linarith [mul_pos hβpos hJ]
  set a : ℝ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) with ha_def
  have hnχ : 0 < flowG L β * chiReal L β / a := by positivity
  have hDeq : (β : ℝ) * a * (flowG L β * chiReal L β / a) =
      (β : ℝ) * flowG L β * chiReal L β := by
    field_simp
  have hDpos : 0 < (β : ℝ) * a * (flowG L β * chiReal L β / a) := by
    rw [hDeq]; positivity
  have hSfin := susceptibility_lt_top hβ
  have hSreal : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal hSfin.ne]
  have hrb := Auxiliary1005.real_bound (m := m) hζpos hGpos hχpos hβhalf hB'
  have hr1 : ((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m *
      (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) ≤ (2 * |M|) ^ m * |Cp| := by
    calc _ = |Cp| * (((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m *
          zetaReal L β ^ ((m : ℝ) / 2)) := by ring
      _ ≤ |Cp| * (2 * |M|) ^ m := mul_le_mul_of_nonneg_left hrb (abs_nonneg _)
      _ = _ := by ring
  have hx : ∀ (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ), x ∉ A →
      ∫⁻ ω, ∑' v : clusterOff A ω x, ENNReal.ofReal
        ((pivotalDist (closeAt A ω) x v : ℝ) / (flowG L β * chiReal L β / a)) ^ q
        ∂percolationMeasure L β ≤ susceptibility L β * ENNReal.ofReal Cx := by
    intro A x hxA
    refine (Auxiliary1005.red2 L β A x _ q hq hqm).trans ?_
    rw [Auxiliary1005.red3 L β A x a _ hnχ hapos hDpos m, hDeq]
    have hP : (∫⁻ ω, ∑' v : clusterOff A ω x,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt A ω) x v) ^ m)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cp * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) /
            ENNReal.ofReal (zetaReal L β)) ^ (m + 1))) ^ (1 / 2 : ℝ) :=
      hCp L hLpos β (NNReal.coe_pos.1 hβpos) A x hβ
    have h1 : ENNReal.ofReal (Cp * zetaReal L β ^ ((m : ℝ) / 2)) ≤
        ENNReal.ofReal (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hP2 : (∫⁻ ω, ∑' v : clusterOff A ω x,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt A ω) x v) ^ m)
            ∂percolationMeasure L β) ≤ ENNReal.ofReal
            (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
            ENNReal.ofReal ((1 + C1) ^ (1 / 2 : ℝ)) := by
      refine hP.trans ?_
      gcongr
    have hq1 := mul_le_mul_right hP2 (ENNReal.ofReal
      (((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m))
    have hDi : 0 ≤ ((β : ℝ) * flowG L β * chiReal L β)⁻¹ := by positivity
    have hZ : 0 ≤ (1 + C1) ^ (1 / 2 : ℝ) := by positivity
    have hP' : 0 ≤ |Cp| * zetaReal L β ^ ((m : ℝ) / 2) := by positivity
    calc _ ≤ susceptibility L β + ENNReal.ofReal
          (((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m) * (ENNReal.ofReal
            (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
            ENNReal.ofReal ((1 + C1) ^ (1 / 2 : ℝ))) :=
          add_le_add (Auxiliary47.offMoment_one_le_susceptibility L β A x) hq1
      _ = susceptibility L β * (1 + ENNReal.ofReal
          (((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ m *
            (|Cp| * zetaReal L β ^ ((m : ℝ) / 2)) * (1 + C1) ^ (1 / 2 : ℝ))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hDi _) hP'),
            ENNReal.ofReal_mul (pow_nonneg hDi _)]
          ring
      _ ≤ susceptibility L β * ENNReal.ofReal Cx := by
          refine mul_le_mul_right ?_ _
          rw [hCx, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
          exact add_le_add_right (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hr1 hZ)) _
  have hK := Auxiliary1005.key L hLpos β hβ _ q Cx hx
  calc _ ≤ (susceptibility L β * (susceptibility L β * ENNReal.ofReal Cx)) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := ENNReal.div_le_div_right hK _
    _ = ENNReal.ofReal (Cx * (flowG L β)⁻¹) := by
        rw [hSreal, ← ENNReal.ofReal_mul hχpos.le, ← ENNReal.ofReal_mul hχpos.le,
          ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp

end Z6

end
