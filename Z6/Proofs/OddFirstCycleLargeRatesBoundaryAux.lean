module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.CappedClosingCycleParityBoundAux
import Z6.Proofs.IncreasingDistinctClusterComparison
public import Z6.Proofs.OddFirstPathSmallNeighbourBoundaryAux
public import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.SequentialClusterExposureCoupling
import Z6.Proofs.PrescribedClustersProbabilityInVolume
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FlowVariables

/-!
# Opening the odd-first cycle and summing independent contact paths

Sequential cluster exposure restores the full-space laws. Translation averaging then gives a
product of shape kernels.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1413
noncomputable section

open Auxiliary576
open Auxiliary93 (shapeProb rootProb rootedMass translate)
variable {L : ℕ} {β : ℝ≥0}

abbrev μ (L : ℕ) (β : ℝ≥0) (A : Shape) := rootedMass L β A / susceptibility L β
abbrev p (L : ℕ) (β : ℝ≥0) := shapeProb L β ∅

theorem vb (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℝ≥0∞) :
    volumeBiased L β F = ∑' A, μ L β A * F A := by
  rw [volumeBiased, Auxiliary93.root_mass_lintegral hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun A => by rw [μ, div_eq_mul_inv]; ac_rfl

theorem χ0 (L : ℕ) (β : ℝ≥0) : susceptibility L β ≠ 0 :=
  (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'

theorem χeq (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (chiReal L β) = susceptibility L β := by
  rw [chiReal, Real.toNNReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]

theorem total (hb : (β : ℝ≥0∞) < criticalIntensity L) : ∑' A, μ L β A = 1 := by
  have h := vb hb (fun _ => 1)
  simp only [mul_one, volumeBiased] at h
  rw [← h]
  exact ENNReal.div_self (χ0 L β) (susceptibility_lt_top hb).ne

theorem ps (L : ℕ) (β : ℝ≥0) (A : Shape) (z : Site) :
    p L β (translate z A) = p L β A := by
  rw [Auxiliary93.translate_apply]
  simpa only [Finset.image_empty] using Auxiliary93.shapeProb_shift L β ∅ A z

theorem average (L : ℕ) (β : ℝ≥0) (f : Shape → ℝ≥0∞) :
    (∑' A, p L β A * (A.card * f A)) =
      ∑' B, rootProb L β B * ∑' x, f (translate x B) := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm (f := fun B x => rootProb L β B * f (translate x B))]
  calc
    _ = ∑' x : Site, ∑' A, if x ∈ A then p L β A * f A else 0 := by
      rw [tsum_comm]
      refine tsum_congr fun A => ?_
      rw [tsum_eq_sum (s := A) (fun x hx => ite_eq_right hx)]
      simp [mul_left_comm]
    _ = _ := by
      refine tsum_congr fun x => ?_
      have hx := (Auxiliary93.translate x).tsum_eq (fun A : Shape => if x ∈ A then p L β A * f A else 0)
      rw [← hx]
      refine tsum_congr fun A => ?_
      have he : x ∈ translate x A ↔ 0 ∈ A := by
        rw [Auxiliary93.translate_apply]
        simp
      simp only [he, ps, rootProb, Auxiliary93.rootProb_eq, ite_mul, zero_mul]

abbrev rate (L : ℕ) (u : ℝ≥0∞) (b : Bool) (A B : Shape) : ℝ≥0∞ :=
  if b = true → u < mergeRate L A B then mergeRate L A B else 0

abbrev ker (L : ℕ) (β : ℝ≥0) (u : ℝ≥0∞) (b : Bool) (A B : Shape) : ℝ≥0∞ :=
  (∑' x, rate L u b A (translate x B)) /
    (ENNReal.ofReal (flowG L β) * A.card * B.card)

theorem all_rates (hL : 1 ≤ L) (u : ℝ≥0∞) (A B : Shape) :
    (∑' x, rate L u false A (translate x B)) = (A.card : ℝ≥0∞) * B.card := by
  simp only [rate, Bool.false_eq_true, false_implies, ite_true, Auxiliary93.translate_apply,
    Finset.coe_image, Auxiliary49.mergeRate_finite_left]
  have h (x : Site) :
      (∑' y : (· + x) '' (B : Set Site), ENNReal.ofReal (attachWeight L A y)) =
        ∑' y : (B : Set Site), ENNReal.ofReal (attachWeight L A (y + x)) :=
    tsum_image (fun y => ENNReal.ofReal (attachWeight L A y)) (add_left_injective x).injOn
  simp_rw [h]
  rw [tsum_comm]
  have hh (y : (B : Set Site)) :
      (∑' x, ENNReal.ofReal (attachWeight L A (y + x))) = A.card :=
    ((Equiv.addLeft (y : Site)).tsum_eq _).trans (Auxiliary243.weight_sum hL A)
  simp [hh, tsum_fintype, mul_comm]

theorem rate_shift (L : ℕ) (u : ℝ≥0∞) (b : Bool) (A B : Shape) (x : Site) :
    rate L u b (translate x A) (translate x B) = rate L u b A B := by
  simp only [rate, Auxiliary93.translate_apply, Finset.coe_image, Auxiliary45.mergeRate_shift]

theorem ker_shift (L : ℕ) (β : ℝ≥0) (u : ℝ≥0∞) (b : Bool) (A B : Shape) (x : Site) :
    ker L β u b (translate x A) B = ker L β u b A B := by
  have hc : (translate x A).card = A.card := Finset.card_map _
  rw [ker, ker, hc, ← (Equiv.addRight x).tsum_eq (fun y => rate L u b (translate x A) (translate y B))]
  congr 1
  refine tsum_congr fun y => ?_
  have he : translate (y + x) B = translate x (translate y B) := by
    simp only [Auxiliary93.translate_apply, Finset.image_image, Function.comp_def, add_assoc]
  rw [show (Equiv.addRight x) y = y + x from rfl, he, rate_shift]

abbrev op (L : ℕ) (β : ℝ≥0) (u : ℝ≥0∞) (b : Bool) (f : Shape → ℝ≥0∞) (A : Shape) :=
  ∑' B, μ L β B * (ker L β u b A B * f B)

abbrev scale (L : ℕ) (β : ℝ≥0) := ENNReal.ofReal (flowG L β) * susceptibility L β

theorem step (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β)
    (u : ℝ≥0∞) (b : Bool) (f : Shape → ℝ≥0∞) (hf : ∀ B z, f (translate z B) = f B)
    (A : Shape) :
    (∑' B, p L β B * (B.card * (rate L u b A B * f B))) =
      A.card * (scale L β * op L β u b f A) := by
  rw [average L β (fun B => rate L u b A B * f B)]
  unfold op
  simp_rw [hf, ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  let d := ENNReal.ofReal (flowG L β) * A.card * B.card
  let t := ∑' x, rate L u b A (translate x B)
  have hd : d * ker L β u b A B = t := by
    by_cases h : d = 0
    · have hz : (A.card : ℝ≥0∞) * B.card = 0 := by
        unfold d at h
        rw [mul_assoc] at h
        exact (mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_pos.mpr hg).ne'
      have ht : t ≤ (A.card : ℝ≥0∞) * B.card := by
        rw [← all_rates hL u]
        exact tsum_le_tsum fun x => by simp [rate]; split <;> simp
      rw [hz] at ht
      rw [h, zero_mul, nonpos_iff_eq_zero.mp ht]
    · exact ENNReal.mul_div_cancel h (by unfold d; finiteness)
  symm
  calc
    _ = (susceptibility L β * μ L β B) *
        (A.card * (ENNReal.ofReal (flowG L β) * (ker L β u b A B * f B))) := by
        unfold scale; ac_rfl
    _ = rootProb L β B * (d * ker L β u b A B * f B) := by
        rw [μ, ENNReal.mul_div_cancel (χ0 _ _) (susceptibility_lt_top hb).ne, rootedMass]
        unfold d; ac_rfl
    _ = _ := by rw [hd]

abbrev energy (L : ℕ) (β : ℝ≥0) (f : Shape → ℝ≥0∞) :=
  ∑' A, μ L β A * f A ^ 2

private theorem halfSq (x : ℝ≥0∞) : (x ^ (1/2 : ℝ)) ^ (2 : ℕ) = x := by
  rw [← ENNReal.rpow_mul_natCast]; norm_num

-- Weighted form of the inequality used in EvenCycleTraceAndVolumeTruncation.
theorem cs (L : ℕ) (β : ℝ≥0) (f g : Shape → ℝ≥0∞) :
    (∑' A, μ L β A * (f A * g A)) ^ 2 ≤ energy L β f * energy L β g := by
  let w (A : Shape) := μ L β A ^ (1 / 2 : ℝ)
  have he (A) (x y : ℝ≥0∞) : w A * x * (w A * y) = μ L β A * (x * y) := by
    rw [mul_mul_mul_comm, ← sq, show w A = μ L β A ^ (1 / 2 : ℝ) from rfl, halfSq]
  have h : (∑' A, μ L β A * (f A * g A)) ≤
      (energy L β f) ^ (1/2 : ℝ) * (energy L β g) ^ (1/2 : ℝ) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have ht := ENNReal.inner_le_Lp_mul_Lq s (fun A => w A * f A)
      (fun A => w A * g A) Real.HolderConjugate.two_two
    simp only [he, ENNReal.rpow_two, mul_pow, show ∀ A, w A ^ 2 = μ L β A from
      fun _ => halfSq _] at ht
    exact ht.trans (mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num))
      (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num)))
  exact (ENNReal.pow_le_pow_left h).trans_eq (by rw [mul_pow, halfSq, halfSq])

theorem energy_step (L : ℕ) (β : ℝ≥0) (u : ℝ≥0∞) (b : Bool) (f : Shape → ℝ≥0∞) :
    energy L β (op L β u b f) ≤
      (∑' A, μ L β A * energy L β (ker L β u b A)) * energy L β f := by
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun A => (mul_le_mul_right (cs L β (ker L β u b A) f) _).trans_eq
    (mul_assoc _ _ _).symm

theorem ker_le (hL : 1 ≤ L) (hg : 0 < flowG L β) (u : ℝ≥0∞) (b : Bool) (A B : Shape) :
    ker L β u b A B ≤ (ENNReal.ofReal (flowG L β))⁻¹ := by
  apply ENNReal.div_le_of_le_mul
  rw [mul_assoc (ENNReal.ofReal _), ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hg).ne' ENNReal.ofReal_ne_top, one_mul, ← all_rates hL u A B]
  exact tsum_le_tsum fun _ => by simp only [rate, Bool.false_eq_true, false_implies, ite_true]; split <;> simp

theorem unrestricted (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (u : ℝ≥0∞) :
    (∑' A, μ L β A * energy L β (ker L β u false A)) ≤
      (ENNReal.ofReal (flowG L β))⁻¹ ^ 2 := by
  calc
    _ ≤ ∑' A, μ L β A * ∑' B, μ L β B * ((ENNReal.ofReal (flowG L β))⁻¹ ^ 2) :=
      tsum_le_tsum fun A => mul_le_mul_right
        (tsum_le_tsum fun B => mul_le_mul_right (ENNReal.pow_le_pow_left (ker_le hL hg u false A B)) _) _
    _ = _ := by simp_rw [ENNReal.tsum_mul_right, total hb, one_mul]

abbrev path (L : ℕ) (u : ℝ≥0∞) {n : ℕ} (b : Fin n → Bool)
    (A : Fin (n + 1) → Shape) : ℝ≥0∞ :=
  (∏ i : Fin n, rate L u (b i) (A i.castSucc) (A i.succ)) * (A (Fin.last n)).card

abbrev rest (L : ℕ) (β : ℝ≥0) (u : ℝ≥0∞) {n : ℕ} (b : Fin n → Bool)
    (A : Shape) : ℝ≥0∞ :=
  ∑' B : Fin n → Shape, (∏ i, p L β (B i)) * path L u b (Fin.cons A B)

theorem rest_succ (L : ℕ) (β : ℝ≥0) (u : ℝ≥0∞) {n : ℕ} (b : Fin (n+1) → Bool) (A : Shape) :
    rest L β u b A = ∑' B, p L β B * (rate L u (b 0) A B *
      rest L β u (fun i : Fin n => b i.succ) B) := by
  unfold rest
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Shape)).tsum_eq, tsum_prod']
  refine tsum_congr fun B => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  simp only [path, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_zero]
  ac_rfl

theorem iterate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (u : ℝ≥0∞) (D : Bool → ℝ≥0∞)
    (hD : ∀ b, (∑' A, μ L β A * energy L β (ker L β u b A)) ≤ D b ^ 2)
    {n : ℕ} (b : Fin n → Bool) :
    ∃ f : Shape → ℝ≥0∞, (∀ B z, f (translate z B) = f B) ∧
      energy L β f ≤ (∏ i, D (b i)) ^ 2 ∧
      ∀ A, rest L β u b A = (A.card : ℝ≥0∞) * (scale L β ^ n * f A) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun _ _ => rfl, ?_, fun A => ?_⟩
    · simp [energy, total hb]
    · simp [rest, path, Fin.last]
  | succ n ih =>
    obtain ⟨f, hf, hnorm, hrest⟩ := ih fun i => b i.succ
    refine ⟨op L β u (b 0) f, ?_, ?_, fun A => ?_⟩
    · intro B z
      simp only [op, ker_shift]
    · rw [Fin.prod_univ_succ, mul_pow]
      exact (energy_step _ _ _ _ _).trans (mul_le_mul' (hD _) hnorm)
    · rw [rest_succ]
      simp_rw [hrest]
      calc
        _ = scale L β ^ n * ∑' B, p L β B * (B.card * (rate L u (b 0) A B * f B)) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun B => by ac_rfl
        _ = _ := by rw [step hL hb hg _ _ _ hf, pow_succ]; ac_rfl

abbrev anchored {ι : Type} (r : ι) (A : ι → Shape) (v : ℝ≥0∞) : ℝ≥0∞ :=
  if 0 ∈ A r then v else 0

theorem full_path (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (u : ℝ≥0∞) (D : Bool → ℝ≥0∞)
    (hD : ∀ b, (∑' A, μ L β A * energy L β (ker L β u b A)) ≤ D b ^ 2)
    {n : ℕ} (b : Fin n → Bool) :
    (∑' A : Fin (n+1) → Shape, (∏ i, p L β (A i)) * anchored 0 A (path L u b A)) ≤
      susceptibility L β * (scale L β ^ n * ∏ i, D (b i)) := by
  obtain ⟨f, _, hn, hf⟩ := iterate hL hb hg u D hD b
  have h : (∑' A, μ L β A * f A) ≤ ∏ i, D (b i) := by
    have h1 := Auxiliary93.weighted_schwarz (μ L β) f
    rw [total hb, one_mul] at h1
    have h2 := ENNReal.rpow_le_rpow (h1.trans hn) (by norm_num : (0 : ℝ) ≤ 1/2)
    simpa only [← ENNReal.rpow_natCast_mul, Nat.cast_ofNat, show (2 : ℝ) * (1/2) = 1 by norm_num,
      ENNReal.rpow_one] using h2
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right h _) _)
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Shape)).tsum_eq, tsum_prod',
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine le_of_eq (tsum_congr fun A => ?_)
  calc
    _ = rootProb L β A * rest L β u b A := by
      rw [rest, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun B => ?_
      simp only [Fin.consEquiv_apply, anchored, Fin.cons_zero, Fin.prod_univ_succ,
        Fin.cons_succ, rootProb, Auxiliary93.rootProb_eq]
      split <;> simp [p, mul_assoc]
    _ = (susceptibility L β * μ L β A) * (scale L β ^ n * f A) := by
      rw [hf, μ, ENNReal.mul_div_cancel (χ0 _ _) (susceptibility_lt_top hb).ne,
        rootedMass, mul_assoc]
    _ = _ := by ac_rfl

theorem seq (hb : (β : ℝ≥0∞) < criticalIntensity L) : Sequential L β := by
  intro n U r hr f hf hfm
  have inc := increasing_distinct_cluster_comparison_of_inputs
    (fun L β hb _ D r hr => sequential_cluster_exposure_coupling_of_inputs
      prescribed_clusters_probability_in_volume
      (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) L β hb D r hr)
    L β hb ((U : Set Site)ᶜ) r hr
  exact inc.1 (fun S => f (fun i => (S i).1)) (hf.comp fun _ _ h i => (h i).1)
    (hfm.comp (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)))

section
variable {ι : Type} [Fintype ι]
private theorem sep (L : ℕ) (β : ℝ≥0) (U : Shape) (w : (ι → Shape) → ℝ≥0∞) :
    atomSum L β (separateLaw (fun _ _ => U)) w =
      ∑' A, (∏ i, shapeProb L β U (A i)) * w A := by
  refine tsum_congr fun A => ?_
  let E : Option ι → Set Config := fun
    | none => Set.univ
    | some i => {ω | (A i : Set Site) ∈ clustersOff U ω}
  have he : {ω | separateLaw (fun _ _ => U) ω A} = Set.univ.pi E := by
    ext ω
    simp only [separateLaw, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i => by cases i <;> simp [E, h], fun h i => h (some i)⟩
  rw [he, ensemble, Measure.pi_pi, Fintype.prod_option]
  simp [E, shapeProb]

private theorem restore (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Shape) (r : ι → Site) (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w)
    (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    (∑' A, (∏ i, shapeProb L β U (A i)) * w A) ≤
      ∑' A, (∏ i, shapeProb L β ∅ (A i)) * w A := by
  rw [← sep, ← sep]
  exact separate_le_full hb (fun _ => False) r (fun _ _ => U) (fun _ _ => U)
    (fun _ i => i.2.elim) (fun _ _ => rfl) w hw hr

private abbrev splitAt (q : ι → Prop) :=
  Equiv.piEquivPiSubtypeProd q (fun _ => Shape)

private theorem splitSum (L : ℕ) (β : ℝ≥0) (q : ι → Prop)
    (U : (Subtype q → Shape) → Shape) (w : (ι → Shape) → ℝ≥0∞) :
    atomSum L β (hybridLaw q (fun _ => ∅) (fun A _ => U (fun j => A j))) w =
      ∑' B, percolationMeasure L β (distinctEvent ∅ B) *
        ∑' C : {i // ¬ q i} → Shape, (∏ i, shapeProb L β (U B) (C i)) *
          w ((splitAt q).symm (B,C)) := by
  rw [atomSum, ← (splitAt q).symm.tsum_eq, tsum_prod']
  refine tsum_congr fun B => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  let A := (splitAt q).symm (B,C)
  have ho : (fun j : Subtype q => A j) = B :=
    congrArg Prod.fst ((splitAt q).apply_symm_apply (B,C))
  have he : (fun j : {i // ¬ q i} => A j) = C :=
    congrArg Prod.snd ((splitAt q).apply_symm_apply (B,C))
  let E : Option ι → Set Config := fun
    | none => distinctEvent ∅ B
    | some i => if q i then Set.univ else {ω | (A i : Set Site) ∈ clustersOff (U B) ω}
  have hh : {ω | hybridLaw q (fun _ => ∅) (fun X _ => U (fun j => X j)) ω A} =
      Set.univ.pi E := by
    ext ω
    simp only [Set.mem_ofPred_eq, hybridLaw, Set.mem_pi, Set.mem_univ, true_implies, ho]
    constructor
    · rintro ⟨h, h'⟩ (i | i)
      · exact h
      · by_cases hi : q i
        · simp [hi, E]
        · simpa only [hi, ite_false, Set.mem_ofPred_eq, E] using h' ⟨i, hi⟩
    · intro h
      refine ⟨h none, fun i => ?_⟩
      simpa only [i.2, ite_false, Set.mem_ofPred_eq, E] using h (some i.val)
  rw [hh, ensemble, Measure.pi_pi, Fintype.prod_option, ← mul_assoc]
  congr 2
  rw [← Fintype.prod_subtype_mul_prod_subtype q]
  have ht : (∏ i : Subtype q, percolationMeasure L β (E (some i.val))) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [E, i.2]
  rw [ht, one_mul]
  exact Finset.prod_congr rfl fun i _ => by
    have hi : A i = C i := congrFun he i
    simp only [i.2, ite_false, E, hi, shapeProb]

theorem compare (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (q : ι → Prop) (r : ι → Site) (w : (ι → Shape) → ℝ≥0∞) (hw : Monotone w)
    (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    atomSum L β (hybridLaw q (fun _ => ∅)
      (fun A _ => unionShapes (fun i : Subtype q => A i))) w ≤
      ∑' A, (∏ i, p L β (A i)) * w A := by
  rw [← sep]
  refine le_trans ?_ (hybrid_le_separate hb (seq hb) q r (fun _ => ∅) (fun _ _ => ∅)
    (fun _ _ => le_rfl) (fun _ _ => ∅) (fun _ _ => rfl) (fun _ _ => rfl) w hw hr)
  rw [splitSum L β q unionShapes w, splitSum L β q (fun _ => ∅) w]
  refine tsum_le_tsum fun B => mul_le_mul_right ?_ _
  let mix (C : {i // ¬ q i} → Shape) := (splitAt q).symm (B,C)
  have he (C) (i : {i // ¬ q i}) : mix C i = C i :=
    congrFun (congrArg Prod.snd ((splitAt q).apply_symm_apply (B,C))) i
  have ho (C) (i : Subtype q) : mix C i = B i :=
    congrFun (congrArg Prod.fst ((splitAt q).apply_symm_apply (B,C))) i
  refine restore hb (unionShapes B) (fun i : {i // ¬ q i} => r i) (w ∘ mix) (hw.comp ?_) ?_
  · intro C D h i
    change mix C i ⊆ mix D i
    by_cases hi : q i
    · rw [ho C ⟨i,hi⟩, ho D ⟨i,hi⟩]
    · rw [he C ⟨i,hi⟩, he D ⟨i,hi⟩]
      exact h ⟨i,hi⟩
  · intro C h i
    rw [← he C i]
    exact hr _ h i
end

private theorem Wmono (L : ℕ) {A B A' B' : Shape} (ha : A ⊆ A') (hb : B ⊆ B') :
    mergeRate L A B ≤ mergeRate L A' B' := by
  refine (Auxiliary2966.mergeRate_mono L A (Finset.coe_subset.mpr hb)).trans ?_
  rw [Auxiliary45.mergeRate_symm, Auxiliary45.mergeRate_symm L (A' : Set Site)]
  exact Auxiliary2966.mergeRate_mono L B' (Finset.coe_subset.mpr ha)

abbrev guardW (L : ℕ) (u : ℝ≥0∞) (b : Bool) (A B : Shape) :=
  b = true → u < mergeRate L A B

abbrev resolved (L : ℕ) (u : ℝ≥0∞) {n : ℕ} (b : Fin n → Bool) (y : Fin n → Site)
    (A : Fin (n+1) → Shape) : ℝ≥0∞ :=
  anchored 0 A ((∏ i, if y i ∈ A i.succ then
    (if guardW L u (b i) (A i.castSucc) (A i.succ) then
      mergeRate L (A i.castSucc) ({y i} : Finset Site) else 0) else 0) *
    (A (Fin.last n)).card)

private theorem expandPath (L : ℕ) (u : ℝ≥0∞) {n : ℕ} (b : Fin n → Bool)
    (A : Fin (n+1) → Shape) :
    anchored 0 A (path L u b A) = ∑' y, resolved L u b y A := by
  by_cases ha : 0 ∈ A 0
  · simp only [resolved, anchored, ha, ite_true, ENNReal.tsum_mul_right, path]
    congr 1
    let t (i : Fin n) := A i.succ
    let f (i : Fin n) (x : Site) := if guardW L u (b i) (A i.castSucc) (A i.succ) then
      mergeRate L (A i.castSucc) ({x} : Finset Site) else 0
    have h (i : Fin n) : rate L u (b i) (A i.castSucc) (A i.succ) = ∑ x ∈ t i, f i x := by
      change (if guardW L u (b i) (A i.castSucc) (A i.succ) then _ else _) = _
      unfold f
      split_ifs <;> simp [Auxiliary49.mergeRate_finite_left, t, tsum_fintype]
      exact Finset.sum_attach (A i.succ) (fun x => ENNReal.ofReal (attachWeight L (A i.castSucc) x))
    simp_rw [h]
    rw [Finset.prod_univ_sum, tsum_eq_sum (s := Fintype.piFinset t)]
    · exact Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun i _ =>
        (ite_eq_left (Fintype.mem_piFinset.mp hy i)).symm
    · intro y hy
      obtain ⟨i, hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hy)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  · simp [anchored, ha, resolved]

private theorem resolutionMono (L : ℕ) (u : ℝ≥0∞) {n : ℕ} (b : Fin n → Bool)
    (y : Fin n → Site) : Monotone (resolved L u b y) := by
  intro A B h
  unfold resolved anchored
  split_ifs with h0 h1
  · refine mul_le_mul' (Finset.prod_le_prod (fun i _ => ?_)) (by
      exact_mod_cast Finset.card_le_card (h (Fin.last n)))
    by_cases hy : y i ∈ A i.succ
    · rw [ite_eq_left hy, ite_eq_left (h i.succ hy)]
      split_ifs with hg hg'
      · exact Wmono L (h _) le_rfl
      · exact (hg' (fun hi => (hg hi).trans_le (Wmono L (h _) (h _)))).elim
      all_goals exact bot_le
    · rw [ite_eq_right hy]; exact bot_le
  · exact (h1 (h _ h0)).elim
  all_goals exact bot_le

theorem jo_eq (g : ContactGraph) :
    Auxiliary164.joLaw g = hybridLaw (fun i => g.odd i = true) (fun _ => ∅)
      (fun A _ => letI : DecidablePred (fun i => g.odd i = true) := fun _ => Classical.propDecidable _; unionShapes (fun i : {i // g.odd i = true} => A i)) := by
  funext ω A
  apply propext
  have hu : (letI : DecidablePred (fun i => g.odd i = true) := fun _ => Classical.propDecidable _
      unionShapes (fun i : {i // g.odd i = true} => A i)) = g.oddUnion A := by
    ext x
    rw [ContactGraph.oddUnion, Finset.mem_biUnion, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Subtype.exists, Finset.mem_filter, exists_prop]
  simp only [Auxiliary164.joLaw, hybridLaw, distinctEvent, Set.mem_ofPred_eq, off_empty, ← hu]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i => h1 i.val i.2, fun i j h => Subtype.ext (h2 _ _ i.2 j.2 h)⟩,
      fun i => h3 i.val (Bool.eq_false_iff.mpr i.2)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i hi => h1 ⟨i, hi⟩,
      fun i j hi hj h => congrArg Subtype.val (h2 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h),
      fun i hi => h3 ⟨i, Bool.eq_false_iff.mp hi⟩⟩

theorem jo_path (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (u : ℝ≥0∞) (D : Bool → ℝ≥0∞)
    (hD : ∀ b, (∑' A, μ L β A * energy L β (ker L β u b A)) ≤ D b ^ 2)
    {n : ℕ} (b : Fin n → Bool) (g : ContactGraph) (σ : Fin (n+1) ≃ Fin g.n) :
    atomSum L β (Auxiliary164.joLaw g) (fun A => anchored 0 (A ∘ σ) (path L u b (A ∘ σ))) ≤
      susceptibility L β * (scale L β ^ n * ∏ i, D (b i)) := by
  have h (y : Fin n → Site) :
      atomSum L β (Auxiliary164.joLaw g) (fun A => resolved L u b y (A ∘ σ)) ≤
        ∑' A : Fin g.n → Shape, (∏ i, p L β (A i)) * resolved L u b y (A ∘ σ) := by
    rw [jo_eq]
    let r : Fin (n+1) → Site := Fin.cons 0 y
    refine compare hb (fun i => g.odd i = true) (r ∘ σ.symm) (fun A => resolved L u b y (A ∘ σ))
      (fun _ _ h => resolutionMono L u b y (fun i => h (σ i))) ?_
    intro A hn i
    obtain ⟨j, rfl⟩ := σ.surjective i
    simp only [Function.comp_apply, σ.symm_apply_apply]
    unfold resolved anchored at hn
    split at hn
    next ha =>
      cases j using Fin.cases with
      | zero => exact ha
      | succ i =>
        change y i ∈ (A ∘ σ) i.succ
        by_contra hy
        exact hn (by rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hy), zero_mul])
    next => contradiction
  have hc : atomSum L β (Auxiliary164.joLaw g) (fun A => anchored 0 (A ∘ σ) (path L u b (A ∘ σ))) ≤
      ∑' A : Fin g.n → Shape, (∏ i, p L β (A i)) * anchored 0 (A ∘ σ) (path L u b (A ∘ σ)) := by
    simp only [atomSum, expandPath L u b, ← ENNReal.tsum_mul_left]
    rw [tsum_comm, tsum_comm (f := fun A y => (∏ i, p L β (A i)) * resolved L u b y (A ∘ σ))]
    exact tsum_le_tsum h
  refine hc.trans (le_trans (le_of_eq ?_) (full_path hL hb hg u D hD b))
  let e := σ.arrowCongr (Equiv.refl Shape)
  rw [← e.tsum_eq]
  refine tsum_congr fun A => ?_
  have he : e A ∘ σ = A := by funext i; simp [e]
  rw [he, ← σ.prod_comp (fun i => p L β (e A i))]
  simp [e]

open Auxiliary1024 (anchor Wm Tup move)
open Auxiliary164 (joLaw joEta)
variable {g : ContactGraph}

abbrev sumAt (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (w : Tup g → ℝ≥0∞) :=
  atomSum L β (joLaw g) (fun A => anchor (A r) * w A)

theorem raw (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (a : Fin g.n → ℕ) (f : Tup g → ℝ≥0∞) :
    exposureSum L β g r (joLaw g) (joEta g) a (fun _ A _ _ => f A) =
      sumAt L β g r (fun A => Wm L g a A * f A) := by
  have hm (A : Tup g) : MeasurableSet {ω | joLaw g ω A} := by
    rw [jo_eq]
    exact meas_hybrid _ _ _ _
  let w (A : Tup g) := anchor (A r) * (Wm L g a A * f A)
  have he (ω : Sample (Fin g.n)) (A : Tup g) :
      (if joLaw g ω A ∧ (0 : Site) ∈ A r then
        labelledWeight L g a (fun _ A _ _ => f A) (joEta g ω A) A /
          (A r).card else 0) = {ω | joLaw g ω A}.indicator (fun _ => w A) ω := by
    simp only [w, anchor, Set.indicator_apply, Set.mem_ofPred_eq, div_eq_mul_inv, ite_and,
      Auxiliary164.label_identity, Wm]
    split_ifs <;> first | rfl | exact mul_comm .. | exact (zero_mul _).symm
  unfold exposureSum
  trans ∫⁻ ω, ∑' A, {ω | joLaw g ω A}.indicator (fun _ => w A) ω ∂ensemble L β (Fin g.n)
  · exact lintegral_congr fun ω => tsum_congr fun A => by rw [← he ω A]; congr 1
  rw [lintegral_tsum fun A => (measurable_const.indicator (hm A)).aemeasurable]
  exact tsum_congr fun A => by rw [lintegral_indicator_const (hm A), mul_comm]

private abbrev distinct (g : ContactGraph) (A : Tup g) : Prop :=
  ∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j

private theorem with_distinct (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (w : Tup g → ℝ≥0∞) :
    sumAt L β g r w =
      ∑' A, Auxiliary1024.J L β g A * anchor (A r) * (if distinct g A then w A else 0) := by
  refine tsum_congr fun A => ?_
  by_cases h : distinct g A
  · have he : {ω | joLaw g ω A} = Auxiliary1024.boxJ g A := by
      ext ω
      rw [Auxiliary1024.boxJ, Auxiliary1024.rect_iff]
      exact ⟨fun hω => ⟨hω.1, hω.2.2⟩, fun hω => ⟨hω.1, h, hω.2⟩⟩
    rw [he, ite_eq_left h, mul_assoc]; rfl
  · have he : {ω | joLaw g ω A} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hω => h hω.2.1
    rw [he, measure_empty, zero_mul, ite_eq_right h, mul_zero]

theorem reroot_path (L : ℕ) (β : ℝ≥0) (u : ℝ≥0∞) {n : ℕ} (b : Fin n → Bool)
    (g : ContactGraph) (σ : Fin (n+1) ≃ Fin g.n) (r : Fin g.n) :
    sumAt L β g r (fun A => (A (σ 0)).card * path L u b (A ∘ σ)) =
      atomSum L β (joLaw g) (fun A => anchored 0 (A ∘ σ) (path L u b (A ∘ σ))) := by
  let w (A : Tup g) := (A (σ 0)).card * path L u b (A ∘ σ)
  have hw (z : Site) (A : Tup g) :
      (if distinct g (move z A) then w (move z A) else 0) =
        if distinct g A then w A else 0 := by
    have hi (i j : Fin g.n) : move z A i = move z A j ↔ A i = A j :=
      (Auxiliary93.translate z).injective.eq_iff
    have hc i : (move z A i).card = (A i).card := Finset.card_map _
    simp only [distinct, hi, w, path, Function.comp_apply, hc, rate, Auxiliary1024.move_coe,
      Auxiliary45.mergeRate_shift]
  trans sumAt L β g (σ 0) w
  · rw [with_distinct, with_distinct]
    exact Auxiliary1024.reroot_gen L β g r (σ 0) _ hw
  · refine tsum_congr fun A => ?_
    unfold anchor anchored w
    simp only [Function.comp_apply]
    split_ifs with h
    · have hn : ((A (σ 0)).card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨0,h⟩).ne'
      rw [← mul_assoc ((A (σ 0)).card : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hn (by finiteness), one_mul]
    · rw [zero_mul]

abbrev zpowUnit (L : ℕ) (β : ℝ≥0) {m : ℕ} (a : Fin m → ℕ) :=
  zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)

theorem mark_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) (g : ContactGraph) (a : Fin g.n → ℕ) (ha : (∑ i, a i) ≤ 3)
    (A : Tup g) (hc : cutoffWeight L β g γ A ≠ 0)
    (hu : ¬ Auxiliary1033.badShape L β g γ A) (H E : Fin g.n) :
    (∏ i, ((A i).card : ℝ≥0∞) ^ a i) ≤
      ENNReal.ofReal (zpowUnit L β a * flowLambda L β ^ (-6 * γ)) * (A H).card * (A E).card := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le
    (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))
  have hLo (i) : zetaReal L β * flowLambda L β ^ γ ≤ (A i).card := by
    have h : flowLambda L β ^ γ ≤ normalizedVolume L β (A i) := by
      by_contra hn
      exact hc (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hn))
    rw [mul_comm, ← le_div_iff₀ hz]
    simpa [normalizedVolume] using h
  have hHi (i) : ((A i).card : ℝ) ≤ zetaReal L β * flowLambda L β ^ (-γ) := by
    rw [mul_comm, ← div_le_iff₀ hz]
    have h : normalizedVolume L β (A i) ≤ flowLambda L β ^ (-γ) :=
      le_of_not_gt fun h => hu (.inl ⟨i,h⟩)
    simpa [normalizedVolume] using h
  have hbig := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (neg_nonpos.mpr hγ.le)
  have hp : 0 < zpowUnit L β a := by unfold zpowUnit; positivity
  have he : (∏ i, ((A i).card : ℝ) ^ a i) ≤
      zpowUnit L β a * flowLambda L β ^ (-6 * γ) * (A H).card * (A E).card := by
    calc
      _ ≤ ∏ i, (zetaReal L β * flowLambda L β ^ (-γ)) ^ a i :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (by positivity) (hHi i) _)
      _ ≤ zetaReal L β ^ (∑ i, a i) * (flowLambda L β ^ (-γ)) ^ (4 : ℕ) := by
        rw [Finset.prod_pow_eq_pow_sum, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbig (by omega)) (by positivity)
      _ = zpowUnit L β a * flowLambda L β ^ (-6 * γ) *
          (zetaReal L β * flowLambda L β ^ γ) * (zetaReal L β * flowLambda L β ^ γ) := by
        have hlpow : (flowLambda L β ^ (-γ)) ^ (4 : ℕ) =
            flowLambda L β ^ (-6 * γ) * flowLambda L β ^ γ * flowLambda L β ^ γ := by
          rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl, ← Real.rpow_add hl]
          congr 1; push_cast; ring
        rw [hlpow, zpowUnit, zpow_sub₀ hz.ne', zpow_natCast, zpow_ofNat]
        field_simp
      _ ≤ _ := by gcongr <;> apply hLo
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul' (by positivity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)] at h
  simpa [ENNReal.ofReal_pow] using h

abbrev hsValue (L : ℕ) (β : ℝ≥0) (u : ℝ≥0∞) :=
  ∑' A, μ L β A * energy L β (ker L β u true A)

theorem hs_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (u : ℝ≥0∞) :
    hsValue L β u =
      volumeBiased L β (fun A => volumeBiased L β (fun B =>
        ((∑' x : Site,
            let W := mergeRate L A ((· + x) '' B)
            if u < W then W else 0) /
            (ENNReal.ofReal (flowG L β) * (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞))) ^ 2)) := by
  simp only [vb hb, hsValue, energy, ker, rate, true_implies, Auxiliary93.translate_apply,
    Finset.coe_image, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

def exempt {k n : ℕ} (σ : Fin (n+1) ≃ Fin (2*k)) (E E' : Fin (2*k)) : Finset (Fin n) :=
  (Finset.univ.filter fun i => σ i.castSucc = E') ∪
  (Finset.univ.filter fun i => σ i.succ = E') ∪
  (Finset.univ.filter fun i => σ i.succ = E)

theorem exempt_le {k n : ℕ} (σ : Fin (n+1) ≃ Fin (2*k)) (E E' : Fin (2*k)) :
    (exempt σ E E').card ≤ 3 := by
  have one (f : Fin n → Fin (n+1)) (hf : Function.Injective f) (i : Fin (2*k)) :
      (Finset.univ.filter fun j => σ (f j) = i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => hf (σ.injective ?_)
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (one Fin.castSucc (Fin.castSucc_injective n) E') (one Fin.succ (Fin.succ_injective n) E')))
    (one Fin.succ (Fin.succ_injective n) E))

abbrev flags {k n : ℕ} (σ : Fin (n+1) ≃ Fin (2*k)) (E E' : Fin (2*k))
    (i : Fin n) : Bool := decide (i ∉ exempt σ E E')

abbrev large (L : ℕ) (g : ContactGraph) (E E' : Fin g.n) (t : ℝ) (A : Tup g) : Prop :=
  ∀ (B H : Fin g.n), g.odd B = false → B ≠ E → B ≠ E' →
    (∃ e, g.ends e = (B,H) ∨ g.ends e = (H,B)) →
    t < (mergeRate L (A B) (A H)).toReal

theorem cut_product {k n : ℕ} (E E' H : Fin (2*k)) (σ τ : Fin (n+1) ≃ Fin (2*k))
    (h₀ : σ (Auxiliary1033.first n) = H) (h₁ : σ (Fin.last n) = E)
    (he : ∀ i, let w := σ (finRotate _ i)
      (τ i = σ i ∧ finRotate _ (τ i) = w) ∨
      (τ i = w ∧ finRotate _ (τ i) = σ i))
    {t : ℝ} (ht : 0 ≤ t) (A : Fin (2*k) → Shape)
    (h : large L (ContactGraph.cycle k) E E' t A) :
    (∏ i : Fin (2*k), mergeRate L (A i) (A (finRotate _ i))) =
      mergeRate L (A E) (A H) * ∏ i, rate L (ENNReal.ofReal t) (flags σ E E' i)
        (A (σ i.castSucc)) (A (σ i.succ)) := by
  rw [Auxiliary1033.cycle_prod E H σ τ h₀ h₁ he]
  congr 1
  refine Finset.prod_congr rfl fun i _ => (ite_eq_left ?_).symm
  intro hi
  have hx : σ i.castSucc ≠ E := fun hh =>
    Fin.castSucc_ne_last i (σ.injective (hh.trans h₁.symm))
  simp only [flags, decide_eq_true_eq, exempt, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, not_or] at hi
  let g := ContactGraph.cycle k
  have he' : let x := σ i.castSucc; let y := σ i.succ
      g.ends (τ i.castSucc) = (x,y) ∨ g.ends (τ i.castSucc) = (y,x) := by
    have ht' := he i.castSucc
    rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt (by simp)] at ht'
    exact ht'.imp (fun h' => Prod.ext h'.1 h'.2) (fun h' => Prod.ext h'.1 h'.2)
  have ho : g.odd (σ i.castSucc) ≠ g.odd (σ i.succ) := by
    have ne : g.odd (g.ends (τ i.castSucc)).1 ≠ g.odd (g.ends (τ i.castSucc)).2 :=
      Auxiliary1033.cycle_bipartite _ _
    rcases he' with he' | he' <;> rw [he'] at ne
    · exact ne
    · exact ne.symm
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr ?_) ENNReal.ofReal_toReal_le
  cases hx' : g.odd (σ i.castSucc) with
  | false => exact h _ _ hx' hx hi.1.1 ⟨_,he'⟩
  | true =>
    rw [hx'] at ho
    rw [Auxiliary45.mergeRate_symm]
    exact h _ _ (Bool.eq_false_iff.mpr ho.symm) hi.2 hi.1.2 ⟨_,he'.symm⟩

end
end Auxiliary1413
end Z6
