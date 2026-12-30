module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Cycles.GraphCore
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMass
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import TauCeti.Analysis.Fourier.Monomial

/-! # Separated path intersection on alternating cycles -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6
namespace Auxiliary1294
open Auxiliary170 hiding prob
open Auxiliary1034 (prob)
noncomputable section
variable {L : ℕ} {β : ℝ≥0}
private abbrev Pt := Auxiliary170.Site
private abbrev Tor := UnitAddTorus (Fin 6)
private abbrev sh (A : Shape) (z : Pt) := shiftedShape z A
private abbrev μ (L : ℕ) (β : ℝ≥0) (A : Shape) :=
  (A.val.card : ℝ≥0∞)^2 * Auxiliary93.shapeProb L β ∅ A.val / susceptibility L β
private abbrev den (L : ℕ) (β : ℝ≥0) (A C : Shape) :=
  flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card
private abbrev edge (L : ℕ) (β : ℝ≥0) (A C : Shape) :=
  Kpos L β 0 (fun _ => 1) A.val C.val / ENNReal.ofReal (den L β A C)

private theorem sh_val (A : Shape) (z : Pt) : (sh A z).val = z +ᵥ A.val := rfl
private theorem sh_add (A : Shape) (s t : Pt) : sh (sh A s) t = sh A (t+s) :=
  Subtype.ext (add_vadd t s A.val).symm
private theorem μ_shift (A : Shape) (z : Pt) : μ L β (sh A z) = μ L β A := by
  have h := Auxiliary93.shapeProb_shift L β ∅ A.val z
  simp only [Finset.image_empty, image_eq_vadd] at h
  simp only [μ, sh_val, h, Finset.card_vadd_finset]
private theorem μ_root (A : Shape) : rootWeight A 0 * μ L β A = prob L β A := by
  have hn : (A.val.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast A.property.card_ne_zero
  rw [μ, Auxiliary1034.prob, Auxiliary93.rootProb_eq, rootWeight]
  split_ifs
  · rw [← mul_div_assoc, ← mul_assoc, sq, ← mul_assoc, ENNReal.inv_mul_cancel hn (by finiteness), one_mul]
  · simp
private theorem unroot (f : Shape → ℝ≥0∞) :
    (∑' A, μ L β A * f A) = ∑' A, prob L β A * ∑' z, f (sh A z) := by
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm (f := fun A z => prob L β A * f (sh A z))]
  have h (z : Pt) : (∑' A, prob L β A * f (sh A z)) =
      ∑' A, rootWeight A z * (μ L β A * f A) := by
    rw [← (shiftedShape (-z)).tsum_eq]
    refine tsum_congr fun A => ?_
    rw [← μ_root, rootWeight_shift, μ_shift, sh_add, add_neg_cancel, mul_assoc]
    rw [show sh A 0 = A by exact Subtype.ext (zero_vadd _ A.val)]
  simp_rw [h]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_right, sum_rootWeight, one_mul]

private theorem edge_shift (A C : Shape) (z : Pt) :
    edge L β (sh A z) (sh C z) = edge L β A C := by
  simp only [edge, den, sh_val, ← image_eq_vadd, Finset.card_image_of_injective _ (add_left_injective z), Kpos_shift]

private def run (L : ℕ) (β : ℝ≥0) : ℕ → Shape → Shape → ℝ≥0∞
  | 0 => edge L β
  | n+1 => fun A C => ∑' B, μ L β B * (run L β n A B * edge L β B C)
private abbrev wave (L : ℕ) (β : ℝ≥0) (θ : Tor) (A C : Shape) (z : Pt) :=
  mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
    (den L β A C : ℂ)
private abbrev block (L : ℕ) (β : ℝ≥0) (θ : Tor) (A C : Shape) := ∑' z, wave L β θ A C z
private abbrev step (L : ℕ) (β : ℝ≥0) (θ : Tor) (H : Shape → Shape → ℂ) (A C B : Shape) :=
  ((prob L β B).toReal : ℂ) * H A B * block L β θ B C
private abbrev power (L : ℕ) (β : ℝ≥0) (θ : Tor) (n : ℕ) :=
  (fun H A C => ∑' B, step L β θ H A C B)^[n] (block L β θ)
private abbrev row (L : ℕ) (β : ℝ≥0) (A : Shape) :=
  (∑' S, prob L β S * ‖power L β 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)

private abbrev ft (f : Pt → ℝ≥0∞) (θ : Tor) := ∑' z, (f z).toReal * mFourier z θ
private theorem ft_zero (f : Pt → ℝ≥0∞) (hf : (∑' z, f z) ≠ ⊤) :
    ft f 0 = ((∑' z, f z).toReal : ℂ) := by
  simp [ft, mFourier, ENNReal.tsum_toReal_eq (fun z => ne_top_of_le_ne_top hf (le_tsum f z)), Complex.ofReal_tsum]
private theorem ft_sum {ι : Type} (f : ι → Pt → ℝ≥0∞) (hf : (∑' i, ∑' z, f i z) ≠ ⊤) (θ : Tor) :
    ft (fun z => ∑' i, f i z) θ = ∑' i, ft (f i) θ := by
  have h : (∑' p : ι × Pt, f p.1 p.2) ≠ ⊤ := by rwa [tsum_prod']
  have hs : Summable (fun p : ι × Pt => ((f p.1 p.2).toReal : ℂ) * mFourier p.2 θ) :=
    Summable.of_norm (by simpa using ENNReal.summable_toReal h)
  unfold ft
  rw [← Summable.tsum_comm (f := fun i z => ((f i z).toReal : ℂ) * mFourier z θ) hs]
  refine tsum_congr fun z => ?_
  rw [ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top h (le_tsum _ (i,z))),
    Complex.ofReal_tsum, tsum_mul_right]

private theorem sum_fin {ι : Type} (f : ι → ℝ≥0∞) (hf : ∀ i, f i ≠ ⊤)
    (hs : Summable (fun i => ((f i).toReal : ℂ))) : (∑' i, f i) ≠ ⊤ := by
  have h := ENNReal.ofReal_tsum_of_nonneg (fun i => (show 0 ≤ (f i).toReal from ENNReal.toReal_nonneg))
    (by simpa using hs.norm)
  simp only [ENNReal.ofReal_toReal (hf _)] at h
  exact h ▸ ENNReal.ofReal_ne_top

private theorem ft_conv (f g : Pt → ℝ≥0∞) (hf : (∑' z, f z) ≠ ⊤) (hg : (∑' z, g z) ≠ ⊤)
    (θ : Tor) : ft (fun z => ∑' t, f t * g (z-t)) θ = ft f θ * ft g θ := by
  have h t : (∑' z, f t * g (z-t)) = f t * ∑' z, g z := by
    rw [ENNReal.tsum_mul_left, ← (Equiv.subRight t).tsum_eq g]; rfl
  rw [ft_sum (fun t z => f t * g (z-t)) (by simp_rw [h, ENNReal.tsum_mul_right]; exact ENNReal.mul_ne_top hf hg),
    ft, ft, ← tsum_mul_right]
  refine tsum_congr fun t => ?_
  rw [ft, ← (Equiv.addRight t).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, ENNReal.toReal_mul, Complex.ofReal_mul, mFourier_add]
  ring

private theorem den_pos (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    0 < den L β A C := by
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hG := Auxiliary243.flowG_pos hL hb
  have ha := A.property.card_pos
  have hc := C.property.card_pos
  unfold den
  positivity

private theorem base_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) (θ : Tor) (z : Pt) :
    wave L β θ A C z = ((edge L β A (sh C z)).toReal : ℂ) * mFourier z θ := by
  have h := Kpos_kernel hL hb 0 (fun _ => 1) (fun _ => le_rfl) A.val (z +ᵥ C.val)
  have he : markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) =
      ((Kpos L β 0 (fun _ => 1) A.val (z +ᵥ C.val)).toReal : ℂ) := by
    refine Eq.trans ?_ h
    unfold markedContactKernel
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    refine tsum_congr fun F => ?_
    have hf : (F : Set Pt).Finite := by
      obtain ⟨F, x, _, rfl⟩ := F
      exact (hω x).subset fun _ hy => isUpperSet_connection _ _
        (show closeAt (A.val ∪ (z +ᵥ C.val)) ω ≤ ω by intro e; cases he : ω e <;> simp [closeAt, he]) hy
    simp [finLift, hf]
  simp only [wave, he, edge, ENNReal.toReal_div, ENNReal.toReal_ofReal (den_pos hL hb _ _).le,
    sh_val, den, Finset.card_vadd_finset, Complex.ofReal_div]
  ring

private theorem run_ft (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : ∀ θ A C, Summable (wave L β θ A C))
    (hp : ∀ θ j A C, Summable (step L β θ (power L β θ j) A C))
    (n : ℕ) (A C : Shape) :
    (∑' z, run L β n A (sh C z)) ≠ ⊤ ∧
      ∀ θ, ft (fun z => run L β n A (sh C z)) θ = power L β θ n A C := by
  have base (C B : Shape) : (∑' z, edge L β B (sh C z)) ≠ ⊤ := by
    refine sum_fin _ (fun z => ENNReal.div_ne_top (Kpos_finite hL hb 0 _ (fun _ => le_rfl) _ _).ne
      (ENNReal.ofReal_pos.mpr (den_pos hL hb _ _)).ne') ?_
    simpa only [base_eq hL hb, show ∀ z : Pt, mFourier z 0 = 1 by intro z; simp [mFourier], mul_one] using (show Summable (fun z => wave L β 0 B C z) from hs 0 B C)
  have be (C B : Shape) (θ : Tor) : ft (fun z => edge L β B (sh C z)) θ = block L β θ B C :=
    tsum_congr fun z => (base_eq hL hb B C θ z).symm
  induction n generalizing C with
  | zero => exact ⟨base C A, be C A⟩
  | succ n ih =>
    let f (B : Shape) (z : Pt) := prob L β B * ∑' t, run L β n A (sh B t) * edge L β B (sh C (z-t))
    have eq (z : Pt) : run L β (n+1) A (sh C z) = ∑' B, f B z := by
      simp only [run]
      rw [unroot (fun B => run L β n A B * edge L β B (sh C z))]
      refine tsum_congr fun B => congrArg (_ * ·) (tsum_congr fun t => ?_)
      rw [← edge_shift B (sh C (z-t)) t, sh_add, add_sub_cancel]
    have hf (B : Shape) : (∑' z, f B z) ≠ ⊤ := by
      have e t : (∑' z, edge L β B (sh C (z-t))) = ∑' z, edge L β B (sh C z) :=
        (Equiv.subRight t).tsum_eq (fun z => edge L β B (sh C z))
      unfold f
      rw [ENNReal.tsum_mul_left, tsum_comm]
      simp_rw [ENNReal.tsum_mul_left, e, ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top (Auxiliary1208.prob_ne_top hb B) (ENNReal.mul_ne_top (ih B).1 (base C B))
    have he (B : Shape) (θ : Tor) : ft (f B) θ = step L β θ (power L β θ n) A C B := by
      rw [step, ← (ih B).2 θ, ← be, mul_assoc, ← ft_conv _ _ (ih B).1 (base C B)]
      simp only [ft, f, ENNReal.toReal_mul, Complex.ofReal_mul, mul_assoc, tsum_mul_left]
    have ht : (∑' B, ∑' z, f B z) ≠ ⊤ := by
      refine sum_fin _ hf ?_
      have h : Summable (fun B => step L β 0 (power L β 0 n) A C B) := hp 0 n A C
      simpa only [← he, ft_zero _ (hf _)] using h
    simp_rw [eq]
    refine ⟨by rwa [tsum_comm], fun θ => ?_⟩
    rw [ft_sum f ht]
    simp only [he, power, Function.iterate_succ_apply']

private theorem invert (f : Pt → ℝ≥0∞) (hf : (∑' z, f z) ≠ ⊤) (z : Pt) :
    ‖∫ θ, ft f θ * conj (mFourier z θ)‖ₑ = f z := by
  let g (t : Pt) (θ : Tor) := ((f t).toReal : ℂ) * mFourier (t + -z) θ
  have hi t : Integrable (g t) := (continuous_const.mul (mFourier _).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h θ : ft f θ * conj (mFourier z θ) = ∑' t, g t θ := by
    simp only [ft, ← tsum_mul_right, g, mFourier_add, mFourier_neg, mul_assoc]
  simp_rw [h]
  rw [← integral_tsum_of_summable_integral_norm hi (by simpa [g] using ENNReal.summable_toReal hf)]
  have e t : ∫ θ, g t θ = if t = z then ((f t).toReal : ℂ) else 0 := by
    rw [show ∫ θ, g t θ = _ from integral_const_mul _ _, Auxiliary22.integral_mFourier, ← sub_eq_add_neg]
    simp [sub_eq_zero, mul_ite]
  rw [tsum_eq_single z (fun t ht => by simp [e, ht]), e, ite_eq_left rfl, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hf (le_tsum f z))]

private theorem run_shift (n : ℕ) (A C : Shape) (z : Pt) :
    run L β n (sh A z) (sh C z) = run L β n A C := by
  induction n generalizing C with
  | zero => exact edge_shift A C z
  | succ n ih =>
    simp only [run]
    rw [← (shiftedShape z).tsum_eq]
    exact tsum_congr fun B => by rw [μ_shift, ih, edge_shift]

private abbrev chain (L : ℕ) (β : ℝ≥0) (A C : Shape) {n : ℕ} (v : Fin n → Shape) :=
  (∏ i, μ L β (v i)) * ∏ i : Fin (n+1), edge L β (Fin.cons (α := fun _ => Shape) A v i)
    (Fin.snoc (α := fun _ => Shape) v C i)

private theorem chain_snoc {n : ℕ} (A B C : Shape) (v : Fin n → Shape) :
    chain L β A C (Fin.snoc (α := fun _ => Shape) v B) =
      μ L β B * (chain L β A B v * edge L β B C) := by
  unfold chain
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (n := n+1)]
  simp only [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc, Fin.snoc_last]
  ac_rfl

private theorem chain_eq (n : ℕ) (A C : Shape) : (∑' v : Fin n → Shape, chain L β A C v) = run L β n A C := by
  induction n generalizing C with
  | zero => simp [chain, run, Fin.snoc]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Shape)).tsum_eq, tsum_prod']
    simp only [Fin.snocEquiv_apply, chain_snoc]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih, run]

private theorem chain_cut (n m : ℕ) (A C : Shape) (F : Shape → ℝ≥0∞) :
    (∑' v : Fin (n+1+m) → Shape, F (v ⟨n, by omega⟩) * chain L β A C v) =
      ∑' B, μ L β B * (F B * run L β n A B * run L β m B C) := by
  induction m generalizing C with
  | zero =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Shape)).tsum_eq, tsum_prod']
    change (∑' B, ∑' v : Fin n → Shape, F (Fin.snoc (α := fun _ => Shape) v B (Fin.last n)) *
        chain L β A C (Fin.snoc (α := fun _ => Shape) v B)) = _
    simp only [Fin.snoc_last, chain_snoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, chain_eq, run]
    exact tsum_congr fun _ => by ac_rfl
  | succ m ih =>
    change (∑' v : Fin (n+1+m+1) → Shape, F (v ⟨n, by omega⟩) * chain L β A C v) = _
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1+m+1) => Shape)).tsum_eq, tsum_prod']
    have e : (⟨n, by omega⟩ : Fin (n+1+m+1)) = (⟨n, by omega⟩ : Fin (n+1+m)).castSucc := rfl
    simp only [Fin.snocEquiv_apply, e, Fin.snoc_castSucc, chain_snoc]
    simp_rw [show ∀ (x : Shape) (b c d : ℝ≥0∞), F x * (b * (c*d)) = b * ((F x*c)*d) from fun _ _ _ _ => by ac_rfl,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih]
    simp only [run, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl

variable {k : ℕ} [NeZero k]
private abbrev trace (L : ℕ) (β : ℝ≥0) (i : Fin k) (H : (Fin k → Shape) → ℝ≥0∞) :=
  ∑' v, rootWeight (v i) 0 * ((∏ j, μ L β (v j)) * H v)

omit [NeZero k] in
private theorem reroot (i j : Fin k) (H : (Fin k → Shape) → ℝ≥0∞)
    (hH : ∀ v z, H (fun a => sh (v a) z) = H v) : trace L β i H = trace L β j H := by
  let F (v : Fin k → Shape) := (∏ a, μ L β (v a)) * H v
  have e (z : Pt) : (∑' v, rootWeight (v i) 0 * rootWeight (v j) z * F v) =
      ∑' v, rootWeight (v i) (-z) * rootWeight (v j) 0 * F v := by
    rw [← (Equiv.piCongrRight (fun _ : Fin k => shiftedShape (-z))).tsum_eq
      (fun v => rootWeight (v i) (-z) * rootWeight (v j) 0 * F v)]
    refine tsum_congr fun v => ?_
    have hz : rootWeight (sh (v i) (-z)) (-z) = rootWeight (v i) 0 := by
      simp only [rootWeight, sh_val, Finset.card_vadd_finset]; simp [← image_eq_vadd]
    change _ = rootWeight (sh (v i) (-z)) (-z) * rootWeight (sh (v j) (-z)) 0 * F (fun a => sh (v a) (-z))
    simp only [hz, rootWeight_shift, F, μ_shift, hH]
  have h := congrArg (fun g : Pt → ℝ≥0∞ => ∑' z, g z) (funext e)
  rw [tsum_comm, tsum_comm (f := fun z v => rootWeight (v i) (-z) * rootWeight (v j) 0 * F v)] at h
  have er (A : Shape) : (∑' z, rootWeight A (-z)) = 1 := (Equiv.neg Pt).tsum_eq _ |>.trans (sum_rootWeight A)
  simpa only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, er, sum_rootWeight, one_mul, mul_one] using h

private abbrev closed (L : ℕ) (β : ℝ≥0) (v : Fin k → Shape) :=
  ∏ i, edge L β (v i) (v (i+1))

private theorem diagonal (n : ℕ) :
    trace (k := n+1) L β 0 (closed L β) = ∑' A, prob L β A * run L β n A A := by
  rw [trace, ← (Fin.consEquiv (fun _ : Fin (n+1) => Shape)).tsum_eq, tsum_prod']
  refine tsum_congr fun A => ?_
  rw [← chain_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  simp only [Fin.consEquiv_apply, Fin.cons_zero, closed, chain]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← mul_assoc, μ_root]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases i using Fin.lastCases with
  | last => rw [Fin.last_add_one, Fin.cons_zero, Fin.snoc_last]
  | cast j => rw [cast_next, Fin.cons_succ, Fin.snoc_castSucc]

private abbrev mid (L : ℕ) (β : ℝ≥0) (i l : Fin k) (D : Shape → Shape → Shape → ℝ≥0∞)
    (v : Fin k → Shape) :=
  ∏ j, if j = i then D (v i) (v (i+1)) (v l) else edge L β (v j) (v (j+1))

private theorem rotated (i l : Fin k) (D : Shape → Shape → Shape → ℝ≥0∞)
    (hD : ∀ A C B z, D (sh A z) (sh C z) (sh B z) = D A C B) :
    trace L β 0 (mid L β i l D) = trace L β 0 (mid L β 0 (l-i) D) := by
  rw [reroot (L := L) (β := β) 0 i _ (by intros; simp only [mid, hD, edge_shift])]
  unfold trace
  let e := Equiv.addRight i
  rw [← (e.arrowCongr (Equiv.refl Shape)).tsum_eq]
  refine tsum_congr fun v => ?_
  have hv : (e.arrowCongr (Equiv.refl Shape)) v = fun a => v (a-i) := by
    funext a; exact congrArg v (e.symm_apply_eq.mpr (sub_add_cancel a i).symm)
  rw [hv]
  simp only [sub_self]
  erw [Equiv.prod_comp (Equiv.subRight i) (fun a => μ L β (v a))]
  congr 2
  unfold mid
  rw [← Equiv.prod_comp e (fun j => if j = i then D (v (i-i)) (v (i+1-i)) (v (l-i)) else edge L β (v (j-i)) (v (j+1-i)))]
  simp [e, add_right_comm _ i (1 : Fin k)]

private theorem cycle_cut (n m : ℕ) (D : Shape → Shape → Shape → ℝ≥0∞) :
    trace (k := n+1+m+1+1) L β 0 (mid L β 0 ⟨n+2, by omega⟩ D) =
      ∑' A, prob L β A * ∑' C, μ L β C * ∑' B, μ L β B * (D A C B * run L β n C B * run L β m B A) := by
  let d := n+1+m
  rw [trace, ← (Fin.consEquiv (fun _ : Fin (n+1+m+1+1) => Shape)).tsum_eq, tsum_prod']
  refine tsum_congr fun A => ?_
  rw [← (Fin.consEquiv (fun _ : Fin (n+1+m+1) => Shape)).tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  rw [← chain_cut n m C A (D A C), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  let w := Fin.cons (α := fun _ : Fin (d+1) => Shape) C v
  let u := Fin.cons (α := fun _ : Fin (d+1+1) => Shape) A w
  have hu (j : Fin (d+1)) : u (j.succ+1) = Fin.snoc (α := fun _ => Shape) v A j := by
    cases j using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.last_add_one, Fin.snoc_last]; rfl
    | cast j => rw [← Fin.castSucc_succ, cast_next, Fin.snoc_castSucc]; simp [u,w]
  have one : (0 : Fin (d+1+1)) + 1 = (0 : Fin (d+1)).succ := by simp
  have hl : u ⟨n+2, by unfold d; omega⟩ = v ⟨n, by omega⟩ := by
    change u (⟨n, by unfold d; omega⟩ : Fin d).succ.succ = _
    unfold u w; rw [Fin.cons_succ, Fin.cons_succ]
  change rootWeight (u 0) 0 * ((∏ i, μ L β (u i)) * mid L β 0 _ D u) = _
  rw [mid, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ (n := d+1)]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, one, hl, hu]
  simp only [u, w, Fin.cons_zero, Fin.cons_succ, chain, ← μ_root]
  ac_rfl

private theorem separate (i l : Fin k) (h₁ : 449 ≤ (l-i).val) (h₂ : (l-i).val + 448 ≤ k)
    (D : Shape → Shape → Shape → ℝ≥0∞)
    (hD : ∀ A C B z, D (sh A z) (sh C z) (sh B z) = D A C B) :
    ∃ n m : ℕ, 448 ≤ n+1 ∧ 448 ≤ m+1 ∧ n+1 ≤ k ∧ m+1 ≤ k ∧
    trace L β 0 (mid L β i l D) =
      ∑' A, prob L β A * ∑' C, μ L β C * ∑' B, μ L β B * (D A C B * run L β n C B * run L β m B A) := by
  rw [rotated i l D hD]
  generalize l-i = j at *
  obtain ⟨n,hn⟩ : ∃ n, j.val = n + 2 := ⟨j.val - 2, by omega⟩
  obtain ⟨m,hm⟩ : ∃ m, k = n+1+m+1+1 := ⟨k-j.val-1, by omega⟩
  refine ⟨n,m,by omega,by omega,by omega,by omega,?_⟩
  subst k
  rw [show j = ⟨n+2, by omega⟩ from Fin.ext hn]
  exact cycle_cut n m D

private abbrev spatial (L : ℕ) (β : ℝ≥0) (n : ℕ) (R : ℝ≥0∞) :=
  ∀ (A B : Shape) (s t : Pt), run L β n (sh A s) (sh B t) ≤ R * row L β A * row L β B

private theorem space_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < corrLength L β)
    (hs : ∀ θ A C, Summable (wave L β θ A C))
    (hp : ∀ θ j A C, Summable (step L β θ (power L β θ j) A C))
    (n : ℕ) (R : ℝ)
    (h : ∀ A C z, ENNReal.ofReal (corrLength L β ^ 6) *
      ‖∫ θ, power L β θ n A C * conj (mFourier z θ)‖ₑ ≤ ENNReal.ofReal R * row L β A * row L β C) :
    spatial L β n (ENNReal.ofReal R / ENNReal.ofReal (corrLength L β ^ 6)) := by
  intro A B s t
  obtain ⟨hf,he⟩ := run_ft hL hb hs hp n A B
  have hh := h A B (t-s)
  simp_rw [← he, invert _ hf] at hh
  have hz := ENNReal.ofReal_pos.mpr (pow_pos hx 6)
  rw [← add_sub_cancel s t, ← sh_add, run_shift, div_eq_mul_inv]
  rw [mul_right_comm _ _ (row L β A), mul_right_comm _ _ (row L β B), ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl hz.ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hh

private abbrev rate (L : ℕ) (β : ℝ≥0) (A : Shape) :=
  ENNReal.ofReal (attachRate L β 1 A.val + attachRate L β 2 A.val)

private theorem rate_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hv : |vRate L β| ≤ 10) (hη : eta1 L β + eta2 L β ≤ 1)
    {R : ℝ≥0∞} (hR : (∑' A, prob L β A * row L β A ^ 2) ≤ R) :
    (∑' A, prob L β A * (row L β A * rate L β A)) ≤ R + 200 := by
  obtain ⟨-, h2,h1⟩ := marked_attachment_means hL hb
  let v (i : ℕ) (A : Shape) := ENNReal.ofReal ((attachRate L β i A.val -
    volumeBiasedReal L β (finLift (attachRate L β i)))^2)
  have hs : (∑' A, prob L β A * (v 1 A + v 2 A)) ≤ 1 := by
    simp only [eta1, eta2, centredD2, Auxiliary1034.prob_eval hb, finLift_coe] at hη
    simpa only [mul_add, tsum_add, v] using hη
  have hh (x a b y : ℝ) (hy : |y| ≤ 10) :
      x * (a+b) ≤ x^2 + (2 * ((a-1)^2 + (b-(1+y/3))^2) + 100) := by
    nlinarith only [sq_nonneg (x - (a+b)/2), sq_nonneg ((a-1)-(b-(1+y/3))),
      sq_nonneg (a+b-2*(2+y/3)), sq_nonneg (2+y/3), abs_le.mp hy,
      mul_nonneg (sub_nonneg.mpr (abs_le.mp hy).2) (sub_nonneg.mpr (abs_le.mp hy).1),
      sq_nonneg (a-1), sq_nonneg (b-(1+y/3))]
  calc
    _ ≤ ∑' A, prob L β A * (row L β A ^ 2 + (2 * (v 1 A + v 2 A) + 100)) := by
      apply tsum_le_tsum
      intro A
      refine mul_le_mul_right ?_ _
      by_cases ht : row L β A = ⊤
      · simp [ht]
      conv_lhs => lhs; rw [← ENNReal.ofReal_toReal ht]
      conv_rhs => lhs; lhs; rw [← ENNReal.ofReal_toReal ht]
      simp only [rate, v, h1, h2, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      have h := ENNReal.ofReal_le_ofReal (hh (row L β A).toReal (attachRate L β 1 A.val) (attachRate L β 2 A.val) _ hv)
      rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
      simpa only [ENNReal.ofReal_ofNat] using h
    _ ≤ _ := by
      simp only [mul_add, mul_left_comm (prob L β _) 2, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        show (∑' A, prob L β A) = 1 from Auxiliary1208.prob_total hb]
      simp only [mul_add, tsum_add] at hs
      refine add_le_add hR ?_
      calc _ ≤ 2 * (1 : ℝ≥0∞) + 1 * 100 := by rw [← mul_add]; gcongr
           _ ≤ _ := by norm_num

private theorem sh_zero (A : Shape) : sh A 0 = A := Subtype.ext (zero_vadd _ A.val)
private abbrev unit (L : ℕ) (β : ℝ≥0) := ENNReal.ofReal (chiReal L β * flowLambda L β * zetaReal L β ^ (-(2:ℤ)))

private theorem normalize (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (H : (Fin k → Finset Pt) → Fin k → ℝ≥0∞) :
    (∑' B, if 0 ∈ B 0 then (∏ i, Auxiliary93.shapeProb L β ∅ (B i) * H B i) / ((B 0).card : ℝ≥0∞) else 0) /
      Auxiliary1034.units L β k =
    trace L β 0 (fun v => ∏ i, H (fun j => (v j).val) i / ENNReal.ofReal (den L β (v i) (v (i+1)))) /
      unit L β := by
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hg := Auxiliary243.flowG_pos hL hb
  let r := ENNReal.ofReal ((flowG L β * chiReal L β)^(2*k))
  have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hu : Auxiliary1034.units L β k = unit L β * r := by
    unfold r unit Auxiliary1034.units
    rw [← ENNReal.ofReal_mul' (by positivity)]
    simp only [exposureUnit, ContactGraph.cycle, ite_true, cycleUnitU, Finset.sum_const_zero, Nat.cast_zero, zero_sub]
    congr 1; ring
  let F := fun B : Fin k → Finset Pt => if 0 ∈ B 0 then (∏ i, Auxiliary93.shapeProb L β ∅ (B i) * H B i) / ((B 0).card : ℝ≥0∞) else 0
  change (∑' B, F B) / _ = _
  rw [hu, ← ENNReal.mul_div_mul_right _ (unit L β) hr ENNReal.ofReal_ne_top, trace, ← ENNReal.tsum_mul_right,
    tsum_shape F (fun B j hj => by simp [F, Finset.prod_eq_zero (f := fun i => Auxiliary93.shapeProb L β ∅ (B i) * H B i)
      (Finset.mem_univ j) (by simp [hj])])]
  congr 1
  refine tsum_congr fun v => ?_
  let a (i : Fin k) := ((v i).val.card : ℝ≥0∞)
  let c := susceptibility L β
  have hc : c ≠ 0 := by rw [chiReal_coe] at hχ; exact (ENNReal.toReal_pos_iff.mp hχ).1.ne'
  have hc' : c ≠ ⊤ := (susceptibility_lt_top hb).ne
  have hχ' : ENNReal.ofReal (chiReal L β) = c := by rw [chiReal_coe, ENNReal.ofReal_toReal hc']
  have ed i : ENNReal.ofReal (den L β (v i) (v (i+1))) =
      ENNReal.ofReal (flowG L β)^2 * c * a i * a (i+1) := by
    rw [den, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hg.le, hχ', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have ep : (∏ i, ENNReal.ofReal (den L β (v i) (v (i+1)))) * c^k = (∏ i, a i)^2 * r := by
    simp only [ed, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, r,
      ENNReal.ofReal_pow (mul_nonneg hg.le hχ.le), ENNReal.ofReal_mul hg.le, hχ', pow_mul, mul_pow]
    rw [show (∏ i, a (i+1)) = ∏ i, a i from Equiv.prod_comp (Equiv.addRight (1 : Fin k)) a]
    simp only [mul_pow, sq]; ring
  let d := ∏ i, ENNReal.ofReal (den L β (v i) (v (i+1)))
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (den_pos hL hb _ _)).ne'
  have hd' : d ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have he : (∏ i, a i)^2 * c⁻¹^k * d⁻¹ * r = 1 := by
    rw [← ENNReal.inv_pow, mul_assoc _ _ d⁻¹, ← ENNReal.mul_inv (.inr hd') (.inr hd), mul_comm (c^k), ep,
      mul_right_comm, ENNReal.mul_inv_cancel (by rw [← ep]; exact mul_ne_zero hd (pow_ne_zero _ hc))
        (by rw [← ep]; exact ENNReal.mul_ne_top hd' (ENNReal.pow_ne_top hc'))]
  simp only [F, μ, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow]
  split_ifs with hv
  · rw [rootWeight, ite_eq_left hv]
    conv_lhs => rw [← mul_one (_ * _), ← he]
    unfold a c d
    rw [ENNReal.prod_inv_distrib (fun _ _ _ _ _ => .inr ENNReal.ofReal_ne_top)]
    ac_rfl
  · simp [rootWeight, hv]

private theorem vol_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) {S R : ℝ≥0∞} (hsp : spatial L β n S)
    (hR : (∑' A, prob L β A * row L β A ^ 2) ≤ R) :
    Auxiliary1034.vol (m := n+1) L β 0 0 ≤ S * R / unit L β := by
  have h : Auxiliary1034.vol (m := n+1) L β 0 0 = trace (k := n+1) L β 0 (closed L β) / unit L β := by
    refine Eq.trans ?_ (normalize (k := n+1) hL hb (fun v i => Kpos L β 0 (fun _ => 1) (v i) (v (i+1))))
    simp only [Auxiliary1034.vol, Auxiliary1034.mass, raw_formula, Kpos, volumeMark, degrees, Pi.zero_apply, ite_self,
      pow_zero, ENNReal.ofReal_one, one_mul, mul_one]
  rw [h, diagonal]
  refine ENNReal.div_le_div_right (le_trans ?_ (mul_le_mul_right hR S)) _
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm S, sq, ← mul_assoc S]
  exact mul_le_mul_right (by simpa only [sh_zero] using hsp A A 0 0) _

open TreeWitnesses (openGraph)
private def path (η : Config) (x y z : Pt) := ∃ p : (openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
private abbrev yes (η : Config) (x y z : Pt) : ℝ≥0∞ := if path η x y z then 1 else 0
private abbrev test (b : Bool) (η : Config) (E : Finset Pt) (x y : Pt) :=
  if b then ∑ v ∈ E, ∑ z ∈ E, yes η x v z else ∑ z ∈ E, yes η x y z
private abbrev mult (b : Bool) : ContactMultiplier := fun η E x y =>
  if b then (((∑' v : E, ∑' z : E, yes η x v z).toReal : ℝ) : ℂ)
  else (((∑' z : E, yes η x y z).toReal : ℝ) : ℂ)

private theorem path_meas (x y z : Pt) : Measurable fun η => yes η x y z := by
  apply Measurable.ite _ measurable_const measurable_const
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  rintro ω ⟨p,hp,hz⟩
  have h {a b : Pt} (q : (openGraph ω).Walk a b) :
      ∀ᶠ η in 𝓝 ω, ∃ r : (openGraph η).Walk a b, r.support = q.support := by
    induction q with
    | nil => exact Eventually.of_forall fun _ => ⟨.nil,rfl⟩
    | @cons a b c e q ih =>
      obtain ⟨hne, he⟩ := e
      have keep (e : Bond) : ∀ᶠ η in 𝓝 ω, η e = ω e := by
        have ht : Tendsto (fun η : Config => η e) (𝓝 ω) (𝓝 (ω e)) := (continuous_apply e).continuousAt
        rw [nhds_discrete Bool] at ht; exact ht (show {b : Bool | b = ω e} ∈ pure (ω e) from rfl)
      have he' : ∀ᶠ η in 𝓝 ω, (openGraph η).Adj a b := (keep _).mono fun η hη => ⟨hne, Eq.trans hη he⟩
      filter_upwards [he',ih] with η hη ⟨r,hr⟩
      exact ⟨.cons hη r, by simp [hr]; rfl⟩
  filter_upwards [h p] with η ⟨r,hr⟩
  exact ⟨r, (r.isPath_def).mpr (hr.symm ▸ hp.support_nodup), hr.symm ▸ hz⟩

private theorem yes_shift (η : Config) (x y u z : Pt) :
    yes (shiftConfig z η) (x+z) (y+z) (u+z) = yes η x y u := by
  let e : openGraph η ≃g openGraph (shiftConfig z η) :=
    { toEquiv := Equiv.addRight z
      map_rel_iff' := shiftConfig_adj_iff z η _ _ }
  have h : path (shiftConfig z η) (e x) (e y) (e u) ↔ path η x y u := by
    constructor
    · rintro ⟨p,hp,hu⟩
      have : path η (e.symm (e x)) (e.symm (e y)) (e.symm (e u)) :=
        ⟨p.map e.symm.toHom,hp.map e.symm.injective, by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hu⟩
      simpa using this
    · rintro ⟨p,hp,hu⟩
      exact ⟨p.map e.toHom,hp.map e.injective, by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hu⟩
  unfold yes
  exact if_congr h rfl rfl

private abbrev Cost := Config → Finset Pt → Pt → Pt → ℝ≥0∞
private abbrev obs (U E : Finset Pt) (f : Cost) (x y : Pt) (ω : Config) :=
  if (E : Set Pt) ∈ clustersOff U ω then f (closeAt U ω) E x y else 0
private abbrev kr (L : ℕ) (β : ℝ≥0) (f : Cost) (A C : Finset Pt) :=
  ∑' E : Finset Pt, ∑' l : EdgeLabels, ∑' r : EdgeLabels,
    edgeWeight L A E l * edgeWeight L E C r *
      ∫⁻ ω, obs (A ∪ C) E f l.2 r.1 ω ∂percolationMeasure L β

private theorem meas_obs {f : Cost} (hf : ∀ E x y, Measurable fun ω => f ω E x y) (U E : Finset Pt) (x y : Pt) :
    Measurable (obs U E f x y) :=
  Measurable.ite (Auxiliary45.measurableSet_mem_clustersOff U E) ((hf E x y).comp (measurable_closeAt U)) measurable_const

private theorem meas_test (b : Bool) (E : Finset Pt) (x y : Pt) : Measurable fun ω => test b ω E x y := by
  cases b <;> simp only [test, Bool.false_eq_true, ite_false, ite_true]
  · exact Finset.measurable_sum _ fun z _ => path_meas x y z
  · exact Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun z _ => path_meas x v z

private theorem test_le (b : Bool) (η : Config) (E : Finset Pt) (x y : Pt) : test b η E x y ≤ (E.card : ℝ≥0∞)^2 := by
  have h (y : Pt) : (∑ z ∈ E, yes η x y z) ≤ E.card := by
    simpa using Finset.sum_le_sum (s := E) (f := fun z => yes η x y z) (g := fun _ => (1:ℝ≥0∞))
      (fun z _ => by unfold yes; split <;> simp)
  cases b
  · exact (h y).trans (by exact_mod_cast (show E.card ≤ E.card^2 by nlinarith [Nat.le_mul_self E.card]))
  · simpa [test, sq] using Finset.sum_le_sum (s := E) (fun y _ => h y)

private theorem kr_fin (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (b : Bool) (A C : Finset Pt) :
    kr L β (test b) A C ≠ ⊤ := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := zetaReal L β ^ 2))
    (Kpos_finite hL hb 2 (fun _ => 1) (fun _ => le_rfl) A C).ne) ?_
  unfold Kpos
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun E => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, normalizedVolume,
    mul_div_cancel₀ _ hz.ne', Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only [← ENNReal.tsum_mul_left, J]
  refine tsum_le_tsum fun l => tsum_le_tsum fun r => ?_
  rw [mul_left_comm, ← lintegral_const_mul _ (measurable_offTest ..)]
  refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
  simp only [obs, offTest]
  split <;> simp [test_le]

private theorem kr_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (b : Bool) (A C : Finset Pt) :
    (markedContactKernel L β (mult b) A C).re = (kr L β (test b) A C).toReal := by
  let w (x y : Pt) := ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L C y)
  let U := A ∪ C
  let T (E : Finset Pt) (ω : Config) := ∑ x ∈ E, ∑ y ∈ E, w x y * obs U E (test b) x y ω
  have hm := meas_obs (meas_test b)
  have hT E : Measurable (T E) := Finset.measurable_sum _ fun x _ =>
    Finset.measurable_sum _ fun y _ => (hm _ _ _ _).const_mul _
  have hp : kr L β (test b) A C = ∫⁻ ω, ∑' E, T E ω ∂percolationMeasure L β := by
    rw [lintegral_tsum (fun E => (hT E).aemeasurable)]
    refine tsum_congr fun E => ?_
    rw [sum_labels L A E C (fun x y => ∫⁻ ω, obs U E (test b) x y ω ∂percolationMeasure L β)]
    unfold T
    rw [lintegral_finsetSum _ (fun x _ => Finset.measurable_sum _ fun y _ => (hm _ _ _ _).const_mul _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_finsetSum _ (fun y _ => (hm _ _ _ _).const_mul _)]
    exact Finset.sum_congr rfl fun _ _ => (lintegral_const_mul _ (hm _ _ _ _)).symm
  have hf := kr_fin hL hb b A C
  rw [hp] at hf ⊢
  have hmeas : Measurable (fun ω => ∑' E, T E ω) := Measurable.tsum hT
  rw [← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hf)]
  refine congrArg Complex.re (show markedContactKernel L β (mult b) A C = (↑(∫ ω, (∑' E, T E ω).toReal ∂percolationMeasure L β) : ℂ) from ?_)
  rw [← integral_complex_ofReal, markedContactKernel]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  let q (E : Set Pt) (x y : Pt) := (attachWeight L A x : ℂ) * (attachWeight L C y : ℂ) * mult b (closeAt U ω) E x y
  let F := fun E : Set Pt => ∑' (x : E) (y : E), q E x y
  have hfin (E : Set Pt) (hE : E ∈ clustersOff U ω) : E.Finite := by
    obtain ⟨x, _, rfl⟩ := hE
    exact (hω x).subset fun _ hy => isUpperSet_connection _ _
      (show closeAt U ω ≤ ω by intro e; cases he : ω e <;> simp [closeAt, he]) hy
  change (∑' E : clustersOff U ω, F E) = ((∑' E, T E ω).toReal : ℂ)
  rw [tsum_subtype (clustersOff U ω) F, ← tsum_subtype_eq_of_support_subset (s := {E : Set Pt | E.Finite})
    (f := (clustersOff U ω).indicator F) (fun E h => hfin E (Set.indicator_apply_ne_zero.mp h).1)]
  erw [← Auxiliary45.finsetFiniteEquiv.tsum_eq]
  have ht E x y : w x y * obs U E (test b) x y ω ≠ ⊤ := by
    unfold w obs
    split
    · exact ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top (by finiteness) (test_le ..))
    · simp
  have hx E x := ENNReal.sum_ne_top.mpr (fun y (_ : y ∈ E) => ht E x y)
  rw [ENNReal.tsum_toReal_eq (fun E => ENNReal.sum_ne_top.mpr (fun x _ => hx E x)), Complex.ofReal_tsum]
  refine tsum_congr fun E => ?_
  change (clustersOff U ω).indicator F (E : Set Pt) = _
  by_cases he : (E : Set Pt) ∈ clustersOff U ω
  · rw [Set.indicator_of_mem he]; unfold F; rw [Finset.tsum_subtype' E (fun x => ∑' y : (E : Set Pt), q E x y),
      ENNReal.toReal_sum (fun x _ => hx E x), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.tsum_subtype' E (q E x), ENNReal.toReal_sum (fun y _ => ht E x y), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have heq : mult b (closeAt U ω) E x y = ((test b (closeAt U ω) E x y).toReal : ℂ) := by
      cases b <;> simp only [mult, test, Bool.false_eq_true, ite_true, ite_false]
      · rw [Finset.tsum_subtype' E (yes _ _ _)]
      · rw [Finset.tsum_subtype' E (fun v => ∑' z : (E : Set Pt), yes (closeAt U ω) x v z)]
        simp_rw [Finset.tsum_subtype' E (yes (closeAt U ω) x _)]
    simp only [q, heq, obs, he, ite_true, w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg ..), Complex.ofReal_mul]
  · simp [he, obs]

private abbrev localCount (B E : Finset Pt) (η : Config) (x y : Pt) :=
  ∑ u ∈ E, if u ∈ B then yes η x y u else 0
private abbrev cost (Z P : ℝ≥0∞) (B : Finset Pt) : Cost := fun η E x y =>
  if (B.card : ℝ≥0∞) ≤ P then localCount B E η x y + (∑ v ∈ E, localCount B E η x v) / Z else 0

private theorem cost_meas (Z P : ℝ≥0∞) (B E : Finset Pt) (x y : Pt) : Measurable fun ω => cost Z P B ω E x y := by
  have h y : Measurable fun ω => localCount B E ω x y :=
    Finset.measurable_sum _ fun u _ => Measurable.ite (MeasurableSet.const _) (path_meas _ _ _) measurable_const
  exact Measurable.ite (MeasurableSet.const _) ((h y).add ((Finset.measurable_sum _ fun v _ => h v).div_const _)) measurable_const

private theorem sum_cost (Z P : ℝ≥0∞) (B E : Finset Pt) (η : Config) (x y : Pt) :
    (∑' t : Pt, cost Z P (t +ᵥ B) η E x y) ≤ P * (test false η E x y + test true η E x y / Z) := by
  have h (u : Pt) (a : ℝ≥0∞) : (∑' t : Pt, if u ∈ t +ᵥ B then a else 0) = B.card * a := by
    rw [← (Equiv.subLeft u).tsum_eq]
    have he (t : Pt) : u ∈ Equiv.subLeft u t +ᵥ B ↔ t ∈ B := by
      simp [← image_eq_vadd, Equiv.subLeft]
    simp_rw [he]
    rw [tsum_eq_sum (s := B) (fun t ht => ite_eq_right ht)]
    simp
  unfold cost
  simp only [Finset.card_vadd_finset]
  split
  · simp only [tsum_add, div_eq_mul_inv, ENNReal.tsum_mul_right,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), h, test, Bool.false_eq_true, ite_true, ite_false,
      ← Finset.mul_sum, mul_assoc, ← mul_add]
    gcongr
  · simp

private abbrev middle (L : ℕ) (β : ℝ≥0) (Z P : ℝ≥0∞) (A C B : Shape) :=
  kr L β (cost Z P B.val) A.val C.val / ENNReal.ofReal (den L β A C)

private theorem middle_shift (Z P : ℝ≥0∞) (A C B : Shape) (z : Pt) :
    middle L β Z P (sh A z) (sh C z) (sh B z) = middle L β Z P A C B := by
  simp only [middle, den, sh_val, ← image_eq_vadd, Finset.card_image_of_injective _ (add_left_injective z)]
  congr 1
  unfold kr
  rw [← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun E => ?_
  rw [Auxiliary93.translate_apply]
  let e := (Equiv.addRight z).prodCongr (Equiv.addRight z)
  rw [← e.tsum_eq]
  refine tsum_congr fun l => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun r => ?_
  have hedge (A C : Finset Pt) (l : EdgeLabels) :
      edgeWeight L (A.image (·+z)) (C.image (·+z)) (e l) = edgeWeight L A C l := by simp [edgeWeight, e]
  rw [hedge, hedge, ← Finset.image_union, ← (measurePreserving_shiftConfig L β z).lintegral_comp (meas_obs (cost_meas Z P _) ..)]
  congr 1
  refine lintegral_congr fun ω => ?_
  obtain rfl | ⟨u, hu⟩ := E.eq_empty_or_nonempty
  · simp [obs, cost, localCount]
  unfold obs
  rw [Auxiliary93.mem_shape_event hu, Auxiliary93.mem_shape_event (Finset.mem_image_of_mem (·+z) hu),
    Auxiliary276.clusterOff_shiftConfig, Finset.coe_image, (add_left_injective z).image_injective.eq_iff, Auxiliary276.closeAt_shiftConfig]
  simp only [cost, localCount, Finset.card_image_of_injective _ (add_left_injective z),
    Finset.sum_image (add_left_injective z).injOn, Prod.map_snd, Prod.map_fst, e, Equiv.prodCongr_apply,
    Equiv.coe_addRight, yes_shift, show ∀ a : Pt, (a+z ∈ B.val.image (·+z)) ↔ a ∈ B.val from fun _ => by simp]

private theorem kr_sum (Z P : ℝ≥0∞) (A C B : Finset Pt) :
    (∑' t : Pt, kr L β (cost Z P (t +ᵥ B)) A C) ≤
      P * (kr L β (test false) A C + kr L β (test true) A C / Z) := by
  unfold kr
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← tsum_add, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_le_tsum fun E => ?_
  rw [tsum_comm]
  refine tsum_le_tsum fun l => ?_
  rw [tsum_comm]
  refine tsum_le_tsum fun r => ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum (fun t => (meas_obs (cost_meas Z P _) ..).aemeasurable),
    mul_assoc (_ * _) _ Z⁻¹, ← mul_add, mul_left_comm P]
  apply mul_le_mul_right
  rw [← lintegral_mul_const _ (meas_obs (meas_test _) ..), ← lintegral_add_left (meas_obs (meas_test _) ..)]
  erw [← lintegral_const_mul _ ((meas_obs (meas_test _) ..).add ((meas_obs (meas_test _) ..).mul_const _))]
  refine lintegral_mono fun ω => ?_
  simp only [Pi.add_apply, obs]
  split_ifs
  · exact sum_cost ..
  · simp

private abbrev trans (L : ℕ) (β : ℝ≥0) (b : Bool) (A C : Finset Pt) (z : Pt) :=
  (markedContactKernel L β (mult b) A (z +ᵥ C)).re

end
end Auxiliary1294
end Z6
end
