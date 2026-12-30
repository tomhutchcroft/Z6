module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.PathSwitchingCollapseIdentityAux

/-!
# Collapse of a path
Extend the nonnegative switching identity to complex tests using the positive and negative parts
of the two coordinates.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary556
noncomputable section

private abbrev Piece := {p : ℂ → ℝ≥0∞ // Measurable p ∧ ∀ z, p z ≤ ‖z‖ₑ}
private abbrev Values := Piece → ℝ≥0∞

private def mag : Piece := ⟨fun z => ‖z‖ₑ, measurable_id.eNorm, fun _ => le_rfl⟩
private def part (f : ℂ → ℝ) (hm : Measurable f) (hb : ∀ z, |f z| ≤ ‖z‖) : Piece :=
  ⟨fun z => ENNReal.ofReal (f z), hm.ennreal_ofReal, fun z => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb _))⟩

private def rp := part Complex.re Complex.continuous_re.measurable Complex.abs_re_le_norm
private def rn := part (fun z => -z.re) Complex.continuous_re.measurable.neg
  (fun z => by rw [abs_neg]; exact Complex.abs_re_le_norm z)
private def ip := part Complex.im Complex.continuous_im.measurable Complex.abs_im_le_norm
private def imn := part (fun z => -z.im) Complex.continuous_im.measurable.neg
  (fun z => by rw [abs_neg]; exact Complex.abs_im_le_norm z)

private def combine (m : Values) : ℂ :=
  ((m rp).toReal - (m rn).toReal : ℂ) + ((m ip).toReal - (m imn).toReal : ℂ) * Complex.I

private theorem combine_mul (w : ℝ≥0∞) (m : Values) :
    combine (fun p => w * m p) = (w.toReal : ℂ) * combine m := by
  simp only [combine, ENNReal.toReal_mul, Complex.ofReal_mul]
  ring

private structure Parts (m : Values) (z : ℂ) : Prop where
  bound : ∀ p, m p ≤ m mag
  eq : m mag ≠ ⊤ → z = combine m

private theorem atom (z : ℂ) : Parts (fun p => p.val z) z := by
  refine ⟨fun p => p.property.2 z, fun _ => ?_⟩
  have aux (x : ℝ) :
      ((ENNReal.ofReal x).toReal : ℂ) - (ENNReal.ofReal (-x)).toReal = (x : ℂ) := by
    rw [← Complex.ofReal_sub, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    congr 1
    cases le_total x 0 with
    | inl h => rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    | inr h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  simp only [combine, rp, rn, ip, imn, part, aux, Complex.re_add_im]

private theorem Parts.mul {m : Values} {z : ℂ} (h : Parts m z) (w : ℝ≥0∞) :
    Parts (fun p => w * m p) ((w.toReal : ℂ) * z) := by
  refine ⟨fun p => mul_le_mul_right (h.bound p) _, fun ht => ?_⟩
  rw [combine_mul]
  by_cases hw : w = 0
  · simp [hw]
  rw [h.eq (fun he => ht (by rw [he, ENNReal.mul_top hw]))]

private theorem Parts.tsum {ι : Type} {m : ι → Values} {z : ι → ℂ}
    (h : ∀ i, Parts (m i) (z i)) :
    Parts (fun p => ∑' i, m i p) (∑' i, z i) := by
  refine ⟨fun p => tsum_le_tsum fun i => (h i).bound p, fun ht => ?_⟩
  have hm (i : ι) := lt_of_le_of_lt (le_tsum (f := fun i => m i mag) i) (lt_top_iff_ne_top.mpr ht)
  have hp (p : Piece) : HasSum (fun i => ((m i p).toReal : ℂ))
      (((∑' i, m i p).toReal : ℝ) : ℂ) := by
    have ht' : ∑' i, m i p ≠ ⊤ := ne_top_of_le_ne_top ht (tsum_le_tsum fun i => (h i).bound p)
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht')]
    exact Complex.hasSum_ofReal.mpr (ENNReal.hasSum_toReal ht')
  have hz : z = fun i => combine (m i) := funext fun i => (h i).eq (hm i).ne
  rw [hz]
  exact (((hp rp).sub (hp rn)).add (((hp ip).sub (hp imn)).mul_right Complex.I)).tsum_eq

private theorem Parts.sum {ι : Type} (s : Finset ι) {m : ι → Values} {z : ι → ℂ}
    (h : ∀ i, Parts (m i) (z i)) :
    Parts (fun p => ∑ i ∈ s, m i p) (∑ i ∈ s, z i) := by
  simpa only [tsum_fintype, Finset.sum_coe_sort s z,
    show ∀ p, (∑ i : s, m i.val p) = ∑ i ∈ s, m i p from fun p => Finset.sum_coe_sort s (fun i => m i p)] using
    (Parts.tsum (m := fun i : s => m i.val) (z := fun i : s => z i.val) fun i => h i.val)

private theorem Parts.div {m : Values} {z : ℂ} (h : Parts m z) (w : ℝ≥0∞) :
    Parts (fun p => m p / w) (z / w.toReal) := by
  simpa only [div_eq_mul_inv, ENNReal.toReal_inv, Complex.ofReal_inv, mul_comm]
    using h.mul w⁻¹

private theorem integrate (μ : Measure Ω) (m : Ω → Values) (z : Ω → ℂ)
    (h : ∀ ω, Parts (m ω) (z ω)) (hm : ∀ p, Measurable (fun ω => m ω p))
    (hf : (∫⁻ ω, m ω mag ∂μ) < ⊤) :
    Integrable z μ ∧ (∫ ω, z ω ∂μ) = combine (fun p => ∫⁻ ω, m ω p ∂μ) := by
  have ht (p : Piece) : (∫⁻ ω, m ω p ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hf.ne (lintegral_mono fun ω => (h ω).bound p)
  let g (p : Piece) (ω : Ω) : ℂ := (m ω p).toReal
  have hi (p : Piece) : Integrable (g p) μ :=
    (integrable_toReal_of_lintegral_ne_top (hm p).aemeasurable (ht p)).ofReal
  have hg (p : Piece) : (∫ ω, g p ω ∂μ) = ((∫⁻ ω, m ω p ∂μ).toReal : ℂ) := by
    unfold g
    rw [integral_complex_ofReal, integral_toReal (hm p).aemeasurable
      (ae_lt_top' (hm p).aemeasurable (ht p))]
  have he : z =ᵐ[μ] fun ω => g rp ω - g rn ω + (g ip ω - g imn ω) * Complex.I := by
    filter_upwards [ae_lt_top' (hm mag).aemeasurable hf.ne] with ω hw
    exact (h ω).eq hw.ne
  have hr : Integrable (fun ω => g rp ω - g rn ω) μ := (hi rp).sub (hi rn)
  have hi' : Integrable (fun ω => (g ip ω - g imn ω) * Complex.I) μ := ((hi ip).sub (hi imn)).mul_const Complex.I
  refine ⟨(hr.add hi').congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hr hi', integral_mul_const,
    integral_sub (hi rp) (hi rn), integral_sub (hi ip) (hi imn), hg, hg, hg, hg]
  rfl

private def coord (ψ : Test ℂ) (p : Piece) : Test ℝ≥0∞ :=
  fun F b c ω => p.val (ψ F b c ω)

private theorem coord_ext {ψ : Test ℂ} (h : Exterior ψ) (p : Piece) : Exterior (coord ψ p) :=
  ⟨fun F b c => p.property.1.comp (h.1 F b c), fun F b c ω z => by rw [coord,h.2]; rfl⟩

private def lhsC (L n : ℕ) [NeZero n] (ψ : Test ℂ) (ω : Ω) : ℂ :=
  (∑' A : rooted n ω, ((pathWeight L A.val).toReal : ℂ) * pairSum ψ A.val ω) /
    ((cluster ω 0).encard : ℝ≥0∞).toReal

private def rhsC (d : ℕ) (ψ : Test ℂ) (ω : Ω) : ℂ :=
  finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
    ((pivotalDist ω b c).choose d : ℂ) * ψ F b c (closeAt F ω)) (cluster ω 0) /
    ((cluster ω 0).encard : ℝ≥0∞).toReal

private theorem pair_parts {n : ℕ} [NeZero n] (ψ : Test ℂ) (A : Tuple n) (ω : Ω) :
    Parts (fun p => pairSum (coord ψ p) A ω) (pairSum ψ A ω) := by
  unfold pairSum coord
  refine Parts.sum _ fun b => Parts.sum _ fun c => ?_
  exact atom _

private theorem left_parts (L n : ℕ) [NeZero n] (ψ : Test ℂ) (ω : Ω) :
    Parts (fun p => leftFn L n (coord ψ p) (fun _ => 1) ω) (lhsC L n ψ ω) := by
  simp only [leftFn, lhsC, mul_one]
  refine Parts.div ?_ _
  exact Parts.tsum fun A => (pair_parts ψ A.val ω).mul (pathWeight L A.val)

private theorem right_parts (d : ℕ) (ψ : Test ℂ) (ω : Ω) :
    Parts (fun p => rightFn d (coord ψ p) ω) (rhsC d ψ ω) := by
  simp only [rightFn, rhsC, mul_one]
  refine Parts.div ?_ _
  by_cases hf : (cluster ω 0).Finite
  · simp only [finLift,hf,dite_eq_left,coord]
    refine Parts.sum _ fun b => Parts.sum _ fun c => ?_
    simpa only [ENNReal.toReal_natCast, Complex.ofReal_natCast] using
      (atom (ψ hf.toFinset b c (closeAt hf.toFinset ω))).mul
        ((pivotalDist ω b c).choose d : ℝ≥0∞)
  · simp only [finLift,hf]
    exact ⟨fun _ => le_rfl, fun _ => by simp [combine]⟩

private theorem complex_collapse {L : ℕ} {β : ℝ≥0} (hs : Switch L β) (bij : Bijection)
    (ha : 0 ≤ switchingFactor L β) (d : ℕ) {ψ : Test ℂ} (h : Exterior ψ)
    (hr : (∫⁻ ω, rightFn d (coord ψ mag) ω ∂percolationMeasure L β) < ⊤) :
    (∫⁻ ω, leftFn L (d+1) (coord ψ mag) (fun _ => 1) ω ∂percolationMeasure L β) < ⊤ ∧
    Integrable (lhsC L (d+1) ψ) (percolationMeasure L β) ∧
    Integrable (rhsC d ψ) (percolationMeasure L β) ∧
    (∫ ω, lhsC L (d+1) ψ ω ∂percolationMeasure L β) =
      (switchingFactor L β : ℂ) ^ d * ∫ ω, rhsC d ψ ω ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  let X (ω : Ω) (p : Piece) := leftFn L (d+1) (coord ψ p) (fun _ => 1) ω
  let Y (ω : Ω) (p : Piece) := rightFn d (coord ψ p) ω
  let w := ENNReal.ofReal (switchingFactor L β ^ d)
  have he (p : Piece) : (∫⁻ ω, X ω p ∂μ) = w * ∫⁻ ω, Y ω p ∂μ :=
    collapse hs bij d (coord_ext h p)
  have hl : (∫⁻ ω, X ω mag ∂μ) < ⊤ := by
    rw [he]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr
  obtain ⟨hil, el⟩ := integrate μ X _ (left_parts L (d+1) ψ)
    (fun p => left_meas L (coord_ext h p) _) hl
  obtain ⟨hir, er⟩ := integrate μ Y _ (right_parts d ψ)
    (fun p => right_meas d (coord_ext h p)) hr
  refine ⟨hl, hil, hir, ?_⟩
  change (∫ ω, lhsC L (d+1) ψ ω ∂μ) = _ * ∫ ω, rhsC d ψ ω ∂μ
  rw [el, er, funext he, combine_mul, show w.toReal = switchingFactor L β ^ d from
    ENNReal.toReal_ofReal (pow_nonneg ha _), Complex.ofReal_pow]

private theorem from_left {E : Type} [MeasurableSpace E] {ψ : Test E}
    (h : (∀ F b c, Measurable (ψ F b c)) ∧
      ∀ F b c (ω : Ω) x,
        ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c)
          (ω ∘ fun e : Bond =>
            ⟨e.val.map (-x + ·), fun t =>
              e.property ((Sym2.isDiag_map (Equiv.addLeft (-x)).injective).mp t)⟩) = ψ F b c ω) :
    Exterior ψ := by
  refine ⟨h.1, fun F b c ω z => ?_⟩
  refine Eq.trans ?_ (h.2 F b c ω z)
  have hm : F.map (Equiv.addLeft z).toEmbedding = F.image (· + z) := by
    rw [Finset.map_eq_image]
    exact congrArg (fun f : Site → Site => F.image f) (funext fun x => add_comm z x)
  rw [hm, add_comm z b, add_comm z c]
  congr 1
  funext e
  obtain ⟨e,rfl⟩ := (bondTranslate z).surjective e
  rw [shiftConfig_apply_bondTranslate, Function.comp_apply]
  congr 1
  apply Subtype.ext
  change e.val = (e.val.map (· + z)).map (-z + ·)
  rw [Sym2.map_map]
  rw [show ((-z + ·) ∘ (· + z)) = (id : Site → Site) by
    funext x; simp [add_comm x z], Sym2.map_id]
  rfl

end
end Auxiliary556

/-- The finite-set part of switching supplies the change of measure at each selected bond set. The
pivotal subset bijection counts the resulting paths, including their ordered contacts. -/
theorem path_switching_collapse_identity_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (h_path_contact_pivotal_subset_bijection :
      ∀ (η : Bond → Bool) (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ)
        (_hF : cluster η b = (F : Set (Fin 6 → ℤ))) (_hc : c ∈ F) (d : ℕ),
    let Site := Fin 6 → ℤ
    let split (E : Finset Bond) (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond) :=
      let σ := fun e => if e ∈ E then false else η e
      pathUnion A = F ∧ Function.Injective A ∧
      (∀ j, (A j : Set Site) ∈ clusters σ) ∧ b ∈ A 0 ∧ c ∈ A (Fin.last d) ∧
      E = Finset.univ.image edge ∧ Function.Injective edge ∧
      ∀ j : Fin d, η (edge j) = true ∧
        ∃ x ∈ A j.castSucc, ∃ y ∈ A j.succ, (edge j).val = s(x, y)
    (∀ (E : Finset Bond) (A : Fin (d + 1) → Finset Site) (edge : Fin d → Bond), split E A edge →
      E.card = d ∧ (E : Set Bond) ⊆ pivotalBonds η b c) ∧
    ∀ E : Finset Bond, E.card = d → (E : Set Bond) ⊆ pivotalBonds η b c →
      ∃! p : (Fin (d + 1) → Finset Site) × (Fin d → Bond), split E p.1 p.2)
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let shift (x : Site) (e : Bond) : Bond :=
      ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
    let exteriorTest {E : Type} [MeasurableSpace E]
        (ψ : Finset Site → Site → Site → (Bond → Bool) → E) :=
      (∀ F b c, Measurable (ψ F b c)) ∧
      (∀ F b c (ω : Bond → Bool) x,
        ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) (ω ∘ shift (-x)) = ψ F b c ω)
    let left (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
        (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
      rootBracket L β (fun ω K =>
        ∑' A : {A : Fin n → Finset Site //
            (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
          let F := pathUnion A.val
          pathWeight L A.val * mark A.val *
            ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω))
    let right (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
        (mark : Finset Site → ℝ≥0∞) :=
      rootBracket L β (fun ω K =>
        finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
          ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * mark F * ψ F b c (closeAt F ω)) K)
    let switch := switchingFactor L β
    (∀ ψ, exteriorTest ψ →
      left ψ (fun _ => 1) = ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun _ => 1) ∧
      ∀ i : Fin n, left ψ (fun A => (A i).card) ≤
        ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun F => F.card)) ∧
    ∀ ψ : Finset Site → Site → Site → (Bond → Bool) → ℂ, exteriorTest ψ →
      let absTest := fun F b c ω => ‖ψ F b c ω‖ₑ
      right absTest (fun _ => 1) < ⊤ →
      let lhs := fun (ω : Bond → Bool) (K : Set Site) =>
        ∑' A : {A : Fin n → Finset Site //
            (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
          let F := pathUnion A.val
          (pathWeight L A.val).toReal *
            ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω)
      let rhs := fun (ω : Bond → Bool) (K : Set Site) =>
        finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
          ((pivotalDist ω b c).choose (n - 1) : ℂ) * ψ F b c (closeAt F ω)) K
      left absTest (fun _ => 1) < ⊤ ∧
      Integrable (fun ω => lhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      Integrable (fun ω => rhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs := by
  have hs : Auxiliary556.Switch L β := fun R hR G hG =>
    ((h_switching_lemma L hL β hβ₀ hβ).1 R hR G hG).2
  have bij : Auxiliary556.Bijection := h_path_contact_pivotal_subset_bijection
  have ha : 0 ≤ switchingFactor L β := div_nonneg (entryJ_pos hL).le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg β.coe_nonneg (entryJ_pos hL).le)))
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    intro Site shift exteriorTest left right switch
    constructor
    · intro ψ hψ
      have hm := Auxiliary556.from_left (ψ := ψ) hψ
      exact ⟨Auxiliary556.collapse hs bij d hm, Auxiliary556.marked hs bij d hm⟩
    · intro ψ hψ absTest hr
      exact Auxiliary556.complex_collapse hs bij ha d (Auxiliary556.from_left (ψ := ψ) hψ) hr

end Z6
