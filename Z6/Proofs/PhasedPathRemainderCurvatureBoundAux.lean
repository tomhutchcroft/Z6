module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import all Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux2

/-! # Weighted labelled paths and projection of the remainder -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6
namespace Auxiliary659
open Auxiliary580
noncomputable section

variable {L n : ℕ} [NeZero n] {β : ℝ≥0}

private abbrev Weight (n : ℕ) := T n → Site → Site → ℝ≥0
private abbrev FieldAt (n : ℕ) := (A : T n) → Out (pathUnion A) → Out (pathUnion A) → ℂ

private def label (L : ℕ) {U : Shape} (b c : Site) (f : Out U → Out U → ℂ) :=
  ∑' u : Out U, ∑' v : Out U, (interaction L (u.val - b) : ℂ) *
    (interaction L (v.val - c) : ℂ) * f u v

private def total (L : ℕ) (q : Weight n) (f : FieldAt n) (A : T n) :=
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), (q A b c : ℂ) * label L b c (f A)

private def path (L : ℕ) (β : ℝ≥0) (w : Config → Weight n) (f : FieldAt n) :=
  rootBracketComplex L β fun ω => finLift fun F =>
    ∑' A : {A : T n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω F},
      ((pathWeight L A.val).toReal : ℂ) * total L (w ω) f A.val

private def Grows (f : FieldAt n) := ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Shape) (A : T n),
  (∀ j, A j ⊆ Q) → 1 ≤ (Q.card : ℝ) → ∀ u v, ‖f A u v‖ ≤ C * (Q.card : ℝ)

private theorem label_eq (L : ℕ) {U : Shape} (b c : Site) (f : Out U → Out U → ℂ) :
    label L b c f = pair L {b} {c} f := by
  simpa only [label, Finset.sum_singleton] using pair_labels L {b} {c} f

private theorem label_bound (hL : 1 ≤ L) {U : Shape} {f : Out U → Out U → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ u v, ‖f u v‖ ≤ M) (b c : Site) :
    ‖label L b c f‖ ≤ M := by
  rw [label_eq, ← ENNReal.ofReal_le_ofReal_iff hM, ofReal_norm]
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using
    pair_bound hL {b} {c} (f := f) (M := ENNReal.ofReal M)
      (fun u v => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf u v))

private theorem total_bound (hL : 1 ≤ L) {f : FieldAt n} (hf : Grows f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Weight n, (∀ A b c, q A b c ≤ 1) →
      Auxiliary878.Poly C 3 (total L q f) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun q hq Q A ha => ?_⟩
  by_cases he : Q = ∅
  · have h0 : A 0 = ∅ := Finset.Subset.antisymm (he ▸ ha 0) (Finset.empty_subset _)
    simp [total,h0,he]
  have h1 : 1 ≤ (Q.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ A 0, ∑ _c ∈ A (Fin.rev 0), C * (Q.card : ℝ) := by
      refine Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hq A b c) |>.trans
        (label_bound hL (by positivity) (hf Q A ha h1) b c)
    _ ≤ (Q.card : ℝ) * (Q.card * (C * Q.card)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr <;> apply ha
    _ = _ := by ring

private def event (A : T n) := {ω : Config | Auxiliary877.pathOccurs ω A}

private def Represents (L : ℕ) (β : ℝ≥0) (w : Config → Weight n) (q : Weight n) :=
  ∀ A b c, (∫ ω in event A, (w ω A b c : ℂ) ∂μ L β) =
    ((μ L β).real (event A) : ℂ) * (q A b c : ℂ)

private theorem rep_const (L : ℕ) (β : ℝ≥0) (q : Weight n) :
    Represents L β (fun _ => q) q := fun _ _ _ => by
  rw [setIntegral_const, Complex.real_smul]

private theorem weight_int {ν : Measure Config} [IsFiniteMeasure ν] {g : Config → ℝ≥0}
    (hg : ∀ ω, g ω ≤ 1) (hm : Measurable g) : Integrable (fun ω => (g ω : ℝ)) ν := by
  refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast hg ω

private theorem average (L : ℕ) (β : ℝ≥0) {w : Config → Weight n}
    (hw : ∀ ω A b c, w ω A b c ≤ 1) (hm : ∀ A b c, Measurable fun ω => w ω A b c) :
    ∃ q : Weight n, (∀ A b c, q A b c ≤ 1) ∧ Represents L β w q := by
  let p (A : T n) := (μ L β).real (event A)
  let m (A : T n) (b c : Site) := ∫ ω in event A, (w ω A b c : ℝ) ∂μ L β
  have hn A b c : 0 ≤ m A b c := integral_nonneg fun _ => NNReal.coe_nonneg _
  have hb A b c : m A b c ≤ p A := by
    have hi := weight_int (ν := (μ L β).restrict (event A)) (g := fun ω => w ω A b c)
      (fun ω => hw ω A b c) (hm A b c)
    refine (integral_mono hi (integrable_const 1) (fun ω => by exact_mod_cast hw ω A b c)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hp A : 0 ≤ p A := measureReal_nonneg
  refine ⟨fun A b c => ⟨m A b c / p A, div_nonneg (hn A b c) (hp A)⟩, fun A b c => ?_,
    fun A b c => ?_⟩
  · exact NNReal.coe_le_coe.mp (div_le_one_of_le₀ (hb A b c) (hp A))
  · rw [integral_complex_ofReal, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    change m A b c = p A * (m A b c / p A)
    rcases (hp A).eq_or_lt with h|h
    · rw [← h, zero_mul]; exact le_antisymm ((hb A b c).trans_eq h.symm) (hn A b c)
    · field_simp

private theorem sum_entry {w : Config → Weight n} {q : Weight n} (hr : Represents L β w q)
    (hw : ∀ ω A b c, w ω A b c ≤ 1) (hm : ∀ A b c, Measurable fun ω => w ω A b c)
    (f : FieldAt n) (A : T n) :
    (∫ ω, Auxiliary878.summand L (fun ω => total L (w ω) f) A ω ∂μ L β) =
    ((μ L β).real (event A) : ℂ) * Auxiliary878.entry L (total L q f) A := by
  have hi b c : Integrable (fun ω => (w ω A b c : ℂ) * label L b c (f A))
      ((μ L β).restrict (event A)) :=
    (weight_int (g := fun ω => w ω A b c) (fun ω => hw ω A b c) (hm A b c)).ofReal.mul_const _
  have he : (∫ ω in event A, total L (w ω) f A ∂μ L β) =
      ((μ L β).real (event A) : ℂ) * total L q f A := by
    unfold total
    rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun c _ => hi b c)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ (fun c _ => hi b c), Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [integral_mul_const, hr A b c, mul_assoc]
  have hid : Auxiliary878.summand L (fun ω => total L (w ω) f) A =
      (event A).indicator (fun ω => Auxiliary878.entry L (total L (w ω) f) A) := by
    funext ω
    by_cases h : Auxiliary877.pathOccurs ω A <;> simp [Auxiliary878.summand, event, h]
  rw [hid, integral_indicator (show MeasurableSet (event A) from Auxiliary878.measurable_occ A)]
  simp only [Auxiliary878.entry, Complex.real_smul, integral_div, integral_const_mul, he]
  ring

private theorem series (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {w : Config → Weight n} {q : Weight n} (hr : Represents L β w q)
    (hw : ∀ ω A b c, w ω A b c ≤ 1) (hm : ∀ A b c, Measurable fun ω => w ω A b c)
    {f : FieldAt n} (hf : Grows f) :
    HasSum (fun A => ((μ L β).real (event A) : ℂ) * Auxiliary878.entry L (total L q f) A)
      (path L β w f) := by
  obtain ⟨C,hC,hp⟩ := total_bound hL hf
  have hs := Auxiliary878.sum_integral hL hb (fun ω => total L (w ω) f)
    (fun A => by
      unfold total
      refine Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ => ?_
      have := hm A b c
      fun_prop) hC 3 (fun ω => hp _ (hw ω))
  have he : path L β w f =
      ∫ ω, Auxiliary878.row L (total L (w ω) f) ω ∂μ L β := by
    simp only [Auxiliary878.row_eq, path, rootBracketComplex, F16.pathSum, Complex.real_smul]
  rw [he]
  exact hs.congr_fun (fun A => (sum_entry hr hw hm f A).symm)

private def combine (a : ℂ) (x y d c g : FieldAt n) : FieldAt n := fun A u v =>
  x A u v + y A u v - a * d A u v - c A u v - g A u v

omit [NeZero n] in
private theorem grows_combine (a : ℂ) {x y d c g : FieldAt n}
    (hx : Grows x) (hy : Grows y) (hd : Grows d) (hc : Grows c) (hg : Grows g) :
    Grows (combine a x y d c g) := by
  obtain ⟨X,hX,hx⟩ := hx
  obtain ⟨Y,hY,hy⟩ := hy
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨C,hC,hc⟩ := hc
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨X + Y + ‖a‖ * D + C + G, by positivity, fun Q A h h1 u v => ?_⟩
  unfold combine
  simp only [add_mul, mul_assoc]
  refine (norm_sub_le ..).trans (add_le_add ?_ (hg Q A h h1 u v))
  refine (norm_sub_le ..).trans (add_le_add ?_ (hc Q A h h1 u v))
  refine (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (hx Q A h h1 u v) (hy Q A h h1 u v))) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hd Q A h h1 u v) (norm_nonneg _)

private theorem total_combine (L : ℕ) (q : Weight n) (a : ℂ) (x y d c g : FieldAt n) (A : T n) :
    total L q (combine a x y d c g) A =
    total L q x A + total L q y A - a * total L q d A - total L q c A - total L q g A := by
  simp only [total, label_eq, pair_fin, combine, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem combine_identity (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {w : Config → Weight n} {q : Weight n} (hr : Represents L β w q) (hq : ∀ A b c, q A b c ≤ 1)
    (hw : ∀ ω A b c, w ω A b c ≤ 1) (hm : ∀ A b c, Measurable fun ω => w ω A b c)
    (a : ℂ) {x y d c g : FieldAt n}
    (hx : Grows x) (hy : Grows y) (hd : Grows d) (hc : Grows c) (hg : Grows g) :
    path L β w x + path L β w y - a * path L β w d - path L β w c - path L β w g =
    br L β (total L q (combine a x y d c g)) := by
  have hs {f : FieldAt n} (hf : Grows f) := series hL hb hr hw hm hf
  have ht := ((((hs hx).add (hs hy)).sub ((hs hd).mul_left a)).sub (hs hc)).sub (hs hg)
  have hfull := series hL hb (rep_const L β q) (fun _ => hq) (fun _ _ _ => measurable_const)
    (grows_combine a hx hy hd hc hg)
  have he : br L β (total L q (combine a x y d c g)) =
      path L β (fun _ => q) (combine a x y d c g) := by
    simp only [br, rootBracketComplex, F16.pathSum, path, Complex.real_smul]
  rw [he]
  refine HasSum.unique ht (hfull.congr_fun fun A => ?_)
  simp only [Auxiliary878.entry, Complex.real_smul, total_combine]
  ring

private def rate (L : ℕ) (A : T n) :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (mergeRate L (A i) (A j)).toReal

private def center (L : ℕ) (β : ℝ≥0) (k : Space) :=
  ((2 * flowG L β * chiReal L β : ℝ) : ℂ) * markRayleigh L β (θ k)

private def domain (L : ℕ) (β : ℝ≥0) (k : Space) (U : Shape) (u v : Site) :=
  ∫ ω, ∑' Y : clustersOff U ω, ((mergeRate L U Y.val).toReal : ℂ) *
    finLift (fun B => vol L β (U ∪ B) u v k - vol L β U u v k) Y.val ∂μ L β

private def first (L : ℕ) (β : ℝ≥0) (k : Space) (A : T n) (u v : Out (pathUnion A)) :=
  (gx L β : ℂ) * (∫ ω, rh L β k u v ω + rh L β (-k) v u ω ∂μ L β) +
    domain L β k (pathUnion A) u v - (rate L A : ℂ) * vol L β (pathUnion A) u v k

private def loss (L : ℕ) (β : ℝ≥0) (k : Space) (U : Shape) (u v : Site) :=
  ∫ ω, ∑' Y : clustersOff U ω, ((mergeRate L U Y.val).toReal : ℂ) * finLift (fun B =>
    ∑' z, ∑' y, F16.latticePhase k (y - z) *
      ((vertexDeficit L β U u z v y - vertexDeficit L β (U ∪ B) u z v y : ℝ) : ℂ)) Y.val ∂μ L β

private theorem loss_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Space)
    (U : Shape) (u v : Site) : loss L β k U u v = -domain L β k U u v := by
  unfold loss domain
  simp_rw [vol_sub hb]
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [← tsum_neg]
  refine tsum_congr fun Y => ?_
  by_cases h : Y.val.Finite
  · simp only [finLift, dite_eq_left h, ← mul_neg, neg_sub]
  · simp [finLift,h]

omit [NeZero n] in
private theorem first_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Space) :
    first (n := n) L β k = combine (center L β k)
      (fun _ u v => att L β k u v) (fun _ u v => att L β (-k) v u)
      (fun A u v => vol L β (pathUnion A) u v k)
      (fun A u v => vol L β (pathUnion A) u v k * (rate L A : ℂ))
      (fun A u v => loss L β k (pathUnion A) u v) := by
  funext A u v
  have hx := directed hL hb (Auxiliary565.row_eq hL hb) k u v
  have hy := directed hL hb (Auxiliary565.row_eq hL hb) (-k) v u
  rw [first, ← integral_const_mul]
  simp_rw [mul_add (gx L β : ℂ)]
  rw [integral_add hx.1 hy.1, hx.2, hy.2, ray_even hb, vol_swap hb]
  simp only [combine, center, loss_eq hb, gx, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

omit [NeZero n] in
private theorem grows_uniform {f : FieldAt n} {M : ℝ≥0∞} (hf : M ≠ ⊤)
    (hb : ∀ A u v, ‖f A u v‖ₑ ≤ M) : Grows f := by
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun _ A _ h1 u v => ?_⟩
  rw [← toReal_eNorm]
  exact (ENNReal.toReal_mono hf (hb A u v)).trans
    (le_mul_of_one_le_right ENNReal.toReal_nonneg h1)

private theorem vol_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (U : Shape) (u v : Site) :
    ‖vol L β U u v k‖ ≤ (susceptibility L β * susceptibility L β).toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (susceptibility_lt_top hb).ne
    (susceptibility_lt_top hb).ne) (vol_norm hb U u v k)

omit [NeZero n] in
private theorem grows_chord (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) :
    Grows (fun (A : T n) u v => vol L β (pathUnion A) u v k * (rate L A : ℂ)) := by
  let M := (susceptibility L β * susceptibility L β).toReal
  refine ⟨M * n ^ 2, by unfold M; positivity, fun Q A ha _ u v => ?_⟩
  have hn : 0 ≤ rate L A := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn, mul_assoc]
  exact mul_le_mul (vol_le hb k _ _ _) (Auxiliary877.chord_rate_le hL ha) hn ENNReal.toReal_nonneg

omit [NeZero n] in
private theorem grows_loss (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Space) :
    Grows (fun (A : T n) u v => loss L β k (pathUnion A) u v) := by
  let M := (susceptibility L β * susceptibility L β).toReal
  have hn : 0 ≤ 2 * M := by unfold M; positivity
  refine ⟨2 * M, hn, fun Q A ha _ u v => ?_⟩
  have hu : pathUnion A ⊆ Q := Finset.biUnion_subset.mpr fun i _ => ha i
  have hg (B : Shape) : ‖vol L β (pathUnion A ∪ B) u v k - vol L β (pathUnion A) u v k‖ ≤
      2 * M := by
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (vol_le hb k _ _ _) (vol_le hb k _ _ _))
  have hi := norm_integral_le_of_norm_le_const (μ := μ L β)
    (.of_forall fun ω => Auxiliary877.sum_off_norm_le hL (pathUnion A) ω _ hn hg)
  rw [probReal_univ, mul_one] at hi
  dsimp only
  rw [loss_eq hb, norm_neg, mul_comm (2 * M)]
  exact hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hu) hn)

private def err (L : ℕ) (β : ℝ≥0) (w : Config → Weight n) (k : Space) :=
  path L β w (fun _ u v => att L β k u v) +
  path L β w (fun A u v => ∫ ω, labelledRootAttachment L β (pathUnion A) ω v u
    (fun z => F16.latticePhase k (-z)) ∂μ L β) -
  center L β k * path L β w (fun A u v => vol L β (pathUnion A) u v k) -
  path L β w (fun A u v => vol L β (pathUnion A) u v k *
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((mergeRate L (A i) (A j)).toReal : ℂ))) -
  path L β w (fun A u v => loss L β k (pathUnion A) u v)

private theorem err_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {w : Config → Weight n} {q : Weight n} (hr : Represents L β w q) (hq : ∀ A b c, q A b c ≤ 1)
    (hw : ∀ ω A b c, w ω A b c ≤ 1) (hm : ∀ A b c, Measurable fun ω => w ω A b c)
    (k : Space) :
    err L β w k = br L β (total L q (first L β k)) := by
  have ht := (susceptibility_lt_top hb).ne
  have ht2 := ENNReal.mul_ne_top ht ht
  have ht3 := ENNReal.mul_ne_top ht ht2
  rw [first_eq hL hb]
  have h := combine_identity hL hb hr hq hw hm (center L β k)
    (x := fun _ u v => att L β k u v) (y := fun _ u v => att L β (-k) v u)
    (d := fun A u v => vol L β (pathUnion A) u v k)
    (grows_uniform ht3 fun _ u v => (att_data hL hb k u v).2.1)
    (grows_uniform ht3 fun _ u v => (att_data hL hb (-k) v u).2.1)
    (grows_uniform ht2 fun _ _ _ => vol_norm hb _ _ _ k)
    (grows_chord hL hb k) (grows_loss hL hb k)
  simpa only [err, att, phase_neg, rate, Complex.ofReal_sum] using h

private abbrev Triple := ℂ × ℂ × ℂ

private theorem project_label (L : ℕ) {U : Shape} (b c : Site) (z : ℝ≥0)
    (F : Out U → Out U → Triple) :
    (∑' u : Out U, ∑' v : Out U,
      (interaction L (u.val - b) * interaction L (v.val - c) * (z : ℝ)) • F u v).1 =
      (z : ℂ) * label L b c (fun u v => (F u v).1) := by
  have hz (a : Site) (u : Out U) (hu : u ∉ cand L {a} U) :
      interaction L (u.val - a) = 0 := by
    simpa only [attachWeight, Finset.sum_singleton] using az hu
  rw [label_eq, pair_fin, tsum_eq_sum (s := cand L {b} U) (fun u hu => by simp [hz b u hu]),
    Prod.fst_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tsum_eq_sum (s := cand L {c} U) (fun v hv => by simp [hz c v hv]), Prod.fst_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Prod.smul_fst, Complex.real_smul, attachWeight, Finset.sum_singleton, Complex.ofReal_mul]
  ring

private theorem project_kernel (L : ℕ) (A : T n)
    (F : Out (pathUnion A) → Out (pathUnion A) → Triple)
    (z : Site → Site → ℝ≥0) (q : Weight n) (f : FieldAt n)
    (hz : ∀ b c, z b c = q A b c) (hf : ∀ u v, (F u v).1 = f A u v) :
    (∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ∑' u : Out (pathUnion A), ∑' v : Out (pathUnion A),
      (interaction L (u.val - b) * interaction L (v.val - c) * (z b c : ℝ)) • F u v).1 =
        total L q f A := by
  simp only [Prod.fst_sum, project_label, hz, hf, total]

private abbrev tuples (n : ℕ) [NeZero n] (ω : Config) :=
  {A : T n // (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)}

private def samples (L : ℕ) (F : Config → T n → Triple) (ω : Config) (A : tuples n ω) :=
  (pathWeight L A.val).toReal • F ω A.val

private def obs (L : ℕ) (F : Config → T n → Triple) (ω : Config) :=
  (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ • ∑' A, samples L F ω A

private theorem project_integral (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Config → T n → Triple) (g : T n → ℂ)
    (hs : ∀ᵐ ω ∂μ L β, Summable (samples L F ω)) (hi : Integrable (obs L F) (μ L β))
    (he : ∀ ω A, (F ω A).1 = g A) :
    (∫ ω, obs L F ω ∂μ L β).1 = br L β g := by
  let π := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  refine (π.integral_comp_comm hi).symm.trans (integral_congr_ae ?_)
  filter_upwards [hs, Auxiliary45.ae_all_clusters_finite hb] with ω hω hf
  have hp := (π.hasSum hω.hasSum).tsum_eq
  change (∑' A, (samples L F ω A).1) = (∑' A, samples L F ω A).1 at hp
  change (obs L F ω).1 = F16.pathSum L n g ω (cluster ω 0) / _
  rw [obs, Prod.smul_fst, ← hp, F16.pathSum, finLift, dite_eq_left (hf 0)]
  rw [(hf 0).coe_toFinset]
  simp only [samples, Prod.smul_fst, he, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

private theorem rate_one (hn : n = 1) (L : ℕ) (A : T n) : rate L A = 0 := by
  subst n
  simp [rate, Finset.univ_unique, Finset.filter_singleton]

private theorem constant_tuple (hn : n = 1) (A : T n) :
    (fun _ : Fin n => pathUnion A) = A := by
  subst n
  funext i
  rw [Subsingleton.elim i 0]
  simp only [pathUnion, Finset.univ_unique, Fin.default_eq_zero, Finset.singleton_biUnion]

private theorem from_estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {w : Config → Weight n} {q : Weight n} (hr : Represents L β w q) (hq : ∀ A b c, q A b c ≤ 1)
    (hw : ∀ ω A b c, w ω A b c ≤ 1) (hm : ∀ A b c, Measurable fun ω => w ω A b c)
    (k : Space) {unit ζ bound : ℝ} (hu : 0 < unit) (hz : 0 < ζ) (F : Config → T n → Triple)
    (h : (∀ᵐ ω ∂μ L β, Summable (samples L F ω)) ∧ Integrable (obs L F) (μ L β) ∧
      let e := ∫ ω, obs L F ω ∂μ L β
      ‖e.1‖ / unit + ‖e.2.1‖ / (unit * ζ) + ‖e.2.2‖ / (unit * ζ) ≤ bound)
    (he : ∀ ω A, (F ω A).1 = total L q (first L β k) A) :
    ‖err L β w k‖ / unit ≤ bound := by
  rw [err_eq hL hb hr hq hw hm k, ← project_integral hb F _ h.1 h.2.1 he]
  exact le_trans ((le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (mul_pos hu hz).le)).trans
    (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (mul_pos hu hz).le))) h.2.2

-- The derivative input puts the fixed weight inside the two sums over exterior sites.
private def inside (L : ℕ) (β : ℝ≥0) (w : Config → Weight n) (f : FieldAt n) :=
  rootBracketComplex L β fun ω => finLift fun F =>
    ∑' A : {A : T n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω F},
      ((pathWeight L A.val).toReal : ℂ) *
      ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
        ∑' u : Out (pathUnion A.val), ∑' v : Out (pathUnion A.val),
          (w ω A.val b c : ℂ) * (interaction L (u.val - b) : ℂ) *
          (interaction L (v.val - c) : ℂ) * f A.val u v

private theorem inside_eq (L : ℕ) (β : ℝ≥0) (w : Config → Weight n) :
    inside L β w = path L β w := by
  funext f
  simp only [inside, path, total, label, mul_assoc, tsum_mul_left]

end
end Auxiliary659
end Z6
