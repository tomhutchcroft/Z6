module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Proofs.ClusterGraphTruncationBoundsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TruncatePairContactLossVolumeMarks

/-!
# Cluster graph truncation, reduction lemmas

For each possible maximum rate contact, take a spanning tree containing it. Replacing the
remaining contacts by copies of the maximum can only increase the product. Sum over the possible
maxima, then remove leaves to retain a single pair.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975
namespace ClusterGraphTruncationBounds
variable {L : ℕ} {β : ℝ≥0} {γ : ℝ}

private theorem marks (g : ContactGraph) (a : Fin g.n → ℕ) (r : Fin g.n)
    (hd' : (∑ i, a i) ≤ 4)
    {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hz : 0 < z) (hγ : 0 < γ)
    (A : Tuple g.n) (h : ∀ i, x ^ γ ≤ (A i).card / z ∧ (A i).card / z ≤ x ^ (-γ)) :
    (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A r).card ≤
      (A r).card * ENNReal.ofReal (x ^ (-8 * γ) * z ^ (((∑ i, a i : ℕ) : ℤ) - 2)) := by
  let d := ∑ i, a i
  have hu : (∏ i, ((A i).card : ℝ) ^ a i) ≤ (x ^ (-γ) * z) ^ d := by
    unfold d
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hz).mp (h i).2) _
  have hl := (le_div_iff₀ hz).mp (h r).1
  have hr : (0 : ℝ) < (A r).card := lt_of_lt_of_le (by positivity) hl
  have he : (x ^ (-γ) * z) ^ d ≤ (x ^ γ * z) ^ 2 *
      (x ^ (-8 * γ) * z ^ ((d : ℤ) - 2)) := by
    rw [mul_pow, mul_pow, zpow_sub₀ hz.ne', zpow_natCast, zpow_ofNat]
    have he' : (x ^ (-γ)) ^ d ≤ (x ^ γ) ^ 2 * x ^ (-8 * γ) := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx]
      apply Real.rpow_le_rpow_of_exponent_ge hx hx'
      have hd4 : (d : ℝ) ≤ 4 := by exact_mod_cast hd'
      push_cast
      nlinarith
    calc
      _ ≤ (x ^ γ) ^ 2 * x ^ (-8 * γ) * z ^ d := by gcongr
      _ = _ := by field_simp
  have hreal : (∏ i, ((A i).card : ℝ) ^ a i) ≤ (A r).card *
      (x ^ (-8 * γ) * z ^ ((d : ℤ) - 2)) * (A r).card := by
    apply (hu.trans he).trans
    rw [mul_right_comm (↑(A r).card : ℝ), ← sq]
    gcongr
  have hr' : (↑(A r).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  rw [ENNReal.div_le_iff hr' (by finiteness)]
  have hh := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)] at hh
  simp only [ENNReal.ofReal_natCast] at hh
  simp_rw [show ∀ (n k : ℕ), ENNReal.ofReal ((n : ℝ) ^ k) = (n : ℝ≥0∞) ^ k from
    fun n k => by rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]] at hh
  exact hh
private theorem bounded_mass {g : ContactGraph} {r : Fin g.n} {b C : ℝ≥0∞}
    {ok : Tuple g.n → Prop} (h : Bound g L β r b C ok Finset.univ) :
    (∑' A, if ok A then mass g L β r b Finset.univ A else 0) ≤ C := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun D => ?_
  rw [← Finset.sum_filter]
  refine h _ (fun A hA => (Finset.mem_filter.mp hA).2) ?_
  intro A _ B _ hab
  funext i
  exact congrFun hab ⟨i, Finset.mem_univ _⟩
private theorem full_edge_mass (g : ContactGraph) (L : ℕ) (β : ℝ≥0) (r : Fin g.n)
    (A : Tuple g.n) {b : ℝ≥0∞} (hb : b ≠ 0) (hf : b ≠ ⊤) :
    mass g L β r b Finset.univ A * b ^ g.m =
      percolationMeasure L β (occurs Finset.univ A) * (A r).card *
        ∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2) := by
  have he : edges g Finset.univ = Finset.univ := by simp [edges]
  rw [mass, he, mul_assoc, show b ^ g.m = ∏ _ : Fin g.m, b by simp,
    ← Finset.prod_mul_distrib]
  simp only [ENNReal.div_mul_cancel hb hf]

@[expose] def good (L : ℕ) (β : ℝ≥0) (γ : ℝ) (B : Finset X) : Prop :=
  flowLambda L β ^ γ ≤ normalizedVolume L β B ∧
  normalizedVolume L β B ≤ flowLambda L β ^ (-γ) ∧
  max (attachRate L β 1 B) (attachRate L β 2 B) ≤ flowLambda L β ^ (-3 * γ)
@[expose] def allowed (g : ContactGraph) (L : ℕ) (β : ℝ≥0) (γ : ℝ) (r : Fin g.n) (A : Tuple g.n) : Prop :=
  0 ∈ A r ∧ Function.Injective A ∧ (∀ i, good L β γ (A i)) ∧
    ∀ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ))
private theorem split_mass (g : ContactGraph) (a : Fin g.n → ℕ) (r : Fin g.n)
    (hd' : (∑ i, a i) ≤ 4) (hγ : 0 < γ)
    (hl : 0 < flowLambda L β) (hl' : flowLambda L β ≤ 1) (hz : 0 < zetaReal L β)
    {b C : ℝ≥0∞} (hb : b ≠ 0) (hf : b ≠ ⊤)
    (h : Bound g L β r b C (allowed g L β γ r) Finset.univ)
    (bad : Tuple g.n → Prop)
    (hbad : ∀ A, 0 ∈ A r → Function.Injective A → ¬bad A →
      (∀ i, flowLambda L β ^ γ ≤ normalizedVolume L β (A i)) → allowed g L β γ r A) :
    let raw := fun f : Tuple g.n → ℝ≥0∞ => exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ A _ _ => f A)
    let k := cutoffWeight L β g γ
    raw k ≤ raw (fun A => k A * if bad A then 1 else 0) +
      C * b ^ g.m * ENNReal.ofReal (flowLambda L β ^ (-8 * γ) *
        zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)) := by
  intro raw k
  unfold raw
  rw [genuine_formula, genuine_formula]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_left
    (mul_le_mul_left (bounded_mass h) _) _))
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  by_cases ha : Function.Injective A ∧ 0 ∈ A r
  · rw [ite_eq_left ha, ite_eq_left ha]
    by_cases he : bad A
    · rw [ite_eq_left he, mul_one]
      exact le_add_right le_rfl
    by_cases hk : ∀ i, flowLambda L β ^ γ ≤ normalizedVolume L β (A i)
    · have ho := hbad A ha.2 ha.1 he hk
      have hm := marks g a r hd' hl hl' hz hγ A (fun i => by
        simpa [normalizedVolume] using And.intro (ho.2.2.1 i).1 (ho.2.2.1 i).2.1)
      have hk' : k A = 1 := by simp [k, cutoffWeight, hk]
      rw [ite_eq_left ho, full_edge_mass g L β r A hb hf, hk', mul_one]
      refine le_trans ?_ (le_add_left le_rfl)
      rw [div_eq_mul_inv, mul_assoc (∏ e, _), ← div_eq_mul_inv]
      refine le_trans (mul_le_mul_right (mul_le_mul_right hm _) _) ?_
      exact le_of_eq (by ac_rfl)
    · obtain ⟨i, hi⟩ := not_forall.mp hk
      have hk' : k A = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp [hk']
  · simp [ha]
private def shift {v : ℕ} (A : Tuple v) (x : X) : Tuple v :=
  fun i => (A i).image (· + x)

private theorem root_switch {v : ℕ} (F : Tuple v → ℝ≥0∞)
    (hs : ∀ A x, F (shift A x) = F A)
    (hz : ∀ A i, A i = ∅ → F A = 0) (r p : Fin v) :
    (∑' A, if 0 ∈ A r then F A / (A r).card else 0) =
      ∑' A, if 0 ∈ A p then F A / (A p).card else 0 := by
  let f (r p : Fin v) (q : Tuple v × X) :=
    if (0 : X) ∈ q.1 r ∧ q.2 ∈ q.1 p then
      F q.1 / (q.1 r).card / (q.1 p).card else 0
  have h (r p) : (∑' A, if 0 ∈ A r then F A / (A r).card else 0) = ∑' q, f r p q := by
    rw [tsum_prod']
    refine tsum_congr fun A => ?_
    rw [tsum_eq_sum (s := A p) (fun x hx => ite_eq_right (fun he => hx he.2))]
    by_cases ha : 0 ∈ A r
    · simp only [ha, ite_true, true_and]
      rw [Finset.sum_congr rfl (g := fun _ => F A / (A r).card / (A p).card)
        (fun x hx => ite_eq_left hx), Finset.sum_const, nsmul_eq_mul, mul_comm]
      rcases (A p).eq_empty_or_nonempty with hp | hp
      · simp [hz A p hp]
      · exact (ENNReal.div_mul_cancel (by exact_mod_cast (Finset.card_pos.mpr hp).ne')
          (by finiteness)).symm
    · simp [ha]
  let τ := fun q : Tuple v × X => (shift q.1 (-q.2), -q.2)
  have hi : Function.Involutive τ := by
    rintro ⟨A,x⟩
    simp [τ]
    funext i
    simp only [shift, Finset.image_image, Function.comp_def, add_assoc, neg_add_cancel, add_zero,
      Finset.image_id']
  rw [h r p, h p r, ← hi.toPerm.tsum_eq (f p r)]
  refine tsum_congr fun ⟨A,x⟩ => ?_
  change f r p (A,x) = f p r (shift A (-x), -x)
  have hh (i) (y : X) : y + -x ∈ shift A (-x) i ↔ y ∈ A i := by simp [shift]
  have h1 : 0 ∈ shift A (-x) p ↔ x ∈ A p := by simpa using hh p x
  have h2 : -x ∈ shift A (-x) r ↔ 0 ∈ A r := by simpa using hh r 0
  have hc (i) : (shift A (-x) i).card = (A i).card :=
    Finset.card_image_of_injective _ (add_left_injective _)
  simp only [f, h1, h2, hc, hs, and_comm]
  split <;> simp [div_eq_mul_inv, mul_right_comm]
private theorem prob_shift (g : ContactGraph) (L : ℕ) (β : ℝ≥0) (A : Tuple g.n) (x : X) :
    percolationMeasure L β (occurs Finset.univ (shift A x)) =
      percolationMeasure L β (occurs Finset.univ A) := by
  rw [← (measurePreserving_shiftConfig L β x).measure_preimage (occurs_meas _ _).nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, occurs, Set.mem_ofPred_eq, Finset.mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  change (∃ y, cluster (shiftConfig x ω) y = _) ↔ ∃ y, cluster ω y = _
  simp only [shift, Finset.coe_image]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y - x, (add_left_injective x).image_injective ?_⟩
    rw [← cluster_shiftConfig, sub_add_cancel, hy]
  · rintro ⟨y, hy⟩
    exact ⟨y + x, by rw [cluster_shiftConfig, hy]⟩

theorem reroot (g : ContactGraph) (L : ℕ) (β : ℝ≥0) (a : Fin g.n → ℕ) (r p : Fin g.n) (γ : ℝ) :
    exposureG L β g r a (withCutoff L β g a γ fun _ _ _ _ => 1) =
      exposureG L β g p a (withCutoff L β g a γ fun _ _ _ _ => 1) := by
  let F (A : Tuple g.n) := if Function.Injective A then
    percolationMeasure L β (occurs Finset.univ A) *
      ((∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) *
       (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * cutoffWeight L β g γ A) else 0
  have he (r) : exposureG L β g r a (withCutoff L β g a γ fun _ _ _ _ => 1) =
      (∑' A, if 0 ∈ A r then F A / (A r).card else 0).toReal / exposureUnit L β g a := by
    unfold exposureG withCutoff
    simp only [mul_one]
    rw [genuine_formula L β g r a (cutoffWeight L β g γ)]
    congr 2
    refine tsum_congr fun A => ?_
    unfold F
    split_ifs <;> simp_all only [div_eq_mul_inv, mul_assoc, zero_mul] <;> tauto
  rw [he r, he p, root_switch F _ _ r p]
  · intro A x
    have hi : Function.Injective (shift A x) ↔ Function.Injective A :=
      ⟨fun hi _ _ he => hi (congrArg (Finset.image (· + x)) he),
        fun hi => (Finset.image_injective (add_left_injective x)).comp hi⟩
    have hc (i) : (shift A x i).card = (A i).card :=
      Finset.card_image_of_injective _ (add_left_injective _)
    unfold F
    simp only [hi, prob_shift g L β]
    simp only [hc, cutoffWeight, normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
    simp only [shift, Finset.coe_image, Auxiliary45.mergeRate_shift]
  · intro A i hi
    have ho : occurs Finset.univ A = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω h => ?_
      obtain ⟨y, hy⟩ := h i (Finset.mem_univ _)
      have hy' := mem_cluster_self ω y
      rw [hy, hi] at hy'
      exact Finset.notMem_empty _ hy'
    simp [F, ho]

private theorem normalize {g : ContactGraph} {a : Fin g.n → ℕ}
    (hcy : g.cyclic = false) (hl : 0 < flowLambda L β)
    (hz : 0 < zetaReal L β) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    {C : ℝ} (hC : 0 ≤ C) {u v : ℝ≥0∞} (hv : v < ⊤)
    (hu : u ≤ v + ENNReal.ofReal (chiReal L β * C) *
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ)) ^ g.m *
      ENNReal.ofReal (flowLambda L β ^ (-8 * γ) *
        zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2))) :
    u.toReal / exposureUnit L β g a ≤ v.toReal / exposureUnit L β g a +
      C * (flowLambda L β ^ (-8 * γ) * (flowLambda L β ^ (-5 * γ)) ^ g.m) := by
  have hu' : 0 < exposureUnit L β g a := by
    rw [exposureUnit, ite_eq_right (by simp [hcy]), cycleUnitT]
    positivity
  have hh := ENNReal.toReal_mono (by finiteness) hu
  rw [ENNReal.toReal_add hv.ne (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hh
  refine le_trans (div_le_div_of_nonneg_right hh hu'.le) ?_
  rw [add_div]
  apply add_le_add le_rfl
  rw [div_le_iff₀ hu', exposureUnit, ite_eq_right (by simp [hcy]), cycleUnitT, mul_pow]
  exact le_of_eq (by ac_rfl)
private theorem raw_event_lt_top {g : ContactGraph} (r : Fin g.n)
    (a : Fin g.n → ℕ) (γ : ℝ) (bad : Tuple g.n → Prop)
    (h : exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ _ _ _ => 1) < ⊤) :
    exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a
      (fun _ A _ _ => cutoffWeight L β g γ A * if bad A then 1 else 0) < ⊤ := by
  refine lt_of_le_of_lt ?_ h
  refine lintegral_mono fun ω => tsum_le_tsum fun A => ?_
  split_ifs
  · apply ENNReal.div_le_div_right
    refine tsum_le_tsum fun ℓ => tsum_le_tsum fun t => mul_le_mul_right ?_ _
    exact mul_le_one' (Finset.prod_le_one fun _ _ => by split <;> simp) (by split <;> simp)
  · exact le_rfl

@[expose] def exception (g : ContactGraph) (L : ℕ) (β : ℝ≥0) (γ : ℝ) (A : Tuple g.n) : Prop :=
  let lam := flowLambda L β
  (∃ i, lam ^ (-γ) < normalizedVolume L β (A i)) ∨
  (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
  ∃ j, ENNReal.ofReal (flowG L β * chiReal L β * lam ^ (-γ)) <
    mergeRate L (A (g.ends j).1) (A (g.ends j).2)
@[expose] def connectedAt (g : ContactGraph) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b =>
    ∃ k, ((g.ends k).1 = a ∧ (g.ends k).2 = b) ∨ ((g.ends k).1 = b ∧ (g.ends k).2 = a)) i j
@[expose] def core (g : ContactGraph) (L : ℕ) (β : ℝ≥0) (γ C : ℝ) : Prop :=
  ∃ (p : Fin g.n) (S : Finset (Fin g.n)), p ∈ S ∧
    Bound g L β p (ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ)))
      (ENNReal.ofReal (chiReal L β * C)) (allowed g L β γ p) S
/-- Transfer a bound on a retained subgraph to the cutoff exposure, with all
unretained edges paid for by the same cap as the conditional leaf sum. -/
theorem core_transfer (g : ContactGraph) (hcy : g.cyclic = false) (hc : connectedAt g)
    (r : Fin g.n) (a : Fin g.n → ℕ) (hd' : (∑ i, a i) ≤ 4)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hγ : 0 < γ)
    (hl : 0 < flowLambda L β) (hl' : flowLambda L β ≤ 1) (hG : 0 < flowG L β)
    (hleaf : ∀ A, good L β γ A →
      (∑' y, ENNReal.ofReal (attachWeight L A y) *
        percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
          ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
          ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ)))
    (hedge : ∀ A B : Finset X,
      mergeRate L A B ≤ ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) →
      mergeRate L A B ≤ ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ)))
    {R : ℝ} (htail : ∀ p, exposureG L β g p a (withCutoff L β g a γ
      (fun _ A _ _ => if exception g L β γ A then 1 else 0)) ≤ R)
    {C : ℝ} (hC : 0 ≤ C) (hk : core g L β γ C) :
    exposureG L β g r a (withCutoff L β g a γ fun _ _ _ _ => 1) ≤ R +
      C * (flowLambda L β ^ (-8 * γ) * (flowLambda L β ^ (-5 * γ)) ^ g.m) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hz := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hχ := chiReal_pos hβ'
  obtain ⟨p,S,hp,hS⟩ := hk
  let b := ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ))
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hf : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := grow_bound g (t := ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β))
    hb hf (ok := allowed g L β γ p) (L := L) (β := β) (by
      intro A hA
      have ht (i) : flowLambda L β ^ γ * zetaReal L β ≤ (A i).card := by
        apply (le_div_iff₀ hz).mp
        simpa [normalizedVolume] using (hA.2.2.1 i).1
      refine ⟨fun i => Finset.card_pos.mp ?_, hA.2.1, fun e => hedge _ _ (hA.2.2.2 e),
        fun i => ?_, fun i => hleaf _ (hA.2.2.1 i)⟩
      · exact_mod_cast (show (0 : ℝ) < (A i).card from lt_of_lt_of_le (by positivity) (ht i))
      · simpa using ENNReal.ofReal_le_ofReal (ht i)) hc hp hS
  have hbad (A) (ha : (0 : X) ∈ A p) (hi : Function.Injective A)
      (hne : ¬exception g L β γ A)
      (hv : ∀ i, flowLambda L β ^ γ ≤ normalizedVolume L β (A i)) : allowed g L β γ p A := by
    unfold exception at hne
    dsimp only at hne
    push Not at hne
    exact ⟨ha, hi, fun i => ⟨hv i, hne.1 i, hne.2.1 i⟩, hne.2.2⟩
  have hraw := raw_finite hβ g p a hc
    (fun ω A => (∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) Finset.univ
    (fun _ _ ha => ⟨fun i _ => ha.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩)
  have hm := split_mass g a p hd' hγ hl hl' hz hb hf h (exception g L β γ) hbad
  have hn := normalize (a := a) hcy hl hz hG hχ hC
    (raw_event_lt_top p a γ (exception g L β γ) hraw) hm
  rw [reroot g L β a r p γ]
  refine le_trans ?_ (add_le_add (htail p) le_rfl)
  unfold exposureG withCutoff
  simp only [mul_one]
  exact hn

theorem exponent_step {x y D q P γ R : ℝ} {s : ℕ} (hx : 0 < x) (hx' : x ≤ 1)
    (hγ : 0 < γ) (hP : 0 < P) (hD : 0 < D) (hq : q ≤ 2) (hR : 1 ≤ R)
    (hcost : x ^ (-8 * γ) * (x ^ (-5 * γ)) ^ s ≤ x ^ (-(5 * s + 8 : ℝ) * γ))
    (h : y ≤ D * x ^ (P + 2) + R * x ^ (q - (25 * s - 8) * γ) *
      (x ^ (-8 * γ) * (x ^ (-5 * γ)) ^ s)) : y ≤ (D + R) * x ^ (q - 30 * s * γ) := by
  have hc := Real.rpow_pos_of_pos hx (q - (25 * s - 8) * γ)
  refine h.trans ?_
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hD.le)
    ((mul_le_mul_of_nonneg_left hcost (mul_nonneg (zero_le_one.trans hR) hc.le)).trans ?_)
  · exact Real.rpow_le_rpow_of_exponent_ge hx hx' (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
  · rw [mul_assoc, ← Real.rpow_add hx]
    exact le_of_eq (congrArg (fun z : ℝ => R * x ^ z) (by ring))
variable {v s : ℕ}
@[expose] def contact (u w : Fin s → Fin v) : ContactGraph := ⟨v,s,fun j => (u j,w j),fun _ => false,false⟩

theorem spanning (u w : Fin s → Fin v) (hl : ∀ j, u j ≠ w j)
    (hc : connectedAt (contact u w)) (e : Fin s) :
    ∃ f : Fin s → Fin s, connectedAt (contact (u ∘ f) (w ∘ f)) ∧
      (∀ j, f j = j ∨ f j = e) ∧ s + 2 ≤ v + (Finset.univ.filter fun j => f j = e).card := by
  let R (K : Finset (Fin s)) (a b : Fin v) :=
    ∃ k ∈ K, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)
  let V := Finset.univ.filter fun S : Finset (Fin v) =>
    u e ∈ S ∧ ∃ K, e ∈ K ∧ (∀ i ∈ K, u i ∈ S ∧ w i ∈ S) ∧ K.card + 1 = S.card ∧
      ∀ x ∈ S, Relation.ReflTransGen (R K) (u e) x
  have hv : V.Nonempty := by
    refine ⟨{u e, w e}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, {e},
      by simp, by simp, by simp [hl e], ?_⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact .refl
    · exact .single ⟨e, by simp, Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image V Finset.card hv
  obtain ⟨_,hu,K,he,hend,hk,hr⟩ := Finset.mem_filter.mp hS
  have hall (x : Fin v) : x ∈ S := by
    induction hc (u e) x with
    | refl => exact hu
    | @tail a b _ h ha =>
      by_contra hb
      obtain ⟨k,h⟩ := h
      change Fin s at k
      have hh : (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a) := h
      by_cases hm : k ∈ K
      · have hends := hend k hm
        rcases hh with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hb hends.2
        · exact hb hends.1
      have hnew : insert b S ∈ V := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hu,
          insert k K, Finset.mem_insert_of_mem he, ?_, by simp [hb, hm, hk], ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,ha]
          · exact ⟨Finset.mem_insert_of_mem (hend i hi).1, Finset.mem_insert_of_mem (hend i hi).2⟩
        have hx (x) (h : x ∈ S) : Relation.ReflTransGen (R (insert k K)) (u e) x :=
          Relation.ReflTransGen.mono (r := R K)
            (fun _ _ ⟨i,hi,h'⟩ => ⟨i,Finset.mem_insert_of_mem hi,h'⟩) _ _ (hr x h)
        intro x h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact (hx a ha).tail ⟨k, Finset.mem_insert_self _ _,hh⟩
        · exact hx x h
      have := hmax _ hnew
      rw [Finset.card_insert_of_notMem hb] at this
      omega
  let f := fun j => if j ∈ K then j else e
  refine ⟨f, ?_, fun j => by unfold f; split <;> simp, ?_⟩
  · have hs : Std.Symm (R K) := ⟨fun _ _ ⟨i,hi,h⟩ => ⟨i,hi,h.symm⟩⟩
    intro a b
    refine Relation.ReflTransGen.mono ?_ _ _
      (((@Relation.ReflTransGen.stdSymm _ _ hs).symm _ _ (hr a (hall a))).trans (hr b (hall b)))
    rintro x y ⟨i,hi,h⟩
    exact ⟨i, by simpa [contact,f,hi] using h⟩
  · have heq : (Finset.univ.filter fun j => f j = e) = (K.erase e)ᶜ := by
      ext j; simp [f]; grind
    rw [heq, Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem he]
    rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_fin] at hk
    have := Finset.card_pos.mpr (show K.Nonempty from ⟨e,he⟩)
    omega

theorem rewire (u w : Fin s → Fin v) (hs : 0 < s) (a : Fin v → ℕ) (r : Fin v)
    (f : Fin s → Fin s → Fin s) (hf : ∀ e j, f e j = j ∨ f e j = e)
    (hc : ∀ e, connectedAt (contact (u ∘ f e) (w ∘ f e)))
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (γ : ℝ) :
    let full := fun (u w : Fin s → Fin v) => exposureG L β (contact u w) r a
      (withCutoff L β (contact u w) a γ fun _ _ _ _ => 1)
    full u w ≤ ∑ e, full (u ∘ f e) (w ∘ f e) := by
  intro full
  let G e := contact (u ∘ f e) (w ∘ f e)
  let raw (g : ContactGraph) (p : Fin g.n) (d : Fin g.n → ℕ) := exposureSum L β g p
    (fun ω A => (∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) d (fun _ A _ _ => cutoffWeight L β g γ A * 1)
  have hn (e) : raw (G e) r a ≠ ⊤ := by
    have h := raw_finite hβ (G e) r a (hc e)
      (fun ω A => (∀ i, (A i : Set X) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) Finset.univ
      (fun _ _ ha => ⟨fun i _ => ha.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩)
    simpa only [raw, ite_true] using (raw_event_lt_top (g := G e) r a γ (fun _ => True) h).ne
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hu : 0 ≤ exposureUnit L β (contact u w) a := by
    have := chiReal_pos hβ'
    have hz := zero_lt_one.trans_le (one_le_zetaReal hβ')
    simp only [exposureUnit, contact, Bool.false_eq_true, ite_false, cycleUnitT]
    positivity
  change (raw (contact u w) r a).toReal / _ ≤
    ∑ e, (raw (G e) r a).toReal / exposureUnit L β (contact u w) a
  rw [← Finset.sum_div, ← ENNReal.toReal_sum (fun e _ => hn e)]
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun e _ => hn e) ?_) hu
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  simp only [raw, genuine_formula, G, contact]
  rw [tsum_comm]
  refine tsum_le_tsum fun A => ?_
  let Y := fun j => mergeRate L (A (u j)) (A (w j))
  obtain ⟨e,_,he⟩ := Finset.exists_max_image Finset.univ Y ⟨⟨0,hs⟩,Finset.mem_univ _⟩
  refine le_trans ?_ (le_tsum _ e)
  split_ifs
  · apply mul_le_mul_right
    refine ENNReal.div_le_div_right (mul_le_mul_left (mul_le_mul_left ?_ _) _) _
    refine Finset.prod_le_prod fun j _ => ?_
    change Y j ≤ Y (f e j)
    rcases hf e j with h | h
    · rw [h]
    · rw [h]; exact he _ (Finset.mem_univ _)
  · exact le_rfl

@[expose] noncomputable def pairMass (L : ℕ) (β : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Set X // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * ((B : Set X).encard : ℝ≥0∞) * mergeRate L A B *
        (mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)) ^ k) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

theorem parallel_core (g : ContactGraph) (i j : Fin g.n) (hij : i ≠ j) {k : ℕ}
    (hl : 0 < flowLambda L β) (hl' : flowLambda L β ≤ 1) (hz : 0 < zetaReal L β) (hγ : 0 < γ)
    (E : Finset (Fin g.m)) (he : ∀ e ∈ E, g.ends e = (i,j)) (hk : k + 1 ≤ E.card)
    {C : ℝ} (hp : pairMass L β k ≤ ENNReal.ofReal C)
    (hg : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hedge : ∀ A B : Finset X,
      mergeRate L A B ≤ ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) →
      mergeRate L A B ≤ ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ))) :
    core g L β γ C := by
  refine ⟨i,{i,j},by simp,?_⟩
  intro D hd hi
  let f := fun A : Tuple g.n => (A i,A j)
  have hin : Set.InjOn f D := by
    intro A ha B hb' h
    apply hi ha hb'
    funext ⟨x,hx⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hD : ∀ p ∈ D.image f, 0 ∈ p.1 ∧ p.1 ≠ p.2 := by
    intro p h
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(hd A ha).1,(hd A ha).2.1.ne hij⟩
  let d := ENNReal.ofReal (flowG L β * chiReal L β)
  let t := ENNReal.ofReal (flowLambda L β ^ (-5 * γ))
  have hb : d * t ≠ 0 := by unfold d t; positivity
  have hf : d * t ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hbkt := pair_le_bracket L β _ hD (fun A B => mergeRate L A B * (mergeRate L A B / d) ^ k)
  refine le_trans ?_ ((ENNReal.div_le_div_right hbkt d).trans ?_)
  swap
  · unfold pairMass at hp
    rw [ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top] at hp
    rw [ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top]
    rw [show flowG L β * chiReal L β ^ 2 = chiReal L β * (flowG L β * chiReal L β) by ring,
      ENNReal.ofReal_mul hχ.le, ← mul_assoc, mul_comm _ (ENNReal.ofReal (chiReal L β)),
      ← ENNReal.ofReal_mul hχ.le] at hp
    simpa only [d, mul_assoc] using hp
  rw [Finset.sum_image hin, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun A ha => ?_
  obtain ⟨h0,hinj,hgood,hw⟩ := hd A ha
  rw [mass]
  have ho : occurs {i,j} A = {ω | (A i : Set X) ∈ clusters ω ∧ (A j : Set X) ∈ clusters ω} := by
    ext; simp [occurs]
  rw [ho]
  have hr : ((A i).card : ℝ≥0∞) ≤ (A j).card * ENNReal.ofReal (flowLambda L β ^ (-2 * γ)) := by
    have hi' := (hgood i).2.1
    have hj' := (hgood j).1
    simp only [normalizedVolume,Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast] at hi' hj'
    have hx : ((A i).card : ℝ) ≤ (A j).card * flowLambda L β ^ (-2 * γ) := by
      apply ((div_le_iff₀ hz).mp hi').trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_div_iff₀ hz).mp hj') (by positivity))
      rw [mul_right_comm, ← Real.rpow_add hl, show γ + -2 * γ = -γ by ring]
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      ENNReal.ofReal_le_ofReal hx
  have hr' : ((A i).card : ℝ≥0∞) ≤ (A j).card * t := hr.trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith))) _)
  simp only [ENNReal.ofReal_mul (mul_pos hg hχ).le] at hedge hw ⊢
  let W := fun e => mergeRate L (A (g.ends e).1) (A (g.ends e).2) / (d * t)
  have hW (e) : W e ≤ 1 := (ENNReal.div_le_iff hb hf).mpr (by rw [one_mul]; exact hedge _ _ (hw e))
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hk
  have ht : T ⊆ edges g {i,j} := fun e h => by simp [edges, he e (hT h)]
  refine le_trans (mul_le_mul' (mul_le_mul_right hr' _)
    (Finset.prod_le_prod_of_subset_of_le_one (f := W) ht (fun e _ _ => hW e))) ?_
  let y := mergeRate L (A i) (A j)
  have hw' : ∏ e ∈ T, W e = (y / (d * t)) ^ (k + 1) := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun e h => by simp only [W, y, he e (hT h)]
  have ht' : 1 ≤ t := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl' (by linarith : -5 * γ ≤ 0))
  have hy : y / (d * t) ≤ y / d := mul_le_mul_right (ENNReal.inv_le_inv.mpr
    (le_mul_of_one_le_right zero_le ht')) _
  rw [hw', pow_succ]
  refine le_trans (mul_le_mul_right (mul_le_mul_left (pow_le_pow_left₀ zero_le hy k) _) _) ?_
  have heq : t * (y / (d * t)) = y * d⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (by left; positivity) (Or.inl ENNReal.ofReal_ne_top)]
    rw [show t * (y * (d⁻¹ * t⁻¹)) = y * d⁻¹ * (t * t⁻¹) by ac_rfl,
      ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
  unfold f
  apply le_of_eq
  rw [← mul_assoc _ _ t, mul_assoc _ t, mul_comm (_ ^ k), ← mul_assoc t, heq]
  unfold y
  ac_rfl

/-- Deleting a contact on a cycle preserves connectivity, even with parallel contacts. -/
theorem cycle_card {v s : ℕ} (u w : Fin s → Fin v)
    (hl : ∀ i, u i ≠ w i) (hc : ∀ a b, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) a b)
    (h : ∃ j, Relation.ReflTransGen
      (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)) :
    v ≤ s := by
  obtain ⟨j,hj⟩ := h
  let E := (Finset.univ.erase j).image fun k => s(u k, w k)
  let G := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin v)))
  have hr (k) (hk : k ≠ j) : G.Reachable (u k) (w k) :=
    SimpleGraph.Adj.reachable (show G.Adj (u k) (w k) from
      ⟨Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩,rfl⟩,hl k⟩)
  have h0 : G.Reachable (u j) (w j) := by
    generalize w j = b at hj ⊢
    induction hj with
    | refl => exact .rfl
    | tail _ hab ih =>
      obtain ⟨k,hk,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hab
      · exact ih.trans (hr _ hk)
      · exact ih.trans (hr _ hk).symm
  have ha (k) : G.Reachable (u k) (w k) := if hk : k = j then hk.symm ▸ h0 else hr k hk
  have hg : G.Connected := by
    have : Nonempty (Fin v) := ⟨u j⟩
    constructor
    intro a b
    induction hc a b with
    | refl => exact .rfl
    | tail _ hab ih =>
      obtain ⟨k,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hab
      · exact ih.trans (ha k)
      · exact ih.trans (ha k).symm
  have hsub : G.edgeSet ⊆ (E : Set _) := by
    unfold G
    rw [SimpleGraph.edgeSet_fromEdgeSet]; exact Set.sdiff_subset
  have hb := hg.card_vert_le_card_edgeSet_add_one.trans
    (Nat.add_le_add_right (Nat.card_le_card_of_injective _ (Set.inclusion_injective hsub)) 1)
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,Finset.coe_sort_coe, Fintype.card_coe] at hb
  exact hb.trans ((Nat.add_le_add_right Finset.card_image_le 1).trans_eq (by
    rw [Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]))

end ClusterGraphTruncationBounds
end Auxiliary2975
end Z6
