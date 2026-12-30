module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Thinning a connection

The derivative of the moving pivotal weight cancels the contribution of separating bonds. The
remaining differences are bounded by ordered two-bond cuts.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary687

noncomputable section
open Classical

abbrev Ω := Bond → Bool

def score (x : Site) (q : ℝ) (ω : Ω) : ℝ :=
  if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0

def cuts (x : Site) (ω : Ω) : Set (Bond × Bond) :=
  {p | p.1 ≠ p.2 ∧ ω p.1 = true ∧ ω p.2 = true ∧
    x ∈ cluster ω 0 ∧ x ∈ cluster (Function.update ω p.1 false) 0 ∧
    x ∈ cluster (Function.update ω p.2 false) 0 ∧
    x ∉ cluster (Function.update (Function.update ω p.1 false) p.2 false) 0}

def delta (x : Site) (q : ℝ) (ω : Ω) (e : Bond) : ℝ :=
  if ω e = true then score x q ω - score x q (Function.update ω e false) else 0

theorem pow_gap {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n k : ℕ) :
    0 ≤ q^n - q^(k+n) ∧ q^n - q^(k+n) ≤ (1-q)*k := by
  rw [pow_add, ← one_sub_mul]
  have h := sub_nonneg.mpr (pow_le_one₀ (n := k) hq hq')
  refine ⟨mul_nonneg h (pow_nonneg hq _),
    (mul_le_of_le_one_right h (pow_le_one₀ hq hq')).trans ?_⟩
  have h1 := one_add_mul_le_pow (a := q - 1) (by linarith) k
  rw [show 1 + (q - 1) = q by ring] at h1
  linarith

-- Each new pivotal bond gives a cut with first coordinate e. When e itself
-- separates the sites, its whole contribution is subtracted.
theorem one_edge {x : Site} {q : ℝ} {ω : Ω} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (C : Finset (Bond × Bond)) (hc : (C : Set _) = cuts x ω) (e : Bond) :
    let d := delta x q ω e - (if e ∈ pivotalBonds ω 0 x then score x q ω else 0)
    0 ≤ d ∧ d ≤ (1-q) * (C.filter fun p => p.1 = e).card := by
  have hnn : 0 ≤ (1-q) * ((C.filter fun p => p.1 = e).card : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hq') (by positivity)
  by_cases ho : ω e = true
  · let η := Function.update ω e false
    have hη : η ≤ ω := by
      intro b
      by_cases h : b = e
      · simp [η, h]
      · simp [η, Function.update_of_ne h]
    by_cases h : x ∈ cluster η 0
    · have hx := cluster_mono hη 0 h
      have he : e ∉ pivotalBonds ω 0 x := fun he => he.2.2 h
      let S := pivotalBonds η 0 x \ pivotalBonds ω 0 x
      have hs : S.ncard + pivotalDist ω 0 x = pivotalDist η 0 x :=
        Set.ncard_sdiff_add_ncard_of_subset (pivotalBonds_antitone hη h) (pivotalBonds_finite h)
      have hsub : (fun b => (e,b)) '' S ⊆
          (↑(C.filter fun p => p.1 = e) : Set (Bond × Bond)) := by
        rintro _ ⟨b, ⟨⟨hb, _, hb'⟩, hnp⟩, rfl⟩
        have hne : e ≠ b := by
          rintro rfl
          simp [η] at hb
        have hbo : ω b = true := by simpa [η, Function.update_of_ne hne.symm] using hb
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        change (e,b) ∈ (C : Set _)
        rw [hc]
        exact ⟨hne, ho, hbo, hx, h, by_contra fun hn => hnp ⟨hbo, hx, hn⟩, hb'⟩
      have hk := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        Set.ncard_coe_finset] at hk
      have hp := pow_gap hq hq' (pivotalDist ω 0 x) S.ncard
      rw [hs] at hp
      change x ∈ cluster (Function.update ω e false) 0 at h
      simp only [he, ↓reduceIte, sub_zero, delta, ho, score, hx, h]
      exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
        (sub_nonneg.mpr hq'))⟩
    · change x ∉ cluster (Function.update ω e false) 0 at h
      by_cases hx : x ∈ cluster ω 0 <;>
        simp [delta, ho, score, pivotalBonds, hx, h, hnn]
  · simp [delta, ho, pivotalBonds, hnn]

def extend {E : Finset Bond} (η : E → Bool) : Ω :=
  fun e => if h : e ∈ E then η ⟨e,h⟩ else false

theorem extend_mem {E : Finset Bond} {η : E → Bool} {e : Bond}
    (h : extend η e = true) : e ∈ E := by
  by_contra hn
  simp [extend, hn] at h

theorem finite_cuts {E : Finset Bond} (η : E → Bool) (x : Site) :
    (cuts x (extend η)).Finite :=
  (E.finite_toSet.prod E.finite_toSet).subset fun _ h => ⟨extend_mem h.2.1, extend_mem h.2.2.1⟩

-- Subtract the term from differentiating q to the pivotal distance.
def residual {E : Finset Bond} (x : Site) (q : ℝ) (η : E → Bool) :=
  (∑ e : E, if η e = true then
    score x q (extend η) - score x q (extend (Function.update η e false)) else 0) -
    pivotalDist (extend η) 0 x * score x q (extend η)

theorem residual_bounds {E : Finset Bond} (x : Site) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (η : E → Bool) :
    0 ≤ residual x q η ∧ residual x q η ≤ (1-q) * (cuts x (extend η)).ncard := by
  let ω := extend η
  have hd : (∑ e : E, if η e = true then
      score x q ω - score x q (extend (Function.update η e false)) else 0) =
      ∑ e ∈ E, delta x q ω e := by
    rw [Finset.sum_subtype E (p := fun e => e ∈ E) (fun _ => Iff.rfl)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hu : extend (Function.update η e false) = Function.update ω e.val false := by
      funext b
      by_cases hb : b = e.val
      · subst b
        simp [extend, e.property]
      · by_cases hm : b ∈ E
        · have hn : (⟨b,hm⟩ : E) ≠ e := fun h => hb (congrArg Subtype.val h)
          simp [ω, extend, hm, Function.update_of_ne hb, Function.update_of_ne hn]
        · simp [ω, extend, hm, Function.update_of_ne hb]
    rw [hu, delta, show ω e = η e by simp [ω, extend]]
  have hp : (∑ e ∈ E, if e ∈ pivotalBonds ω 0 x then score x q ω else 0) =
      pivotalDist ω 0 x * score x q ω := by
    have hs : (↑(E.filter fun e => e ∈ pivotalBonds ω 0 x) : Set Bond) =
        pivotalBonds ω 0 x := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => extend_mem h.1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pivotalDist,
      ← Set.ncard_coe_finset, hs]
  let C := (finite_cuts η x).toFinset
  have hc : (C : Set _) = cuts x ω := Set.Finite.coe_toFinset _
  have hmap : ∀ p ∈ C, Prod.fst p ∈ E := by
    intro p hp
    have hm : p ∈ cuts x ω := hc ▸ (show p ∈ (C : Set _) from hp)
    exact extend_mem hm.2.1
  have hsum := Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  unfold residual
  rw [hd, ← hp, ← Finset.sum_sub_distrib, Set.ncard_eq_toFinset_card _ (finite_cuts η x),
    ← hsum, Finset.mul_sum]
  exact ⟨Finset.sum_nonneg fun e _ => (one_edge hq hq' C hc e).1,
    Finset.sum_le_sum fun e _ => (one_edge hq hq' C hc e).2⟩

def prob (L : ℕ) (r : ℝ) := 1 - Real.exp (-(r * entryJ L))
def ratio (L : ℕ) (g r : ℝ) := prob L g / prob L r
def mult (L : ℕ) (g r : ℝ) :=
  (rangeCount L : ℝ) * (Real.exp ((r - g) * entryJ L) - 1)

theorem prob_pos {L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr : 0 < r) : 0 < prob L r :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hr (entryJ_pos hL))))

theorem ratio_facts {L : ℕ} (hL : 1 ≤ L) {g : ℝ} (hg : 0 < g) {b : ℝ≥0}
    (hgb : g ≤ b) :
    0 < switchingFactor L b ∧ 0 ≤ ratio L g b ∧ ratio L g b ≤ 1 ∧
    1 - ratio L g b = mult L g b * switchingFactor L b ∧
    HasDerivAt (ratio L g) (-switchingFactor L b * ratio L g b) (b : ℝ) := by
  have hj := entryJ_pos hL
  have hb := hg.trans_le hgb
  have hp := prob_pos hL hb
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb hj))
  have hd' : 0 < Real.exp (entryJ L * (b : ℝ)) - 1 := by rw [mul_comm]; exact hd
  have ha : 0 < switchingFactor L b := div_pos hj hd
  have hw : 0 ≤ mult L g b := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hgb) hj.le)))
  have hE := Real.exp_pos ((b : ℝ) * entryJ L)
  have hid : 1 - ratio L g b = mult L g b * switchingFactor L b := by
    have hD : (rangeCount L : ℝ) = (entryJ L)⁻¹ := by rw [entryJ, inv_inv]
    unfold ratio mult switchingFactor prob
    rw [hD, sub_mul, Real.exp_sub, Real.exp_neg, Real.exp_neg]
    have hh := Real.exp_pos (g * entryJ L)
    rw [show 1 - (Real.exp ((b : ℝ) * entryJ L))⁻¹ =
      (Real.exp ((b : ℝ) * entryJ L) - 1) / Real.exp ((b : ℝ) * entryJ L) by field_simp]
    field_simp
    ring
  refine ⟨ha, (div_pos (prob_pos hL hg) hp).le, sub_nonneg.mp (hid.symm ▸
    mul_nonneg hw ha.le), hid, ?_⟩
  have hpd : HasDerivAt (prob L) (switchingFactor L b * prob L b) (b : ℝ) := by
    have h := ((((hasDerivAt_id' (b : ℝ)).mul_const (entryJ L)).neg).exp).const_sub 1
    convert h using 1
    · rfl
    unfold switchingFactor prob
    simp only [Pi.neg_apply, Real.exp_neg]
    field_simp
  convert (hasDerivAt_const (b : ℝ) (prob L g)).div hpd hp.ne' using 1
  · rfl
  unfold ratio
  field_simp
  ring

theorem score_deriv {x : Site} {ω : Ω} {q : ℝ → ℝ} {a r : ℝ}
    (h : HasDerivAt q (-a * q r) r) :
    HasDerivAt (fun t => score x (q t) ω)
      (-a * (pivotalDist ω 0 x * score x (q r) ω)) r := by
  unfold score
  split_ifs
  · convert h.fun_pow (pivotalDist ω 0 x) using 1
    cases pivotalDist ω 0 x with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  · simpa using hasDerivAt_const r (0 : ℝ)

def weight (L : ℕ) {E : Finset Bond} (r : ℝ) (η : E → Bool) : ℝ :=
  ∏ e : E, if η e = true then prob L r else Real.exp (-(r * entryJ L))

def avg (L : ℕ) (E : Finset Bond) (g : ℝ) (x : Site) (r : ℝ) :=
  ∑ η : E → Bool, weight L r η * score x (ratio L g r) (extend η)

theorem weight_deriv (L : ℕ) {E : Finset Bond} (η : E → Bool) (r : ℝ) :
    DifferentiableAt ℝ (fun t => weight L t η) r := by
  unfold weight
  apply DifferentiableAt.fun_finsetProd
  intro e _
  by_cases h : η e = true <;> simp [h, prob]

-- Isolate the derivative at fixed observable so the open-bond generator applies.
theorem moving_deriv {ι : Type} [Fintype ι] {w f : ℝ → ι → ℝ} {r a : ℝ} {d : ι → ℝ}
    (hw : ∀ i, DifferentiableAt ℝ (fun t => w t i) r)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (d i) r)
    (ha : HasDerivAt (fun t => ∑ i, w t i * f r i) a r) :
    HasDerivAt (fun t => ∑ i, w t i * f t i) (a + ∑ i, w r i * d i) r := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hw i).hasDerivAt.mul_const (f r i))
  rw [ha.unique hd, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hw i).hasDerivAt.mul (hf i))

theorem avg_deriv {L : ℕ} {E : Finset Bond} {g : ℝ} {b : ℝ≥0} (x : Site)
    (hq : HasDerivAt (ratio L g) (-switchingFactor L b * ratio L g b) (b : ℝ))
    (hgen : ∀ F : (E → Bool) → ℝ,
      HasDerivAt (fun r : ℝ => ∑ η : E → Bool, weight L r η * F η)
        (switchingFactor L b * ∑ e : E, ∑ η : E → Bool,
          weight L b η * (if η e = true then F η - F (Function.update η e false) else 0))
        (b : ℝ)) :
    HasDerivAt (avg L E g x)
      (switchingFactor L b * ∑ η : E → Bool, weight L b η * residual x (ratio L g b) η)
      (b : ℝ) := by
  let F (r : ℝ) (η : E → Bool) := score x (ratio L g r) (extend η)
  have h := moving_deriv (w := fun r (η : E → Bool) => weight L r η) (f := F)
    (fun η => weight_deriv L η b)
    (fun η => score_deriv (ω := extend η) (x := x) hq) (hgen (F b))
  convert h using 1
  · rfl
  rw [Finset.sum_comm (s := (Finset.univ : Finset E)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  unfold residual F
  rw [← Finset.mul_sum]
  ring

theorem avg_bound {L : ℕ} (hL : 1 ≤ L) {E : Finset Bond} {g : ℝ} (hg : 0 < g)
    {b : ℝ≥0} (hgb : g ≤ b) (x : Site)
    (hgen : ∀ F : (E → Bool) → ℝ,
      HasDerivAt (fun r : ℝ => ∑ η : E → Bool, weight L r η * F η)
        (switchingFactor L b * ∑ e : E, ∑ η : E → Bool,
          weight L b η * (if η e = true then F η - F (Function.update η e false) else 0))
        (b : ℝ)) :
    DifferentiableAt ℝ (avg L E g x) (b : ℝ) ∧
    0 ≤ deriv (avg L E g x) b ∧
    deriv (avg L E g x) b ≤ mult L g b * (switchingFactor L b ^ 2 *
      ∑ η : E → Bool, weight L b η * (cuts x (extend η)).ncard) := by
  obtain ⟨ha, hq, hq', he, hd⟩ := ratio_facts hL hg hgb
  have h := avg_deriv x hd hgen
  have hw (η : E → Bool) : 0 ≤ weight L b η := by
    refine Finset.prod_nonneg fun e _ => ?_
    split
    · exact (prob_pos hL (hg.trans_le hgb)).le
    · exact (Real.exp_pos _).le
  rw [h.deriv]
  refine ⟨h.differentiableAt, mul_nonneg ha.le (Finset.sum_nonneg fun η _ =>
    mul_nonneg (hw η) (residual_bounds x hq hq' η).1), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (residual_bounds x hq hq' η).2 (hw η)) ha.le).trans_eq ?_
  rw [he]
  ring

-- Only positive-rate bonds enter the finite generator. All other bonds
-- in the box are closed almost surely at each fixed intensity.
def active (L m : ℕ) : Finset Bond :=
  (Auxiliary817.inBox_finite m).toFinset.filter fun e => 0 < bondRate L e

theorem active_rate (L m : ℕ) : ∀ e ∈ active L m, bondRate L e = entryJ L :=
  fun _ he => Auxiliary218.bondRate_eq_entryJ (Finset.mem_filter.mp he).2

theorem tr_ae (L m : ℕ) (b : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L b, Auxiliary817.tr m ω = extend ((active L m).restrict ω) := by
  have h : ∀ᵐ ω ∂percolationMeasure L b, ∀ e : Bond, ω e = true → 0 < bondRate L e := by
    refine ae_all_iff.mpr fun e => ?_
    by_cases he : 0 < bondRate L e
    · exact ae_of_all _ fun _ _ => he
    rw [ae_iff]
    simpa [he] using (show percolationMeasure L b {ω | ω e = true} = 0 by
      rw [Auxiliary218.percolation_eval_true, Auxiliary218.bondRate_eq_zero he]; simp)
  filter_upwards [h] with ω hω
  funext e
  by_cases hpos : 0 < bondRate L e
  · by_cases hi : Auxiliary817.InBox m e <;>
      simp [Auxiliary817.tr, extend, active, hi, hpos, Finset.restrict]
  · have he : ω e = false := Bool.eq_false_iff.mpr fun ht => hpos (hω e ht)
    simp [Auxiliary817.tr, extend, active, he, hpos]

theorem law (L m : ℕ) (b : ℝ≥0) (η : active L m → Bool) :
    ((percolationMeasure L b).map (active L m).restrict).real {η} = weight L b η := by
  rw [Measure.real, percolationMeasure_eq_bernoulliPi, bernoulliPi_eq,
    Measure.infinitePi_map_restrict, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  change (ProbabilityTheory.bernoulliMeasure true false (percolationProfile L b e)).real
    {η e} = _
  rw [ProbabilityTheory.bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases η e <;> simp [unitInterval.symm, coe_percolationProfile, active_rate L m _ e.property,
    prob, neg_mul]

theorem tr_integral (L m : ℕ) (b : ℝ≥0) (F : Ω → ℝ) :
    (∫ ω, F (Auxiliary817.tr m ω) ∂percolationMeasure L b) =
      ∑ η : active L m → Bool, weight L b η * F (extend η) := by
  have hm := (Finset.measurable_restrict (active L m) (X := fun _ => Bool))
  rw [integral_congr_ae (show (fun ω => F (Auxiliary817.tr m ω)) =ᶠ[ae (percolationMeasure L b)]
    (fun ω => F (extend ((active L m).restrict ω))) from
      (tr_ae L m b).mono fun _ h => congrArg F h),
    ← integral_map hm.aemeasurable (measurable_of_countable
      (fun η : active L m → Bool => F (extend η))).aestronglyMeasurable,
    integral_fintype .of_finite]
  simp only [law, smul_eq_mul]

theorem cuts_integral (L m : ℕ) (b : ℝ≥0) (x : Site) :
    (∫⁻ ω, ((cuts x (Auxiliary817.tr m ω)).encard : ℝ≥0∞) ∂percolationMeasure L b).toReal =
      ∑ η : active L m → Bool, weight L b η * (cuts x (extend η)).ncard := by
  let F (η : active L m → Bool) : ℝ≥0∞ := (cuts x (extend η)).encard
  have hF (η : active L m → Bool) : F η = ((cuts x (extend η)).ncard : ℝ≥0∞) := by
    unfold F
    rw [← (finite_cuts η x).cast_ncard_eq, ENat.toENNReal_coe]
  have hm := Finset.measurable_restrict (active L m) (X := fun _ => Bool)
  have he : (fun ω => ((cuts x (Auxiliary817.tr m ω)).encard : ℝ≥0∞)) =ᶠ[ae (percolationMeasure L b)]
      (fun ω => F ((active L m).restrict ω)) := by
    filter_upwards [tr_ae L m b] with ω h
    rw [h]
  rw [lintegral_congr_ae he, ← lintegral_map (measurable_of_countable F) hm, lintegral_fintype,
    ENNReal.toReal_sum (fun η _ => ENNReal.mul_ne_top (by rw [hF]; simp) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [hF, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm, ← law]
  rfl

theorem initial {L : ℕ} (hL : 1 ≤ L) (m : ℕ) {g : ℝ≥0} (hg : 0 < g) (x : Site) :
    avg L (active L m) g x g =
      (percolationMeasure L g {ω | x ∈ cluster (Auxiliary817.tr m ω) 0}).toReal := by
  have ht : Measurable (Auxiliary817.tr m) := by
    refine measurable_pi_iff.mpr fun e => ?_
    by_cases h : Auxiliary817.InBox m e
    · simpa only [Auxiliary817.tr, h, ↓reduceIte] using (measurable_pi_apply (X := fun _ : Bond => Bool) e)
    · simp [Auxiliary817.tr, h]
  have hs : MeasurableSet {ω | x ∈ cluster (Auxiliary817.tr m ω) 0} :=
    ht (measurableSet_mem_cluster x)
  change _ = (percolationMeasure L g).real _
  rw [← integral_indicator_one hs, avg, ← tr_integral L m g (score x (ratio L g g))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [score, ratio, div_self (prob_pos hL (NNReal.coe_pos.mpr hg)).ne',
    Set.indicator]

theorem tr_inside {m : ℕ} {a : Site} (ha : ∀ i, |a i| ≤ (m : ℤ)) (ω : Ω) :
    ∀ u ∈ cluster (Auxiliary817.tr m ω) a, ∀ i, |u i| ≤ (m : ℤ) := by
  intro u hu
  induction hu with
  | refl => exact ha
  | @tail y z _ hyz _ =>
    obtain ⟨hne, ho⟩ := hyz
    have hi : Auxiliary817.InBox m ⟨s(y,z), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
      by_contra hn
      simp [Auxiliary817.tr, hn] at ho
    exact hi z (Sym2.mem_mk_right y z)

abbrev cross (m : ℕ) (A B : Set Site) :=
  {e : Bond // Auxiliary817.InBox m e ∧ ∃ u ∈ A, ∃ v ∈ B, e.val = s(u, v)}

-- Disjointness fixes the orientation of each bond between the two clusters.
theorem rate_eq (L m : ℕ) (A B : Set Site) (hd : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ i, |u i| ≤ (m : ℤ)) (hB : ∀ v ∈ B, ∀ i, |v i| ≤ (m : ℤ)) :
    (∑' e : cross m A B, ENNReal.ofReal (bondRate L e.val)) = mergeRate L A B := by
  have ne (a : A) (b : B) : a.val ≠ b.val := fun h =>
    Set.disjoint_left.mp hd a.property (h.symm ▸ b.property)
  let f : A × B → cross m A B := fun p =>
    ⟨⟨s(p.1.val, p.2.val), Sym2.mk_isDiag_iff.not.mpr (ne p.1 p.2)⟩,
      fun z hz => by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        exacts [hA _ p.1.property, hB _ p.2.property],
      p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      have he : s(a.val,b.val) = s(c.val,d.val) := congrArg (fun t => t.val.val) h
      rcases Sym2.eq_iff.mp he with h' | h'
      · exact Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2)
      · exact absurd h'.1 (ne a d)
    · rintro ⟨e, _, a, ha, b, hb, he⟩
      exact ⟨(⟨a,ha⟩, ⟨b,hb⟩), Subtype.ext (Subtype.ext he.symm)⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq, mergeRate, ← tsum_prod]
  exact tsum_congr fun _ => rfl

theorem loss_eq (L m : ℕ) {x : Site} (hx : ∀ i, |x i| ≤ (m : ℤ)) (ω : Ω) :
    let A := cluster (Auxiliary817.tr m ω) 0
    let B := cluster (Auxiliary817.tr m ω) x
    (if A ≠ B then (∑' e : cross m A B, ENNReal.ofReal (bondRate L e.val)) ^ 2 else 0) =
      if (∀ i, |x i| ≤ (m : ℤ)) ∧ A ≠ B then mergeRate L A B ^ 2 else 0 := by
  intro A B
  by_cases h : A = B
  · simp [h]
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb =>
    h ((cluster_eq_of_mem ha).symm.trans (cluster_eq_of_mem hb))
  simp [h, hx, rate_eq L m A B hd (tr_inside (a := 0) (by simp) ω) (tr_inside hx ω)]

-- Domination by the integrable right side supplies integrability of the derivative.
theorem integrate {a b : ℝ} (hab : a ≤ b) (F R : ℝ → ℝ)
    (hR : IntervalIntegrable R volume a b)
    (hd : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ F r ∧
      0 ≤ deriv F r ∧ deriv F r ≤ R r) :
    0 ≤ F b - F a ∧ F b - F a ≤ ∫ r in a..b, R r := by
  have hi : IntervalIntegrable (deriv F) volume a b := by
    apply hR.mono_fun' (measurable_deriv F).aestronglyMeasurable
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h := hd r (Set.Ioc_subset_Icc_self hr)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.2.1] using h.2.2
  rw [← intervalIntegral.integral_deriv_eq_sub (by
    rw [Set.uIcc_of_le hab]; exact fun r hr => (hd r hr).1) hi]
  exact ⟨intervalIntegral.integral_nonneg hab fun r hr => (hd r hr).2.1,
    intervalIntegral.integral_mono_on hab hi hR fun r hr => (hd r hr).2.2⟩

def boxLoss (L m : ℕ) (x : Site) (b : ℝ≥0) :=
  (∫⁻ ω, (if (∀ i, |x i| ≤ (m : ℤ)) ∧ cluster (Auxiliary817.tr m ω) 0 ≠ cluster (Auxiliary817.tr m ω) x then
    mergeRate L (cluster (Auxiliary817.tr m ω) 0) (cluster (Auxiliary817.tr m ω) x) ^ 2 else 0)
    ∂percolationMeasure L b).toReal

def boxRhs (L m : ℕ) (x : Site) (g r : ℝ) :=
  mult L g r * (boxLoss L m x r.toNNReal - entryJ L * derivWithin (Auxiliary817.fT L x m) (Set.Ici 0) r)

theorem box_identity (L m : ℕ) {x : Site} (hx : ∀ i, |x i| ≤ (m : ℤ)) (b : ℝ≥0)
    (hcut : switchingFactor L b ^ 2 *
        (∫⁻ ω, ((cuts x (Auxiliary817.tr m ω)).encard : ℝ≥0∞) ∂percolationMeasure L b).toReal =
      (∫⁻ ω, (if cluster (Auxiliary817.tr m ω) 0 ≠ cluster (Auxiliary817.tr m ω) x then
        (∑' e : cross m (cluster (Auxiliary817.tr m ω) 0) (cluster (Auxiliary817.tr m ω) x),
          ENNReal.ofReal (bondRate L e.val)) ^ 2 else 0) ∂percolationMeasure L b).toReal -
        entryJ L * derivWithin (Auxiliary817.fT L x m) (Set.Ici 0) (b : ℝ)) (g : ℝ) :
    mult L g b * (switchingFactor L b ^ 2 *
      ∑ η : active L m → Bool, weight L b η * (cuts x (extend η)).ncard) =
      boxRhs L m x g b := by
  rw [← cuts_integral, hcut, boxRhs, Real.toNNReal_coe, boxLoss]
  congr 3
  exact lintegral_congr (loss_eq L m hx)

end
end Auxiliary687

open Auxiliary687

set_option linter.unusedVariables false in
/-- The rate in the diagonal correction is j = D_L⁻¹. The real intensity derivative is on the
nonnegative intensity carrier. -/
theorem clock_connection_thinning_inequality_of_inputs
    (h_clock_finite_open_bond_expectation_derivative : ∀ (L : ℕ) (hL : 1 ≤ L)
    (E : Finset Bond) (hE : ∀ e ∈ E, bondRate L e = entryJ L)
    (f : (E → Bool) → ℝ) (β : ℝ≥0) (hβ : 0 < β),
    let w (r : ℝ) (ω : E → Bool) : ℝ :=
      ∏ e : E, if ω e = true then 1 - Real.exp (-(r * entryJ L))
        else Real.exp (-(r * entryJ L))
    HasDerivAt (fun r : ℝ => ∑ ω : E → Bool, w r ω * f ω)
      (switchingFactor L β * ∑ e : E, ∑ ω : E → Bool,
        w (β : ℝ) ω * (if ω e = true then f ω - f (Function.update ω e false) else 0))
      (β : ℝ))
    (h_clock_expected_ordered_two_bond_cut_count : ∀ (L : ℕ) (hL : 1 ≤ L)
    (β : ℝ≥0) (hβ0 : 0 < β) (E : Set Bond)
    (hE : E.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L) (x : Site),
    open Classical in
    let cfg (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ E then ω e else false
    let τ (r : ℝ) : ℝ := (percolationMeasure L r.toNNReal {ω | x ∈ cluster (cfg ω) 0}).toReal
    let count (ω : Bond → Bool) : ℝ≥0∞ :=
      ({p : Bond × Bond | p.1 ≠ p.2 ∧ ω p.1 = true ∧ ω p.2 = true ∧
        x ∈ cluster ω 0 ∧ x ∈ cluster (Function.update ω p.1 false) 0 ∧
        x ∈ cluster (Function.update ω p.2 false) 0 ∧
        x ∉ cluster (Function.update (Function.update ω p.1 false) p.2 false) 0}.encard : ℝ≥0∞)
    let W (A B : Set Site) :=
      ∑' e : {e : Bond // e ∈ E ∧ ∃ u ∈ A, ∃ v ∈ B, e.val = s(u, v)},
        ENNReal.ofReal (bondRate L e)
    let loss := ∫⁻ ω, (if cluster (cfg ω) 0 ≠ cluster (cfg ω) x then
        W (cluster (cfg ω) 0) (cluster (cfg ω) x) ^ 2 else 0) ∂percolationMeasure L β
    let cuts := ∫⁻ ω, count (cfg ω) ∂percolationMeasure L β
    DifferentiableWithinAt ℝ τ (Set.Ici 0) (β : ℝ) ∧ cuts < ⊤ ∧ loss < ⊤ ∧
    (E = Set.univ → loss = lossPDisp L β x) ∧
    switchingFactor L β ^ 2 * cuts.toReal = loss.toReal - entryJ L * derivWithin τ (Set.Ici 0) (β : ℝ))
    (h_clock_thinning_inequality_free_box_limit : ∀ (L : ℕ) (hL : 1 ≤ L) (γ β : ℝ≥0)
    (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site),
    open Classical in
    let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
    let q := p γ / p β
    let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
    let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
    let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
    let rhs (r : ℝ) :=
      w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
    let inside (m : ℕ) (u : Site) := ∀ i, |u i| ≤ (m : ℤ)
    let cfg (m : ℕ) (ω : Bond → Bool) : Bond → Bool := fun e =>
      if ∀ u ∈ e.val, inside m u then ω e else false
    let τbox (m : ℕ) (r : ℝ) : ℝ :=
      (percolationMeasure L r.toNNReal {ω | x ∈ cluster (cfg m ω) 0}).toReal
    let lossBox (m : ℕ) (r : ℝ) : ℝ :=
      (∫⁻ ω, (if inside m x ∧ cluster (cfg m ω) 0 ≠ cluster (cfg m ω) x then
        mergeRate L (cluster (cfg m ω) 0) (cluster (cfg m ω) x) ^ 2 else 0)
        ∂percolationMeasure L r.toNNReal).toReal
    let rhsBox (m : ℕ) (r : ℝ) :=
      w r * (lossBox m r - entryJ L * derivWithin (τbox m) (Set.Ici 0) r)
    Integrable f (percolationMeasure L β) ∧ IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
    (∀ m, Integrable (f ∘ cfg m) (percolationMeasure L β) ∧
      IntervalIntegrable (rhsBox m) volume (γ : ℝ) (β : ℝ) ∧
      ∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ), DifferentiableWithinAt ℝ (τbox m) (Set.Ici 0) r) ∧
    Tendsto (fun m => (∫ ω, f (cfg m ω) ∂percolationMeasure L β) - τbox m γ) atTop
      (𝓝 ((∫ ω, f ω ∂percolationMeasure L β) - τ γ)) ∧
    Tendsto (fun m => ∫ r in (γ : ℝ)..(β : ℝ), rhsBox m r) atTop
      (𝓝 (∫ r in (γ : ℝ)..(β : ℝ), rhs r)))
    {L : ℕ} (hL : 1 ≤ L) {γ β : ℝ≥0}
    (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    open Classical in
    let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
    let q := p γ / p β
    let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
    let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
    let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
    let rhs (r : ℝ) :=
      w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
    0 < p β ∧ Integrable f (percolationMeasure L β) ∧
    (∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ),
      DifferentiableWithinAt ℝ τ (Set.Ici 0) r ∧ lossPDisp L r.toNNReal x < ⊤) ∧
    IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
    let d := (∫ ω, f ω ∂percolationMeasure L β) - τ γ
    0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), rhs r := by
  classical
  intro p q τ f w rhs
  obtain ⟨hf, hrhs, hboxes, hleft, hright⟩ :=
    h_clock_thinning_inequality_free_box_limit L hL γ β hγ hγβ hβ x
  have hg : 0 < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hgb : (γ : ℝ) ≤ β := NNReal.coe_le_coe.mpr hγβ
  refine ⟨prob_pos hL (hg.trans_le hgb), hf, ?_, hrhs, ?_⟩
  · intro r hr
    have hb : 0 < r.toNNReal := Real.toNNReal_pos.mpr (hg.trans_le hr.1)
    have hle : r.toNNReal ≤ β := by
      simpa using Real.toNNReal_mono hr.2
    have hsub := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hle) hβ
    obtain ⟨ht, _, hl, he, _⟩ :=
      h_clock_expected_ordered_two_bond_cut_count L hL r.toNNReal hb Set.univ (.inr hsub) x
    rw [he rfl] at hl
    refine ⟨?_, hl⟩
    simpa only [Set.mem_univ, ↓reduceIte, Real.coe_toNNReal _ (hg.trans_le hr.1).le,
      τ, twoPoint] using ht
  · have hev : ∀ᶠ m : ℕ in atTop,
        let d := (∫ ω, f (Auxiliary817.tr m ω) ∂percolationMeasure L β) - Auxiliary817.fT L x m γ
        0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), boxRhs L m x γ r := by
      -- Once x is in the box, both clusters stay inside and the loss agrees exactly.
      obtain ⟨N, hN⟩ := Auxiliary817.exists_nat_bound x
      filter_upwards [eventually_ge_atTop N] with m hm
      have hx : ∀ i, |x i| ≤ (m : ℤ) := fun i => (hN i).trans (by exact_mod_cast hm)
      have hi : IntervalIntegrable (boxRhs L m x γ) volume (γ : ℝ) (β : ℝ) :=
        (hboxes m).2.1
      have hfin := integrate hgb (avg L (active L m) γ x) (boxRhs L m x γ) hi
      have hend : avg L (active L m) γ x β =
          ∫ ω, f (Auxiliary817.tr m ω) ∂percolationMeasure L β :=
        (tr_integral L m β f).symm
      have hstart : avg L (active L m) γ x γ = Auxiliary817.fT L x m γ := by
        rw [Auxiliary817.fT, Real.toNNReal_coe]
        exact initial hL m hγ x
      rw [hend, hstart] at hfin
      apply hfin
      intro r hr
      have hr0 := hg.trans_le hr.1
      lift r to ℝ≥0 using hr0.le
      have hb := NNReal.coe_pos.mp hr0
      have hd := avg_bound hL (E := active L m) hg hr.1 x (fun F =>
        h_clock_finite_open_bond_expectation_derivative L hL _ (active_rate L m) F r hb)
      obtain ⟨_, _, _, _, hcut⟩ := h_clock_expected_ordered_two_bond_cut_count L hL r hb
        {e | Auxiliary817.InBox m e} (.inl (Auxiliary817.inBox_finite m)) x
      exact ⟨hd.1, hd.2.1, hd.2.2.trans_eq (box_identity L m hx r hcut γ)⟩
    exact ⟨ge_of_tendsto hleft (hev.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hleft hright (hev.mono fun _ h => h.2)⟩

end Z6
end
