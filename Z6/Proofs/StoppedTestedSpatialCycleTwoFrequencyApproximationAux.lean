module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.DecoratedCycleGenuineClockSecondMoment
import all Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Bridge.Law

/-!
# The clock-tested two-frequency cycle on the unit ball

Reverse the genuine cycle before applying the decorated comparison. The unphased estimate controls
changes of all four nonnegative phase components at small clock parameters.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped ComplexConjugate Pointwise BigOperators

namespace Z6
namespace TestedB
noncomputable section

open Auxiliary727 (Small test kernel freq Block Diag)
abbrev E := EuclideanSpace ℝ (Fin 6)

open scoped Fin.CommRing
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}

abbrev I (m : ℕ) := Fin (2*m)
abbrev Contacts (m : ℕ) := I m → Site × Site
abbrev pair (i : I m) := markVector [0, i]
abbrev Labels (i : I m) := (x : I m) → Fin (pair i x) → Site

def phase (i : I m) (k : E) (v : Labels i) : ℂ :=
  ∑ s : Fin (pair i 0), ∑ t : Fin (pair i i), F16.latticePhase k (v i t - v 0 s)

def distance (p : I m) (η : I m → Bond → Bool) (ℓ : Contacts m) :=
  pivotalDist (η p) (ℓ ((finRotate (2*m)).symm p)).2 (ℓ p).1

def read (i p : I m) (n z : ℝ) (k : E) (part : ℂ → ℝ) :
    LabelledTest (.cycle m) (pair i) :=
  fun η _ ℓ v => ENNReal.ofReal (part ((clockTest n z (distance p η ℓ) : ℝ) * phase i k v))

def combine (v : (ℂ → ℝ) → ℝ) : ℂ :=
  ((v Complex.re - v (fun u => -u.re) : ℝ) : ℂ) +
    Complex.I * ((v Complex.im - v (fun u => -u.im) : ℝ) : ℂ)

def gen (L : ℕ) (β : ℝ≥0) (i p : I m) (z : ℝ) (k : E) :=
  combine fun part => exposureG L β (.cycle m) (0 : I m) (pair i)
    (read i p (clockScale L β) z k part)

private lemma pivot_flip (ω : Bond → Bool) (x y : Site) :
    pivotalDist ω x y = pivotalDist ω y x := by
  unfold pivotalDist
  congr 1
  ext e
  simp only [pivotalBonds, Set.mem_ofPred_eq, mem_cluster_comm ω x y,
    mem_cluster_comm (Function.update ω e false) x y]

-- Reflection fixes the root. It sends the edge leaving j to the edge entering −j.
private def edge : Equiv.Perm (I m) :=
  ⟨fun j => -j - 1, fun j => -j - 1, by intro j; dsimp only; rw [neg_sub, sub_neg_eq_add, add_comm, add_sub_cancel_right], by intro j; dsimp only; rw [neg_sub, sub_neg_eq_add, add_comm, add_sub_cancel_right]⟩

private def flipC : Equiv.Perm (Contacts m) :=
  edge.arrowCongr (Equiv.prodComm _ _)

private lemma flipD (p : I m) (ω : Bond → Bool) (ℓ : Contacts m) :
    distance (-p) (fun _ => ω) (flipC ℓ) = distance p (fun _ => ω) ℓ := by
  simp only [distance, flipC, Equiv.arrowCongr_apply, Equiv.prodComm_apply, Function.comp_apply, edge,
    Equiv.coe_fn_symm_mk, finRotate_symm_apply, neg_neg, Prod.fst_swap, Prod.snd_swap]
  rw [show -(-p - 1) - 1 = p by rw [neg_sub, sub_neg_eq_add, add_comm, add_sub_cancel_right], pivot_flip]

private lemma marks_neg (i j : I m) : pair i j = pair (-i) (-j) := by
  simp [pair, markVector, List.count_cons, beq_iff_eq]
  by_cases h : j = 0 <;> simp [h, Ne.symm]

private def labelEq (i j : I m) : Fin (pair i j) ≃ Fin (pair (-i) (-j)) :=
  finCongr (marks_neg i j)

private def flipV (i : I m) : Labels i ≃ Labels (-i) :=
  Equiv.piCongr (W := fun j => Fin (pair i j) → Site)
    (Z := fun j => Fin (pair (-i) j) → Site) (Equiv.neg _)
    (fun j => (labelEq i j).arrowCongr (Equiv.refl _))

private lemma flipV_apply (i : I m) (v : Labels i) (j : I m) (s : Fin (pair i j)) :
    flipV i v (-j) (labelEq i j s) = v j s := by
  change flipV i v ((Equiv.neg (I m)) j) (labelEq i j s) = _
  unfold flipV
  erw [Equiv.piCongr_apply_apply]
  change v j ((labelEq i j).symm (labelEq i j s)) = _
  rw [Equiv.symm_apply_apply]

private lemma flip_phase (i : I m) (k : E) (v : Labels i) :
    phase (-i) k (flipV i v) = phase i k v := by
  have H (j : I m) :
      (∑ s : Fin (pair (-i) (-j)), ∑ t : Fin (pair (-i) (-i)),
        F16.latticePhase k (flipV i v (-i) t - flipV i v (-j) s)) =
      ∑ s : Fin (pair i j), ∑ t : Fin (pair i i), F16.latticePhase k (v i t - v j s) := by
    rw [← (labelEq i j).sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← (labelEq i i).sum_comp]
    simp only [flipV_apply]
  let a (j : I m) := ∑ s : Fin (pair (-i) j), ∑ t : Fin (pair (-i) (-i)),
    F16.latticePhase k (flipV i v (-i) t - flipV i v j s)
  exact (congrArg a neg_zero.symm).trans (H 0)

private lemma flip_weight (L : ℕ) (ω : Bond → Bool) (A : I m → Finset Site)
    (i p : I m) (n z : ℝ) (k : E) (part : ℂ → ℝ) :
    labelledWeight L (.cycle m) (pair (-i)) (read (-i) (-p) n z k part)
      (fun _ => ω) (fun j => A (-j)) =
    labelledWeight L (.cycle m) (pair i) (read i p n z k part) (fun _ => ω) A := by
  unfold labelledWeight
  dsimp only [ContactGraph.cycle]
  rw [← flipC.tsum_eq]
  refine tsum_congr fun ℓ => ?_
  rw [← (flipV i).tsum_eq]
  refine tsum_congr fun v => ?_
  unfold read
  erw [flipD, flip_phase]
  congr 2
  · erw [← Equiv.prod_comp edge]
    refine Finset.prod_congr rfl fun j _ => ?_
    have ht : -( -j - 1) = j + 1 := by rw [neg_sub, sub_neg_eq_add, add_comm]
    have hf : flipC ℓ (edge j) = (ℓ j).swap := by
      simp [flipC, Equiv.arrowCongr_apply]
    simp only [hf, finRotate_apply, Prod.fst_swap, Prod.snd_swap]
    change (if (ℓ j).2 ∈ A (-(-j - 1)) ∧ (ℓ j).1 ∈ A (-(-j - 1 + 1)) then
        ENNReal.ofReal (interaction L ((ℓ j).1 - (ℓ j).2)) else 0) = _
    rw [ht, sub_add_cancel, neg_neg, ← neg_sub (ℓ j).2, Bridge.interaction_neg]
    exact if_congr and_comm rfl rfl
  · erw [← Equiv.prod_comp (Equiv.neg (I m))]
    refine Finset.prod_congr rfl fun j _ => ?_
    erw [← (labelEq i j).prod_comp]
    refine Finset.prod_congr rfl fun s _ => ?_
    change (if flipV i v (-j) (labelEq i j s) ∈ A (- -j) then (1 : ℝ≥0∞) else 0) = _
    rw [flipV_apply, neg_neg]

theorem reverse (L : ℕ) (β : ℝ≥0) (i p : I m) (z : ℝ) (k : E) :
    gen L β i p z k = gen L β (-i) (-p) z k := by
  unfold gen
  congr 1
  funext part
  have hu : exposureUnit L β (.cycle m) (pair i) = exposureUnit L β (.cycle m) (pair (-i)) := by
    unfold exposureUnit pair
    erw [sum_markVector [0,i], sum_markVector [0,-i]]
    rfl
  unfold exposureG
  rw [hu]
  congr 2
  unfold exposureSum
  refine lintegral_congr fun ω => ?_
  symm
  let e := (Equiv.neg (I m)).arrowCongr (Equiv.refl (Finset Site))
  erw [← e.tsum_eq]
  refine tsum_congr fun A => ?_
  have he : e A = fun j => A (-j) := rfl
  have hinj : Function.Injective (fun j => A (-j)) ↔ Function.Injective A :=
    ⟨fun h x y hxy => neg_injective (h (a₁ := -x) (a₂ := -y) (by simpa using hxy)),
      fun h => h.comp neg_injective⟩
  have hc : (∀ j, (A (-j) : Set Site) ∈ clusters (ω none)) ↔
      ∀ j, (A j : Set Site) ∈ clusters (ω none) :=
    ⟨fun h j => by simpa using h (-j), fun h j => h _⟩
  simp only [he, neg_zero]
  refine if_congr (and_congr (and_congr hc hinj) Iff.rfl) ?_ rfl
  exact congrArg (fun x => x / ((A 0).card : ℝ≥0∞))
    (flip_weight L (ω none) A i p (clockScale L β) z k part)

def Part (f : ℂ → ℝ) : Prop :=
  (∀ c : ℝ, ∀ x : ℂ, f (c * x) = c * f x) ∧ (∀ x, f x ≤ ‖x‖)

private lemma combine_bound (v w : (ℂ → ℝ) → ℝ) {D : ℝ}
    (h : ∀ f, Part f → |v f - w f| ≤ D) : ‖combine v - combine w‖ ≤ 4 * D := by
  have h₁ := h Complex.re ⟨Complex.re_ofReal_mul, fun x =>
    (le_abs_self _).trans (Complex.abs_re_le_norm x)⟩
  have h₂ := h (fun u => -u.re) ⟨by simp, fun x =>
    (neg_le_abs _).trans (Complex.abs_re_le_norm x)⟩
  have h₃ := h Complex.im ⟨Complex.im_ofReal_mul, fun x =>
    (le_abs_self _).trans (Complex.abs_im_le_norm x)⟩
  have h₄ := h (fun u => -u.im) ⟨by simp, fun x =>
    (neg_le_abs _).trans (Complex.abs_im_le_norm x)⟩
  rw [combine, combine, add_sub_add_comm, ← mul_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_sub_comm, sub_sub_sub_comm (v Complex.im)]
  refine (add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_
  linarith only [h₁,h₂,h₃,h₄]

private lemma phase_norm {i : I m} (hi : i ≠ 0) (k : E) (v : Labels i) :
    ‖phase i k v‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
  simp only [F16.latticePhase, Complex.norm_exp_I_mul_ofReal, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  simp [pair, markVector, hi, Ne.symm hi]

def obs (i p : I m) (n z : ℝ) (b : Labels i → ℝ) : LabelledTest (.cycle m) (pair i) :=
  fun η _ ℓ v => ENNReal.ofReal (b v) * ENNReal.ofReal (clockTest n z (distance p η ℓ))

private lemma read_obs {i p : I m} {n z : ℝ} (hn : 1 ≤ n) (hz : Small z)
    (k : E) {f : ℂ → ℝ} (hf : Part f) :
    read i p n z k f = obs i p n z (fun v => max (f (phase i k v)) 0) := by
  funext η A ℓ v
  unfold read obs
  rw [hf.1, ENNReal.ofReal_mul (Auxiliary727.bounds hn hz _).1, mul_comm, ENNReal.ofReal_max,
    ENNReal.ofReal_zero, max_eq_left (by positivity)]

def Mass (L : ℕ) (β : ℝ≥0) (i : I m) :=
  exposureSum L β (.cycle m) (0 : I m)
    (fun cfg A => (∀ j, (A j : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
    (fun cfg _ _ => cfg none) (pair i) (fun _ _ _ _ => 1) < ⊤

def sample (L : ℕ) (β : ℝ≥0) (i p : I m) (z : ℝ) (b : Labels i → ℝ) :=
  exposureG L β (.cycle m) (0 : I m) (pair i) (obs i p (clockScale L β) z b)

-- Integrate the positive change against the joint law of the clock and mark labels.
-- A label weight in the unit interval can only reduce that change.
private lemma sample_gap {i p : I m} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hm : Mass L β i) (hn : 1 ≤ clockScale L β) {x y : ℝ}
    (hx : Small x) (hy : Small y) (hxy : x ≤ y)
    (b : Labels i → ℝ) (h : ∀ v, b v ∈ Set.Icc (0 : ℝ) 1) :
    |sample L β i p x b - sample L β i p y b| ≤
      sample L β i p x 1 - sample L β i p y 1 := by
  let Y (η : I m → Bond → Bool) (ℓ : Contacts m) (v : Labels i) := (distance p η ℓ, v)
  obtain ⟨μ,hμ,H⟩ := Auxiliary663.exposure_law hb (g := .cycle m) (0 : I m) (pair i) _
    (fun ω _ _ => ω none) Auxiliary663.genuine_event Y (fun _ ℓ _ =>
      ((Auxiliary107.pivotalDist_measurable _ _).comp (measurable_pi_apply none)).prodMk
        measurable_const) hm
  let F (z : ℝ) (c : Labels i → ℝ) (u : ℕ × Labels i) :=
    c u.2 * clockTest (clockScale L β) z u.1
  have aux (z : ℝ) (hz : Small z) (c : Labels i → ℝ) (hc : ∀ v, c v ∈ Set.Icc (0 : ℝ) 1) :
      Integrable (F z c) μ ∧ (∫ u, F z c u ∂μ) = sample L β i p z c := by
    have hf := measurable_of_countable (F z c)
    have hp (u) : 0 ≤ F z c u := mul_nonneg (hc _).1 (Auxiliary727.bounds hn hz _).1
    refine ⟨.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun u => ?_), ?_⟩
    · rw [Real.norm_of_nonneg (hp _)]
      exact (mul_le_of_le_one_left (Auxiliary727.bounds hn hz _).1 (hc _).2).trans (Auxiliary727.bounds hn hz _).2
    · have H' := (H _ hf hp).1
      refine H'.trans ?_
      unfold sample exposureG
      congr 3
      funext η A ℓ v
      exact ENNReal.ofReal_mul (hc v).1
  have ho (v : Labels i) : (1 : Labels i → ℝ) v ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨h₁,e₁⟩ := aux x hx b h
  obtain ⟨h₂,e₂⟩ := aux y hy b h
  obtain ⟨h₃,e₃⟩ := aux x hx 1 ho
  obtain ⟨h₄,e₄⟩ := aux y hy 1 ho
  rw [← e₁, ← e₂, ← e₃, ← e₄, ← integral_sub h₁ h₂, ← integral_sub h₃ h₄]
  refine abs_integral_le_integral_abs.trans (integral_mono (h₁.sub h₂).abs (h₃.sub h₄) ?_)
  intro u
  have hd : clockTest (clockScale L β) y u.1 ≤ clockTest (clockScale L β) x u.1 := by
    have hn' : 0 < clockScale L β := by linarith
    simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn').mpr (by linarith [hy.2])))
      (sub_le_sub_left (div_le_div_of_nonneg_right hxy hn'.le) _) _
  simp only [F, Pi.one_apply, one_mul, ← mul_sub,
    abs_of_nonneg (mul_nonneg (h _).1 (sub_nonneg.mpr hd))]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hd) (h _).2

private def alt (L : ℕ) (β : ℝ≥0) (i p : I m) (z : ℝ) (k : E) :=
  combine fun f => exposureIe L β (.cycle m) (0 : I m) (pair i)
    (obs i p (clockScale L β) z (fun v => f (phase i k v)))

private def Scalar (L : ℕ) (β : ℝ≥0) (i p : I m) (D : ℝ) :=
  ∀ z : ℝ, Small z →
    Integrable (Auxiliary727.radial (pair i) (fun _ : Fin 1 => z)) omegaMeasure ∧
    |sample L β i p z 1 - ∫ w, Auxiliary727.radial (pair i) (fun _ : Fin 1 => z) w ∂omegaMeasure| ≤ D

private def Compare (L : ℕ) (β : ℝ≥0) (i p : I m) (D : ℝ) :=
  ∀ z : ℝ, Small z → ∀ b : Labels i → ℝ, (∀ v, b v ∈ Set.Icc (0 : ℝ) 1) →
    |sample L β i p z b -
      exposureIe L β (.cycle m) (0 : I m) (pair i) (obs i p (clockScale L β) z b)| ≤ D

-- Use the unphased model at both parameters and transfer at the larger one.
private theorem compare_gap {i p : I m} (hi : i ≠ 0)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hm : Mass L β i)
    (hn : 1 ≤ clockScale L β) {D B t : ℝ}
    (hS : Scalar L β i p D) (hC : Compare L β i p D)
    (hB : (∫ w, Auxiliary662.model (pair i) w ∂omegaMeasure) ≤ B)
    {x y : ℝ} (hx : Small x) (hy : Small y) (hxy : x ≤ y) (hg : |x-y| ≤ t) (k : E) :
    ‖gen L β i p x k - alt L β i p y k‖ ≤ 4 * (3*D + B*(3*t)) := by
  have h0 := (hS 0 ⟨le_rfl,by norm_num⟩).1
  have hi0 : Integrable (Auxiliary662.model (pair i)) omegaMeasure := by
    have e : Auxiliary727.radial (pair i) (fun _ : Fin 1 => 0) = Auxiliary662.model (pair i) := by
      funext w; simp [Auxiliary727.radial, Auxiliary727.ker_one]
    rwa [e] at h0
  have hgap := Auxiliary727.integral_gap hi0 hB (by decide : 1 ≤ 3) ((abs_nonneg _).trans hg)
    (fun _ => hx) (fun _ => hy) (fun _ => hg)
  apply combine_bound
  intro f hf
  let b (v : Labels i) := max (f (phase i k v)) 0
  have hb' (v) : b v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le ((hf.2 _).trans (phase_norm hi _ v)) zero_le_one⟩
  have he : obs i p (clockScale L β) y (fun v => f (phase i k v)) =
      obs i p (clockScale L β) y b := by
    funext η A ℓ v
    simp [obs, b, ENNReal.ofReal_max]
  erw [read_obs hn hx k hf, he]
  exact (abs_sub_le _ (sample L β i p y b) _).trans
    ((add_le_add (sample_gap (p := p) hb hm hn hx hy hxy b hb') (hC y hy b hb')).trans
      (by linarith only [(abs_le.mp (hS x hx).2).2, (abs_le.mp (hS y hy).2).1,
        (abs_le.mp hgap).2]))

private def target (r : ℕ) (w : E) (x : ℝ) :=
  profilePsi w ^ 2 * ∫ p, profilePsi p ^ r * profilePsi (p+w) ^ 2 * kernel x p ∂omegaMeasure

private def cost (r : ℕ) := |∫ p : E, profilePsi p ^ r ∂omegaMeasure|

private lemma target_gap {r : ℕ} (hr : 4 ≤ r) (w : E) {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : |x-y| ≤ t) :
    ‖(target r w x : ℂ) - (target r w y : ℂ)‖ ≤ cost r * t := by
  have ht := (abs_nonneg _).trans hg
  have hi : Integrable (fun p : E => profilePsi p ^ r) omegaMeasure := by
    simpa only [add_zero, ← pow_add, Nat.sub_add_cancel (show 2 ≤ r by omega)] using
      integrable_twoFrequencyCycleProfile (r-2) (by omega) 0
  have hi' {z : ℝ} (hz : 0 ≤ z) :
      Integrable (fun p => profilePsi p ^ r * profilePsi (p+w) ^ 2 * kernel z p)
        omegaMeasure := by
    simpa only [kernel, clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq] using
      integrable_testedTwoFrequencyCycleProfile r (by omega) w
        (F22.isRadialClockParameter_of_re_nonneg (𝕜 := ℝ) (z := z) hz)
  have hp (v : E) : profilePsi v ^ 2 ≤ 1 :=
    pow_le_one₀ (Auxiliary727.psi_bounds v).1 (Auxiliary727.psi_bounds v).2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, target, target,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ← integral_sub (hi' hx) (hi' hy)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hp w)).trans
    (abs_integral_le_integral_abs.trans ((integral_mono ((hi' hx).sub (hi' hy)).abs
      (hi.mul_const t) ?_).trans ?_))
  · intro p
    have h := pow_nonneg (Auxiliary727.psi_bounds p).1 r
    change |_ * kernel x p - _ * kernel y p| ≤ profilePsi p ^ r * t
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg h (sq_nonneg _))]
    exact mul_le_mul (mul_le_of_le_one_right h (hp _)) (Auxiliary727.ker_gap hx hy hg p)
      (abs_nonneg _) h
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) ht

private theorem freq_eq (hξ : 1/2 ≤ corrLength L β) (k : E)
    (hk : ‖k‖ * corrLength L β ≤ 1) :
    freq L β (F19.rescaledTorusFrequency 1 k) = corrLength L β • k := by
  ext j
  have hk' : ‖k‖ ≤ 2 := by nlinarith [norm_nonneg k]
  have hcoord : |k j| ≤ ‖k‖ := PiLp.norm_apply_le (p := 2) k j
  have hp : 0 < 2 * Real.pi := by positivity
  have hc : k j / (2 * Real.pi) ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2) + 1) := by
    rw [Set.mem_Ioc, lt_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith [Real.pi_gt_three, (abs_le.mp hcoord).1, (abs_le.mp hcoord).2]
  simp only [freq, F19.rescaledTorusFrequency, WithLp.ofLp_toLp, mul_one,
    PiLp.smul_apply, smul_eq_mul, AddCircle.equivIoc_coe_of_mem hc]
  field_simp

private def chosen (j : Fin m) (n z : ℝ) (a : Fin m) : ℕ → ℝ≥0 :=
  if a = j then test n z else fun _ => 1

private def traceValue (L : ℕ) (β : ℝ≥0) (i : I m) (θ : UnitAddTorus (Fin 6))
    (u : Fin m → ℕ → ℝ≥0) :=
  combine fun f => exposureIe L β (.cycle m) (0 : I m) (pair i) (fun η _ ℓ v =>
    ENNReal.ofReal (f (∑ s : Fin (pair i 0), ∑ t : Fin (pair i i),
      mFourier (v i t - v (0 : I m) s) θ)) * ∏ a : I m, if (ContactGraph.cycle m).odd a then
      (u (Auxiliary170.half a) (distance a η ℓ) : ℝ≥0∞) else 1)

private lemma trace_eq (L : ℕ) (β : ℝ≥0) (i : I m) (j : Fin m) (k : E) (z : ℝ) :
    traceValue L β i (F19.rescaledTorusFrequency 1 k) (chosen j (clockScale L β) z) =
      alt L β i (Auxiliary170.odd j) z k := by
  unfold traceValue alt
  congr 1
  funext f
  apply congrArg (exposureIe L β (.cycle m) (0 : I m) (pair i))
  funext η A ℓ v
  have hphase (x : Site) : mFourier x (F19.rescaledTorusFrequency 1 k) =
      F16.latticePhase k x := Auxiliary855.phase_eq k x
  rw [Finset.prod_eq_single (Auxiliary170.odd j)]
  · have ho : (ContactGraph.cycle m).odd (Auxiliary170.odd j) = true := by
      simp [ContactGraph.cycle, Auxiliary170.odd]
    simp only [ho, Auxiliary727.half_odd, chosen, ↓reduceIte, hphase, test, obs, phase]
    rfl
  · intro a _ ha
    split_ifs with ho
    · have hne : Auxiliary170.half a ≠ j := by
        intro he
        apply ha
        rw [← he]
        apply Fin.ext
        have : a.val % 2 = 1 := beq_iff_eq.mp ho
        dsimp only [Auxiliary170.odd, Auxiliary170.half]
        omega
      simp [chosen, hne]
    · rfl
  · simp

private def Trace (L : ℕ) (β : ℝ≥0) (i : I m) (j : Fin m) (C : ℝ) :=
  ∀ (k : E), ‖k‖ * corrLength L β ≤ 1 → ∀ z : ℝ, Small z →
    ∀ ε : ℝ, 0 ≤ ε → Diag L β z ε →
    ‖alt L β i (Auxiliary170.odd j) z k - (target (2*m) (corrLength L β • k) z : ℂ)‖ ≤
      C * (ε + flowLambda L β ^ (0.000002 : ℝ))

-- The reflected clock at 2m−3 is the odd vertex of block m−2.
private lemma make_trace {i : I m} {j : Fin m} (hi : i.val = 1) (hj : j.val = m-2)
    (hm : 2700 ≤ 2*m) (hn : 1 ≤ clockScale L β) (hξ : 1/2 ≤ corrLength L β)
    {C : ℝ}
    (H : ∀ θ : UnitAddTorus (Fin 6), 0 < i.val → torusFreqNorm θ * corrLength L β ≤ 1 →
      ∀ (u : Fin m → ℕ → ℝ≥0), (∀ a ∈ ({j} : Finset (Fin m)), i.val < 2*a.val+1 ∧
        2*a.val ≠ i.val ∧ 2*(a+1).val ≠ i.val ∧ a ≠ 0 ∧ a+1 ≠ 0) →
      (∀ a N, u a N ≤ 1) → (∀ a ∉ ({j} : Finset (Fin m)), ∀ N, u a N = 1) →
      ∀ (ε : ℝ) (f : Fin m → E → ℝ), 0 ≤ ε →
      (∀ a ∈ ({j} : Finset (Fin m)), Measurable (f a) ∧ ∀ w, 0 ≤ f a w ∧ f a w ≤ 1) →
      (∀ a ∈ ({j} : Finset (Fin m)), ∀ θ, torusFreqNorm θ * corrLength L β ≤
          flowLambda L β ^ (-0.000001 : ℝ) →
        let v := normalizedMark L β θ
        let B := markedBlock L β (fun η _ x y => (u a (pivotalDist η x y) : ℂ))
        ‖clusterInner L β v (B v) -
          ((profilePsi (freq L β θ) ^ 2 * f a (freq L β θ) : ℝ) : ℂ)‖ ≤ ε) →
      let w := freq L β θ
      let model := fun p => profilePsi p ^ (2*m-i.val+1) *
        profilePsi (p+w) ^ (i.val+1) * ∏ a ∈ ({j} : Finset (Fin m)), f a p
      ‖traceValue L β i θ u - ((profilePsi w ^ 2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)‖ ≤
        C * (ε + flowLambda L β ^ (0.000002 : ℝ))) : Trace L β i j C := by
  intro k hk z hz ε he hd
  have ht := (mul_le_mul_of_nonneg_right (Auxiliary855.torusFreqNorm_le k)
    (corrLength_nonneg L β)).trans hk
  rw [← trace_eq]
  have h := H _ (by omega) ht (chosen j (clockScale L β) z) (by
    intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    have hj1 : (a+1).val = a.val + 1 := Fin.val_add_one_of_lt' (by omega)
    have h0 : (0 : Fin m).val = 0 := rfl
    refine ⟨by omega,by omega,by omega,?_,?_⟩ <;> omega) (by
    intro a N
    unfold chosen
    split
    · exact (Real.toNNReal_le_toNNReal (Auxiliary727.bounds hn hz N).2).trans_eq (by simp)
    · exact le_rfl) (by
      intro a ha N
      have hne : a ≠ j := by simpa using ha
      simp [chosen, hne]) ε (fun _ => kernel z) he
    (fun _ _ => ⟨Auxiliary727.ker_meas _, Auxiliary727.ker_bounds hz.1⟩) (by
      intro a ha
      simp only [Finset.mem_singleton] at ha
      rw [ha]
      simp only [chosen, ↓reduceIte]
      exact hd)
  have hr : 2*m-i.val+1 = 2*m := by omega
  simpa only [hr, show i.val+1 = 2 by omega, Finset.prod_singleton, freq_eq hξ k hk,
    target] using h

private def site (p : I m) : Fin 1 ↪ I m := ⟨fun _ => p, fun _ _ _ => Subsingleton.elim ..⟩

private theorem sites {i : I m} {j : Fin m} (hi : i.val = 1) (hj : j.val = m-2)
    (hm : 2700 ≤ 2*m) : Auxiliary727.Sites (pair i) (site (Auxiliary170.odd j)) := by
  have hzero (a : I m) (ha : 2 ≤ a.val) : pair i a = 0 := by
    have h₁ : a ≠ i := by intro h; rw [h, hi] at ha; omega
    have h₂ : a ≠ 0 := by intro h; rw [h] at ha; exact Nat.not_succ_le_zero 1 ha
    simp [pair, markVector, Ne.symm h₁,Ne.symm h₂]
  have hp : (Auxiliary170.odd j).val = 2*m-3 := by dsimp [Auxiliary170.odd]; omega
  refine ⟨fun _ => ⟨?_, hzero (Auxiliary170.odd j) (by omega)⟩, ?_, fun _ _ h => (h (Subsingleton.elim ..)).elim⟩
  · simp [site, ContactGraph.cycle, Auxiliary170.odd]
  · change ∀ (_ : Fin 1) (e a : I m), _ → _
    intro _ e a he
    apply hzero
    change (e, finRotate (2*m) e) = (Auxiliary170.odd j, a) ∨
      (e, finRotate (2*m) e) = (a, Auxiliary170.odd j) at he
    simp only [Prod.mk.injEq, finRotate_apply] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,he⟩
    · rw [Fin.val_add_one_of_lt' (by omega)]
      omega
    · by_contra! h
      have he' := congrArg Fin.val he
      rw [Fin.val_add_one_of_lt' (by omega)] at he'
      omega

private def total (r : ℕ) (U D B C : ℝ) :=
  4 * (3*U + B*3) + C * (4*D+1) + cost r

-- Raise z to at least half the common error power before using the block profile.
private theorem finish {i : I m} {j : Fin m} (hi : i.val = 1) (hm : 2700 ≤ 2*m)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ clockScale L β)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    {u e U D B C : ℝ} (hu : 0 < u) (he : 0 < e) (hU : 0 < U) (hD : 0 < D)
    (hC : 0 < C) (hB : (∫ w, Auxiliary662.model (pair i) w ∂omegaMeasure) ≤ B)
    (hM : Mass L β i) (hS : Scalar L β i (Auxiliary170.odd j) (U * flowLambda L β ^ u))
    (hT : Compare L β i (Auxiliary170.odd j) (U * flowLambda L β ^ u))
    (hblock : Block L β (D * flowLambda L β ^ e)) (htrace : Trace L β i j C)
    {z : ℝ} (hz : Small z) (k : E) (hk : ‖k‖ * corrLength L β ≤ 1) :
    ‖gen L β i (Auxiliary170.odd j) z k - (target (2*m) (corrLength L β • k) z : ℂ)‖ ≤
      total (2*m) U D B C * flowLambda L β ^ Auxiliary727.power u e := by
  
  let r := flowLambda L β ^ Auxiliary727.power u e
  have hr : 0 < r := Real.rpow_pos_of_pos hl _
  have hr1 : r ≤ 1 := Real.rpow_le_one hl.le hl1 (by unfold Auxiliary727.power; positivity)
  have shrink {b : ℝ} (h : Auxiliary727.power u e ≤ b) : flowLambda L β ^ b ≤ r :=
    Real.rpow_le_rpow_of_exponent_ge hl hl1 h
  have hcube : flowLambda L β ^ e ≤ r^3 := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hl.le]
    apply Real.rpow_le_rpow_of_exponent_ge hl hl1
    have hle : Auxiliary727.power u e ≤ e/3 := (min_le_right _ _).trans (min_le_left _ _)
    push_cast
    linarith
  have hcut : D * flowLambda L β ^ e ≤ (4 * D * r) * (r/2)^2 :=
    (mul_le_mul_of_nonneg_left hcube hD.le).trans_eq (by ring)
  let y := max z (r/2)
  have hy : Small y := ⟨hz.1.trans (le_max_left _ _), max_le hz.2 (by linarith)⟩
  have hzy : |z-y| ≤ r := by
    rw [abs_le]; unfold y; rw [max_def]; split <;> constructor <;> linarith [hz.1]
  have hε : 0 ≤ 4 * D * r := by positivity
  have h₁ := compare_gap (by intro h; rw [h] at hi; exact Nat.zero_ne_one hi : i ≠ 0) hb hM hn hS hT hB hz hy (le_max_left _ _) hzy k
  have h₂ := htrace k hk y hy _ hε (Auxiliary727.diagonal hn hblock hε hcut (half_pos hr) hy
    (le_max_right _ _))
  have h₃ := target_gap (by omega : 4 ≤ 2*m) (corrLength L β • k) hy.1 hz.1
    (by rwa [abs_sub_comm] : |y-z| ≤ r)
  have tri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  refine (tri _ _ _).trans ((add_le_add h₁
    ((tri _ _ _).trans (add_le_add h₂ h₃))).trans ?_)
  change _ ≤ total (2*m) U D B C * r
  unfold total
  have h₄ := mul_le_mul_of_nonneg_left (shrink (min_le_left _ _)) hU.le
  have h₅ := mul_le_mul_of_nonneg_left
    (shrink ((min_le_right _ _).trans (min_le_right _ _))) hC.le
  linarith only [h₄,h₅]

private def singleRead (i p : I m) (n z : ℝ) (b : Contacts m → Labels i → ℝ≥0∞) :
    LabelledTest (.cycle m) (pair i) :=
  fun η _ ℓ v => b ℓ v * ENNReal.ofReal
    (∏ t : Fin 1, clockTest n z (distance (site p t) η ℓ))

private theorem make_law {i p : I m} {D : ℝ} (ha : ∀ a, pair i a ≤ 2)
    (H : ∀ z : ℝ, Small z →
      let g := ContactGraph.cycle m
      let model := fun w => (profilePsi w ^ (2*m) *
          ∏ a, clockMarkWeight ⟨pair i a, Nat.lt_succ_of_le (ha a)⟩ (profilePsi w)) *
        ∏ _ : Fin 1, clockRadialKernel z (profilePsi w)
      Integrable model omegaMeasure ∧
        |exposureG L β g (0 : I m) (pair i) (singleRead i p (clockScale L β) z (fun _ _ => 1)) -
          (∫ w, model w ∂omegaMeasure)| ≤ D ∧
        ∀ b : Contacts m → Labels i → ℝ≥0∞, (∀ ℓ v, b ℓ v ≤ 1) →
          let F := singleRead i p (clockScale L β) z b
          |exposureG L β g (0 : I m) (pair i) F - exposureIe L β g (0 : I m) (pair i) F| ≤ D) :
    Scalar L β i p D ∧ Compare L β i p D := by
  have he (z : ℝ) (b : Labels i → ℝ) :
      singleRead i p (clockScale L β) z (fun _ v => ENNReal.ofReal (b v)) =
        obs i p (clockScale L β) z b := by
    funext η A ℓ v
    unfold singleRead obs
    rw [Fintype.prod_unique]
    rfl
  constructor
  · intro z hz
    have he' := he z 1
    simp only [Pi.one_apply, ENNReal.ofReal_one] at he'
    have hm := Auxiliary662.model_eq (pair i) ha
    unfold Auxiliary727.radial
    rw [← hm]
    obtain ⟨h₁,h₂,_⟩ := H z hz
    rw [he'] at h₂
    exact ⟨h₁,h₂⟩
  · intro z hz b hb
    have h := (H z hz).2.2 (fun _ v => ENNReal.ofReal (b v))
      (fun _ v => ENNReal.ofReal_le_one.mpr (hb v).2)
    dsimp only at h
    rw [he] at h
    exact h

end
end TestedB
end Z6
