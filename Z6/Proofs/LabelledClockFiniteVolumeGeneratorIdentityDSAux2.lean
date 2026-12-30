module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux

/-!
# The box bracket and its raw intensity derivative

The box bracket `μ_n(φ)` of the statement depends on the intensity only through the box law, both
in the outer root-cluster average and in the deficit `g^F[f]`. Written with an abstract law (`Pf`
for probabilities, `Ef` for expectations), its derivative is the opening sum of the outer average
plus the average of the derivative of the deficit, whose two-point and disjoint-connection
probabilities are differentiated by the finite opening formula.
-/

open MeasureTheory
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open Z6.TreeWitnesses (Site)
open PercLib.Probability.FiniteProfile

/-- Two-point function off `U` for an abstract law. -/
def tauF (Pf : Set (Bond → Bool) → ℝ) (U : Finset Site) (x y : Site) : ℝ :=
  Pf {ω | y ∈ clusterOff U ω x}

/-- The disjoint-connection event of the deficit. -/
def disjEv (U : Finset Site) (x x' y y' : Site) : Set (Bond → Bool) :=
  {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x}

/-- The deficit `D^U` for an abstract law. -/
def DF (Pf : Set (Bond → Bool) → ℝ) (U : Finset Site) (x x' y y' : Site) : ℝ :=
  tauF Pf U x x' * tauF Pf U y y' - Pf (disjEv U x x' y y')

/-- Its derivative along a law with derivative `Pf'`. -/
def DF' (Pf Pf' : Set (Bond → Bool) → ℝ) (U : Finset Site) (x x' y y' : Site) : ℝ :=
  tauF Pf' U x x' * tauF Pf U y y' + tauF Pf U x x' * tauF Pf' U y y' -
    Pf' (disjEv U x x' y y')

open Classical in
/-- The vertex-resolved deficit `g^U[f](b,c)` for an abstract law. -/
def gF (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (U : Finset Site)
    (f : Site → ℂ) (b c : Site) : ℂ :=
  ∑ x ∈ box \ U, ∑ y ∈ box \ U,
    (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
      ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (DF Pf U x x' y y' : ℂ)

open Classical in
/-- The derivative of the deficit. -/
def gF' (L : ℕ) (box : Finset Site) (Pf Pf' : Set (Bond → Bool) → ℝ) (U : Finset Site)
    (f : Site → ℂ) (b c : Site) : ℂ :=
  ∑ x ∈ box \ U, ∑ y ∈ box \ U,
    (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
      ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (DF' Pf Pf' U x x' y y' : ℂ)

/-- The root-cluster observable of the bracket. -/
def rootObs (Ψ : (Bond → Bool) → Finset Site → ℂ) (r : Site) (ω : Bond → Bool) : ℂ :=
  finLift (Ψ ω) (cluster ω r) / (((cluster ω r).encard : ℝ≥0∞).toReal : ℂ)

/-- The labelled observable `∑_(b,c ∈ F) ψ(N(b,c)) g^F[f](b,c)`. -/
def labObs (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (ω : Bond → Bool) (F : Finset Site) : ℂ :=
  ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * gF L box Pf F f b c

/-- Its derivative. -/
def labObs' (L : ℕ) (box : Finset Site) (Pf Pf' : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (ω : Bond → Bool) (F : Finset Site) : ℂ :=
  ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * gF' L box Pf Pf' F f b c

open Classical in
/-- The box law with a real intensity. -/
def PR (L : ℕ) (box : Finset Site) (t : ℝ) (S : Set (Bond → Bool)) : ℝ :=
  ∑ η, weight (prof L box t) η * if ext box η ∈ S then 1 else 0

open Classical in
/-- Its intensity derivative (opening sum). -/
def PR' (L : ℕ) (box : Finset Site) (t : ℝ) (S : Set (Bond → Bool)) : ℝ :=
  ∑ η, weight (prof L box t) η * ∑ e, bondRate L e.1 *
    ((if ext box (force e true η) ∈ S then 1 else 0) - if ext box η ∈ S then 1 else 0)

theorem hasDerivAt_PR (L : ℕ) (box : Finset Site) (t : ℝ) (S : Set (Bond → Bool)) :
    HasDerivAt (fun s => PR L box s S) (PR' L box t S) t := by
  classical
  exact hasDerivAt_sum_weight_real L box t fun η => if ext box η ∈ S then 1 else 0

theorem hasDerivAt_DF {Pf : ℝ → Set (Bond → Bool) → ℝ} {Pf' : Set (Bond → Bool) → ℝ} {t : ℝ}
    (hP : ∀ S, HasDerivAt (fun s => Pf s S) (Pf' S) t) (U : Finset Site) (x x' y y' : Site) :
    HasDerivAt (fun s => DF (Pf s) U x x' y y') (DF' (Pf t) Pf' U x x' y y') t := by
  unfold DF DF' tauF
  exact ((hP _).mul (hP _)).sub (hP _)

theorem hasDerivAt_gF (L : ℕ) (box : Finset Site) {Pf : ℝ → Set (Bond → Bool) → ℝ}
    {Pf' : Set (Bond → Bool) → ℝ} {t : ℝ}
    (hP : ∀ S, HasDerivAt (fun s => Pf s S) (Pf' S) t) (U : Finset Site) (f : Site → ℂ)
    (b c : Site) :
    HasDerivAt (fun s => gF L box (Pf s) U f b c) (gF' L box (Pf t) Pf' U f b c) t := by
  unfold gF gF'
  refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
  refine HasDerivAt.const_mul _ ?_
  refine HasDerivAt.fun_sum fun x' _ => HasDerivAt.fun_sum fun y' _ => ?_
  exact ((hasDerivAt_DF hP U x x' y y').ofReal_comp).const_mul _

theorem hasDerivAt_labObs (L : ℕ) (box : Finset Site) {Pf : ℝ → Set (Bond → Bool) → ℝ}
    {Pf' : Set (Bond → Bool) → ℝ} {t : ℝ}
    (hP : ∀ S, HasDerivAt (fun s => Pf s S) (Pf' S) t) (f : Site → ℂ) (ψ : ℕ → ℂ)
    (ω : Bond → Bool) (F : Finset Site) :
    HasDerivAt (fun s => labObs L box (Pf s) f ψ ω F) (labObs' L box (Pf t) Pf' f ψ ω F) t := by
  unfold labObs labObs'
  exact HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ =>
    (hasDerivAt_gF L box hP F f b c).const_mul _

theorem hasDerivAt_rootObs {Ψ : ℝ → (Bond → Bool) → Finset Site → ℂ}
    {Ψ' : (Bond → Bool) → Finset Site → ℂ} {t : ℝ}
    (hΨ : ∀ ω A, HasDerivAt (fun s => Ψ s ω A) (Ψ' ω A) t) (r : Site) (ω : Bond → Bool) :
    HasDerivAt (fun s => rootObs (Ψ s) r ω) (rootObs Ψ' r ω) t := by
  unfold rootObs finLift
  by_cases h : (cluster ω r).Finite
  · simp only [h, ↓reduceDIte]
    exact (hΨ ω h.toFinset).div_const _
  · simp only [h, ↓reduceDIte, zero_div]
    exact hasDerivAt_const _ _

/-- Product rule for a finite box expectation of an intensity-dependent observable. -/
theorem hasDerivAt_sum_weight_dep (L : ℕ) (box : Finset Site) (t : ℝ)
    {c : ℝ → (boxBonds box → Bool) → ℂ} {c' : (boxBonds box → Bool) → ℂ}
    (hc : ∀ η, HasDerivAt (fun s => c s η) (c' η) t) :
    HasDerivAt (fun s => ∑ η, (weight (prof L box s) η : ℂ) * c s η)
      (∑ η, (weight (prof L box t) η : ℂ) *
        (∑ e, (bondRate L e.1 : ℂ) * (c t (force e true η) - c t η) + c' η)) t := by
  have hw : ∀ η : boxBonds box → Bool, ∃ w', HasDerivAt
      (fun s => (weight (prof L box s) η : ℂ)) w' t := by
    intro η
    have hq : ∀ e : boxBonds box, HasDerivAt (fun s => prof L box s e)
        (bondRate L e.1 * Real.exp (-t * bondRate L e.1)) t := by
      intro e
      have := ((hasDerivAt_id' t).neg.mul_const (bondRate L e.1)).exp.const_sub 1
      convert this using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)
    exact ⟨_, (weight_hasDerivAt (fun e s => prof L box s e) _ t hq η).ofReal_comp⟩
  choose w' hw' using hw
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun η _ => (hw' η).mul (hc η)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun η _ =>
    (hw' η).mul_const (c t η)
  have h3 := hasDerivAt_sum_weight L box t (c t)
  have hu := h2.unique h3
  refine h1.congr_deriv ?_
  rw [Finset.sum_add_distrib, hu, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun η _ => by ring

/-- The abstract box bracket. -/
def bracketF (box : Finset Site) (Ef : ((Bond → Bool) → ℂ) → ℂ)
    (Ψ : (Bond → Bool) → Finset Site → ℂ) : ℂ :=
  (box.card : ℂ)⁻¹ * ∑ r ∈ box, Ef fun ω => rootObs Ψ r ω

/-- The raw intensity derivative of the box bracket `μ_n(ψ)` at a real intensity `t`: the opening
sum of the outer average plus the average of the derivative of the deficit. -/
def dmu (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
  (box.card : ℂ)⁻¹ * ∑ r ∈ box, ∑ η, (weight (prof L box t) η : ℂ) *
    (∑ e, (bondRate L e.1 : ℂ) *
        (rootObs (labObs L box (PR L box t) f ψ) r (ext box (force e true η)) -
          rootObs (labObs L box (PR L box t) f ψ) r (ext box η)) +
      rootObs (labObs' L box (PR L box t) (PR' L box t) f ψ) r (ext box η))

theorem hasDerivAt_bracket (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) :
    HasDerivAt (fun s => bracketF box (Ex L box s) (labObs L box (PR L box s) f ψ))
      (dmu L box t f ψ) t := by
  unfold bracketF dmu Ex
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun r _ => ?_)
  exact hasDerivAt_sum_weight_dep L box t (c := fun s η =>
      rootObs (labObs L box (PR L box s) f ψ) r (ext box η))
    fun η => hasDerivAt_rootObs (fun ω A => hasDerivAt_labObs L box
      (fun S => hasDerivAt_PR L box t S) f ψ ω A) r (ext box η)

end Auxiliary2576
end Z6
