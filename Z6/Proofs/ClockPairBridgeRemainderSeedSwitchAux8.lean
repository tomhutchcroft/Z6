module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.PathSwitchingCollapseIdentityAux
public import Z6.Spatial.PivotalPathSwitchingAux
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux4
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux6
public import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux7
import all Z6.Proofs.PathSwitchingCollapseIdentityAux

/-! # The labelled count as one sum -/

public section

open Classical Filter MeasureTheory Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2986
namespace SeedSwitch
noncomputable section

theorem tsum_psi (q : ℕ) (g : Psi q → ℝ≥0∞) :
    ∑' ψ : Psi q, g ψ = ∑' b, ∑' c, ∑' x, ∑' y, ∑' x', ∑' y', ∑' A', ∑' p,
      g (b, c, x, y, x', y', A', p) := by
  rw [tsum_prod']
  refine tsum_congr fun b => ?_
  rw [tsum_prod']
  refine tsum_congr fun c => ?_
  rw [tsum_prod']
  refine tsum_congr fun x => ?_
  rw [tsum_prod']
  refine tsum_congr fun y => ?_
  rw [tsum_prod']
  refine tsum_congr fun x' => ?_
  rw [tsum_prod']
  refine tsum_congr fun y' => ?_
  rw [tsum_prod']

theorem inner_flat {L : ℕ} {n zz : ℝ} (hn : 0 < n) (hz : zz ≤ n) {q : ℕ} {ω : Bond → Bool}
    (hcount : ∀ (cfg : Bond → Bool) (x u y v : Site), (cluster cfg x).Finite →
      ∀ (W : Finset Bond → ℝ≥0∞), lhs2a q cfg x u y v W =
        ∑' E : Finset Bond, if E.card = q ∧ (E : Set Bond) ⊆ pairsW cfg x u y v then W E else 0)
    (hfin : ∀ x, (cluster ω x).Finite) {U : Finset Site} {b c x y : Site} (hb : b ∈ U) (hc : c ∈ U)
    (hx : x ∉ U) (hy : y ∉ U) :
    ENNReal.ofReal (interaction L (x - b) * interaction L (y - c)) *
        hint (fun N => ENNReal.ofReal (sx n zz q N)) x y ω * (U.card : ℝ≥0∞)⁻¹ =
      ∑' x', ∑' y', ∑' A', ∑' p,
        (if PsiCond ω U q (b, c, x, y, x', y', A', p) then
          PsiVal ω U L n zz q (b, c, x, y, x', y', A', p) else 0) := by
  rw [hint_eq hn hz ω x y hcount (hfin x)]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x' => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y' => ?_
  unfold lhs2a
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A' => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [PsiCond, PsiVal, hb, hc, hx, hy, not_false_eq_true, true_and, Set.indicator_apply,
    Set.mem_ofPred_eq]
  split_ifs <;> simp_all

theorem psiTerm_flat {L : ℕ} {n zz : ℝ} (hn : 0 < n) (hz : zz ≤ n) {q : ℕ} {ω : Bond → Bool}
    (hcount : ∀ (cfg : Bond → Bool) (x u y v : Site), (cluster cfg x).Finite →
      ∀ (W : Finset Bond → ℝ≥0∞), lhs2a q cfg x u y v W =
        ∑' E : Finset Bond, if E.card = q ∧ (E : Set Bond) ⊆ pairsW cfg x u y v then W E else 0)
    (hfin : ∀ x, (cluster ω x).Finite) (U : Finset Site) :
    psiTerm L (fun N => ENNReal.ofReal (sx n zz q N)) ω U =
      ∑' ψ : Psi q, if PsiCond ω U q ψ then PsiVal ω U L n zz q ψ else 0 := by
  rw [tsum_psi, tsum_eq_sum (s := U) (fun b hb => by
    simp only [PsiCond, hb, false_and, ite_false, tsum_zero])]
  unfold psiTerm
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [tsum_eq_sum (s := U) (fun c hc => by
    simp only [PsiCond, hc, false_and, and_false, ite_false, tsum_zero])]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← tsum_subtype_eq_of_support_subset (s := {x : Site | x ∉ U}) (f := fun x => ∑' y,
    ∑' x', ∑' y', ∑' A', ∑' p, if PsiCond ω U q (b, c, x, y, x', y', A', p) then
      PsiVal ω U L n zz q (b, c, x, y, x', y', A', p) else 0) (by
    intro x hx
    by_contra hxU
    apply hx
    have hxU' : x ∈ U := by simpa using hxU
    simp only [PsiCond, hxU', not_true_eq_false, false_and, and_false, ite_false, tsum_zero])]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← tsum_subtype_eq_of_support_subset (s := {y : Site | y ∉ U}) (f := fun y =>
    ∑' x', ∑' y', ∑' A', ∑' p, if PsiCond ω U q (b, c, x.val, y, x', y', A', p) then
      PsiVal ω U L n zz q (b, c, x.val, y, x', y', A', p) else 0) (by
    intro y hy
    by_contra hyU
    apply hy
    have hyU' : y ∈ U := by simpa using hyU
    simp only [PsiCond, hyU', not_true_eq_false, false_and, and_false, ite_false, tsum_zero])]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  exact inner_flat hn hz hcount hfin hb hc x.2 y.2

theorem Tint_eq_psi {L k q : ℕ} (hk : 2 * k = q + 2) (h16 : 16 ≤ q)
    {a : Fin (ContactGraph.cycle k).n → ℕ} (hm : Marks k q hk a)
    {r : Fin (ContactGraph.cycle k).n} (hr : r.val = 0) {ω : Bond → Bool}
    (hfin : ∀ x, (cluster ω x).Finite) (hrate : ∀ e, ω e = true → bondRate L e = entryJ L)
    {U : Finset Site} (hU : cluster ω 0 = (U : Set Site)) {n zz : ℝ}
    {F : LabelledTest (ContactGraph.cycle k) a} {j₀ : Fin (ContactGraph.cycle k).n}
    (hj₀ : j₀.val = 4)
    (hF : ∀ η A ℓ v, F η A ℓ v = ENNReal.ofReal (clockTest n zz
      (pivotalDist (η j₀) (ℓ ((finRotate (2 * k)).symm j₀)).2 (ℓ j₀).1))) :
    Tint L k r a F ω =
      ∑' ψ : Psi q, if PsiCond ω U q ψ then PsiVal ω U L n zz q ψ else 0 := by
  rw [Tint_eq_prod]
  symm
  have hT : ∀ z : TT k a, (if Tcond L k r a ω z.1 z.2.1 z.2.2.1 z.2.2.2 then
      Tval L k r a F ω z.1 z.2.1 z.2.2.1 z.2.2.2 else 0) ≠ 0 →
      Tcond L k r a ω z.1 z.2.1 z.2.2.1 z.2.2.2 := fun z hz => by
    by_contra h
    exact hz (by simp only [h, ↓reduceIte])
  refine tsum_eq_tsum_of_ne_zero_bij (fun z => decode hk a z.1) ?_ ?_ ?_
  · intro z z' h
    exact Subtype.ext (decode_inj hk hm hr (hT z.1 z.2) (hT z'.1 z'.2) h)
  · intro ψ hψ
    have hc : PsiCond ω U q ψ := by
      by_contra h
      exact hψ (by simp only [h, ↓reduceIte])
    obtain ⟨z, hz, hdz⟩ := exists_tcond hk (by omega) hm hr hrate hU hc
    have hv := value_eq hk h16 hm hr hfin hU hz hj₀ hF
    refine ⟨⟨z, ?_⟩, hdz⟩
    show (if Tcond L k r a ω z.1 z.2.1 z.2.2.1 z.2.2.2 then
      Tval L k r a F ω z.1 z.2.1 z.2.2.1 z.2.2.2 else 0) ≠ 0
    simp only [hz, ↓reduceIte]
    rw [hv, hdz]
    have : (if PsiCond ω U q ψ then PsiVal ω U L n zz q ψ else 0) ≠ 0 := hψ
    simpa only [hc, ↓reduceIte] using this
  · intro z
    have hz := hT z.1 z.2
    have hv := value_eq hk h16 hm hr hfin hU hz hj₀ hF
    simp only [psiCond_decode hk hm hr hU hz, hz, ↓reduceIte]
    rw [hv]

/-- The per-configuration identity between the switched integrand and the labelled count side. -/
theorem hB2_core {L k q : ℕ} (hk : 2 * k = q + 2) (h16 : 16 ≤ q)
    {a : Fin (ContactGraph.cycle k).n → ℕ} (hm : Marks k q hk a)
    {r : Fin (ContactGraph.cycle k).n} (hr : r.val = 0) {n zz : ℝ} (hn : 0 < n) (hz : zz ≤ n)
    {F : LabelledTest (ContactGraph.cycle k) a} {j₀ : Fin (ContactGraph.cycle k).n}
    (hj₀ : j₀.val = 4)
    (hF : ∀ η A ℓ v, F η A ℓ v = ENNReal.ofReal (clockTest n zz
      (pivotalDist (η j₀) (ℓ ((finRotate (2 * k)).symm j₀)).2 (ℓ j₀).1)))
    (hcount : ∀ (cfg : Bond → Bool) (x u y v : Site), (cluster cfg x).Finite →
      ∀ (W : Finset Bond → ℝ≥0∞), lhs2a q cfg x u y v W =
        ∑' E : Finset Bond, if E.card = q ∧ (E : Set Bond) ⊆ pairsW cfg x u y v then W E else 0)
    (ω : Bond → Bool) (hfin : ∀ x, (cluster ω x).Finite)
    (hrate : ∀ e, ω e = true → bondRate L e = entryJ L) :
    Tint L k r a F ω =
      finLift (psiTerm L (fun N => ENNReal.ofReal (sx n zz q N)) ω) (cluster ω 0) := by
  have hU : cluster ω 0 = ((hfin 0).toFinset : Set Site) := (Set.Finite.coe_toFinset _).symm
  rw [hU, finLift_coe, psiTerm_flat hn hz hcount hfin]
  exact Tint_eq_psi hk h16 hm hr hfin hrate hU hj₀ hF

end
end SeedSwitch
end Auxiliary2986
end Z6
