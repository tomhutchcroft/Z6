module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalOrder

import all Z6.Proofs.ClosingCycleWithShapeWeightBoundOnHistoryAux
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import all Z6.Proofs.DeletionLossAttachmentBounds
public import Z6.Proofs.ClusterGraphTruncationBoundsAux2
import Z6.Proofs.ClusterGraphTruncationBoundsAux
public import Z6.Proofs.OddFirstPathSmallNeighbourBoundaryAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.OddFirstPathLargeNeighbourBoundaryAux
import Z6.Proofs.OddFirstPathSmallNeighbourBoundaryAux

import all Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.OddFirstPathSmallNeighbourBoundary
import all Z6.Proofs.OddFirstLongCycleBoundaryBound
import Z6.Proofs.EvenOverlapBoundaryFormula
import Z6.Assembly.DeficitPositivity
import all Z6.Proofs.ResolvedTwoContactMassAndMarginal
/-!
# Bounds for graphs with one or two surplus contacts on a history
The positive lower bound on G makes the attachment exception empty for small j.
-/
public section
open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise
namespace Z6
namespace Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory
open Auxiliary2975.ClusterGraphTruncationBounds
open Auxiliary1205
variable {L : ℕ} {β : ℝ≥0}

private theorem tail_here (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hg1 : flowG L β ≤ 1) {x : ℝ} (hx : 1 ≤ x)
    (hxg : (flowG L β)⁻¹ ≤ x^3) {p n j : ℕ} (he : p+n = j)
    {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hv : avg L β (fun A => ENNReal.ofReal (Z L β A)^(2*j)) ≤ susceptibility L β * ENNReal.ofReal B)
    (hr : pair L β (fun A C => ENNReal.ofReal (Y L β A C)^(2*j)) ≤ susceptibility L β ^ 2 * ENNReal.ofReal R)
    :
    pair L β (Auxiliary1205.tail L β x n) ≤ ENNReal.ofReal (chiReal L β ^ 2 * ((B+(R+B)+2*(B+(1+1)+(R+B))) /
      (flowG L β * x^p))) := by
  let c := susceptibility L β
  let V (A) := ENNReal.ofReal (Z L β A)^(2*j)
  have hc : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hχ : ENNReal.ofReal (chiReal L β) = c := by rw [chiReal_coe,ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have h1 : ENNReal.ofReal (flowG L β) ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hg1
  have hU : pair L β (U L β j) ≤ c^2 * (ENNReal.ofReal R + ENNReal.ofReal B) := by
    unfold U; rw [Auxiliary1205.pair_add,mul_add]
    refine add_le_add hr ((second hL β V (by intros; simp only [V,Z,Finset.card_image_of_injective _ (add_left_injective _)])).trans ?_)
    rw [sq,mul_assoc]; exact mul_le_mul_right hv _
  have hd' : ENNReal.ofReal (flowG L β) * (c * avg L β (exc L β x j)) ≤
      c^2 * (ENNReal.ofReal B + (ENNReal.ofReal 1 + ENNReal.ofReal 1) + (ENNReal.ofReal R + ENNReal.ofReal B)) := by
    have he0 (A : Shape) : exc L β x j A = 0 := by
      refine ite_eq_right fun h => not_lt_of_ge ((max_le (Aux7_attachRate_le_inv_flowG hL hb 1 A).2
        (Aux7_attachRate_le_inv_flowG hL hb 2 A).2).trans hxg) h.2
    simp only [avg, he0, mul_zero, tsum_zero, zero_le]
  have hv' : ENNReal.ofReal (flowG L β) * (c * avg L β V + pair L β (U L β j)) ≤
      c^2 * (ENNReal.ofReal B + (ENNReal.ofReal R + ENNReal.ofReal B)) := by
    refine ((mul_le_mul_left h1 _).trans_eq (one_mul _)).trans ?_
    rw [mul_add (c^2),sq c,mul_assoc]; exact add_le_add (mul_le_mul_right hv _) (by simpa only [sq] using hU)
  have hx0 : 0 < x := by linarith
  rw [← mul_div_assoc, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hc.le,hχ, ENNReal.ofReal_mul hg.le,
    mul_comm _ (ENNReal.ofReal _ * _),mul_assoc]
  have hp : ENNReal.ofReal (x^p) * pair L β (Auxiliary1205.tail L β x n) ≤
      pair L β (fun A C => V A + U L β j A C + exc L β x j A + exc L β x j C) := by
    unfold pair; rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun A => ?_
    rw [mul_left_comm,← ENNReal.tsum_mul_left]; apply mul_le_mul_right
    exact tsum_le_tsum fun C => by rw [mul_left_comm]; exact mul_le_mul_right (tail_point (by linarith : 1 ≤ x) he A C) _
  rw [Auxiliary1205.pair_add,Auxiliary1205.pair_add,Auxiliary1205.pair_add] at hp
  have hexc := second hL β (exc L β x j) (by
    intro A z
    have ha : D L β x (A.image (· + z)) ↔ D L β x A := by simp only [D,attachRate_translate,Z,Finset.card_image_of_injective _ (add_left_injective z)]
    simp only [exc,ha])
  refine (mul_le_mul_right (hp.trans (add_le_add (add_le_add
    (add_le_add (first hL β V) le_rfl) (first hL β (exc L β x j))) hexc)) _).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add (add_le_add hv' hd') hd').trans_eq ?_
  repeat' first | rw [ENNReal.ofReal_add (by positivity) (by positivity)] | rw [ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]; ring

private theorem graph_exception (s : ℕ) (hs : 0 < s) (γ c C : ℝ)
    (hγ : 0 < γ) (hc : 0 < c) (hC : 0 < C) (M : ℕ → ℝ) :
    ∃ J : ℕ, ∃ D > (0 : ℝ), ∀ {L : ℕ}, 1 ≤ L → ∀ {β : ℝ≥0},
    (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) →
    let l := flowLambda L β
    let G := flowG L β
    0 < l → l ≤ 1 → c ≤ G → G ≤ 1 → flowV L β ≤ C → c⁻¹ ≤ (l ^ (-γ)) ^ 3 →
    (∀ k : ℕ, 1 ≤ k → k ≤ J →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ M k) →
    ∀ {v : ℕ} (u w : Fin s → Fin v), (∀ e, u e ≠ w e) → connectedAt (contact u w) →
    ∀ (a : Fin v → ℕ), ∑ i, a i = 2 → ∀ r,
    let g := contact u w
    exposureG L β g r a (withCutoff L β g a γ
      (fun _ A _ _ => if exception g L β γ A then 1 else 0)) ≤ D * l ^ ((1:ℝ)+2) := by
  obtain ⟨p,hp⟩ := exists_nat_ge ((1+2+(γ+1)*((s:ℝ)+1))/γ)
  let n := p+(2+(s-1))
  have hn : 1 ≤ n := by unfold n; omega
  obtain ⟨K,hK,hscore⟩ := pair_score n hn
  let B := 1 + |M (n+1)| + |M (2*n+1)|
  let D := Real.sqrt C / c
  let R := K * B * D^(2*n)
  let W := B+(R+B)+2*(B+(1+1)+(R+B))
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 < R := by unfold R; positivity
  have hW : 0 < W := by unfold W; positivity
  refine ⟨2*n+1, s*W/c^(s+1), by positivity, ?_⟩
  intro L hL β hb hβ l G hl hl1 hg hg1 hV hxg hm v u w hloop hconn a ha r g
  let x := l ^ (-γ)
  have hx : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by linarith)
  have hG := hc.trans_le hg
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hscale : zetaReal L β ≤ (D * (G * chiReal L β))^2 := by
    refine ((div_le_iff₀ (by positivity)).mp hV).trans ?_
    rw [← Real.sq_sqrt hC.le, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hχ.le
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have rate := rate_moment hL hb hG hD hK hB hscale n (hscore hL hβ hb)
    ((hm (n+1) (by omega) (by omega)).trans
      ((le_abs_self _).trans (by unfold B; linarith [abs_nonneg (M (2*n+1))])))
  have hv : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^(2*n)) ≤
      ENNReal.ofReal B := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hb]
    exact ENNReal.ofReal_le_ofReal ((hm (2*n+1) (by omega) le_rfl).trans
      ((le_abs_self _).trans (by unfold B; linarith [abs_nonneg (M (n+1))])))
  have ht := tail_here hL hb hG hg1 hx ((inv_anti₀ hc hg).trans
    hxg) (show p+((∑ i, a i)+(s-1)) = n by rw [ha])
    hB hR (avg_vol hb hv) rate
  refine le_trans ?_ (Auxiliary1205.absorb hl hl1 hc ((mul_le_of_le_one_right hc.le hl1).trans hg)
    hW ((div_le_iff₀ hγ).mp hp))
  refine le_trans (le_of_eq ?_) (graph_bound (γ := γ) hL hb hG hg1 hl hx hs hloop hconn a ha.ge r
    (H := W/(G*x^p)) (by positivity) ht)
  congr 2
  funext η A ℓ t
  split_ifs with h h' h' <;> first | rfl | exact (h' h).elim | exact (h h').elim

private theorem grow_here {γ : ℝ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hG : 0 < flowG L β) (A : Finset Auxiliary1205.Site)
    (h : good L β γ A) :
    (∑' y, ENNReal.ofReal (attachWeight L A y) *
      percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ)) := by
  have ha : A.Nonempty := by
    by_contra he
    have h0 := (Real.rpow_pos_of_pos hl γ).trans_le h.1
    rw [Auxiliary1205.normalized_finset, Finset.not_nonempty_iff_eq_empty.mp he] at h0
    simp at h0
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  refine (Auxiliary1205.unmarked hb hG hl γ A ha).trans (ENNReal.ofReal_le_ofReal ?_)
  have hz := (Real.rpow_pos_of_pos hl γ).trans_le h.1
  refine (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h.2.2) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2.1 (by positivity))
    (by positivity : 0 ≤ flowLambda L β ^ (-3*γ))).trans ?_
  rw [mul_assoc, mul_assoc, ← Real.rpow_add hl, ← Real.rpow_add hl]
  exact le_of_eq (by ring_nf)

theorem graph_history (s : ℕ) (hs : 0 < s) (γ c C : ℝ)
    (hγ : 0 < γ) (hc : 0 < c) (hC : 0 < C) (M : ℕ → ℝ) :
    ∃ J : ℕ, ∃ D > (0 : ℝ), ∀ {L : ℕ}, 1 ≤ L → ∀ {β : ℝ≥0},
    (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) →
    let l := flowLambda L β
    let G := flowG L β
    0 < l → l ≤ 1 → c ≤ G → G ≤ 1 → flowV L β ≤ C → c⁻¹ ≤ (l ^ (-γ)) ^ 3 →
    (∀ k : ℕ, 1 ≤ k → k ≤ J →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ M k) →
    ∀ (k : ℕ) (q R : ℝ), q ≤ 2 → 1 ≤ R →
    pairMass L β k ≤ ENNReal.ofReal (R * l ^ q) →
    ∀ {v : ℕ} (u w : Fin s → Fin v), (∀ e, u e ≠ w e) → connectedAt (contact u w) →
    v + (k + 1) ≤ s + 2 →
    ∀ (a : Fin v → ℕ), ∑ i, a i = 2 → ∀ r,
    let g := contact u w
    exposureG L β g r a (withCutoff L β g a γ fun _ _ _ _ => 1) ≤
      s * (D + R) * l ^ (q - 30 * s * γ) := by
  obtain ⟨J,D,hD,ht⟩ := graph_exception s hs γ c C hγ hc hC M
  refine ⟨J,D,hD,?_⟩
  intro L hL β hb hβ l G hl hl1 hg hg1 hV hxg hm k q R hq hR hp v u w loopless connected hk a ha root g
  specialize ht hL hb hβ hl hl1 hg hg1 hV hxg hm (v := v)
  have hflow := hc.trans_le hg
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hedge (A B : Finset (Fin 6 → ℤ)) (he :
      mergeRate L A B ≤ ENNReal.ofReal (G * chiReal L β * l ^ (-γ))) :
      mergeRate L A B ≤ ENNReal.ofReal (G * chiReal L β * l ^ (-5 * γ)) :=
    he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)) (by positivity)))
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hR' := zero_lt_one.trans_le hR
  have hpair : pairMass L β k ≤ ENNReal.ofReal (R * l ^ (q - (25 * s - 8) * γ)) :=
    hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (sub_le_self _
        (mul_nonneg (by linarith) hγ.le))) hR'.le))
  choose f hf hfix hcard using spanning u w loopless connected
  refine (rewire u w hs a root f hfix hf hb hflow γ).trans ?_
  rw [mul_assoc, show (s : ℝ) * ((D + R) * l ^ (q - 30 * s * γ)) =
    ∑ _ : Fin s, (D + R) * l ^ (q - 30 * s * γ) by simp]
  apply Finset.sum_le_sum
  intro e _
  let F := contact (u ∘ f e) (w ∘ f e)
  have hcore : core F L β γ (R * l ^ (q - (25 * s - 8) * γ)) := by
    let I : Finset (Fin s) := Finset.univ.filter fun j => f e j = e
    have hk' : k + 1 ≤ I.card := Nat.le_of_add_le_add_left (hk.trans (hcard e))
    refine parallel_core F (u e) (w e) (loopless e) hl hl1
      (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))) hγ I ?_ hk' hpair hflow hχ hedge
    intro j hj
    change Fin s at j
    have hj' : f e j = e := (Finset.mem_filter.mp (show j ∈ I from hj)).2
    exact congrArg (fun i => (u i, w i)) hj'
  apply exponent_step hl hl1 hγ zero_lt_one hD hq hR
  · rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl]
    exact le_of_eq (congrArg (l ^ ·) (by ring))
  exact core_transfer F rfl (hf e) root a (by change ∑ i, a i ≤ 4; omega) hb hγ hl hl1 hflow
    (grow_here hb hl hflow) hedge (ht _ _ (fun j => loopless _) (hf e) a ha)
    (mul_nonneg hR'.le (Real.rpow_nonneg hl.le _)) hcore

open Auxiliary1024 (Index block extra)
open Auxiliary164

noncomputable def nblocks (n : ℕ) : ℝ :=
  Fintype.card (Σ m : Fin (n+1), Fin n → Fin m.val)

theorem blocks_le (g : ContactGraph) : (Fintype.card (Index g) : ℝ) ≤ nblocks g.n := by
  let f : Index g → Σ m : Fin (g.n+1), Fin g.n → Fin m.val := fun b => ⟨b.1, b.2.val⟩
  have h : Function.Injective f := by
    rintro ⟨i,⟨a,h⟩⟩ ⟨j,⟨b,k⟩⟩ hij
    simp only [f, Sigma.mk.injEq] at hij
    obtain ⟨rfl, h⟩ := hij
    cases h
    rfl
  unfold nblocks
  exact_mod_cast Fintype.card_le_of_injective f h

theorem blocks {g : ContactGraph} {γ D : ℝ} {k : ℕ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : connectedAt g) (ho : ∀ e, g.odd (g.ends e).1 ≠ g.odd (g.ends e).2)
    (hk : g.n + (k + 1) ≤ g.m + 2)
    (a : Fin g.n → ℕ) (ha : ∑ i, a i = 2) (r : Fin g.n)
    (h : ∀ {v : ℕ} (u w : Fin g.m → Fin v), (∀ e, u e ≠ w e) → connectedAt (contact u w) →
      v + (k + 1) ≤ g.m + 2 →
      ∀ (d : Fin v → ℕ), ∑ i, d i = 2 → ∀ t,
      let p := contact u w
      exposureG L β p t d (withCutoff L β p d γ fun _ _ _ _ => 1) ≤ D)
    (b : Index g) :
    block L β g r a γ b < ⊤ ∧ (block L β g r a γ b).toReal / cycleUnitT L β g.m ≤ D := by
  let u := fun i => b.2.val (g.ends i).1
  let w := fun i => b.2.val (g.ends i).2
  have hl : ∀ i, u i ≠ w i := fun i he => ho i (b.2.property.2 _ _ he)
  have hconn : connectedAt (contact u w) := by
    intro i j
    obtain ⟨x, rfl⟩ := b.2.property.1 i
    obtain ⟨y, rfl⟩ := b.2.property.1 j
    refine Relation.ReflTransGen.lift b.2.val ?_ x y (hc x y)
    rintro i j ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨e, Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨e, Or.inr ⟨rfl,rfl⟩⟩
  let p := contact u w
  let d := Auxiliary1024.marks g b a
  have hd : ∑ i, d i = 2 := (Finset.sum_fiberwise Finset.univ b.2.val a).trans ha
  have hv := Fintype.card_le_of_surjective _ b.2.property.1
  rw [Fintype.card_fin, Fintype.card_fin] at hv
  let t := b.2.val r
  constructor
  · refine lt_of_le_of_lt ?_ (Auxiliary164.raw_finite hb p t d hconn
      (fun ω A => (∀ i, (A i : Set Auxiliary1024.Site) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) Finset.univ
      (fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩))
    refine exposure_mono L β p t _ _ d (withCutoff L β p d γ fun _ _ _ _ => 1) _ ?_
    intro _ A _ _
    exact mul_le_one' (cutoffWeight_le_one L β p γ A) le_rfl
  · have hg := h u w hl hconn (by omega) d hd t
    have hu : exposureUnit L β p d = cycleUnitT L β g.m := by
      change (if false then _ else cycleUnitT L β g.m) * zetaReal L β ^ (((∑ i, d i : ℕ) : ℤ) - 2) = _
      simp [hd]
    change (block L β g r a γ b).toReal / exposureUnit L β p d ≤ D at hg
    rwa [hu] at hg

/-- All parity identifications after one more contact. The bound is uniform
over the indices and over the two mark locations. -/
def Charges (L : ℕ) (β : ℝ≥0) (s k : ℕ) (γ D : ℝ) : Prop :=
  ∀ (g : ContactGraph), g.m = s → connectedAt g →
    (∀ e, g.odd (g.ends e).1 ≠ g.odd (g.ends e).2) →
    g.n + (k + 1) ≤ s + 2 →
    ∀ (a : Fin g.n → ℕ), ∑ i, a i = 2 → ∀ r,
    (∀ b, block L β g r a γ b < ⊤) ∧
    (∑ b, (block L β g r a γ b).toReal) ≤ nblocks g.n * D * cycleUnitT L β s

theorem charge_est {s k : ℕ} {γ D : ℝ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hD : 0 ≤ D)
    (h : ∀ {v : ℕ} (u w : Fin s → Fin v), (∀ e, u e ≠ w e) → connectedAt (contact u w) →
      v + (k + 1) ≤ s + 2 →
      ∀ (d : Fin v → ℕ), ∑ i, d i = 2 → ∀ t,
      let p := contact u w
      exposureG L β p t d (withCutoff L β p d γ fun _ _ _ _ => 1) ≤ D) :
    Charges L β s k γ D := by
  intro g he hc ho hk a ha r
  subst s
  have hh := blocks hb hc ho hk a ha r @h
  refine ⟨fun b => (hh b).1, ?_⟩
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have ht : 0 < cycleUnitT L β g.m := by unfold cycleUnitT; positivity
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    fun b _ => (div_le_iff₀ ht).mp (hh b).2) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (blocks_le g) hD) ht.le

theorem extra_conn (g : ContactGraph) (H E : Fin g.n) (hc : connectedAt g) :
    connectedAt (extra g H E) := by
  intro i j
  refine Relation.ReflTransGen.lift id ?_ i j (hc i j)
  rintro x y ⟨e,he⟩
  exact ⟨e.succ, by simpa only [extra, Fin.cons_succ, id_eq] using he⟩

theorem extra_odd (g : ContactGraph) (H E : Fin g.n)
    (hH : g.odd H = true) (hE : g.odd E = false)
    (ho : ∀ e, g.odd (g.ends e).1 ≠ g.odd (g.ends e).2) :
    ∀ e, (extra g H E).odd ((extra g H E).ends e).1 ≠
      (extra g H E).odd ((extra g H E).ends e).2 := by
  intro i
  change Fin (g.m+1) at i
  cases i using Fin.cases with
  | zero => simp [extra,hH,hE]
  | succ i => simpa only [extra, Fin.cons_succ] using ho i

open Auxiliary1024 (PathG LeafG psi)
open Auxiliary1033 (Shapes F J)

private theorem low_path {t : ℕ} {γ cap B D : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (ht : 1 ≤ t)
    (hB : 0 ≤ B) (hM : ∀ U z, ENNReal.ofReal cap * percolationMeasure L β
      {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤ ENNReal.ofReal B)
    (hD : Charges L β (t+1) 1 γ D)
    (a : Fin (t+2) → ℕ) (ha : ∑ i, a i = 2) (ha0 : a (Fin.last (t+1)) = 0)
    (r O E' : Fin (t+2)) :
    let p := PathG t true
    let E := Fin.last (t+1)
    p.odd E = false → p.odd O = true → p.odd E' = false → E' ≠ E →
    exposureSum L β p r (joLaw p) (joEta p) a
      (withCutoff L β p a γ fun _ A _ _ =>
        psi L β cap (E.succAbove (Fin.last t)) O E E' A) ≤
      ENNReal.ofReal ((β : ℝ) * B * (nblocks (t+1) * D * cycleUnitT L β (t+1))) := by
  intro p E hE hO hE' hne
  obtain ⟨o,ho⟩ := (Fin.exists_succAbove_eq (show O ≠ E from fun he => by
    rw [he,hE] at hO; contradiction))
  obtain ⟨d,hd⟩ := Fin.exists_succAbove_eq hne
  rw [← ho, ← hd]
  let b := a ∘ E.succAbove
  let q := ContactGraph.path t true
  have hb' : ∑ i, b i = 2 := by
    rw [Fin.sum_univ_succAbove a E, ha0, zero_add] at ha
    exact ha
  obtain ⟨hodd,hprod⟩ := Auxiliary1024.leaf_last L t true
  have hodd' : q.odd o = true := (hodd o).trans ((congrArg p.odd ho).trans hO)
  have heven : q.odd d = false := (hodd d).trans ((congrArg p.odd hd).trans hE')
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := β) (by simpa using hb))
  have hchain := Auxiliary1024.main_chain (c := true) (c' := true) hb ht E o d (Fin.last t)
    hE hodd hodd' a b (fun _ => rfl) ha0 hprod γ cap _ hz hM r
  obtain ⟨hf,hcost⟩ := hD (LeafG t true o d) rfl
    (extra_conn q o d (conn_of_hg q (.inr ⟨t,true,rfl⟩)))
    (Auxiliary1024.bipartite (t := t) (true,o,d) ⟨hodd',heven⟩) (by exact le_rfl) b hb' o
  refine hchain.trans ?_
  have hfin : (∑ i, block L β (LeafG t true o d) o b γ i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => (hf i).ne
  have he := ENNReal.ofReal_toReal hfin
  rw [ENNReal.toReal_sum (fun i _ => (hf i).ne)] at he
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (he.symm.le.trans (ENNReal.ofReal_le_ofReal hcost)) _

open Auxiliary1033 in
private theorem cut_point {p g : ContactGraph} {γ cap : ℝ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (σ : Fin p.n ≃ Fin g.n) (hσ : ∀ i, g.odd (σ i) = p.odd i)
    (r : Fin p.n) (a : Fin g.n → ℕ) (B H : Fin g.n)
    (hprod : ∀ A : Shapes g,
      (∏ i, mergeRate L (A (g.ends i).1) (A (g.ends i).2)) =
        mergeRate L (A B) (A H) *
          ∏ i, mergeRate L (A (σ (p.ends i).1)) (A (σ (p.ends i).2)))
    (f : Test g) (u : Test p)
    (h : ∀ A, f A ≤ (if (mergeRate L (A B) (A H)).toReal ≤ cap then u (A ∘ σ) else 0)) :
    exposureSum L β g (σ r) (joLaw g) (joEta g) a (withCutoff L β g a γ fun _ A _ _ => f A) ≤
      ENNReal.ofReal cap * exposureSum L β p r (joLaw p) (joEta p) (a ∘ σ)
        (withCutoff L β p (a ∘ σ) γ fun _ A _ _ => u A) := by
  rw [Auxiliary1033.raw_eq hb, Auxiliary1033.raw_eq hb, mul_left_comm, show ∑ i, (a ∘ σ) i = ∑ i, a i from σ.sum_comp a]
  apply mul_le_mul_right
  let ρ : Shapes p ≃ Shapes g := Equiv.piCongrLeft (fun _ => Finset Auxiliary1033.X) σ
  have hr (A : Shapes g) : ρ.symm A = A ∘ σ := by ext i; rfl
  unfold Auxiliary1033.mass
  conv_rhs => rw [← ρ.symm.tsum_eq]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [hr]
  have hm : Auxiliary1033.marks L β g a A = Auxiliary1033.marks L β p (a ∘ σ) (A ∘ σ) :=
    (σ.prod_comp (fun i => normalizedVolume L β (A i) ^ a i)).symm
  specialize h A
  split at h
  next hs =>
    have hw : mergeRate L (A B) (A H) ≤ ENNReal.ofReal cap := by
      rw [← ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L _ _).ne]
      exact ENNReal.ofReal_le_ofReal hs
    simp only [Auxiliary1033.row, Auxiliary1033.base, hprod A, Auxiliary1033.prob_relabel (g := g) (p := p) σ hσ A,
      Auxiliary1033.cutoff_relabel (g := g) (p := p) σ A, hm, Function.comp_apply]
    grw [hw, h]
    exact le_of_eq (by ac_rfl)
  next => simp [Auxiliary1033.row, le_bot_iff.mp h]

private theorem high_here {m : ℕ} {γ cap D : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hl : 0 < flowLambda L β)
    (hc : 0 < cap) (hd : Charges L β (2*m+1) 2 γ D)
    (r E H : Fin (2*m)) (a : Fin (2*m) → ℕ) (ha : ∑ i, a i = 2) :
    let g := ContactGraph.cycle m
    g.odd H = true → g.odd E = false →
    J L β γ g r a (fun A => if cap < (mergeRate L (A H) (A E)).toReal then 1 else 0) ≤
      cap⁻¹ * (nblocks (2*m) * D * cycleUnitT L β (2*m+1)) / cycleUnitU L β (2*m) := by
  intro g hH hE
  have hbi : ∀ i, g.odd (g.ends i).1 ≠ g.odd (g.ends i).2 := Auxiliary1033.cycle_bipartite m
  obtain ⟨hf,hb'⟩ := hd (extra g H E) rfl
    (extra_conn g H E (conn_of_hg g (.inl ⟨m,rfl⟩))) (extra_odd g H E hH hE hbi)
    le_rfl a ha H
  have hh := Auxiliary1023.large_compare (g := g) hb r H H E hH (fun i => ⟨i,Or.inl rfl⟩)
    a γ cap hc (fun _ => 1) (fun _ => le_rfl) hf
  refine hh.1.trans (hh.2.trans ?_)
  have hu : exposureUnit L β g a = cycleUnitU L β (2*m) := by
    have hx : ((∑ i, a i : ℕ) : ℤ) - 2 = 0 := by rw [ha]; norm_num
    unfold exposureUnit
    erw [hx, zpow_zero, mul_one]
    rfl
  erw [hu]
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by positivity))
    (by unfold cycleUnitU; positivity)

private theorem low_here {m t : ℕ} {γ cap B D : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hl : 0 < flowLambda L β)
    (ht : 1 ≤ t) (hn : t+2 = 2*m) (hc : 0 < cap)
    (hB : 0 ≤ B) (hM : ∀ U z, ENNReal.ofReal cap * percolationMeasure L β
      {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤ ENNReal.ofReal B)
    (hd : 0 ≤ D) (hD : Charges L β (t+1) 1 γ D)
    (r E H O E' : Fin (2*m)) (a : Fin (2*m) → ℕ) (ha : ∑ i, a i = 2) (ha0 : a E = 0) :
    let g := ContactGraph.cycle m
    g.odd E = false → g.odd O = true → g.odd E' = false → E' ≠ E →
    finRotate _ E = H →
    ∃ K : Fin (2*m), g.odd K = true ∧
    J L β γ g r a (fun A => if (mergeRate L (A H) (A E)).toReal ≤ cap then
      psi L β cap K O E E' A else 0) ≤
    cap * ((β:ℝ) * B * (nblocks (t+1) * D * cycleUnitT L β (t+1))) / cycleUnitU L β (2*m) := by
  intro g hE hO hE' hne hrot
  let p := PathG t true
  obtain ⟨σ,τ,h₀,h₁,hσ,hτ⟩ := Auxiliary1033.layout m (t+1) hn E H hE (.inl hrot)
  let i := Fin.last (t+1)
  let y := i.succAbove (Fin.last t)
  have hi : p.odd i = false := (hσ i).symm.trans ((congrArg g.odd h₁).trans hE)
  have hy : p.odd y = true := by
    simp only [p, PathG, ContactGraph.path, y, i, Fin.succAbove_last, Fin.val_castSucc,
      Fin.val_last]
    simp; omega
  refine ⟨σ y,(hσ _).trans hy,?_⟩
  let f := fun A : Shapes g => if (mergeRate L (A H) (A E)).toReal ≤ cap then
    psi L β cap (σ y) O E E' A else 0
  let u := psi L β cap y (σ.symm O) i (σ.symm E')
  let b := a ∘ σ
  have hb' : ∑ j, b j = 2 := (σ.sum_comp a).trans ha
  have hx (x) : p.odd (σ.symm x) = g.odd x :=
    (hσ _).symm.trans (congrArg g.odd (σ.apply_symm_apply x))
  have hu := low_path hb ht hB hM hD b hb' (by simp [b,h₁,ha0])
    (σ.symm r) (σ.symm O) (σ.symm E') hi ((hx _).trans hO) ((hx _).trans hE')
    (fun he => hne ((σ.apply_symm_apply E').symm.trans ((congrArg σ he).trans h₁)))
  have hh := cut_point (p := p) (g := g) (γ := γ) (cap := cap) hb σ hσ (σ.symm r) a E H
    (Auxiliary1033.cycle_prod E H σ τ h₀ h₁ hτ) f u (by
      intro A
      have hx : u (A ∘ σ) = psi L β cap (σ y) O E E' A := by
        change (if (mergeRate L (A (σ y)) (A (σ i))).toReal ≤ cap then
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A (σ (σ.symm O)))
            (A (σ i) ∩ A (σ (σ.symm E')))).toReal))) else 0) = _
        rw [σ.apply_symm_apply O, σ.apply_symm_apply E', show σ i = E from h₁]
        rfl
      erw [hx, Auxiliary45.mergeRate_symm L (A E) (A H)])
  erw [σ.apply_symm_apply r] at hh
  have hle := hh.trans (mul_le_mul_right hu _)
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have he : exposureUnit L β g a = cycleUnitU L β (2*m) := by
    have hx : ((∑ i, a i : ℕ) : ℤ) - 2 = 0 := by rw [ha]; norm_num
    unfold exposureUnit
    erw [hx, zpow_zero, mul_one]
    rfl
  unfold J exposureJo
  erw [he]
  refine div_le_div_of_nonneg_right ?_ (by unfold cycleUnitU; positivity)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal
    (by unfold nblocks cycleUnitT; positivity)]

/-- Split at both contacts of an unmarked even member of a boundary triple.
A high contact costs one insertion. Two low contacts allow a cut at one
and a Markov bound at the other, without moving either volume mark. -/
theorem boundary_cap {m t : ℕ} {γ cap B D W : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hl : 0 < flowLambda L β)
    (ht : 1 ≤ t) (hn : t+2 = 2*m) (hc : 0 < cap)
    (hB : 0 ≤ B) (hM : ∀ U z, ENNReal.ofReal cap * percolationMeasure L β
      {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤ ENNReal.ofReal B)
    (hd : 0 ≤ D) (hD : Charges L β (t+1) 1 γ D)
    (hw : 0 ≤ W) (hW : Charges L β (2*m+1) 2 γ W) (r : Fin (2*m)) :
    let g := ContactGraph.cycle m
    let a := markVector [r,r]
    let x := cap⁻¹ * (nblocks (2*m) * W * cycleUnitT L β (2*m+1)) / cycleUnitU L β (2*m)
    let y := cap * ((β:ℝ) * B * (nblocks (t+1) * D * cycleUnitT L β (t+1))) / cycleUnitU L β (2*m)
    boundaryError L β g r a γ ≤ g.n * (g.n * (g.n * (x + (x + y)))) := by
  intro g a x y
  have hg : ∃ k, g = ContactGraph.cycle k := ⟨m,rfl⟩
  have ha : ∑ i, a i = 2 := sum_markVector [r,r]
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hx : 0 ≤ x := by unfold x nblocks cycleUnitT cycleUnitU; positivity
  have hy : 0 ≤ y := by unfold y nblocks cycleUnitT cycleUnitU; positivity
  have aux (O E E' : Fin g.n) (hO : g.odd O = true) (hE : g.odd E = false)
      (hE' : g.odd E' = false) (hne : E' ≠ E) (he : E ≠ r) :
      J L β γ g r a (F L β g O E E') ≤ x + (x + y) := by
    let H := finRotate (2*m) E
    have hH : g.odd H = true := Bool.eq_true_of_not_eq_false fun h =>
      Auxiliary1033.cycle_bipartite m E (hE.trans h.symm)
    have ha0 : a E = 0 := by
      change List.count E ([r,r] : List (Fin (2*m))) = 0
      exact List.count_eq_zero_of_not_mem (by
        intro hn
        rcases List.mem_cons.mp hn with h | h
        · exact he h
        · exact he (List.mem_singleton.mp h))
    obtain ⟨K,hK,hlo⟩ := low_here hb hG hl ht hn hc hB hM hd hD r E H O E' a ha ha0
      hE hO hE' hne rfl
    let R (i : Fin g.n) (A : Shapes g) := (mergeRate L (A i) (A E)).toReal
    let v (i : Fin g.n) (A : Shapes g) : ℝ≥0∞ := if cap < R i A then 1 else 0
    let u (A : Shapes g) : ℝ≥0∞ := if R H A ≤ cap then psi L β cap K O E E' A else 0
    let d : Fin 3 → Shapes g → ℝ≥0∞ := ![v H, v K, u]
    have hu (A) : u A ≤ 1 := by
      unfold u psi
      split_ifs <;> first | exact zero_le_one | exact Auxiliary1033.damp_le β _
    have hv (i A) : v i A ≤ 1 := by unfold v; split <;> simp
    have hj := Auxiliary1470.J_le_sum hb hg r a (Γ := γ) (γ := γ) (fun _ => le_rfl)
      Finset.univ (F L β g O E E') d
      (by intro i _ A; fin_cases i; exact hv H A; exact hv K A; exact hu A)
      (by
        intro A
        rw [Fin.sum_univ_three]
        change F L β g O E E' A ≤ v H A + v K A + u A
        by_cases h : cap < R H A
        · exact (Auxiliary1033.damp_le β _).trans ((show 1 ≤ v H A by simp [v,h]).trans
            ((le_add_right le_rfl).trans (le_add_right le_rfl)))
        by_cases h' : cap < R K A
        · exact (Auxiliary1033.damp_le β _).trans ((show 1 ≤ v K A by simp [v,h']).trans
            ((le_add_left le_rfl).trans (le_add_right le_rfl)))
        refine le_trans ?_ (le_add_left le_rfl)
        unfold u psi
        rw [ite_eq_left (le_of_not_gt h), ite_eq_left (le_of_not_gt h')])
    rw [Fin.sum_univ_three] at hj
    rw [← add_assoc]
    exact hj.trans (add_le_add (add_le_add (high_here hb hG hl hc hW r E H a ha hH hE)
      (high_here hb hG hl hc hW r E K a ha hK hE)) hlo)
  refine Auxiliary1470.boundary_of_triples hb hg r a (Γ := γ) (fun _ => le_rfl)
    (fun A => (even_overlap_boundary_formula L g A).2.2.2) _ (by positivity) ?_
  intro O E E' hO hE hE' hne
  by_cases he : E = r
  · have h := aux O E' E hO hE' hE hne (he ▸ hne.symm)
    change J L β γ g r a (F L β g O E E') ≤ _
    have heq : F L β g O E E' = F L β g O E' E := by
      funext A
      simp only [F, Set.inter_comm]
    rw [heq]
    exact h
  exact aux O E E' hO hE hE' hne.symm he

private theorem pair_first {C j : ℝ} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hP : lossP L β < ⊤)
    (hp : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C*j) :
    pairMass L β 1 ≤ ENNReal.ofReal (C*j) := by
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hQ := (deficit_positivity hL hb).2.2.2.2.2.2.2.2
  have he := contact_marginal hG hχ (fun _ _ => 1)
  simp only [mul_one] at he
  simp only [pairMass, pow_one]
  refine he.symm.le.trans ?_
  change lossP L β / ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_toReal hP.ne, ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hQ) (by positivity)).trans hp)

private theorem markov_here {γ c δ : ℝ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hc : 0 < c) (hg : 0 < flowG L β)
    (hg1 : flowG L β ≤ 1) (hv : c ≤ flowV L β) (U : Finset Auxiliary1024.Site) (z : Auxiliary1024.Site) :
    let l := flowLambda L β
    ENNReal.ofReal (flowG L β * chiReal L β * l ^ δ) * percolationMeasure L β
      {ω | ENNReal.ofReal (l ^ γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤ ENNReal.ofReal (c⁻¹ * l ^ (δ-γ)) := by
  intro l
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := β) (by simpa using hb))
  let cap := flowG L β * chiReal L β * l ^ δ
  let τ := l ^ γ * zetaReal L β
  have hτ : 0 < τ := by unfold τ l; positivity
  have hcap : 0 < cap := by unfold cap l; positivity
  have hs := Auxiliary1024.susc_markov (L := L) (β := β) U z (ENNReal.ofReal τ)
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal, Real.toNNReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  rw [hχe] at hs
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right hs (ENNReal.ofReal (cap/τ))).trans ?_)
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hτ.ne']
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv' := (le_div_iff₀ (by positivity)).mp hv
  have hl' : 0 < l := hl
  unfold cap τ
  rw [Real.rpow_sub hl']
  field_simp
  nlinarith [mul_le_of_le_one_left (show 0 ≤ c * chiReal L β ^ 2 by positivity) hg1]

/-- Pointwise boundary estimate in cycle units for two coincident marks. -/
theorem boundary_history (m : ℕ) (hm : 4 ≤ 2*m) (γ c C : ℝ)
    (hγ : 0 < γ) (hc : 0 < c) (hC : 0 < C)
    (hγ' : 30 * ((2*m+1 : ℕ) : ℝ) * γ ≤ 1/2000) (M : ℕ → ℝ) :
    ∃ J : ℕ, ∃ B > (0:ℝ), ∀ {L : ℕ}, 1 ≤ L → ∀ {β : ℝ≥0},
    (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) → (β:ℝ) ≤ 2 →
    let l := flowLambda L β
    let G := flowG L β
    ∀ j : ℝ, 0 < j → c*j ≤ l → l ≤ 1 → c ≤ G → G ≤ 1 →
    c ≤ flowV L β → flowV L β ≤ C → c⁻¹ ≤ (l ^ (-γ)) ^ 3 →
    lossP L β < ⊤ → ((lossP L β).toReal + lossQ L β) / (G ^ 2 * chiReal L β ^ 3) ≤ C*j →
    pairMass L β 2 ≤ ENNReal.ofReal (C * j ^ (1+1/250:ℝ)) →
    (∀ k : ℕ, 1 ≤ k → k ≤ J →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ M k) →
    ∀ r : Fin (2*m), boundaryError L β (ContactGraph.cycle m) r (markVector [r,r]) γ ≤
      B * l ^ (1/1000:ℝ) := by
  let t := 2*m-2
  have ht : 1 ≤ t := by unfold t; omega
  have hn : t+2 = 2*m := by unfold t; omega
  obtain ⟨J₁,D,hD,hg₁⟩ := graph_history (t+1) (by omega) γ c C hγ hc hC M
  obtain ⟨J₂,W,hW,hg₂⟩ := graph_history (2*m+1) (by omega) γ c C hγ hc hC M
  let r₁ := 1 + C*c⁻¹
  let r₂ := 1 + C*(c⁻¹)^(1+1/250:ℝ)
  let d := ((t+1:ℕ):ℝ) * (D+r₁)
  let w := ((2*m+1:ℕ):ℝ) * (W+r₂)
  let X := nblocks (2*m) * w
  let Y := 2*c⁻¹*(nblocks (t+1)*d)
  let z : ℝ := (2*m:ℕ)
  have hd : 0 < d := by unfold d r₁; positivity
  have hw : 0 < w := by unfold w r₂; positivity
  have hx : 0 ≤ X := by unfold X nblocks; positivity
  have hy : 0 ≤ Y := by unfold Y nblocks; positivity
  have hz : 0 ≤ z := Nat.cast_nonneg _
  refine ⟨max J₁ J₂, 1+z*(z*(z*(X+(X+Y)))), by positivity, ?_⟩
  intro L hL β hb hβ hb2 l G j hj hlow hl1 hg hg1 hv hv' hxg hp hpq hp2 hM r
  have hl := (mul_pos hc hj).trans_le hlow
  have hG := hc.trans_le hg
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hjl : j ≤ c⁻¹ * l := by rwa [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  have hp1 := pair_first hL hb hG hp hpq
  have h₁ : pairMass L β 1 ≤ ENNReal.ofReal (r₁ * l ^ (1:ℝ)) := by
    rw [Real.rpow_one]
    refine hp1.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hjl hC.le).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl.le
  have h₂ : pairMass L β 2 ≤ ENNReal.ofReal (r₂ * l ^ (1+1/250:ℝ)) := by
    refine hp2.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hj.le hjl (by norm_num : (0:ℝ) ≤ 1+1/250)) hC.le).trans ?_))
    rw [Real.mul_rpow (by positivity) hl.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  let e := 1 - 30 * ((t+1:ℕ):ℝ) * γ
  let f := 1 + 1/250 - 30 * ((2*m+1:ℕ):ℝ) * γ
  have hD' : Charges L β (t+1) 1 γ (d * l ^ e) := by
    apply charge_est hb hG (by positivity)
    intro v
    exact hg₁ hL hb hβ hl hl1 hg hg1 hv' hxg
      (fun k hk hk' => hM k hk (hk'.trans (le_max_left _ _))) 1 1 r₁ (by norm_num)
      (le_add_of_nonneg_right (by positivity)) h₁
  have hW' : Charges L β (2*m+1) 2 γ (w * l ^ f) := by
    apply charge_est hb hG (by positivity)
    intro v
    exact hg₂ hL hb hβ hl hl1 hg hg1 hv' hxg
      (fun k hk hk' => hM k hk (hk'.trans (le_max_right _ _))) 2 _ r₂ (by norm_num)
      (le_add_of_nonneg_right (by positivity)) h₂
  let δ : ℝ := 1/1000
  let cap := G * chiReal L β * l ^ δ
  have hcap : 0 < cap := by unfold cap; positivity
  have H := boundary_cap hb hG hl ht hn hcap (by positivity : 0 ≤ c⁻¹ * l ^ (δ-γ))
    (markov_here hb hl hc hG hg1 hv) (by positivity) hD' (by positivity) hW' r
  refine H.trans ?_
  rw [add_mul 1]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [mul_assoc z, mul_assoc z, mul_assoc z, add_mul, add_mul]
  apply mul_le_mul_of_nonneg_left _ hz
  apply mul_le_mul_of_nonneg_left _ hz
  apply mul_le_mul_of_nonneg_left _ hz
  have hhigh : cap⁻¹ * (nblocks (2*m) * (w*l^f) * cycleUnitT L β (2*m+1)) /
      cycleUnitU L β (2*m) ≤ X * l ^ δ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (show δ ≤ f-δ-1 by unfold δ f; linarith)) hx)
    conv_rhs => rw [Real.rpow_sub hl (f-δ) 1, Real.rpow_sub hl f δ, Real.rpow_one]
    unfold cap X cycleUnitT cycleUnitU
    rw [pow_succ]
    change 0 < flowG L β at hG
    change 0 < flowLambda L β at hl
    unfold G l
    field_simp
  refine add_le_add hhigh (add_le_add hhigh ?_)
  have hs : 30 * ((t+1:ℕ):ℝ) * γ ≤ 1/2000 := le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (show t+1 ≤ 2*m+1 by omega))
      (by norm_num)) hγ.le) hγ'
  have hsmall : γ ≤ 1/2000 := le_trans (le_mul_of_one_le_left hγ.le
    (show 1 ≤ 30 * ((t+1:ℕ):ℝ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) t])) hs
  refine le_trans (le_of_eq ?_) (mul_le_mul (show (β:ℝ)*c⁻¹*(nblocks (t+1)*d) ≤ Y from
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 (by positivity))
      (by unfold nblocks; positivity))
    (Real.rpow_le_rpow_of_exponent_ge hl hl1
      (show δ ≤ δ+(δ-γ)+e-1 by unfold δ e; linarith)) (by positivity) hy)
  conv_rhs => rw [Real.rpow_sub hl _ 1, Real.rpow_add hl _ e, Real.rpow_add hl δ (δ-γ), Real.rpow_one]
  unfold cap cycleUnitT cycleUnitU
  rw [← hn, pow_succ _ (t+1)]
  unfold G l
  change 0 < flowG L β at hG
  change 0 < flowLambda L β at hl
  field_simp

end Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory
end Z6
