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

import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.OneContactWeightedPolynomialThreshold
import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Proofs.SmallClusterSeededCycleAndPathAux
import all Z6.Proofs.EndpointMarkedPathPivotalCutsAux
import Z6.Proofs.CycleLongStretchSmallPieceMassAux
import all Z6.Proofs.CycleLongStretchSmallPieceMass
import all Z6.Proofs.ClosingCycleWithShapeWeightBoundOnHistoryAux

/-!
# Small complementary clusters in the closing cycle

The short-gap path count applies to the two contact ends after translating the first end to the
origin.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory

open TreeWitnesses Auxiliary107

private theorem length_shift (ω : Bond → Bool) (u v x a : Site) (b : Finset Bond) :
    Auxiliary1028.len (shiftConfig a ω) (u+a) (v+a)
      (cluster (setBonds (b.map (bondTranslate a).toEmbedding) false (shiftConfig a ω)) (x+a)) =
    Auxiliary1028.len ω u v (cluster (setBonds b false ω) x) := by
  have he : setBonds (b.map (bondTranslate a).toEmbedding) false (shiftConfig a ω) =
      shiftConfig a (setBonds b false ω) := by
    funext e'
    obtain ⟨e,rfl⟩ := (bondTranslate a).surjective e'
    rw [shiftConfig_apply_bondTranslate]
    simp [setBonds, shiftConfig_apply_bondTranslate]
  rw [he]
  unfold Auxiliary1028.len
  symm
  apply Set.BijOn.ncard_eq (f := bondTranslate a)
  refine ⟨?_, (bondTranslate a).injective.injOn, ?_⟩
  · intro e h
    refine ⟨(Auxiliary631.pivotalBonds_shift a ω u v e).mpr h.1, ?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Sym2.mem_map.mp hy
    exact (add_mem_cluster_shiftConfig_iff _ _ _ _).mpr (h.2 z hz)
  · intro e' h
    obtain ⟨e,rfl⟩ := (bondTranslate a).surjective e'
    refine ⟨e, ⟨(Auxiliary631.pivotalBonds_shift a ω u v e).mp h.1, ?_⟩, rfl⟩
    exact fun z hz => (add_mem_cluster_shiftConfig_iff _ _ _ _).mp
      (h.2 _ ((Auxiliary631.mem_bondTranslate_val a e z).mpr hz))

private theorem short_count (L : ℕ) (β : ℝ≥0) {q : ℕ} (hq : 1 ≤ q) (m : ℕ)
    (t : ℝ) (ω : Bond → Bool) (u v : Site) (hv : v ∈ cluster ω u) :
    (Auxiliary1028.cutSet L β q t (· < 4*m+8) ω u v).ncard ≤
      (q + 1) * (4*m+8) * (pivotalDist ω u v + 1) ^ (q-1) := by
  let a := -u
  let σ := shiftConfig a ω
  let z := v+a
  have hu : u+a = 0 := add_neg_cancel _
  have hz : z ∈ cluster σ 0 := hu ▸ (add_mem_cluster_shiftConfig_iff a ω u v).mpr hv
  have hpiv (e) : bondTranslate a e ∈ pivotalBonds σ 0 z ↔ e ∈ pivotalBonds ω u v := by
    simpa only [hu] using Auxiliary631.pivotalBonds_shift a ω u v e
  have hd : pivotalDist ω u v = pivotalDist σ 0 z := by
    apply Set.BijOn.ncard_eq (f := bondTranslate a)
    refine ⟨fun e h => (hpiv e).mpr h, (bondTranslate a).injective.injOn, ?_⟩
    intro e' h
    obtain ⟨e,rfl⟩ := (bondTranslate a).surjective e'
    exact ⟨e,(hpiv e).mp h,rfl⟩
  obtain ⟨p,hp⟩ := (Auxiliary108.reachable_cluster.mpr hz).exists_isPath
  obtain ⟨R⟩ := Auxiliary1026.ranking hz p
  let T := {b ∈ Auxiliary1026.cuts q σ z | Auxiliary1026.shortPiece (4*m) σ z b}
  have ht : T.Finite := by
    apply (((pivotalBonds_finite hz).toFinset.powerset).finite_toSet).subset
    exact fun b hb => Finset.mem_powerset.mpr (fun _ he =>
      (Set.Finite.mem_toFinset (pivotalBonds_finite hz)).mpr (hb.1.2 he))
  rw [hd]
  refine le_trans ?_ (Auxiliary1026.short_bound hq (4*m) _)
  rw [← Auxiliary1026.Ranking.count R hp]
  let f := Finset.map (bondTranslate a).toEmbedding
  rw [← Set.ncard_image_of_injective _ (show Function.Injective f from Finset.map_injective _)]
  refine Set.ncard_le_ncard ?_ ht
  rintro _ ⟨b,⟨⟨hc,hs⟩,x,hx,_,hsmall⟩,rfl⟩
  refine ⟨⟨(Finset.card_map _).trans hc, ?_⟩, x+a, ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
    exact (hpiv d).mpr (hs hd)
  · rw [← hu]
    exact (add_mem_cluster_shiftConfig_iff _ _ _ _).mpr hx
  · have he := length_shift ω u v x a b
    rw [hu] at he
    exact he.trans_lt hsmall

open Auxiliary374 hiding Site Config

private theorem short_real {q m N k : ℕ} {n u : ℝ} (hq : 1 ≤ q) (hm : 8 ≤ m)
    (hn : 1 ≤ n) (hu : 0 < u) (hmu : m ≤ n*u)
    (hk : k ≤ (q+1)*(4*m+8)*(N+1)^(q-1)) :
    (k : ℝ) / n^q ≤ 5 * (q+1 : ℝ) * u * (1 + N/n)^(2*q) := by
  have hn' := zero_lt_one.trans_le hn
  have hm' : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (k:ℝ) ≤ (q+1:ℝ)*(4*m+8)*((N:ℝ)+1)^(q-1) := by exact_mod_cast hk
  calc
    _ ≤ (q+1:ℝ)*(5*(n*u))*((N:ℝ)+n)^(q-1)/n^q := by
      apply div_le_div_of_nonneg_right (hk'.trans _) (by positivity)
      gcongr
      linarith
    _ = 5 * (q+1:ℝ) * u * (1 + N/n)^(q-1) := by
      rw [show 1 + (N:ℝ)/n = (N+n)/n by field_simp; ring, div_pow,
        show n^q = n^(q-1) * n by rw [← pow_succ, Nat.sub_add_cancel hq]]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by simp; positivity) (by omega)

private theorem poly_dominates {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β)
    (hn : 0 < clockScale L β) (q : ℕ) (ω : Config) (A F : Set Site)
    (hF : F.Finite) (c y : Site) (hc : c ∈ F) :
    ENNReal.ofReal ((1 + (pivotalDist ω c y : ℝ) / clockScale L β) ^ q) ≤
      Auxiliary530.gfull L β 3 2 q q ω A F c y := by
  have hz : 0 < normalizedVolume L β F := by
    refine div_pos (ENNReal.toReal_pos ?_ ?_) hζ
    · simp [(show F.Nonempty from ⟨c,hc⟩).ne_empty]
    · exact ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hF)
  have ha : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hζ.le
  have hs : 0 ≤ finLift (shapeSpread L β) A := by
    unfold finLift
    split
    · exact Auxiliary530.shapeSpread_nonneg _ _ _
    · exact le_rfl
  have hw := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right ha) (n := 3))
    (one_le_pow₀ (le_add_of_nonneg_right hs) (n := 2))
  unfold Auxiliary530.gfull
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) ?_ q).trans
    (le_mul_of_one_le_left (by positivity) hw)
  rw [mul_add, mul_one]
  refine add_le_add (le_add_of_nonneg_right hz.le) ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hn (by positivity)]
  have hsq : Real.sqrt (normalizedVolume L β F) ≤ 1 + normalizedVolume L β F :=
    by nlinarith [Real.sq_sqrt hz.le]
  convert mul_le_mul_of_nonneg_left hsq (show (0:ℝ) ≤ (pivotalDist ω c y : ℝ) * clockScale L β by positivity) using 1 <;> ring

private theorem triangle_poly {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β)
    (hn : 0 < clockScale L β) (q : ℕ) (ω : Config) (A F : Set Site)
    (hF : F.Finite) (c d y : Site) (hc : c ∈ F) (hd : d ∈ F)
    (hdc : d ∈ cluster ω c) (hyc : y ∈ cluster ω c) :
    ENNReal.ofReal ((1 + (pivotalDist ω c d : ℝ) / clockScale L β) ^ q) ≤
      2 ^ q * (Auxiliary530.gfull L β 3 2 q q ω A F c y + Auxiliary530.gfull L β 3 2 q q ω A F d y) := by
  have ht := Auxiliary532.pivotalDist_triangle hdc hyc
  have hp := Auxiliary532.ofReal_poly_le (P := 1) (D := (pivotalDist ω c d : ℝ))
    (D₁ := (pivotalDist ω c y : ℝ)) (D₂ := (pivotalDist ω d y : ℝ)) q hn.le
    (by exact_mod_cast ht) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [one_mul] at hp
  exact hp.trans (mul_le_mul' le_rfl (add_le_add
    (poly_dominates hζ hn q ω A F hF c y hc) (poly_dominates hζ hn q ω A F hF d y hd)))

-- Separate the event contribution before applying the polynomial threshold.
private theorem long_real {q k N : ℕ} {n u : ℝ} (hn : 0 < n) (hu : 0 < u)
    (hk : k ≤ N ^ q) :
    (k : ℝ) / n ^ q ≤ u⁻¹ + u * (1 + N/n)^(2*q) := by
  have hk' : (k : ℝ) ≤ (N:ℝ) ^ q := by exact_mod_cast hk
  refine (div_le_div_of_nonneg_right hk' (pow_nonneg hn.le _)).trans ?_
  rw [← div_pow, mul_comm 2 q, pow_mul]
  let z := (1 + (N:ℝ)/n)^q
  have hz : ((N:ℝ)/n)^q ≤ z := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) q
  refine hz.trans ?_
  change z ≤ u⁻¹ + u * z ^ 2
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add, mul_inv_cancel₀ hu.ne']
  nlinarith [sq_nonneg (u*z - 1)]

private theorem counted_eq {L : ℕ} {β : ℝ≥0} (q : ℕ)
    (hn : 0 < clockScale L β) (t : ℝ) (R : ℕ → Prop) :
    Auxiliary1028.mass L β q t R 0 =
      two L β (fun ω _ _ c d => ENNReal.ofReal
        (((Auxiliary1028.cutSet L β q t R ω c d).ncard : ℝ) / clockScale L β ^ q)) /
        ENNReal.ofReal (flowLambda L β) := by
  simp only [ENNReal.ofReal_div_of_pos (pow_pos hn q), ENNReal.ofReal_natCast]
  rw [two_div L β _ _ (ENNReal.ofReal_pos.mpr (pow_pos hn _)).ne']
  unfold Auxiliary1028.mass
  rw [show Auxiliary1028.nChi L β = clockScale L β from rfl, mul_comm (flowLambda L β),
    ENNReal.ofReal_mul (pow_pos hn _).le]
  unfold Auxiliary1017.contactSum
  simp only [two, Auxiliary1028.counted, Auxiliary1028.vol, pow_zero, ENNReal.ofReal_one, mul_one,
    div_eq_mul_inv, ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top), mul_assoc]

private theorem cut_kernel {L q m : ℕ} {β : ℝ≥0} {u t : ℝ}
    (hq : 1 ≤ q) (hm : 8 ≤ m) (hu : 0 < u) (hn : 1 ≤ clockScale L β)
    (hmu : m ≤ clockScale L β * u) (hζ : 0 < zetaReal L β)
    (e : Config → Site → Site → ℝ≥0∞)
    (heq : 2 ≤ t * zetaReal L β → e = eventWeight m (t * zetaReal L β))
    (R : ℕ → Prop) (hR : R = (· < 4*m+8) ∨ R = (4*m+8 ≤ ·))
    (ω : Config) (hf : ∀ x, (cluster ω x).Finite) (A F : Set Site)
    (hF : F ∈ clusters ω) (c d y : Site) (hc : c ∈ F) (hd : d ∈ F) (hy : y ∈ F) :
    let g := Auxiliary530.gfull L β 3 2 (2*q) (2*q)
    let w := fun z => ENNReal.ofReal u⁻¹ * e ω z y +
      ENNReal.ofReal (5 * (q+1 : ℝ) * u) * g ω A F z y
    ENNReal.ofReal (((Auxiliary1028.cutSet L β q t R ω c d).ncard : ℝ) / clockScale L β ^ q) ≤
      2 ^ (2*q) * (w c + w d) := by
  intro g w
  have hu' := zero_lt_one.trans_le hn
  obtain ⟨x,rfl⟩ := hF
  have hcx := (mem_cluster_comm _ _ _).mp hc
  have hv := Auxiliary532.cl_trans hcx hd
  have hw := Auxiliary532.cl_trans hcx hy
  let a := 5 * (q+1 : ℝ) * u
  have ha : u ≤ a := by unfold a; nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have ha' := hu.trans_le ha
  have hp := triangle_poly hζ hu' (2*q) ω A _ (hf x) c d y hc hd hv hw
  dsimp only [w]
  rw [add_add_add_comm, mul_add, ← mul_add (ENNReal.ofReal (5 * (q+1 : ℝ) * u)), mul_left_comm (2 ^ (2*q) : ℝ≥0∞) (ENNReal.ofReal (5 * (q+1 : ℝ) * u))]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl hp))
  rw [← ENNReal.ofReal_mul ha'.le]
  rcases hR with rfl | rfl
  · exact (ENNReal.ofReal_le_ofReal (short_real hq hm hn hu hmu
      (short_count L β hq m t ω c d hv))).trans le_add_self
  · by_cases he : (goodCuts L β q m t ω c d).Nonempty
    · obtain ⟨hr, he'⟩ := goodCuts_stretch hv hw (by omega) hζ hf he
      rw [heq hr]
      refine (ENNReal.ofReal_le_ofReal (long_real hu' hu
        (goodCuts_card_le L β q m t ω hv))).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (by positivity)))
      refine le_trans ?_ (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num)))
      rcases he' with h | h
      · simpa only [eventWeight, ite_eq_left h, mul_one] using
          (show ENNReal.ofReal u⁻¹ ≤ ENNReal.ofReal u⁻¹ +
            ENNReal.ofReal u⁻¹ * eventWeight m (t * zetaReal L β) ω d y from le_self_add)
      · simp only [eventWeight, ite_eq_left h, mul_one]
        exact le_add_self
    · have hzero : Auxiliary1028.cutSet L β q t (4*m+8 ≤ ·) ω c d = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp he
      simp [hzero]

private theorem one_smaller (L : ℕ) (β : ℝ≥0) (f g : Auxiliary374.Test)
    (h : ∀ ω A F c y, f ω A F c y ≤ g ω A F c y) :
    one L β f ≤ one L β g := Auxiliary531.one_mono L β _ f g h

private theorem one_scale (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (ha : a ≠ ⊤) (f : Auxiliary374.Test) :
    one L β (fun ω A F c y => a * f ω A F c y) ≤ a * one L β f :=
  Auxiliary531.one_scal L β _ a ha f

private theorem one_kernel {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (e : Config → Site → Site → ℝ≥0∞)
    (he : ∀ ω c y, e ω c y ≤ 1) (he' : ∀ c y, Measurable fun ω => e ω c y)
    (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb' : b ≠ ⊤) (g : Auxiliary374.Test) :
    one L β (fun ω A F c y => rate L β A F * (a * e ω c y + b * g ω A F c y)) ≤
    a * (one L β (fun _ A F _ _ => rate L β A F ^ 2) +
      one L β (fun ω _ _ c y => e ω c y)) +
    b * one L β (fun ω A F c y => rate L β A F * g ω A F c y) := by
  let f : Auxiliary374.Test := fun ω A F c y => rate L β A F ^ 2 + e ω c y
  let h : Auxiliary374.Test := fun ω A F c y => rate L β A F * g ω A F c y
  have hy (A : Set Site) (x : Site) : Measurable fun ω => rate L β A (cluster ω x) ^ 2 :=
    ((Auxiliary531.meas_mergeRate_cluster L A x).div_const _).pow_const _
  refine le_trans (one_smaller L β (fun ω A F c y => rate L β A F * (a * e ω c y + b * g ω A F c y)) (fun ω A F c y =>
    a * f ω A F c y + b * h ω A F c y) ?_) ?_
  · intro ω A F c y
    dsimp only [f, h]
    rw [mul_add, mul_left_comm _ a, mul_left_comm _ b]
    refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
    rcases le_total (rate L β A F) 1 with ht | ht
    · exact (mul_le_of_le_one_left' ht).trans le_add_self
    · rw [sq]
      exact (mul_le_mul' le_rfl ((he ω c y).trans ht)).trans le_self_add
  refine (one_add hb (fun ω A F c y => a * f ω A F c y)
    (fun ω A F c y => b * h ω A F c y) (fun A c y x =>
      ((hy A x).add (he' c y)).const_mul _)).trans ?_
  exact add_le_add ((one_scale L β a ha f).trans (mul_le_mul' le_rfl
    (one_add hb (fun _ A F _ _ => rate L β A F ^ 2)
      (fun ω _ _ c y => e ω c y) (fun A _ _ x => hy A x)))) (one_scale L β b hb' h)

private theorem cut_bound {L q m : ℕ} {β : ℝ≥0} {u t : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hq : 1 ≤ q) (hm : 8 ≤ m) (hu : 0 < u) (hn : 1 ≤ clockScale L β)
    (hmu : m ≤ clockScale L β * u)
    (e : Config → Site → Site → ℝ≥0∞)
    (heq : 2 ≤ t * zetaReal L β → e = eventWeight m (t * zetaReal L β))
    (he : ∀ ω c y, e ω c y ≤ 1) (he' : ∀ c y, Measurable fun ω => e ω c y)
    (R : ℕ → Prop) (hR : R = (· < 4*m+8) ∨ R = (4*m+8 ≤ ·)) :
    let g := Auxiliary530.gfull L β 3 2 (2*q) (2*q)
    Auxiliary1028.mass L β q t R 0 ≤
      2 ^ (2*q) * 2 * (ENNReal.ofReal u⁻¹ * (one L β (fun _ A F _ _ => rate L β A F ^ 2) +
        one L β (fun ω _ _ c y => e ω c y)) +
      ENNReal.ofReal (5 * (q+1:ℝ) * u) * one L β (fun ω A F c y =>
        rate L β A F * g ω A F c y)) / ENNReal.ofReal (flowLambda L β) := by
  intro g
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb')
  rw [counted_eq q (zero_lt_one.trans_le hn)]
  apply ENNReal.div_le_div_right
  let f : Auxiliary374.Test := fun ω _ _ c d => ENNReal.ofReal
    (((Auxiliary1028.cutSet L β q t R ω c d).ncard : ℝ) / clockScale L β ^ q)
  let f' : Auxiliary374.Test := fun ω A F c d =>
    if ∀ x, (cluster ω x).Finite then f ω A F c d else 0
  have heq' : two L β f = two L β f' := by
    apply two_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    intro F _ c _ d _
    exact (ite_eq_left hω).symm
  change two L β f ≤ _
  rw [heq']
  refine le_trans ?_ (mul_le_mul' le_rfl (one_kernel hb e he he' _ _
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top g))
  refine two_le_one hG (chiReal_pos hb') _ (ENNReal.pow_ne_top (by simp)) f' _ ?_
  intro ω A F hF c hc d hd y hy
  dsimp only [f']
  split
  · rename_i hf
    exact cut_kernel hq hm hu hn hmu hz e heq R hR ω hf A F hF c d y hc hd hy
  · exact zero_le

-- A one-contact event bound from the short-stretch clause of the history.
private theorem stretch_estimate (γ c M : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) :
    ∃ D > (0 : ℝ), ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      1 / 2 ≤ (β : ℝ) → c ≤ flowG L β → flowB L β ≤ M →
      ∀ j : ℝ, 0 < j → j ≤ (16 : ℝ)⁻¹ → (clockScale L β)⁻¹ ≤ j ^ 20 →
      (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        (∫⁻ ω, ∑' v : clusterOff U ω u, eventWeight m R (closeAt U ω) u v
          ∂percolationMeasure L β) / susceptibility L β ≤
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) →
      let u := j ^ (γ / 8)
      let m := ⌊clockScale L β * u⌋₊
      let R := j ^ γ * zetaReal L β
      1 ≤ clockScale L β ∧ 8 ≤ m ∧
      ∃ e : Config → Site → Site → ℝ≥0∞, (2 ≤ R → e = eventWeight m R) ∧
        (∀ ω c y, e ω c y ≤ 1) ∧ (∀ c y, Measurable fun ω => e ω c y) ∧
        one L β (fun ω _ _ c y => e ω c y) ≤ ENNReal.ofReal (D * j ^ (1 + 1/250 : ℝ)) := by
  let s := 3 * γ / 8
  let b := (max M 1)⁻¹ / 32
  have hs : 0 < s := by unfold s; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge ((1 + 1 / 250 + 6) / s)
  let D := c⁻¹ * (128 * Real.exp 1) * (2 * c⁻¹)^2 * ((N.factorial : ℝ) / b^N)
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro L hL β hβ hβr hg hM j hj hj' hclock hrow u m R
  have hj1 : j ≤ 1 := hj'.trans (by norm_num)
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hβ)
  have hG := hc.trans_le hg
  let a := switchingFactor L β
  have ha : 0 < a := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by linarith : 0 < (β:ℝ)) (entryJ_pos hL))))
  have hn : 0 < clockScale L β := div_pos (mul_pos hG hχ) ha
  have hcl := hclock.trans (pow_le_pow_of_le_one hj.le hj1 (by decide : 2 ≤ 20))
  obtain ⟨hm,hfloor⟩ := floor_scale hn hj hj1 hγ' zero_lt_one
    (by simpa only [mul_one] using hj') (by simpa only [one_mul] using hcl)
  have hn1 := (inv_le_one₀ hn).mp (hcl.trans (pow_le_one₀ hj.le hj1))
  refine ⟨hn1,hm,?_⟩
  by_cases hR : 2 ≤ R
  · refine ⟨eventWeight m R, fun _ => rfl, fun _ _ _ => by unfold eventWeight; split <;> simp,
      fun x y => Measurable.ite (measurableSet_shortStretch x y m R) measurable_const measurable_const, ?_⟩
    have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := β) (by simpa using hβ))
    have hB : Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) ≤ max M 1 := by
      simpa only [flowB, flowV, Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le,
        div_div, mul_comm (chiReal L β)] using (hM.trans (le_max_left M 1))
    have ht := taper_exponent hG hχ ha hζ hj (by positivity) hB hfloor
    have hr := row_prefactor ha hG hχ hc hj hj1 hγ'
      ((mul_le_of_le_one_right hc.le hj1).trans hg) hm hfloor
    have hχ' : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
      rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from lt_of_lt_of_le (by decide : 0 < 8) hm)
    have hex : Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R))) ≤ Real.exp (-b * j ^ (-s)) := by
      apply Real.exp_le_exp.mpr
      rw [show (-((β : ℝ) * a * m / (8 * Real.sqrt R))) =
          -((β : ℝ) * (a * m / Real.sqrt R) / 8) by ring,
        show -b * j ^ (-s) = -((1/2) * ((max M 1)⁻¹ / 2 * j ^ (-3*γ/8)) / 8) by unfold b s; ring]
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul hβr ht (by positivity) β.coe_nonneg) (by norm_num))
    refine (one_event_le hL hβ hG m R _ (fun U x => hrow U x m R hm hR)).trans ?_
    rw [hχ', ← ENNReal.ofReal_div_of_pos (mul_pos ha hm'), ← ENNReal.ofReal_inv_of_pos hG,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (mul_le_mul (inv_anti₀ hc hg)
      (mul_le_mul (mul_le_mul_of_nonneg_left hex (by positivity))
        (pow_le_pow_left₀ (by positivity) hr 2) (by positivity) (by positivity))
      (by positivity) (by positivity)) ?_
    have ht' := exp_power_bound hj hj1 hb (N := N) (P := 1+1/250)
      (show _ ≤ s * N by simpa [mul_comm] using (div_le_iff₀ hs).mp hN)
    have hp := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ((one_le_inv₀ hj).mpr hj1) (by decide : 4 ≤ 6))
      (Real.exp_pos (-b * j ^ (-s))).le).trans ht'
    unfold D
    convert mul_le_mul_of_nonneg_left hp
      (show 0 ≤ c⁻¹ * (128 * Real.exp 1) * (2 * c⁻¹)^2 by positivity) using 1 <;> ring
  · refine ⟨fun _ _ _ => 0, fun h => (hR h).elim, fun _ _ _ => zero_le, fun _ _ => measurable_const, ?_⟩
    simp [one, rootBracket]

private theorem seed_calc {c C D B j γ : ℝ} (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hB : 0 < B) (hj : 0 < j) (hj1 : j ≤ 1) (hγ : 0 < γ) (hγ' : γ ≤ 1/1000)
    (q : ℕ) :
    let u := j ^ (γ / 8)
    let W := 2^(2*q) * 2 * (C + D + 5 * (q+1 : ℝ) * B) / c
    (2 : ℝ≥0∞)^(2*q) * 2 * (ENNReal.ofReal u⁻¹ *
        (ENNReal.ofReal (C * j ^ (1 + 1/250 : ℝ)) + ENNReal.ofReal (D * j ^ (1 + 1/250 : ℝ))) +
        ENNReal.ofReal (5 * (q+1 : ℝ) * u) * ENNReal.ofReal (B * j ^ (1 - γ/64))) /
      ENNReal.ofReal (c * j) ≤ ENNReal.ofReal (W * j ^ (γ / 16)) := by
  intro u W
  have hu : 0 < u := by unfold u; positivity
  have hh : (2 : ℝ≥0∞)^(2*q) * 2 = ENNReal.ofReal (2^(2*q) * 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]
  rw [hh, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity), show W * j ^ (γ/16) * (c * j) =
      2^(2*q) * 2 * ((C + D + 5 * (q+1:ℝ) * B) * j ^ (1 + γ/16)) by
    unfold W; rw [Real.rpow_add hj, Real.rpow_one]; field_simp]
  rw [add_mul (C + D), ← add_mul C, mul_left_comm u⁻¹, mul_mul_mul_comm (5 * (q+1:ℝ)) u B]
  unfold u
  rw [← Real.rpow_neg hj.le, ← Real.rpow_add hj, ← Real.rpow_add hj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (by positivity) <;> apply Real.rpow_le_rpow_of_exponent_ge hj hj1 <;> linarith

open Auxiliary1028 in
private theorem seeded (R : ℕ) [NeZero R] (hR : 4 ≤ R) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1/1000)
    (K₀ c₀ C₀ M : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 5 ≤ J ∧ ∃ C > (0 : ℝ), ∀ (L : ℕ), 1 ≤ L →
      ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
      ∀ j : ℝ, 0 < j → j ≤ (16:ℝ)⁻¹ → 1 + flowTime L β ≤ j ^ (-K₀) →
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        c₀ * j ≤ flowLambda L β → c₀ ≤ G → flowB L β ≤ M →
        lossP L β < ⊤ → ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j →
        1 / 2 ≤ (β : ℝ) →
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
            ENNReal.ofReal (Cmom k)) →
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) →
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) →
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) →
        (clockScale L β)⁻¹ ≤ j ^ 20 →
      (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
        (∫⁻ ω, ∑' v : clusterOff U ω u, eventWeight m R (closeAt U ω) u v
          ∂percolationMeasure L β) / susceptibility L β ≤
          ENNReal.ofReal (128 * Real.exp 1 * Real.exp
            (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
            (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) →
      ∀ i k : Fin R, i ≠ k →
        smallSum L β (j ^ γ) (markVector [i,k]) / ENNReal.ofReal (cycleUnitU L β R) ≤
          ENNReal.ofReal (C * j ^ (γ / 16)) := by
  have hε : 0 < γ/64 := by positivity
  obtain ⟨A,hA,stretch⟩ := stretch_estimate γ c₀ M hγ (by linarith) hc₀
  let q := R - 2
  obtain ⟨s, hs⟩ := exists_nat_ge ((K₀ + 1) / (γ/64))
  obtain ⟨J, hJ, D, hD, H⟩ :=
    large_moment (2 * s + 2) (2*q) (2*q) (by omega) (by unfold q; omega) K₀ c₀ M hc₀ Cmom Cpiv
  let B := C₀ + C₀ + D
  have hB : 0 < B := by unfold B; positivity
  let W := 2^(2*q) * 2 * (C₀ + A + 5 * (q+1 : ℝ) * B) / c₀
  have hW : 0 < W := by unfold W; positivity
  refine ⟨J, hJ, 4 * W, by positivity, ?_⟩
  intro L hL β hb j hj hj' ht G χ ζ P Y Z hl hg hM hP hPQ hβ hm hY hp he hcl hrow i k hik
  have hj1 : j ≤ 1 := hj'.trans (by norm_num)
  have hG := hc₀.trans_le hg
  have hβ₀ := NNReal.coe_pos.mp (show (0 : ℝ) < (β : ℝ) by linarith only [hβ])
  have hY' : Auxiliary372.E L β (fun _ A F _ _ => Y A F ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) :=
    (congrArg (· / ENNReal.ofReal (G * χ ^ 2))
      (Auxiliary530.one_const_eq_pair L β (fun A F => Y A F ^ 2))).le.trans hY
  have htst := threshold hL hb hG hj hj1 hK₀ hε ((div_le_iff₀ hε).mp hs) hC₀ hD
    (Auxiliary530.gfull L β 3 2 (2*q) (2*q)) hP hPQ hY' (H L hL β hb hβ hg hM j hj ht hm hp he)
  let u := j ^ (γ/8)
  let m := ⌊clockScale L β * u⌋₊
  have hu : 0 < u := Real.rpow_pos_of_pos hj _
  obtain ⟨hn, hm', e, heq, he1, hem, hme⟩ := stretch L hL β hb hβ hg hM j hj hj' hcl hrow
  have hmu : (m:ℝ) ≤ clockScale L β * u :=
    Nat.floor_le (mul_nonneg (zero_le_one.trans hn) hu.le)
  have hcut (p : ℕ → Prop) (h : p = (· < 4*m+8) ∨ p = (4*m+8 ≤ ·)) :
      Auxiliary1028.mass L β q (j^γ) p 0 ≤ ENNReal.ofReal (W * j ^ (γ / 16)) := by
    refine (cut_bound hb hG (by unfold q; omega : 1 ≤ q) hm' hu hn hmu e heq he1 hem p h).trans ?_
    refine le_trans ?_ (seed_calc hc₀ hC₀ hA hB hj hj1 hγ hγ' q)
    exact ENNReal.div_le_div (mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' le_rfl (add_le_add hY' hme)) (mul_le_mul' le_rfl htst)))
      (ENNReal.ofReal_le_ofReal hl)
  have hu' := cycle_bound hL hβ₀ hb (by omega : 2 ≤ R) i k i hik 0 (4*m+8) _
    (add_le_add (hcut _ (.inl rfl)) (hcut _ (.inr rfl)))
  have hmks : seeds i k i 0 = markVector [i,k] := by
    funext z
    simp [seeds, markVector, List.count_cons]
    split_ifs <;> omega
  rw [hmks, pow_zero, mul_one] at hu'
  refine hu'.trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory
end Z6
