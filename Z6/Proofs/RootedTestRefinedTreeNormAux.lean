module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
import Z6.Bridge.Law
import Z6.Concentration.FourierTree
import Z6.Concentration.MixedReturnParams
import Z6.Concentration.TreeConsumersAux
import Z6.Foundations.TreeGraphBounds
import TauCeti.Analysis.Fourier.Monomial

/-!
# Refined rooted tree diagrams

The two parities group disjoint triples of edges. The profile factors over six circles.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary344
abbrev Site := Fin 6 → ℤ
abbrev Torus := UnitAddTorus (Fin 6)
@[expose] noncomputable def profile (ξ ε : ℝ) (k : Torus) : ℝ :=
  ∏ i : Fin 6, (1 + ξ * ‖k i‖) ^ ((-2 + ε) / 6)
theorem profile_nonneg (ξ ε : ℝ) (hξ : 0 ≤ ξ) (k : Torus) :
    0 ≤ profile ξ ε k := by
  unfold profile
  exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
theorem continuous_profile (ξ ε : ℝ) (hξ : 0 ≤ ξ) : Continuous (profile ξ ε) := by
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_const.add (continuous_const.mul (continuous_apply i).norm)).rpow
    continuous_const (fun k => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hξ (norm_nonneg (k i))))))
theorem radial_le_profile (ξ ε : ℝ) (hξ : 0 ≤ ξ) (hε : ε ≤ 2) (k : Torus) :
    (1 + torusFreqNorm k * ξ) ^ (-2 + ε) ≤ profile ξ ε k := by
  have hkn : 0 ≤ Auxiliary20.nrm k := Auxiliary20.nrm_nonneg _
  have hcoord (i : Fin 6) : ‖k i‖ ≤ torusFreqNorm k := by
    have hi := Finset.single_le_sum (f := fun j : Fin 6 => ‖k j‖ ^ 2)
      (fun j _ => sq_nonneg ‖k j‖) (Finset.mem_univ i)
    rw [Auxiliary20.torusFreqNorm_eq, ← Auxiliary20.nrm_sq] at *
    have h1 : ‖k i‖ ≤ Auxiliary20.nrm k := by
      nlinarith only [hi, hkn, norm_nonneg (k i)]
    exact h1.trans (le_mul_of_one_le_left hkn (by linarith [Real.pi_gt_three]))
  have hrad : 0 ≤ torusFreqNorm k := by unfold torusFreqNorm; positivity
  have hexp : (-2 + ε) / 6 ≤ 0 := by linarith
  have hprod : (∏ _ : Fin 6, (1 + torusFreqNorm k * ξ) ^ ((-2 + ε) / 6)) =
      (1 + torusFreqNorm k * ξ) ^ (-2 + ε) := by
    rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [← hprod]
  exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _) fun i _ =>
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right (show ξ * ‖k i‖ ≤ torusFreqNorm k * ξ by
        rw [mul_comm ξ]; exact mul_le_mul_of_nonneg_right (hcoord i) hξ) 1)
      hexp

private theorem circle_envelope_integral (ξ a : ℝ) (hξ : 0 < ξ) (ha : 1 < a) :
    (∫ x : AddCircle (1 : ℝ), (1 + ξ * ‖x‖) ^ (-a)) ≤ (2 / (a - 1)) / ξ := by
  let f : ℝ → ℝ := fun x => (1 + ξ * |x|) ^ (-a)
  have hf : Continuous f :=
    (continuous_const.add (continuous_const.mul continuous_abs)).rpow continuous_const
      fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hξ.le (abs_nonneg x))))
  have hinterval : (∫ x : AddCircle (1 : ℝ), (1 + ξ * ‖x‖) ^ (-a)) =
      ∫ x in -(1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
    have he := (AddCircle.intervalIntegral_preimage (1 : ℝ) (-(1 / 2 : ℝ))
      (fun x : AddCircle (1 : ℝ) => (1 + ξ * ‖x‖) ^ (-a))).symm
    norm_num at he
    rw [he]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hx
    have h : ‖(x : AddCircle (1 : ℝ))‖ = |x| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by
        rw [abs_le]
        simpa using hx)
    change (1 + ξ * ‖(x : AddCircle (1 : ℝ))‖) ^ (-a) = f x
    rw [h]
  have hsym : (∫ x in -(1 / 2 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x := by
    simpa only [f, abs_neg, neg_div, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))).symm
  have hpos : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x) ≤ (a - 1)⁻¹ / ξ := by
    have he : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x) =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (ξ * x + 1) ^ (-a) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      simp only [f, abs_of_nonneg hx.1, add_comm (1 : ℝ)]
    rw [he, intervalIntegral.integral_comp_mul_add (f := fun x : ℝ => x ^ (-a)) hξ.ne']
    simp only [mul_zero, zero_add, smul_eq_mul]
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le (show (1 : ℝ) ≤ ξ * (1 / 2) + 1 by linarith [mul_nonneg hξ.le (by norm_num : (0 : ℝ) ≤ 1 / 2)])]
      norm_num⟩)]
    rw [Real.one_rpow]
    have hp : 0 ≤ (ξ * (1 / 2) + 1) ^ (-a + 1) := Real.rpow_nonneg (by positivity) _
    have hc : 0 < a - 1 := by linarith
    calc _ = ξ⁻¹ * ((1 - (ξ * (1 / 2) + 1) ^ (-a + 1)) / (a - 1)) := by
              congr 1
              rw [show -a + 1 = -(a - 1) by ring, div_neg, ← neg_div, neg_sub]
      _ ≤ ξ⁻¹ * (1 / (a - 1)) := by gcongr; linarith
      _ = _ := by ring
  rw [hinterval, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ 0) (hf.intervalIntegrable 0 _), hsym]
  have hc : a - 1 ≠ 0 := by linarith
  convert add_le_add hpos hpos using 1
  field_simp
  ring

theorem profile_norm (ξ ε q : ℝ) (hξ : 0 < ξ) (hq : 0 < q) (ha : 6 < q * (2 - ε)) :
    eLpNorm (profile ξ ε) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((2 / (q * (2 - ε) / 6 - 1)) ^ (6 / q) * ξ ^ (-6 / q)) := by
  let a : ℝ := q * (2 - ε) / 6
  have ha' : 1 < a := by dsimp [a]; linarith
  let f : AddCircle (1 : ℝ) → ℝ := fun x => (1 + ξ * ‖x‖) ^ (-a)
  have hcont : Continuous f :=
    (continuous_const.add (continuous_const.mul continuous_norm)).rpow continuous_const
      fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hξ.le (norm_nonneg x))))
  have hfi : ∀ x, 0 ≤ f x := fun x => Real.rpow_nonneg (by positivity) _
  have he (k : Torus) : profile ξ ε k ^ q = ∏ i : Fin 6, f (k i) := by
    unfold profile
    have hr (s : Finset (Fin 6)) :
        (∏ i ∈ s, (1 + ξ * ‖k i‖) ^ ((-2 + ε) / 6)) ^ q =
          ∏ i ∈ s, ((1 + ξ * ‖k i‖) ^ ((-2 + ε) / 6)) ^ q := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow
          (Real.rpow_nonneg (by positivity) _)
          (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _), ih]
    rw [hr]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    dsimp [a]
    ring
  have hI : (∫ k : Torus, profile ξ ε k ^ q) =
      (∫ x : AddCircle (1 : ℝ), f x) ^ 6 := by
    simp_rw [he]
    simpa only [Fintype.card_fin] using
      (integral_fintype_prod_volume_eq_pow (ι := Fin 6) f)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top (continuous_profile ξ ε hξ.le).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  rw [lintegral_congr (fun k => (congrArg (· ^ q)
    (Real.eNorm_eq_ofReal (profile_nonneg ξ ε hξ.le k))).trans
      (ENNReal.ofReal_rpow_of_nonneg (profile_nonneg ξ ε hξ.le k) hq.le))]
  have hcp : Continuous (fun k => profile ξ ε k ^ q) :=
    (continuous_profile ξ ε hξ.le).rpow continuous_const (fun _ => Or.inr hq)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hcp.integrable_of_hasCompactSupport (.of_compactSpace _))
    (Eventually.of_forall fun x => Real.rpow_nonneg (profile_nonneg ξ ε hξ.le x) _), hI]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hbound := circle_envelope_integral ξ a hξ ha'
  change (∫ x, f x) ≤ _ at hbound
  calc ((∫ x, f x) ^ (6 : ℕ)) ^ (1 / q) ≤ (((2 / (a - 1)) / ξ) ^ (6 : ℕ)) ^ (1 / q) :=
          Real.rpow_le_rpow (by positivity)
            (pow_le_pow_left₀ (integral_nonneg hfi) hbound _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) hξ.le, div_eq_mul_inv,
        ← Real.rpow_neg hξ.le, div_eq_mul_inv (6 : ℝ) q]
      simp only [a, one_div]
      congr 2; ring

open TreeWitnesses
private abbrev Config := Bond → Bool
private def conn (x y : Site) : Set Config := {ω | y ∈ cluster ω x}
private def triple (x : Site) (p : Site × Site) : Set Config :=
  conn x p.1 ∩ conn x p.2
private def linkEvent (A : Site → Set Config) (z : Site) : Set Config :=
  ⋃ x, DisjointOccurrence (conn z x) (A x)
private def forkEvent (A B : Site → Set Config) (z : Site) : Set Config :=
  ⋃ p : Site × Site, DisjointOccurrence (triple z p) (DisjointOccurrence (A p.1) (B p.2))

inductive Phase
  | tail
  | ordinary
  | retained
@[expose] def labels {ι : Type*} : (t : FreeMagma ι) → Fin t.length → ι
  | .of i => fun _ => i
  | .mul l r => Fin.append (labels l) (labels r)
private def event {ι : Type*} : (t : FreeMagma ι) → (Fin t.length → Site) →
    Phase → Site → Set Config
  | .of _, y, .tail => fun z => if z = y (0 : Fin 1) then Set.univ else ∅
  | .of _, y, .ordinary => fun z => conn z (y (0 : Fin 1))
  | .of _, y, .retained => fun z => conn z (y (0 : Fin 1))
  | .mul l r, y, .tail => fun z =>
      DisjointOccurrence (event l (y ∘ Fin.castAdd r.length) .retained z)
        (event r (y ∘ Fin.natAdd l.length) .retained z)
  | .mul l r, y, .ordinary =>
      linkEvent fun z => DisjointOccurrence (event l (y ∘ Fin.castAdd r.length) .retained z)
        (event r (y ∘ Fin.natAdd l.length) .retained z)
  | .mul l r, y, .retained =>
      forkEvent (event l (y ∘ Fin.castAdd r.length) .tail)
        (event r (y ∘ Fin.natAdd l.length) .tail)
private theorem upper_disjoint {A B : Set Config} :
    IsUpperSet (DisjointOccurrence A B) := by
  intro ω η hle hω
  obtain ⟨F, G, hd, hF, hG, hA, hB⟩ := hω
  exact ⟨F, G, hd, fun e he => Bool.le_iff_imp.1 (hle e) (hF e he),
    fun e he => Bool.le_iff_imp.1 (hle e) (hG e he), hA, hB⟩
private theorem upper_event {ι : Type*} (t : FreeMagma ι) (y : Fin t.length → Site)
    (b : Phase) (z : Site) : IsUpperSet (event t y b z) := by
  cases t with
  | of i =>
    cases b
    · simp only [event]; split_ifs
      · exact isUpperSet_univ
      · exact isUpperSet_empty
    · exact isUpperSet_connection _ _
    · exact isUpperSet_connection _ _
  | mul l r =>
    cases b
    · exact upper_disjoint
    · exact isUpperSet_iUnion fun _ => upper_disjoint
    · exact isUpperSet_iUnion fun _ => upper_disjoint
private def Forces (F : Finset (Sym2 Site)) (A : Set Config) : Prop :=
  ∀ η : Config, (∀ e ∈ toBonds F, η e = true) → η ∈ A
private theorem forces_mono {F G : Finset (Sym2 Site)} {A B : Set Config}
    (hF : Forces F A) (hFG : F ⊆ G) (hAB : A ⊆ B) : Forces G B :=
  fun η hη => hAB (hF η fun e he => hη e (mem_toBonds.2 (hFG (mem_toBonds.1 he))))
private theorem forces_disjoint {F G : Finset (Sym2 Site)} {A B : Set Config}
    (hF : Forces F A) (hG : Forces G B) (hd : Disjoint F G) :
    Forces (F ∪ G) (DisjointOccurrence A B) := by
  intro η hη
  refine ⟨toBonds F, toBonds G, ?_, ?_, ?_, hF, hG⟩
  · rw [Finset.disjoint_left]
    exact fun e h1 h2 => Finset.disjoint_left.1 hd (mem_toBonds.1 h1) (mem_toBonds.1 h2)
  · exact fun e he => hη e (mem_toBonds.2 (Finset.mem_union_left _ (mem_toBonds.1 he)))
  · exact fun e he => hη e (mem_toBonds.2 (Finset.mem_union_right _ (mem_toBonds.1 he)))
private theorem path_forces {ω : Config} {p : List Site} {x y : Site}
    (hc : p.IsChain (adj ω)) (hx : p.head? = some x) (hy : p.getLast? = some y) :
    Forces (bonds p) (conn x y) := by
  intro η hη
  exact chain_cluster p x y hc hx hy fun a b hab => by
    have h := adj_of_mem_bonds hc hab
    exact ⟨h.1, hη ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h.1⟩ (mem_toBonds.2 hab)⟩
private theorem path_open {ω : Config} {p : List Site} (hc : p.IsChain (adj ω))
    (e : Bond) (he : e.1 ∈ bonds p) : ω e = true := by
  obtain ⟨a, b, hab, _⟩ := bonds_chain hc he
  have hx := adj_of_mem_bonds hc (hab ▸ he)
  have e_eq : e = ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hx.1⟩ := Subtype.ext hab
  rw [e_eq]
  exact hx.2
private def tree {ι : Type*} : TreeWitnesses.DT ι Site → FreeMagma ι
  | .leaf i _ => .of i
  | .node _ l r => .mul (tree l) (tree r)
private def headPath {ι : Type*} : TreeWitnesses.DT ι Site → List Site
  | .leaf _ p => p
  | .node p _ _ => p
private def belowHead {ι : Type*} : TreeWitnesses.DT ι Site → Finset (Sym2 Site)
  | .leaf _ _ => ∅
  | .node _ l r => l.bnds ∪ r.bnds
private theorem bnds_head {ι : Type*} (t : TreeWitnesses.DT ι Site) :
    t.bnds = bonds (headPath t) ∪ belowHead t := by
  cases t <;> simp [TreeWitnesses.DT.bnds, headPath, belowHead, Finset.union_assoc]
private theorem label_range {ι : Type*} [DecidableEq ι] (t : TreeWitnesses.DT ι Site) :
    Set.range (labels (tree t)) = (t.leaves : Set ι) := by
  induction t with
  | leaf i p => simp [tree, TreeWitnesses.DT.leaves, labels, FreeMagma.length]
  | node p l r ihl ihr =>
    rw [tree, TreeWitnesses.DT.leaves, Finset.coe_union, ← ihl, ← ihr]
    ext j
    change (∃ i : Fin ((tree l).length + (tree r).length), _ = j) ↔ _
    constructor
    · rintro ⟨i, hi⟩
      refine Fin.addCases (fun a ha => Or.inl ⟨a, by simpa [labels] using ha⟩)
        (fun b hb => Or.inr ⟨b, by simpa [labels] using hb⟩) i hi
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨Fin.castAdd _ a, by simp [labels]⟩
      · exact ⟨Fin.natAdd _ b, by simp [labels]⟩
private theorem labels_injective {ι : Type*} [DecidableEq ι] {ω : Config}
    {y : ι → Site} {t : TreeWitnesses.DT ι Site} {z : Site} (hv : t.Valid (adj ω) y z) :
    Function.Injective (labels (tree t)) := by
  induction t generalizing z with
  | leaf i p =>
    change Function.Injective (fun _ : Fin 1 => i)
    exact fun _ _ _ => Subsingleton.elim _ _
  | node p l r ihl ihr =>
    obtain ⟨_, _, _, w, _, hl, hr, hd, _⟩ := hv
    change Function.Injective (Fin.append (labels (tree l)) (labels (tree r)))
    apply Fin.append_injective_iff.2
    rw [← Finset.disjoint_coe, ← label_range, ← label_range] at hd
    exact ⟨ihl hl, ihr hr, fun i j h =>
      Set.disjoint_left.1 hd ⟨i, rfl⟩ ⟨j, h.symm⟩⟩
private theorem disjoint_head_belowHead {ι : Type*} [DecidableEq ι] {ω : Config}
    {y : ι → Site} {t : TreeWitnesses.DT ι Site} {z : Site} (h : t.Valid (adj ω) y z) :
    Disjoint (bonds (headPath t)) (belowHead t) := by
  cases t with
  | leaf _ _ => exact Finset.disjoint_empty_right _
  | node p l r =>
    obtain ⟨_, _, _, w, _, _, _, _, hl, hr, _⟩ := h
    exact Finset.disjoint_union_right.2 ⟨hl, hr⟩

private theorem tree_witness_events {ι : Type*} [DecidableEq ι] {ω : Config}
    {y : ι → Site} {t : TreeWitnesses.DT ι Site} {z : Site} (hv : t.Valid (adj ω) y z) :
    let v := y ∘ labels (tree t)
    (∀ e ∈ toBonds t.bnds, ω e = true) ∧
    Forces t.bnds (event (tree t) v .ordinary z) ∧
    Forces t.bnds (event (tree t) v .retained z) ∧
    ∃ w, Forces (bonds (headPath t)) (conn z w) ∧
      Forces (belowHead t) (event (tree t) v .tail w) := by
  induction t generalizing z with
  | leaf i p =>
    obtain ⟨hhead, hc, _, hlast⟩ := hv
    have hf := path_forces hc hhead hlast
    refine ⟨?_, hf, hf, y i, hf, ?_⟩
    · exact fun e he => path_open hc e (mem_toBonds.1 he)
    · intro η _
      simp [event, tree, labels]
  | node p l r ihl ihr =>
    obtain ⟨hh, hc, _, w, hw, hl, hr, _, hpl, hpr, hlr⟩ := hv
    obtain ⟨hol, _, hEl, a, hLa, hTa⟩ := ihl hl
    obtain ⟨hor, _, hEr, b, hRb, hTb⟩ := ihr hr
    have hPath := path_forces hc hh hw
    have htail : Forces (l.bnds ∪ r.bnds)
        (DisjointOccurrence (event (tree l) (y ∘ labels (tree l)) .retained w)
          (event (tree r) (y ∘ labels (tree r)) .retained w)) :=
      forces_disjoint hEl hEr hlr
    have hpd := Finset.disjoint_union_right.2 ⟨hpl, hpr⟩
    have subL₁ : bonds (headPath l) ⊆ l.bnds := by rw [bnds_head l]; exact Finset.subset_union_left
    have subR₁ : bonds (headPath r) ⊆ r.bnds := by rw [bnds_head r]; exact Finset.subset_union_left
    have subL₂ : belowHead l ⊆ l.bnds := by rw [bnds_head l]; exact Finset.subset_union_right
    have subR₂ : belowHead r ⊆ r.bnds := by rw [bnds_head r]; exact Finset.subset_union_right
    let F := bonds p ∪ (bonds (headPath l) ∪ bonds (headPath r))
    let G := belowHead l ∪ belowHead r
    have hd : Disjoint F G := by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2
        ⟨hpl.mono_right subL₂, hpr.mono_right subR₂⟩, ?_⟩
      apply Finset.disjoint_union_left.2
      refine ⟨Finset.disjoint_union_right.2 ⟨?_, hlr.mono subL₁ subR₂⟩,
        Finset.disjoint_union_right.2 ⟨hlr.symm.mono subR₁ subL₂, ?_⟩⟩
      · exact disjoint_head_belowHead hl
      · exact disjoint_head_belowHead hr
    have hjoin : Forces F (triple z (a, b)) := by
      intro η hη
      have hz := hPath η fun e he => hη e (mem_toBonds.2 (Finset.mem_union_left _ (mem_toBonds.1 he)))
      have hA := hLa η fun e he => hη e (mem_toBonds.2
        (Finset.mem_union_right _ (Finset.mem_union_left _ (mem_toBonds.1 he))))
      have hB := hRb η fun e he => hη e (mem_toBonds.2
        (Finset.mem_union_right _ (Finset.mem_union_right _ (mem_toBonds.1 he))))
      exact ⟨Relation.ReflTransGen.trans hz hA, Relation.ReflTransGen.trans hz hB⟩
    have hFG : F ∪ G ⊆ (TreeWitnesses.DT.node p l r).bnds := by
      simp only [F, G, TreeWitnesses.DT.bnds]
      exact Finset.union_subset (Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (Finset.union_subset (subL₁.trans (Finset.subset_union_right.trans Finset.subset_union_left))
          (subR₁.trans Finset.subset_union_right)))
        (Finset.union_subset (subL₂.trans (Finset.subset_union_right.trans Finset.subset_union_left))
          (subR₂.trans Finset.subset_union_right))
    have he₁ : (y ∘ labels (.mul (tree l) (tree r))) ∘ Fin.castAdd (tree r).length =
        y ∘ labels (tree l) := funext fun i => by simp [labels, Function.comp_def]
    have he₂ : (y ∘ labels (.mul (tree l) (tree r))) ∘ Fin.natAdd (tree l).length =
        y ∘ labels (tree r) := funext fun i => by simp [labels, Function.comp_def]
    dsimp only
    simp only [tree, event, he₁, he₂]
    refine ⟨?_, ?_, ?_, w, hPath, htail⟩
    · intro e he
      rcases Finset.mem_union.1 (mem_toBonds.1 he) with hp | hr'
      · rcases Finset.mem_union.1 hp with hp | hl'
        · exact path_open hc e hp
        · exact hol e (mem_toBonds.2 hl')
      · exact hor e (mem_toBonds.2 hr')
    · rw [bnds_head]
      exact forces_mono (forces_disjoint hPath htail hpd) (fun _ h => h)
        (fun η h => Set.mem_iUnion.2 ⟨w, h⟩)
    · exact forces_mono (forces_disjoint hjoin (forces_disjoint hTa hTb (hlr.mono subL₂ subR₂)) hd)
        hFG (fun η h => Set.mem_iUnion.2 ⟨(a, b), h⟩)
@[expose] noncomputable def tripleKernel (L : ℕ) (β : ℝ≥0) (p : Site × Site) : ℝ≥0∞ :=
  percolationMeasure L β {ω | p.1 ∈ cluster ω 0 ∧ p.2 ∈ cluster ω 0}
private theorem triple_translate (L : ℕ) (β : ℝ≥0) (z x y : Site) :
    percolationMeasure L β (triple z (z + x, z + y)) = tripleKernel L β (x, y) := by
  have hp := measurePreserving_shiftConfig L β z
  have hm : MeasurableSet (triple z (z + x, z + y)) :=
    (Bridge.measurable_cluster z (measurableSet_mem _)).inter
      (Bridge.measurable_cluster z (measurableSet_mem _))
  rw [← hp.map_eq, Measure.map_apply hp.measurable hm]
  congr 1
  ext ω
  change (z + x ∈ cluster (shiftConfig z ω) z ∧ z + y ∈ cluster (shiftConfig z ω) z) ↔
    x ∈ cluster ω 0 ∧ y ∈ cluster ω 0
  simpa only [zero_add, add_comm z] using ((add_mem_cluster_shiftConfig_iff z ω 0 x).and
    (add_mem_cluster_shiftConfig_iff z ω 0 y))
@[expose] noncomputable def extend (τ : Site → ℝ≥0∞) (f : Site → ℝ≥0∞) (z : Site) : ℝ≥0∞ :=
  ∑' x, τ x * f (z + x)
@[expose] noncomputable def fork (W : Site × Site → ℝ≥0∞)
    (f g : Site → ℝ≥0∞) (z : Site) : ℝ≥0∞ :=
  ∑' p : Site × Site, W p * (f (z + p.1) * g (z + p.2))
@[expose] noncomputable def diagram {ι : Type*} (τ : Site → ℝ≥0∞) (W : Site × Site → ℝ≥0∞)
    (g : ι → Site → ℝ≥0∞) : FreeMagma ι → Phase → Site → ℝ≥0∞
  | .of i, .tail => g i
  | .of i, .ordinary => extend τ (g i)
  | .of i, .retained => extend τ (g i)
  | .mul l r, .tail => diagram τ W g l .retained * diagram τ W g r .retained
  | .mul l r, .ordinary => extend τ (diagram τ W g l .retained * diagram τ W g r .retained)
  | .mul l r, .retained => fork W (diagram τ W g l .tail) (diagram τ W g r .tail)
private theorem link_measure (L : ℕ) (β : ℝ≥0) (A : Site → Set Config)
    (hA : ∀ z, IsUpperSet (A z)) (z : Site) :
    percolationMeasure L β (linkEvent A z) ≤
      extend (twoPoint L β) (fun x => percolationMeasure L β (A x)) z := by
  apply (measure_iUnion_le _).trans
  rw [← (Equiv.addLeft z).tsum_eq]
  refine tsum_le_tsum fun x => (percolationMeasure_bk L β (isUpperSet_connection z _) (hA _)).trans_eq ?_
  change percolationMeasure L β {η | z + x ∈ cluster η z} *
      percolationMeasure L β (A (z + x)) = _
  rw [Auxiliary13.percolationMeasure_mem_cluster, add_sub_cancel_left]
private theorem fork_measure (L : ℕ) (β : ℝ≥0) (A B : Site → Set Config)
    (hA : ∀ z, IsUpperSet (A z)) (hB : ∀ z, IsUpperSet (B z)) (z : Site) :
    percolationMeasure L β (forkEvent A B z) ≤
      fork (tripleKernel L β) (fun x => percolationMeasure L β (A x))
        (fun x => percolationMeasure L β (B x)) z := by
  apply (measure_iUnion_le _).trans
  let e := (Equiv.addLeft z).prodCongr (Equiv.addLeft z)
  rw [← e.tsum_eq]
  refine tsum_le_tsum fun p => ?_
  change percolationMeasure L β (DisjointOccurrence (triple z (z + p.1, z + p.2))
    (DisjointOccurrence (A (z + p.1)) (B (z + p.2)))) ≤ _
  have ht : IsUpperSet (triple z (z + p.1, z + p.2)) :=
    (isUpperSet_connection z _).inter (isUpperSet_connection z _)
  exact (percolationMeasure_bk L β ht upper_disjoint).trans
    (mul_le_mul' (le_of_eq (triple_translate L β z _ _))
      (percolationMeasure_bk L β (hA _) (hB _)))
private noncomputable def weight {ι : Type*} (g : ι → Site → ℝ≥0∞)
    (t : FreeMagma ι) (y : Fin t.length → Site) : ℝ≥0∞ :=
  ∏ i, g (labels t i) (y i)

set_option backward.isDefEq.respectTransparency false in
private theorem sum_weight_split {ι : Type*} (g : ι → Site → ℝ≥0∞) (l r : FreeMagma ι)
    (A : (Fin l.length → Site) → ℝ≥0∞) (B : (Fin r.length → Site) → ℝ≥0∞) :
    (∑' y : Fin (l.length + r.length) → Site, weight g (.mul l r) y *
      (A (y ∘ Fin.castAdd r.length) * B (y ∘ Fin.natAdd l.length))) =
      (∑' y, weight g l y * A y) * ∑' y, weight g r y * B y := by
  rw [← (Fin.appendEquiv l.length r.length).tsum_eq, tsum_prod']
  rw [← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro yl
  apply tsum_congr
  intro yr
  change ((∏ i : Fin (l.length + r.length),
    g (Fin.append (labels l) (labels r) i) (Fin.append yl yr i)) *
      (A (Fin.append yl yr ∘ Fin.castAdd r.length) * B (Fin.append yl yr ∘ Fin.natAdd l.length))) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Function.comp_def]
  unfold weight
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem weight_event_le {ι : Type*} (L : ℕ) (β : ℝ≥0)
    (g : ι → Site → ℝ≥0∞) (t : FreeMagma ι) (b : Phase) (z : Site) :
    (∑' y, weight g t y * percolationMeasure L β (event t y b z)) ≤
      diagram (twoPoint L β) (tripleKernel L β) g t b z := by
  induction t generalizing b z with
  | ih1 i =>
    change (∑' y : Fin 1 → Site, _) ≤ _
    rw [← (Equiv.funUnique (Fin 1) Site).symm.tsum_eq]
    cases b
    · simp only [event, diagram, weight, labels, Equiv.funUnique,
        Equiv.piUnique, Equiv.coe_fn_symm_mk]
      rw [tsum_eq_single z]
      · simp
      · intro x hx
        simp [Ne.symm hx]
    all_goals
      simp only [event, diagram, weight, labels, Equiv.funUnique, Equiv.piUnique, Equiv.coe_fn_symm_mk, extend, conn,
        Auxiliary13.percolationMeasure_mem_cluster]
      rw [← (Equiv.addLeft z).tsum_eq]
      simp [mul_comm]
  | ih2 l r hl hr =>
    have hprod (y : Fin (l.length + r.length) → Site) (x : Site) :
        percolationMeasure L β (event (.mul l r) y .tail x) ≤
          percolationMeasure L β (event l (y ∘ Fin.castAdd r.length) .retained x) *
          percolationMeasure L β (event r (y ∘ Fin.natAdd l.length) .retained x) :=
      percolationMeasure_bk L β (upper_event ..) (upper_event ..)
    have hsum (x : Site) :
        (∑' y, weight g (.mul l r) y * percolationMeasure L β (event (.mul l r) y .tail x)) ≤
          diagram (twoPoint L β) (tripleKernel L β) g (.mul l r) .tail x := by
      refine (tsum_le_tsum fun y => mul_le_mul' le_rfl (hprod y x)).trans ?_
      exact (sum_weight_split g l r
        (fun y => percolationMeasure L β (event l y .retained x))
        (fun y => percolationMeasure L β (event r y .retained x))).le.trans
        (mul_le_mul' (hl .retained x) (hr .retained x))
    cases b with
    | tail => exact hsum z
    | ordinary =>
      simp only [event, diagram]
      refine (tsum_le_tsum fun y => mul_le_mul' le_rfl
        (link_measure L β _ (fun _ => upper_disjoint) z)).trans ?_
      simp only [extend, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_le_tsum fun x => ?_
      calc
        _ = twoPoint L β x * (∑' y, weight g (.mul l r) y *
            percolationMeasure L β (event (.mul l r) y .tail (z + x))) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun y => by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (hsum (z + x))
    | retained =>
      simp only [event, diagram]
      refine (tsum_le_tsum fun y => mul_le_mul' le_rfl
        (fork_measure L β _ _ (fun _ => upper_event ..) (fun _ => upper_event ..) z)).trans ?_
      simp only [fork, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_le_tsum fun p => ?_
      have h := sum_weight_split g l r
        (fun y => percolationMeasure L β (event l y .tail (z + p.1)))
        (fun y => percolationMeasure L β (event r y .tail (z + p.2)))
      calc
        _ = tripleKernel L β p * (∑' y, weight g (.mul l r) y *
            (percolationMeasure L β (event l (y ∘ Fin.castAdd r.length) .tail (z + p.1)) *
             percolationMeasure L β (event r (y ∘ Fin.natAdd l.length) .tail (z + p.2)))) := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun y => by ac_rfl
        _ ≤ _ := (congrArg (tripleKernel L β p * ·) h).le.trans
          (mul_le_mul' le_rfl (mul_le_mul' (hl .tail _) (hr .tail _)))
private noncomputable def treesUpTo (α : Type*) [Fintype α] [DecidableEq α] :
    ℕ → Finset (FreeMagma α)
  | 0 => ∅
  | j + 1 => Finset.univ.image FreeMagma.of ∪
      ((treesUpTo α j) ×ˢ (treesUpTo α j)).image fun p => FreeMagma.mul p.1 p.2
private theorem mem_treesUpTo {α : Type*} [Fintype α] [DecidableEq α] (t : FreeMagma α)
    {k : ℕ} (hk : t.length ≤ k) : t ∈ treesUpTo α k := by
  induction k generalizing t with
  | zero => exact (not_le_of_gt t.length_pos hk).elim
  | succ k ih =>
    cases t with
    | of i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    | mul l r =>
      have hl := l.length_pos
      have hr := r.length_pos
      change l.length + r.length ≤ k + 1 at hk
      exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(l, r), Finset.mem_product.2 ⟨ih l (by omega), ih r (by omega)⟩, rfl⟩)
noncomputable def goodTrees (k : ℕ) : Finset (FreeMagma (Fin k)) :=
  open Classical in (treesUpTo (Fin k) k).filter fun t => Function.Bijective (labels t)
theorem goodTree_bij {k : ℕ} {t : FreeMagma (Fin k)} (ht : t ∈ goodTrees k) :
    Function.Bijective (labels t) := (Finset.mem_filter.1 ht).2
private theorem mark_events_le (L : ℕ) (β : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) (y : Fin k → Site)
    (choosePhase : FreeMagma (Fin k) → Phase)
    (hPhase : ∀ t, choosePhase t = .ordinary ∨ choosePhase t = .retained) :
    percolationMeasure L β {ω | ∀ i, y i ∈ cluster ω 0} ≤
      ∑ t ∈ goodTrees k, percolationMeasure L β (event t (y ∘ labels t) (choosePhase t) 0) := by
  classical
  have hsub : {ω | ∀ i, y i ∈ cluster ω 0} ⊆
      ⋃ t ∈ goodTrees k, event t (y ∘ labels t) (choosePhase t) 0 := by
    intro ω hw
    obtain ⟨T, hT, hall⟩ := exists_tree hw Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hbij : Function.Bijective (labels (tree T)) := ⟨labels_injective hT, fun i => by
      have hi : i ∈ Set.range (labels (tree T)) := by rw [label_range, hall]; simp
      exact hi⟩
    have h := Fintype.card_congr (Equiv.ofBijective _ hbij)
    simp only [Fintype.card_fin] at h
    have hm : tree T ∈ goodTrees k :=
      Finset.mem_filter.2 ⟨mem_treesUpTo _ h.le, hbij⟩
    obtain ⟨ho, hO, hE, _⟩ := tree_witness_events hT
    refine Set.mem_iUnion.2 ⟨tree T, Set.mem_iUnion.2 ⟨hm, ?_⟩⟩
    rcases hPhase (tree T) with h | h
    · rw [h]; exact hO ω ho
    · rw [h]; exact hE ω ho
  exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
theorem testedSum_measurable (g : Site → ℝ≥0∞) :
    Measurable (fun p : Set Site × Site => testedSum g p.1 p.2) := by
  classical
  change Measurable (fun p : Set Site × Site => ∑' v : p.1, g (v.1 - p.2))
  have h (p : Set Site × Site) := tsum_subtype p.1 (fun x => g (x - p.2))
  simp_rw [h]
  refine Measurable.tsum fun v => ?_
  have he : (fun p : Set Site × Site => p.1.indicator (fun x => g (x - p.2)) v) =
      {p : Set Site × Site | v ∈ p.1}.indicator (fun p => g (v - p.2)) := by
    funext p; by_cases h : v ∈ p.1 <;> simp [Set.indicator, h]
  rw [he]
  exact ((measurable_of_countable (fun w => g (v - w))).comp measurable_snd).indicator
    (measurable_fst (measurableSet_mem v))

private theorem rooted_expansion {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Site → ℝ≥0∞) (n : ℕ) :
    ∫⁻ (p : Set Site × Site), testedSum g p.1 p.2 ^ n ∂rootedLaw L β =
      (susceptibility L β)⁻¹ * ∑' y : Fin (n + 1) → Site,
        (∏ i : Fin n, g (y i.succ)) * percolationMeasure L β {ω | ∀ i, y i ∈ cluster ω 0} := by
  classical
  have hinv (A : Set Site) (w x : Site) :
      testedSum g ((· + x) '' A) (w + x) = testedSum g A w := by
    rw [testedSum, testedSum, tsum_subtype _ (fun v : Site => g (v - (w + x))),
      tsum_subtype _ (fun v : Site => g (v - w)), ← (Equiv.addRight x).tsum_eq]
    refine tsum_congr fun v => ?_
    have hm : (v + x ∈ (· + x) '' A) ↔ v ∈ A := by simp
    simp only [Set.indicator_apply, Equiv.coe_addRight, hm, add_sub_add_right_eq_sub]
  rw [lintegral_rootedLaw_of_invariant hβ (fun p => testedSum g p.1 p.2 ^ n)
    (fun A w x => by simp only [hinv]), div_eq_mul_inv, mul_comm]
  congr 1
  simp only [testedSum, sub_zero, Auxiliary18.encard_mul_pow_tsum]
  let e : Site × (Fin n → Site) ≃ (Fin (n + 1) → Site) := {
    toFun p := Fin.cons p.1 p.2
    invFun y := (y 0, fun i => y i.succ)
    left_inv p := by simp
    right_inv y := Fin.cons_self_tail y }
  rw [← e.tsum_eq, tsum_prod']
  dsimp only [e]
  have hm (x : Site) (v : Fin n → Site) : Measurable fun ω : Config =>
      (∏ i, g (v i)) *
        (if ∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → Site) i ∈ cluster ω 0 then (1 : ℝ≥0∞) else 0) :=
    measurable_const.mul (Measurable.ite (Auxiliary18.measurableSet_all_mem _) measurable_const measurable_const)
  rw [lintegral_tsum fun x => (Measurable.tsum fun v => hm x v).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_tsum fun v => (hm x v).aemeasurable]
  refine tsum_congr fun v => ?_
  rw [lintegral_const_mul _ (Measurable.ite (Auxiliary18.measurableSet_all_mem _) measurable_const measurable_const)]
  congr 1
  change (∫⁻ ω, if ∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → Site) i ∈ cluster ω 0
    then 1 else 0 ∂percolationMeasure L β) =
    percolationMeasure L β {ω | ∀ i, (Fin.cons x v : Fin (n + 1) → Site) i ∈ cluster ω 0}
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using
    (lintegral_indicator_one (μ := percolationMeasure L β) (Auxiliary18.measurableSet_all_mem (Fin.cons x v)))

theorem rooted_diagrams_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Site → ℝ≥0∞) (n : ℕ)
    (choosePhase : FreeMagma (Fin (n + 1)) → Phase)
    (hPhase : ∀ t, choosePhase t = .ordinary ∨ choosePhase t = .retained) :
    ∫⁻ (p : Set Site × Site), testedSum g p.1 p.2 ^ n ∂rootedLaw L β ≤
      (susceptibility L β)⁻¹ * ∑ t ∈ goodTrees (n + 1),
        diagram (twoPoint L β) (tripleKernel L β) (Fin.cons 1 fun _ => g) t (choosePhase t) 0 := by
  classical
  let G : Fin (n + 1) → Site → ℝ≥0∞ := Fin.cons 1 fun _ => g
  rw [rooted_expansion hβ g n]
  refine mul_le_mul' le_rfl ?_
  have hm (y : Fin (n + 1) → Site) : (∏ i : Fin n, g (y i.succ)) = ∏ i : Fin (n + 1), G i (y i) := by
    rw [Fin.prod_univ_succ]
    simp [G]
  simp_rw [hm]
  calc
    _ ≤ ∑' y : Fin (n + 1) → Site, ∑ t ∈ goodTrees (n + 1),
          (∏ i, G i (y i)) * percolationMeasure L β (event t (y ∘ labels t) (choosePhase t) 0) := by
          refine tsum_le_tsum fun y => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul' le_rfl (mark_events_le L β (by omega) y choosePhase hPhase)
    _ ≤ _ := by
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      apply Finset.sum_le_sum
      intro t ht
      let e := Equiv.ofBijective (labels t) (goodTree_bij ht)
      let ep (y : Fin t.length → Site) : Fin (n + 1) → Site := y ∘ e.symm
      let ea : (Fin t.length → Site) ≃ (Fin (n + 1) → Site) := Equiv.arrowCongr e (Equiv.refl _)
      rw [← ea.tsum_eq]
      refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (weight_event_le L β G t _ _)
      change (∏ i, G i (ep y i)) *
          percolationMeasure L β (event t (ep y ∘ labels t) (choosePhase t) 0) =
        weight G t y * percolationMeasure L β (event t y (choosePhase t) 0)
      have hE : ep y ∘ labels t = y := funext fun i => by
        change y (e.symm (e i)) = y i
        simp
      rw [hE, weight, ← Fintype.prod_equiv e (fun i => G (labels t i) (y i)) (fun i => G i (ep y i))]
      intro i
      simp [ep, show labels t i = e i from rfl]
@[expose] def retainedCount {ι : Type*} : FreeMagma ι → Phase → ℕ
  | .of _, _ => 0
  | .mul l r, .tail => retainedCount l .retained + retainedCount r .retained
  | .mul l r, .ordinary => retainedCount l .retained + retainedCount r .retained
  | .mul l r, .retained => 1 + retainedCount l .tail + retainedCount r .tail
theorem retained_total {ι : Type*} (t : FreeMagma ι) :
    retainedCount t .tail = retainedCount t .ordinary ∧
    retainedCount t .ordinary + retainedCount t .retained = t.length - 1 := by
  induction t with
  | ih1 => exact ⟨rfl, rfl⟩
  | ih2 l r hl hr =>
    have h₁ := l.length_pos
    have h₂ := r.length_pos
    refine ⟨rfl, ?_⟩
    change (retainedCount l .retained + retainedCount r .retained) +
      (1 + retainedCount l .tail + retainedCount r .tail) = l.length + r.length - 1
    rw [hl.1, hr.1]
    omega
@[expose] def testedCount {ι : Type*} (test : ι → Bool) : FreeMagma ι → ℕ
  | .of i => if test i then 1 else 0
  | .mul l r => testedCount test l + testedCount test r
theorem testedCount_eq {ι : Type*} (test : ι → Bool) (t : FreeMagma ι) :
    testedCount test t = ∑ i : Fin t.length, if test (labels t i) then 1 else 0 := by
  induction t with
  | ih1 i =>
    change (if test i then 1 else 0) = ∑ _ : Fin 1, if test i then 1 else 0
    simp
  | ih2 l r hl hr =>
    change testedCount test l + testedCount test r =
      ∑ i : Fin (l.length + r.length), if test (Fin.append (labels l) (labels r) i) then 1 else 0
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hl, hr]

/-! Fourier data for the three-point and two-point kernels. -/
@[expose] noncomputable def char (x : Site) (k : Torus) : ℂ :=
  mFourier (-x) k
theorem char_add_site (x y : Site) (k : Torus) :
    char (x + y) k = char x k * char y k := by
  simp only [char, neg_add, mFourier_add]
theorem char_add_freq (x : Site) (k l : Torus) :
    char x (k + l) = char x k * char x l := mFourier_apply_add _ _ _
theorem norm_char (x : Site) (k : Torus) : ‖char x k‖ = 1 :=
  norm_mFourier_apply _ _
theorem continuous_char (x : Site) : Continuous (char x) := (mFourier (-x)).continuous
theorem compact_integrable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasureSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [RCLike 𝕜] {f : X → 𝕜} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
abbrev Spectrum (𝕜 : Type*) [TopologicalSpace 𝕜] := 𝕜 ⊕ C(Torus, 𝕜)
@[expose] noncomputable def merge {𝕜 : Type*} [RCLike 𝕜] (Q : C(Torus × Torus, 𝕜)) :
    Spectrum 𝕜 → Spectrum 𝕜 → Spectrum 𝕜
  | .inl a, .inl b => .inl (Q (0, 0) * a * b)
  | .inl a, .inr b => .inr ⟨fun k => Q (0, k) * a * b k, by fun_prop⟩
  | .inr a, .inl b => .inr ⟨fun k => Q (k, 0) * a k * b, by fun_prop⟩
  | .inr a, .inr b => .inr ⟨fun k => ∫ l, Q (l, k - l) * a l * b (k - l), by
      have cont : Continuous (fun p : Torus × Torus => Q (p.2, p.1 - p.2) *
          a p.2 * b (p.1 - p.2)) := by fun_prop
      simpa only [Measure.restrict_univ, Function.uncurry] using
        (continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus)) cont
          (s := Set.univ) isCompact_univ)⟩
@[expose] noncomputable def multiplier {𝕜 : Type*} [RCLike 𝕜] (Q : C(Torus, 𝕜)) :
    Spectrum 𝕜 → Spectrum 𝕜
  | .inl a => .inl (Q 0 * a)
  | .inr a => .inr (Q * a)
@[expose] noncomputable def eval : Spectrum ℂ → Site → ℂ
  | .inl a => fun _ => a
  | .inr a => fun x => ∫ k, a k * char x k
@[expose] noncomputable def symbol {ι : Type*} (W : ι → ℝ≥0∞) (x y : ι → Site) (hW : ∑' p, W p ≠ ⊤) :
    C(Torus × Torus, ℂ) :=
  ⟨fun k => ∑' p, ((W p).toReal : ℂ) * char (x p) k.1 * char (y p) k.2, by
    refine continuous_tsum (fun p => ?_) (ENNReal.summable_toReal hW) fun p k => ?_
    · exact ((continuous_char (x p)).comp continuous_fst |>.const_mul _).mul
        ((continuous_char (y p)).comp continuous_snd)
    · simp [norm_char]⟩
theorem char_zero_site (k : Torus) : char 0 k = 1 := by simp [char, mFourier_zero]
@[expose] noncomputable def edgeSymbol (τ : Site → ℝ≥0∞) (hτ : ∑' p, τ p ≠ ⊤) : C(Torus, ℂ) :=
  (symbol τ id (fun _ => 0) hτ).comp ⟨fun k => (k, 0), by fun_prop⟩
@[expose] noncomputable def radius (ξ : ℝ) (k : Torus) := torusFreqNorm k * ξ
theorem radius_zero (ξ : ℝ) : radius ξ 0 = 0 := by simp [radius, torusFreqNorm]
theorem radius_neg (ξ : ℝ) (k : Torus) : radius ξ (-k) = radius ξ k := by
  rw [radius, radius, Auxiliary20.torusFreqNorm_eq, Auxiliary20.torusFreqNorm_eq, Auxiliary20.nrm_neg]
theorem radius_add {ξ : ℝ} (hξ : 0 ≤ ξ) (k l : Torus) :
    radius ξ (k + l) ≤ radius ξ k + radius ξ l := by
  simp only [radius, Auxiliary20.torusFreqNorm_eq]
  calc
    _ ≤ (2 * Real.pi * (Auxiliary20.nrm k + Auxiliary20.nrm l)) * ξ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Auxiliary20.nrm_add_le k l)
        (by positivity)) hξ
    _ = _ := by ring
@[expose] def Band {𝕜 : Type*} [RCLike 𝕜] (ξ r : ℝ) : Spectrum 𝕜 → Prop
  | .inl _ => True
  | .inr a => ∀ k, r < radius ξ k → a k = 0
@[expose] def Major (s : ℝ) : Spectrum ℂ → Spectrum ℝ → Prop
  | .inl a, .inl A => 0 ≤ A ∧ ‖a‖ ≤ s * A
  | .inr a, .inr A => (∀ k, 0 ≤ A k) ∧ ∀ k, ‖a k‖ ≤ s * A k
  | _, _ => False
theorem leaf_holder {q : ℝ} (hq : 2 < q) (hq₄ : q ≤ 4)
    (E : C(Torus, ℝ)) {g : Site → ℝ≥0∞} (hg : Summable fun x => (g x).toReal)
    {f : C(Torus, ℂ)} (hf : ∀ k, f k = ∑' x, ((g x).toReal : ℂ) • mFourier x k) :
    eLpNorm ((E : Torus → ℝ) * fun k => ‖f k‖) (ENNReal.ofReal (q / (q - 1))) volume ≤
      eLpNorm E (ENNReal.ofReal q) volume * eLpNorm (fun x => (g x).toReal)
        (ENNReal.ofReal (q / 2)) Measure.count := by
  let := Auxiliary25.holderTriple_mid hq
  let : (ENNReal.ofReal (q / 2)).HolderConjugate (ENNReal.ofReal (q / (q - 2))) := by
    constructor
    rw [Auxiliary25.ofReal_inv (by positivity), Auxiliary25.ofReal_inv (div_pos (by linarith) (by linarith)),
      ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one, ← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring
  refine (Auxiliary25.eLpNorm_mul_le_of_holderTriple (p := ENNReal.ofReal q) (q := ENNReal.ofReal (q / (q - 2)))
    E.continuous.aestronglyMeasurable f.continuous.norm.aestronglyMeasurable).trans ?_
  apply mul_le_mul' le_rfl
  rw [eLpNorm_norm _ f.continuous.aestronglyMeasurable, show (f : Torus → ℂ) = _ from funext hf]
  exact (eLpNorm_tsum_smul_mFourier_le (by simpa using hg)
    (show ENNReal.ofReal (q / 2) ≤ 2 by exact_mod_cast (show q / 2 ≤ 2 by linarith))).trans_eq
    (eLpNorm_congr_norm_ae .of_discrete .of_discrete (.of_forall fun x => by simp))
@[expose] noncomputable def convC (a b : C(Torus, ℝ)) : C(Torus, ℝ) :=
  ⟨convolution a b (ContinuousLinearMap.mul ℝ ℝ) volume,
    (HasCompactSupport.of_compactSpace b).continuous_convolution_right _
      (compact_integrable a.continuous).locallyIntegrable b.continuous⟩
theorem merge_density (a b : C(Torus, ℝ)) :
    merge 1 (.inr a) (.inr b) = .inr (convC a b) := by
  apply congrArg Sum.inr
  ext k
  simp [convC, convolution_def]
theorem merge_comm (a b : Spectrum ℝ) : merge 1 a b = merge 1 b a := by
  cases a <;> cases b
  · simp [merge, mul_comm]
  · simp [merge, mul_comm]
  · simp [merge, mul_comm]
  · rw [merge_density, merge_density]
    apply congrArg Sum.inr
    ext k
    exact congrFun (convolution_symm _ (ContinuousLinearMap.ext fun x =>
      ContinuousLinearMap.ext fun y => mul_comm y x)) k

end Auxiliary344
end Z6
