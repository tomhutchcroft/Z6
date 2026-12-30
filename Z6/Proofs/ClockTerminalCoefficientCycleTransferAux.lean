module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Foundations.Brackets
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockOrderedContactSwitchingAux

/-!
# Switching the internal contacts of terminal cycles
Fix the tuple and all labels before changing the status of the internal bonds. The clock test sees
the configuration with those bonds closed.
-/

public section

open MeasureTheory Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6.Auxiliary722
noncomputable section

private abbrev Ω := Bond → Bool
private abbrev Tuple (n : ℕ) := Fin n → Finset Site
private abbrev Labels (n : ℕ) := Fin n → Site × Site
private abbrev Inside (n : ℕ) := {i : Fin n // 0 < i.val ∧ i.val + 1 < n}

variable {n L : ℕ} {β : ℝ≥0}

private theorem size : Fintype.card (Inside n) = n - 2 := by
  let e : Inside n ≃ Fin (n-2) :=
    { toFun := fun i => ⟨i.val.val - 1, by have := i.property; omega⟩
      invFun := fun i => ⟨⟨i.val + 1, by omega⟩, by simp; omega⟩
      left_inv := fun i => Subtype.ext (Fin.ext (by dsimp; have := i.property; omega))
      right_inv := fun i => Fin.ext (by simp) }
  rw [Fintype.card_congr e, Fintype.card_fin]

private def Fits (A : Tuple n) (ℓ : Labels n) :=
  ∀ i, (ℓ i).1 ∈ A i ∧ (ℓ i).2 ∈ A (finRotate n i)

private def AllClusters (A : Tuple n) (ω : Ω) :=
  ∀ i, (A i : Set Site) ∈ clusters ω

private theorem meas_clusters (A : Tuple n) : MeasurableSet {ω | AllClusters A ω} := by
  unfold AllClusters clusters
  simp only [Set.ofPred_forall, Set.mem_range, Set.ofPred_exists]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _

private def Matches (L : ℕ) (ℓ : Labels n) (R : Inside n ↪ Bond) :=
  ∀ i, bondRate L (R i) = entryJ L ∧ (R i).val = s((ℓ i.val).1, (ℓ i.val).2)

private theorem next_val (i : Inside n) :
    (finRotate n i.val).val = i.val.val + 1 := by
  let _ := i.val.neZero
  rw [finRotate_apply, Fin.val_add_one_of_lt' i.property.2]

private theorem same {A : Tuple n} {ω : Ω} (hA : Function.Injective A)
    (hc : AllClusters A ω) {i j : Fin n} {x : Site} (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
  have he (l : Fin n) (hl : x ∈ A l) : (A l : Set Site) = cluster ω x := by
    obtain ⟨y, hy⟩ := hc l
    exact hy.symm.trans (cluster_eq_of_mem (show x ∈ cluster ω y by rw [hy]; exact hl)).symm
  exact hA (Finset.coe_injective ((he i hi).trans (he j hj).symm))

private def rate (L : ℕ) (ℓ : Labels n) (i : Fin n) :=
  ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1))

private def rest (L : ℕ) (ℓ : Labels n) :=
  ∏ i, if 0 < i.val ∧ i.val + 1 < n then 1 else rate L ℓ i

private theorem resolve {A : Tuple n} {ℓ : Labels n} {ω : Ω}
    (hA : Function.Injective A) (hc : AllClusters A ω) (hf : Fits A ℓ)
    (hp : ∏ i, rate L ℓ i ≠ 0) : ∃ R, Matches L ℓ R := by
  have h (i : Inside n) : (ℓ i.val).1 ≠ (ℓ i.val).2 := by
    intro he
    have ht := congrArg Fin.val (same hA hc (hf i).1 (he.symm ▸ (hf i).2 :
      (ℓ i.val).1 ∈ A (finRotate n i.val)))
    rw [next_val] at ht
    omega
  let p (i : Inside n) : Bond := ⟨s((ℓ i.val).1, (ℓ i.val).2), Sym2.mk_isDiag_iff.not.mpr (h i)⟩
  have hi : Function.Injective p := by
    intro i j hij
    have he : s((ℓ i.val).1, (ℓ i.val).2) = s((ℓ j.val).1, (ℓ j.val).2) :=
      congrArg Subtype.val hij
    rcases Sym2.eq_iff.mp he with ⟨hx,_⟩ | ⟨hx,hy⟩
    · exact Subtype.ext (same hA hc (hf i).1 (hx.symm ▸ (hf j).1 :
        (ℓ i.val).1 ∈ A j.val))
    · have h₁ := congrArg Fin.val (same hA hc (hf i).1 (hx.symm ▸ (hf j).2 :
        (ℓ i.val).1 ∈ A (finRotate n j.val)))
      have h₂ := congrArg Fin.val (same hA hc (hf i).2 (hy.symm ▸ (hf j).1 :
        (ℓ i.val).2 ∈ A j.val))
      rw [next_val] at h₁ h₂
      omega
  refine ⟨⟨p,hi⟩, fun i => ⟨?_,rfl⟩⟩
  change interaction L ((ℓ i.val).2 - (ℓ i.val).1) = entryJ L
  rw [interaction_eq_ite]
  split
  · rfl
  · rename_i hn
    apply False.elim (hp (Finset.prod_eq_zero (Finset.mem_univ i.val) ?_))
    simp only [rate, interaction_eq_ite, ite_eq_right hn, ENNReal.ofReal_zero]

private theorem factor (hL : 1 ≤ L) {ℓ : Labels n} {R : Inside n ↪ Bond}
    (h : Matches L ℓ R) :
    ∏ i, rate L ℓ i = ENNReal.ofReal (entryJ L ^ (n-2)) * rest L ℓ := by
  have he (i : Inside n) : rate L ℓ i.val = ENNReal.ofReal (entryJ L) := by
    have hr := (h i).1
    rw [bondRate_eq, (h i).2] at hr
    exact congrArg ENNReal.ofReal hr
  let P := fun i : Fin n => 0 < i.val ∧ i.val + 1 < n
  rw [← Fintype.prod_subtype_mul_prod_subtype P, ENNReal.ofReal_pow (entryJ_pos hL).le]
  have h1 : ∏ i : Inside n, rate L ℓ i.val = (ENNReal.ofReal (entryJ L)) ^ (n-2) := by
    simp only [he, Finset.prod_const, Finset.card_univ, size]
  rw [h1]
  congr 1
  unfold rest
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  have h2 : (∏ i : Inside n, if P i.val then (1 : ℝ≥0∞) else rate L ℓ i.val) = 1 :=
    Finset.prod_eq_one fun i _ => ite_eq_left i.property
  rw [h2, one_mul]
  exact Finset.prod_congr rfl fun i _ => (ite_eq_right i.property).symm

private abbrev edges (R : Inside n ↪ Bond) := Finset.univ.map R

private theorem shut {A : Tuple n} {ℓ : Labels n} {ω : Ω} {R : Inside n ↪ Bond}
    (hA : Function.Injective A) (hc : AllClusters A ω) (hf : Fits A ℓ)
    (h : Matches L ℓ R) : ∀ e ∈ edges R, ω e = false := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
  by_contra! ht
  have hv := (h i).2
  have hn := Sym2.mk_isDiag_iff.not.mp (hv ▸ (R i).property :
    ¬ s((ℓ i.val).1, (ℓ i.val).2).IsDiag)
  have he : (⟨_, Sym2.mk_isDiag_iff.not.mpr hn⟩ : Bond) = R i := Subtype.ext hv.symm
  have hy : (ℓ i.val).2 ∈ A i.val := by
    obtain ⟨x,hx⟩ := hc i.val
    change (ℓ i.val).2 ∈ (A i.val : Set Site)
    rw [← hx, ← cluster_eq_of_mem (show (ℓ i.val).1 ∈ cluster ω x by rw [hx]; exact (hf i).1)]
    exact Relation.ReflTransGen.single ⟨hn, by rw [he]; simpa using ht⟩
  have ht' := congrArg Fin.val (same hA hc hy (hf i).2)
  rw [next_val] at ht'
  omega

private def Balance (μ : Measure Ω) (c : ℝ≥0∞) (f g : Ω → ℝ≥0∞) :=
  Measurable f ∧ Measurable g ∧ (∫⁻ ω, f ω ∂μ) = c * ∫⁻ ω, g ω ∂μ

private theorem sum_balance {μ : Measure Ω} {c : ℝ≥0∞} {ι : Type} [Countable ι]
    {f g : ι → Ω → ℝ≥0∞} (h : ∀ i, Balance μ c (f i) (g i)) :
    Balance μ c (fun ω => ∑' i, f i ω) (fun ω => ∑' i, g i ω) := by
  refine ⟨Measurable.tsum (fun i => (h i).1), Measurable.tsum (fun i => (h i).2.1), ?_⟩
  rw [lintegral_tsum (fun i => (h i).1.aemeasurable),
    lintegral_tsum (fun i => (h i).2.1.aemeasurable), ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => (h i).2.2

private def reclose (R : Inside n ↪ Bond) (ω : Ω) : Ω :=
  fun e => if e ∈ Set.range R then false else ω e

private theorem mem_edges (R : Inside n ↪ Bond) (e : Bond) :
    e ∈ edges R ↔ e ∈ Set.range R := by simp [edges, Set.mem_range]

private def pre (A : Tuple n) (ℓ : Labels n) (L : ℕ) (w : Ω → ℝ≥0∞) (ω : Ω) :=
  if AllClusters A ω ∧ Fits A ℓ then (∏ i, rate L ℓ i) * w ω else 0

private def post (A : Tuple n) (ℓ : Labels n) (L : ℕ) (w : Ω → ℝ≥0∞) (ω : Ω) :=
  ∑' R : Inside n ↪ Bond, if AllClusters A (reclose R ω) ∧
    (∀ i, ω (R i) = true ∧ bondRate L (R i) = entryJ L ∧
      (R i).val = s((ℓ i.val).1, (ℓ i.val).2)) ∧ Fits A ℓ then
    rest L ℓ * w (reclose R ω) else 0

private theorem post_eq {ℓ : Labels n} {R : Inside n ↪ Bond} (h : Matches L ℓ R)
    (A : Tuple n) (w : Ω → ℝ≥0∞) (ω : Ω) :
    post A ℓ L w ω = if ∀ e ∈ edges R, ω e = true then
        if AllClusters A (reclose R ω) ∧ Fits A ℓ then rest L ℓ * w (reclose R ω) else 0
      else 0 := by
  unfold post
  rw [tsum_eq_single R]
  · have he : (∀ i, ω (R i) = true ∧ bondRate L (R i) = entryJ L ∧
        (R i).val = s((ℓ i.val).1, (ℓ i.val).2)) ↔ ∀ e ∈ edges R, ω e = true := by
      constructor
      · intro hh e he
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
        exact (hh i).1
      · exact fun hh i => ⟨hh _ (Finset.mem_map_of_mem R (Finset.mem_univ i)), h i⟩
    simp only [he]
    split_ifs <;> tauto
  · intro S hS
    refine ite_eq_right fun hs => hS ?_
    exact Function.Embedding.ext fun i => Subtype.ext ((hs.2.1 i).2.2.trans (h i).2.symm)

private theorem fixed (hL : 1 ≤ L) (hb : 0 < β) {A : Tuple n} (hA : Function.Injective A)
    (ℓ : Labels n) (w : Ω → ℝ≥0∞) (hw : Measurable w) :
    Balance (percolationMeasure L β) (ENNReal.ofReal (switchingFactor L β ^ (n-2)))
      (pre A ℓ L w) (post A ℓ L w) := by
  by_cases hex : ∃ R, Matches L ℓ R
  case neg =>
    have hp : pre A ℓ L w = fun _ => 0 := by
      funext ω
      unfold pre
      split
      · rename_i h
        rw [of_not_not (fun hn => hex (resolve hA h.1 h.2 hn)), zero_mul]
      · rfl
    have ho : post A ℓ L w = fun _ => 0 := by
      funext ω
      exact tsum_eq_zero_iff.mpr fun R => ite_eq_right fun h => hex ⟨R, fun i => (h.2.1 i).2⟩
    rw [hp, ho]
    exact ⟨measurable_const, measurable_const, by simp⟩
  obtain ⟨R,hR⟩ := hex
  let G (ω : Ω) := if AllClusters A (reclose R ω) ∧ Fits A ℓ then
    rest L ℓ * w (reclose R ω) else 0
  have hm : Measurable (reclose R) := by
    refine Measurable.of_eval fun e => ?_
    by_cases he : e ∈ Set.range R
    · simp only [reclose, he, ite_true]; exact measurable_const
    · simp only [reclose, he, ite_false]; exact measurable_pi_apply _
  have hG : Measurable G := Measurable.ite
    (((meas_clusters A).preimage hm).inter (MeasurableSet.const _))
    (measurable_const.mul (hw.comp hm)) measurable_const
  have hp : Measurable (pre A ℓ L w) := Measurable.ite
    ((meas_clusters A).inter (MeasurableSet.const _)) (measurable_const.mul hw) measurable_const
  have ho : post A ℓ L w = fun ω => if ∀ e ∈ edges R, ω e = true then G ω else 0 :=
    funext (post_eq hR A w)
  rw [ho]
  refine ⟨hp, Measurable.ite ?_ hG measurable_const, ?_⟩
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  have hr : ∀ e ∈ edges R, bondRate L e = entryJ L := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact (hR i).1
  have hs := Auxiliary652.switching_rate_identity hL hb (edges R) hr G hG
  rw [show (edges R).card = n-2 by simp [edges, size]] at hs
  refine Eq.trans ?_ hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  by_cases he : ∀ e ∈ edges R, ω e = false
  · have hh : reclose R (fun e => if e ∈ edges R then true else ω e) = ω := by
      funext e
      unfold reclose
      simp only [← mem_edges]
      split_ifs with h
      · exact (he e h).symm
      · rfl
    simp only [ite_eq_left he, G, hh, pre, factor hL hR, mul_assoc, mul_ite, mul_zero]
  · rw [ite_eq_right he, mul_zero]
    exact ite_eq_right fun h => he (shut hA h.1 h.2 hR)

private abbrev Marks (a : Fin n → ℕ) := (i : Fin n) → Fin (a i) → Site

private def after (L : ℕ) (r : Fin n) (a : Fin n → ℕ)
    (test : Ω → Tuple n → Labels n → Marks a → ℝ≥0∞) (A : Tuple n) (ω : Ω) :=
  if (0 : Site) ∈ A r ∧ Function.Injective A then
    ∑' ℓ : Labels n, ∑' v : Marks a, ∑' R : Inside n ↪ Bond,
      if AllClusters A (reclose R ω) ∧
          (∀ i, ω (R i) = true ∧ bondRate L (R i) = entryJ L ∧
            (R i).val = s((ℓ i.val).1, (ℓ i.val).2)) ∧
          Fits A ℓ ∧ (∀ l s, v l s ∈ A l) then
        rest L ℓ * test (reclose R ω) A ℓ v / ((A r).card : ℝ≥0∞)
      else 0
  else 0

private theorem tuple_balance {k : ℕ} (hL : 1 ≤ L) (hb : 0 < β)
    (r : Fin (2*k)) (a : Fin (2*k) → ℕ) (F : LabelledTest (ContactGraph.cycle k) a)
    (hF : ∀ A ℓ v, Measurable fun ω => F (fun _ => ω) A ℓ v) (A : Tuple (2*k)) :
    Balance (percolationMeasure L β) (ENNReal.ofReal (switchingFactor L β ^ (2*k-2)))
      (fun ω => if (AllClusters A ω ∧ Function.Injective A) ∧ (0 : Site) ∈ A r then
        labelledWeight L (ContactGraph.cycle k) a F (fun _ => ω) A /
          ((A r).card : ℝ≥0∞) else 0)
      (after L r a (fun ω => F (fun _ => ω)) A) := by
  by_cases h : (0 : Site) ∈ A r ∧ Function.Injective A
  case neg =>
    have he (ω : Ω) : ¬ ((AllClusters A ω ∧ Function.Injective A) ∧ (0 : Site) ∈ A r) :=
      fun hh => h ⟨hh.2, hh.1.2⟩
    unfold after
    simp only [ite_eq_right h, ite_eq_right (he _)]
    exact ⟨measurable_const, measurable_const, by simp⟩
  let w (ℓ : Labels (2*k)) (v : Marks a) (ω : Ω) :=
    if ∀ i s, v i s ∈ A i then F (fun _ => ω) A ℓ v / ((A r).card : ℝ≥0∞) else 0
  have hw (ℓ v) : Measurable (w ℓ v) :=
    Measurable.ite (MeasurableSet.const _) ((hF A ℓ v).div_const _) measurable_const
  have ht := sum_balance fun ℓ => sum_balance fun v => fixed hL hb h.2 ℓ (w ℓ v) (hw ℓ v)
  convert ht using 1
  · funext ω
    simp only [h.1, h.2, and_true]
    by_cases hc : AllClusters A ω
    · rw [ite_eq_left hc]; unfold labelledWeight; rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun ℓ => ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun v => ?_
      simp only [Fintype.prod_ite_zero, Finset.prod_const_one, ContactGraph.cycle,
        pre, hc, true_and, Fits, w, rate]
      erw [Fintype.prod_ite_zero]
      by_cases hv : ∀ i s, v i s ∈ A i
      · simp only [hv, imp_true_iff, ite_true, Finset.prod_const_one, mul_one]
        split_ifs <;> simp [div_eq_mul_inv, mul_assoc]
        rfl
      · have hz : (∏ i : Fin (2*k), if ∀ s, v i s ∈ A i then (1 : ℝ≥0∞) else 0) = 0 := by
          obtain ⟨i, hi⟩ := not_forall.mp hv
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
        erw [hz]
        simp [hv]
    · simp [hc, pre]
  · funext ω
    unfold after; rw [ite_eq_left h]
    refine tsum_congr fun ℓ => tsum_congr fun v => tsum_congr fun R => ?_
    by_cases hv : ∀ i s, v i s ∈ A i
    · simp only [w, hv, imp_true_iff, and_true, ite_true, div_eq_mul_inv, mul_assoc]
    · simp [w, hv]

private theorem compare_if {P Q : Prop} {f g : ℝ≥0∞} {d : Decidable P} {e : Decidable Q}
    (h : P = Q) (he : P → f = g) : @ite _ P d f 0 = @ite _ Q e g 0 := by
  subst Q
  by_cases hp : P <;> simp [hp, he]

theorem switch {k : ℕ} (hL : 1 ≤ L) (hb : 0 < β)
    (r : Fin (2*k)) (a : Fin (2*k) → ℕ) (F : LabelledTest (ContactGraph.cycle k) a)
    (hF : ∀ A ℓ v, Measurable fun ω => F (fun _ => ω) A ℓ v)
    (hle : ∀ η A ℓ v, F η A ℓ v ≤ 1) :
    let g := ContactGraph.cycle k
    let mass (test : LabelledTest g a) := exposureSum L β g r
      (fun cfg A => (∀ l, (A l : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
      (fun cfg _ _ => cfg none) a test
    let opened :=
      let interior := {e : Fin g.m // 0 < e.val ∧ e.val + 1 < g.m}
      ∫⁻ cfg, ∑' A : Fin g.n → Finset Site,
        if (0 : Site) ∈ A r ∧ Function.Injective A then
          ∑' ℓ : Fin g.m → Site × Site,
            ∑' v : (i : Fin g.n) → Fin (a i) → Site,
              ∑' R : interior ↪ Bond,
                let closed (e : Bond) := if e ∈ Set.range R then false else cfg e
                if (∀ l, (A l : Set Site) ∈ clusters closed) ∧
                    (∀ e : interior, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                      (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                    (∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2) ∧
                    (∀ l s, v l s ∈ A l) then
                  (∏ e : Fin g.m, if 0 < e.val ∧ e.val + 1 < g.m then 1 else
                    ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                    F (fun _ => closed) A ℓ v / ((A r).card : ℝ≥0∞)
                else 0
        else 0 ∂percolationMeasure L β
    mass (fun _ _ _ _ => 1) < ⊤ →
    mass F < ⊤ ∧ opened < ⊤ ∧
      mass F = ENNReal.ofReal (switchingFactor L β ^ (2*k-2)) * opened := by
  intro g mass opened h
  have hfin : mass F < ⊤ := by
    refine lt_of_le_of_lt ?_ h
    apply lintegral_mono
    intro ω
    refine tsum_le_tsum fun A => ?_
    split
    · apply ENNReal.div_le_div_right
      exact tsum_le_tsum fun ℓ => tsum_le_tsum fun v =>
        mul_le_mul_right (hle _ _ _ _) _
    · exact le_rfl
  have he : mass F = ENNReal.ofReal (switchingFactor L β ^ (2*k-2)) * opened := by
    have hh := sum_balance (tuple_balance hL hb r a F hF)
    have hp := measurePreserving_eval (fun _ : Option (Fin (2*k)) => percolationMeasure L β) none
    refine Eq.trans ?_ (Eq.trans hh.2.2 ?_)
    · rw [← hp.lintegral_comp hh.1]
      refine lintegral_congr fun ω => tsum_congr fun A => ?_
      refine compare_if rfl fun _ => rfl
    · apply congrArg (_ * ·)
      refine lintegral_congr fun ω => tsum_congr fun A => ?_
      unfold after
      refine compare_if rfl fun _ => ?_
      refine tsum_congr fun ℓ => tsum_congr fun v => tsum_congr fun R => ?_
      refine compare_if rfl fun _ => rfl
  refine ⟨hfin, ?_, he⟩
  have hp : 0 < switchingFactor L β :=
    div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (NNReal.coe_pos.mpr hb) (entryJ_pos hL))))
  rw [he] at hfin
  exact (lt_top_iff_ne_top.mpr fun h' => hfin.ne (by
    rw [h', ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hp _)).ne']))

theorem clock_meas {d : ℕ} (x y : Fin d → Site) (u : ℝ) (z : ℂ) :
    Measurable fun ω => ENNReal.ofReal
      (∏ i, clockTest u z (pivotalDist ω (x i) (y i))).re := by
  apply Measurable.ennreal_ofReal
  refine Complex.continuous_re.measurable.comp (f := fun ω => ∏ i, clockTest u z (pivotalDist ω (x i) (y i))) ?_
  refine Finset.measurable_prod _ fun i _ => ?_
  exact (measurable_of_countable (clockTest u z)).comp (Auxiliary107.pivotalDist_measurable _ _)

theorem clock_cast {d : ℕ} (u z : ℝ) (N : Fin d → ℕ) :
    ∏ i, clockTest u (z : ℂ) (N i) = ((∏ i, clockTest u z (N i) : ℝ) : ℂ) := by
  simp [clockTest, Complex.ofReal_prod]

theorem clock_range {d : ℕ} {u z : ℝ} (hu : 1 ≤ u) (hz : z ∈ Set.Icc 0 (1/2))
    (N : Fin d → ℕ) : (∏ i, clockTest u z (N i)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hu' : 0 < u := by linarith
  have hz' : z / u ≤ 1 := (div_le_one hu').mpr (by linarith [hz.2])
  have hb : 0 ≤ 1 - z / u := sub_nonneg.mpr hz'
  have hc : 1 - z / u ≤ 1 := sub_le_self _ (div_nonneg hz.1 hu'.le)
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨Finset.prod_nonneg fun _ _ => pow_nonneg hb _,
    Finset.prod_le_one₀ (fun _ _ => pow_nonneg hb _) (fun _ _ => pow_le_one₀ hb hc)⟩

private theorem zero_genuine {g : ContactGraph} (r : Fin g.n) (a : Fin g.n → ℕ) :
    exposureG L β g r a (fun _ _ _ _ => 0) = 0 := by
  simp [exposureG, exposureSum, labelledWeight]

theorem genuine_cast {g : ContactGraph} (r : Fin g.n) (a : Fin g.n → ℕ)
    {d : ℕ} {u z : ℝ} (hu : 1 ≤ u) (hz : z ∈ Set.Icc 0 (1/2))
    (N : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) → Fin d → ℕ) :
    let F := fun η ℓ => ∏ i, clockTest u (z : ℂ) (N η ℓ i)
    let part (p : ℂ → ℝ) :=
      exposureG L β g r a (fun η _ ℓ _ => ENNReal.ofReal (p (F η ℓ)))
    Complex.mk (part Complex.re - part (fun t => -t.re))
      (part Complex.im - part (fun t => -t.im)) =
      (exposureG L β g r a
        (fun η _ ℓ _ => ENNReal.ofReal (∏ i, clockTest u z (N η ℓ i))) : ℂ) := by
  have hn (η ℓ) : ENNReal.ofReal (-(∏ i, clockTest u z (N η ℓ i))) = 0 :=
    ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (clock_range hu hz _).1)
  simp only [clock_cast, Complex.ofReal_re, Complex.ofReal_im, hn, zero_genuine, sub_zero,
    neg_zero, sub_self]
  rfl

theorem model_cast {d : ℕ} (ρ : EuclideanSpace ℝ (Fin 6) → ℝ) (z : ℝ) :
    (fun w => (ρ w : ℂ) * clockRadialKernel (z : ℂ) (profilePsi w) ^ d) =
    (fun w => ((ρ w * ∏ _i : Fin d, clockRadialKernel z (profilePsi w) : ℝ) : ℂ)) := by
  funext w
  simp [clockRadialKernel]

theorem diagonal_real {g : ContactGraph} (r : Fin g.n) (a : Fin g.n → ℕ)
    {d : ℕ} {u z : ℝ} (hu : 1 ≤ u) (hz : z ∈ Set.Icc 0 (1/2))
    (N : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) → Fin d → ℕ)
    (ρ : EuclideanSpace ℝ (Fin 6) → ℝ) (ε : ℝ) :
    let F := fun η ℓ => ∏ i, clockTest u (z : ℂ) (N η ℓ i)
    let part (p : ℂ → ℝ) :=
      exposureG L β g r a (fun η _ ℓ _ => ENNReal.ofReal (p (F η ℓ)))
    let model (w) := ρ w * ∏ _i : Fin d, clockRadialKernel z (profilePsi w)
    let density (w) := (ρ w : ℂ) * clockRadialKernel (z : ℂ) (profilePsi w) ^ d
    Integrable model omegaMeasure →
    |exposureG L β g r a
      (fun η _ ℓ _ => 1 * ENNReal.ofReal (∏ i, clockTest u z (N η ℓ i))) -
      ∫ w, model w ∂omegaMeasure| ≤ ε →
    Integrable density omegaMeasure ∧
      ‖Complex.mk (part Complex.re - part (fun t => -t.re))
        (part Complex.im - part (fun t => -t.im)) -
        ∫ w, density w ∂omegaMeasure‖ ≤ ε := by
  intro F part model density hi he
  have hd : density = fun w => (model w : ℂ) := model_cast ρ z
  rw [hd, integral_complex_ofReal]
  refine ⟨hi.ofReal, ?_⟩
  have hg := genuine_cast (L := L) (β := β) (g := g) r a hu hz N
  change Complex.mk (part Complex.re - part (fun t => -t.re))
      (part Complex.im - part (fun t => -t.im)) = _ at hg
  rw [hg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa only [one_mul] using he

theorem diagonal_disk {d : ℕ} {D : Set ℂ} {C : ℝ}
    (ρ : EuclideanSpace ℝ (Fin 6) → ℝ) (x y : ℂ → ℝ) :
    let M (z : ℂ) (w) := (ρ w : ℂ) * ∏ _i : Fin d, clockRadialKernel z (profilePsi w)
    let E (z : ℂ) := (x z : ℂ) + Complex.I * (y z : ℂ) - ∫ w, M z w ∂omegaMeasure
    let m (z : ℂ) (w) := (ρ w : ℂ) * clockRadialKernel z (profilePsi w) ^ d
    let e (z : ℂ) := Complex.mk (x z) (y z) - ∫ w, m z w ∂omegaMeasure
    (∀ z ∈ D, Integrable (M z) omegaMeasure) →
    (AnalyticOnNhd ℂ E D ∧ ∀ z ∈ D, ‖E z‖ ≤ C) →
    (∀ z ∈ D, Integrable (m z) omegaMeasure) ∧
    AnalyticOnNhd ℂ e D ∧ ∀ z ∈ D, ‖e z‖ ≤ C := by
  intro M E m e hi h
  have hm : m = M := by funext z w; simp [m, M]
  have he : e = E := by
    funext z
    dsimp only [e, E]
    rw [hm]
    congr 1
    apply Complex.ext <;> simp
  rw [he, hm]
  exact ⟨hi,h⟩

private theorem in_disk {x : ℝ} (hx : x ∈ Set.Icc (1/8 : ℝ) (3/8)) :
    (x : ℂ) ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8) := by
  rw [Metric.mem_closedBall, dist_eq_norm,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem weighted {t q : ℕ} {B C U c lam : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hU : 0 < U) (hlam : 0 < lam) (ht : t ≤ 8 * (q + 2) ^ 3)
    (hUC : ((8 * (q + 2) ^ 3 : ℕ) : ℝ) * B * C ≤ U)
    (P : Fin t → Polynomial ℂ) (E : Fin t → ℂ → ℂ) :
    let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
    let error (z : ℂ) := ∑ j, (P j).eval z * E j z
    (∀ j z, z ∈ D → ‖(P j).eval z‖ ≤ B) →
    (∀ j, AnalyticOnNhd ℂ (E j) D) →
    (∀ j z, z ∈ D → ‖E j z‖ ≤ C) →
    (∀ j z, z ∈ Set.Icc (0 : ℝ) (1 / 2) → ‖E j (z : ℂ)‖ ≤ C * lam ^ c) →
    (AnalyticOnNhd ℂ error D →
      (∀ z ∈ D, ‖error z‖ ≤ U) →
      (∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖error (x : ℂ)‖ ≤ U * lam ^ c) →
      ∀ m : ℕ, 1 ≤ m → ‖clockFilter m error‖ ≤ 8 ^ m * Real.sqrt (U * (U * lam ^ c))) →
    AnalyticOnNhd ℂ error D ∧ (∀ z ∈ D, ‖error z‖ ≤ U) ∧
    (∀ z ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖error (z : ℂ)‖ ≤ U * lam ^ c) ∧
    ∀ m ≥ 3 * q + 10, ‖clockFilter m error‖ ≤ U * 8 ^ m * lam ^ (c / 2) := by
  intro D error hp ha hd hr hf
  have he : AnalyticOnNhd ℂ error D := by
    unfold error
    refine Finset.analyticOnNhd_fun_sum _ fun i _ z hz => ?_
    exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P i) z (Set.mem_univ _)).mul (ha i z hz)
  have bound (z : ℂ) (hz : z ∈ D) (v : ℝ) (hv : 0 ≤ v)
      (h : ∀ j, ‖E j z‖ ≤ C * v) : ‖error z‖ ≤ U * v := by
    calc
      _ ≤ ∑ j, ‖(P j).eval z * E j z‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin t, B * (C * v) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hp j z hz) (h j) (norm_nonneg _) hB
      _ = (t : ℝ) * B * C * v := by simp [mul_assoc]
      _ ≤ U * v := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ht) hB) hC.le).trans hUC) hv
  have h1 (z : ℂ) (hz : z ∈ D) : ‖error z‖ ≤ U := by
    simpa only [mul_one] using bound z hz 1 zero_le_one (by simpa using fun j => hd j z hz)
  have h2 (x : ℝ) (hx : x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8)) :
      ‖error (x : ℂ)‖ ≤ U * lam ^ c :=
    bound x (in_disk hx) _ (by positivity) fun j =>
      hr j x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨he,h1,h2, fun m hm => (hf he h1 h2 m (by omega)).trans_eq ?_⟩
  rw [← mul_assoc U, Real.sqrt_mul (mul_self_nonneg U), Real.sqrt_mul_self hU.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le, mul_one_div]
  ring

end
end Z6.Auxiliary722
