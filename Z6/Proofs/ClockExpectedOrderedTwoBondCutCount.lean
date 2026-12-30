module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockExpectedOrderedTwoBondCutCountAux
import Z6.Proofs.ClusterSizeBandIntensityDerivativeBoundAux
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Ordered two-bond cut counts

clk:thinning
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary640

open Classical
noncomputable section

private def pattern (R : Finset Bond) (b : Bool) : Set Config :=
  {ω | ∀ e ∈ R, ω e = b}

private theorem measurable_pattern (R : Finset Bond) (b : Bool) :
    MeasurableSet (pattern R b) := by
  convert Finset.measurableSet_biInter R (fun e _ =>
    (measurable_pi_apply e) (measurableSet_singleton b)) using 1
  ext ω
  simp [pattern]

private theorem denominator_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hβ) (entryJ_pos hL)))

private theorem factor_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 < switchingFactor L β :=
  div_pos (entryJ_pos hL) (denominator_pos hL hβ)

private theorem pattern_mass (L : ℕ) (β : ℝ≥0) (R : Finset Bond)
    (hr : ∀ e ∈ R, bondRate L e = entryJ L) (b : Bool) :
    percolationMeasure L β (pattern R b) =
      (ENNReal.ofReal (if b then 1 - Real.exp (-((β : ℝ) * entryJ L))
        else Real.exp (-((β : ℝ) * entryJ L)))) ^ R.card := by
  have hs : pattern R b = Set.pi (R : Set Bond) (fun _ => {b}) := by
    ext ω
    simp [pattern, Set.mem_pi]
  rw [hs, percolationMeasure_eq_bernoulliPi, bernoulliPi, Measure.infinitePi_pi]
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he => ?_
    have hp := coe_percolationProfile L β e
    rw [hr e he] at hp
    have hp' : (percolationProfile L β e : ℝ) =
        1 - Real.exp (-((β : ℝ) * entryJ L)) := by simpa only [neg_mul] using hp
    cases b
    · simp
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hp']
      ring_nf
    · simp
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hp']
  · exact fun _ _ => measurableSet_singleton _

private theorem switch_event {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (R : Finset Bond) (hr : ∀ e ∈ R, bondRate L e = entryJ L)
    (A : Set Config) (hm : MeasurableSet A)
    (hd : ∀ ω η : Config, (∀ e ∈ (R : Set Bond)ᶜ, ω e = η e) → (ω ∈ A ↔ η ∈ A)) :
    ENNReal.ofReal (entryJ L ^ R.card) * percolationMeasure L β (A ∩ pattern R false) =
      ENNReal.ofReal (switchingFactor L β ^ R.card) *
        percolationMeasure L β (A ∩ pattern R true) := by
  have ind (b : Bool) := Auxiliary218.indep_percolation L β disjoint_compl_left hm
    (measurable_pattern R b) hd (fun ω η h => by
      simp only [pattern, Set.mem_ofPred_eq]
      exact forall_congr' fun e => forall_congr' fun he => by rw [h e he])
  rw [ind false, ind true, pattern_mass L β R hr false, pattern_mass L β R hr true]
  have hprod : switchingFactor L β * (1 - Real.exp (-((β : ℝ) * entryJ L))) =
      entryJ L * Real.exp (-((β : ℝ) * entryJ L)) := by
    unfold switchingFactor
    rw [Real.exp_neg]
    rw [show 1 - (Real.exp ((β : ℝ) * entryJ L))⁻¹ =
        (Real.exp ((β : ℝ) * entryJ L) - 1) *
          (Real.exp ((β : ℝ) * entryJ L))⁻¹ by
      field_simp [Real.exp_ne_zero]]
    rw [← mul_assoc, div_mul_cancel₀ _ (denominator_pos hL hβ).ne']
  have hp : 0 ≤ 1 - Real.exp (-((β : ℝ) * entryJ L)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg β.coe_nonneg (entryJ_pos hL).le)))
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_pow (entryJ_pos hL).le,
    ENNReal.ofReal_pow (factor_pos hL hβ).le]
  rw [mul_left_comm, ← mul_pow, ← ENNReal.ofReal_mul (entryJ_pos hL).le, ← hprod,
    ENNReal.ofReal_mul (factor_pos hL hβ).le, mul_pow, ← mul_left_comm]

private def contact (ω : Config) (x : Site) (e : Bond) : Prop :=
  ∃ u ∈ cluster ω 0, ∃ v ∈ cluster ω x, e.val = s(u, v)

private theorem same_cluster {ω : Config} {x : Site} :
    cluster ω 0 = cluster ω x ↔ x ∈ cluster ω 0 :=
  ⟨fun h => h ▸ mem_cluster_self ω x, fun h => (cluster_eq_of_mem h).symm⟩

private theorem contact_closed {ω : Config} {x : Site} {e : Bond}
    (hx : x ∉ cluster ω 0) (he : contact ω x e) : ω e = false := by
  obtain ⟨u, hu, v, hv, huv⟩ := he
  have hn : u ≠ v := Sym2.mk_isDiag_iff.not.mp (huv ▸ e.property)
  have heq : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hn⟩ : Bond) = e :=
    Subtype.ext huv.symm
  cases h : ω e
  · rfl
  · exfalso
    have hv' : v ∈ cluster ω 0 := hu.tail ⟨hn, heq.symm ▸ h⟩
    apply hx
    rw [← cluster_eq_of_mem hv', cluster_eq_of_mem hv]
    exact mem_cluster_self _ _

private theorem contact_open {ω : Config} {x : Site} {e : Bond}
    (he : contact ω x e) : x ∈ cluster (Function.update ω e true) 0 := by
  obtain ⟨u, hu, v, hv, huv⟩ := he
  have hn : u ≠ v := Sym2.mk_isDiag_iff.not.mp (huv ▸ e.property)
  have heq : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hn⟩ : Bond) = e :=
    Subtype.ext huv.symm
  have hle := Auxiliary817.le_update_true ω e
  have hv' : v ∈ cluster (Function.update ω e true) 0 :=
    (cluster_mono hle 0 hu).tail ⟨hn, by rw [heq, Function.update_self]⟩
  rw [← cluster_eq_of_mem hv', cluster_eq_of_mem (cluster_mono hle x hv)]
  exact mem_cluster_self _ _

private theorem contact_iff {ω : Config} {x : Site} {e : Bond}
    (hx : x ∉ cluster ω 0) :
    contact ω x e ↔ x ∈ cluster (Function.update ω e true) 0 := by
  refine ⟨contact_open, fun h => ?_⟩
  have hc : ω e = false := by
    cases hh : ω e
    · rfl
    · have heq : Function.update ω e true = ω := by rw [← hh]; exact Function.update_eq_self e ω
      exact (hx (heq ▸ h)).elim
  obtain ⟨u, v, _, he, hu, hxv⟩ := Auxiliary817.pivotal_witness hc h hx
  exact ⟨u, hu, v, (mem_cluster_comm ω v x).1 hxv, congrArg Subtype.val he⟩

private def close (R : Finset Bond) (ω : Config) : Config :=
  fun e => if e ∈ R then false else ω e

private theorem close_single (e : Bond) (ω : Config) :
    close {e} ω = Function.update ω e false := by
  funext f
  by_cases h : f = e <;> simp [close, h, Function.update_of_ne]

private theorem close_pair (e f : Bond) (ω : Config) :
    close {e, f} ω = Function.update (Function.update ω e false) f false := by
  funext g
  by_cases hf : g = f
  · subst g
    simp [close]
  · by_cases he : g = e
    · subst g
      simp [close, Function.update_of_ne hf]
    · simp [close, hf, he, Function.update_of_ne]

private theorem undo_close {R : Finset Bond} {ω : Config} {e : Bond}
    (_he : e ∈ R) (ho : ω e = true) :
    Function.update (close R ω) e true = close (R.erase e) ω := by
  funext f
  by_cases hf : f = e
  · subst f
    simp [close, ho]
  · simp [close, Finset.mem_erase, hf, Function.update_of_ne]

private theorem close_eq_of_pattern {R : Finset Bond} {ω : Config}
    (h : ω ∈ pattern R false) : close R ω = ω := by
  funext e
  by_cases he : e ∈ R
  · simp [close, he, h e he]
  · simp [close, he]

private theorem measurable_mask (E : Set Bond) : Measurable (mask E) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ E
  · simpa [mask, h] using (measurable_pi_apply e : Measurable fun ω : Config => ω e)
  · simp [mask, h]

private theorem measurable_close (R : Finset Bond) : Measurable (close R) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ R
  · simp [close, h]
  · simpa [close, h] using (measurable_pi_apply e : Measurable fun ω : Config => ω e)

private theorem measurable_open (e : Bond) :
    Measurable fun ω : Config => Function.update ω e true := by
  refine measurable_pi_iff.mpr fun f => ?_
  by_cases h : f = e
  · subst f
    simp
  · simpa [Function.update_of_ne h] using (measurable_pi_apply f : Measurable fun ω : Config => ω f)

private def contactEvent (E : Set Bond) (x : Site) (R : Finset Bond) : Set Config :=
  {ω | x ∉ cluster (close R (mask E ω)) 0 ∧ ∀ e ∈ R, contact (close R (mask E ω)) x e}

private theorem measurable_contactEvent (E : Set Bond) (x : Site) (R : Finset Bond) :
    MeasurableSet (contactEvent E x R) := by
  have hm := (measurable_close R).comp (measurable_mask E)
  have heq : contactEvent E x R =
      (close R ∘ mask E) ⁻¹' {ω | x ∈ cluster ω 0}ᶜ ∩
        ⋂ e ∈ R, (fun ω => Function.update (close R (mask E ω)) e true) ⁻¹'
          {ω | x ∈ cluster ω 0} := by
    ext ω
    simp only [contactEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Function.comp_apply, Set.mem_compl_iff, Set.mem_iInter]
    exact and_congr_right fun h => forall_congr' fun e => forall_congr' fun _ => contact_iff h
  rw [heq]
  exact ((measurableSet_mem_cluster x).compl.preimage hm).inter
    (Finset.measurableSet_biInter R (fun e _ =>
      (measurableSet_mem_cluster x).preimage ((measurable_open e).comp hm)))

private theorem contactEvent_dep (E : Set Bond) (x : Site) (R : Finset Bond)
    (ω η : Config) (h : ∀ e ∈ (R : Set Bond)ᶜ, ω e = η e) :
    ω ∈ contactEvent E x R ↔ η ∈ contactEvent E x R := by
  have heq : close R (mask E ω) = close R (mask E η) := by
    funext e
    by_cases he : e ∈ R
    · simp [close, he]
    · simp [close, he, mask, h e he]
  simp only [contactEvent, Set.mem_ofPred_eq, heq]

private def closedRow (E : Set Bond) (x : Site) (R : Finset Bond) : Set Config :=
  {ω | x ∉ cluster (mask E ω) 0 ∧ ∀ e ∈ R, contact (mask E ω) x e}

private theorem mask_apply {E : Set Bond} {e : Bond} (he : e ∈ E) (ω : Config) :
    mask E ω e = ω e := by simp [mask, he]

private theorem mask_open_mem {E : Set Bond} {e : Bond} {ω : Config}
    (h : mask E ω e = true) : e ∈ E := by
  by_contra he
  simp [mask, he] at h

private theorem closedRow_eq (E : Set Bond) (x : Site) (R : Finset Bond)
    (hR : ∀ e ∈ R, e ∈ E) :
    closedRow E x R = contactEvent E x R ∩ pattern R false := by
  ext ω
  constructor
  · rintro ⟨hx, hc⟩
    have hp : mask E ω ∈ pattern R false := fun e he => contact_closed hx (hc e he)
    exact ⟨by simpa only [closedRow, contactEvent, Set.mem_ofPred_eq, close_eq_of_pattern hp] using
      (show ω ∈ closedRow E x R from ⟨hx, hc⟩),
      fun e he => mask_apply (hR e he) ω ▸ hp e he⟩
  · rintro ⟨hc, hp⟩
    have hp' : mask E ω ∈ pattern R false := fun e he => (mask_apply (hR e he) ω).trans (hp e he)
    simpa only [closedRow, contactEvent, Set.mem_ofPred_eq, close_eq_of_pattern hp'] using hc

private def cuts (ω : Config) (x : Site) : Set (Bond × Bond) :=
  {p | p.1 ≠ p.2 ∧ ω p.1 = true ∧ ω p.2 = true ∧
    x ∈ cluster ω 0 ∧ x ∈ cluster (Function.update ω p.1 false) 0 ∧
    x ∈ cluster (Function.update ω p.2 false) 0 ∧
    x ∉ cluster (Function.update (Function.update ω p.1 false) p.2 false) 0}

private theorem cuts_as_contact (E : Set Bond) (x : Site) {e f : Bond}
    (hne : e ≠ f) (he : e ∈ E) (hf : f ∈ E) :
    {ω | (e,f) ∈ cuts (mask E ω) x} =
      contactEvent E x {e, f} ∩ pattern {e, f} true := by
  ext ω
  let η := mask E ω
  let R : Finset Bond := {e, f}
  have her : e ∈ R := by simp [R]
  have hfr : f ∈ R := by simp [R]
  have hce : close (R.erase e) η = Function.update η f false := by
    rw [show R.erase e = {f} by simp [R, hne], close_single]
  have hcf : close (R.erase f) η = Function.update η e false := by
    rw [show R.erase f = {e} by
      ext g
      simp only [R, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      aesop, close_single]
  have hc := close_pair e f η
  constructor
  · rintro ⟨_, heo, hfo, _, hec, hfc, hno⟩
    have hno' : x ∉ cluster (close R η) 0 := hc.symm ▸ hno
    refine ⟨⟨hno', ?_⟩, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · apply (contact_iff hno').2
        rw [undo_close her heo, hce]
        exact hfc
      · obtain rfl := Finset.mem_singleton.mp hg
        apply (contact_iff hno').2
        rw [undo_close hfr hfo, hcf]
        exact hec
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact (mask_apply he ω).symm.trans heo
      · obtain rfl := Finset.mem_singleton.mp hg
        exact (mask_apply hf ω).symm.trans hfo
  · rintro ⟨⟨hno, hcontact⟩, hp⟩
    have heo : η e = true := (mask_apply he ω).trans (hp e her)
    have hfo : η f = true := (mask_apply hf ω).trans (hp f hfr)
    have hec := contact_open (hcontact e her)
    have hfc := contact_open (hcontact f hfr)
    rw [undo_close her heo, hce] at hec
    rw [undo_close hfr hfo, hcf] at hfc
    refine ⟨hne, heo, hfo, cluster_mono ?_ 0 hec, hfc, hec, hc ▸ hno⟩
    intro g
    by_cases hg : g = f
    · subst g
      simp
    · change Function.update η f false g ≤ η g
      rw [Function.update_of_ne hg]

private theorem pair_switch {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (E : Set Bond) (x : Site) {e f : Bond} (hne : e ≠ f) (he : e ∈ E) (hf : f ∈ E)
    (hre : bondRate L e = entryJ L) (hrf : bondRate L f = entryJ L) :
    ENNReal.ofReal (entryJ L ^ 2) * percolationMeasure L β (closedRow E x {e, f}) =
      ENNReal.ofReal (switchingFactor L β ^ 2) *
        percolationMeasure L β {ω | (e,f) ∈ cuts (mask E ω) x} := by
  have hE : ∀ g ∈ ({e,f} : Finset Bond), g ∈ E := by simpa using ⟨he, hf⟩
  have hR : ∀ g ∈ ({e,f} : Finset Bond), bondRate L g = entryJ L := by simpa using ⟨hre, hrf⟩
  rw [closedRow_eq E x _ hE, cuts_as_contact E x hne he hf]
  simpa [Finset.card_insert_of_notMem, hne] using
    switch_event hL hβ {e,f} hR _ (measurable_contactEvent E x _) (contactEvent_dep E x _)

private def weight (L : ℕ) (E : Set Bond) (A B : Set Site) : ℝ≥0∞ :=
  ∑' e : {e : Bond // e ∈ E ∧ ∃ u ∈ A, ∃ v ∈ B, e.val = s(u, v)},
    ENNReal.ofReal (bondRate L e)

private theorem cluster_disj {ω : Config} {x : Site} (h : x ∉ cluster ω 0) :
    Disjoint (cluster ω 0) (cluster ω x) := by
  refine Set.disjoint_left.mpr fun a ha hb => h ?_
  rw [← cluster_eq_of_mem ha, cluster_eq_of_mem hb]
  exact mem_cluster_self _ _

private theorem weight_eq_sum (L : ℕ) (E : Set Bond) {A B : Set Site} (hd : Disjoint A B) :
    weight L E A B = ∑' a : A, ∑' b : B,
      if (⟨s(a.val,b.val), Sym2.mk_isDiag_iff.not.mpr
          (fun h => Set.disjoint_left.mp hd a.property (h ▸ b.property))⟩ : Bond) ∈ E then
        ENNReal.ofReal (interaction L (b.val - a.val)) else 0 := by
  let pair : A × B → Bond := fun (a,b) =>
    ⟨s(a.val,b.val), Sym2.mk_isDiag_iff.not.mpr
      (fun h => Set.disjoint_left.mp hd a.property (h ▸ b.property))⟩
  have hpair : Function.Injective pair := by
    rintro ⟨a,b⟩ ⟨u,v⟩ h
    have hh : s(a.val,b.val) = s(u.val,v.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩ | ⟨h1,_⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact (Set.disjoint_left.mp hd a.property (h1 ▸ v.property)).elim
  let F := {p : A × B | pair p ∈ E}
  have hrange : ∀ e : Bond, (e ∈ E ∧ ∃ u ∈ A, ∃ v ∈ B, e.val = s(u, v)) ↔
      ∃ p : F, pair p.val = e := by
    intro e
    constructor
    · rintro ⟨he, u, hu, v, hv, huv⟩
      have heq : pair (⟨u, hu⟩, ⟨v, hv⟩) = e := Subtype.ext huv.symm
      exact ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), show pair (⟨u, hu⟩, ⟨v, hv⟩) ∈ E from heq.symm ▸ he⟩, heq⟩
    · rintro ⟨⟨⟨u,v⟩, h⟩, rfl⟩
      exact ⟨h, u.val, u.property, v.val, v.property, rfl⟩
  let g : F → {e : Bond // e ∈ E ∧ ∃ u ∈ A, ∃ v ∈ B, e.val = s(u, v)} :=
    fun p => ⟨pair p.val, (hrange _).2 ⟨p, rfl⟩⟩
  let eqv := Equiv.ofBijective g
    ⟨fun p q h => Subtype.ext (hpair (congrArg Subtype.val h)), fun e => by
      obtain ⟨p, hp⟩ := (hrange e.val).1 e.property
      exact ⟨p, Subtype.ext hp⟩⟩
  unfold weight
  rw [← eqv.tsum_eq, ← tsum_prod]
  simp_rw [show ∀ p : F, bondRate L (eqv p).val =
      interaction L (p.val.2.val - p.val.1.val) from fun p => Auxiliary218.bondRate_mk L _ _ _]
  rw [tsum_subtype F (fun p : A × B => ENNReal.ofReal (interaction L (p.2.val - p.1.val)))]
  exact tsum_congr fun p => by simp [Set.indicator, F, pair]

private theorem weight_le_merge (L : ℕ) (E : Set Bond) {A B : Set Site} (hd : Disjoint A B) :
    weight L E A B ≤ mergeRate L A B := by
  rw [weight_eq_sum L E hd, mergeRate]
  exact tsum_le_tsum fun a => tsum_le_tsum fun b => by split_ifs <;> simp

private theorem weight_univ (L : ℕ) {A B : Set Site} (hd : Disjoint A B) :
    weight L Set.univ A B = mergeRate L A B := by
  simp [weight_eq_sum L Set.univ hd, mergeRate]

private theorem weight_le_card (L : ℕ) (E : Set Bond) (A B : Set Site) :
    weight L E A B ≤ ENNReal.ofReal (entryJ L) *
      ((E.encard : ℝ≥0∞)) := by
  unfold weight
  let S := {e : Bond | e ∈ E ∧ ∃ u ∈ A, ∃ v ∈ B, e.val = s(u, v)}
  calc (∑' e : S, ENNReal.ofReal (bondRate L e)) ≤ ∑' _e : S, ENNReal.ofReal (entryJ L) := by
        refine tsum_le_tsum fun e => ENNReal.ofReal_le_ofReal ?_
        rcases Auxiliary218.bondRate_cases L e with h | h
        · rw [h]
          exact Auxiliary218.entryJ_nonneg' _
        · rw [h]
    _ ≤ _ := by
      rw [ENNReal.tsum_set_const, mul_comm]
      exact mul_le_mul' le_rfl (ENat.toENNReal_le.mpr
        (Set.encard_mono (show S ⊆ E from fun _ h => h.1)))

private theorem merge_le_card (L : ℕ) (A B : Set Site) :
    mergeRate L A B ≤ (A.encard : ℝ≥0∞) := by
  have hsum (a : Site) : (∑' b : Site, ENNReal.ofReal (interaction L (b - a))) ≤ 1 := by
    have heq := (Equiv.subRight a).tsum_eq (fun b : Site => ENNReal.ofReal (interaction L b))
    change (∑' b : Site, ENNReal.ofReal (interaction L (b - a))) = _ at heq
    rw [heq]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [interaction]
    · rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
      simp
  calc mergeRate L A B ≤ ∑' _a : A, (1 : ℝ≥0∞) := by
        refine tsum_le_tsum fun a => le_trans ?_ (hsum a)
        exact tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun b : Site => ENNReal.ofReal (interaction L (b - a)))
    _ = _ := by simp

private def loss (L : ℕ) (β : ℝ≥0) (E : Set Bond) (x : Site) : ℝ≥0∞ :=
  ∫⁻ ω, (if cluster (mask E ω) 0 ≠ cluster (mask E ω) x then
    weight L E (cluster (mask E ω) 0) (cluster (mask E ω) x) ^ 2 else 0) ∂percolationMeasure L β

private theorem mask_le (E : Set Bond) (ω : Config) : mask E ω ≤ ω := by
  intro e
  by_cases h : e ∈ E <;> simp [mask, h]

private theorem loss_finite {L : ℕ} {β : ℝ≥0} {E : Set Bond}
    (hE : E.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    loss L β E x < ⊤ := by
  rcases hE with hf | hb
  · calc loss L β E x ≤ ∫⁻ _, (ENNReal.ofReal (entryJ L) * (E.encard : ℝ≥0∞)) ^ 2
          ∂percolationMeasure L β := by
          refine lintegral_mono fun ω => ?_
          split_ifs
          · exact pow_le_pow_left' (weight_le_card L E _ _) _
          · exact zero_le
      _ < ⊤ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by simpa using hf.encard_lt_top))
  · calc loss L β E x ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2
          ∂percolationMeasure L β := by
          refine lintegral_mono fun ω => ?_
          split_ifs with h
          · apply pow_le_pow_left'
            refine (weight_le_merge L E (cluster_disj (mt same_cluster.mpr h))).trans ?_
            exact (merge_le_card L _ _).trans (by
              exact_mod_cast Set.encard_mono (cluster_mono (mask_le E ω) 0))
          · exact zero_le
      _ < ⊤ := lintegral_encard_pow_lt_top hb 2

private def active (L : ℕ) (E : Set Bond) (e : Bond) : Prop :=
  e ∈ E ∧ bondRate L e = entryJ L

private def row (L : ℕ) (E : Set Bond) (x : Site) (R : Finset Bond) : Set Config :=
  if ∀ e ∈ R, active L E e then closedRow E x R else ∅

private theorem measurable_row (L : ℕ) (E : Set Bond) (x : Site) (R : Finset Bond) :
    MeasurableSet (row L E x R) := by
  unfold row
  split_ifs with h
  · rw [closedRow_eq E x R (fun e he => (h e he).1)]
    exact (measurable_contactEvent E x R).inter (measurable_pattern R false)
  · exact MeasurableSet.empty

private theorem loss_series (L : ℕ) (β : ℝ≥0) (E : Set Bond) (x : Site) :
    loss L β E x =
      ENNReal.ofReal (entryJ L ^ 2) *
        ∑' e : Bond, ∑' f : Bond, percolationMeasure L β (row L E x {e,f}) := by
  let w (ω : Config) (e : Bond) : ℝ≥0∞ :=
    if active L E e ∧ contact (mask E ω) x e then 1 else 0
  let V := ENNReal.ofReal (entryJ L ^ 2)
  have hW (ω : Config) : weight L E (cluster (mask E ω) 0) (cluster (mask E ω) x) =
      ENNReal.ofReal (entryJ L) * ∑' e, w ω e := by
    change (∑' e : {e : Bond | e ∈ E ∧ contact (mask E ω) x e},
      ENNReal.ofReal (bondRate L e)) = _
    rw [tsum_subtype {e : Bond | e ∈ E ∧ contact (mask E ω) x e}
      (fun e => ENNReal.ofReal (bondRate L e)), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => ?_
    by_cases he : e ∈ {e : Bond | e ∈ E ∧ contact (mask E ω) x e}
    · rw [Set.indicator_of_mem he]
      change e ∈ E ∧ contact (mask E ω) x e at he
      rcases Auxiliary218.bondRate_cases L e with hr | hr
      · by_cases hj : entryJ L = 0
        · simp [hr, hj]
        · simp [he.1, w, active, hr, Ne.symm hj]
      · simp [he.1, he.2, w, active, hr]
    · rw [Set.indicator_of_notMem he]
      have hn : ¬ (active L E e ∧ contact (mask E ω) x e) :=
        fun h => he ⟨h.1.1, h.2⟩
      simp [w, hn]
  have hprod (ω : Config) (e f : Bond) :
      (if x ∉ cluster (mask E ω) 0 then w ω e * w ω f else 0) =
        (row L E x {e,f}).indicator 1 ω := by
    simp only [row, Set.indicator_apply, Pi.one_apply, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, closedRow]
    by_cases h : x ∈ cluster (mask E ω) 0 <;>
      by_cases he : active L E e <;> by_cases hf : active L E f <;>
      simp [h, he, hf, w, ite_and, mul_ite]
    split_ifs <;> rfl
  calc loss L β E x = ∫⁻ ω, V * ∑' e : Bond, ∑' f : Bond,
        (row L E x {e,f}).indicator 1 ω ∂percolationMeasure L β := by
        refine lintegral_congr fun ω => ?_
        simp only [hW, Ne, same_cluster, ← hprod, V,
          ENNReal.ofReal_pow (Auxiliary218.entryJ_nonneg' L), mul_pow]
        by_cases h : x ∈ cluster (mask E ω) 0
        · simp [h]
        · simp only [h, not_false_eq_true, ite_true, pow_two]
          congr 1
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun e => ENNReal.tsum_mul_left.symm
    _ = _ := by
      rw [lintegral_const_mul _ (Measurable.tsum fun e =>
        Measurable.tsum fun f => measurable_one.indicator (measurable_row L E x _))]
      congr 1
      rw [lintegral_tsum (fun e =>
        (Measurable.tsum fun f => measurable_one.indicator (measurable_row L E x _)).aemeasurable)]
      exact tsum_congr fun e => by
        rw [lintegral_tsum (fun f =>
          (measurable_one.indicator (measurable_row L E x {e,f})).aemeasurable)]
        exact tsum_congr fun f => lintegral_indicator_one (measurable_row L E x _)

private theorem measurable_cuts (E : Set Bond) (x : Site) (p : Bond × Bond) :
    MeasurableSet {ω | p ∈ cuts (mask E ω) x} := by
  obtain ⟨e,f⟩ := p
  by_cases h : e ≠ f ∧ e ∈ E ∧ f ∈ E
  · rw [cuts_as_contact E x h.1 h.2.1 h.2.2]
    exact (measurable_contactEvent E x _).inter (measurable_pattern _ _)
  · have heq : {ω | (e,f) ∈ cuts (mask E ω) x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hc =>
        h ⟨hc.1, mask_open_mem hc.2.1, mask_open_mem hc.2.2.1⟩
    rw [heq]
    exact MeasurableSet.empty

private theorem cut_series (L : ℕ) (β : ℝ≥0) (E : Set Bond) (x : Site) :
    (∫⁻ ω, ((cuts (mask E ω) x).encard : ℝ≥0∞) ∂percolationMeasure L β) =
      ∑' e : Bond, ∑' f : Bond,
        percolationMeasure L β {ω | (e,f) ∈ cuts (mask E ω) x} := by
  rw [← tsum_prod' (f := fun p : Bond × Bond =>
    percolationMeasure L β {ω | p ∈ cuts (mask E ω) x})]
  have eq (ω : Config) : ((cuts (mask E ω) x).encard : ℝ≥0∞) =
      ∑' p : Bond × Bond, {η | p ∈ cuts (mask E η) x}.indicator (1 : Config → ℝ≥0∞) ω := by
    rw [← ENNReal.tsum_set_one, tsum_subtype (cuts (mask E ω) x) (fun _ => (1 : ℝ≥0∞))]
    rfl
  simp_rw [eq]
  rw [lintegral_tsum fun p => (measurable_one.indicator (measurable_cuts E x p)).aemeasurable]
  exact tsum_congr fun p => lintegral_indicator_one (measurable_cuts E x p)

private theorem offdiag_switch {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (E : Set Bond) (x : Site) (e f : Bond) :
    ENNReal.ofReal (entryJ L ^ 2) *
      (if f = e then 0 else percolationMeasure L β (row L E x {e,f})) =
      ENNReal.ofReal (switchingFactor L β ^ 2) *
        percolationMeasure L β {ω | (e,f) ∈ cuts (mask E ω) x} := by
  by_cases hh : f = e
  · subst f
    simp [cuts]
  · by_cases h : active L E e ∧ active L E f
    · simp only [hh, ↓reduceIte, row, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, h]
      exact pair_switch hL hβ E x (Ne.symm hh) h.1.1 h.2.1 h.1.2 h.2.2
    · have hae : ∀ᵐ ω ∂percolationMeasure L β, (e,f) ∉ cuts (mask E ω) x := by
        filter_upwards [Auxiliary797.ae_supported L β] with ω hr hc
        have he := mask_open_mem hc.2.1
        have hf := mask_open_mem hc.2.2.1
        exact h ⟨⟨he, Auxiliary218.bondRate_eq_entryJ (hr e ((mask_apply he ω).symm.trans hc.2.1))⟩,
          ⟨hf, Auxiliary218.bondRate_eq_entryJ (hr f ((mask_apply hf ω).symm.trans hc.2.2.1))⟩⟩
      have hz : percolationMeasure L β {ω | (e,f) ∈ cuts (mask E ω) x} = 0 :=
        measure_eq_zero_iff_ae_notMem.mpr hae
      simp [hh, row, h, hz]

private theorem balance {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (E : Set Bond) (x : Site) :
    loss L β E x =
      ENNReal.ofReal (entryJ L ^ 2) *
        (∑' e : Bond, percolationMeasure L β (row L E x {e})) +
      ENNReal.ofReal (switchingFactor L β ^ 2) *
        (∫⁻ ω, ((cuts (mask E ω) x).encard : ℝ≥0∞) ∂percolationMeasure L β) := by
  rw [loss_series, cut_series]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_add]
  refine tsum_congr fun e => ?_
  have h := tsum_eq_add_tsum_ite (f := fun f : Bond =>
    percolationMeasure L β (row L E x {e,f})) e
  rw [ENNReal.tsum_mul_left, h, mul_add, ← ENNReal.tsum_mul_left]
  simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self e)]
  congr 1
  exact tsum_congr fun f => by
    by_cases h : f = e <;> simpa only [h, ↓reduceIte] using offdiag_switch hL hβ E x e f

private theorem closedRow_pivotal (E : Set Bond) (x : Site) {e : Bond} (he : e ∈ E) :
    closedRow E x {e} = pivotal E x e := by
  ext ω
  constructor
  · rintro ⟨hx, hc⟩
    have h := hc e (Finset.mem_singleton_self e)
    have hf := contact_closed hx h
    refine ⟨⟨?_, ?_⟩, (mask_apply he ω).symm.trans hf⟩
    · change x ∈ cluster (mask E (Function.update ω e true)) 0
      rw [mask_update E ω he]
      exact contact_open h
    · change x ∉ cluster (mask E (Function.update ω e false)) 0
      rwa [mask_update E ω he, Auxiliary817.update_false_of_eq hf]
  · rintro ⟨⟨ht, hf⟩, hc⟩
    change x ∈ cluster (mask E (Function.update ω e true)) 0 at ht
    change x ∉ cluster (mask E (Function.update ω e false)) 0 at hf
    change ω e = false at hc
    rw [mask_update E ω he] at ht hf
    rw [Auxiliary817.update_false_of_eq ((mask_apply he ω).trans hc)] at hf
    exact ⟨hf, fun f h => Finset.mem_singleton.mp h ▸ (contact_iff hf).2 ht⟩

private theorem diagonal (L : ℕ) (β : ℝ≥0) (E : Set Bond) (x : Site) :
    (ENNReal.ofReal (entryJ L ^ 2) *
      ∑' e : Bond, percolationMeasure L β (row L E x {e})).toReal =
      entryJ L * ∑' e : Bond, bondRate L e *
        (percolationMeasure L β).real (pivotal E x e) := by
  have heq (e : Bond) : ENNReal.ofReal (entryJ L) *
      percolationMeasure L β (row L E x {e}) =
      ENNReal.ofReal (bondRate L e) * percolationMeasure L β (pivotal E x e) := by
    simp only [row, Finset.mem_singleton, forall_eq]
    by_cases h : active L E e
    · rw [ite_eq_left h, closedRow_pivotal E x h.1, h.2]
    · rw [ite_eq_right h, measure_empty, mul_zero]
      by_cases he : e ∈ E
      · have hr := Auxiliary218.bondRate_cases L e
        rcases hr with hr | hr
        · simp [hr]
        · exact (h ⟨he,hr⟩).elim
      · simp [pivotal_out x he]
  rw [ENNReal.ofReal_pow (Auxiliary218.entryJ_nonneg' L), pow_two, mul_assoc,
    ← ENNReal.tsum_mul_left]
  simp_rw [heq]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Auxiliary218.entryJ_nonneg' L),
    ENNReal.tsum_toReal_eq (fun e => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  congr 1
  refine tsum_congr fun e => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Auxiliary218.bondRate_nonneg L e)]
  rfl

end
end Auxiliary640

open Auxiliary640

set_option linter.unusedVariables false in
/-- The count is the expectation of the ordered two-edge cut count. The finite graph is specified by
its allowed bonds. -/
theorem clock_expected_ordered_two_bond_cut_count_of_inputs
    (h_clock_ordered_contact_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (h_clock_displacement_pair_loss_and_mass : (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      lossP L β < ⊤ ∧ (∑' x : Site, lossPDisp L β x) = lossP L β ∧
      ∀ x : Site, lossPDisp L β x =
        ∫⁻ ω, (if cluster ω 0 ≠ cluster ω x then
          mergeRate L (cluster ω 0) (cluster ω x) ^ 2 else 0) ∂percolationMeasure L β) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          0 < flowG L β ^ 2 * chiReal L β ^ 3 ∧
          lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
            ENNReal.ofReal (C * flowLambda L β)))
    {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ0 : 0 < β) (E : Set Bond)
    (hE : E.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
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
    switchingFactor L β ^ 2 * cuts.toReal = loss.toReal - entryJ L * derivWithin τ (Set.Ici 0) (β : ℝ) := by
  classical
  -- The direct product switch treats parallel contacts. The masked Russo formula
  -- covers every allowed set in the volume hypothesis.
  clear h_clock_ordered_contact_switching h_switching_lemma
  have hd := masked_deriv hL hE x
  have hD := hd.derivWithin ((uniqueDiffOn_Ici 0) _ β.coe_nonneg)
  have hbal := balance hL hβ0 E x
  have hfin := loss_finite hE x
  generalize hc : (∫⁻ ω, ((Auxiliary640.cuts (mask E ω) x).encard : ℝ≥0∞) ∂percolationMeasure L β) = C at hbal
  generalize hds : ENNReal.ofReal (entryJ L ^ 2) *
    (∑' e : Bond, percolationMeasure L β (row L E x {e})) = D at hbal
  have hsum : D + ENNReal.ofReal (switchingFactor L β ^ 2) * C < ⊤ := hbal ▸ hfin
  obtain ⟨hDf, hCf⟩ := ENNReal.add_lt_top.1 hsum
  have hC : C < ⊤ := by
    by_contra! h
    have htop : C = ⊤ := top_unique h
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (factor_pos hL hβ0) _))] at hCf
    exact (lt_irrefl _ hCf)
  have hreal := congrArg ENNReal.toReal hbal
  rw [ENNReal.toReal_add hDf.ne hCf.ne, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), ← hds, Auxiliary640.diagonal] at hreal
  refine ⟨hd.differentiableWithinAt, hc ▸ hC, hfin, ?_, ?_⟩
  · intro he
    subst E
    have hs : (β : ℝ≥0∞) < criticalIntensity L := hE.resolve_left Set.infinite_univ
    change Auxiliary640.loss L β Set.univ x = lossPDisp L β x
    rw [(h_clock_displacement_pair_loss_and_mass.1 L hL β hs).2.2 x, Auxiliary640.loss]
    refine lintegral_congr fun ω => ?_
    have hm : mask Set.univ ω = ω := by funext e; simp [mask]
    rw [hm]
    split_ifs with h
    · rw [weight_univ _ (cluster_disj (mt same_cluster.mpr h))]
    · rfl
  · change switchingFactor L β ^ 2 *
        (∫⁻ ω, ((Auxiliary640.cuts (mask E ω) x).encard : ℝ≥0∞) ∂percolationMeasure L β).toReal =
      (Auxiliary640.loss L β E x).toReal -
        entryJ L * derivWithin (fun b : ℝ => (percolationMeasure L b.toNNReal).real (conn E x))
          (Ici 0) (β : ℝ)
    rw [hD, hc]
    linarith only [hreal]

end Z6
