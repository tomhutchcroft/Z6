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
public import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Bridge.Sharpness
import Z6.Model.Monotonicity

/-!
# The two-contact clock path

Resolve endpoint marks, reroot and count the separating bonds strictly between two switched
contacts.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary678
open Auxiliary107 TreeWitnesses

noncomputable section
variable {L : ℕ} {β : ℝ≥0}

abbrev Labels := (Fin 2 → Site) × (Fin 2 → Site)
abbrev closed (u v : Site) (p : Labels) := chainEvent ∅ u v p.1 p.2
abbrev opened (u v : Site) (p : Labels) := openChainEvent ∅ u v p.1 p.2
abbrev cut (p : Labels) := setBonds (contacts p.1 p.2) false
abbrev middle (p : Labels) (ω : Config) := pivotalDist ω (p.2 0) (p.1 1)

private theorem empty_close (ω : Config) : closeAt ∅ ω = ω := by
  funext e
  simp [closeAt]

private theorem empty_off (ω : Config) (x : Site) : clusterOff ∅ ω x = cluster ω x := by
  ext z
  simp [clusterOff, empty_close]

theorem closed_iff (u v : Site) (p : Labels) (ω : Config) :
    ω ∈ closed u v p ↔ (∀ i, chainTarget p.1 v i ∈ cluster ω (chainRoot u p.2 i)) ∧
      Function.Injective (fun i => cluster ω (chainRoot u p.2 i)) := by
  simp only [closed, chainEvent, Set.mem_ofPred_eq, empty_off]
  exact and_congr_right fun _ =>
    ⟨fun h i k he => by_contra fun hn => h i k hn he, fun h _ _ hn => h.ne hn⟩

private theorem reachable {ω : Config} {u v : Site} :
    (openGraph ω).Reachable u v ↔ v ∈ cluster ω u :=
  SimpleGraph.reachable_iff_reflTransGen _ _

private theorem gap {ω : Config} {v a b c d : Site} {e f : Bond}
    (p : (openGraph ω).Walk 0 v) (hp : p.IsPath)
    (he : e ∈ pivotalBonds ω 0 v) (hf : f ∈ pivotalBonds ω 0 v)
    (heq : e.1 = s(a,b)) (hfq : f.1 = s(c,d))
    (η : Config) (hη : η = setBonds {e,f} false ω)
    (ha : a ∈ cluster η 0) (hc : c ∈ cluster η b) (hv : v ∈ cluster η d)
    (h01 : cluster η 0 ≠ cluster η b) (h02 : cluster η 0 ≠ cluster η d)
    (h12 : cluster η b ≠ cluster η d) (g : Bond) :
    g ∈ pivotalBonds η b c ↔ g ∈ pivotalBonds ω 0 v ∧
      p.edges.idxOf e.1 < p.edges.idxOf g.1 ∧ p.edges.idxOf g.1 < p.edges.idxOf f.1 := by
  have hle : η ≤ ω := fun r => by simp only [hη, setBonds]; split <;> simp
  have key (hg : g ∈ pivotalBonds ω 0 v) :=
    (Auxiliary21.key ω g p hp.isTrail.edges_nodup (SimpleGraph.Reachable.refl _) (Auxiliary21.not_reach hg)).2
  have hb : b ∈ e.1 := heq.symm ▸ Sym2.mem_mk_right a b
  have hcc : c ∈ f.1 := hfq.symm ▸ Sym2.mem_mk_left c d
  constructor
  · intro hg
    have hge : g ≠ e := by intro h; simpa [hη, setBonds, h] using hg.1
    have hgf : g ≠ f := by intro h; simpa [hη, setBonds, h] using hg.1
    have disj {x y z : Site} (h : cluster η x ≠ cluster η y)
        (hz : z ∈ cluster η y) (hx : z ∈ cluster η x) : False :=
      h ((cluster_eq_of_mem hx).symm.trans (cluster_eq_of_mem hz))
    have sub : Function.update η g false ≤ η := by
      intro r
      by_cases h : r = g <;> simp [h]
    have left (z : Site) (hz : z ∈ cluster (Function.update ω g false) 0) :
        z ∈ cluster η 0 ∨ z ∈ cluster (Function.update η g false) b := by
      induction hz with
      | refl => exact .inl (mem_cluster_self _ _)
      | @tail x y _ hxy ih =>
        obtain ⟨hn, ho⟩ := hxy
        let r : Bond := ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hn⟩
        change Function.update ω g false r = true at ho
        have hr : r ≠ g := by intro h; simp [h] at ho
        rw [Function.update_of_ne hr] at ho
        by_cases hre : r = e
        · rcases Sym2.eq_iff.mp ((congrArg Subtype.val hre).trans heq) with
            ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact .inr (mem_cluster_self _ _)
          · exact .inl ha
        by_cases hrf : r = f
        · rcases Sym2.eq_iff.mp ((congrArg Subtype.val hrf).trans hfq) with
            ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (ih.elim (disj h01 hc) hg.2.2).elim
          · exact (ih.elim (disj h02 (mem_cluster_self _ _))
              (fun h => disj h12 (mem_cluster_self _ _) (cluster_mono sub _ h))).elim
        have hh : η r = true := by simp [hη, setBonds, hre, hrf, ho]
        exact ih.imp (fun h => h.tail ⟨hn, hh⟩)
          (fun h => h.tail ⟨hn, (Function.update_of_ne hr _ _).trans hh⟩)
    have hvg : g ∈ pivotalBonds ω 0 v :=
      ⟨Bool.le_iff_imp.mp (hle _) hg.1, he.2.1, fun h =>
        (left v h).elim (disj h02 hv) (fun h' => disj h12 hv (cluster_mono sub _ h'))⟩
    have hw : a ∈ cluster (Function.update ω g false) 0 := by
      have hsub : ∀ z ∈ cluster η 0, z ∈ cluster (Function.update ω g false) 0 := by
        intro z hz
        induction hz with
        | refl => exact mem_cluster_self _ _
        | @tail x y hx hxy ih =>
          obtain ⟨hn, ho⟩ := hxy
          let r : Bond := ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hn⟩
          have hr : r ≠ g := by
            intro h
            obtain ⟨q⟩ := reachable.mpr hc
            have hmem := Auxiliary21.mem_edges q hg
            rw [← h] at hmem
            exact disj h01 (reachable.mp ⟨q.takeUntil x
              (q.fst_mem_support_of_mem_edges hmem)⟩) hx
          exact ih.tail ⟨hn, (Function.update_of_ne hr _ _).trans (Bool.le_iff_imp.mp (hle _) ho)⟩
      exact hsub _ ha
    refine ⟨hvg, ?_, ?_⟩
    · have hne := Subtype.val_injective.ne hge.symm
      refine lt_of_not_ge fun h => ?_
      have hlt := lt_of_le_of_ne h (fun hh =>
        hne ((List.idxOf_inj (Auxiliary21.mem_edges p he)).mp hh.symm))
      exact (key hvg _ (Auxiliary21.mem_edges p he) hne).2 hlt a
        (heq.symm ▸ Sym2.mem_mk_left a b) (reachable.mpr hw)
    · have hne := Subtype.val_injective.ne hgf.symm
      refine lt_of_not_ge fun h => ?_
      have hlt := lt_of_le_of_ne h (fun hh =>
        hne ((List.idxOf_inj (Auxiliary21.mem_edges p hf)).mp hh))
      have hh := (key hvg _ (Auxiliary21.mem_edges p hf) hne).1 hlt c hcc
      exact (left c (reachable.mp hh)).elim (disj h01 hc) hg.2.2
  · rintro ⟨hg, h₁, h₂⟩
    have hbr := (key hg _ (Auxiliary21.mem_edges p he) (fun h => (ne_of_lt h₁) (by rw [h]))).1 h₁ b hb
    have hcr := (key hg _ (Auxiliary21.mem_edges p hf) (fun h => (ne_of_lt h₂) (by rw [h]))).2 h₂ c hcc
    exact pivotalBonds_antitone hle hc ⟨hg.1, cluster_mono hle _ hc,
      fun h => hcr (hbr.trans (reachable.mpr h))⟩

@[expose] def Cuts (L : ℕ) : Prop :=
  ∀ (v : Site) (r : Fin 2 ↪ Bond), (∀ i, bondRate L (r i) = entryJ L) →
    ∀ (ω : Config), v ∈ cluster ω 0 → (∀ i, r i ∈ pivotalBonds ω 0 v) →
    ∀ p : (openGraph ω).Walk 0 v, p.IsPath → StrictMono (fun i => p.edges.idxOf (r i).val) →
    ∃ A : Fin 3 → Set Site, Function.Injective A ∧
      (∀ i, A i ∈ clusters (setBonds (Finset.univ.map r) false ω)) ∧
      0 ∈ A 0 ∧ v ∈ A (Fin.last 2) ∧
      ∀ i : Fin 2, ∃ u ∈ A i.castSucc, ∃ w ∈ A i.succ, (r i).val = s(u, w)

private theorem realize (hc : Cuts L) {ω : Config} (hr : ∀ e, ω e = true → bondRate L e = entryJ L)
    {v : Site} (p : (openGraph ω).Walk 0 v) (hp : p.IsPath)
    {e f : Bond} (he : e ∈ pivotalBonds ω 0 v) (hf : f ∈ pivotalBonds ω 0 v)
    (hlt : p.edges.idxOf e.1 < p.edges.idxOf f.1) :
    ∃ q : Labels, ω ∈ opened 0 v q ∧ contact (q.1 0) (q.2 0) = e ∧
      contact (q.1 1) (q.2 1) = f ∧
      ∀ g, g ∈ pivotalBonds (cut q ω) (q.2 0) (q.1 1) ↔ g ∈ pivotalBonds ω 0 v ∧
        p.edges.idxOf e.1 < p.edges.idxOf g.1 ∧ p.edges.idxOf g.1 < p.edges.idxOf f.1 := by
  have hne : e ≠ f := by rintro rfl; exact (lt_irrefl _) hlt
  let r : Fin 2 ↪ Bond := ⟨![e, f], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]⟩
  have hP : ∀ i, r i ∈ pivotalBonds ω 0 v := by intro i; fin_cases i; exact he; exact hf
  have hM : StrictMono (fun i => p.edges.idxOf (r i).val) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hlt | exact absurd hij (by decide)
  obtain ⟨A, hi, hA, h0, hv, h⟩ := hc v r (fun i => hr _ (hP i).1) ω he.2.1 hP p hp hM
  let η := setBonds (Finset.univ.map r) false ω
  have hcl {i} {x : Site} (hx : x ∈ A i) : cluster η x = A i := by
    obtain ⟨y, hy⟩ := hA i
    rw [← hy] at hx ⊢
    exact cluster_eq_of_mem hx
  obtain ⟨a, ha, b, hb, hab⟩ := h 0
  obtain ⟨c, hd, d, hd', hcd⟩ := h 1
  change e.1 = s(a,b) at hab
  change f.1 = s(c,d) at hcd
  have ce {g : Bond} {x y : Site} (h : g.1 = s(x,y)) : contact x y = g := by
    have hne : x ≠ y := Sym2.mk_isDiag_iff.not.mp (h ▸ g.2)
    exact Subtype.ext ((contact_val hne).trans h.symm)
  let q : Labels := (![a,c], ![b,d])
  have hR : Finset.univ.map r = {e,f} := by rw [Finset.univ_fin2]; simp; rfl
  have hq : contacts q.1 q.2 = Finset.univ.map r := by
    rw [hR, contacts, Finset.univ_fin2]
    simp [q, ce hab, ce hcd]
  have hcut : cut q ω = η := by rw [cut, hq]
  have hroot (i : Fin 3) : cluster η (chainRoot 0 q.2 i) = A i := by
    fin_cases i
    · exact hcl h0
    · exact hcl hb
    · exact hcl hd'
  refine ⟨q, ⟨?_, ?_⟩, ce hab, ce hcd, ?_⟩
  · rw [hq, hR]
    simp [he.1, hf.1]
  · rw [closed_iff, show setBonds (contacts q.1 q.2) false ω = η from hcut]
    simp only [hroot]
    refine ⟨?_, hi⟩
    intro i
    fin_cases i
    · exact ha
    · exact hd
    · exact hv
  · rw [hcut]
    refine gap p hp he hf hab hcd η (by simp only [η, hR])
      (by rw [hcl h0]; exact ha) (by rw [hcl hb]; exact hd) (by rw [hcl hd']; exact hv)
      ?_ ?_ ?_
    all_goals simp only [hcl h0, hcl hb, hcl hd']; exact hi.ne (by decide)

abbrev Pairs (n : ℕ) := Σ j : Fin n, Fin j.val
@[expose] def total (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, w i

private theorem card_pairs (n : ℕ) : Fintype.card (Pairs n) = n.choose 2 := by
  unfold Pairs
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.choose_two_right]
  exact (Fin.sum_univ_eq_sum_range id n).trans (Finset.sum_range_id n)

private theorem enumerate {α : Type} [Fintype α] {n : ℕ} (h : Fintype.card α = n)
    (pos : α → ℕ) (hi : Function.Injective pos) :
    ∃ E : Fin n ≃ α, ∀ i j, pos (E i) < pos (E j) ↔ i < j := by
  let _ := LinearOrder.lift' pos hi
  let E := Fintype.orderIsoFinOfCardEq α h
  exact ⟨E.toEquiv, fun i j => E.lt_iff_lt⟩

private theorem count (hc : Cuts L) {ω : Config} (hr : ∀ e, ω e = true → bondRate L e = entryJ L)
    (v : Site) (w : ℕ → ℝ≥0∞) :
    (∑' q : Labels, (opened 0 v q).indicator (fun ξ => w (middle q (cut q ξ))) ω) =
      if v ∈ cluster ω 0 then total w (pivotalDist ω 0 v) else 0 := by
  let S : Set Labels := {q | ω ∈ opened 0 v q}
  have h := chain_count ∅ 0 v 2 ω (fun _ p _ _ he => Auxiliary21.mem_edges p he)
  simp only [empty_off, empty_close] at h
  have hS : (S.encard : ℝ≥0∞) = if v ∈ cluster ω 0 then
      ((pivotalDist ω 0 v).choose 2 : ℝ≥0∞) else 0 := by
    rw [← ENNReal.tsum_set_one, tsum_subtype S (fun _ => (1 : ℝ≥0∞))]
    exact h
  rw [show (∑' q : Labels, (opened 0 v q).indicator (fun ξ => w (middle q (cut q ξ))) ω) =
      ∑' q : S, w (middle q.val (cut q.val ω)) from
      (tsum_subtype S (fun q => w (middle q (cut q ω)))).symm]
  split_ifs at hS ⊢ with hv
  · let B := pivotalBonds ω 0 v
    let n := pivotalDist ω 0 v
    have hfin : S.Finite := by
      by_contra hI
      rw [Set.Infinite.encard_eq hI] at hS
      simp at hS
    let _ := hfin.fintype
    let _ := (pivotalBonds_finite hv).fintype
    obtain ⟨p, hp⟩ := (reachable.mpr hv).exists_isPath
    let pos (g : B) := p.edges.idxOf g.val.val
    obtain ⟨E, hE⟩ := enumerate (n := n)
      ((Nat.card_eq_fintype_card.symm).trans (Nat.card_coe_set_eq B)) pos (fun g _ h =>
        Subtype.ext (Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p g.property)).mp h)))
    let b (i : Fin n) := (E i).val
    have hi : Function.Injective b := Subtype.val_injective.comp E.injective
    have hlt (i j : Fin n) : p.edges.idxOf (b i).1 < p.edges.idxOf (b j).1 ↔ i < j :=
      hE i j
    let first (t : Pairs n) : Fin n := ⟨t.2, t.2.isLt.trans t.1.isLt⟩
    have hex (t : Pairs n) := realize hc hr p hp (E (first t)).property (E t.1).property
      ((hlt _ _).mpr t.2.isLt)
    choose q hq he hf hg using hex
    let F (t : Pairs n) : S := ⟨q t, hq t⟩
    have hb : Function.Bijective F := by
      apply (Fintype.bijective_iff_injective_and_card F).mpr
      refine ⟨?_, ?_⟩
      · rintro ⟨i,k⟩ ⟨j,l⟩ h
        have hq' : q ⟨i,k⟩ = q ⟨j,l⟩ := congrArg Subtype.val h
        have hij : i = j := hi ((hf ⟨i,k⟩).symm.trans (by rw [hq']; exact hf ⟨j,l⟩))
        subst j
        have hkl := hi (show b (first ⟨i,k⟩) = b (first ⟨i,l⟩) from
          (he ⟨i,k⟩).symm.trans (by rw [hq']; exact he ⟨i,l⟩))
        rw [show k = l from Fin.ext (congrArg (Fin.val (n := n)) hkl)]
      · rw [card_pairs, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe] at hS
        exact_mod_cast hS.symm
    have hm (t : Pairs n) : middle (q t) (cut (q t) ω) = t.1.val - 1 - t.2.val := by
      have heq : pivotalBonds (cut (q t) ω) ((q t).2 0) ((q t).1 1) =
          b '' Ioo (first t) t.1 := by
        ext g
        rw [hg]
        constructor
        · rintro ⟨hg', h₁, h₂⟩
          obtain ⟨k, hk⟩ := E.surjective ⟨g, hg'⟩
          have hbk : b k = g := congrArg Subtype.val hk
          exact ⟨k, ⟨(hlt _ _).mp (by rw [hbk]; exact h₁),
            (hlt _ _).mp (by rw [hbk]; exact h₂)⟩, hbk⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨(E k).property, (hlt _ _).mpr hk.1, (hlt _ _).mpr hk.2⟩
      rw [middle, pivotalDist, heq, ncard_image_of_injective _ hi, Set.ncard_Ioo, Fin.card_Ioo]
      dsimp only [first]
      omega
    rw [← (Equiv.ofBijective F hb).tsum_eq, tsum_fintype]
    change (∑ t : Pairs n, w (middle (q t) (cut (q t) ω))) = total w n
    simp only [hm, Pairs, Fintype.sum_sigma]
    have inner (j : Fin n) : (∑ i : Fin j.val, w (j.val - 1 - i.val)) =
        ∑ i ∈ Finset.range j.val, w i :=
      (Fin.sum_univ_eq_sum_range (fun i => w (j.val - 1 - i)) _).trans
        (Finset.sum_range_reflect w _)
    simp only [inner]
    exact Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range j, w i) _
  · have h0 : S = ∅ := by simpa using hS
    simp [h0]

def rate (L : ℕ) (p : Labels) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (interaction L (p.2 i - p.1 i))

def row (L : ℕ) (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) (ω : Config) (u : Site) : ℝ≥0∞ :=
  ∑' v : Site, d (v-u) * ∑' q : Labels, rate L q *
    (closed u v q).indicator (fun ξ => w (middle q ξ)) ω

private theorem meas_set (R : Finset Bond) (b : Bool) : Measurable (setBonds R b) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ R
  · simp only [setBonds, h, ite_true]
    exact measurable_const
  · simpa only [setBonds, h, ite_false] using (measurable_pi_apply (X := fun _ : Bond => Bool) e)

private theorem meas_closed (u v : Site) (q : Labels) : MeasurableSet (closed u v q) := by
  let R := contacts q.1 q.2
  have he : closed u v q = {ω : Config | ∀ e ∈ R, ω e = false} ∩
      setBonds R true ⁻¹' opened u v q := Set.ext fun _ => closedChain_iff
  rw [he]
  refine MeasurableSet.inter ?_ ((measurable_openChainEvent _ _ _ _ _).preimage (meas_set _ _))
  convert Finset.measurableSet_biInter R (fun e _ =>
    (measurable_pi_apply e) (measurableSet_singleton false)) using 1
  ext ω
  simp

private theorem meas_mid (w : ℕ → ℝ≥0∞) (q : Labels) :
    Measurable (fun ω => w (middle q ω)) :=
  (measurable_of_countable w).comp (pivotalDist_measurable _ _)

theorem meas_row (L : ℕ) (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) (u : Site) :
    Measurable (fun ω => row L w d ω u) :=
  Measurable.tsum fun v => measurable_const.mul (Measurable.tsum fun q =>
    measurable_const.mul ((meas_mid w q).indicator (meas_closed u v q)))

private theorem pivotal_shift (z : Site) (ω : Config) (x y : Site) :
    pivotalDist (shiftConfig z ω) (x+z) (y+z) = pivotalDist ω x y := by
  classical
  have hup (e : Bond) :
      Function.update (shiftConfig z ω) (bondTranslate z e) false =
        shiftConfig z (Function.update ω e false) := by
    funext e'
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e'
    by_cases h : a = e <;> simp [h, shiftConfig_apply_bondTranslate]
  have heq : pivotalBonds (shiftConfig z ω) (x+z) (y+z) =
      (bondTranslate z) '' pivotalBonds ω x y := by
    ext e
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e
    simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, pivotalBonds, Set.mem_ofPred_eq,
      shiftConfig_apply_bondTranslate, hup, add_mem_cluster_shiftConfig_iff]
  rw [pivotalDist, heq, Set.ncard_image_of_injective _ (bondTranslate z).injective, pivotalDist]

private theorem shift (L : ℕ) (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) (ω : Config) (u z : Site) :
    row L w d (shiftConfig z ω) (u+z) = row L w d ω u := by
  let E : Labels ≃ Labels := Equiv.addRight ((fun _ => z), (fun _ => z))
  unfold row
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
  rw [← E.tsum_eq]
  congr 1
  refine tsum_congr fun q => ?_
  have h₁ (i) : chainRoot (u+z) (E q).2 i = chainRoot u q.2 i + z := by
    cases i using Fin.cases <;> rfl
  have h₂ (i) : chainTarget (E q).1 (v+z) i = chainTarget q.1 v i + z := by
    cases i using Fin.lastCases <;> simp only [chainTarget, Fin.snoc_last, Fin.snoc_castSucc]; rfl
  have hc : shiftConfig z ω ∈ closed (u+z) (v+z) (E q) ↔ ω ∈ closed u v q := by
    simp only [closed_iff, h₁, h₂, add_mem_cluster_shiftConfig_iff]
    refine and_congr_right fun _ => ?_
    simp only [Function.Injective, cluster_shiftConfig,
      (Set.image_injective.mpr (add_left_injective z)).eq_iff]
  have hr : rate L (E q) = rate L q := by
    apply Finset.prod_congr rfl
    intro i _
    change ENNReal.ofReal (interaction L (q.2 i + z - (q.1 i + z))) = _
    rw [add_sub_add_right_eq_sub]
  have hm : middle (E q) (shiftConfig z ω) = middle q ω := pivotal_shift z ω _ _
  simp only [hr, indicator_apply, hc, hm]

-- Finite-set switching in the second input.
@[expose] def Switch (L : ℕ) (β : ℝ≥0) : Prop :=
  ∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = entryJ L) →
    ∀ G : Config → ℝ≥0∞, Measurable G →
      ENNReal.ofReal (entryJ L ^ R.card) *
          (∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (setBonds R true ω) else 0)
              ∂percolationMeasure L β) =
        ENNReal.ofReal (switchingFactor L β ^ R.card) *
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β

private theorem ae_rate (L : ℕ) (β : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ e, ω e = true → bondRate L e = entryJ L := by
  refine ae_all_iff.mpr fun e => ?_
  rcases Auxiliary218.bondRate_cases L e with h | h
  · have hn : percolationMeasure L β {ω | ω e = true} = 0 := by
      rw [Auxiliary218.percolation_eval_true, h]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with ω hw
    exact fun he => (hw he).elim
  · exact Eventually.of_forall fun _ _ => h

private theorem switch_one (hs : Switch L β) (p : Labels) (v : Site)
    (w : ℕ → ℝ≥0∞) :
    (∫⁻ ω, rate L p * (closed 0 v p).indicator (fun ξ => w (middle p ξ)) ω
      ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ 2) *
        ∫⁻ ω, (opened 0 v p).indicator (fun ξ => w (middle p (cut p ξ))) ω
          ∂percolationMeasure L β := by
  let R := contacts p.1 p.2
  let f := fun ξ => w (middle p (cut p ξ))
  have hm : Measurable ((opened 0 v p).indicator f) :=
    ((meas_mid w p).comp (meas_set R false)).indicator (measurable_openChainEvent _ _ _ _ _)
  by_cases hc : (closed 0 v p).Nonempty
  · obtain ⟨η, hη⟩ := hc
    obtain ⟨hcard, hn⟩ := chainEvent_contacts hη
    have hr (i : Fin 2) : bondRate L (contact (p.1 i) (p.2 i)) =
        interaction L (p.2 i - p.1 i) := by
      rw [bondRate_eq, contact_val (hn i)]
      rfl
    by_cases h : ∀ e ∈ R, bondRate L e = entryJ L
    · have he : rate L p = ENNReal.ofReal (entryJ L ^ 2) := by
        have hrate (i : Fin 2) : interaction L (p.2 i - p.1 i) = entryJ L :=
          (hr i).symm.trans (h _ (mem_contacts.mpr ⟨i, rfl⟩))
        simp [rate, hrate, ENNReal.ofReal_pow (Auxiliary218.entryJ_nonneg' L)]
      rw [lintegral_const_mul _ ((meas_mid w p).indicator (meas_closed 0 v p)), he]
      have hs' := hs R h _ hm
      rw [show R.card = 2 from hcard] at hs'
      refine Eq.trans ?_ (hs'.trans ?_)
      · apply congrArg (_ * ·)
        refine lintegral_congr fun ω => ?_
        by_cases ho : ∀ e ∈ R, ω e = false
        · have hfix : cut p (setBonds R true ω) = ω := by
            funext e
            change setBonds R false _ _ = _
            by_cases he : e ∈ R <;> simp [setBonds, he, ho]
          rw [ite_eq_left ho, indicator_apply, indicator_apply, closed, closedChain_iff,
            and_iff_right ho]
          simp only [f, hfix, opened]
          rfl
        · exact (indicator_of_notMem (fun hc' => ho (closedChain_iff.mp hc').1) _).trans
            (ite_eq_right ho).symm
      · apply congrArg (_ * ·)
        refine lintegral_congr fun ω => ?_
        split <;> rename_i ho
        · rfl
        · exact (indicator_of_notMem (fun hw : ω ∈ opened 0 v p => ho hw.1) f).symm
    · obtain ⟨e, he, hne⟩ := not_forall₂.mp h
      have hzero : rate L p = 0 := by
        obtain ⟨i, rfl⟩ := mem_contacts.mp he
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [← hr, (Auxiliary218.bondRate_cases L _).resolve_right hne, ENNReal.ofReal_zero]
      have hvan : (opened 0 v p).indicator f =ᵐ[percolationMeasure L β] 0 := by
        filter_upwards [ae_rate L β] with ω hw
        exact indicator_of_notMem (fun hω : ω ∈ opened 0 v p => hne (hw _ (hω.1 e he))) f
      rw [lintegral_congr_ae hvan]
      simp [hzero]
  · have ho : ¬ (opened 0 v p).Nonempty := fun ⟨_, h⟩ => hc ⟨_, h.2⟩
    simp [Set.not_nonempty_iff_eq_empty.mp hc, Set.not_nonempty_iff_eq_empty.mp ho]

@[expose] def mass (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (v : Site) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | v ∈ cluster ω 0}, w (pivotalDist ω 0 v) ∂percolationMeasure L β

theorem switch_rows (hc : Cuts L) (hs : Switch L β) (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) :
    (∫⁻ ω, row L w d ω 0 ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ 2) * ∑' v, d v * mass L β (total w) v := by
  have hq (v : Site) (q : Labels) : Measurable (fun ω => rate L q *
      (closed 0 v q).indicator (fun ξ => w (middle q ξ)) ω) :=
    measurable_const.mul ((meas_mid w q).indicator (meas_closed _ _ _))
  unfold row
  rw [lintegral_tsum (fun v => show AEMeasurable (fun ω => d (v-0) * ∑' q, rate L q *
    (closed 0 v q).indicator (fun ξ => w (middle q ξ)) ω) (percolationMeasure L β) from
    (measurable_const.mul (Measurable.tsum (hq v))).aemeasurable),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [sub_zero, lintegral_const_mul _ (Measurable.tsum (hq v)), mul_left_comm _ (d v)]
  congr 1
  rw [lintegral_tsum (fun q => (hq v q).aemeasurable)]
  simp_rw [switch_one hs, ENNReal.tsum_mul_left]
  congr 1
  rw [← lintegral_tsum (fun q => show AEMeasurable ((opened 0 v q).indicator
    (fun ξ => w (middle q (cut q ξ)))) (percolationMeasure L β) from
    (((meas_mid w q).comp (meas_set _ false)).indicator
    (measurable_openChainEvent ∅ 0 v q.1 q.2)).aemeasurable), mass,
    ← lintegral_indicator (Auxiliary2965.measurable_mem 0 v)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_rate L β] with ω hr
  exact count hc hr v w

abbrev graph := ContactGraph.path 2 false
abbrev marks : Fin 3 → ℕ := ![1,0,1]
abbrev Vert := (i : Fin 3) → Fin (marks i) → Site
abbrev Tuple := Fin 3 → Finset Site
@[expose] def test (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) : LabelledTest graph marks :=
  fun η _ ℓ v => w (pivotalDist (η (1 : Fin 3)) (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1) *
    d (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩)

@[expose] def raw (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) : ℝ≥0∞ :=
  exposureSum L β graph (0 : Fin 3)
    (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) marks (test w d)

private def verts : Site × Site ≃ Vert where
  toFun t i _ := if i = 0 then t.1 else t.2
  invFun v := (v 0 ⟨0, by decide⟩, v 2 ⟨0, by decide⟩)
  left_inv _ := rfl
  right_inv v := by
    funext i
    fin_cases i <;> funext j <;> fin_cases j <;> rfl

private def valid (ω : Config) (A : Tuple) : Prop :=
  ((∀ i, (A i : Set Site) ∈ clusters ω) ∧ Function.Injective A) ∧ (0 : Site) ∈ A 0

private def fits (A : Tuple) (p : Labels) : Prop :=
  ∀ i : Fin 2, p.1 i ∈ A i.castSucc ∧ p.2 i ∈ A i.succ

private theorem labelled (L : ℕ) (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) (ω : Config) (A : Tuple) :
    (if valid ω A then labelledWeight L graph marks (test w d) (fun _ => ω) A /
        ((A 0).card : ℝ≥0∞) else 0) =
    ∑' u : Site, ∑' v : Site, ∑' p : Labels,
      if valid ω A ∧ fits A p ∧ u ∈ A 0 ∧ v ∈ A 2 then
        d (v-u) * (rate L p * w (middle p ω)) / (A 0).card else 0 := by
  by_cases hA : valid ω A
  · let E := Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => Site) (fun _ => Site)
    rw [ite_eq_left hA]
    unfold labelledWeight
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    simp_rw [tsum_comm (ι := Site) (ι' := Labels)]
    rw [← E.tsum_eq]
    refine tsum_congr fun ℓ => ?_
    erw [← ENNReal.tsum_mul_right, ← verts.tsum_eq, tsum_prod']
    change Fin 2 → Site × Site at ℓ
    refine tsum_congr fun u => tsum_congr fun v => ?_
    have hv : (∀ (i : Fin 3) (s : Fin (marks i)), verts (u,v) i s ∈ A i) ↔
        u ∈ A 0 ∧ v ∈ A 2 := by
      refine ⟨fun h => ⟨h 0 ⟨0, by decide⟩, h 2 ⟨0, by decide⟩⟩, ?_⟩
      rintro ⟨hu,hv⟩ i
      fin_cases i <;> intro s <;> fin_cases s
      · exact hu
      · exact hv
    have hx : (∏ i : Fin 2, if (ℓ i).1 ∈ A i.castSucc ∧ (ℓ i).2 ∈ A i.succ then
        ENNReal.ofReal (interaction L ((ℓ i).2 - (ℓ i).1)) else 0) =
          if fits A (E ℓ) then rate L (E ℓ) else 0 := by
      rw [Fintype.prod_ite_zero]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    have hy : (∏ i, ∏ s, if verts (u,v) i s ∈ A i then (1 : ℝ≥0∞) else 0) =
        if u ∈ A 0 ∧ v ∈ A 2 then 1 else 0 := by
      simp only [Fintype.prod_ite_zero, Finset.prod_const_one, hv]
    erw [hx, hy]
    change _ * _ * (w (middle (E ℓ) ω) * d (v-u)) * _ = _
    simp only [hA, true_and, div_eq_mul_inv]
    split_ifs <;> simp_all only [zero_mul, mul_zero, mul_one, not_true_eq_false, false_and,
      true_and, not_false_eq_true]; ac_rfl
  · simp [hA]

private abbrev piece (u : Site) (p : Labels) (ω : Config) (i : Fin 3) :=
  cluster ω (chainRoot u p.2 i)

private theorem tuple_iff (ω : Config) (p : Labels) (u v : Site) (A : Tuple) :
    valid ω A ∧ fits A p ∧ u ∈ A 0 ∧ v ∈ A 2 ↔
      u ∈ cluster ω 0 ∧ ω ∈ closed u v p ∧ ∀ i, (A i : Set Site) = piece u p ω i := by
  constructor
  · rintro ⟨⟨⟨hA, hinj⟩, h0⟩, hf, hu, hv⟩
    have he (i) : (A i : Set Site) = piece u p ω i := by
      have hm : chainRoot u p.2 i ∈ (A i : Set Site) := by
        cases i using Fin.cases with
        | zero => exact hu
        | succ k => exact (hf k).2
      obtain ⟨x, hx⟩ := hA i
      rw [← hx] at hm ⊢
      exact (cluster_eq_of_mem hm).symm
    refine ⟨(mem_cluster_comm ω 0 u).mpr ?_, (closed_iff _ _ _ _).mpr
      ⟨fun i => ?_, fun i k h => ?_⟩, he⟩
    · change (0 : Site) ∈ piece u p ω 0
      rw [← he]
      exact h0
    · change chainTarget p.1 v i ∈ piece u p ω i
      rw [← he]
      cases i using Fin.lastCases with
      | last => rw [chainTarget, Fin.snoc_last]; exact hv
      | cast k => simpa using (hf k).1
    · exact hinj (Finset.coe_injective ((he i).trans (h.trans (he k).symm)))
  · rintro ⟨hu, hc, he⟩
    obtain ⟨hm, hi⟩ := (closed_iff _ _ _ _).mp hc
    have hr (i) : chainRoot u p.2 i ∈ A i := by
      rw [← Finset.mem_coe, he]
      exact mem_cluster_self _ _
    have ht (i) : chainTarget p.1 v i ∈ A i := by
      rw [← Finset.mem_coe, he]
      exact hm i
    refine ⟨⟨⟨fun i => ⟨_, (he i).symm⟩, fun i k h => hi ?_⟩, ?_⟩,
      fun i => ⟨?_, hr i.succ⟩, hr 0, ?_⟩
    · exact (he i).symm.trans (by rw [h, he])
    · rw [← Finset.mem_coe, he]
      exact (mem_cluster_comm ω 0 u).mp hu
    · simpa using ht i.castSucc
    · have h := ht (Fin.last 2)
      rw [chainTarget, Fin.snoc_last] at h
      exact h

private theorem collapse (ω : Config) (hω : ∀ x, (cluster ω x).Finite)
    (p : Labels) (u v : Site) (L : ℕ) (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) :
    (∑' A : Tuple, if valid ω A ∧ fits A p ∧ u ∈ A 0 ∧ v ∈ A 2 then
      d (v-u) * (rate L p * w (middle p ω)) / (A 0).card else 0) =
    if u ∈ cluster ω 0 then d (v-u) * (rate L p *
      (closed u v p).indicator (fun ξ => w (middle p ξ)) ω) / Auxiliary2965.size (cluster ω 0)
    else 0 := by
  let B : Tuple := fun i => (hω (chainRoot u p.2 i)).toFinset
  have he (i) : (B i : Set Site) = piece u p ω i := Set.Finite.coe_toFinset _
  rw [tsum_eq_single B]
  · simp only [tuple_iff, he, implies_true, and_true, indicator_apply]
    by_cases hu : u ∈ cluster ω 0
    · have hm : Auxiliary2965.size (cluster ω 0) = ((B 0).card : ℝ≥0∞) := by
        rw [← cluster_eq_of_mem hu]
        change ((piece u p ω 0).encard : ℝ≥0∞) = _
        rw [← he, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      by_cases hc : ω ∈ closed u v p <;> simp [hu, hc, hm]
    · simp [hu]
  · intro A hA
    exact ite_eq_right fun h => hA (funext fun i => Finset.coe_injective
      (((tuple_iff _ _ _ _ _).mp h).2.2 i |>.trans (he i).symm))

private theorem resolve (L : ℕ) (ω : Config) (hω : ∀ x, (cluster ω x).Finite)
    (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) :
    (∑' A : Tuple, if valid ω A then labelledWeight L graph marks (test w d) (fun _ => ω) A /
        ((A 0).card : ℝ≥0∞) else 0) =
    ∑' u : Site, if u ∈ cluster ω 0 then row L w d ω u / Auxiliary2965.size (cluster ω 0) else 0 := by
  simp_rw [labelled, tsum_comm (ι := Tuple) (ι' := Site),
    tsum_comm (ι := Tuple) (ι' := Labels), collapse ω hω]
  refine tsum_congr fun u => ?_
  by_cases hu : u ∈ cluster ω 0
  · simp only [hu, ite_true, row, div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  · simp [hu]

theorem raw_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hc : Cuts L) (hs : Switch L β)
    (w : ℕ → ℝ≥0∞) (d : Site → ℝ≥0∞) :
    raw L β w d =
      ENNReal.ofReal (switchingFactor L β ^ 2) * ∑' v, d v * mass L β (total w) v := by
  let Q := fun ω u A => row L w d ω u / Auxiliary2965.size A
  have hm (x u) : Measurable (fun ω => Q ω u (cluster ω x)) :=
    (meas_row L w d u).div (Auxiliary2965.measurable_size x)
  have hi (ω u z A) : Q (shiftConfig z ω) (u+z) ((· + z) '' A) = Q ω u A := by
    simp only [Q, shift, Auxiliary2965.size, (add_left_injective z).encard_image]
  rw [← switch_rows hc hs]
  refine Eq.trans ?_ ((Auxiliary2965.reroot_rows L β Q hm hi).trans ?_)
  · have hp := measurePreserving_eval (fun _ : Option (Fin 3) => percolationMeasure L β) none
    have hmeas : Measurable (fun ω => ∑' u : Site,
        if u ∈ cluster ω 0 then Q ω u (cluster ω 0) else 0) :=
      Measurable.tsum fun u => (hm _ u).ite (Auxiliary2965.measurable_mem 0 u) measurable_const
    rw [← hp.lintegral_comp hmeas]
    apply lintegral_congr_ae
    filter_upwards [hp.quasiMeasurePreserving.ae (Auxiliary2965.ae_finite_clusters hβ)] with ω hω
    refine Eq.trans ?_ (resolve L (ω none) hω w d)
    apply tsum_congr
    intro A
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · refine lintegral_congr_ae ?_
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    have h0 : Auxiliary2965.size (cluster ω 0) ≠ 0 := by
      simp [Auxiliary2965.size, Set.nonempty_iff_ne_empty.mp ⟨_, mem_cluster_self ω 0⟩]
    exact ENNReal.mul_div_cancel h0 (by simp [Auxiliary2965.size, (hω 0).not_infinite])

private theorem pivotal_bound {ω : Config} (hfin : (cluster ω 0).Finite)
    (v : cluster ω 0) : pivotalDist ω 0 v ≤ (cluster ω 0).ncard := by
  obtain ⟨p, hp⟩ := ((SimpleGraph.reachable_iff_reflTransGen
    (G := openGraph ω) 0 v).2 v.2).exists_isPath
  have hed := Set.ncard_le_ncard_of_injOn (s := pivotalBonds ω 0 v)
    (t := (p.edges.toFinset : Set (Sym2 Site))) Subtype.val
    (fun e he => List.mem_toFinset.mpr (Auxiliary21.mem_edges p he)) Subtype.val_injective.injOn
    p.edges.toFinset.finite_toSet
  have hsub : (p.support.toFinset : Set Site) ⊆ cluster ω 0 := by
    intro z hz
    exact (SimpleGraph.reachable_iff_reflTransGen (G := openGraph ω) 0 z).1
      ⟨p.takeUntil z (List.mem_toFinset.mp hz)⟩
  have hlen := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at hlen
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    p.length_edges] at hed
  exact hed.trans ((Nat.le_succ _).trans hlen)

def major (L : ℕ) (β : ℝ≥0) (k : ℕ) (v : Site) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | v ∈ cluster ω 0}, Auxiliary2965.size (cluster ω 0) ^ k ∂percolationMeasure L β

theorem major_lt (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    (∑' v, major L β k v) < ⊤ := by
  unfold major
  simp_rw [← lintegral_indicator (Auxiliary2965.measurable_mem 0 _)]
  rw [← lintegral_tsum (fun v =>
    ((Auxiliary2965.measurable_size 0).pow_const k |>.indicator (Auxiliary2965.measurable_mem 0 v)).aemeasurable)]
  refine lt_of_eq_of_lt (lintegral_congr ?_) (lintegral_encard_pow_lt_top hβ (k+1))
  intro ω
  rw [pow_succ]
  conv_rhs => rhs; rw [← ENNReal.tsum_set_one]
  rw [← ENNReal.tsum_mul_left,
    tsum_subtype (cluster ω 0) (fun _ => Auxiliary2965.size (cluster ω 0) ^ k * 1)]
  exact tsum_congr fun v => by simp only [indicator_apply, Set.mem_ofPred_eq, mul_one]

theorem mass_le {γ : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hle : β ≤ γ)
    (k : ℕ) {w : ℕ → ℝ≥0∞} (hw : ∀ n, w n ≤ (n : ℝ≥0∞) ^ k) (v : Site) :
    mass L β w v ≤ major L γ k v := by
  refine le_trans (b := major L β k v) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (Auxiliary2965.ae_finite_clusters hβ),
      ae_restrict_mem (Auxiliary2965.measurable_mem 0 v)] with ω hω hv
    rw [Auxiliary2965.size, ← (hω 0).cast_ncard_eq, ENat.toENNReal_coe]
    exact (hw _).trans (pow_le_pow_left' (Nat.cast_le.mpr (pivotal_bound (hω 0) ⟨v,hv⟩)) _)
  · unfold major
    rw [← lintegral_indicator (Auxiliary2965.measurable_mem 0 v),
      ← lintegral_indicator (Auxiliary2965.measurable_mem 0 v)]
    apply lintegral_cluster_mono L hle
      ((Bridge.measurable_coe_encard.pow_const k).indicator (measurableSet_mem v))
    intro A B h
    by_cases ha : v ∈ A
    · simp only [indicator_apply, Set.mem_ofPred_eq, ha, h ha, ite_true]
      exact pow_le_pow_left' (ENat.toENNReal_mono (Set.encard_le_encard h)) k
    · simp [indicator_apply, ha]

theorem total_le {w : ℕ → ℝ≥0∞} (hw : ∀ n, w n ≤ 1) (n : ℕ) :
    total w n ≤ (n : ℝ≥0∞) ^ 2 := by
  rw [sq, total]
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (n : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        _ ≤ ∑ _i ∈ Finset.range j, (1 : ℝ≥0∞) := Finset.sum_le_sum fun i _ => hw i
        _ ≤ _ := by simpa using (Finset.mem_range.mp hj).le
    _ = _ := by simp

end
end Auxiliary678
end Z6
