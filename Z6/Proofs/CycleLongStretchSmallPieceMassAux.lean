module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec6
public import Z6.Foundations.RootedLaw
import Z6.Combinatorics.PivotalOrder
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Proofs.TwoContactPolynomialReductionToOne

/-! # Cut pieces and contact sums -/
@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary374
open SimpleGraph TreeWitnesses

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

def shortStretch (ω : Config) (u v : Site) (m : ℕ) (R : ℝ) : Prop :=
  ∃ p : (openGraph ω).Walk u v, p.IsPath ∧
    ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
      p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
      m ≤ ({e ∈ pivotalBonds ω u v |
        p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
          p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
      ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
        ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
          ℝ≥0∞) ≤ ENNReal.ofReal R

abbrev cut (ω : Config) (b : Finset Bond) : Config :=
  fun e => if e ∈ b then false else ω e

private theorem reach_iff {ω : Config} {u v : Site} :
    (openGraph ω).Reachable u v ↔ v ∈ cluster ω u :=
  reachable_iff_reflTransGen u v

private theorem closed_le (ω : Config) (b : Finset Bond) : cut ω b ≤ ω := by
  intro e
  by_cases he : e ∈ b <;> simp [cut, he]

private theorem work_inside {σ η : Config} {u : Site}
    (h : ∀ ⦃a b⦄, a ∈ cluster σ u → b ∈ cluster σ u →
      (openGraph σ).Adj a b → (openGraph η).Adj a b) :
    cluster σ u ⊆ cluster η u := by
  intro y hy
  induction hy with
  | refl => exact mem_cluster_self _ _
  | tail ha hab ih => exact ih.tail (h ha (ha.tail hab) hab)

private theorem open_inside {ω : Config} {a b : Site} (h : (openGraph ω).Adj a b) :
    ∃ e : Bond, e.1 = s(a,b) ∧ ω e = true := by
  obtain ⟨hne, he⟩ := h
  exact ⟨⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩, rfl, he⟩

private theorem adj_of_open {ω : Config} {a b : Site} {e : Bond}
    (he : e.1 = s(a,b)) (ho : ω e = true) : (openGraph ω).Adj a b := by
  have hne := Sym2.mk_isDiag_iff.not.mp (he ▸ e.2)
  exact ⟨hne, (Subtype.ext he : e = ⟨s(a,b), _⟩) ▸ ho⟩

private theorem pivot_ends {ω : Config} {u v : Site} {e : Bond}
    (he : e ∈ pivotalBonds ω u v) :
    ∃ a ∈ e.1, ∃ b ∈ e.1,
      a ∈ cluster (Function.update ω e false) u ∧ b ∉ cluster (Function.update ω e false) u := by
  by_contra hn
  push Not at hn
  have hback : cluster ω u ⊆ cluster (Function.update ω e false) u := by
    intro z hz
    induction hz with
    | refl => exact mem_cluster_self _ _
    | @tail a b _ hab ih =>
      obtain ⟨f, hf, hfopen⟩ := open_inside (ω := ω) hab
      by_cases hfe : f = e
      · subst f
        exact hn a (hf.symm ▸ Sym2.mem_mk_left _ _) b
          (hf.symm ▸ Sym2.mem_mk_right _ _) ih
      · exact ih.tail (adj_of_open hf (by rw [Function.update_of_ne hfe]; exact hfopen))
  exact he.2.2 (hback he.2.1)

private theorem pivot_side {ω : Config} {u v : Site} (p : (openGraph ω).Walk u v)
    (hp : p.IsPath) {e f : Bond} (he : e ∈ pivotalBonds ω u v)
    (hf : f.1 ∈ p.edges) (hne : f ≠ e) :
    (p.edges.idxOf f.1 < p.edges.idxOf e.1 →
      ∀ a ∈ f.1, a ∈ cluster (Function.update ω e false) u) ∧
    (p.edges.idxOf e.1 < p.edges.idxOf f.1 →
      ∀ a ∈ f.1, a ∉ cluster (Function.update ω e false) u) := by
  have h := (Auxiliary21.key ω e p hp.isTrail.edges_nodup (Reachable.refl _)
    (Auxiliary21.not_reach he)).2 f.1 hf (fun hh => hne (Subtype.ext hh))
  simpa only [reach_iff] using h

private theorem pivot_index {ω : Config} {u v : Site} (p : (openGraph ω).Walk u v)
    {e f : Bond} (he : e ∈ pivotalBonds ω u v) (h : p.edges.idxOf e.1 = p.edges.idxOf f.1) :
    e = f :=
  Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p he)).mp h)

private theorem same_source_order {ω : Config} {u v z : Site}
    (p : (openGraph ω).Walk u v) (hp : p.IsPath)
    (q : (openGraph ω).Walk u z) (hq : q.IsPath)
    {e f : Bond} (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (he' : e ∈ pivotalBonds ω u z) (hf' : f ∈ pivotalBonds ω u z)
    (hlt : p.edges.idxOf e.1 < p.edges.idxOf f.1) :
    q.edges.idxOf e.1 < q.edges.idxOf f.1 := by
  have hne : e ≠ f := fun h => (lt_irrefl _) (h ▸ hlt)
  have hn : q.edges.idxOf e.1 ≠ q.edges.idxOf f.1 := fun heq => hne (pivot_index q he' heq)
  by_contra! hq'
  have hrev : q.edges.idxOf f.1 < q.edges.idxOf e.1 := by omega
  obtain ⟨a, ha, _, _, _, _⟩ := pivot_ends hf
  exact (pivot_side p hp he (Auxiliary21.mem_edges p hf) hne.symm).2 hlt a ha
    ((pivot_side q hq he' (Auxiliary21.mem_edges q hf') hne.symm).1 hrev a ha)

private theorem cut_le_close {ω : Config} {b : Finset Bond} {e : Bond} (he : e ∈ b) :
    cut ω b ≤ Function.update ω e false := by
  intro f
  by_cases hf : f = e
  · subst f
    simp [cut, he]
  · rw [Function.update_of_ne hf]
    exact closed_le ω b f

private theorem update_le (ω : Config) (e : Bond) : Function.update ω e false ≤ ω := by
  intro f
  by_cases h : f = e <;> simp [h, Function.update_of_ne]

private theorem closed_twice_le {ω : Config} (e₁ e₂ : Bond) :
    let θ := Function.update (Function.update ω e₁ false) e₂ false
    θ ≤ Function.update ω e₁ false ∧ θ ≤ Function.update ω e₂ false :=
  ⟨update_le _ _, update_false_le_update_false (update_le _ _) _⟩

private theorem mem_same_cluster {ω : Config} {x a b : Site}
    (ha : a ∈ cluster ω x) (hb : b ∈ cluster ω x) : b ∈ cluster ω a := by
  rwa [cluster_eq_of_mem ha]

private theorem endpoints_between {ω : Config} {u v x : Site} {b : Finset Bond}
    (hb : (b : Set Bond) ⊆ pivotalBonds ω u v) (p : (openGraph ω).Walk u v)
    (hp : p.IsPath) {e₁ e₂ : Bond} (h₁ : e₁ ∈ pivotalBonds ω u v)
    (h₂ : e₂ ∈ pivotalBonds ω u v)
    (hs₁ : ∀ a ∈ e₁.1, a ∈ cluster (cut ω b) x)
    (hs₂ : ∀ a ∈ e₂.1, a ∈ cluster (cut ω b) x) (e : Bond) (he : e ∈ b) :
    p.edges.idxOf e.1 < p.edges.idxOf e₁.1 ∨ p.edges.idxOf e₂.1 < p.edges.idxOf e.1 := by
  have he' := hb he
  obtain ⟨a, ha, d, hd, hleft, hright⟩ := pivot_ends he'
  have hn (f : Bond) (hsub : ∀ a ∈ f.1, a ∈ cluster (cut ω b) x) : e ≠ f := by
    rintro rfl
    have hc := cluster_mono (cut_le_close he) _
      (mem_same_cluster (hsub a ha) (hsub d hd))
    exact hright (hleft.trans hc)
  have hi₁ : p.edges.idxOf e.1 ≠ p.edges.idxOf e₁.1 := fun h => hn e₁ hs₁ (pivot_index p he' h)
  have hi₂ : p.edges.idxOf e.1 ≠ p.edges.idxOf e₂.1 := fun h => hn e₂ hs₂ (pivot_index p he' h)
  by_contra! h
  have hla : p.edges.idxOf e₁.1 < p.edges.idxOf e.1 := by omega
  have hrd : p.edges.idxOf e.1 < p.edges.idxOf e₂.1 := by omega
  obtain ⟨a₁, ha₁, _, _, _, _⟩ := pivot_ends h₁
  obtain ⟨a₂, ha₂, _, _, _, _⟩ := pivot_ends h₂
  have hc₁ := (pivot_side p hp he' (Auxiliary21.mem_edges p h₁) (hn e₁ hs₁).symm).1 hla a₁ ha₁
  have hc₂ := (pivot_side p hp he' (Auxiliary21.mem_edges p h₂) (hn e₂ hs₂).symm).2 hrd a₂ ha₂
  exact hc₂ (hc₁.trans (cluster_mono (cut_le_close he) _
    (mem_same_cluster (hs₁ a₁ ha₁) (hs₂ a₂ ha₂))))

private theorem middle_inside_piece {ω : Config} {u v x : Site} {b : Finset Bond}
    (hb : (b : Set Bond) ⊆ pivotalBonds ω u v) (p : (openGraph ω).Walk u v)
    (hp : p.IsPath) {e₁ e₂ : Bond} (h₁ : e₁ ∈ pivotalBonds ω u v)
    (h₂ : e₂ ∈ pivotalBonds ω u v) (hlt : p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1)
    (hs₁ : ∀ a ∈ e₁.1, a ∈ cluster (cut ω b) x)
    (hs₂ : ∀ a ∈ e₂.1, a ∈ cluster (cut ω b) x)
    {w : Site} (hw : w ∈ e₁.1) (hwu : w ∉ cluster (Function.update ω e₁ false) u) :
    cluster (Function.update (Function.update ω e₁ false) e₂ false) w ⊆ cluster (cut ω b) x := by
  let θ := Function.update (Function.update ω e₁ false) e₂ false
  have hne : e₁ ≠ e₂ := fun eq => (lt_irrefl _) (eq ▸ hlt)
  have hw₂ := (pivot_side p hp h₂ (Auxiliary21.mem_edges p h₁) hne).1 hlt w hw
  have havoid {a e} (ha : a ∈ cluster θ w) (hae : a ∈ (e : Bond).1) : e ∉ b := by
    intro he
    have he' := hb he
    rcases endpoints_between hb p hp h₁ h₂ hs₁ hs₂ e he with h | h
    · have hd := (pivot_side p hp h₁ (Auxiliary21.mem_edges p he')
        (fun eq => (lt_irrefl _) (eq ▸ h))).1 h a hae
      exact hwu (hd.trans ((mem_cluster_comm _ _ _).mp
        (cluster_mono (closed_twice_le (ω := ω) e₁ e₂).1 _ ha)))
    · have hd := (pivot_side p hp h₂ (Auxiliary21.mem_edges p he')
        (fun eq => (lt_irrefl _) (eq ▸ h))).2 h a hae
      exact hd (hw₂.trans (cluster_mono (closed_twice_le (ω := ω) e₁ e₂).2 _ ha))
  rw [← cluster_eq_of_mem (hs₁ w hw)]
  apply work_inside
  intro a d ha _ had
  obtain ⟨e, he, heopen⟩ := open_inside had
  apply adj_of_open he
  rw [show cut ω b e = ω e from ite_eq_right (havoid ha (he.symm ▸ Sym2.mem_mk_left _ _))]
  have hle := (closed_twice_le (ω := ω) e₁ e₂).1 e
  exact Bool.le_iff_imp.mp (hle.trans (update_le ω e₁ e)) heopen

private theorem stretch_of_internal_pivots {ω : Config} {u v z x : Site}
    {b : Finset Bond} (hb : (b : Set Bond) ⊆ pivotalBonds ω u v)
    (huv : v ∈ cluster ω u) (huz : z ∈ cluster ω u) {m : ℕ} (hm : 2 ≤ m) {R : ℝ}
    (hsize : ((cluster (cut ω b) x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R)
    (hn : m ≤ ({e ∈ pivotalBonds ω u v |
      e ∈ pivotalBonds ω u z ∧ ∀ a ∈ e.1, a ∈ cluster (cut ω b) x} : Set Bond).ncard) :
    shortStretch ω u z m R := by
  classical
  obtain ⟨p, hp⟩ := (reach_iff.mpr huv).exists_isPath
  obtain ⟨q, hq⟩ := (reach_iff.mpr huz).exists_isPath
  let S : Set Bond := {e ∈ pivotalBonds ω u v |
    e ∈ pivotalBonds ω u z ∧ ∀ a ∈ e.1, a ∈ cluster (cut ω b) x}
  have hfin : S.Finite := (pivotalBonds_finite huv).subset (fun _ he => he.1)
  let F := hfin.toFinset
  have hF : ∀ e, e ∈ F ↔ e ∈ S := fun _ => hfin.mem_toFinset
  have hcard : m ≤ F.card := by simpa only [F, ← Set.ncard_eq_toFinset_card S hfin] using hn
  have hnon : F.Nonempty := Finset.card_pos.mp (by omega)
  let idx := fun (e : Bond) => p.edges.idxOf e.1
  obtain ⟨e₁, he₁, hlo⟩ := Finset.exists_min_image F idx hnon
  obtain ⟨e₂, he₂, hhi⟩ := Finset.exists_max_image F idx hnon
  obtain ⟨h₁, h₁', hs₁⟩ := (hF _).mp he₁
  obtain ⟨h₂, h₂', hs₂⟩ := (hF _).mp he₂
  have hlt : idx e₁ < idx e₂ := by
    by_contra! h
    have hsub : F ⊆ {e₁} := by
      intro e he
      have hmin := hlo e he
      have hmax := hhi e he
      exact Finset.mem_singleton.mpr ((pivot_index p h₁ (by change idx e₁ = idx e; omega)).symm)
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  obtain ⟨_, _, w, hw, _, hwu⟩ := pivot_ends h₁
  refine ⟨q, hq, e₁, e₂, h₁', h₂', same_source_order p hp q hq h₁ h₂ h₁' h₂' hlt, ?_,
    w, hw, hwu, ?_⟩
  · refine hn.trans (Set.ncard_le_ncard ?_ ((pivotalBonds_finite huz).subset (fun _ h => h.1)))
    intro e he
    refine ⟨he.2.1, ?_, ?_⟩
    · rcases (hlo e ((hF _).mpr he)).lt_or_eq with h | h
      · exact (same_source_order p hp q hq h₁ he.1 h₁' he.2.1 h).le
      · rw [pivot_index p h₁ h]
    · rcases (hhi e ((hF _).mpr he)).lt_or_eq with h | h
      · exact (same_source_order p hp q hq he.1 h₂ he.2.1 h₂' h).le
      · rw [pivot_index p he.1 h]
  · exact (ENat.toENNReal_le.mpr (Set.encard_le_encard
      (middle_inside_piece hb p hp h₁ h₂ hlt hs₁ hs₂ hw hwu))).trans hsize

private theorem piv_symm (ω : Config) (u v : Site) : pivotalBonds ω u v = pivotalBonds ω v u := by
  ext e
  change (ω e = true ∧ v ∈ cluster ω u ∧ v ∉ cluster (Function.update ω e false) u) ↔
    (ω e = true ∧ u ∈ cluster ω v ∧ u ∉ cluster (Function.update ω e false) v)
  rw [mem_cluster_comm ω u v, mem_cluster_comm (Function.update ω e false) u v]

private theorem stretch_to_mark {ω : Config} {u v z x : Site} {b : Finset Bond}
    (hb : (b : Set Bond) ⊆ pivotalBonds ω u v)
    (huv : v ∈ cluster ω u) (huz : z ∈ cluster ω u) {m : ℕ} (hm : 2 ≤ m) {R : ℝ}
    (hsize : ((cluster (cut ω b) x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R)
    (hn : 4 * m + 8 ≤ ({e ∈ pivotalBonds ω u v |
      ∀ a ∈ e.1, a ∈ cluster (cut ω b) x} : Set Bond).ncard) :
    shortStretch ω u z m R ∨ shortStretch ω v z m R := by
  let S : Set Bond := {e ∈ pivotalBonds ω u v | ∀ a ∈ e.1, a ∈ cluster (cut ω b) x}
  let U := {e ∈ S | e ∈ pivotalBonds ω u z}
  let V := {e ∈ S | e ∈ pivotalBonds ω v z}
  have hvz := mem_same_cluster huv huz
  have hsub : S ⊆ U ∪ V := by
    intro e he
    by_cases h : e ∈ pivotalBonds ω u z
    · exact Or.inl ⟨he, h⟩
    · refine Or.inr ⟨he, he.1.1, hvz, ?_⟩
      intro hvc
      have huc : z ∈ cluster (Function.update ω e false) u := by
        by_contra hnot
        exact h ⟨he.1.1, huz, hnot⟩
      exact he.1.2.2 (huc.trans ((mem_cluster_comm _ _ _).mp hvc))
  have hfin : S.Finite := (pivotalBonds_finite huv).subset (fun _ he => he.1)
  have hcard := (Set.ncard_le_ncard hsub
    ((show U.Finite from hfin.subset fun _ h => h.1).union
      (show V.Finite from hfin.subset fun _ h => h.1))).trans
    (Set.ncard_union_le U V)
  by_cases hu : m ≤ U.ncard
  · exact Or.inl (stretch_of_internal_pivots hb huv huz hm hsize (by
      convert hu using 2
      ext e
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩))
  · have hv : m ≤ V.ncard := by change _ ≤ S.ncard at hn; omega
    rw [piv_symm ω u v] at hb
    refine Or.inr (stretch_of_internal_pivots hb ((mem_cluster_comm ω u v).mp huv)
      hvz hm hsize ?_)
    rw [← piv_symm ω u v]
    convert hv using 2
    ext e
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

abbrev goodCuts (L : ℕ) (β : ℝ≥0) (j m : ℕ) (t : ℝ)
    (ω : Config) (u v : Site) : Set (Finset Bond) :=
  {b | (b.card = j ∧ (b : Set Bond) ⊆ pivotalBonds ω u v) ∧
    ∃ x ∈ cluster ω u, normalizedVolume L β (cluster (cut ω b) x) < t ∧
      4 * m + 8 ≤ ({e ∈ pivotalBonds ω u v |
        ∀ a ∈ e.1, a ∈ cluster (cut ω b) x} : Set Bond).ncard}

theorem goodCuts_card_le (L : ℕ) (β : ℝ≥0) (j m : ℕ) (t : ℝ)
    (ω : Config) {u v : Site} (huv : v ∈ cluster ω u) :
    (goodCuts L β j m t ω u v).ncard ≤ pivotalDist ω u v ^ j := by
  classical
  let hp := pivotalBonds_finite huv
  let F := hp.toFinset.powersetCard j
  have hsub : goodCuts L β j m t ω u v ⊆ (F : Set (Finset Bond)) := by
    intro b hb
    exact Finset.mem_powersetCard.mpr ⟨fun e he => hp.mem_toFinset.mpr (hb.1.2 he), hb.1.1⟩
  refine (Set.ncard_le_ncard hsub).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card _ hp]
  exact Nat.choose_le_pow _ _

theorem goodCuts_stretch {L j m : ℕ} {β : ℝ≥0} {t : ℝ}
    {ω : Config} {u v z : Site} (huv : v ∈ cluster ω u) (huz : z ∈ cluster ω u)
    (hm : 2 ≤ m) (hζ : 0 < zetaReal L β) (hfin : ∀ x, (cluster ω x).Finite)
    (hne : (goodCuts L β j m t ω u v).Nonempty) :
    2 ≤ t * zetaReal L β ∧
      (shortStretch ω u z m (t * zetaReal L β) ∨ shortStretch ω v z m (t * zetaReal L β)) := by
  obtain ⟨b, hb, x, _, hv, hn⟩ := hne
  have hfin' := (hfin x).subset (cluster_mono (closed_le ω b) x)
  have ht : ((cluster (cut ω b) x).encard : ℝ≥0∞) ≤ ENNReal.ofReal (t * zetaReal L β) := by
    apply (ENNReal.toReal_le_toReal (ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hfin'))
      ENNReal.ofReal_ne_top).mp
    refine ((div_lt_iff₀ hζ).mp hv).le.trans ?_
    exact le_max_left _ _
  have hpos : 0 < ({e ∈ pivotalBonds ω u v |
      ∀ a ∈ e.1, a ∈ cluster (cut ω b) x} : Set Bond).ncard := by omega
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt hpos)
  obtain ⟨a, ha, d, hd, hau, hdu⟩ := pivot_ends he.1
  have hne : a ≠ d := fun h => hdu (h ▸ hau)
  have htwo : (2 : ℝ≥0∞) ≤ ((cluster (cut ω b) x).encard : ℝ≥0∞) := by
    have hle := ENat.toENNReal_le.mpr (Set.encard_le_encard
      (show ({a, d} : Set Site) ⊆ cluster (cut ω b) x from by
        simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨he.2 a ha, he.2 d hd⟩))
    rw [Set.encard_pair hne] at hle
    exact hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htwo.trans ht)
  have hR : 2 ≤ t * zetaReal L β := by
    have htpos : 0 ≤ t * zetaReal L β := by
      by_contra! hn
      rw [ENNReal.ofReal_of_nonpos hn.le] at ht
      exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 0) (htwo.trans ht)
    simpa [ENNReal.toReal_ofReal htpos] using hreal
  exact ⟨hR,
    stretch_to_mark hb.2 huv huz hm ht hn⟩

private theorem closeAt_update (A : Finset Site) (ω : Config) (e : Bond) :
    closeAt A (Function.update ω e false) = Function.update (closeAt A ω) e false := by
  funext f
  by_cases h : f = e
  · subst f
    simp [closeAt]
  · simp [closeAt, Function.update_of_ne h]

private theorem exterior_open (A : Finset Site) {ω : Config} {a b : Site}
    (ha : a ∉ A) (hb : b ∉ A) (h : (openGraph ω).Adj a b) :
    (openGraph (closeAt A ω)).Adj a b := by
  obtain ⟨e, he, ho⟩ := open_inside h
  apply adj_of_open he
  rw [closeAt, ite_eq_right]
  · exact ho
  · rintro ⟨x, hx, hxe⟩
    rw [he, Sym2.mem_iff] at hxe
    exact hxe.elim (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))

private theorem closeAt_le (A : Finset Site) (ω : Config) : closeAt A ω ≤ ω := by
  intro e
  unfold closeAt
  split_ifs <;> simp

private theorem stretch_closeAt {ω : Config} (A : Finset Site) {u v : Site}
    (hdis : ∀ x ∈ cluster ω u, x ∉ A) {m : ℕ} {R : ℝ} (h : shortStretch ω u v m R) :
    shortStretch (closeAt A ω) u v m R := by
  obtain ⟨p, hp, e₁, e₂, h₁, h₂, hlt, hcard, w, hw, hwu, hsize⟩ := h
  have hout (e : Sym2 Site) (he : e ∈ p.edges) : e ∈ (openGraph (closeAt A ω)).edgeSet := by
    induction e using Sym2.ind with
    | _ a b =>
      have ha := p.fst_mem_support_of_mem_edges he
      have hb := p.snd_mem_support_of_mem_edges he
      exact exterior_open A
        (hdis _ (reach_iff.mp (p.takeUntil a ha).reachable))
        (hdis _ (reach_iff.mp (p.takeUntil b hb).reachable)) (p.edges_subset_edgeSet he)
  let q := p.transfer (openGraph (closeAt A ω)) hout
  have hq : q.edges = p.edges := Walk.edges_transfer _ _
  have hpiv := pivotalBonds_antitone (closeAt_le A ω) (reach_iff.mp q.reachable)
  refine ⟨q, hp.transfer _, e₁, e₂, hpiv h₁, hpiv h₂, by simpa only [hq], ?_, w, hw, ?_, ?_⟩
  · rw [hq]
    exact hcard.trans (Set.ncard_le_ncard (fun _ he => ⟨hpiv he.1, he.2⟩)
      ((pivotalBonds_finite (reach_iff.mp q.reachable)).subset fun _ he => he.1))
  · rw [← closeAt_update]
    exact fun hh => hwu (cluster_mono (closeAt_le A _) _ hh)
  · rw [← closeAt_update, ← closeAt_update]
    exact (ENat.toENNReal_le.mpr (Set.encard_le_encard
      (cluster_mono (closeAt_le A _) _))).trans hsize

private theorem measurableSet_pivotal (u v : Site) (e : Bond) :
    MeasurableSet {ω : Config | e ∈ pivotalBonds ω u v} := by
  have hv : MeasurableSet {ω : Config | v ∈ cluster ω u} :=
    Bridge.measurable_cluster u (measurableSet_mem v)
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    (hv.inter (hv.preimage
      (show Measurable fun ω : Config => Function.update ω e false by fun_prop)).compl)

-- Fix a walk in the complete graph to express the event with countable unions.
theorem measurableSet_shortStretch (u v : Site) (m : ℕ) (R : ℝ) :
    MeasurableSet {ω : Config | shortStretch ω u v m R} := by
  classical
  let G : SimpleGraph Site := ⊤
  have : Countable (G.Walk u v) := SimpleGraph.Walk.support_injective.countable
  let event (p : G.Walk u v) (e₁ e₂ : Bond) (w : Site) : Set Config :=
    {ω | p.IsPath ∧ (∀ e ∈ p.edges, e ∈ (TreeWitnesses.openGraph ω).edgeSet) ∧
      e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
      p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
      m ≤ ({e ∈ pivotalBonds ω u v |
        p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
          p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
      w ∈ e₁.1 ∧ w ∉ cluster (Function.update ω e₁ false) u ∧
      ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
        ℝ≥0∞) ≤ ENNReal.ofReal R}
  have heq : {ω : Config | shortStretch ω u v m R} =
      ⋃ p : G.Walk u v, ⋃ e₁ : Bond, ⋃ e₂ : Bond, ⋃ w : Site, event p e₁ e₂ w := by
    ext ω
    simp only [mem_iUnion, Set.mem_ofPred_eq, event, shortStretch]
    constructor
    · rintro ⟨p, hp, e₁, e₂, h₁, h₂, horder, hcard, w, hw, hcut, hsize⟩
      let q := p.transfer G (fun _ he => SimpleGraph.edgeSet_mono
        (show TreeWitnesses.openGraph ω ≤ G from le_top) (p.edges_subset_edgeSet he))
      have hq : q.edges = p.edges := SimpleGraph.Walk.edges_transfer _ _
      refine ⟨q, e₁, e₂, w, hp.transfer _, ?_, h₁, h₂, ?_, ?_, hw, hcut, hsize⟩
      · simpa only [hq] using (fun _ he => p.edges_subset_edgeSet he)
      · simpa only [hq] using horder
      · simpa only [hq] using hcard
    · rintro ⟨p, e₁, e₂, w, hp, hopen, h₁, h₂, horder, hcard, hw, hcut, hsize⟩
      let q := p.transfer (TreeWitnesses.openGraph ω) hopen
      have hq : q.edges = p.edges := SimpleGraph.Walk.edges_transfer _ _
      refine ⟨q, hp.transfer _, e₁, e₂, h₁, h₂, ?_, ?_, w, hw, hcut, hsize⟩
      · simpa only [hq] using horder
      · simpa only [hq] using hcard
  rw [heq]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun e₁ =>
    MeasurableSet.iUnion fun e₂ => MeasurableSet.iUnion fun w => ?_
  have hopen (e : Sym2 Site) : MeasurableSet {ω : Config | e ∈ (TreeWitnesses.openGraph ω).edgeSet} := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet]
      change MeasurableSet {ω : Config | TreeWitnesses.adj ω a b}
      have h (hab : a ≠ b) : MeasurableSet {ω : Config |
          ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ = true} := by
        let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
        change MeasurableSet ((fun ω : Config => ω e) ⁻¹' ({true} : Set Bool))
        exact (measurable_pi_apply e) (measurableSet_singleton true)
      convert MeasurableSet.iUnion h using 1
      ext ω
      simp [TreeWitnesses.adj]
  have hwalk : MeasurableSet {ω : Config | ∀ e ∈ p.edges,
      e ∈ (TreeWitnesses.openGraph ω).edgeSet} := by
    convert MeasurableSet.iInter (fun e : {e // e ∈ p.edges} => hopen e) using 1
    ext ω
    simp
  have hpivs : Measurable fun ω : Config =>
      ({e ∈ pivotalBonds ω u v |
        p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
          p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond) := by
    apply Measurable.of_mem
    intro e
    apply measurableSet_setOfPred.mp
    exact (measurableSet_pivotal u v e).inter (MeasurableSet.const _)
  have hcard : MeasurableSet {ω : Config | m ≤ ({e ∈ pivotalBonds ω u v |
      p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
        p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard} :=
    (measurable_ncard.comp hpivs) (measurableSet_Ici (a := m))
  have hcut : MeasurableSet {ω : Config | w ∉ cluster (Function.update ω e₁ false) u} :=
    ((Bridge.measurable_cluster u (measurableSet_mem w)).preimage
      (show Measurable fun ω : Config => Function.update ω e₁ false by fun_prop)).compl
  have hsize : MeasurableSet {ω : Config |
      ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
        ℝ≥0∞) ≤ ENNReal.ofReal R} :=
    (Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster w).comp
      (show Measurable fun ω : Config => Function.update (Function.update ω e₁ false) e₂ false
        by fun_prop))) measurableSet_Iic
  exact (MeasurableSet.const _).inter (hwalk.inter ((measurableSet_pivotal u v e₁).inter
    ((measurableSet_pivotal u v e₂).inter ((MeasurableSet.const _).inter
      (hcard.inter ((MeasurableSet.const _).inter (hcut.inter hsize)))))))

abbrev Test := Config → Set Site → Set Site → Site → Site → ℝ≥0∞

noncomputable def one (L : ℕ) (β : ℝ≥0) (f : Test) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * ∑' x : A, ∑' u : B.val,
        ENNReal.ofReal (interaction L (u.val - x.val)) * ∑' w : B.val, f ω A B u w) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

noncomputable def two (L : ℕ) (β : ℝ≥0) (f : Test) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      ∑' (_ : A) (_ : B.val) (x : Fin 2 → A) (y : Fin 2 → B.val),
        (∏ i, ENNReal.ofReal (interaction L ((y i).val - (x i).val))) *
          f ω A B (y 0) (y 1)) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

noncomputable def rate (L : ℕ) (β : ℝ≥0) (A B : Set Site) : ℝ≥0∞ :=
  mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)

noncomputable def eventWeight (m : ℕ) (R : ℝ) (ω : Config) (u w : Site) : ℝ≥0∞ :=
  if shortStretch ω u w m R then 1 else 0

theorem one_event_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (m : ℕ) (R : ℝ) (D : ℝ≥0∞)
    (hrow : ∀ (A : Finset Site) (u : Site),
      (∫⁻ ω, ∑' w : clusterOff A ω u, eventWeight m R (closeAt A ω) u w
          ∂percolationMeasure L β) / susceptibility L β ≤ D) :
    one L β (fun ω _ _ u w => eventWeight m R ω u w) ≤
      (ENNReal.ofReal (flowG L β))⁻¹ * D := by
  classical
  let S (A : Finset Site) (u : Site) (ω : Config) :=
    ∑' w : clusterOff A ω u, eventWeight m R (closeAt A ω) u w
  have hmS (A : Finset Site) (u : Site) : Measurable (S A u) := by
    simp only [S, tsum_subtype]
    exact Measurable.tsum fun w => ((Measurable.ite (measurableSet_shortStretch u w m R)
      measurable_const measurable_const).comp (measurable_closeAt A)).indicator
        (Auxiliary257.measurableSet_mem_clusterOff A u w)
  let Q (A : Finset Site) (ω : Config) :=
    ∑' u : {u : Site // u ∉ A}, ENNReal.ofReal (attachWeight L A u) * S A u ω
  have hm (A : Finset Site) : Measurable (Q A) :=
    Measurable.tsum fun u => measurable_const.mul (hmS A u)
  have hQclose (A : Finset Site) (ω : Config) : Q A (closeAt A ω) = Q A ω := by
    apply tsum_congr
    intro u
    have hcl : clusterOff A (closeAt A ω) u = clusterOff A ω u := by
      simp only [clusterOff, Auxiliary49.closeAt_idem]
    unfold S
    rw [hcl, Auxiliary49.closeAt_idem]
  let μ := percolationMeasure L β
  have hχ : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hpt : ∀ᵐ ω ∂μ,
      (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        ((cluster ω 0).encard : ℝ≥0∞) * ∑' x : cluster ω 0, ∑' u : B.val,
          ENNReal.ofReal (interaction L (u.val - x.val)) *
            ∑' w : B.val, eventWeight m R ω u w) / ((cluster ω 0).encard : ℝ≥0∞) ≤
      ∑' A : Finset Site,
        {η : Config | cluster η 0 = (A : Set Site)}.indicator (fun η => Q A (closeAt A η)) ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
    let A := (hfin 0).toFinset
    have hA : cluster ω 0 = (A : Set Site) := (Set.Finite.coe_toFinset _).symm
    refine le_trans ?_ (le_tsum _ A)
    rw [Set.indicator_of_mem (show ω ∈ {η : Config | cluster η 0 = (A : Set Site)} from hA)]
    have hn0 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have hnT := ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr (hfin 0))
    rw [ENNReal.tsum_mul_left, mul_comm, ENNReal.mul_div_cancel_right hn0 hnT]
    have hterm (B : Set Site) (hB : B ∈ clustersOff A ω) :
        ∀ u ∈ B, ∀ w ∈ B, eventWeight m R ω u w ≤ eventWeight m R (closeAt A ω) u w := by
      obtain ⟨x, hx, rfl⟩ := hB
      have heq := Auxiliary49.cluster_closeAt_eq_of_root_cluster_eq ω A hA hx
      intro u hu w _
      have hcl := cluster_eq_of_mem (heq ▸ hu)
      have hdis : ∀ a ∈ cluster ω u, a ∉ A := by
        intro a ha
        rw [hcl] at ha
        exact Auxiliary49.cluster_disjoint_of_root_cluster_eq ω A hA hx ha
      unfold eventWeight
      split_ifs with h h'
      · rfl
      · exact (h' (stretch_closeAt A hdis h)).elim
      · exact zero_le
      · rfl
    rw [hA]
    let f (B : Set Site) := ∑' x : (A : Set Site), ∑' u : B,
      ENNReal.ofReal (interaction L (u.val - x.val)) * ∑' w : B, eventWeight m R ω u w
    change (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)}, f B.val) ≤ _
    have hset := Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA
    let e : (clustersOff A ω) ≃ {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)} :=
      Equiv.subtypeEquivRight fun B => Iff.of_eq (congrArg (B ∈ ·) hset)
    rw [← e.tsum_eq (fun B => f B.val)]
    change (∑' B : clustersOff A ω, f B.val) ≤ _
    have hQ : Q A (closeAt A ω) =
        ∑' B : clustersOff A ω, ∑' u : B.val,
          ENNReal.ofReal (attachWeight L A u) * ∑' w : B.val, eventWeight m R (closeAt A ω) u w := by
      rw [hQclose, Auxiliary49.tsum_clustersOff_vertices A ω
        (fun B u => ENNReal.ofReal (attachWeight L A u) *
          ∑' w : B, eventWeight m R (closeAt A ω) u w)]
      exact tsum_congr fun u => by
        change _ * (∑' w : clusterOff A ω u, eventWeight m R (closeAt A ω) u w) =
          _ * (∑' w : cluster (closeAt A ω) u, eventWeight m R (closeAt A ω) u w)
        rw [clusterOff_of_notMem u.property]
    rw [hQ]
    refine tsum_le_tsum fun B => ?_
    have heq := Auxiliary532.one_inner L (A : Set Site) B.val 1 (fun u w => eventWeight m R ω u w)
    simp only [one_mul] at heq
    change f B.val ≤ _
    unfold f
    rw [heq]
    refine tsum_le_tsum fun u => ?_
    have ha : Auxiliary532.mf L (A : Set Site) u = ENNReal.ofReal (attachWeight L A u) := by
      rw [Auxiliary532.mf, attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
      exact Finset.tsum_subtype A (fun a : Site => ENNReal.ofReal (interaction L (u.val - a)))
    rw [ha]
    have hevents : (∑' w : B.val, eventWeight m R ω u w) ≤
        ∑' w : B.val, eventWeight m R (closeAt A ω) u w :=
      tsum_le_tsum fun w => hterm B B.property u u.property w w.property
    exact mul_le_mul_right hevents _
  have hQA (A : Finset Site) :
      ∫⁻ ω, Q A (closeAt A ω) ∂μ ≤ (A.card : ℝ≥0∞) * (susceptibility L β * D) := by
    rw [show (fun ω => Q A (closeAt A ω)) = Q A from funext (hQclose A)]
    unfold Q
    rw [lintegral_tsum (f := fun (u : {u : Site // u ∉ A}) ω =>
      ENNReal.ofReal (attachWeight L A u) * S A u ω)
      (fun u => (measurable_const.mul (hmS A u)).aemeasurable)]
    simp_rw [lintegral_const_mul _ (hmS A _)]
    calc
      _ ≤ ∑' u : {u : Site // u ∉ A}, ENNReal.ofReal (attachWeight L A u) *
          (susceptibility L β * D) := tsum_le_tsum fun u =>
        mul_le_mul_right ((ENNReal.div_le_iff_le_mul
          (Or.inl (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β))))
          (Or.inl (susceptibility_lt_top hβ).ne)).mp (hrow A u) |>.trans_eq (mul_comm _ _)) _
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        gcongr
        simpa only [attachMoment, offMoment, volumeMoment, pow_zero, lintegral_one, measure_univ,
          mul_one] using Auxiliary49.attachMoment_le hL β A 0
  unfold one rootBracket
  refine (ENNReal.div_le_div_right (lintegral_mono_ae hpt) _).trans ?_
  have hm' (A : Finset Site) : Measurable
      ({η : Config | cluster η 0 = (A : Set Site)}.indicator (fun η => Q A (closeAt A η))) :=
    ((hm A).comp (measurable_closeAt A)).indicator (measurableSet_cluster_eq 0 _)
  rw [lintegral_tsum (fun A => (hm' A).aemeasurable)]
  have hind (A : Finset Site) :
      (∫⁻ ω, {η : Config | cluster η 0 = (A : Set Site)}.indicator
          (fun η => Q A (closeAt A η)) ω ∂μ) =
        (∫⁻ ω, Q A (closeAt A ω) ∂μ) * μ {ω | cluster ω 0 = (A : Set Site)} := by
    refine (lintegral_congr fun ω => ?_).trans
      (Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0
        (fun E hE => cluster_conditioning_indep L β A 0 hE) _ (hm A))
    by_cases h : ω ∈ {η : Config | cluster η 0 = (A : Set Site)}
    · simp only [Set.indicator_of_mem h, mul_one]
    · simp only [Set.indicator_of_notMem h, mul_zero]
  simp_rw [hind]
  have hsum := tsum_le_tsum (fun A => mul_le_mul_left (hQA A)
    (μ {ω | cluster ω 0 = (A : Set Site)}))
  refine (ENNReal.div_le_div_right hsum _).trans ?_
  have hχsum :
      (∑' A : Finset Site, μ {ω | cluster ω 0 = (A : Set Site)} * (A.card : ℝ≥0∞)) =
        susceptibility L β := by
    simpa only [μ, susceptibility, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
      (lintegral_comp_cluster_eq_tsum hβ (fun C => (C.encard : ℝ≥0∞))).symm
  have hden : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      ENNReal.ofReal (flowG L β) * susceptibility L β ^ 2 := by
    rw [ENNReal.ofReal_mul hG.le, ENNReal.ofReal_pow (zero_le_one.trans (one_le_chiReal (by simpa using hβ))), hχ]
  have hex :
      (∑' A : Finset Site, ((A.card : ℝ≥0∞) * (susceptibility L β * D)) *
          μ {ω | cluster ω 0 = (A : Set Site)}) = D * susceptibility L β ^ 2 := by
    calc
      _ = (∑' A : Finset Site, μ {ω | cluster ω 0 = (A : Set Site)} * (A.card : ℝ≥0∞)) *
          (susceptibility L β * D) := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun A => by ac_rfl
      _ = _ := by rw [hχsum]; ring
  rw [hex, hden,
    ENNReal.mul_div_mul_right _ _ (pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β))))
      (ENNReal.pow_ne_top (susceptibility_lt_top hβ).ne), div_eq_mul_inv, mul_comm]

private theorem two_sum_le (L : ℕ) (A F : Set (Fin 6 → ℤ)) (K : ℝ≥0∞) (f h : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hh : ∀ c ∈ F, ∀ d ∈ F, ∀ y ∈ F, f c d ≤ K * (h c y + h d y)) :
    (F.encard : ℝ≥0∞) * ∑' c : F, ∑' d : F, Auxiliary532.mf L A c * Auxiliary532.mf L A d * f c d ≤
      K * 2 * (mergeRate L A F * ∑' c : F, Auxiliary532.mf L A c * ∑' y : F, h c y) := by
  have hpt : ∀ c d : F, (F.encard : ℝ≥0∞) * f c d ≤
      K * (∑' y : F, h c y + ∑' y : F, h d y) := by
    intro c d
    rw [← ENNReal.tsum_set_const, ← tsum_add, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => hh c c.2 d d.2 y y.2
  calc (F.encard : ℝ≥0∞) * ∑' c : F, ∑' d : F, Auxiliary532.mf L A c * Auxiliary532.mf L A d * f c d
      = ∑' c : F, ∑' d : F, Auxiliary532.mf L A c * Auxiliary532.mf L A d * ((F.encard : ℝ≥0∞) * f c d) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun d => ?_
        ring
    _ ≤ ∑' c : F, ∑' d : F, Auxiliary532.mf L A c * Auxiliary532.mf L A d *
          (K * (∑' y : F, h c y + ∑' y : F, h d y)) :=
        tsum_le_tsum fun c => tsum_le_tsum fun d => mul_le_mul' le_rfl (hpt c d)
    _ = K * (∑' c : F, ∑' d : F, Auxiliary532.mf L A c * Auxiliary532.mf L A d * ∑' y : F, h c y +
          ∑' c : F, ∑' d : F, Auxiliary532.mf L A c * Auxiliary532.mf L A d * ∑' y : F, h d y) := by
        rw [← tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        rw [← tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun d => ?_
        ring
    _ = K * (mergeRate L A F * ∑' c : F, Auxiliary532.mf L A c * ∑' y : F, h c y +
          mergeRate L A F * ∑' c : F, Auxiliary532.mf L A c * ∑' y : F, h c y) := by
        have t1 : ∀ S : F → ℝ≥0∞, ∑' c : F, ∑' d : F, Auxiliary532.mf L A c * Auxiliary532.mf L A d * S c =
            (∑' b : F, Auxiliary532.mf L A b) * ∑' c : F, Auxiliary532.mf L A c * S c := by
          intro S
          have : ∀ c : F, ∑' d : F, Auxiliary532.mf L A c * Auxiliary532.mf L A d * S c =
              (Auxiliary532.mf L A c * S c) * ∑' d : F, Auxiliary532.mf L A d := fun c => by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun d => by ring
          rw [tsum_congr this, ENNReal.tsum_mul_right, mul_comm]
        rw [Auxiliary532.mergeRate_eq]
        congr 2
        · exact t1 _
        · rw [tsum_comm]
          rw [← t1 (fun d => ∑' y : F, h d y)]
          exact tsum_congr fun d => tsum_congr fun c => by ring
    _ = _ := by ring

theorem two_pointwise (L : ℕ) (r K : ℝ≥0∞) (hr0 : r ≠ 0) (hrT : r ≠ ⊤) (ω : Bond → Bool)
    (A : Set (Fin 6 → ℤ))
    (f g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ F ∈ clusters ω, ∀ c ∈ F, ∀ d ∈ F, ∀ y ∈ F,
      f ω A F c d ≤ K * (g ω A F c y + g ω A F d y)) :
    (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      ∑' (_ : A) (_ : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
          f ω A F.val (y 0).val (y 1).val) ≤
    K * 2 * (r * ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
          ∑' y : F.val, (mergeRate L A F.val / r) * g ω A F.val c y) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun F => ?_
  rw [Auxiliary532.two_inner L A F.val (f ω A F.val), Auxiliary532.one_inner]
  have hY : r * (mergeRate L A F.val / r) = mergeRate L A F.val := ENNReal.mul_div_cancel hr0 hrT
  calc (A.encard : ℝ≥0∞) * ((F.val.encard : ℝ≥0∞) *
        ∑' c : F.val, ∑' d : F.val, Auxiliary532.mf L A c * Auxiliary532.mf L A d * f ω A F.val c d)
      ≤ (A.encard : ℝ≥0∞) * (K * 2 * (mergeRate L A F.val *
          ∑' c : F.val, Auxiliary532.mf L A c * ∑' y : F.val, g ω A F.val c y)) :=
        mul_le_mul' le_rfl (two_sum_le L A F.val K (f ω A F.val) (g ω A F.val)
          (fun c hc d hd y hy => hg F.val F.2.1 c hc d hd y hy))
    _ = (A.encard : ℝ≥0∞) * (K * 2 * ((r * (mergeRate L A F.val / r)) *
          ∑' c : F.val, Auxiliary532.mf L A c * ∑' y : F.val, g ω A F.val c y)) := by rw [hY]
    _ = _ := by ring

theorem floor_scale {n ℓ γ Ca : ℝ} (hn : 0 < n) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hγ : γ ≤ 1) (hCa : 0 < Ca) (hsmall : ℓ ≤ (16 * Ca)⁻¹)
    (hscale : n⁻¹ ≤ Ca * ℓ ^ 2) :
    let m := ⌊n * ℓ ^ (γ / 8)⌋₊
    8 ≤ m ∧ n * ℓ ^ (γ / 8) / 2 ≤ (m : ℝ) := by
  intro m
  have hx : ℓ ≤ ℓ ^ (γ / 8) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hℓ hℓ₁ (show γ / 8 ≤ 1 by linarith))
  have hCaℓ : 16 * Ca * ℓ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 16 * Ca)).mp (by simpa only [one_div] using hsmall)
  have hh : 16 / n ≤ ℓ ^ (γ / 8) := calc
    _ ≤ 16 * (Ca * ℓ ^ 2) := by rw [div_eq_mul_inv]; gcongr
    _ = (16 * Ca * ℓ) * ℓ := by ring
    _ ≤ ℓ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCaℓ hℓ.le
    _ ≤ _ := hx
  have hh' : (16 : ℝ) ≤ n * ℓ ^ (γ / 8) := by simpa [mul_comm] using (div_le_iff₀ hn).mp hh
  have hfloor := Nat.lt_floor_add_one (n * ℓ ^ (γ / 8))
  have hm : (8 : ℝ) ≤ m := by change (8 : ℝ) ≤ (⌊n * ℓ ^ (γ / 8)⌋₊ : ℝ); linarith
  exact ⟨by exact_mod_cast hm, by change _ ≤ (⌊n * ℓ ^ (γ / 8)⌋₊ : ℝ); linarith⟩

theorem taper_exponent {G χ a ζ M ℓ γ : ℝ} {m : ℕ}
    (hG : 0 < G) (hχ : 0 < χ) (ha : 0 < a) (hζ : 0 < ζ)
    (hℓ : 0 < ℓ) (hM : 0 < M) (hB : Real.sqrt ζ / (G * χ) ≤ M)
    (hm : (G * χ / a) * ℓ ^ (γ / 8) / 2 ≤ (m : ℝ)) :
    (M⁻¹ / 2) * ℓ ^ (-3 * γ / 8) ≤ a * m / Real.sqrt (ℓ ^ γ * ζ) := by
  have hpow : ℓ ^ (γ / 8) / Real.sqrt (ℓ ^ γ) = ℓ ^ (-3 * γ / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ.le, ← Real.rpow_sub hℓ]
    congr 1
    ring
  have hratio : M⁻¹ ≤ G * χ / Real.sqrt ζ := by
    rw [← one_div, div_le_div_iff₀ hM (Real.sqrt_pos.mpr hζ), one_mul]
    exact (div_le_iff₀ (mul_pos hG hχ)).mp hB |>.trans_eq (mul_comm _ _)
  rw [Real.sqrt_mul (Real.rpow_nonneg hℓ.le _)]
  calc
    _ ≤ (G * χ / Real.sqrt ζ / 2) * ℓ ^ (-3 * γ / 8) := by gcongr
    _ = (a * ((G * χ / a) * ℓ ^ (γ / 8) / 2)) /
        (Real.sqrt (ℓ ^ γ) * Real.sqrt ζ) := by
      rw [← hpow]
      field_simp
    _ ≤ _ := by gcongr

theorem row_prefactor {a G χ c ℓ γ : ℝ} {m : ℕ} (ha : 0 < a) (hG : 0 < G)
    (hχ : 0 < χ) (hc : 0 < c) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hγ : γ ≤ 1)
    (hGℓ : c * ℓ ≤ G) (hm : 8 ≤ m)
    (hfloor : (G * χ / a) * ℓ ^ (γ / 8) / 2 ≤ (m : ℝ)) :
    χ / (a * (m : ℝ)) ≤ 2 * c⁻¹ * ℓ⁻¹ ^ 2 := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hℓpow : ℓ ≤ ℓ ^ (γ / 8) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hℓ hℓ₁
      (show γ / 8 ≤ 1 by linarith)
  have hscale : c * ℓ ^ 2 * χ / 2 ≤ a * (m : ℝ) := calc
    _ = (c * ℓ) * χ * ℓ / 2 := by ring
    _ ≤ G * χ * ℓ ^ (γ / 8) / 2 := by gcongr
    _ = a * ((G * χ / a) * ℓ ^ (γ / 8) / 2) := by field_simp
    _ ≤ _ := by gcongr
  calc
    _ ≤ χ / (c * ℓ ^ 2 * χ / 2) := div_le_div_of_nonneg_left hχ.le (by positivity) hscale
    _ = _ := by field_simp

end Z6.Auxiliary374
end
