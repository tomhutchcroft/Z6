module

public import Z6.Defs.Sec7
public import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Locality of the deficit path kernel

The first configuration supplies the path. The second supplies the first exterior cluster and the
same-configuration term. The third supplies the independent second exterior cluster.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary843

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Auxiliary839 (Site Config cut cut_le cluster_cut near cube edges mem_edges moved)

abbrev Layers := Fin 3 → Config
abbrev Index := Fin 3 × Bond
abbrev upper (L : ℕ) (c : ℝ≥0) : Measure Layers :=
  Measure.infinitePi fun _ => percolationMeasure L c

def masked (ω : Layers) (a : Set Index) (j : Fin 3) : Config :=
  Auxiliary839.thin (ω j) (Prod.mk j ⁻¹' a)

theorem masked_le (ω : Layers) (a : Set Index) (j : Fin 3) :
    masked ω a j ≤ ω j := Auxiliary839.thin_le _ _

theorem mask_congr {a a' : Set Index} {Q : Finset Site} (ω : Layers)
    (h : ∀ j e, e ∈ edges Q → ((j,e) ∈ a ↔ (j,e) ∈ a')) (j : Fin 3) :
    cut Q (masked ω a j) = cut Q (masked ω a' j) := by
  funext e
  by_cases he : e ∈ edges Q
  · have hQ : ∀ x ∈ e.1, x ∈ (Q : Set Site) := mem_edges.mp he
    unfold cut
    rw [ite_eq_left hQ, ite_eq_left hQ]
    apply Bool.eq_iff_iff.mpr
    rw [← mem_openSetEquiv (masked ω a j) e, ← mem_openSetEquiv (masked ω a' j) e]
    simp only [masked, Auxiliary839.thin, MeasurableEquiv.apply_symm_apply,
      Set.mem_inter_iff, Set.mem_preimage, h j e he]
  · have hQ : ¬ (∀ x ∈ e.1, x ∈ (Q : Set Site)) := fun hx => he (mem_edges.mpr hx)
    unfold cut
    rw [ite_eq_right hQ, ite_eq_right hQ]

theorem cube_mem {R : ℕ} {x : Site} :
    x ∈ cube R ↔ ∀ j, |x j| ≤ (R : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h j => abs_le.mpr ⟨h.1 j, h.2 j⟩,
    fun h => ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩⟩

theorem cube_mono {r s : ℕ} (h : r ≤ s) : cube r ⊆ cube s :=
  fun _ hx => cube_mem.mpr fun j => (cube_mem.mp hx j).trans (Int.ofNat_le.mpr h)

theorem cube_count (R : ℕ) : (cube R).card = (2 * R + 1)^6 := by
  change (Finset.Icc (fun _ : Fin 6 => -(R : ℤ)) (fun _ => (R : ℤ))).card = _
  rw [Pi.card_Icc]
  simp only [Int.card_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem near_cube {V : Set Site} {r L : ℕ} (hV : V ⊆ cube r) :
    near L V ⊆ cube (r + L) := by
  rintro y ⟨x, hx, hy⟩
  apply cube_mem.mpr
  intro j
  have hh := abs_add_le ((y-x) j) (x j)
  have hxj := cube_mem.mp (hV hx) j
  simpa only [Pi.sub_apply, sub_add_cancel, Nat.cast_add] using
    (show |(y-x) j + x j| ≤ (r : ℤ) + L by
      exact hh.trans (by linarith [hy j]))

def window (L n r : ℕ) : Finset Site := cube ((n + 3) * (r + L + 1))

def good (L n r : ℕ) (ω : Layers) : Prop :=
  ∀ a ∈ window L n r, ∀ j, cluster (ω j) a ⊆ moved a (cube r)

theorem good_measurable (L n r : ℕ) : MeasurableSet {ω | good L n r ω} := by
  apply measurableSet_setOfPred.mpr
  unfold good
  refine Measurable.forall fun a => Measurable.imp measurable_const
    (Measurable.forall fun j => Measurable.forall fun b => Measurable.imp ?_ measurable_const)
  exact ((Bridge.measurable_cluster a).comp (measurable_pi_apply j)).mem

theorem good_cluster {L n r s : ℕ} {ω : Layers} (hg : good L n r ω)
    (hs : s ≤ (n + 3) * (r + L + 1)) {a : Site} (ha : a ∈ cube s)
    {η : Config} {j : Fin 3} (hη : η ≤ ω j) :
    cluster η a ⊆ cube (s + r) := by
  intro b hb
  have hc := hg a (cube_mono hs ha) j (cluster_mono hη a hb)
  change b ∈ (fun t : Site => t + a) '' (cube r : Set Site) at hc
  obtain ⟨t, ht, rfl⟩ := hc
  apply cube_mem.mpr
  intro i
  push_cast
  exact (abs_add_le (t i) (a i)).trans (by linarith [cube_mem.mp ht i, cube_mem.mp ha i])

theorem cluster_cut_cut {D : Set Site} {Q : Finset Site} {ω : Config} {a : Site}
    (h : cluster (cut D ω) a ⊆ Q) :
    cluster (cut (D ∩ Q) ω) a = cluster (cut D ω) a := by
  rw [← cluster_cut Q (cut D ω) a h]
  congr 1
  funext e
  unfold cut
  have he : (∀ x ∈ e.1, x ∈ D ∩ (Q : Set Site)) ↔
      (∀ x ∈ e.1, x ∈ D) ∧ (∀ x ∈ e.1, x ∈ (Q : Set Site)) := by
    simp only [Set.mem_inter_iff, forall_and]
  by_cases hD : ∀ x ∈ e.1, x ∈ D
  · by_cases hQ : ∀ x ∈ e.1, x ∈ (Q : Set Site)
    · rw [ite_eq_left hD, ite_eq_left hQ, ite_eq_left (he.mpr ⟨hD, hQ⟩)]
    · rw [ite_eq_right hQ, ite_eq_right fun h => hQ (he.mp h).2]
  · rw [ite_eq_right hD, ite_eq_right fun h => hD (he.mp h).1]
    split <;> rfl

theorem attach_mem_near {L : ℕ} {A : Finset Site} {x : Site}
    (h : attachWeight L A x ≠ 0) : x ∈ near L (A : Set Site) := by
  by_contra hfar
  apply h
  unfold attachWeight
  apply Finset.sum_eq_zero
  intro a ha
  rw [interaction_eq_ite, ite_eq_right]
  intro hi
  exact hfar ⟨a, ha, hi.2⟩

theorem rate_contact {L : ℕ} {A B : Set Site}
    (h : mergeRate L A B ≠ 0) : ∃ b ∈ B, b ∈ near L A := by
  by_contra hfar
  apply h
  unfold mergeRate
  refine tsum_eq_zero_iff.2 fun a => tsum_eq_zero_iff.2 fun b => ?_
  rw [interaction_eq_ite, ite_eq_right, ENNReal.ofReal_zero]
  intro hi
  exact hfar ⟨b, b.2, a, a.2, hi.2⟩

theorem cut_cut_comm (D Q : Set Site) (ω : Config) :
    cut D (cut Q ω) = cut (D ∩ Q) ω := by
  funext e
  have he : (∀ x ∈ e.1, x ∈ D ∩ Q) ↔
      (∀ x ∈ e.1, x ∈ D) ∧ (∀ x ∈ e.1, x ∈ Q) := by
    simp only [Set.mem_inter_iff, forall_and]
  unfold cut
  by_cases hD : ∀ x ∈ e.1, x ∈ D
  · by_cases hQ : ∀ x ∈ e.1, x ∈ Q
    · rw [ite_eq_left hD, ite_eq_left hQ, ite_eq_left (he.mpr ⟨hD, hQ⟩)]
    · rw [ite_eq_left hD, ite_eq_right hQ, ite_eq_right fun h => hQ (he.mp h).2]
  · rw [ite_eq_right hD, ite_eq_right fun h => hD (he.mp h).1]

theorem cutCluster_subset {D : Set Site} {ω : Config} {x : Site} (hx : x ∈ D) :
    cluster (cut D ω) x ⊆ D := by
  intro y hy
  change Relation.ReflTransGen _ x y at hy
  cases hy with
  | refl => exact hx
  | @tail a _ _ h =>
    obtain ⟨_, ho⟩ := h
    simp only [cut] at ho
    split at ho
    next h => exact h y (Sym2.mem_mk_right ..)
    next => contradiction

abbrev Path (n : ℕ) := Fin n → Finset Site

def valid {n : ℕ} [NeZero n] (D : Set Site) (ω : Config) (x : Site) (A : Path n) :=
  (fun j => (A j : Set Site)) ∈ cycleTuples n (cut D ω) (cluster (cut D ω) x) ∧
    ∀ j, (A j : Set Site) ⊆ D

theorem good_path {L n r : ℕ} [NeZero n] {σ : Layers} (hσ : good L n r σ)
    {D : Set Site} {ω : Config} (hω : ω ≤ σ 0) {A : Path n} (hA : valid D ω 0 A)
    (hw : pathWeight L A ≠ 0) (j : Fin n) :
    (A j : Set Site) ⊆ cube ((j.val + 1) * (r + L + 1)) := by
  have h0 : (A 0 : Set Site) = cluster (cut D ω) 0 := hA.1.2.2
  have step (i : ℕ) (hi : i < n) :
      (A ⟨i, hi⟩ : Set Site) ⊆ cube ((i + 1) * (r + L + 1)) := by
    induction i with
    | zero =>
      rw [show (⟨0, hi⟩ : Fin n) = 0 from Fin.ext (by simp)]
      rw [h0]
      have ht : (0 : Site) ∈ cube 0 := cube_mem.mpr (fun i => by change |(0 : ℤ)| ≤ 0; simp)
      apply (good_cluster hσ (s := 0) (Nat.zero_le _) ht ((cut_le _ _).trans hω)).trans
      apply cube_mono
      omega
    | succ d ih =>
      let j : Fin n := ⟨d, by omega⟩
      have hj : j ≠ Fin.rev 0 := by
        intro h
        have hh := congrArg Fin.val h
        simp only [j, Fin.val_rev, Fin.val_zero] at hh
        omega
      have hr : finRotate n j = ⟨d+1, hi⟩ := by
        rw [finRotate_apply]
        apply Fin.ext
        simpa only [Fin.val_add, Fin.val_one', j, Nat.add_mod_mod] using Nat.mod_eq_of_lt hi
      have hn : mergeRate L (A j) (A ⟨d+1, hi⟩) ≠ 0 := by
        rw [← hr]
        intro hz
        apply hw
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hz
      obtain ⟨b, hb, hnear⟩ := rate_contact hn
      have hb' := near_cube (ih j.isLt) hnear
      obtain ⟨z, hz⟩ := hA.1.1 ⟨d+1, hi⟩
      change cluster (cut D ω) z = (A ⟨d+1, hi⟩ : Set Site) at hz
      rw [← hz] at hb ⊢
      rw [← cluster_eq_of_mem hb]
      have hgeom : (d + 1) * (r + L + 1) + L ≤ (n + 3) * (r + L + 1) := by
        calc
          _ ≤ (d + 2) * (r + L + 1) := by rw [Nat.add_mul (d+1) 1, Nat.one_mul]; omega
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      refine (good_cluster hσ hgeom hb' ((cut_le _ _).trans hω)).trans (cube_mono ?_)
      rw [Nat.add_mul (d+1) 1, Nat.one_mul]
      omega
  exact step j.val j.isLt

theorem agree_at_cluster {Q : Finset Site} {D D' : Set Site} {ω ω' : Config} {x : Site}
    (hD : D ∩ Q = D' ∩ Q) (hω : cut Q ω = cut Q ω')
    (hQ : cluster (cut D ω) x ⊆ Q) (hQ' : cluster (cut D' ω') x ⊆ Q) :
    cluster (cut D ω) x = cluster (cut D' ω') x := by
  rw [← cluster_cut_cut hQ, ← cluster_cut_cut hQ',
    ← cut_cut_comm, hω, cut_cut_comm, hD]

theorem good_path_small {L n r : ℕ} [NeZero n] {σ : Layers} (hσ : good L n r σ)
    {D : Set Site} {ω : Config} (hω : ω ≤ σ 0) {A : Path n} (hA : valid D ω 0 A)
    (hw : pathWeight L A ≠ 0) (j : Fin n) :
    (A j : Set Site) ⊆ cube (n * (r + L + 1)) :=
  (good_path hσ hω hA hw j).trans (cube_mono (Nat.mul_le_mul_right _ (by omega)))

theorem good_root {L n r : ℕ} {σ : Layers} (hσ : good L n r σ)
    {D : Set Site} {ω : Config} (hω : ω ≤ σ 0) :
    cluster (cut D ω) 0 ⊆ window L n r := by
  have ht : (0 : Site) ∈ cube 0 := cube_mem.mpr (fun i => by change |(0 : ℤ)| ≤ 0; simp)
  refine (good_cluster hσ (s := 0) (Nat.zero_le _) ht ((cut_le _ _).trans hω)).trans (cube_mono ?_)
  rw [Nat.zero_add]
  exact (show r ≤ r + L + 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < n+3))

theorem good_exterior {L n r : ℕ} {σ : Layers} (hσ : good L n r σ)
    {V : Set Site} (hV : V ⊆ cube (n * (r + L + 1))) {D : Set Site} {ω : Config}
    {j : Fin 3} (hω : ω ≤ σ j) {a : Site} (ha : a ∈ near L V) :
    cluster (cut D ω) a ⊆ window L n r := by
  have hs : n * (r + L + 1) + L + r ≤ (n + 3) * (r + L + 1) := by
    rw [Nat.add_mul]
    omega
  refine (good_cluster hσ (le_trans (Nat.le_add_right _ _) hs)
    (near_cube hV ha) ((cut_le _ _).trans hω)).trans (cube_mono hs)

theorem near_inside_window {L n r : ℕ} {V : Set Site}
    (hV : V ⊆ cube (n * (r + L + 1))) : near L V ⊆ window L n r := by
  refine (near_cube hV).trans (cube_mono ?_)
  rw [Nat.add_mul]
  omega

theorem valid_congr {L n r : ℕ} [NeZero n] {σ : Layers} (hσ : good L n r σ)
    {D D' : Set Site} {ω ω' : Config}
    (hD : D ∩ (window L n r : Set Site) = D' ∩ (window L n r : Set Site))
    (hω : ω ≤ σ 0) (hω' : ω' ≤ σ 0)
    (he : cut (window L n r) ω = cut (window L n r) ω')
    {A : Path n} (hw : pathWeight L A ≠ 0) :
    valid D ω 0 A ↔ valid D' ω' 0 A := by
  have aux (S T : Set Site) (η θ : Config)
      (hS : S ∩ (window L n r : Set Site) = T ∩ (window L n r : Set Site))
      (hη : η ≤ σ 0) (hθ : θ ≤ σ 0)
      (hb : cut (window L n r) η = cut (window L n r) θ) :
      valid S η 0 A → valid T θ 0 A := by
    intro hA
    have hs (j : Fin n) : (A j : Set Site) ⊆ window L n r :=
      (good_path_small hσ hη hA hw j).trans
        (cube_mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    refine ⟨⟨fun j => ?_, hA.1.2.1, hA.1.2.2.trans
      (agree_at_cluster hS hb (good_root hσ hη) (good_root hσ hθ))⟩, fun j a ha => ?_⟩
    · obtain ⟨x, hx⟩ := hA.1.1 j
      change cluster (cut S η) x = (A j : Set Site) at hx
      have hx' : x ∈ (A j : Set Site) := hx ▸ mem_cluster_self _ _
      refine ⟨x, ?_⟩
      have hsmall := good_path_small hσ hη hA hw j hx'
      have hcluster := good_cluster hσ (Nat.mul_le_mul_right _ (Nat.le_add_right n 3))
        hsmall ((cut_le T θ).trans hθ)
      refine (agree_at_cluster hS hb ?_ (hcluster.trans (cube_mono ?_))).symm.trans hx
      · rw [hx]
        exact hs j
      · rw [Nat.add_mul]
        omega
    · have hp : a ∈ S ∩ (window L n r : Set Site) := ⟨hA.2 j ha, hs j ha⟩
      rw [hS] at hp
      exact hp.1
  exact ⟨aux D D' ω ω' hD hω hω' he, aux D' D ω' ω hD.symm hω' hω he.symm⟩

abbrev Mark (n : ℕ) (E : Type*) := Path n → Set Site → Set Site → E

def exterior {n : ℕ} [NeZero n] (L : ℕ) (m : Mark n E) (D : Set Site)
    (ω : Layers) (A : Path n) (u v : Site) : E :=
  let T := D \ (pathUnion A : Set Site)
  if u ∈ T ∧ v ∈ T then
    let U := cluster (cut T (ω 1)) u
    let V := cluster (cut T (ω 2)) v
    let W := cluster (cut T (ω 1)) v
    (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v) •
      (m A U V - (if v ∈ U then 0 else m A U W))
  else 0

def pathTerm {n : ℕ} [NeZero n] (L : ℕ) (m : Mark n E) (D : Set Site)
    (ω : Layers) (x : Site) (A : Path n) : E :=
  if valid D (ω 0) x A then
    (pathWeight L A).toReal • ∑' u, ∑' v, exterior L m D ω A u v
  else 0

def sample {n : ℕ} [NeZero n] (L : ℕ) (m : Mark n E) (D : Set Site)
    (ω : Layers) (x : Site) : E :=
  if x ∈ D then
    (((cluster (cut D (ω 0)) x).encard : ℝ≥0∞).toReal)⁻¹ •
      ∑' A, pathTerm L m D ω x A
  else 0

theorem exterior_congr {L n r : ℕ} [NeZero n] {σ : Layers} (hσ : good L n r σ)
    (m : Mark n E) {D D' : Set Site} {ω ω' : Layers}
    (hD : D ∩ (window L n r : Set Site) = D' ∩ (window L n r : Set Site))
    (hω : ∀ j, ω j ≤ σ j) (hω' : ∀ j, ω' j ≤ σ j)
    (hcut : ∀ j, cut (window L n r) (ω j) = cut (window L n r) (ω' j))
    {A : Path n} (hA : ∀ j, (A j : Set Site) ⊆ cube (n * (r + L + 1))) (u v : Site) :
    exterior L m D ω A u v = exterior L m D' ω' A u v := by
  by_cases hu : attachWeight L (A 0) u = 0
  · simp [exterior, hu]
  by_cases hv : attachWeight L (A (Fin.rev 0)) v = 0
  · simp [exterior, hv]
  have hnearU := attach_mem_near hu
  have hnearV := attach_mem_near hv
  have huQ := near_inside_window (hA 0) hnearU
  have hvQ := near_inside_window (hA (Fin.rev 0)) hnearV
  let T := D \ (pathUnion A : Set Site)
  let T' := D' \ (pathUnion A : Set Site)
  have hT : T ∩ (window L n r : Set Site) = T' ∩ (window L n r : Set Site) := by
    change (D \ _) ∩ _ = (D' \ _) ∩ _
    ext a
    have ha := Set.ext_iff.mp hD a
    simp only [Set.mem_inter_iff, Set.mem_sdiff] at ha ⊢
    tauto
  have hmem (a : Site) (ha : a ∈ window L n r) : a ∈ T ↔ a ∈ T' := by
    simpa only [Set.mem_inter_iff, Finset.mem_coe, ha, and_true] using Set.ext_iff.mp hT a
  have hcluster (a : Site) (i : Fin n) (ha : a ∈ near L (A i)) (j : Fin 3) :
      cluster (cut T (ω j)) a = cluster (cut T' (ω' j)) a :=
    agree_at_cluster hT (hcut j) (good_exterior hσ (hA i) (hω j) ha)
      (good_exterior hσ (hA i) (hω' j) ha)
  have hh := and_congr (hmem u huQ) (hmem v hvQ)
  by_cases hx : u ∈ T ∧ v ∈ T
  · have hx' := hh.mp hx
    dsimp only [exterior]
    rw [ite_eq_left hx, ite_eq_left hx', hcluster u 0 hnearU 1,
      hcluster v (Fin.rev 0) hnearV 2, hcluster v (Fin.rev 0) hnearV 1]
  · have hx' := fun h => hx (hh.mpr h)
    dsimp only [exterior]
    rw [ite_eq_right hx, ite_eq_right hx']

theorem sample_congr {L n r : ℕ} [NeZero n] {σ : Layers} (hσ : good L n r σ)
    (m : Mark n E) {D D' : Set Site} {ω ω' : Layers}
    (hD : D ∩ (window L n r : Set Site) = D' ∩ (window L n r : Set Site))
    (hω : ∀ j, ω j ≤ σ j) (hω' : ∀ j, ω' j ≤ σ j)
    (hcut : ∀ j, cut (window L n r) (ω j) = cut (window L n r) (ω' j)) :
    sample L m D ω 0 = sample L m D' ω' 0 := by
  have h0 : (0 : Site) ∈ window L n r := cube_mem.mpr (fun _ => by change |(0 : ℤ)| ≤ _; positivity)
  have hs : (0 : Site) ∈ D ↔ (0 : Site) ∈ D' := by
    simpa only [Set.mem_inter_iff, Finset.mem_coe, h0, and_true] using Set.ext_iff.mp hD 0
  have hcl := agree_at_cluster hD (hcut 0) (good_root hσ (hω 0)) (good_root hσ (hω' 0))
  by_cases hx : (0 : Site) ∈ D
  · rw [sample, sample, ite_eq_left hx, ite_eq_left (hs.mp hx), hcl]
    congr 1
    apply tsum_congr
    intro A
    by_cases hw : pathWeight L A = 0
    · simp [pathTerm, hw]
    by_cases hv : valid D (ω 0) 0 A
    · have hv' := (valid_congr hσ hD (hω 0) (hω' 0) (hcut 0) hw).mp hv
      rw [pathTerm, pathTerm, ite_eq_left hv, ite_eq_left hv']
      congr 1
      exact tsum_congr fun u => tsum_congr fun v =>
        exterior_congr hσ m hD hω hω' hcut (good_path_small hσ (hω 0) hv hw) u v
    · have hv' := fun h => hv ((valid_congr hσ hD (hω 0) (hω' 0) (hcut 0) hw).mpr h)
      rw [pathTerm, pathTerm, ite_eq_right hv, ite_eq_right hv']
  · rw [sample, sample, ite_eq_right hx, ite_eq_right fun h => hx (hs.mpr h)]

theorem attach_nonneg (L : ℕ) (A : Finset Site) (a : Site) : 0 ≤ attachWeight L A a :=
  Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg _ _

theorem attach_le_card {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) (a : Site) :
    attachWeight L A a ≤ A.card := by
  have hh := le_tsum (fun x => ENNReal.ofReal (attachWeight L A x)) a
  rw [Auxiliary243.weight_sum hL A] at hh
  simpa [ENNReal.toReal_ofReal (attach_nonneg L A a)] using
    ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hh

theorem inv_clusterSize_le {ω : Config} {x : Site} (hfin : (cluster ω x).Finite) :
    (((cluster ω x).encard : ℝ≥0∞).toReal)⁻¹ ≤ 1 := by
  have h := Set.one_le_encard_iff_nonempty.mpr ⟨x, mem_cluster_self ω x⟩
  rw [hfin.encard_eq_coe_toFinset_card] at h
  have hc : (1 : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast h
  rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  exact inv_le_one_of_one_le₀ hc

theorem pathWeight_le {L n : ℕ} [NeZero n] (hL : 1 ≤ L)
    (A : Path n) (Q : Finset Site) (hQ : 1 ≤ Q.card) (hA : ∀ j, A j ⊆ Q) :
    (pathWeight L A).toReal ≤ (Q.card : ℝ)^n := by
  have hcard (j : Fin n) : (A j).card ≤ Q.card := Finset.card_le_card (hA j)
  have hrate (j : Fin n) :
      mergeRate L (A j) (A (finRotate n j)) ≤ (Q.card : ℝ≥0∞) :=
    (Auxiliary243.mergeRate_le_card hL _ _).trans (by exact_mod_cast hcard j)
  have hprod : pathWeight L A ≤ (Q.card : ℝ≥0∞)^n := by
    unfold pathWeight
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase (Fin.rev (0 : Fin n)), (Q.card : ℝ≥0∞) :=
        Finset.prod_le_prod fun j _ => hrate j
      _ ≤ ∏ _j : Fin n, (Q.card : ℝ≥0∞) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset _ _) fun _ _ _ => by exact_mod_cast hQ
      _ = _ := by simp
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (by finiteness) hprod

def candidates (Q : Finset Site) (ω : Config) (n : ℕ) : Finset (Path n) :=
  Fintype.piFinset fun _ : Fin n => Q.image (fun x => (Auxiliary45.finiteCluster x ω).getD ∅)

theorem candidate_card (Q : Finset Site) (ω : Config) (n : ℕ) :
    (candidates Q ω n).card ≤ Q.card ^ n := by
  simp only [candidates, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_image_le) _

theorem candidate_mem {L n r : ℕ} [NeZero n] {σ : Layers} (hσ : good L n r σ)
    {D : Set Site} {ω : Config} (hω : ω ≤ σ 0) {A : Path n} (hA : valid D ω 0 A)
    (hw : pathWeight L A ≠ 0) : A ∈ candidates (window L n r) (cut D ω) n := by
  apply Fintype.mem_piFinset.mpr
  intro j
  obtain ⟨a, ha⟩ := hA.1.1 j
  change cluster (cut D ω) a = (A j : Set Site) at ha
  have hx : a ∈ (A j : Set Site) := ha ▸ mem_cluster_self _ _
  have hQ : a ∈ window L n r := (good_path_small hσ hω hA hw j hx)
    |> cube_mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  exact Finset.mem_image.mpr ⟨a, hQ, by
    have hfin : (cluster (cut D ω) a).Finite := ha ▸ (A j).finite_toSet
    simp only [Auxiliary45.finiteCluster, dite_eq_left hfin, Option.getD_some]
    exact Finset.coe_injective (hfin.coe_toFinset.trans ha)⟩

omit [NormedSpace ℝ E] in
theorem norm_tsum_le_card {α : Type*} (S : Finset α) {f : α → E} (a : ℝ)
    (hz : ∀ i ∉ S, f i = 0) (hb : ∀ i ∈ S, ‖f i‖ ≤ a) :
    ‖∑' i, f i‖ ≤ S.card * a := by
  rw [tsum_eq_sum hz]
  calc
    _ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, a := Finset.sum_le_sum hb
    _ = _ := by simp

theorem exterior_bound {L n r : ℕ} [NeZero n] {σ : Layers} (hσ : good L n r σ)
    (hL : 1 ≤ L) (m : Mark n E) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ A : Path n, (∀ j, A j ⊆ window L n r) →
      ∀ U V : Set Site, U ⊆ window L n r → V ⊆ window L n r → ‖m A U V‖ ≤ B)
    {D : Set Site} {ω : Layers} (hω : ∀ j, ω j ≤ σ j) {A : Path n}
    (hA : ∀ j, (A j : Set Site) ⊆ cube (n * (r + L + 1))) (u v : Site) :
    ‖exterior L m D ω A u v‖ ≤ ((window L n r).card : ℝ)^2 * (2 * B) := by
  let Q := window L n r
  unfold exterior
  dsimp only
  split
  swap
  · simp only [norm_zero]; positivity
  by_cases hu : attachWeight L (A 0) u = 0
  · simp only [hu, zero_mul, zero_smul, norm_zero]; positivity
  by_cases hv : attachWeight L (A (Fin.rev 0)) v = 0
  · simp only [hv, mul_zero, zero_smul, norm_zero]; positivity
  have hAQ (j) : A j ⊆ Q :=
    (hA j).trans (cube_mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have huQ := good_exterior hσ (hA 0) (D := D \ (pathUnion A : Set Site)) (hω 1) (attach_mem_near hu)
  have hvQ (j : Fin 3) := good_exterior hσ (hA (Fin.rev 0)) (D := D \ (pathUnion A : Set Site)) (hω j) (attach_mem_near hv)
  have huB : attachWeight L (A 0) u ≤ (Q.card : ℝ) :=
    (attach_le_card hL (A 0) u).trans (by exact_mod_cast Finset.card_le_card (hAQ 0))
  have hvB : attachWeight L (A (Fin.rev 0)) v ≤ (Q.card : ℝ) :=
    (attach_le_card hL (A (Fin.rev 0)) v).trans
      (by exact_mod_cast Finset.card_le_card (hAQ (Fin.rev 0)))
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (attach_nonneg ..) (attach_nonneg ..)), pow_two]
  apply mul_le_mul (mul_le_mul huB hvB (attach_nonneg ..) (Nat.cast_nonneg _)) _ (norm_nonneg _) (by positivity)
  rw [two_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add (hm A hAQ _ _ huQ (hvQ 2)) ?_
  split
  · exact norm_zero.trans_le hB
  · exact hm A hAQ _ _ huQ (hvQ 1)

theorem sample_bound {L n r : ℕ} [NeZero n] {σ : Layers} (hσ : good L n r σ)
    (hL : 1 ≤ L) (m : Mark n E) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ A : Path n, (∀ j, A j ⊆ window L n r) →
      ∀ U V : Set Site, U ⊆ window L n r → V ⊆ window L n r → ‖m A U V‖ ≤ B)
    (D : Set Site) (ω : Layers) (hω : ∀ j, ω j ≤ σ j) :
    ‖sample L m D ω 0‖ ≤ ((window L n r).card : ℝ)^(2*n+4) * (2 * B) := by
  let Q := window L n r
  let C : ℝ := Q.card
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hQ : 1 ≤ Q.card := Finset.card_pos.mpr ⟨0,
    cube_mem.mpr (fun _ => by change |(0 : ℤ)| ≤ _; positivity)⟩
  unfold sample
  split
  swap
  · simp only [norm_zero]; positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  have hr : (((cluster (cut D (ω 0)) 0).encard : ℝ≥0∞).toReal)⁻¹ ≤ 1 :=
    inv_clusterSize_le (Q.finite_toSet.subset (good_root hσ (hω 0)))
  refine (mul_le_of_le_one_left (norm_nonneg _) hr).trans ?_
  have hterm (A : Path n) : ‖pathTerm L m D ω 0 A‖ ≤ C^n * (C^4 * (2*B)) := by
    by_cases ha : valid D (ω 0) 0 A
    swap
    · rw [pathTerm, ite_eq_right ha, norm_zero]; positivity
    by_cases hw : pathWeight L A = 0
    · simp only [pathTerm, ite_eq_left ha, hw, ENNReal.toReal_zero, zero_smul, norm_zero]
      positivity
    let hA := good_path_small hσ (hω 0) ha hw
    have hAQ (j) : A j ⊆ Q :=
      (hA j).trans (cube_mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    have hzero (u v : Site) (h : u ∉ Q ∨ v ∉ Q) : exterior L m D ω A u v = 0 := by
      rcases h with hu | hv
      · have hh : attachWeight L (A 0) u = 0 := by
          by_contra he
          exact hu (near_inside_window (hA 0) (attach_mem_near he))
        simp [exterior, hh]
      · have hh : attachWeight L (A (Fin.rev 0)) v = 0 := by
          by_contra he
          exact hv (near_inside_window (hA (Fin.rev 0)) (attach_mem_near he))
        simp [exterior, hh]
    have hsum : ‖∑' u, ∑' v, exterior L m D ω A u v‖ ≤ C^4 * (2*B) := by
      calc
        _ ≤ C * (C * (C^2 * (2*B))) := by
          refine norm_tsum_le_card Q _ (fun u hu => ?_) (fun u _ => ?_)
          · simp only [hzero u _ (.inl hu), tsum_zero]
          · exact norm_tsum_le_card Q _ (fun v hv => hzero u v (.inr hv)) fun v _ =>
              exterior_bound hσ hL m B hB hm hω hA u v
        _ = _ := by ring
    rw [pathTerm, ite_eq_left ha, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul (pathWeight_le hL A Q hQ hAQ) hsum (norm_nonneg _) (by positivity)
  calc
    _ ≤ ((candidates Q (cut D (ω 0)) n).card : ℝ) * (C^n * (C^4 * (2*B))) := by
      refine norm_tsum_le_card _ _ (fun A h => ?_) (fun A _ => hterm A)
      by_cases ha : valid D (ω 0) 0 A
      · have hw : pathWeight L A = 0 := by
          by_contra he
          exact h (candidate_mem hσ (hω 0) ha he)
        simp [pathTerm, ha, hw]
      · simp [pathTerm, ha]
    _ ≤ C^n * (C^n * (C^4 * (2*B))) := by
      gcongr
      change ((candidates Q (cut D (ω 0)) n).card : ℝ) ≤ (Q.card : ℝ)^n
      exact_mod_cast candidate_card Q (cut D (ω 0)) n
    _ = _ := by rw [show 2*n+4 = n + (n+4) by omega]; simp only [pow_add]; ring

def pathShift (z : Site) (n : ℕ) : Path n ≃ Path n :=
  Equiv.piCongrRight fun _ => (Equiv.addRight z).finsetCongr

@[simp] theorem pathShift_apply (z : Site) {n : ℕ} (A : Path n) (j : Fin n) :
    pathShift z n A j = (A j).map (Equiv.addRight z).toEmbedding := rfl

private theorem coe_pathShift (z : Site) {n : ℕ} (A : Path n) (j : Fin n) :
    (pathShift z n A j : Set Site) = moved z (A j : Set Site) := by simp [moved]

@[simp] theorem addRight_site (z x : Site) : Equiv.addRight z x = x + z := rfl

theorem moved_image (z : Site) (D : Set Site) : moved z D = (· + z) '' D := rfl

@[simp] theorem moved_mem (z x : Site) (D : Set Site) :
    x + z ∈ moved z D ↔ x ∈ D :=
  (Equiv.addRight z).injective.mem_set_image

@[simp] theorem moved_subset (z : Site) (D D' : Set Site) :
    moved z D ⊆ moved z D' ↔ D ⊆ D' :=
  Set.image_subset_image_iff (Equiv.addRight z).injective

private theorem shift_union (z : Site) {n : ℕ} (A : Path n) :
    (pathUnion (pathShift z n A) : Set Site) = moved z (pathUnion A : Set Site) := by
  ext x
  obtain ⟨a, rfl⟩ := (Equiv.addRight z).surjective x
  simp only [addRight_site, Finset.mem_coe, pathUnion, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  change (∃ j, a+z ∈ (pathShift z n A j : Set Site)) ↔ a+z ∈ moved z (pathUnion A : Set Site)
  simp only [coe_pathShift, moved_mem, Finset.mem_coe, pathUnion, Finset.mem_biUnion,
    Finset.mem_univ, true_and]

theorem valid_shift {n : ℕ} [NeZero n] (D : Set Site) (ω : Config) (z x : Site)
    (A : Path n) :
    valid (moved z D) (shiftConfig z ω) (x+z) (pathShift z n A) ↔ valid D ω x A := by
  unfold valid cycleTuples
  rw [Auxiliary839.cut_shift, cluster_shiftConfig]
  simp only [Set.mem_ofPred_eq, coe_pathShift, moved_subset]
  refine and_congr (and_congr ?_ (and_congr ((moved z).injective.of_comp_iff _) ?_)) Iff.rfl
  · refine forall_congr' (fun j => ?_)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := (Equiv.addRight z).surjective y
      rw [addRight_site, cluster_shiftConfig] at hy
      exact ⟨a, (moved z).injective hy⟩
    · rintro ⟨a, ha⟩
      exact ⟨a+z, (cluster_shiftConfig z (cut D ω) a).trans (congrArg _ ha)⟩
  · rw [← moved_image, (moved z).injective.eq_iff]

private theorem attach_shift (L : ℕ) (A : Finset Site) (z x : Site) :
    attachWeight L (A.map (Equiv.addRight z).toEmbedding) (x+z) = attachWeight L A x := by
  simp only [attachWeight, Finset.sum_map, Equiv.coe_toEmbedding, addRight_site,
    add_sub_add_right_eq_sub]

theorem pathWeight_shift {n : ℕ} [NeZero n] (L : ℕ) (z : Site) (A : Path n) :
    pathWeight L (pathShift z n A) = pathWeight L A := by
  unfold pathWeight
  exact Finset.prod_congr rfl fun j _ => by
    rw [coe_pathShift, coe_pathShift]
    exact Auxiliary45.mergeRate_shift L _ _ z

def shiftLayers (z : Site) (ω : Layers) : Layers := fun j => shiftConfig z (ω j)

theorem sample_shift {n : ℕ} [NeZero n] (L : ℕ) (m : Mark n E)
    (hm : ∀ z A U V, m (pathShift z n A) (moved z U) (moved z V) = m A U V)
    (D : Set Site) (ω : Layers) (z x : Site) :
    sample L m (moved z D) (shiftLayers z ω) (x+z) = sample L m D ω x := by
  simp only [sample, shiftLayers, moved_mem, Auxiliary839.cut_shift, cluster_shiftConfig,
    Function.Injective.encard_image (add_left_injective z)]
  split
  swap
  · rfl
  congr 1
  rw [← (pathShift z n).tsum_eq]
  refine tsum_congr fun A => ?_
  simp only [pathTerm, shiftLayers, valid_shift]
  split
  swap
  · rfl
  rw [pathWeight_shift]
  congr 1
  rw [← (Equiv.addRight z).tsum_eq]
  exact tsum_congr fun u => by
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun v => ?_
    have hs : moved z D \ (pathUnion (pathShift z n A) : Set Site) =
        moved z (D \ (pathUnion A : Set Site)) := by
      rw [shift_union]
      exact (Set.image_sdiff (Equiv.addRight z).injective D (pathUnion A : Set Site)).symm
    simp only [addRight_site, exterior, hs, shiftLayers, moved_mem,
      pathShift_apply, attach_shift, Auxiliary839.cut_shift, cluster_shiftConfig, ← moved_image, hm, moved_mem]

theorem measurable_cut (D : Set Site) : Measurable (cut D) := by
  apply Measurable.of_eval
  intro e
  by_cases h : ∀ x ∈ e.1, x ∈ D
  · simpa only [cut, ite_eq_left h] using measurable_pi_apply e
  · simpa only [cut, ite_eq_right h] using (measurable_const : Measurable (fun _ : Config => false))

theorem sample_measurable {n : ℕ} [NeZero n] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (L : ℕ) (m : Mark n E)
    (hm : ∀ A, Measurable (fun p : Set Site × Set Site => m A p.1 p.2))
    (D : Set Site) (x : Site) :
    Measurable (fun ω : Layers => sample L m D ω x) := by
  classical
  have hc (T : Set Site) (j : Fin 3) (u : Site) :
      Measurable (fun ω : Layers => cluster (cut T (ω j)) u) :=
    (Bridge.measurable_cluster u).comp ((measurable_cut T).comp (measurable_pi_apply j))
  have heq {a : Site} {U : Set Site} (h : Measurable (fun ω : Layers => cluster (cut D (ω 0)) a)) :
      Measurable fun ω : Layers => cluster (cut D (ω 0)) a = U := by
    simp only [Set.ext_iff]
    apply Measurable.forall
    intro y
    exact h.mem.iff measurable_const
  have hv (A : Path n) : Measurable fun ω : Layers => valid D (ω 0) x A := by
    unfold valid cycleTuples
    refine ((Measurable.forall fun j => Measurable.exists fun a => heq (hc D 0 a)).and
      (measurable_const.and ?_)).and measurable_const
    simp only [eq_comm (a := (A 0 : Set Site))]
    exact heq (hc D 0 x)
  have he (A : Path n) (u v : Site) : Measurable (fun ω : Layers => exterior L m D ω A u v) := by
    unfold exterior
    let T := D \ (pathUnion A : Set Site)
    have hg : Measurable (fun ω : Layers => if v ∈ cluster (cut T (ω 1)) u then (0 : E)
        else m A (cluster (cut T (ω 1)) u) (cluster (cut T (ω 1)) v)) := by
      apply Measurable.ite (measurableSet_setOfPred.mpr ((hc T 1 u).mem (a := v))) measurable_const
      exact (hm A).comp ((hc T 1 u).prodMk (hc T 1 v))
    have hmark := ((hm A).comp ((hc T 1 u).prodMk (hc T 2 v))).sub hg
    exact (hmark.const_smul _).ite (MeasurableSet.const _) measurable_const
  unfold sample
  split
  swap
  · exact measurable_const
  apply (((Bridge.measurable_coe_encard.comp (hc D 0 x)).ennreal_toReal).inv).smul
  apply Measurable.tsum
  intro A
  unfold pathTerm
  exact ((Measurable.tsum fun u => Measurable.tsum fun v => he A u v).const_smul _).ite
    (measurableSet_setOfPred.mpr (hv A)) measurable_const

abbrev size (U : Set Site) : ℝ := (U.encard : ℝ≥0∞).toReal

def volMark {n : ℕ} (i : Fin n) (p j : ℕ) : Mark n ℝ :=
  fun A U V => (A i).card ^ j * size U * size V ^ p

theorem volMark_meas {n : ℕ} (i : Fin n) (p j : ℕ) (A : Path n) :
    Measurable (fun q : Set Site × Set Site => volMark i p j A q.1 q.2) :=
  (measurable_const.mul ((Bridge.measurable_coe_encard.comp measurable_fst).ennreal_toReal)).mul
    ((Bridge.measurable_coe_encard.comp measurable_snd).ennreal_toReal.pow_const _)

theorem volMark_shift {n : ℕ} (i : Fin n) (p j : ℕ) (z : Site) (A : Path n) (U V : Set Site) :
    volMark i p j (pathShift z n A) (moved z U) (moved z V) = volMark i p j A U V := by
  simp only [volMark, pathShift_apply, Finset.card_map, size, moved_image, (add_left_injective z).encard_image]

theorem volMark_bound {n : ℕ} (i : Fin n) (p j : ℕ) (Q : Finset Site) (A : Path n)
    (hA : ∀ j, A j ⊆ Q) (U V : Set Site) (hU : U ⊆ Q) (hV : V ⊆ Q) :
    ‖volMark i p j A U V‖ ≤ (Q.card : ℝ)^(j+1+p) := by
  have hs (W : Set Site) (hW : W ⊆ Q) : size W ≤ (Q.card : ℝ) := by
    have hh := ENat.toENNReal_le.mpr (Set.encard_le_encard hW)
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hh
    exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hh).trans_eq (ENNReal.toReal_natCast _)
  rw [volMark, Real.norm_of_nonneg (by positivity), pow_add, pow_succ]
  gcongr <;> first | exact hA i | exact hs U hU | exact hs V hV

def phaseMark {n : ℕ} (k : EuclideanSpace ℝ (Fin 6)) : Mark n ℂ :=
  fun _ U V => ∑' z : Site, ∑' y : Site,
    if z ∈ U ∧ y ∈ V then F16.latticePhase k (y-z) else 0

theorem phaseMark_meas {n : ℕ} (k : EuclideanSpace ℝ (Fin 6)) (A : Path n) :
    Measurable (fun p : Set Site × Set Site => phaseMark k A p.1 p.2) := by
  unfold phaseMark
  exact Measurable.tsum fun z => Measurable.tsum fun y =>
    measurable_const.ite (measurableSet_setOfPred.mpr
      ((measurable_fst.mem (a := z)).and (measurable_snd.mem (a := y)))) measurable_const

theorem phaseMark_shift {n : ℕ} (k : EuclideanSpace ℝ (Fin 6)) (z : Site)
    (A : Path n) (U V : Set Site) :
    phaseMark k (pathShift z n A) (moved z U) (moved z V) = phaseMark k A U V := by
  unfold phaseMark
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  exact tsum_congr fun b => by simp only [addRight_site, moved_mem, add_sub_add_right_eq_sub]

theorem phaseMark_bound {n : ℕ} (k : EuclideanSpace ℝ (Fin 6)) (Q : Finset Site) (A : Path n)
    (U V : Set Site) (hU : U ⊆ Q) (hV : V ⊆ Q) :
    ‖phaseMark k A U V‖ ≤ (Q.card : ℝ)^2 := by
  rw [phaseMark, pow_two]
  refine norm_tsum_le_card Q _ (fun z hz => ?_) (fun z _ => ?_)
  · have hn : z ∉ U := fun h => hz (hU h)
    simp [hn]
  · rw [← mul_one (Q.card : ℝ)]
    refine norm_tsum_le_card Q 1 (fun y hy => ?_) (fun y _ => ?_)
    · have hn : y ∉ V := fun h => hy (hV h)
      simp [hn]
    · split
      · simp [F16.latticePhase]
      · simp

end

end Z6.Auxiliary843
