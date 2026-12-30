module

public import Mathlib
import Z6.Proofs.TwoStageClusterExplorationTranscript
import PercLib.Probability.Superposition
import PercLib.Probability.VarianceTensorization
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.Rerooting
public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Free-box limits for separated triple contacts -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary839

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

theorem pass_generator_inequality {D : Option ℕ → ℝ} {V S : Option ℕ → ℝ≥0∞}
    (hV : V none < ⊤) (hS : S none < ⊤)
    (hd : Tendsto (fun n => D (some n)) atTop (𝓝 (D none)))
    (hv : Tendsto (fun n => V (some n)) atTop (𝓝 (V none)))
    (hs : Tendsto (fun n => S (some n)) atTop (𝓝 (S none)))
    (h : ∀ n, D (some n) ≤ 2 * (V (some n)).toReal + (S (some n)).toReal) :
    D none ≤ 2 * (V none).toReal + (S none).toReal :=
  le_of_tendsto_of_tendsto' hd
    ((tendsto_const_nhds.mul (ENNReal.tendsto_toReal hV.ne |>.comp hv)).add
      (ENNReal.tendsto_toReal hS.ne |>.comp hs)) h

noncomputable def cap (m : ℝ) (A : Set Site) : ℝ≥0∞ :=
  ENNReal.ofReal (m * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / m)))

theorem cap_le (m : ℝ) (hm : 0 ≤ m) (A : Set Site) : cap m A ≤ ENNReal.ofReal m := by
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right hm (by linarith [Real.exp_pos (-(A.encard : ℝ≥0∞).toReal / m)])

private theorem cluster_rates_le {L : ℕ} (hL : 1 ≤ L) (σ : Config) (A : Finset Site)
    (P : Set Site → Prop) :
    ∑' B : {B : Set Site // B ∈ clusters σ ∧ P B}, mergeRate L A B ≤ A.card := by
  let w := fun x => ENNReal.ofReal (attachWeight L A x)
  let f (p : Σ B : {B : Set Site // B ∈ clusters σ ∧ P B}, B.1) := p.2.1
  have hf : Function.Injective f := by
    rintro ⟨⟨_, ⟨⟨x, rfl⟩, hx⟩⟩, ⟨u, hu⟩⟩ ⟨⟨_, ⟨⟨y, rfl⟩, hy⟩⟩, ⟨v, hv⟩⟩ he
    change u = v at he
    subst v
    have hc : cluster σ x = cluster σ y := (cluster_eq_of_mem hu).symm.trans (cluster_eq_of_mem hv)
    apply Sigma.ext (Subtype.ext hc)
    exact (Subtype.heq_iff_coe_eq (fun z => by change z ∈ cluster σ x ↔ z ∈ cluster σ y; rw [hc])).2 rfl
  calc _ = ∑' B : {B : Set Site // B ∈ clusters σ ∧ P B}, ∑' x : B.1, w x :=
          tsum_congr fun B => Auxiliary49.mergeRate_finite_left L A B.1
       _ = ∑' p, w (f p) := (tsum_sigma' (fun p => w (f p))).symm
       _ ≤ ∑' x, w x := tsum_comp_le_tsum_of_injective hf w
       _ = _ := Auxiliary243.weight_sum hL A

abbrev ClockPair := Config × Config

def late (p : ClockPair) : Config := fun e => p.1 e || p.2 e

noncomputable def joint (L : ℕ) (y b : ℝ≥0) : Measure ClockPair :=
  (percolationMeasure L y).prod (percolationMeasure L (b-y))

private theorem triple_row_bound {L : ℕ} (hL : 1 ≤ L) (σ : Config) (A : Finset Site)
    (P : Set Site → Prop) (f : Set Site → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ B, f B ≤ c * mergeRate L A B ^ 3) :
    ∑' B : {B : Set Site // B ∈ clusters σ ∧ P B}, f B ≤ c * A.card ^ 3 := by
  let a : ℝ≥0∞ := A.card
  have hpow (B : Set Site) : mergeRate L A B ^ 3 ≤ a ^ 2 * mergeRate L A B := by
    rw [pow_succ]
    gcongr
    exact Auxiliary243.mergeRate_le_card hL A B
  calc _ ≤ ∑' B : {B : Set Site // B ∈ clusters σ ∧ P B},
          (c * a ^ 2) * mergeRate L A B :=
        tsum_le_tsum fun B => (hf B).trans (by rw [mul_assoc]; gcongr; exact hpow B)
       _ = _ := ENNReal.tsum_mul_left
       _ ≤ (c * a ^ 2) * a := by gcongr; exact cluster_rates_le hL σ A P
       _ = _ := by rw [mul_assoc]; rfl

private theorem tsum_fin_prod {α : Type*} (n : ℕ) (w : Fin n → α → ℝ≥0∞) :
    ∑' u : Fin n → α, ∏ i, w i (u i) = ∏ i, ∑' x, w i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq, tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

private theorem masked_rate (L : ℕ) (A U B : Set Site) (h : A ⊆ U) :
    (∑' a : U, ∑' b : B, if a.1 ∈ A then ENNReal.ofReal (interaction L (b.1 - a.1)) else 0)
      = mergeRate L A B := by
  let g := fun a : Site => ∑' b : B, ENNReal.ofReal (interaction L (b.1 - a))
  calc _ = ∑' a : U, A.indicator g a := tsum_congr fun a => by
          by_cases ha : a.1 ∈ A <;> simp [ha, g]
       _ = ∑' a, U.indicator (A.indicator g) a := tsum_subtype U _
       _ = ∑' a, A.indicator g a := tsum_congr fun a => by
          by_cases ha : a ∈ U
          · simp [ha]
          · simp [ha, mt (@h a) ha]
       _ = _ := (tsum_subtype A g).symm

theorem source_marks_bound (L : ℕ) (A B C : Set Site)
    (Q : (Fin 3 → (A ∪ C : Set Site)) → (Fin 3 → B) → C → Prop) :
    (∑' u : Fin 3 → (A ∪ C : Set Site), ∑' v : Fin 3 → B, ∑' s : C,
      if (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C ∧ Q u v s then
        (∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))) *
          ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1))
      else 0) ≤ mergeRate L A C * (mergeRate L A B ^ 2 * mergeRate L C B) := by
  let D (i : Fin 3) := if i = 2 then C else A
  let W (i : Fin 3) (a : (A ∪ C : Set Site)) (b : B) : ℝ≥0∞ :=
    if a.1 ∈ D i then ENNReal.ofReal (interaction L (b.1 - a.1)) else 0
  let g (s : C) := ∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))
  have hg : ∑' s, g s = mergeRate L A C := tsum_comm
  have hw (i : Fin 3) : ∑' a, ∑' b, W i a b = mergeRate L (D i) B := by
    exact masked_rate L (D i) (A ∪ C) B (by unfold D; split <;> simp)
  calc _ ≤ ∑' u : Fin 3 → (A ∪ C : Set Site), ∑' v : Fin 3 → B, ∑' s, g s * ∏ i, W i (u i) (v i) := by
          refine tsum_le_tsum fun u => tsum_le_tsum fun v => tsum_le_tsum fun s => ?_
          split_ifs with h
          · have hm (i : Fin 3) : (u i).1 ∈ D i := by
              fin_cases i
              · simpa [D] using h.1
              · simpa [D] using h.2.1
              · simpa [D] using h.2.2.1
            simp [W, hm, g]
          · exact zero_le
       _ = mergeRate L A C * ∏ i, mergeRate L (D i) B := by
          have hv (u : Fin 3 → (A ∪ C : Set Site)) :
              (∑' v : Fin 3 → B, ∏ i, W i (u i) (v i)) = ∏ i, ∑' b, W i (u i) b :=
            tsum_fin_prod 3 (fun i b => W i (u i) b)
          simp_rw [ENNReal.tsum_mul_right, hg, ENNReal.tsum_mul_left, hv]
          congr 1
          rw [tsum_fin_prod 3 (fun i a => ∑' b, W i a b)]
          simp only [hw]
       _ = _ := by simp [Fin.prod_univ_three, D, pow_two, mul_assoc]

private theorem div_size_le {z d : ℝ≥0∞} (hd : 1 ≤ d) : z / d ≤ z :=
  ENNReal.div_le_of_le_mul (by simpa using mul_le_mul' (le_refl z) hd)

open Auxiliary2965 (size rate)

private theorem rate_right_bound {L : ℕ} (hL : 1 ≤ L) (A B : Set Site) :
    mergeRate L A B ≤ size B := by
  rw [Auxiliary45.mergeRate_symm]
  by_cases hf : B.Finite
  · have h := Auxiliary243.mergeRate_le_card hL hf.toFinset A
    simpa only [hf.coe_toFinset, size, hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe] using h
  · simp [size, Set.encard_eq_top hf]

/-- The only cluster labels in a nonzero contact sum are those of endpoints within range of
the first cluster. -/
def near (L : ℕ) (A : Set Site) : Set Site :=
  {b | ∃ a ∈ A, ∀ i, |(b-a) i| ≤ (L : ℤ)}

theorem near_finite (L : ℕ) {A : Set Site} (hA : A.Finite) : (near L A).Finite := by
  let box := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ : Fin 6 => (L : ℤ))
  refine ((hA.prod box.finite_toSet).image (fun p : Site × Site => p.2 + p.1)).subset ?_
  rintro b ⟨a, ha, hb⟩
  refine ⟨(a, b-a), ⟨ha, Finset.mem_Icc.mpr ⟨fun i => (abs_le.mp (hb i)).1,
    fun i => (abs_le.mp (hb i)).2⟩⟩, sub_add_cancel _ _⟩

private theorem zero_of_miss (L : ℕ) (A B : Set Site) (h : Disjoint B (near L A)) :
    mergeRate L A B = 0 := by
  refine tsum_eq_zero_iff.2 fun a => tsum_eq_zero_iff.2 fun b => ?_
  rw [interaction_eq_ite]
  split_ifs with hh
  · exact (Set.disjoint_left.mp h b.2 ⟨a, a.2, hh.2⟩).elim
  · simp

private theorem local_cluster_sum (L : ℕ) (σ : Config) (A : Set Site) (U : Finset Site)
    (hU : near L A ⊆ (U : Set Site)) (P : Set Site → Prop) (F : Set Site → ℝ≥0∞)
    (hz : ∀ B, mergeRate L A B = 0 → F B = 0) :
    (∑' B : {B : Set Site // B ∈ clusters σ ∧ P B}, F B) =
      ∑ B ∈ U.image (cluster σ), if P B then F B else 0 := by
  classical
  let H (B : Set Site) := if B ∈ clusters σ ∧ P B then F B else 0
  calc _ = ∑' B : Set Site, H B := by
          refine (tsum_subtype {B | B ∈ clusters σ ∧ P B} F).trans (tsum_congr fun B => ?_)
          by_cases h : B ∈ clusters σ ∧ P B
          · simp [H, h]
          · simp [H, h]
       _ = ∑ B ∈ U.image (cluster σ), H B := by
          apply tsum_eq_sum
          intro B hB
          dsimp [H]
          split_ifs with h
          · apply hz B
            apply zero_of_miss
            refine Set.disjoint_left.mpr fun b hb hnear => hB ?_
            obtain ⟨x,rfl⟩ := h.1
            exact Finset.mem_image.mpr ⟨b,hU hnear,cluster_eq_of_mem hb⟩
          · rfl
       _ = _ := by
          refine Finset.sum_congr rfl fun B hB => ?_
          obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp hB
          simp [H, show cluster σ x ∈ clusters σ from ⟨x,rfl⟩]

noncomputable def cut (D : Set Site) (ω : Config) : Config := fun e =>
  if ∀ a ∈ e.1, a ∈ D then ω e else false

theorem cut_le (D : Set Site) (ω : Config) : cut D ω ≤ ω := by
  intro e
  unfold cut
  split <;> simp

theorem cluster_cut (D : Set Site) (ω : Config) (x : Site) (h : cluster ω x ⊆ D) :
    cluster (cut D ω) x = cluster ω x := by
  refine (cluster_mono (cut_le D ω) x).antisymm ?_
  intro y hy
  change Relation.ReflTransGen _ x y at hy ⊢
  induction hy with
  | refl => exact .refl
  | @tail a b hxa hab ih =>
    obtain ⟨hne, hopen⟩ := hab
    exact ih.tail ⟨hne, by simpa [cut, h hxa, h (hxa.tail ⟨hne,hopen⟩)] using hopen⟩

def explored (L : ℕ) (σ : Config) (x : Site) : Set Site :=
  ⋃ z ∈ insert x (near L (cluster σ x)), cluster σ z

theorem explored_finite (L : ℕ) (σ : Config) (x : Site)
    (hf : ∀ z, (cluster σ z).Finite) : (explored L σ x).Finite :=
  ((near_finite L (hf x)).insert x).biUnion fun z _ => hf z

theorem root_subset_explored (L : ℕ) (σ : Config) (x : Site) :
    cluster σ x ⊆ explored L σ x := fun _ hy => Set.mem_iUnion₂.mpr ⟨x,Set.mem_insert _ _,hy⟩

theorem cluster_subset_explored {L : ℕ} {σ : Config} {x z : Site}
    (hz : z ∈ explored L σ x) : cluster σ z ⊆ explored L σ x := by
  obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
  rw [cluster_eq_of_mem hz]
  exact fun _ hy => Set.mem_iUnion₂.mpr ⟨a,ha,hy⟩

noncomputable abbrev pairSum (D : Set Site) (ω σ : Config) (x : Site)
    (F : Config → Set Site → Set Site → ℝ≥0∞) :=
  let A := cluster σ x
  (∑' B : {B : Set Site // B ∈ clusters σ ∧ B ≠ A ∧ B ⊆ D}, F ω A B) / size A

noncomputable abbrev threeSum (D : Set Site) (ω σ : Config) (x : Site)
    (F : Config → Set Site → Set Site → Set Site → ℝ≥0∞) :=
  let A := cluster σ x
  (∑' B : {B : Set Site // B ∈ clusters σ ∧ B ≠ A ∧ B ⊆ D},
    ∑' C : {C : Set Site // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧ C ⊆ D}, F ω A B C) / size A

/-- Restricting to a domain that contains all the potentially contacted clusters preserves
a two-cluster row including its earlier cluster labels. -/
theorem pair_local (L : ℕ) (ω σ : Config) (hω : ω ≤ σ) (x : Site)
    (hfin : (cluster σ x).Finite) (D : Set Site) (hD : explored L σ x ⊆ D)
    (F : Config → Set Site → Set Site → ℝ≥0∞)
    (hzero : ∀ η A B, mergeRate L A B = 0 → F η A B = 0)
    (hcongr : ∀ η η' A B, (∀ z ∈ A ∪ B, cluster η z = cluster η' z) →
      F η A B = F η' A B) :
    pairSum D (cut D ω) (cut D σ) x F = pairSum univ ω σ x F := by
  let A := cluster σ x
  let U := (near_finite L hfin).toFinset
  have hU : near L A ⊆ (U : Set Site) := fun _ hz => (near_finite L hfin).mem_toFinset.mpr hz
  have hA : A ⊆ explored L σ x := root_subset_explored L σ x
  have hB (z : Site) (hz : z ∈ U) : cluster σ z ⊆ explored L σ x := fun _ hy =>
    Set.mem_iUnion₂.mpr ⟨z, Or.inr ((near_finite L hfin).mem_toFinset.mp hz), hy⟩
  have hi : U.image (cluster (cut D σ)) = U.image (cluster σ) :=
    Finset.image_congr fun z hz => cluster_cut D σ z ((hB z hz).trans hD)
  unfold pairSum
  rw [cluster_cut D σ x (hA.trans hD)]
  dsimp only
  apply congrArg (· / size A)
  rw [local_cluster_sum L (cut D σ) A U hU (fun B => B ≠ A ∧ B ⊆ D) _ (hzero (cut D ω) A),
      local_cluster_sum L σ A U hU (fun B => B ≠ A ∧ B ⊆ univ) _ (hzero ω A), hi]
  refine Finset.sum_congr rfl fun B hmem => ?_
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hmem
  simp only [(hB z hz).trans hD, Set.subset_univ, and_true]
  congr 1
  apply hcongr
  intro w hw
  apply cluster_cut
  exact ((cluster_mono hω w).trans (cluster_subset_explored ((union_subset hA (hB z hz)) hw))).trans hD

theorem three_local (L : ℕ) (ω σ : Config) (hω : ω ≤ σ) (x : Site)
    (hfin : (cluster σ x).Finite) (D : Set Site) (hD : explored L σ x ⊆ D)
    (F : Config → Set Site → Set Site → Set Site → ℝ≥0∞)
    (hzero : ∀ η A B C, mergeRate L A B = 0 ∨ mergeRate L A C = 0 → F η A B C = 0)
    (hcongr : ∀ η η' A B C, (∀ z ∈ A ∪ B ∪ C, cluster η z = cluster η' z) →
      F η A B C = F η' A B C) :
    threeSum D (cut D ω) (cut D σ) x F = threeSum univ ω σ x F := by
  let A := cluster σ x
  let U := (near_finite L hfin).toFinset
  have hU : near L A ⊆ (U : Set Site) := fun _ hz => (near_finite L hfin).mem_toFinset.mpr hz
  have hA : A ⊆ explored L σ x := root_subset_explored L σ x
  have hB (z : Site) (hz : z ∈ U) : cluster σ z ⊆ explored L σ x := fun _ hy =>
    Set.mem_iUnion₂.mpr ⟨z, Or.inr ((near_finite L hfin).mem_toFinset.mp hz), hy⟩
  have hi : U.image (cluster (cut D σ)) = U.image (cluster σ) :=
    Finset.image_congr fun z hz => cluster_cut D σ z ((hB z hz).trans hD)
  let G (η τ : Config) (S B : Set Site) := ∑' C : {C : Set Site // C ∈ clusters τ ∧
    C ≠ A ∧ C ≠ B ∧ C ⊆ S}, F η A B C
  have hG (η τ : Config) (S B : Set Site) (h : mergeRate L A B = 0) : G η τ S B = 0 :=
    tsum_eq_zero_iff.mpr fun C => hzero η A B C (.inl h)
  unfold threeSum
  rw [cluster_cut D σ x (hA.trans hD)]
  dsimp only
  apply congrArg (· / size A)
  rw [local_cluster_sum L (cut D σ) A U hU (fun B => B ≠ A ∧ B ⊆ D)
        (G (cut D ω) (cut D σ) D) (hG _ _ _),
      local_cluster_sum L σ A U hU (fun B => B ≠ A ∧ B ⊆ univ) (G ω σ univ) (hG _ _ _), hi]
  refine Finset.sum_congr rfl fun B hmem => ?_
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hmem
  simp only [(hB b hb).trans hD, Set.subset_univ, and_true]
  congr 1
  unfold G
  rw [local_cluster_sum L (cut D σ) A U hU (fun C => C ≠ A ∧ C ≠ cluster σ b ∧ C ⊆ D)
        (F (cut D ω) A _) (fun C h => hzero _ _ _ _ (.inr h)),
      local_cluster_sum L σ A U hU (fun C => C ≠ A ∧ C ≠ cluster σ b ∧ C ⊆ univ)
        (F ω A _) (fun C h => hzero _ _ _ _ (.inr h)), hi]
  refine Finset.sum_congr rfl fun C hmem => ?_
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hmem
  simp only [(hB z hz).trans hD, Set.subset_univ, and_true]
  congr 1
  apply hcongr
  intro w hw
  apply cluster_cut
  exact ((cluster_mono hω w).trans (cluster_subset_explored
    ((union_subset (union_subset hA (hB b hb)) (hB z hz)) hw))).trans hD

noncomputable abbrev cube (n : ℕ) : Finset Site := Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

noncomputable abbrev nearScore (L : ℕ) (σ : Config) (a : Site) (A : Set Site) :=
  Auxiliary2965.size A ^ 5 * ∑ z ∈ cube L, Auxiliary2965.size (cluster σ (z+a)) ^ 5

noncomputable abbrev nearMoment (L : ℕ) (σ : Config) :=
  ∑' a : Site, if a ∈ cluster σ 0 then nearScore L σ a (cluster σ 0) else 0

theorem nearScore_meas (L : ℕ) (a x : Site) : Measurable (fun σ => nearScore L σ a (cluster σ x)) :=
  ((Auxiliary2965.measurable_size x).pow_const 5).mul (Finset.measurable_fun_sum _ fun _ _ => (Auxiliary2965.measurable_size _).pow_const 5)

theorem nearMoment_meas (L : ℕ) : Measurable (nearMoment L) := Measurable.tsum fun a =>
  (nearScore_meas L a 0).ite (Auxiliary2965.measurable_mem 0 a) measurable_const

theorem nearMoment_fin {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L) :
    ∫⁻ σ, nearMoment L σ ∂percolationMeasure L c < ⊤ := by
  unfold nearMoment
  rw [Auxiliary2965.reroot_rows L c (nearScore L) (fun x a => nearScore_meas L a x) (fun ω a z A => ?_)]
  · have hsize (z : Site) (k : ℕ) :
        (∫⁻ σ, Auxiliary2965.size (cluster σ z)^k ∂percolationMeasure L c) = volumeMoment L c k := by
      rw [← (measurePreserving_shiftConfig L c z).lintegral_comp ((Auxiliary2965.measurable_size z).pow_const k)]
      exact lintegral_congr fun σ => by simpa only [zero_add] using congrArg (·^k) (Auxiliary2965.size_shift σ 0 z)
    have hprod (a b : ℝ≥0∞) : a^6 * b^5 ≤ a^12 + b^10 := by
      rcases le_total (a^6) (b^5) with h|h
      · calc _ ≤ b^5*b^5 := mul_le_mul' h le_rfl
             _ = b^10 := by ring
             _ ≤ _ := le_add_left le_rfl
      · calc _ ≤ a^6*a^6 := mul_le_mul' le_rfl h
             _ = a^12 := by ring
             _ ≤ _ := le_add_right le_rfl
    refine lt_of_le_of_lt (lintegral_mono (g := fun σ => ∑ z ∈ cube L,
      (Auxiliary2965.size (cluster σ 0)^12 + Auxiliary2965.size (cluster σ z)^10)) fun σ => ?_) ?_
    · simp only [nearScore,add_zero,← mul_assoc,← pow_succ',Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => hprod _ _
    · rw [lintegral_finsetSum (f := fun z σ => Auxiliary2965.size (cluster σ 0)^12 + Auxiliary2965.size (cluster σ z)^10) (cube L) fun z _ => (((Auxiliary2965.measurable_size 0).pow_const 12).add
          ((Auxiliary2965.measurable_size z).pow_const 10))]
      exact ENNReal.sum_lt_top.mpr fun z _ => by
        rw [lintegral_add_left ((Auxiliary2965.measurable_size 0).pow_const 12),hsize,hsize]
        exact ENNReal.add_lt_top.mpr ⟨volumeMoment_lt_top hc _,volumeMoment_lt_top hc _⟩
  · simp only [nearScore,← add_assoc,Auxiliary2965.size_shift,Auxiliary2965.size,(add_left_injective z).encard_image]

theorem explored_card {L : ℕ} {σ : Config} (hf : ∀ a, (cluster σ a).Finite) :
    (Auxiliary2965.size (explored L σ 0))^5 ≤ ((cube L).card : ℝ≥0∞)^5 * nearMoment L σ := by
  classical
  let K (a : Site) := (hf a).toFinset
  let P := (K 0) ×ˢ (cube L)
  have hz : (0 : Site) ∈ cube L := Finset.mem_Icc.mpr ⟨fun i => by simp,fun i => by simp⟩
  have h0 : (0 : Site) ∈ K 0 := (hf 0).mem_toFinset.mpr (mem_cluster_self _ _)
  let n (p : Site × Site) := (K (p.2+p.1)).card
  obtain ⟨⟨a,z⟩,haz,hmax⟩ := P.exists_max_image n ⟨(0,0),Finset.mem_product.mpr ⟨h0,hz⟩⟩
  have hU : explored L σ 0 ⊆ (P.biUnion fun p => K (p.2+p.1) : Finset Site) := by
    intro v hv
    obtain ⟨w,hw,hv⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨a,ha,hd⟩ : w ∈ near L (cluster σ 0) := hw.elim
      (fun h => ⟨0,mem_cluster_self _ _,by subst w; simp⟩) id
    refine Finset.mem_biUnion.mpr ⟨(a,w-a),Finset.mem_product.mpr
      ⟨(hf _).mem_toFinset.mpr ha,Finset.mem_Icc.mpr ⟨fun i => (abs_le.mp (hd i)).1,fun i => (abs_le.mp (hd i)).2⟩⟩,?_⟩
    simpa only [sub_add_cancel,K,Set.Finite.mem_toFinset] using hv
  have hcard : (P.biUnion fun p => K (p.2+p.1)).card ≤ P.card * n (a,z) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum hmax).trans_eq (by simp))
  have hk (w) : ((K w).card : ℝ≥0∞) = Auxiliary2965.size (cluster σ w) := by
    rw [Auxiliary2965.size, ← (hf w).coe_toFinset, Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe]
  have hval : Auxiliary2965.size (explored L σ 0) ≤ (cube L).card * (Auxiliary2965.size (cluster σ 0) * Auxiliary2965.size (cluster σ (z+a))) := by
    apply (ENat.toENNReal_le.mpr (Set.encard_le_encard hU)).trans
    rw [Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,← hk,← hk]
    simp only [P,Finset.card_product,n] at hcard
    exact_mod_cast hcard.trans_eq (by ac_rfl)
  apply (pow_le_pow_left₀ zero_le hval 5).trans
  rw [mul_pow,mul_pow]
  apply mul_le_mul' le_rfl
  have ha := Finset.mem_product.mp haz
  refine le_trans ?_ (le_tsum (fun w : Site => if w ∈ cluster σ 0 then nearScore L σ w (cluster σ 0) else 0) a)
  simp only [((hf _).mem_toFinset.mp ha.1),ite_true]
  exact mul_le_mul' le_rfl (Finset.single_le_sum (fun i _ => (zero_le : 0 ≤ Auxiliary2965.size (cluster σ (i+a))^5)) ha.2)

noncomputable def edges (D : Finset Site) : Finset Bond :=
  ((D ×ˢ D).image (fun p : Site × Site => s(p.1,p.2))).preimage Subtype.val Subtype.val_injective.injOn

theorem mem_edges {D : Finset Site} {e : Bond} : e ∈ edges D ↔ ∀ a ∈ e.1, a ∈ D := by
  rw [edges,Finset.mem_preimage,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h,he⟩ z hz
    rw [← he] at hz
    rcases Sym2.mem_iff.mp hz with rfl|rfl
    exacts [(Finset.mem_product.mp h).1,(Finset.mem_product.mp h).2]
  · intro h
    obtain ⟨⟨a,b⟩,he⟩ := Sym2.mk_surjective e.1
    change s(a,b) = e.1 at he
    exact ⟨(a,b),Finset.mem_product.mpr ⟨h _ (he ▸ Sym2.mem_mk_left ..),h _ (he ▸ Sym2.mem_mk_right ..)⟩,he⟩

theorem card_edges (D : Finset Site) : (edges D).card ≤ D.card^2 := by
  rw [edges,Finset.card_preimage,pow_two,← Finset.card_product]
  exact Finset.card_filter_le .. |>.trans Finset.card_image_le

theorem explored_mono (L : ℕ) {σ η : Config} (h : σ ≤ η) (x : Site) : explored L σ x ⊆ explored L η x := by
  rintro v hv
  obtain ⟨z,hz,hv⟩ := Set.mem_iUnion₂.mp hv
  exact Set.mem_iUnion₂.mpr ⟨z,hz.elim Or.inl (fun ⟨a,ha,hd⟩ => Or.inr ⟨a,cluster_mono h _ ha,hd⟩),
    cluster_mono h _ hv⟩

theorem measurable_cut_eval (D : Finset Site) (f : Config → Config → ℝ≥0∞) :
    Measurable fun p : ClockPair => f (cut D p.1) (cut D (late p)) := by
  let E := edges D
  let get := fun (ω : Config) (e : E) => ω e
  let put := fun (η : E → Bool) (e : Bond) => if h : e ∈ E then η ⟨e,h⟩ else false
  have hid (ω : Config) : cut D ω = put (get ω) := by
    funext e
    by_cases h : ∀ a ∈ e.1, a ∈ D <;> simp [cut,put,get,E,mem_edges,h]
  have hm : Measurable get := measurable_pi_iff.mpr fun e => measurable_pi_apply e.1
  simp only [hid]
  exact (measurable_of_finite (fun q : (E → Bool) × (E → Bool) => f (put q.1) (put q.2))).comp
    ((hm.comp measurable_fst).prodMk (hm.comp Auxiliary243.measurable_late))

theorem local_integral_limit {L : ℕ} {y b : ℝ≥0} (hyb : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (r : Set Site → Config → Config → ℝ≥0∞)
    (g : Config → ℝ≥0∞) (hgm : Measurable g)
    (hg : ∫⁻ σ, g σ ∂percolationMeasure L b < ⊤)
    (hbound : ∀ D : Finset Site, ∀ ω σ, ω ≤ σ → (∀ z, (cluster σ z).Finite) →
      r D (cut D ω) (cut D σ) ≤ g σ)
    (hloc : ∀ ω σ, ω ≤ σ → (∀ z, (cluster σ z).Finite) → ∀ D : Finset Site,
      explored L σ 0 ⊆ (D : Set Site) → r D (cut D ω) (cut D σ) = r univ ω σ) :
    Tendsto (fun D : Finset Site =>
      ∫⁻ p, r D (cut D p.1) (cut D (late p)) ∂joint L y b) atTop
      (𝓝 (∫⁻ p, r univ p.1 (late p) ∂joint L y b)) := by
  have hmap : (joint L y b).map late = percolationMeasure L b := Auxiliary59.superposition_law L y b hyb
  have hm : Measurable late := Auxiliary243.measurable_late
  have hf : ∀ᵐ p ∂joint L y b, ∀ z, (cluster (late p) z).Finite :=
    ae_of_ae_map (p := fun σ => ∀ z, (cluster σ z).Finite) hm.aemeasurable
      (by rw [hmap]; exact Auxiliary2965.ae_finite_clusters hb)
  have hle (p : ClockPair) : p.1 ≤ late p := fun e => by
    dsimp only [late]
    cases p.1 e <;> simp
  apply tendsto_lintegral_filter_of_dominated_convergence (fun p => g (late p))
    (.of_forall fun D => measurable_cut_eval D (r D))
    (.of_forall fun D => hf.mono fun p hp => hbound D _ _ (hle p) hp)
  · rw [← lintegral_map hgm hm, hmap]
    exact hg.ne
  · filter_upwards [hf] with p hp
    let hE := explored_finite L (late p) 0 hp
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop hE.toFinset] with D hD
    exact (hloc _ _ (hle p) hp D (fun z hz => hD (hE.mem_toFinset.mpr hz))).symm

theorem pair_bound {L : ℕ} (hL : 1 ≤ L) (D : Set Site) (ω σ : Config)
    (hf : (cluster σ 0).Finite) (F : Config → Set Site → Set Site → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ A B, F ω A B ≤ c * mergeRate L A B ^ 3) :
    pairSum D ω σ 0 F ≤ c * size (cluster σ 0)^3 := by
  let A := hf.toFinset
  have hA : cluster σ 0 = (A : Set Site) := hf.coe_toFinset.symm
  unfold pairSum
  dsimp only
  apply (div_size_le (one_le_encard_cluster σ)).trans
  rw [hA, size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  exact triple_row_bound hL σ A _ (F ω A) c (h _)

theorem volume_bound {L : ℕ} (hL : 1 ≤ L) (D : Set Site) (ω σ : Config)
    (hf : (cluster σ 0).Finite) (F : Config → Set Site → Set Site → Set Site → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ A B C, F ω A B C ≤ mergeRate L A C * (c * mergeRate L A B ^ 3)) :
    threeSum D ω σ 0 F ≤ c * size (cluster σ 0)^4 := by
  let A := hf.toFinset
  have hA : cluster σ 0 = (A : Set Site) := hf.coe_toFinset.symm
  unfold threeSum
  dsimp only
  apply (div_size_le (one_le_encard_cluster σ)).trans
  rw [hA, size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, pow_succ', ← mul_assoc]
  apply triple_row_bound hL σ A (fun B => B ≠ (A : Set Site) ∧ B ⊆ D) (fun B =>
    ∑' C : {C : Set Site // C ∈ clusters σ ∧ C ≠ (A : Set Site) ∧ C ≠ B ∧ C ⊆ D},
      F ω A B C) (c*A.card)
  intro B
  let P := fun C => C ≠ (A : Set Site) ∧ C ≠ B ∧ C ⊆ D
  calc _ ≤ ∑' C : {C : Set Site // C ∈ clusters σ ∧ P C},
        mergeRate L A C * (c * mergeRate L A B^3) := tsum_le_tsum fun C => h _ _ _
       _ = _ := ENNReal.tsum_mul_right
       _ ≤ A.card * (c * mergeRate L A B^3) := mul_le_mul' (cluster_rates_le hL σ A P) le_rfl
       _ = _ := by ring

theorem source_bound {L : ℕ} (hL : 1 ≤ L) (D : Set Site) (ω σ : Config)
    {U : Finset Site} (he : explored L σ 0 ⊆ U) (F : Config → Set Site → Set Site → Set Site → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ A B C, F ω A B C ≤ c * (mergeRate L A C * (mergeRate L A B^2 * mergeRate L C B))) :
    threeSum D ω σ 0 F ≤ c * (U.card : ℝ≥0∞)^5 := by
  let A := cluster σ 0
  let u : ℝ≥0∞ := U.card
  have hA := (root_subset_explored L σ 0).trans he
  let ha := U.finite_toSet.subset hA
  have hcard : (ha.toFinset.card : ℝ≥0∞) ≤ u := by
    dsimp only [u]; exact_mod_cast Finset.card_le_card (fun x hx => hA (ha.mem_toFinset.mp hx))
  have hrow (P : Set Site → Prop) :
      (∑' B : {B : Set Site // B ∈ clusters σ ∧ P B}, mergeRate L A B.1) ≤ u := by
    simpa only [ha.coe_toFinset] using (cluster_rates_le hL σ ha.toFinset P).trans hcard
  have hB {B : Set Site} (hb : B ∈ clusters σ) (hn : mergeRate L A B ≠ 0) : B ⊆ (U : Set Site) := by
    obtain ⟨z,hz,hm⟩ := Set.not_disjoint_iff.mp (fun hd => hn (zero_of_miss L A B hd))
    obtain ⟨b,rfl⟩ := hb
    rw [← cluster_eq_of_mem hz]
    exact fun _ h' => he (Set.mem_iUnion₂.mpr ⟨z,Or.inr hm,h'⟩)
  have hterm (B C : Set Site) (hb : B ∈ clusters σ) : F ω A B C ≤
      mergeRate L A C * (mergeRate L A B * (c*u^2)) := by
    apply (h A B C).trans
    by_cases hn : mergeRate L A B = 0
    · simp [hn]
    have hb₁ : mergeRate L A B ≤ u := by simpa only [ha.coe_toFinset] using (Auxiliary243.mergeRate_le_card hL ha.toFinset B).trans hcard
    have hb₂ : mergeRate L C B ≤ u := (rate_right_bound hL C B).trans (by
      simpa only [size,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe] using ENat.toENNReal_le.mpr (Set.encard_le_encard (hB hb hn)))
    calc _ ≤ c * (mergeRate L A C * ((mergeRate L A B * u) * u)) := by rw [pow_two]; gcongr
         _ = _ := by ring
  apply (div_size_le (one_le_encard_cluster σ)).trans
  have hinner (B : Set Site) (hb : B ∈ clusters σ) (P : Set Site → Prop) :
      (∑' C : {C : Set Site // C ∈ clusters σ ∧ P C}, F ω A B C) ≤ mergeRate L A B * (c*u^3) := by
    refine (tsum_le_tsum fun C : {C : Set Site // C ∈ clusters σ ∧ P C} => hterm B C hb).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul' (hrow P) le_rfl).trans_eq (by ring)
  let P (B : Set Site) := B ≠ A ∧ B ⊆ D
  refine (tsum_le_tsum fun B : {B : Set Site // B ∈ clusters σ ∧ P B} =>
    hinner B B.2.1 (fun C => C ≠ A ∧ C ≠ B.1 ∧ C ⊆ D)).trans ?_
  rw [ENNReal.tsum_mul_right]
  have hu : 1 ≤ u := hcard.trans' (by exact_mod_cast Finset.card_pos.mpr ⟨0,ha.mem_toFinset.mpr (mem_cluster_self _ _)⟩)
  exact (mul_le_mul' (hrow P) le_rfl).trans ((by ring : u * (c*u^3) = c*u^4).le.trans
    (mul_le_mul' le_rfl (pow_le_pow_right₀ hu (by decide : 4 ≤ 5))))

private theorem mean_transfer {α : Type*} (S : ℕ → Finset α) (hs : ∀ n, (S n).Nonempty)
    (bad : ℕ → ℕ → α → Prop) [∀ R n, DecidablePred (bad R n)] (f : ℕ → α → ℝ) (v M : ℝ)
    (hbound : ∀ n x, x ∈ S n → |f n x - v| ≤ M)
    (hsmall : ∀ ε > (0 : ℝ), ∃ R : ℕ, ∀ n x, x ∈ S n → ¬bad R n x → |f n x - v| ≤ ε)
    (hboundary : ∀ R : ℕ, Tendsto (fun n => (((S n).filter (bad R n)).card : ℝ) /
      ((S n).card : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ x ∈ S n, f n x) / ((S n).card : ℝ)) atTop (𝓝 v) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := hsmall (ε/2) (by linarith)
  have ht : Tendsto (fun n => (((S n).filter (bad R n)).card : ℝ) / (S n).card * M) atTop (𝓝 0) := by
    simpa using (hboundary R).mul_const M
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < ε/2 by linarith)] with n hn
  have hcard : 0 < ((S n).card : ℝ) := by exact_mod_cast (hs n).card_pos
  have he : (∑ x ∈ S n, f n x) / ((S n).card : ℝ) - v =
      (∑ x ∈ S n, (f n x - v)) / (S n).card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hcard.ne']
  rw [Real.dist_eq, he, abs_div, abs_of_pos hcard]
  have hsum : |∑ x ∈ S n, (f n x - v)| ≤
      (S n).card * (ε / 2) + ((S n).filter (bad R n)).card * M := by
    calc _ ≤ ∑ x ∈ S n, |f n x - v| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ x ∈ S n, (ε/2 + (if bad R n x then M else 0)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              split_ifs with h
              · linarith [hbound n x hx]
              · simpa using hR n x hx h
         _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_const,
                nsmul_eq_mul]
              simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ ((S n).card * (ε / 2) + ((S n).filter (bad R n)).card * M) / (S n).card :=
        div_le_div_of_nonneg_right hsum hcard.le
       _ = ε/2 + (((S n).filter (bad R n)).card : ℝ) / (S n).card * M := by
          rw [add_div, mul_div_cancel_left₀ _ hcard.ne']; ring
       _ < ε := by linarith

theorem box_mean_transfer (L : ℕ)
    (f : Finset Site → ℝ) (v M : ℝ) (hf : Tendsto f atTop (𝓝 v))
    (hM : ∀ D, |f D - v| ≤ M) :
    let box (n : ℕ) := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
      (((box n).filter fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
        ((box n).card : ℝ)) atTop (𝓝 0)) →
    Tendsto (fun n => (∑ x ∈ box n, f ((box n).image (· - x))) / ((box n).card : ℝ))
      atTop (𝓝 v) := by
  intro box hb
  have h0 (n) : (0 : Site) ∈ box n := Finset.mem_Icc.mpr ⟨fun _ => by simp,fun _ => by simp⟩
  apply mean_transfer box (fun n => ⟨0,h0 n⟩) (fun R n x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ))
    (fun n x => f ((box n).image (· - x))) v M (fun _ _ _ => hM _) _ hb
  intro ε hε
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf ε hε).mono
    fun _ h => (le_of_lt h : _))
  obtain ⟨B,hB⟩ := ((D.finite_toSet.prod (Set.finite_univ (α := Fin 6))).image
    (fun p : Site × Fin 6 => |p.1 p.2|)).bddAbove
  refine ⟨B.toNat,fun n x _ h => ?_⟩
  apply hD _
  intro z hz
  apply Finset.mem_image.mpr
  refine ⟨z+x, Finset.mem_Icc.mpr ?_, add_sub_cancel_right _ _⟩
  have hcoord (i : Fin 6) : |(z+x) i| ≤ (n : ℤ) := by
    have hzi : |z i| ≤ B := hB ⟨(z,i), ⟨hz,Set.mem_univ _⟩,rfl⟩
    have hxi := not_not.mp h i
    have hsum := abs_add_le (z i) (x i)
    change |z i + x i| ≤ _
    omega
  exact ⟨fun i => (abs_le.mp (hcoord i)).1,fun i => (abs_le.mp (hcoord i)).2⟩

abbrev moved (z : Site) := (Equiv.addRight z).setCongr

theorem cut_shift (D : Set Site) (z : Site) (ω : Config) :
    cut (moved z D) (shiftConfig z ω) = shiftConfig z (cut D ω) := by
  funext e
  obtain ⟨⟨e,he⟩,rfl⟩ := (bondTranslate z).surjective e
  induction e using Sym2.ind with
  | _ a b =>
    rw [shiftConfig_apply_bondTranslate]
    unfold cut
    simp only [bondTranslate_mk, Sym2.forall_mem_pair]
    have h (x : Site) : x+z ∈ moved z D ↔ x ∈ D := (Equiv.addRight z).injective.mem_set_image
    rw [h,h]
    split
    · exact shiftConfig_apply_bondTranslate z ω ⟨_,he⟩
    · rfl

private theorem mem_moved_clusters (z : Site) (σ : Config) (B : Set Site) :
    moved z B ∈ clusters (shiftConfig z σ) ↔ B ∈ clusters σ := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b-z, (moved z).injective ?_⟩
    change (· + z) '' cluster σ (b-z) = _
    rwa [← cluster_shiftConfig, sub_add_cancel]
  · rintro ⟨b,rfl⟩
    exact ⟨b+z,cluster_shiftConfig z σ b⟩

private theorem label_sum_shift (z : Site) (σ : Config) (P Q : Set Site → Prop)
    (hp : ∀ B, Q (moved z B) ↔ P B) (F G : Set Site → ℝ≥0∞)
    (h : ∀ B, G (moved z B) = F B) :
    (∑' B : {B : Set Site // B ∈ clusters (shiftConfig z σ) ∧ Q B}, G B) =
      ∑' B : {B : Set Site // B ∈ clusters σ ∧ P B}, F B := by
  let e := (moved z).subtypeEquiv (p := fun B => B ∈ clusters σ ∧ P B)
    (q := fun B => B ∈ clusters (shiftConfig z σ) ∧ Q B) (fun B => by rw [mem_moved_clusters,hp])
  rw [← e.tsum_eq]
  exact tsum_congr fun B => h B

theorem pair_shift (z x : Site) (D : Set Site) (ω σ : Config)
    (F : Config → Set Site → Set Site → ℝ≥0∞)
    (h : ∀ A B, F (shiftConfig z ω) (moved z A) (moved z B) = F ω A B) :
    pairSum (moved z D) (shiftConfig z ω) (shiftConfig z σ) (x+z) F = pairSum D ω σ x F := by
  unfold pairSum
  rw [cluster_shiftConfig]
  dsimp only
  rw [show size ((·+z) '' cluster σ x) = size (cluster σ x) from
    congrArg ENat.toENNReal ((add_left_injective z).encard_image _)]
  apply congrArg (· / size (cluster σ x))
  apply label_sum_shift z σ (fun B => B ≠ cluster σ x ∧ B ⊆ D)
    (fun B => B ≠ moved z (cluster σ x) ∧ B ⊆ moved z D) _ _ _ (h _)
  intro B
  exact and_congr (not_congr (moved z).injective.eq_iff) (Set.image_subset_image_iff (Equiv.addRight z).injective)

theorem three_shift (z x : Site) (D : Set Site) (ω σ : Config)
    (F : Config → Set Site → Set Site → Set Site → ℝ≥0∞)
    (h : ∀ A B C, F (shiftConfig z ω) (moved z A) (moved z B) (moved z C) = F ω A B C) :
    threeSum (moved z D) (shiftConfig z ω) (shiftConfig z σ) (x+z) F = threeSum D ω σ x F := by
  let A := cluster σ x
  unfold threeSum
  rw [cluster_shiftConfig]
  dsimp only
  rw [show size ((·+z) '' A) = size A from congrArg ENat.toENNReal ((add_left_injective z).encard_image _)]
  apply congrArg (· / size A)
  let G (D : Set Site) (η τ : Config) (A B : Set Site) :=
    ∑' C : {C : Set Site // C ∈ clusters τ ∧ C ≠ A ∧ C ≠ B ∧ C ⊆ D}, F η A B C
  refine label_sum_shift z σ (fun B => B ≠ A ∧ B ⊆ D)
    (fun B => B ≠ moved z A ∧ B ⊆ moved z D) ?_ (G D ω σ A)
    (G (moved z D) (shiftConfig z ω) (shiftConfig z σ) (moved z A)) ?_
  · intro B
    exact and_congr (not_congr (moved z).injective.eq_iff) (Set.image_subset_image_iff (Equiv.addRight z).injective)
  · intro B
    apply label_sum_shift z σ (fun C => C ≠ A ∧ C ≠ B ∧ C ⊆ D)
      (fun C => C ≠ moved z A ∧ C ≠ moved z B ∧ C ⊆ moved z D) _ _ _ (h A B)
    intro C
    exact and_congr (not_congr (moved z).injective.eq_iff)
      (and_congr (not_congr (moved z).injective.eq_iff) (Set.image_subset_image_iff (Equiv.addRight z).injective))

open PercLib.Probability

noncomputable abbrev thresh (L : ℕ) (s : ℝ) := 1 - Real.exp (-(s * entryJ L))

noncomputable abbrev thin (η : Config) (v : Set Bond) := (openSetEquiv Bond).symm ((openSetEquiv Bond η) ∩ v)

theorem thin_measurable : Measurable (fun p : Config × Set Bond => thin p.1 p.2) :=
  (openSetEquiv Bond).symm.measurable.comp (((openSetEquiv Bond).measurable.comp measurable_fst).inter measurable_snd)

theorem thin_le (η : Config) (v : Set Bond) : thin η v ≤ η := by
  intro e
  apply Bool.le_iff_imp.mpr
  rw [← mem_openSetEquiv, ← mem_openSetEquiv,thin,MeasurableEquiv.apply_symm_apply]
  exact And.left

theorem parameter_curve {L : ℕ} (hL : 1 ≤ L) (y c : ℝ≥0) (hyc : (y : ℝ) < c) :
    ∃ q w : ℝ → ℝ, (∀ t, HasDerivAt q (w t) t) ∧ Continuous w ∧
    ∀ t ∈ Icc (y : ℝ) c, q t ∈ unitInterval ∧ thresh L (↑(c-y : ℝ≥0)) * q t = thresh L (↑(t.toNNReal-y : ℝ≥0)) := by
  let S := Icc (y : ℝ) c
  let C := thresh L ((c : ℝ)-y)
  have hC : 0 < C := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos
    (sub_pos.mpr hyc) (entryJ_pos hL))))
  let q (t : ℝ) := thresh L (t-y)/C
  let w (t : ℝ) := Real.exp (-((t-y)*entryJ L)) * entryJ L / C
  have hq (t : ℝ) : HasDerivAt q (w t) t := by
    have hd := ((((hasDerivAt_id t).sub_const (y : ℝ)).mul_const (entryJ L)).neg.exp.const_sub 1).div_const C
    convert hd using 1 <;> simp [q,w,thresh]
  have hqm {t : ℝ} (ht : t ∈ S) : q t ∈ unitInterval :=
    ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (sub_nonneg.mpr ht.1) (entryJ_pos hL).le)))) hC.le,
     (div_le_one hC).mpr (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
       (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 _) (entryJ_pos hL).le))) _)⟩
  refine ⟨q,w,hq,by dsimp [w]; fun_prop,fun t ht => ⟨hqm ht,?_⟩⟩
  have ht0 := Real.coe_toNNReal _ (y.coe_nonneg.trans ht.1)
  have hyt : y ≤ t.toNNReal := by change (y : ℝ) ≤ (t.toNNReal : ℝ); rw [ht0]; exact ht.1
  rw [NNReal.coe_sub (show y ≤ c from hyc.le),NNReal.coe_sub hyt,ht0]
  exact mul_div_cancel₀ _ hC.ne'

theorem thin_law (L : ℕ) (c s : ℝ≥0) (q : unitInterval) (h : thresh L c * q = thresh L s) :
    MeasurePreserving (fun p : Config × Set Bond => thin p.1 p.2)
      ((percolationMeasure L c).prod (prodBernoulli fun _ : Bond => q)) (percolationMeasure L s) := by
  let e := openSetEquiv Bond
  have hm (t : ℝ≥0) : MeasurePreserving e (percolationMeasure L t) (prodBernoulli (percolationProfile L t)) :=
    ⟨e.measurable,map_openSetEquiv_bernoulliPi _⟩
  have hp : (fun i => percolationProfile L c i * q) = percolationProfile L s := by
    funext i
    apply Subtype.ext
    change (1 - Real.exp (-((c : ℝ) * bondRate L i))) * q = 1 - Real.exp (-((s : ℝ) * bondRate L i))
    obtain h0|hJ := Auxiliary218.bondRate_cases L i
    · simp [h0]
    · simpa only [hJ] using h
  have hinter : MeasurePreserving (fun p : Set Bond × Set Bond => p.1 ∩ p.2)
      ((prodBernoulli (percolationProfile L c)).prod (prodBernoulli fun _ : Bond => q))
      (prodBernoulli (percolationProfile L s)) :=
    ⟨measurable_fst.inter measurable_snd,(prodBernoulli_prod_map_inter _ _).trans (congrArg _ hp)⟩
  exact ((hm s).symm e).comp (hinter.comp ((hm c).prod (MeasurePreserving.id _)))

theorem thin_joint (L : ℕ) (y c t : ℝ≥0) (q : unitInterval)
    (h : thresh L (↑(c-y : ℝ≥0)) * q = thresh L (↑(t-y : ℝ≥0))) :
    MeasurePreserving (fun p : ClockPair × Set Bond => (p.1.1,thin p.1.2 p.2))
      ((joint L y c).prod (prodBernoulli fun _ : Bond => q)) (joint L y t) :=
  ((MeasurePreserving.id (percolationMeasure L y)).prod (thin_law L _ _ q h)).comp
    (measurePreserving_prodAssoc _ _ _)

open PercLib.Probability.FiniteProfile

noncomputable abbrev polynomial (E : Finset Bond) (F : Set Bond → ℝ) (t : ℝ) :=
  expectation (fun _ : E => t) (fun v => F (Subtype.val '' toSet v))

theorem polynomial_eq (E : Finset Bond) (F : Set Bond → ℝ) (q : unitInterval)
    (hF : ∀ v, F (v ∩ E) = F v) :
    polynomial E F q = ∫ v, F v ∂prodBernoulli (fun _ : Bond => q) := by
  let g (v : Set E) := F (Subtype.val '' v)
  rw [show polynomial E F q = ∫ v, g v ∂prodBernoulli (fun _ : E => q) from
    (integral_prodBernoulli_eq_expectation _ g).symm, ← prodBernoulli_map_restrict (fun _ : Bond => q) E,
    integral_map (measurable_preimage_set _).aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [g]
  rw [Set.image_preimage_eq_inter_range,Subtype.range_coe_subtype]
  exact hF v

theorem polynomial_bound (E : Finset Bond) (F : Set Bond → ℝ) (t : unitInterval) (M : ℝ)
    (hF : ∀ v, |F v| ≤ M) : |deriv (polynomial E F) t| ≤ E.card * (2*M) := by
  let f := fun v : E → Bool => F (Subtype.val '' toSet v)
  rw [(expectation_homogeneous_hasDerivAt (t : ℝ) f).deriv]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _e : E, 2*M := Finset.sum_le_sum fun e _ => ?_
       _ = _ := by simp
  apply abs_le.mpr
  have h (v : E → Bool) : |difference e f v| ≤ 2*M :=
    (abs_sub _ _).trans ((add_le_add (hF _) (hF _)).trans_eq (two_mul M).symm)
  constructor
  · simpa only [expectation_const] using expectation_mono (fun _ : E => t.2) (fun v => (abs_le.mp (h v)).1)
  · simpa only [expectation_const] using expectation_mono (fun _ : E => t.2) (fun v => (abs_le.mp (h v)).2)

end Z6.Auxiliary839
