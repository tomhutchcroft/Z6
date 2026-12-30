module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Bridge.Critical
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-!
# `B ≥ β` below criticality

Conditional proof from the score derivative and variance. The exploration is the cluster of the
origin in the free box of radius `n` (a single `β`-independent rule that always stops within the
number of box bonds). Its mean size increases to `χ`; Cauchy-Schwarz with the score gives a
Lipschitz bound on the box means, which passes to `χ` (analytic below criticality).
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary816

/-! ### The box exploration -/

private noncomputable def cfgN (n : ℕ) (ω : Bond → Bool) (e : Bond) : Bool :=
  open Classical in if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false

private def Bset (n : ℕ) : Set Bond := {e | ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ)}

private def vbox (n : ℕ) : Finset (Fin 6 → ℤ) :=
  Finset.Icc (fun _ => -(n : ℤ)) fun _ => (n : ℤ)

private theorem mem_vbox {n : ℕ} {a : Fin 6 → ℤ} : a ∈ vbox n ↔ ∀ i, |a i| ≤ (n : ℤ) := by
  simp only [vbox, Finset.mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private theorem bset_finite (n : ℕ) : (Bset n).Finite := by
  have hF : (((vbox n ×ˢ vbox n : Finset _) : Set ((Fin 6 → ℤ) × (Fin 6 → ℤ))).image
      fun p => (s(p.1, p.2) : Sym2 (Fin 6 → ℤ))).Finite :=
    (Finset.finite_toSet _).image _
  refine (hF.preimage (Subtype.val_injective.injOn)).subset ?_
  rintro ⟨z, hz⟩ he
  induction z using Sym2.ind with
  | _ a b =>
    refine ⟨(a, b), ?_, rfl⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_vbox]
    exact ⟨he a (Sym2.mem_mk_left a b), he b (Sym2.mem_mk_right a b)⟩

private def discT (T : List (Bond × Bool)) : Set (Fin 6 → ℤ) :=
  insert 0 {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

private def Cand (n : ℕ) (T : List (Bond × Bool)) (e : Bond) : Prop :=
  e ∈ Bset n ∧ e ∉ T.map Prod.fst ∧
    ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ discT T ∧ b ∉ discT T

private noncomputable def nxt (n : ℕ) (T : List (Bond × Bool)) : Option Bond :=
  open Classical in if h : ∃ e, Cand n T e then some h.choose else none

private noncomputable def stp (n : ℕ) (ω : Bond → Bool) (T : List (Bond × Bool)) : List (Bond × Bool) :=
  (nxt n T).elim T fun e => T ++ [(e, ω e)]

private theorem nxt_some {n : ℕ} {T : List (Bond × Bool)} {e : Bond} (h : nxt n T = some e) :
    Cand n T e := by
  unfold nxt at h
  split_ifs at h with hc
  rw [Option.some.injEq] at h
  subst h
  exact hc.choose_spec

private theorem cfgN_true {n : ℕ} {ω : Bond → Bool} {e : Bond} (h : cfgN n ω e = true) :
    (∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ)) ∧ ω e = true := by
  unfold cfgN at h
  split_ifs at h with hc
  exact ⟨hc, h⟩

private theorem cfgN_of {n : ℕ} {ω : Bond → Bool} {e : Bond} (hb : e ∈ Bset n)
    (h : ω e = true) : cfgN n ω e = true := by
  have hb' : ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) := hb
  unfold cfgN
  split_ifs
  exact h

private def Inv (n : ℕ) (ω : Bond → Bool) (m : ℕ) (T : List (Bond × Bool)) : Prop :=
  (T.map Prod.fst).Nodup ∧ (∀ p ∈ T, p.1 ∈ Bset n ∧ p.2 = ω p.1) ∧
  (∀ v ∈ discT T, v ∈ cluster (cfgN n ω) 0) ∧ (T.length = m ∨ nxt n T = none)

private theorem step_cluster {n : ℕ} {ω : Bond → Bool} {e : Bond} {a b : Fin 6 → ℤ}
    (he : e.1 = s(a, b)) (hb : e ∈ Bset n) (ho : ω e = true)
    (ha : a ∈ cluster (cfgN n ω) 0) : b ∈ cluster (cfgN n ω) 0 := by
  have hne : a ≠ b := fun h => e.2 (he ▸ Sym2.mk_isDiag_iff.2 h)
  have hee : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = e := Subtype.ext he.symm
  exact Relation.ReflTransGen.tail ha ⟨hne, by rw [hee]; exact cfgN_of hb ho⟩

private theorem inv_run (n : ℕ) (ω : Bond → Bool) (m : ℕ) :
    Inv n ω m ((stp n ω)^[m] []) := by
  induction m with
  | zero => exact ⟨by simp, by simp, by
      intro v hv
      rcases hv with rfl | ⟨p, hp, _⟩
      · exact Relation.ReflTransGen.refl
      · simp at hp, Or.inl rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize (stp n ω)^[m] [] = T at ih ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ih
    show Inv n ω (m + 1) ((nxt n T).elim T fun e => T ++ [(e, ω e)])
    cases hT : nxt n T with
    | none => exact ⟨h1, h2, h3, Or.inr hT⟩
    | some e =>
      obtain ⟨heB, hef, a, b, hab, ha, hb⟩ := nxt_some hT
      change Inv n ω (m + 1) (T ++ [(e, ω e)])
      have hlen : T.length = m := h4.resolve_right (by simp [hT])
      refine ⟨?_, ?_, ?_, Or.inl (by simp [hlen])⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨h1, by simp, by
          intro x hx y hy hxy
          have hye : y = e := by simpa using hy
          exact hef (hxy.trans hye ▸ hx)⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact h2 p hp
        · have : p = (e, ω e) := by simpa using hp
          subst this
          exact ⟨heB, rfl⟩
      · intro v hv
        rcases hv with rfl | ⟨p, hp, hpt, hvp⟩
        · exact Relation.ReflTransGen.refl
        · rcases List.mem_append.1 hp with hp | hp
          · exact h3 v (Or.inr ⟨p, hp, hpt, hvp⟩)
          · have : p = (e, ω e) := by simpa using hp
            subst this
            have ho : ω e = true := hpt
            have haK := h3 a ha
            have hv' : v ∈ s(a, b) := hab ▸ hvp
            rcases Sym2.mem_iff.1 hv' with rfl | rfl
            · exact haK
            · exact step_cluster hab heB ho haK

private noncomputable def Nn (n : ℕ) : ℕ := (bset_finite n).toFinset.card

private theorem stop (n : ℕ) (ω : Bond → Bool) : nxt n ((stp n ω)^[Nn n] []) = none := by
  obtain ⟨h1, h2, -, h4⟩ := inv_run n ω (Nn n)
  generalize (stp n ω)^[Nn n] [] = T at h1 h2 h4 ⊢
  rcases h4 with hlen | h
  swap
  · exact h
  by_contra hne
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨heB, hef, -⟩ := nxt_some he
  have hsub : insert e (T.map Prod.fst).toFinset ⊆ (bset_finite n).toFinset := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (bset_finite n).mem_toFinset.2 heB
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact (bset_finite n).mem_toFinset.2 (h2 p hp).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hef), List.toFinset_card_of_nodup h1,
    List.length_map, hlen] at hc
  have hN : Nn n = (bset_finite n).toFinset.card := rfl
  omega

private theorem nxt_ne_none {n : ℕ} {T : List (Bond × Bool)} {e : Bond} (h : Cand n T e) :
    nxt n T ≠ none := by
  have hx : ∃ e, Cand n T e := ⟨e, h⟩
  simp [nxt, hx]

private theorem disc_eq (n : ℕ) (ω : Bond → Bool) :
    discT ((stp n ω)^[Nn n] []) = cluster (cfgN n ω) 0 := by
  have hstop := stop n ω
  obtain ⟨h1, h2, h3, h4⟩ := inv_run n ω (Nn n)
  generalize (stp n ω)^[Nn n] [] = T at *
  apply Set.Subset.antisymm h3
  intro y hy
  induction hy with
  | refl => exact Set.mem_insert _ _
  | @tail x z hx hstep ih =>
    obtain ⟨hne, ho⟩ := hstep
    by_contra hz
    obtain ⟨hb, hoo⟩ := cfgN_true ho
    have hcand : Cand n T ⟨s(x, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
      refine ⟨hb, ?_, x, z, rfl, ih, hz⟩
      intro hmem
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
      apply hz
      refine Or.inr ⟨p, hp, ?_, ?_⟩
      · rw [(h2 p hp).2, hpe]; exact hoo
      · rw [hpe]; exact Sym2.mem_mk_right x z
    exact nxt_ne_none hcand hstop

private theorem cluster_mono {f g : Bond → Bool} (h : ∀ e, f e = true → g e = true)
    {y : Fin 6 → ℤ} (hy : y ∈ cluster f 0) : y ∈ cluster g 0 :=
  Relation.ReflTransGen.mono (fun _ _ hab => ⟨hab.1, h _ hab.2⟩) _ _ hy

private theorem cfgN_le (n : ℕ) (ω : Bond → Bool) : ∀ e, cfgN n ω e = true → ω e = true :=
  fun _ h => (cfgN_true h).2

private theorem cfgN_succ (n : ℕ) (ω : Bond → Bool) :
    ∀ e, cfgN n ω e = true → cfgN (n + 1) ω e = true := by
  intro e h
  obtain ⟨hb, ho⟩ := cfgN_true h
  exact cfgN_of (fun a ha i => (hb a ha i).trans (by push_cast; omega)) ho

private theorem cluster_sub_vbox {n : ℕ} {ω : Bond → Bool} {y : Fin 6 → ℤ}
    (hy : y ∈ cluster (cfgN n ω) 0) : y ∈ vbox n := by
  induction hy with
  | refl => exact mem_vbox.2 fun i => by simp
  | @tail x z hx hstep ih =>
    obtain ⟨hne, ho⟩ := hstep
    exact mem_vbox.2 fun i => (cfgN_true ho).1 z (Sym2.mem_mk_right x z) i

private theorem cluster_iUnion {ω : Bond → Bool} {y : Fin 6 → ℤ} (hy : y ∈ cluster ω 0) :
    ∃ n : ℕ, y ∈ cluster (cfgN n ω) 0 := by
  induction hy with
  | refl => exact ⟨0, Relation.ReflTransGen.refl⟩
  | @tail x z hx hstep ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨hne, ho⟩ := hstep
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i, |x i| ≤ (M : ℤ) ∧ |z i| ≤ (M : ℤ) := by
      refine ⟨∑ i, ((|x i|).toNat + (|z i|).toNat), fun i => ?_⟩
      have h1 : (|x i|).toNat ≤ ∑ j, ((|x j|).toNat + (|z j|).toNat) :=
        (Nat.le_add_right _ _).trans
          (Finset.single_le_sum (f := fun j => (|x j|).toNat + (|z j|).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have h2 : (|z i|).toNat ≤ ∑ j, ((|x j|).toNat + (|z j|).toNat) :=
        (Nat.le_add_left _ _).trans
          (Finset.single_le_sum (f := fun j => (|x j|).toNat + (|z j|).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact ⟨by have := Int.self_le_toNat |x i|; omega, by have := Int.self_le_toNat |z i|; omega⟩
    have hmono : ∀ k m, k ≤ m → ∀ v ∈ cluster (cfgN k ω) 0, v ∈ cluster (cfgN m ω) 0 := by
      intro k m hkm
      induction hkm with
      | refl => exact fun v hv => hv
      | step _ ih => exact fun v hv => cluster_mono (cfgN_succ _ ω) (ih v hv)
    refine ⟨max n M, ?_⟩
    have hx' := hmono n (max n M) (le_max_left _ _) x hn
    refine Relation.ReflTransGen.tail hx' ⟨hne, ?_⟩
    have hb : (⟨s(x, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ∈ Bset (max n M) := by
      intro a ha i
      have hM' : (M : ℤ) ≤ ((max n M : ℕ) : ℤ) := by exact_mod_cast le_max_right _ _
      rcases Sym2.mem_iff.1 ha with rfl | rfl
      · exact (hM i).1.trans hM'
      · exact (hM i).2.trans hM'
    exact cfgN_of hb ho

/-! ### Integrals of transcript functions -/

private theorem integrable_run (L : ℕ) (β : ℝ≥0) (nx : List (Bond × Bool) → Option Bond)
    (G : List (Bond × Bool) → ℝ) (m : ℕ) (T : List (Bond × Bool)) :
    Integrable (fun ω : Bond → Bool =>
      G ((fun S : List (Bond × Bool) => (nx S).elim S fun e => S ++ [(e, ω e)])^[m] T))
      (percolationMeasure L β) := by
  induction m generalizing T with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    cases he : nx T with
    | none => simpa [he] using ih T
    | some e =>
      let E : Set (Bond → Bool) := {ω | ω e = true}
      have hm : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply e) measurable_const
      classical
      have h := Integrable.piecewise hm.nullMeasurableSet
        (ih (T ++ [(e, true)])).integrableOn (ih (T ++ [(e, false)])).integrableOn
      convert h using 1
      funext ω
      cases hb : ω e <;> simp [E, piecewise, hb]

private theorem cs_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable (fun ω => f ω ^ 2) μ) (hg : Integrable (fun ω => g ω ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
  have hq : ∀ t : ℝ, 0 ≤ (∫ ω, f ω ^ 2 ∂μ) * (t * t) + (2 * ∫ ω, f ω * g ω ∂μ) * t +
      ∫ ω, g ω ^ 2 ∂μ := by
    intro t
    have h : ∫ ω, (t * f ω + g ω) ^ 2 ∂μ =
        (∫ ω, f ω ^ 2 ∂μ) * (t * t) + (2 * ∫ ω, f ω * g ω ∂μ) * t + ∫ ω, g ω ^ 2 ∂μ := by
      have : (fun ω => (t * f ω + g ω) ^ 2) =
          fun ω => (t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω)) + g ω ^ 2 := by
        funext ω; ring
      have A : Integrable (fun ω => t ^ 2 * f ω ^ 2) μ := hf.const_mul _
      have B : Integrable (fun ω => 2 * t * (f ω * g ω)) μ := hfg.const_mul _
      have AB : Integrable (fun ω => t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω)) μ := A.add B
      rw [this, integral_add AB hg, integral_add A B, integral_const_mul, integral_const_mul]
      ring
    rw [← h]
    exact integral_nonneg fun ω => sq_nonneg _
  have := discrim_le_zero hq
  simp only [discrim] at this
  nlinarith

/-! ### The box means -/

private noncomputable def yN (n : ℕ) (ω : Bond → Bool) : ℝ := ((cluster (cfgN n ω) 0).ncard : ℝ)

private noncomputable def Yfun (n : ℕ) (T : List (Bond × Bool)) : ℝ :=
  ((discT T ∩ ((vbox n : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))).ncard : ℝ)

private theorem Kn_finite (n : ℕ) (ω : Bond → Bool) : (cluster (cfgN n ω) 0).Finite :=
  (vbox n).finite_toSet.subset fun _ hy => cluster_sub_vbox hy

private theorem yN_eq (n : ℕ) (ω : Bond → Bool) : yN n ω = Yfun n ((stp n ω)^[Nn n] []) := by
  rw [yN, Yfun, disc_eq]
  congr 2
  exact (Set.inter_eq_left.2 fun y hy => cluster_sub_vbox hy).symm

private theorem yN_nonneg (n : ℕ) (ω : Bond → Bool) : 0 ≤ yN n ω := Nat.cast_nonneg _

private theorem ofReal_yN (n : ℕ) (ω : Bond → Bool) :
    ENNReal.ofReal (yN n ω) = ((cluster (cfgN n ω) 0).encard : ℝ≥0∞) := by
  rw [yN, ← (Kn_finite n ω).cast_ncard_eq]
  simp

private theorem encard_le (n : ℕ) (ω : Bond → Bool) :
    ((cluster (cfgN n ω) 0).encard : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) :=
  ENat.toENNReal_le.2 (Set.encard_le_encard fun _ hy => cluster_mono (cfgN_le n ω) hy)

private theorem integrable_gen (L : ℕ) (β : ℝ≥0) (n : ℕ) (G : List (Bond × Bool) → ℝ) :
    Integrable (fun ω : Bond → Bool => G ((stp n ω)^[Nn n] [])) (percolationMeasure L β) :=
  integrable_run L β (nxt n) G (Nn n) []

private theorem integrable_yN (L : ℕ) (β : ℝ≥0) (n : ℕ) :
    Integrable (yN n) (percolationMeasure L β) := by
  have := integrable_gen L β n (Yfun n)
  simpa only [← yN_eq] using this

private theorem tendsto_encard (ω : Bond → Bool) :
    Tendsto (fun n : ℕ => ((cluster (cfgN n ω) 0).encard : ℝ≥0∞)) atTop
      (𝓝 ((cluster ω 0).encard : ℝ≥0∞)) := by
  have hmono : Monotone fun n : ℕ => cluster (cfgN n ω) 0 :=
    monotone_nat_of_le_succ fun n y hy => cluster_mono (cfgN_succ n ω) hy
  have hU : (⋃ n : ℕ, cluster (cfgN n ω) 0) = cluster ω 0 := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
      exact cluster_mono (cfgN_le n ω) hn
    · intro hy
      obtain ⟨n, hn⟩ := cluster_iUnion hy
      exact Set.mem_iUnion.2 ⟨n, hn⟩
  have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := Measure.count) hmono
  rw [hU] at h
  have hm : ∀ s : Set (Fin 6 → ℤ), MeasurableSet s := fun s => (Set.to_countable s).measurableSet
  simpa [Function.comp_def, Measure.count_apply (hm _)] using h

private theorem integral_yN_eq (L : ℕ) (β : ℝ≥0) (n : ℕ) :
    ∫ ω, yN n ω ∂percolationMeasure L β =
      (∫⁻ ω, ((cluster (cfgN n ω) 0).encard : ℝ≥0∞) ∂percolationMeasure L β).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (yN_nonneg n))
    (integrable_yN L β n).aestronglyMeasurable]
  simp only [ofReal_yN]

private theorem integral_yN_le (L : ℕ) {β : ℝ≥0} (hχ : susceptibility L β < ⊤) (n : ℕ) :
    ∫ ω, yN n ω ∂percolationMeasure L β ≤ (susceptibility L β).toReal := by
  rw [integral_yN_eq]
  exact ENNReal.toReal_mono hχ.ne (lintegral_mono fun ω => encard_le n ω)

private theorem integral_yN_sq_le (L : ℕ) {β : ℝ≥0} (hm : volumeSecondMoment L β < ⊤) (n : ℕ) :
    ∫ ω, yN n ω ^ 2 ∂percolationMeasure L β ≤ (volumeSecondMoment L β).toReal := by
  have hint : Integrable (fun ω => yN n ω ^ 2) (percolationMeasure L β) := by
    have := integrable_gen L β n (fun T => Yfun n T ^ 2)
    simpa only [← yN_eq] using this
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    hint.aestronglyMeasurable]
  refine ENNReal.toReal_mono hm.ne (lintegral_mono fun ω => ?_)
  rw [ENNReal.ofReal_pow (yN_nonneg n ω), ofReal_yN]
  exact pow_le_pow_left₀ zero_le (encard_le n ω) 2

private theorem tendsto_integral_yN (L : ℕ) {β : ℝ≥0} (hχ : susceptibility L β < ⊤) :
    Tendsto (fun n : ℕ => ∫ ω, yN n ω ∂percolationMeasure L β) atTop
      (𝓝 (susceptibility L β).toReal) := by
  have h := lintegral_tendsto_of_tendsto_of_monotone
    (μ := percolationMeasure L β)
    (f := fun (n : ℕ) (ω : Bond → Bool) => ((cluster (cfgN n ω) 0).encard : ℝ≥0∞))
    (F := fun ω => ((cluster ω 0).encard : ℝ≥0∞))
    (fun n => by
      have : (fun ω : Bond → Bool => ((cluster (cfgN n ω) 0).encard : ℝ≥0∞)) =
          fun ω => ENNReal.ofReal (yN n ω) := funext fun ω => (ofReal_yN n ω).symm
      rw [this]
      exact (integrable_yN L β n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun ω => monotone_nat_of_le_succ fun n =>
      ENat.toENNReal_le.2 (Set.encard_le_encard fun _ hy => cluster_mono (cfgN_succ n ω) hy))
    (Filter.Eventually.of_forall tendsto_encard)
  have h2 := (ENNReal.tendsto_toReal hχ.ne).comp h
  simpa only [Function.comp_def, ← integral_yN_eq] using h2

/-! ### Analyticity of the moments below criticality -/

private noncomputable def m2R (L : ℕ) (b : ℝ) : ℝ := (volumeSecondMoment L b.toNNReal).toReal

private theorem chiR_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ 1
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  simp only [pow_one]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

private theorem m2R_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    m2R L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ 2
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  have hfin : volumeSecondMoment L b.toNNReal < ⊤ := volumeSecondMoment_lt_top hb
  have hχ : PercLib.Percolation.Bond.chi
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0 ≠ ⊤ := by
    rw [← Bridge.susceptibility_eq_chi]
    exact (susceptibility_lt_top hb).ne
  have hm : Measurable fun ω : PercLib.Percolation.Bond.Config (Fin 6 → ℤ) =>
      ((PercLib.Percolation.Bond.cluster ω 0).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (PercLib.Percolation.Bond.measurable_cluster 0)
  have hfin_ae : ∀ᵐ ω ∂PercLib.Percolation.Bond.law
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal),
      (PercLib.Percolation.Bond.cluster ω 0).Finite := by
    rw [ae_iff]
    exact PercLib.Percolation.Bond.law_cluster_infinite_eq_zero_of_chi_ne_top _ 0 hχ
  have hv := Bridge.volumeSecondMoment_eq L b.toNNReal
  have hlt : ∀ᵐ ω ∂PercLib.Percolation.Bond.law
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal),
      ((PercLib.Percolation.Bond.cluster ω 0).encard : ℝ≥0∞) ^ 2 < ⊤ :=
    ae_lt_top (hm.pow_const 2) (by rw [← hv]; exact hfin.ne)
  rw [m2R, hv, ← integral_toReal (hm.pow_const 2).aemeasurable hlt]
  apply integral_congr_ae
  filter_upwards [hfin_ae] with ω hω
  rw [ENNReal.toReal_pow, hω.encard_eq_coe]
  simp [Set.ncard_def]

private theorem analytic_mom (L : ℕ) (k : ℕ) :
    AnalyticOnNhd ℝ (fun b : ℝ => ∫ ω,
        ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ k
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal))
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  have heq : {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} = {b : ℝ | 0 < b ∧
      (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
        (Bridge.boxKernel L) 0} := by
    ext b
    simp only [Set.mem_ofPred_eq, ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
    rfl
  rw [heq]
  exact PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ) k

private theorem analytic_chiR (L : ℕ) :
    AnalyticOnNhd ℝ (chiReal L) {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} :=
  (analytic_mom L 1).congr
    (isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const))
    (fun _ hb => (chiR_eq hb.2).symm)

private theorem analytic_m2R (L : ℕ) :
    AnalyticOnNhd ℝ (m2R L) {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} :=
  (analytic_mom L 2).congr
    (isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const))
    (fun _ hb => (m2R_eq hb.2).symm)

/-! ### From the box bounds to `χ` -/

private theorem yN_ge_one (n : ℕ) (ω : Bond → Bool) : 1 ≤ yN n ω := by
  have : 0 < (cluster (cfgN n ω) 0).ncard :=
    (Set.ncard_pos (Kn_finite n ω)).2 ⟨0, Relation.ReflTransGen.refl⟩
  show (1 : ℝ) ≤ ((cluster (cfgN n ω) 0).ncard : ℝ)
  exact_mod_cast this

private theorem integral_yN_sub_one_le (L : ℕ) {β : ℝ≥0} (hχ : susceptibility L β < ⊤) (n : ℕ) :
    0 ≤ ∫ ω, (yN n ω - 1) ∂percolationMeasure L β ∧
    ∫ ω, (yN n ω - 1) ∂percolationMeasure L β ≤ (susceptibility L β).toReal := by
  have hi := integrable_yN L β n
  have h : ∫ ω, (yN n ω - 1) ∂percolationMeasure L β =
      ∫ ω, yN n ω ∂percolationMeasure L β - 1 := by
    rw [integral_sub hi (integrable_const _)]
    simp
  refine ⟨integral_nonneg fun ω => sub_nonneg.2 (yN_ge_one n ω), ?_⟩
  rw [h]
  linarith [integral_yN_le L hχ n]

private theorem deriv_sq_le (L : ℕ) {β : ℝ} (hβ0 : 0 < β)
    (hβ : ENNReal.ofReal β < criticalIntensity L)
    (per_n : ∀ (n : ℕ) (b : ℝ), 0 < b → ∃ d : ℝ,
      HasDerivAt (fun x : ℝ => ∫ ω, yN n ω ∂percolationMeasure L x.toNNReal) d b ∧
      d ^ 2 ≤ (∫ ω, yN n ω ^ 2 ∂percolationMeasure L b.toNNReal) *
        (b⁻¹ ^ 2 * ∫ ω, (yN n ω - 1) ∂percolationMeasure L b.toNNReal)) :
    deriv (chiReal L) β ^ 2 ≤ chiReal L β * m2R L β / β ^ 2 := by
  set U : Set ℝ := {b | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} with hU
  have hUo : IsOpen U :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hβU : β ∈ U := ⟨hβ0, hβ⟩
  have hcont : ContinuousAt (fun b => chiReal L b * m2R L b / b ^ 2) β :=
    (((analytic_chiR L β hβU).continuousAt.mul (analytic_m2R L β hβU).continuousAt)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hβ0.ne')
  have hdiff : DifferentiableAt ℝ (chiReal L) β := (analytic_chiR L β hβU).differentiableAt
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ b in 𝓝 β, b ∈ U ∧ chiReal L b * m2R L b / b ^ 2 <
      chiReal L β * m2R L β / β ^ 2 + ε :=
    Filter.Eventually.and (hUo.mem_nhds hβU : ∀ᶠ b in 𝓝 β, b ∈ U)
      (hcont.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hΦ0 : 0 ≤ chiReal L β * m2R L β / β ^ 2 := by
    have := chiReal_pos hβ
    have : 0 ≤ m2R L β := ENNReal.toReal_nonneg
    positivity
  set C : ℝ≥0 := (Real.sqrt (chiReal L β * m2R L β / β ^ 2 + ε)).toNNReal with hC
  have hCval : (C : ℝ) = Real.sqrt (chiReal L β * m2R L β / β ^ 2 + ε) :=
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hlip : ∀ n : ℕ, LipschitzOnWith C
      (fun x : ℝ => ∫ ω, yN n ω ∂percolationMeasure L x.toNNReal) (Metric.ball β δ) := by
    intro n
    choose! d hd using per_n n
    refine (convex_ball β δ).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := d) (fun x hx => (hd x (hball x hx).1.1).1.hasDerivWithinAt) fun x hx => ?_
    obtain ⟨⟨hx0, hxc⟩, hΦx⟩ := hball x hx
    have hχx : susceptibility L x.toNNReal < ⊤ := susceptibility_lt_top hxc
    have hmx : volumeSecondMoment L x.toNNReal < ⊤ := volumeSecondMoment_lt_top hxc
    have h1 := (hd x hx0).2
    have hA := integral_yN_sq_le L hmx n
    obtain ⟨hB0, hB⟩ := integral_yN_sub_one_le L hχx n
    have hA0 : 0 ≤ ∫ ω, yN n ω ^ 2 ∂percolationMeasure L x.toNNReal :=
      integral_nonneg fun ω => sq_nonneg _
    have hc0 : 0 ≤ x⁻¹ ^ 2 := by positivity
    have h2 : d x ^ 2 ≤ chiReal L x * m2R L x / x ^ 2 := by
      refine h1.trans ?_
      have : x⁻¹ ^ 2 * ∫ ω, (yN n ω - 1) ∂percolationMeasure L x.toNNReal ≤
          x⁻¹ ^ 2 * chiReal L x := mul_le_mul_of_nonneg_left hB hc0
      calc _ ≤ m2R L x * (x⁻¹ ^ 2 * chiReal L x) :=
            mul_le_mul hA this (mul_nonneg hc0 hB0) ENNReal.toReal_nonneg
        _ = _ := by field_simp
    have h3 : |d x| ≤ (C : ℝ) := by
      rw [hCval]
      exact Real.abs_le_sqrt (h2.trans hΦx.le)
    exact_mod_cast h3
  have hlipχ : LipschitzOnWith C (chiReal L) (Metric.ball β δ) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have tx := tendsto_integral_yN L (susceptibility_lt_top (hball x hx).1.2)
    have ty := tendsto_integral_yN L (susceptibility_lt_top (hball y hy).1.2)
    refine le_of_tendsto (tx.dist ty) (Filter.Eventually.of_forall fun n => ?_)
    exact (hlip n).dist_le_mul x hx y hy
  have hd := hdiff.hasDerivAt.le_of_lipschitzOn (Metric.ball_mem_nhds β hδ) hlipχ
  rw [hCval, Real.norm_eq_abs] at hd
  have := (Real.le_sqrt (abs_nonneg _) (by linarith)).1 hd
  rwa [sq_abs] at this

private noncomputable def scoreF (L : ℕ) (b : ℝ) (T : List (Bond × Bool)) : ℝ :=
  (T.map fun p => if p.2 = true then
      bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
        (1 - Real.exp (-(b * bondRate L p.1)))
    else -bondRate L p.1).sum

private theorem Yfun_bound (n : ℕ) (T : List (Bond × Bool)) :
    |Yfun n T| ≤ ((vbox n).card : ℝ) := by
  rw [Yfun, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right (Finset.finite_toSet _)).trans
    (Set.ncard_coe_finset (vbox n)).le

private theorem deriv_chiR_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ}
    (hβ0 : 0 < β) (hβ : ENNReal.ofReal β < criticalIntensity L) :
    0 < deriv (chiReal L) β := by
  have hdiag : ∀ x, Bridge.boxKernel L s(x, x) = 0 := by
    intro x
    rw [Bridge.boxKernel_mk, sub_self]
    have : interaction L 0 = 0 := by simp [interaction]
    simp [this]
  have hJ0 : Bridge.boxKernel L ≠ 0 := by
    intro h
    have h1 : Bridge.boxKernel L s(0, Pi.single 0 1) = 0 := by rw [h]; rfl
    rw [Bridge.boxKernel_mk, sub_zero] at h1
    have h3 := Foundations.interaction_single_pos hL
    rw [Real.toNNReal_eq_zero] at h1
    exact absurd h3 (not_lt.2 h1)
  have key := PercLib.Percolation.Bond.strictMonoOn_and_deriv_pos_toReal_chi_of_transitive
    (Bridge.boxKernel L) hdiag hJ0 (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ)
  have hfun : chiReal L = fun b : ℝ => (PercLib.Percolation.Bond.chi
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0).toReal := by
    funext b
    rw [chiReal, Bridge.susceptibility_eq_chi]
  rw [hfun]
  refine key.2 β ⟨hβ0, ?_⟩
  rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  simpa [ENNReal.ofReal] using hβ

end Auxiliary816

set_option linter.unusedVariables false in
/-- **`B ≥ β` below criticality.** -/
theorem beta_le_flowB_of_inputs
    (h_exploration_score_derivative : ∀ (L : ℕ) (r : Fin 6 → ℤ)
        (next : List (Bond × Bool) → Option Bond) (N : ℕ) (Y : List (Bond × Bool) → ℝ),
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
        (T.map fun p => if p.2 = true then
            bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
              (1 - Real.exp (-(b * bondRate L p.1)))
          else -bondRate L p.1).sum
      (∀ ω, next (run ω N) = none) →
      (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
      (∀ ω m e, next (run ω m) = some e →
        ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
      (∃ C, ∀ T, |Y T| ≤ C) →
      ∀ β : ℝ, 0 < β →
        HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
          (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
        ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0)
    (h_exploration_score_variance : ∀ (L : ℕ) (r : Fin 6 → ℤ)
        (next : List (Bond × Bool) → Option Bond) (N : ℕ),
      let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
        (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
      let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
        insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
      let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
        (T.map fun p => if p.2 = true then
            bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
              (1 - Real.exp (-(b * bondRate L p.1)))
          else -bondRate L p.1).sum
      (∀ ω, next (run ω N) = none) →
      (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
      (∀ ω m e, next (run ω m) = some e →
        ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
      ∀ β : ℝ, 0 < β →
        ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
          β⁻¹ ^ 2 * ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal)
    (h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
          cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
        (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
          susceptibility L β ≤ ENNReal.ofReal C ∧
          (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
          (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
                ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
              ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (β : ℝ) ≤ flowB L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  by_cases h0 : (β : ℝ) = 0
  · have : (0 : ℝ) ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) (flowG_nonneg hβ')
    linarith
  have hb : 0 < (β : ℝ) := lt_of_le_of_ne β.coe_nonneg (Ne.symm h0)
  have per_n : ∀ (n : ℕ) (b : ℝ), 0 < b → ∃ d : ℝ,
      HasDerivAt (fun x : ℝ => ∫ ω, Auxiliary816.yN n ω ∂percolationMeasure L x.toNNReal) d b ∧
      d ^ 2 ≤ (∫ ω, Auxiliary816.yN n ω ^ 2 ∂percolationMeasure L b.toNNReal) *
        (b⁻¹ ^ 2 * ∫ ω, (Auxiliary816.yN n ω - 1) ∂percolationMeasure L b.toNNReal) := by
    intro n b hb
    have hstop : ∀ ω, Auxiliary816.nxt n ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] []) = none := Auxiliary816.stop n
    have hfresh : ∀ ω m e, Auxiliary816.nxt n ((Auxiliary816.stp n ω)^[m] []) = some e →
        e ∉ ((Auxiliary816.stp n ω)^[m] []).map Prod.fst := fun ω m e h => (Auxiliary816.nxt_some h).2.1
    have hdisc : ∀ ω m e, Auxiliary816.nxt n ((Auxiliary816.stp n ω)^[m] []) = some e →
        ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ Auxiliary816.discT ((Auxiliary816.stp n ω)^[m] []) ∧
          b ∉ Auxiliary816.discT ((Auxiliary816.stp n ω)^[m] []) := fun ω m e h => (Auxiliary816.nxt_some h).2.2
    obtain ⟨hder, -⟩ := h_exploration_score_derivative L 0 (Auxiliary816.nxt n) (Auxiliary816.Nn n)
      (Auxiliary816.Yfun n) hstop hfresh hdisc ⟨_, Auxiliary816.Yfun_bound n⟩ b hb
    have hvar := h_exploration_score_variance L 0 (Auxiliary816.nxt n) (Auxiliary816.Nn n)
      hstop hfresh hdisc b hb
    have hder' : HasDerivAt (fun x : ℝ => ∫ ω, Auxiliary816.yN n ω ∂percolationMeasure L x.toNNReal)
        (∫ ω, Auxiliary816.Yfun n ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] []) *
          Auxiliary816.scoreF L b ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] []) ∂percolationMeasure L b.toNNReal) b := by
      have e1 : (fun x : ℝ => ∫ ω, Auxiliary816.yN n ω ∂percolationMeasure L x.toNNReal) =
          fun x : ℝ => ∫ ω, Auxiliary816.Yfun n ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] [])
            ∂percolationMeasure L x.toNNReal := by
        funext x
        congr 1
        funext ω
        exact Auxiliary816.yN_eq n ω
      rw [e1]
      exact hder
    have hvar' : ∫ ω, Auxiliary816.scoreF L b ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] []) ^ 2
        ∂percolationMeasure L b.toNNReal ≤
        b⁻¹ ^ 2 * ∫ ω, (Auxiliary816.yN n ω - 1) ∂percolationMeasure L b.toNNReal := by
      have e2 : (fun ω : Bond → Bool => (((Auxiliary816.discT ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] [])).ncard : ℝ)
          - 1)) = fun ω => Auxiliary816.yN n ω - 1 := by
        funext ω
        rw [Auxiliary816.disc_eq]
        rfl
      rw [← e2]
      exact hvar
    refine ⟨_, hder', ?_⟩
    have hcs := Auxiliary816.cs_integral (μ := percolationMeasure L b.toNNReal)
      (f := fun ω => Auxiliary816.Yfun n ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] []))
      (g := fun ω => Auxiliary816.scoreF L b ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] []))
      (Auxiliary816.integrable_gen L _ n fun T => Auxiliary816.Yfun n T ^ 2)
      (Auxiliary816.integrable_gen L _ n fun T => Auxiliary816.scoreF L b T ^ 2)
      (Auxiliary816.integrable_gen L _ n fun T => Auxiliary816.Yfun n T * Auxiliary816.scoreF L b T)
    have e3 : (fun ω : Bond → Bool => Auxiliary816.Yfun n ((Auxiliary816.stp n ω)^[Auxiliary816.Nn n] []) ^ 2) =
        fun ω => Auxiliary816.yN n ω ^ 2 := by
      funext ω
      rw [← Auxiliary816.yN_eq]
    rw [e3] at hcs
    have hA : 0 ≤ ∫ ω, Auxiliary816.yN n ω ^ 2 ∂percolationMeasure L b.toNNReal :=
      integral_nonneg fun ω => sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_left hvar' hA)
  have hd := Auxiliary816.deriv_sq_le L hb hβ' per_n
  have hGpos : 0 < flowG L β := by
    rw [flowG_eq_deriv L hb]
    have := Auxiliary816.deriv_chiR_pos hL hb hβ'
    have := chiReal_pos hβ'
    positivity
  have hχpos := chiReal_pos hβ'
  have hVpos := flowV_pos hβ'
  have hVeq : flowV L β = Auxiliary816.m2R L β / chiReal L β / chiReal L β ^ 2 := by
    rw [flowV_coe, chiReal_coe]
    simp [Auxiliary816.m2R]
  unfold flowB
  rw [le_div_iff₀ hGpos]
  refine (Real.le_sqrt (by positivity) hVpos.le).2 ?_
  rw [flowG_eq_deriv L hb, hVeq]
  set d := deriv (chiReal L) β
  set c := chiReal L β
  set m := Auxiliary816.m2R L β
  have hd' : d ^ 2 * (β : ℝ) ^ 2 ≤ c * m := (le_div_iff₀ (by positivity)).1 hd
  rw [mul_pow, div_pow, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hχpos 3, mul_le_mul_of_nonneg_right hd' (pow_pos hχpos 3).le]

end Z6
