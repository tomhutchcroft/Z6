module

public import Mathlib
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Finite-coordinate lemmas for ghost hitting

The stopped discovery count, the open-pivotal form of Russo's formula, and the centered score
bound used in the free-box proof.
-/

public section

open Classical
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary110

open ProbabilityTheory

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Marks := Site → Bool
abbrev Sample := Config × Marks
abbrev Transcript := List (Bond × Bool)

private noncomputable def extend {ι : Type*} (A : Set ι) (s : A → Bool) (i : ι) : Bool :=
  if hi : i ∈ A then s ⟨i, hi⟩ else false

private theorem extend_agrees {ι : Type*} (A : Set ι) (ω : ι → Bool) :
    EqOn (extend A fun i => ω i) ω A := by
  intro i hi
  simp [extend, hi]

private theorem measurable_extend {ι : Type*} (A : Set ι) : Measurable (extend A) := by
  apply measurable_pi_iff.2
  intro i
  by_cases hi : i ∈ A
  · simpa only [extend, hi, dite_true] using (measurable_pi_apply (⟨i, hi⟩ : A))
  · simp only [extend, hi, dite_false]
    exact measurable_const

theorem integrable_bounded {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    Integrable f ν := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨hf.aestronglyMeasurable, .of_bounded (ae_of_all _ fun x => by simpa using hC x)⟩

theorem finite_coordinates {ι κ E : Type*} [MeasurableSpace E]
    {A : Set ι} {B : Set κ} (hA : A.Finite) (hB : B.Finite)
    (f : (ι → Bool) × (κ → Bool) → E)
    (h : ∀ p q, EqOn p.1 q.1 A → EqOn p.2 q.2 B → f p = f q) :
    Measurable f ∧ (range f).Finite := by
  let := hA.fintype
  let := hB.fintype
  let r : (ι → Bool) × (κ → Bool) → (A → Bool) × (B → Bool) :=
    fun p => (fun i => p.1 i, fun i => p.2 i)
  let F : (A → Bool) × (B → Bool) → E := fun p => f (extend A p.1, extend B p.2)
  have heq : F ∘ r = f :=
    funext fun p => h _ _ (extend_agrees A p.1) (extend_agrees B p.2)
  rw [← heq]
  refine ⟨(.of_discrete : Measurable F).comp (by fun_prop), ?_⟩
  exact (finite_range F).subset (range_comp_subset_range _ _)

theorem bound_of_finite_range {α : Type*} {f : α → ℝ} (hf : (range f).Finite) :
    ∃ C, ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (hf.image abs).bddAbove
  exact ⟨C, fun x => hC ⟨f x, mem_range_self x, rfl⟩⟩

theorem measurable_if_mem {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) : Measurable (A.indicator (1 : α → ℝ)) :=
  measurable_one.indicator hA

theorem ncard_eq_sum_indicator {α : Type*} (F : Finset α) (A : Set α)
    (h : A ⊆ (F : Set α)) :
    (A.ncard : ℝ) = ∑ e ∈ F, A.indicator (1 : α → ℝ) e := by
  classical
  have hA : A = (F.filter (· ∈ A) : Set α) := by
    ext e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun he => ⟨h he, he⟩, And.right⟩
  simp only [indicator_apply, Pi.one_apply, ← Finset.sum_filter]
  calc
    (A.ncard : ℝ) = ((F.filter (· ∈ A) : Set α).ncard : ℝ) := congrArg (fun S : Set α => (S.ncard : ℝ)) hA
    _ = _ := by rw [Set.ncard_coe_finset]; simp

theorem integral_bond_sections_deriv {B : Set Site} (hB : B.Finite)
    (L : ℕ) (ν : Measure Marks) [IsFiniteMeasure ν]
    (F G : Sample → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFb : ∃ C, ∀ p, |F p| ≤ C) (hGb : ∃ C, ∀ p, |G p| ≤ C)
    (hFd : ∀ ω η θ, EqOn η θ B → F (ω, η) = F (ω, θ))
    (hGd : ∀ ω η θ, EqOn η θ B → G (ω, η) = G (ω, θ)) (β : ℝ)
    (hd : ∀ η, HasDerivAt (fun b : ℝ => ∫ ω, F (ω, η) ∂percolationMeasure L b.toNNReal)
      (∫ ω, G (ω, η) ∂percolationMeasure L β.toNNReal) β) :
    HasDerivAt (fun b : ℝ => ∫ p, F p ∂(percolationMeasure L b.toNNReal).prod ν)
      (∫ p, G p ∂(percolationMeasure L β.toNNReal).prod ν) β := by
  let := hB.fintype
  let r (η : Marks) (i : B) := η i
  have hr : Measurable r := by fun_prop
  let νr := ν.map r
  have : IsFiniteMeasure νr := Measure.isFiniteMeasure_map ν r
  have hs (H : Sample → ℝ) (hH : Measurable H) (hHb : ∃ C, ∀ p, |H p| ≤ C)
      (hHd : ∀ ω η θ, EqOn η θ B → H (ω, η) = H (ω, θ)) (b : ℝ≥0) :
      (∫ p, H p ∂(percolationMeasure L b).prod ν) =
        ∑ η : B → Bool, νr.real {η} * ∫ ω, H (ω, extend B η) ∂percolationMeasure L b := by
    let K (η : B → Bool) := ∫ ω, H (ω, extend B η) ∂percolationMeasure L b
    have hK : Measurable K := .of_discrete
    obtain ⟨C, hC⟩ := Finite.exists_le fun η => |K η|
    have hKi : Integrable K νr := integrable_bounded hK ⟨C, hC⟩
    rw [integral_prod_symm H (integrable_bounded hH hHb)]
    trans ∫ η, K (r η) ∂ν
    · exact integral_congr_ae (ae_of_all _ fun η => integral_congr_ae
        (ae_of_all _ fun ω => hHd ω η _ (extend_agrees B η).symm))
    rw [← integral_map hr.aemeasurable hK.aestronglyMeasurable, integral_fintype hKi]
    rfl
  simp_rw [hs F hF hFb hFd, hs G hG hGb hGd]
  exact HasDerivAt.fun_sum fun η _ => (hd (extend B η)).const_mul _

@[expose] def coin {ι : Type*} (e : ι) : Set (ι → Bool) := {ω | ω e = true}

theorem measurable_coin {ι : Type*} (e : ι) : MeasurableSet (coin e) :=
  (measurable_pi_apply e : Measurable (fun ω : ι → Bool => ω e)) (measurableSet_singleton true)

private theorem coin_probability {ι : Type*} (p : ι → unitInterval) (e : ι) :
    (bernoulliPi p).real (coin e) = p e := by
  change ((bernoulliPi p) ((fun ω : ι → Bool => ω e) ⁻¹' {true})).toReal = _
  rw [bernoulliPi_eq, ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true),
    Measure.infinitePi_map_eval, bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp),
    ENNReal.coe_toReal, unitInterval.coe_toNNReal]

private theorem coin_independent {ι : Type*} (p : ι → unitInterval) (e : ι)
    {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hdep : ∀ ω ω', (∀ i, i ≠ e → ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)) :
    (bernoulliPi p).real (A ∩ coin e) = (bernoulliPi p).real A * (p e : ℝ) := by
  classical
  let S : Set ι := ({e} : Set ι)ᶜ
  let T : Set ι := {e}
  let f (ω : ι → Bool) (i : S) := ω i
  let g (ω : ι → Bool) (i : T) := ω i
  have hi : IndepFun f g (bernoulliPi p) :=
    (iIndepFun_infinitePi (P := fun i => bernoulliMeasure true false (p i))
      (X := fun _ (v : Bool) => v) (by fun_prop)).indepFun_set S T disjoint_compl_left
        (by fun_prop)
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hi
  have hAeq : A = f ⁻¹' (extend S ⁻¹' A) := by
    ext ω
    exact hdep ω _ fun i hi => (extend_agrees S ω (by simpa [S] using hi)).symm
  have hceq : coin e = g ⁻¹' (extend T ⁻¹' coin e) := by
    ext ω
    change ω e = true ↔ extend T (g ω) e = true
    rw [extend_agrees T ω (by simp [T])]
  have h := hi _ _ (measurable_extend S hA) (measurable_extend T (measurable_coin e))
  rw [← hAeq, ← hceq] at h
  rw [Measure.real, h, ENNReal.toReal_mul, ← Measure.real, ← Measure.real, coin_probability]

@[expose] def explore (next : Marks → Transcript → Option Bond)
    (c : Config) (η : Marks) (m : ℕ) : Transcript :=
  (fun T : Transcript => (next η T).elim T fun e => T ++ [(e, c e)])^[m] []

@[expose] def discovered (u : Site) (T : Transcript) : Set Site :=
  insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

private theorem explore_succ (next : Marks → Transcript → Option Bond)
    (c : Config) (η : Marks) (m : ℕ) :
    explore next c η (m + 1) =
      (next η (explore next c η m)).elim (explore next c η m)
        (fun e => explore next c η m ++ [(e, c e)]) :=
  Function.iterate_succ_apply' _ _ _

theorem explore_congr {next : Marks → Transcript → Option Bond}
    {c c' : Config} {η θ : Marks}
    (hnext : ∀ m, next η (explore next c η m) = next θ (explore next c η m))
    (hans : ∀ m e, next η (explore next c η m) = some e → c e = c' e)
    (m : ℕ) : explore next c η m = explore next c' θ m := by
  induction m with
  | zero => rfl
  | succ m hm =>
    rw [explore_succ, explore_succ, ← hm, ← hnext]
    cases he : next η (explore next c η m) with
    | none => rfl
    | some e => simp only [Option.elim_some, hans m e he]

private theorem discovered_append (u : Site) (T : Transcript) (e : Bond) (b : Bool) :
    discovered u (T ++ [(e, b)]) = discovered u T ∪ (if b then {v | v ∈ e.1} else ∅) := by
  cases b <;> ext v <;> simp [discovered, List.mem_append, or_and_right, exists_or, or_assoc]

theorem discovery
    (B : Set Site) (u : Site) (hu : u ∈ B) (next : Marks → Transcript → Option Bond)
    (c : Config)
    (hquery : ∀ η m e, next η (explore next c η m) = some e →
      (∀ x ∈ e.1, x ∈ B) ∧
      ∃ v w, e.1 = s(v, w) ∧ v ∈ discovered u (explore next c η m) ∧
        w ∉ discovered u (explore next c η m))
    (hstop : ∀ η m, (∃ v ∈ discovered u (explore next c η m), η v = true) →
      next η (explore next c η m) = none)
    (hlocal : ∀ η θ m, EqOn η θ (discovered u (explore next c η m)) →
      explore next c θ m = explore next c η m ∧
        next θ (explore next c θ m) = next η (explore next c η m)) :
    let D := fun η m => discovered u (explore next c η m)
    (∀ η m, D η m ⊆ B ∧ {v | v ∈ D η m ∧ η v = true}.Subsingleton) ∧
    (∀ η θ v m, (∀ x, x ≠ v → η x = θ x) → (v ∈ D η m ↔ v ∈ D θ m)) := by
  let D := fun η m => discovered u (explore next c η m)
  change (∀ η m, D η m ⊆ B ∧ {v | v ∈ D η m ∧ η v = true}.Subsingleton) ∧ _
  have hzero (η : Marks) : D η 0 = {u} := by simp [D, explore, discovered]
  have hstep (η : Marks) (m : ℕ) :
      D η (m + 1) = D η m ∨
        ∃ w ∈ B, D η (m + 1) = insert w (D η m) ∧
          ∀ v ∈ D η m, η v ≠ true := by
    cases he : next η (explore next c η m) with
    | none => left; simp [D, explore_succ, he]
    | some e =>
      cases hb : c e with
      | false => left; simp [D, explore_succ, he, discovered_append, hb]
      | true =>
        obtain ⟨hB, v, w, heq, hv, _⟩ := hquery η m e he
        refine Or.inr ⟨w, hB w (heq ▸ Sym2.mem_mk_right v w), ?_, ?_⟩
        · simp only [D, explore_succ, he, Option.elim_some, hb, discovered_append,
            ite_true]
          ext z
          simp only [Set.mem_union, heq, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_insert_iff]
          change z ∈ D η m ∨ z = v ∨ z = w ↔ z = w ∨ z ∈ D η m
          constructor
          · rintro (hz | rfl | rfl)
            · exact Or.inr hz
            · exact Or.inr hv
            · exact Or.inl rfl
          · rintro (rfl | hz)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl hz
        · exact fun z hz hzmark => by
            rw [hstop η m ⟨z, hz, hzmark⟩] at he
            cases he
  have hmono (η : Marks) (m : ℕ) : D η m ⊆ D η (m + 1) := by
    rcases hstep η m with h | ⟨w, _, h, _⟩
    · rw [h]
    · rw [h]; exact Set.subset_insert _ _
  constructor
  · intro η m
    induction m with
    | zero =>
      rw [hzero]
      exact ⟨singleton_subset_iff.2 hu, fun _ hx _ hy =>
        (Set.mem_singleton_iff.1 hx.1).trans (Set.mem_singleton_iff.1 hy.1).symm⟩
    | succ m hm =>
      rcases hstep η m with h | ⟨w, hw, h, hnone⟩
      · simpa only [h] using hm
      · rw [h]
        refine ⟨insert_subset_iff.2 ⟨hw, hm.1⟩, ?_⟩
        intro x hx y hy
        have hnew (z : Site) (hz : z ∈ insert w (D η m)) (hzmark : η z = true) : z = w :=
          (Set.mem_insert_iff.1 hz).resolve_right fun hz' => hnone z hz' hzmark
        exact (hnew x hx.1 hx.2).trans (hnew y hy.1 hy.2).symm
  · intro η θ v m hEq
    change v ∈ D η m ↔ v ∈ D θ m
    induction m with
    | zero => rw [hzero, hzero]
    | succ m hm =>
      by_cases hv : v ∈ D η m
      · exact iff_of_true (hmono η m hv) (hmono θ m (hm.1 hv))
      · obtain ⟨hT, hn⟩ := hlocal η θ m fun x hx => hEq x fun h => hv (h ▸ hx)
        have heq : explore next c θ (m + 1) = explore next c η (m + 1) := by
          rw [explore_succ, explore_succ, hn, hT]
        simp only [D, heq]

theorem box_finite (n : ℕ) : {x : Site | ∀ i, |x i| ≤ (n : ℤ)}.Finite := by
  convert (Set.finite_Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))) using 1
  ext x
  simp only [Set.mem_ofPred_eq, abs_le, Set.mem_Icc, Pi.le_def]
  exact forall_and

theorem internal_bonds_finite {B : Set Site} (hB : B.Finite) :
    {e : Bond | ∀ x ∈ e.1, x ∈ B}.Finite := by
  let := hB.fintype
  have hr := finite_range (Sym2.map (Subtype.val : B → Site))
  apply (hr.preimage Subtype.val_injective.injOn).subset
  rintro ⟨e, he⟩ h
  induction e using Sym2.ind with
  | _ a b =>
    have h' : ∀ x ∈ s(a, b), x ∈ B := h
    exact ⟨s(⟨a, h' a (Sym2.mem_mk_left a b)⟩, ⟨b, h' b (Sym2.mem_mk_right a b)⟩), rfl⟩

theorem measurable_pivotal {A : Set Config} (hA : MeasurableSet A) (e : Bond) :
    MeasurableSet (PivotalEvent A e) :=
  (measurable_update_left hA).inter (measurable_update_left hA.compl)

theorem pivotal_deriv_open {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (F : Finset Bond) {A : Set Config} (hA : IsUpperSet A)
    (hdep : ∀ ω τ : Config, (∀ e ∈ F, ω e = τ e) → (ω ∈ A ↔ τ ∈ A)) :
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    HasDerivAt (fun b : ℝ => (percolationMeasure L b.toNNReal).real A)
      (a * ∑ e ∈ F, (percolationMeasure L β).real (PivotalEvent A e ∩ coin e)) (β : ℝ) := by
  let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  have hb : 0 < (β : ℝ) := NNReal.coe_pos.mpr hβ
  have hd := bernoulliPi_russo_pivotal (bondRate L) F (β : ℝ)
    (fun b => percolationProfile L b.toNNReal) (Ici 0)
    (fun e _ => by rw [coe_percolationProfile, Real.coe_toNNReal _ hb.le, neg_mul])
    (fun b hb e _ => by rw [coe_percolationProfile, Real.coe_toNNReal _ hb, neg_mul])
    hA hdep
  have hn : Ici (0 : ℝ) ∈ 𝓝 (β : ℝ) := mem_of_superset (Ioi_mem_nhds hb) Ioi_subset_Ici_self
  have hexp : Real.exp ((β : ℝ) * entryJ L) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb (entryJ_pos hL)))).ne'
  have hscale : a * (1 - Real.exp (-((β : ℝ) * entryJ L))) =
      entryJ L * Real.exp (-((β : ℝ) * entryJ L)) := by
    dsimp only [a]
    rw [Real.exp_neg]
    field_simp [hexp, (Real.exp_pos ((β : ℝ) * entryJ L)).ne']
    rw [mul_comm (entryJ L) (β : ℝ), mul_div_cancel_right₀ _ hexp]
  convert hd.hasDerivAt hn using 1
  · simp only [percolationMeasure_eq_bernoulliPi]
  · simp only [Real.toNNReal_coe]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hInd := coin_independent (percolationProfile L β) e
      (measurable_pivotal (measurableSet_of_dependsOn F hdep) e) (fun ω τ he => by
        have hEq (b : Bool) : Function.update ω e b = Function.update τ e b := by
          funext x
          by_cases hx : x = e
          · subst x; simp
          · simp [Function.update_of_ne hx, he x hx]
        simp only [mem_pivotalEvent_iff, hEq])
    rw [percolationMeasure_eq_bernoulliPi, hInd, coe_percolationProfile]
    rcases Auxiliary218.bondRate_cases L e with hr | hr
    · simp [hr]
    · rw [hr, neg_mul, ← hscale]
      ring

theorem marked_discovery_mean (B : Finset Site) (h : unitInterval)
    (D : Marks → Set Site) (hD : ∀ v, MeasurableSet {η | v ∈ D η})
    (hsub : ∀ η, D η ⊆ (B : Set Site))
    (hunique : ∀ η, {v | v ∈ D η ∧ η v = true}.Subsingleton)
    (hind : ∀ η θ v, (∀ x, x ≠ v → η x = θ x) → (v ∈ D η ↔ v ∈ D θ))
    {A : Set Marks} (hA : ∀ η, η ∈ A ↔ ∃ v ∈ D η, η v = true) :
    let ν := bernoulliPi (fun _ : Site => h)
    (∫ η, A.indicator (1 : Marks → ℝ) η ∂ν) =
      (h : ℝ) * ∫ η, ((D η).ncard : ℝ) ∂ν := by
  let ν := bernoulliPi (fun _ : Site => h)
  let E (v : Site) : Set Marks := {η | v ∈ D η}
  let H (η : Marks) : Set Site := {v | v ∈ D η ∧ η v = true}
  have hcount (η : Marks) : A.indicator (1 : Marks → ℝ) η = (H η).ncard := by
    by_cases hη : η ∈ A
    · obtain ⟨v, hv, hmark⟩ := (hA η).1 hη
      have heq : H η = {v} := Set.eq_singleton_iff_unique_mem.2
        ⟨⟨hv, hmark⟩, fun _ hw => hunique η hw ⟨hv, hmark⟩⟩
      simp [hη, heq]
    · have hempty : H η = ∅ := Set.eq_empty_iff_forall_notMem.2
        fun v hv => hη ((hA η).2 ⟨v, hv.1, hv.2⟩)
      simp [hη, hempty]
  have hcount' (η : Marks) :
      A.indicator (1 : Marks → ℝ) η =
        ∑ v ∈ B, (E v ∩ coin v).indicator (1 : Marks → ℝ) η := by
    rw [hcount, ncard_eq_sum_indicator B (H η) (fun v hv => hsub η hv.1)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rfl
  have hDcount (η : Marks) :
      ((D η).ncard : ℝ) = ∑ v ∈ B, (E v).indicator (1 : Marks → ℝ) η := by
    rw [ncard_eq_sum_indicator B (D η) (hsub η)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rfl
  have hInt (S : Set Marks) (hS : MeasurableSet S) :
      Integrable (S.indicator (1 : Marks → ℝ)) ν := (integrable_const _).indicator hS
  simp_rw [hcount', hDcount]
  rw [integral_finsetSum _ (fun v _ => hInt _ ((hD v).inter (measurable_coin v))),
    integral_finsetSum _ (fun v _ => hInt _ (hD v)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_indicator_one ((hD v).inter (measurable_coin v)), integral_indicator_one (hD v),
    coin_independent (fun _ : Site => h) v (hD v) (fun η θ hEq => hind η θ v hEq), mul_comm]

theorem finite_event {ι κ : Type*} {A : Set ι} {B : Set κ}
    (hA : A.Finite) (hB : B.Finite) {S : Set ((ι → Bool) × (κ → Bool))}
    (h : ∀ p q, EqOn p.1 q.1 A → EqOn p.2 q.2 B → (p ∈ S ↔ q ∈ S)) :
    MeasurableSet S := by
  classical
  let f (p : (ι → Bool) × (κ → Bool)) := decide (p ∈ S)
  have hf := (finite_coordinates hA hB f fun p q hp hq => by simp [f, h p q hp hq]).1
  convert hf (measurableSet_singleton true) using 1
  ext p
  simp [f]

private theorem bounded_memLp_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := hb
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by simpa using hC x)

theorem centered_score_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) (S : α → ℝ)
    (hS : Measurable S) (hSb : ∃ C, ∀ x, |S x| ≤ C) (hzero : ∫ x, S x ∂μ = 0) :
    let m := μ.real A
    (∫ x, A.indicator (1 : α → ℝ) x * S x ∂μ) ≤
      Real.sqrt (∫ x, S x ^ 2 ∂μ) * Real.sqrt (m * (1 - m)) := by
  let I := A.indicator (1 : α → ℝ)
  let m := μ.real A
  let Z := fun x => I x - m
  have hI : Integrable I μ := (integrable_const _).indicator hA
  have hSi : Integrable S μ := integrable_bounded hS hSb
  have hIS : Integrable (fun x => I x * S x) μ := by
    convert hSi.indicator hA using 1
    funext x
    by_cases hx : x ∈ A <;> simp [I, hx]
  have hvar : ∫ x, Z x ^ 2 ∂μ = m * (1 - m) := by
    have hpoint (x : α) : Z x ^ 2 = (1 - 2 * m) * I x + m ^ 2 := by
      by_cases hx : x ∈ A
      · simp [Z, I, hx]
        ring
      · simp [Z, I, hx]
    simp_rw [hpoint]
    rw [integral_add (hI.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one hA, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    change (1 - 2 * m) * m + m ^ 2 = _
    ring
  have hzero' : (∫ x, I x * S x ∂μ) = ∫ x, S x * Z x ∂μ := by
    have hpoint (x : α) : S x * Z x = I x * S x - m * S x := by dsimp [Z]; ring
    simp_rw [hpoint]
    rw [integral_sub hIS (hSi.const_mul _), integral_const_mul, hzero, mul_zero, sub_zero]
  have hZb : ∃ C, ∀ x, |Z x| ≤ C := by
    refine ⟨max |1 - m| |0 - m|, fun x => ?_⟩
    by_cases hx : x ∈ A
    · simpa only [Z, I, indicator_of_mem hx, Pi.one_apply] using le_max_left |1 - m| |0 - m|
    · simpa only [Z, I, indicator_of_notMem hx] using le_max_right |1 - m| |0 - m|
  have hS₂ := bounded_memLp_two (μ := μ) hS hSb
  have hZ₂ := bounded_memLp_two (μ := μ) (f := Z) ((measurable_if_mem hA).sub measurable_const) hZb
  have hH := integral_mul_norm_le_Lp_mul_Lq (f := S) (g := Z) Real.HolderConjugate.two_two
    (by simpa using hS₂) (by simpa using hZ₂)
  calc
    (∫ x, I x * S x ∂μ) = ∫ x, S x * Z x ∂μ := hzero'
    _ ≤ ∫ x, ‖S x‖ * ‖Z x‖ ∂μ := by
      simpa only [norm_mul, Real.norm_eq_abs, abs_mul] using
        (le_abs_self (∫ x, S x * Z x ∂μ)).trans abs_integral_le_integral_abs
    _ ≤ _ := by
      simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, hvar] using hH

theorem score_sqrt_bound {b h m V : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hV : V ≤ b⁻¹ ^ 2 * (m / h - 1)) :
    Real.sqrt V * Real.sqrt (m * (1 - m)) ≤ m / (b * Real.sqrt h) := by
  have hV' : V ≤ b⁻¹ ^ 2 * (m / h) :=
    hV.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (sq_nonneg _))
  have hm₀ : 0 ≤ m * (1 - m) := mul_nonneg hm (sub_nonneg.mpr hm')
  have hm₁ : m * (1 - m) ≤ m := by nlinarith
  calc
    Real.sqrt V * Real.sqrt (m * (1 - m)) ≤
        Real.sqrt (b⁻¹ ^ 2 * (m / h)) * Real.sqrt m :=
      mul_le_mul (Real.sqrt_le_sqrt hV') (Real.sqrt_le_sqrt hm₁)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = m / (b * Real.sqrt h) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hb.le),
        Real.sqrt_div hm]
      conv_rhs => rw [← Real.sq_sqrt hm]
      field_simp [(Real.sqrt_pos.mpr hh).ne', hb.ne']

end Z6.Auxiliary110
