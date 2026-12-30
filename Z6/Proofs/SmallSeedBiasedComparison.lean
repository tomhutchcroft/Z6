module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux

/-! # Volume-biased comparison for small clusters -/

public section

open Classical
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Transcript := List (Bond × Bool)
private abbrev Rule := Transcript → Option Bond

private abbrev run (next : Rule) (ω : Config) (n : ℕ) : Transcript :=
  Auxiliary218.runF (fun _ => next) (ω, ω) n

private theorem run_succ (next : Rule) (ω : Config) (n : ℕ) :
    run next ω (n + 1) =
      (next (run next ω n)).elim (run next ω n) fun e => run next ω n ++ [(e, ω e)] :=
  Auxiliary218.runF_succ (fun _ => next) (ω, ω) n

private theorem run_length_of_query {next : Rule} {ω : Config} {n : ℕ}
    (h : next (run next ω n) ≠ none) : (run next ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hn : next (run next ω n) with
    | none => exact (h (by simp [run_succ, hn])).elim
    | some e => simp [run_succ, hn, ih (by simp [hn])]

private def disc (T : Transcript) : Set Site :=
  insert 0 {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

private theorem disc_insert_answer (T : Transcript) (e : Bond) (b : Bool) :
    disc (T ++ [(e, b)]) = disc T ∪ {v | b = true ∧ v ∈ e.1} := by
  ext v
  simp only [disc, mem_insert_iff, mem_ofPred_eq, List.mem_append, List.mem_singleton,
    mem_union]
  constructor
  · rintro (hv | ⟨p, hp | rfl, hb, he⟩)
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr ⟨p, hp, hb, he⟩)
    · exact Or.inr ⟨hb, he⟩
  · rintro ((hv | ⟨p, hp, hb, he⟩) | ⟨hb, he⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨p, Or.inl hp, hb, he⟩
    · exact Or.inr ⟨(e, b), Or.inr rfl, hb, he⟩

private def Candidate (L : ℕ) (T : Transcript) (e : Bond) : Prop :=
  e ∉ T.map Prod.fst ∧ 0 < bondRate L e ∧
    ∃ v w, e.1 = s(v, w) ∧ v ∈ disc T ∧ w ∉ disc T

private noncomputable def nextBond (L cap : ℕ) (T : Transcript) : Option Bond :=
  if h : (disc T).ncard < cap ∧ ∃ e, Candidate L T e then
    some (Classical.choose h.2)
  else none

private theorem query_spec {L cap : ℕ} {T : Transcript} {e : Bond}
    (h : nextBond L cap T = some e) : (disc T).ncard < cap ∧ Candidate L T e := by
  unfold nextBond at h
  split at h
  · cases h
    exact ⟨‹_ ∧ _›.1, Classical.choose_spec ‹_ ∧ _›.2⟩
  · cases h

private theorem stop_of_cap (L cap : ℕ) (T : Transcript) (h : cap ≤ (disc T).ncard) :
    nextBond L cap T = none := by
  unfold nextBond
  rw [dite_eq_right fun he => (not_lt_of_ge h) he.1]

private theorem disc_control (L cap : ℕ) (ω : Config) (n : ℕ) :
    (disc (run (nextBond L cap) ω n)).Finite ∧
    disc (run (nextBond L cap) ω n) ⊆ cluster ω 0 := by
  induction n with
  | zero => simpa [run, Auxiliary218.runF, disc, singleton_subset_iff] using mem_cluster_self ω (0 : Site)
  | succ n ih =>
    cases h : nextBond L cap (run (nextBond L cap) ω n) with
    | none => simpa only [run_succ, h, Option.elim_none] using ih
    | some e =>
      obtain ⟨_, _, _, v, w, he, hv, _⟩ := query_spec h
      rw [run_succ, h, Option.elim_some, disc_insert_answer]
      cases hb : ω e with
      | false => simpa using ih
      | true =>
        have hdisc : disc (run (nextBond L cap) ω n) ∪ {v | true = true ∧ v ∈ e.1} =
            insert w (disc (run (nextBond L cap) ω n)) := by
          ext x
          rw [he, mem_union, mem_insert_iff]
          simp only [true_and, mem_ofPred_eq, Sym2.mem_iff]
          constructor
          · rintro (hx | rfl | rfl)
            · exact Or.inr hx
            · exact Or.inr hv
            · exact Or.inl rfl
          · rintro (rfl | hx)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl hx
        rw [hdisc]
        exact ⟨ih.1.insert w, insert_subset (Auxiliary218.mem_cluster_of_bond e he (ih.2 hv) hb) ih.2⟩

private theorem queried_spec (L cap : ℕ) (ω : Config) (n : ℕ) :
    let T := run (nextBond L cap) ω n
    (T.map Prod.fst).Nodup ∧
      ∀ e ∈ T.map Prod.fst, 0 < bondRate L e ∧ ∃ v w, e.1 = s(v, w) ∧ v ∈ disc T := by
  dsimp only
  induction n with
  | zero => simp [run, Auxiliary218.runF]
  | succ n ih =>
    cases h : nextBond L cap (run (nextBond L cap) ω n) with
    | none => simpa only [run_succ, h, Option.elim_none] using ih
    | some e =>
      obtain ⟨_, hfresh, hr, v, w, he, hv, _⟩ := query_spec h
      rw [run_succ, h, Option.elim_some, List.map_append, List.map_singleton,
        List.nodup_append, disc_insert_answer]
      refine ⟨⟨ih.1, by simp, ?_⟩, ?_⟩
      · intro a ha b hb hab
        have hbe : b = e := List.mem_singleton.mp hb
        exact hfresh (hab.trans hbe ▸ ha)
      · intro b hb
        rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · obtain ⟨hr', v', w', he', hv'⟩ := ih.2 b hb
          exact ⟨hr', v', w', he', Or.inl hv'⟩
        · exact ⟨hr, v, w, he, Or.inl hv⟩

private noncomputable def steps (L : ℕ) : Finset Site :=
  (Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))).erase 0

private theorem card_steps (L : ℕ) : (steps L).card = rangeCount L := by
  have hz : (0 : Site) ∈ Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)) := by
    rw [Finset.mem_Icc]
    constructor <;> intro i <;> simp
  have hc : (Finset.Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    have : (L : ℤ) + 1 - -(L : ℤ) = ((2 * L + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [steps, Finset.card_erase_of_mem hz, Pi.card_Icc]
  simp [hc, rangeCount]

private theorem displacement_mem {L : ℕ} {e : Bond} {v w : Site}
    (he : e.1 = s(v, w)) (hr : 0 < bondRate L e) : w - v ∈ steps L := by
  have hr' : 0 < interaction L (w - v) := by
    rwa [bondRate_eq, he] at hr
  rw [interaction_eq_ite] at hr'
  have h : w - v ≠ 0 ∧ ∀ i, |(w - v) i| ≤ (L : ℤ) := by
    by_contra hn
    rw [ite_eq_right hn] at hr'
    exact (lt_irrefl 0) hr'
  refine Finset.mem_erase.mpr ⟨h.1, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · exact fun i => (abs_le.mp (h.2 i)).1
  · exact fun i => (abs_le.mp (h.2 i)).2

-- A queried bond is specified by a discovered endpoint and one allowed displacement.
private theorem length_le (L cap : ℕ) (ω : Config) (n : ℕ) :
    (run (nextBond L cap) ω n).length ≤
      rangeCount L * (disc (run (nextBond L cap) ω n)).ncard := by
  let T := run (nextBond L cap) ω n
  let D := (disc_control L cap ω n).1.toFinset
  let E := (T.map Prod.fst).toFinset
  have hs (e : E) : ∃ v w, e.1.1 = s(v, w) ∧ v ∈ D ∧ w - v ∈ steps L := by
    obtain ⟨hr, v, w, he, hv⟩ := (queried_spec L cap ω n).2 e
      (List.mem_toFinset.mp e.2)
    exact ⟨v, w, he, (disc_control L cap ω n).1.mem_toFinset.mpr hv, displacement_mem he hr⟩
  choose v w he hv hw using hs
  let g (e : E) := (v e, w e - v e)
  have hg : Function.Injective g := by
    intro a b hab
    have hvab := congrArg Prod.fst hab
    have hwab := congrArg Prod.snd hab
    change v a = v b at hvab
    change w a - v a = w b - v b at hwab
    have hwab' : w a = w b := sub_left_inj.mp (hvab ▸ hwab)
    exact Subtype.ext (Subtype.ext ((he a).trans (by rw [hvab, hwab', he b])))
  have hcard : E.card ≤ (D ×ˢ steps L).card := by
    rw [← Fintype.card_coe E, ← Finset.card_univ, ← Finset.card_image_of_injective _ hg]
    exact Finset.card_le_card (by
      intro p hp
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨hv e, hw e⟩)
  have hD : D.card = (disc T).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  rw [Finset.card_product, card_steps, hD] at hcard
  have hE : E.card = T.length := by
    dsimp only [E]
    rw [List.toFinset_card_of_nodup (queried_spec L cap ω n).1, List.length_map]
  rwa [hE, mul_comm] at hcard

private theorem stop_at_budget {L : ℕ} (hL : 1 ≤ L) (cap : ℕ) (ω : Config) :
    nextBond L cap (run (nextBond L cap) ω (rangeCount L * cap)) = none := by
  cases h : nextBond L cap (run (nextBond L cap) ω (rangeCount L * cap)) with
  | none => rfl
  | some e =>
    have hl := length_le L cap ω (rangeCount L * cap)
    rw [run_length_of_query (by rw [h]; exact Option.some_ne_none e)] at hl
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (query_spec h).1 (rangeCount_pos hL)) hl).elim

private theorem exhausted {L cap n : ℕ} {ω : Config}
    (hω : ∀ e, ω e = true → 0 < bondRate L e)
    (hstop : nextBond L cap (run (nextBond L cap) ω n) = none)
    (hcap : (disc (run (nextBond L cap) ω n)).ncard < cap) :
    disc (run (nextBond L cap) ω n) = cluster ω 0 := by
  refine (disc_control L cap ω n).2.antisymm ?_
  intro x hx
  by_contra hd
  obtain ⟨v, hv, w, hw, hvw, hopen⟩ :=
    Auxiliary218.exists_exit (by simp [disc]) hx hd
  let e : Bond := ⟨s(v, w), Sym2.mk_isDiag_iff.not.mpr hvw⟩
  have hfresh : e ∉ (run (nextBond L cap) ω n).map Prod.fst := by
    intro hm
    obtain ⟨p, hp, hp'⟩ := List.mem_map.mp hm
    have hb : ω p.1 = p.2 := Auxiliary218.runF_snd (fun _ => nextBond L cap) (ω, ω) n p hp
    exact hw (Or.inr ⟨p, hp, hb.symm.trans (hp'.symm ▸ hopen), by rw [hp']; simp [e]⟩)
  exact Option.some_ne_none _
    ((dite_eq_left ⟨hcap, e, hfresh, hω e hopen, v, w, rfl, hv, hw⟩).symm.trans hstop)

private theorem ae_supported (L : ℕ) (β : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ e, ω e = true → 0 < bondRate L e := by
  rw [ae_all_iff]
  intro e
  by_cases hr : 0 < bondRate L e
  · exact Eventually.of_forall fun _ _ => hr
  · have h0 : percolationMeasure L β {ω | ω e = true} = 0 := by
      rw [Auxiliary218.percolation_eval_true, Auxiliary218.bondRate_eq_zero hr]
      simp
    have he : ∀ᵐ ω ∂percolationMeasure L β, ω e ≠ true := by
      rw [ae_iff]
      simpa only [not_not] using h0
    exact he.mono fun _ hn ho => (hn ho).elim

private theorem small_iff {A : Set Site} (hA : A.Finite) {R : ℝ} (hR : 0 ≤ R) :
    (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R ↔ A.ncard < ⌊R⌋₊ + 1 := by
  rw [hA.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
    ← Set.ncard_eq_toFinset_card A hA]
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hR,
    ← Nat.le_floor_iff hR, Nat.lt_succ_iff]

private theorem stopped_test {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R)
    {ω : Config} (hω : ∀ e, ω e = true → 0 < bondRate L e) :
    let cap := ⌊R⌋₊ + 1
    let D := disc (run (nextBond L cap) ω (rangeCount L * cap))
    (((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ↔ D.ncard < cap) ∧
      (D.ncard < cap → D = cluster ω 0) := by
  let cap := ⌊R⌋₊ + 1
  let N := rangeCount L * cap
  have hD := disc_control L cap ω N
  have hex := exhausted hω (stop_at_budget hL cap ω)
  refine ⟨⟨fun h => (small_iff hD.1 hR).mp ((ENat.toENNReal_mono (encard_le_encard hD.2)).trans h),
    fun h => ?_⟩, hex⟩
  rw [← hex h]
  exact (small_iff hD.1 hR).mpr h

private noncomputable def p (L : ℕ) (β : ℝ≥0) : ℝ :=
  1 - Real.exp (-((β : ℝ) * entryJ L))

private noncomputable def answerMass (L : ℕ) (β : ℝ≥0) (b : Bool) : ℝ :=
  if b = true then p L β else 1 - p L β

private theorem answerMass_nonneg (L : ℕ) (β : ℝ≥0) (b : Bool) : 0 ≤ answerMass L β b := by
  cases b
  · simpa [answerMass, p] using (Real.exp_pos (-((β : ℝ) * entryJ L))).le
  · simpa [answerMass, p, sub_nonneg, Real.exp_le_one_iff] using
      mul_nonneg β.coe_nonneg (Auxiliary218.entryJ_nonneg' L)

private theorem answerMass_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < (β : ℝ))
    (b : Bool) : 0 < answerMass L β b := by
  cases b
  · simpa [answerMass, p] using Real.exp_pos (-((β : ℝ) * entryJ L))
  · simpa [answerMass, p, sub_pos, Real.exp_lt_one_iff] using mul_pos hβ (entryJ_pos hL)

private noncomputable def ratio (L : ℕ) (βy βx : ℝ≥0) (T : Transcript) : ℝ :=
  (T.map fun ans =>
    if ans.2 = true then p L βx / p L βy else (1 - p L βx) / (1 - p L βy)).prod

private theorem ratio_eq (L : ℕ) (βy βx : ℝ≥0) (T : Transcript) :
    ratio L βy βx T = (T.map fun a => answerMass L βx a.2 / answerMass L βy a.2).prod := by
  unfold ratio
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases h : a.2 = true <;> simp [answerMass, h]

private theorem ratio_nonneg (L : ℕ) (βy βx : ℝ≥0) (T : Transcript) :
    0 ≤ ratio L βy βx T := by
  rw [ratio_eq]
  exact List.prod_nonneg fun _ hm => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact div_nonneg (answerMass_nonneg L βx a.2) (answerMass_nonneg L βy a.2)

private theorem mass_mul_ratio {L : ℕ} (hL : 1 ≤ L) {βy : ℝ≥0} (hy : 0 < (βy : ℝ))
    (βx : ℝ≥0) (T : Transcript) :
    (T.map fun a => ENNReal.ofReal (answerMass L βy a.2)).prod *
      ENNReal.ofReal (ratio L βy βx T) =
      (T.map fun a => ENNReal.ofReal (answerMass L βx a.2)).prod := by
  induction T with
  | nil => simp [ratio]
  | cons a T ih =>
    have hr : ratio L βy βx (a :: T) =
        (answerMass L βx a.2 / answerMass L βy a.2) * ratio L βy βx T := by
      simp only [ratio_eq, List.map_cons, List.prod_cons]
    have hm : ENNReal.ofReal (answerMass L βy a.2) *
        ENNReal.ofReal (answerMass L βx a.2 / answerMass L βy a.2) =
        ENNReal.ofReal (answerMass L βx a.2) := by
      rw [← ENNReal.ofReal_mul (answerMass_nonneg L βy a.2)]
      congr 1
      exact mul_div_cancel₀ _ (answerMass_pos hL hy a.2).ne'
    rw [hr, ENNReal.ofReal_mul (div_nonneg (answerMass_nonneg L βx a.2)
      (answerMass_nonneg L βy a.2))]
    simp only [List.map_cons, List.prod_cons]
    rw [mul_mul_mul_comm, hm, ih]

-- Matching the recorded answers forces the same decisions at every step.
private theorem fiber_eq_pi (next : Rule) (ω : Config) (n : ℕ) :
    {η | run next η n = run next ω n} =
      Set.pi (↑((run next ω n).map Prod.fst).toFinset : Set Bond)
        (fun e => {ω e}) := by
  ext η
  simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, List.mem_toFinset, Set.mem_singleton_iff]
  constructor
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have hη : a ∈ run next η n := h.symm ▸ ha
    exact (Auxiliary218.runF_snd (fun _ => next) (η, η) n a hη).trans
      (Auxiliary218.runF_snd (fun _ => next) (ω, ω) n a ha).symm
  · intro h
    exact Auxiliary218.runF_congr (fun _ => next) (ω, ω) (ω, η) rfl n
      (fun e he => (h e he).symm)

private theorem fiber_mass (L cap : ℕ) (β : ℝ≥0) (ω : Config) (n : ℕ) :
    let T := run (nextBond L cap) ω n
    percolationMeasure L β {η | run (nextBond L cap) η n = T} =
      (T.map fun a => ENNReal.ofReal (answerMass L β a.2)).prod := by
  dsimp only
  rw [fiber_eq_pi, percolationMeasure_eq_bernoulliPi, bernoulliPi_eq,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  let T := run (nextBond L cap) ω n
  change (∏ e ∈ (T.map Prod.fst).toFinset,
    ProbabilityTheory.bernoulliMeasure true false (percolationProfile L β e) {ω e}) = _
  have he (e : Bond) (hm : e ∈ (T.map Prod.fst).toFinset) :
      ProbabilityTheory.bernoulliMeasure true false (percolationProfile L β e) {ω e} =
        ENNReal.ofReal (answerMass L β (ω e)) := by
    have hr := ((queried_spec L cap ω n).2 e (List.mem_toFinset.mp hm)).1
    have hp := Auxiliary218.bondRate_eq_entryJ hr
    cases hb : ω e
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
        (measurableSet_singleton _) (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal]
      simp [answerMass, p, unitInterval.coe_symm_eq, coe_percolationProfile, hp]
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        (measurableSet_singleton _) (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal]
      simp [answerMass, p, coe_percolationProfile, hp]
  rw [Finset.prod_congr rfl he, List.prod_toFinset _ (queried_spec L cap ω n).1, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a hm
  have ha : ω a.1 = a.2 := Auxiliary218.runF_snd (fun _ => nextBond L cap) (ω, ω) n a hm
  rw [Function.comp_apply, ha]

local instance : MeasurableSpace (List (Bond × Bool)) := ⊤

local instance : MeasurableSingletonClass (List (Bond × Bool)) := ⟨fun _ => trivial⟩

private theorem measurable_run (next : Rule) (n : ℕ) :
    Measurable fun ω => run next ω n :=
  measurable_to_countable' fun T => by
    have h := Auxiliary218.measurableSet_runF (fun _ => next)
      (fun T e => MeasurableSet.const (next T = some e)) n T
    exact (measurable_id.prodMk measurable_id) h

private theorem lintegral_run_change {L : ℕ} (hL : 1 ≤ L) {βy : ℝ≥0} (hy : 0 < (βy : ℝ))
    (βx : ℝ≥0) (cap n : ℕ) (F : Transcript → ℝ≥0∞) :
    (∫⁻ ω, F (run (nextBond L cap) ω n) ∂percolationMeasure L βx) =
      ∫⁻ ω, F (run (nextBond L cap) ω n) *
        ENNReal.ofReal (ratio L βy βx (run (nextBond L cap) ω n)) ∂percolationMeasure L βy := by
  let ρ := fun ω => run (nextBond L cap) ω n
  have hρ : Measurable ρ := measurable_run _ _
  change (∫⁻ ω, F (ρ ω) ∂percolationMeasure L βx) =
    ∫⁻ ω, (fun T => F T * ENNReal.ofReal (ratio L βy βx T)) (ρ ω) ∂percolationMeasure L βy
  rw [← lintegral_map (measurable_of_countable F) hρ,
    ← lintegral_map (measurable_of_countable (fun T => F T * ENNReal.ofReal (ratio L βy βx T))) hρ,
    lintegral_countable', lintegral_countable']
  apply tsum_congr
  intro T
  rw [Measure.map_apply hρ (measurableSet_singleton T),
    Measure.map_apply hρ (measurableSet_singleton T)]
  by_cases hT : ∃ ω, ρ ω = T
  · obtain ⟨ω, rfl⟩ := hT
    change F (ρ ω) * percolationMeasure L βx {η | ρ η = ρ ω} =
      (F (ρ ω) * ENNReal.ofReal (ratio L βy βx (ρ ω))) *
        percolationMeasure L βy {η | ρ η = ρ ω}
    rw [fiber_mass, fiber_mass, mul_assoc, mul_comm (ENNReal.ofReal (ratio L βy βx (ρ ω))),
      mass_mul_ratio hL hy]
  · have he : ρ ⁻¹' {T} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun ω hm => hT ⟨ω, hm⟩
    simp [he]

private theorem clusterOff_empty (ω : Config) :
    clusterOff ∅ ω (0 : Site) = cluster ω 0 := by
  rw [clusterOff_of_notMem (Finset.notMem_empty _), Auxiliary271.closeAt_empty]

private theorem small_size_change {L : ℕ} (hL : 1 ≤ L) {βy : ℝ≥0} (hy : 0 < (βy : ℝ))
    (βx : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) (f : Set Site → ℝ≥0∞) :
    let size := fun ω : Config => ((cluster ω 0).encard : ℝ≥0∞)
    let A := {ω | size ω ≤ ENNReal.ofReal R}
    let cap := ⌊R⌋₊ + 1
    let ρ := fun ω => run (nextBond L cap) ω (rangeCount L * cap)
    (∫⁻ ω, size ω * (if ω ∈ A then f (cluster ω 0) else 0) ∂percolationMeasure L βx) =
      ∫⁻ ω in A, size ω *
        (ENNReal.ofReal (ratio L βy βx (ρ ω)) * f (disc (ρ ω))) ∂percolationMeasure L βy := by
  dsimp only
  let cap := ⌊R⌋₊ + 1
  let ρ := fun ω => run (nextBond L cap) ω (rangeCount L * cap)
  let A := {ω : Config | ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}
  let F := fun T => if (disc T).ncard < cap then ((disc T).encard : ℝ≥0∞) * f (disc T) else 0
  have hA : MeasurableSet A :=
    measurableSet_le measurable_encard_cluster measurable_const
  calc
    _ = ∫⁻ ω, F (ρ ω) ∂percolationMeasure L βx := by
      apply lintegral_congr_ae
      filter_upwards [ae_supported L βx] with ω hω
      have h := stopped_test hL hR hω
      change (((cluster ω 0).encard : ℝ≥0∞) * (if ω ∈ A then f (cluster ω 0) else 0)) =
        F (ρ ω)
      by_cases ha : ω ∈ A
      · have hd : (disc (ρ ω)).ncard < cap := h.1.mp ha
        have hD : disc (ρ ω) = cluster ω 0 := h.2 hd
        simp only [F, ha, hd, ite_true]
        rw [hD]
      · have hd : ¬(disc (ρ ω)).ncard < cap := fun hc => ha (h.1.mpr hc)
        simp only [F, ha, hd, ite_false, mul_zero]
    _ = ∫⁻ ω, F (ρ ω) * ENNReal.ofReal (ratio L βy βx (ρ ω)) ∂percolationMeasure L βy :=
      lintegral_run_change hL hy βx cap _ F
    _ = ∫⁻ ω in A, ((cluster ω 0).encard : ℝ≥0∞) *
        (ENNReal.ofReal (ratio L βy βx (ρ ω)) * f (disc (ρ ω))) ∂percolationMeasure L βy := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr_ae
      filter_upwards [ae_supported L βy] with ω hω
      have h := stopped_test hL hR hω
      by_cases ha : ω ∈ A
      · have hd : (disc (ρ ω)).ncard < cap := h.1.mp ha
        have hD : disc (ρ ω) = cluster ω 0 := h.2 hd
        simp only [F, hd, ite_true, Set.indicator_of_mem ha]
        rw [hD]
        ac_rfl
      · have hd : ¬(disc (ρ ω)).ncard < cap := fun hc => ha (h.1.mpr hc)
        simp only [F, hd, ite_false, zero_mul, Set.indicator_of_notMem ha]

private theorem lintegral_normalized (μ : Measure Config) {s : Set Config}
    (χ : ℝ≥0∞) {W H : Config → ℝ≥0∞} (hW : Measurable W) (hH : Measurable H) :
    (∫⁻ ω, H ω ∂(μ.restrict s).withDensity (fun ω => W ω * χ⁻¹)) =
      (∫⁻ ω in s, W ω * H ω ∂μ) / χ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (hW.mul_const _) hH, div_eq_mul_inv,
    ← lintegral_mul_const _ (hW.fun_mul hH)]
  exact lintegral_congr fun ω => mul_right_comm _ _ _

set_option linter.unusedVariables false in
/-- The likelihood estimate is applied at exponent q₀ to the truncated exploration. -/
theorem small_seed_biased_comparison_of_inputs
    (h_small_seed_stopped_likelihood_bound :
      ∀ (r C₀ : ℝ) (hr : 1 ≤ r),
        ∃ C : ℝ,
          ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
          1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
          ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
          ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
          ∀ next : List (Bond × Bool) → Option Bond,
          let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
            (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
          let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
            insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
          let cap := ⌊R⌋₊ + 1
          let N := rangeCount L * cap
          (∀ ω m e, next (run ω m) = some e →
            e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
              (∀ x ∈ e.1, x ∉ U) ∧
              ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
          (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
          (∀ ω, next (run ω N) = none) →
          (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
            (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
          let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
          let ratio := fun T : List (Bond × Bool) =>
            (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ((clusterOff U ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
            ENNReal.ofReal C * offMoment L βy U 1 u)
    (q₀ C₀ : ℝ) (hq₀ : 1 < q₀) :
    ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
      1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
      ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
      (βx : ℝ≥0∞) < criticalIntensity L →
      ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
      volumeBiased L βx (fun A =>
          if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
        ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
          volumeBiased L βy f ^ (1 - 1 / q₀) := by
  let r := Real.conjExponent q₀
  have hconj : q₀.HolderConjugate r := Real.HolderConjugate.conjExponent hq₀
  obtain ⟨K, hK⟩ := h_small_seed_stopped_likelihood_bound q₀ C₀ hq₀.le
  refine ⟨(max K 0) ^ (1 / q₀), ?_⟩
  intro L hL βy βx R hy hyx hx hR hgap hsub f hf
  let cap := ⌊R⌋₊ + 1
  let ρ := fun ω => run (nextBond L cap) ω (rangeCount L * cap)
  let W := fun ω : Config => ((cluster ω 0).encard : ℝ≥0∞)
  let A := {ω | W ω ≤ ENNReal.ofReal R}
  let χy := susceptibility L βy
  let χx := susceptibility L βx
  let μ := percolationMeasure L βy
  let ν := (μ.restrict A).withDensity (fun ω => W ω * χy⁻¹)
  let ell := fun ω => ENNReal.ofReal (ratio L βy βx (ρ ω))
  let G := fun ω => f (disc (ρ ω))
  have hW : Measurable W := measurable_encard_cluster
  have hA : MeasurableSet A := measurableSet_le hW measurable_const
  have hρ : Measurable ρ := measurable_run _ _
  have hell : Measurable ell :=
    (measurable_of_countable (fun T : Transcript => ENNReal.ofReal (ratio L βy βx T))).comp hρ
  have hG : Measurable G := (measurable_of_countable (fun T : Transcript => f (disc T))).comp hρ
  have hχy0 : χy ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L βy)).ne'
  have hχyT : χy ≠ ⊤ := (susceptibility_lt_top
    ((ENNReal.coe_lt_coe.mpr hyx).trans hsub)).ne
  have hmoment :
      (∫⁻ ω in A, W ω * ENNReal.ofReal (ratio L βy βx (ρ ω) ^ q₀) ∂μ) ≤
        ENNReal.ofReal K * χy := by
    have hb := hK L hL βy βx R hy hyx hx hR hgap ∅ 0 (Finset.notMem_empty _)
      (nextBond L cap)
    simp only [Auxiliary271.closeAt_empty, clusterOff_empty, offMoment, pow_one] at hb
    apply hb
    · intro ω m e he
      obtain ⟨_, hfresh, hr, hcross⟩ := query_spec he
      exact ⟨hfresh, hr, by simp, hcross⟩
    · exact fun ω m => stop_of_cap L cap (run (nextBond L cap) ω m)
    · exact stop_at_budget hL cap
    · exact fun ω hω => exhausted hω (stop_at_budget hL cap ω)
  have hm :
      (∫⁻ ω, ell ω ^ q₀ ∂ν) ≤ ENNReal.ofReal (max K 0) := by
    rw [lintegral_normalized μ χy hW (hell.pow_const _)]
    apply (ENNReal.div_le_iff hχy0 hχyT).mpr
    calc
      _ = ∫⁻ ω in A, W ω * ENNReal.ofReal (ratio L βy βx (ρ ω) ^ q₀) ∂μ := by
        apply lintegral_congr
        intro ω
        rw [ENNReal.ofReal_rpow_of_nonneg (ratio_nonneg L βy βx (ρ ω)) hconj.nonneg]
      _ ≤ ENNReal.ofReal K * χy := hmoment
      _ ≤ ENNReal.ofReal (max K 0) * χy :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left K 0)) le_rfl
  have hGpow : (∫⁻ ω, G ω ^ r ∂ν) ≤ volumeBiased L βy f := by
    rw [lintegral_normalized μ χy hW (hG.pow_const _), volumeBiased]
    apply ENNReal.div_le_div_right
    calc
      _ ≤ ∫⁻ ω in A, W ω * G ω ∂μ :=
        lintegral_mono fun _ => mul_le_mul' le_rfl (ENNReal.rpow_le_self_of_le_one (hf _) hconj.symm.lt.le)
      _ = ∫⁻ ω in A, W ω * f (cluster ω 0) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hA, (ae_supported L βy).filter_mono
          (ae_mono Measure.restrict_le_self)] with ω ha hω
        have h := stopped_test hL hR hω
        change W ω * f (disc (ρ ω)) = _
        have hD : disc (ρ ω) = cluster ω 0 := h.2 (h.1.mp ha)
        rw [hD]
      _ ≤ ∫⁻ ω, W ω * f (cluster ω 0) ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hexp : 1 / r = 1 - 1 / q₀ := by simpa only [one_div] using hconj.one_sub_inv.symm
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hell.aemeasurable hG.aemeasurable
  have hmain : (∫⁻ ω, ell ω * G ω ∂ν) ≤
      ENNReal.ofReal ((max K 0) ^ (1 / q₀)) * volumeBiased L βy f ^ (1 / r) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (le_max_right K 0) hconj.one_div_nonneg]
    exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hm hconj.one_div_nonneg)
      (ENNReal.rpow_le_rpow hGpow hconj.symm.one_div_nonneg))
  rw [lintegral_normalized μ χy hW (hell.fun_mul hG), ← small_size_change hL
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hy) βx hR f] at hmain
  rw [hexp] at hmain
  have hmain' := (ENNReal.div_le_iff hχy0 hχyT).mp hmain
  rw [volumeBiased]
  change _ / χx ≤ ENNReal.ofReal ((max K 0) ^ (1 / q₀)) * (χy / χx) *
    (volumeBiased L βy f) ^ (1 - 1 / q₀)
  refine (ENNReal.div_le_div_right hmain' χx).trans_eq ?_
  simp only [div_eq_mul_inv]
  ac_rfl

end Z6
