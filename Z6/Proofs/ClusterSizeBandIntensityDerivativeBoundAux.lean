module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.External.Prokhorov
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Statements.IsISELaw
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.TwoPoint
import Z6.Model.Monotonicity
import Z6.Bridge.Law
import Z6.Bridge.Moments

/-! # Cluster size band: intensity derivative bound (helper module) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary797

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Transcript := List (Bond × Bool)
abbrev Rule := Transcript → Option Bond

abbrev run (next : Rule) (ω : Config) (n : ℕ) : Transcript :=
  Auxiliary218.runF (fun _ => next) (ω, ω) n

theorem run_succ (next : Rule) (ω : Config) (n : ℕ) :
    run next ω (n + 1) =
      (next (run next ω n)).elim (run next ω n) fun e => run next ω n ++ [(e, ω e)] :=
  Auxiliary218.runF_succ (fun _ => next) (ω, ω) n

theorem run_length_of_query {next : Rule} {ω : Config} {n : ℕ}
    (h : next (run next ω n) ≠ none) : (run next ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hn : next (run next ω n) with
    | none => exact (h (by simp [run_succ, hn])).elim
    | some e => simp [run_succ, hn, ih (by simp [hn])]

def disc (T : Transcript) : Set Site :=
  insert 0 {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

theorem disc_insert_answer (T : Transcript) (e : Bond) (b : Bool) :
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

def Candidate (L : ℕ) (T : Transcript) (e : Bond) : Prop :=
  e ∉ T.map Prod.fst ∧ 0 < bondRate L e ∧
    ∃ v w, e.1 = s(v, w) ∧ v ∈ disc T ∧ w ∉ disc T

noncomputable def nextBond (L cap : ℕ) (T : Transcript) : Option Bond :=
  if h : (disc T).ncard < cap ∧ ∃ e, Candidate L T e then
    some (Classical.choose h.2)
  else none

theorem query_spec {L cap : ℕ} {T : Transcript} {e : Bond}
    (h : nextBond L cap T = some e) : (disc T).ncard < cap ∧ Candidate L T e := by
  unfold nextBond at h
  split at h
  · cases h
    exact ⟨‹_ ∧ _›.1, Classical.choose_spec ‹_ ∧ _›.2⟩
  · cases h

theorem disc_control (L cap : ℕ) (hcap1 : 1 ≤ cap) (ω : Config) (n : ℕ) :
    ((disc (run (nextBond L cap) ω n)).Finite ∧
    disc (run (nextBond L cap) ω n) ⊆ cluster ω 0) ∧
    (disc (run (nextBond L cap) ω n)).ncard ≤ cap := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa [run, Auxiliary218.runF, disc, singleton_subset_iff] using mem_cluster_self ω (0 : Site)
    · simpa [run, Auxiliary218.runF, disc] using hcap1
  | succ n ih =>
    cases h : nextBond L cap (run (nextBond L cap) ω n) with
    | none => simpa only [run_succ, h, Option.elim_none] using ih
    | some e =>
      obtain ⟨hlt, _, _, v, w, he, hv, _⟩ := query_spec h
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
        exact ⟨⟨ih.1.1.insert w,
          insert_subset (Auxiliary218.mem_cluster_of_bond e he (ih.1.2 hv) hb) ih.1.2⟩,
          (Set.ncard_insert_le _ _).trans (by omega)⟩

theorem queried_spec (L cap : ℕ) (ω : Config) (n : ℕ) :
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

noncomputable def steps (L : ℕ) : Finset Site :=
  (Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))).erase 0

theorem card_steps (L : ℕ) : (steps L).card = rangeCount L := by
  have hz : (0 : Site) ∈ Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)) := by
    rw [Finset.mem_Icc]
    constructor <;> intro i <;> simp
  have hc : (Finset.Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    have : (L : ℤ) + 1 - -(L : ℤ) = ((2 * L + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [steps, Finset.card_erase_of_mem hz, Pi.card_Icc]
  simp [hc, rangeCount]

theorem displacement_mem {L : ℕ} {e : Bond} {v w : Site}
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
theorem length_le (L cap : ℕ) (hcap1 : 1 ≤ cap) (ω : Config) (n : ℕ) :
    (run (nextBond L cap) ω n).length ≤
      rangeCount L * (disc (run (nextBond L cap) ω n)).ncard := by
  let T := run (nextBond L cap) ω n
  let D := (disc_control L cap hcap1 ω n).1.1.toFinset
  let E := (T.map Prod.fst).toFinset
  have hs (e : E) : ∃ v w, e.1.1 = s(v, w) ∧ v ∈ D ∧ w - v ∈ steps L := by
    obtain ⟨hr, v, w, he, hv⟩ := (queried_spec L cap ω n).2 e
      (List.mem_toFinset.mp e.2)
    exact ⟨v, w, he, (disc_control L cap hcap1 ω n).1.1.mem_toFinset.mpr hv, displacement_mem he hr⟩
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

theorem stop_at_budget {L : ℕ} (hL : 1 ≤ L) (cap : ℕ) (hcap1 : 1 ≤ cap) (ω : Config) :
    nextBond L cap (run (nextBond L cap) ω (rangeCount L * cap)) = none := by
  cases h : nextBond L cap (run (nextBond L cap) ω (rangeCount L * cap)) with
  | none => rfl
  | some e =>
    have hl := length_le L cap hcap1 ω (rangeCount L * cap)
    rw [run_length_of_query (by rw [h]; exact Option.some_ne_none e)] at hl
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (query_spec h).1 (rangeCount_pos hL)) hl).elim

theorem exhausted {L cap n : ℕ} (hcap1 : 1 ≤ cap) {ω : Config}
    (hω : ∀ e, ω e = true → 0 < bondRate L e)
    (hstop : nextBond L cap (run (nextBond L cap) ω n) = none)
    (hcap : (disc (run (nextBond L cap) ω n)).ncard < cap) :
    disc (run (nextBond L cap) ω n) = cluster ω 0 := by
  refine (disc_control L cap hcap1 ω n).1.2.antisymm ?_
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

theorem ae_supported (L : ℕ) (β : ℝ≥0) :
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

theorem run_length_le (next : Rule) (ω : Config) (n : ℕ) :
    (run next ω n).length ≤ n := by
  induction n with
  | zero => simp [run, Auxiliary218.runF]
  | succ n ih =>
    rw [run_succ]
    cases h : next (run next ω n) with
    | none => simp only [Option.elim_none]; omega
    | some e => simp only [Option.elim_some, List.length_append, List.length_singleton]; omega

theorem measurableSet_run (next : Rule) (n : ℕ) (T : Transcript) :
    MeasurableSet {ω : Config | run next ω n = T} :=
  (measurable_id.prodMk measurable_id)
    (Auxiliary218.measurableSet_runF (fun _ => next) (fun _ _ => MeasurableSet.const _) n T)

theorem measurableSet_run_pred (next : Rule) (n : ℕ) (P : Transcript → Prop) :
    MeasurableSet {ω : Config | P (run next ω n)} := by
  have : {ω : Config | P (run next ω n)} = ⋃ T ∈ {T | P T}, {ω | run next ω n = T} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun T _ => measurableSet_run next n T

theorem measurable_run_comp {α : Type*} [MeasurableSpace α] (next : Rule) (n : ℕ)
    (g : Transcript → α) : Measurable fun ω : Config => g (run next ω n) :=
  fun B _ => measurableSet_run_pred next n (fun T => g T ∈ B)

noncomputable def scoreF (L : ℕ) (b : ℝ) (T : Transcript) : ℝ :=
  (T.map fun p => if p.2 = true then
      bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
        (1 - Real.exp (-(b * bondRate L p.1)))
    else -bondRate L p.1).sum

noncomputable def scoreB (L : ℕ) (b : ℝ) : ℝ :=
  |entryJ L| + |entryJ L * Real.exp (-(b * entryJ L)) / (1 - Real.exp (-(b * entryJ L)))|

theorem abs_term_le (L : ℕ) (b : ℝ) (p : Bond × Bool) :
    |(if p.2 = true then
      bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
        (1 - Real.exp (-(b * bondRate L p.1)))
    else -bondRate L p.1)| ≤ scoreB L b := by
  unfold scoreB
  have h1 := abs_nonneg (entryJ L)
  have h2 := abs_nonneg (entryJ L * Real.exp (-(b * entryJ L)) / (1 - Real.exp (-(b * entryJ L))))
  rcases Auxiliary218.bondRate_cases L p.1 with h | h
  · rw [h]
    split_ifs <;> simp <;> linarith
  · rw [h]
    split_ifs
    · linarith
    · rw [abs_neg]; linarith

theorem abs_scoreF_le (L : ℕ) (b : ℝ) (T : Transcript) :
    |scoreF L b T| ≤ T.length * scoreB L b := by
  induction T with
  | nil => simp [scoreF]
  | cons p T ih =>
    have h := abs_term_le L b p
    have : scoreF L b (p :: T) = (if p.2 = true then
      bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
        (1 - Real.exp (-(b * bondRate L p.1)))
    else -bondRate L p.1) + scoreF L b T := by simp [scoreF]
    rw [this]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ scoreB L b + T.length * scoreB L b := add_le_add h ih
      _ = ((p :: T).length : ℝ) * scoreB L b := by simp; ring

theorem integrable_of_abs_le {μ : Measure Config} [IsFiniteMeasure μ] {f : Config → ℝ}
    (hf : Measurable f) {C : ℝ} (h : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using h ω)

noncomputable def Yfun (m : ℕ) (G : Finset Site → ℝ) (T : Transcript) : ℝ :=
  if (disc T).ncard < m then finLift G (disc T) else 0

theorem abs_Yfun_le {m : ℕ} {G : Finset Site → ℝ} (hG : ∀ S, |G S| ≤ 1)
    (T : Transcript) : |Yfun m G T| ≤ 1 := by
  unfold Yfun finLift
  split_ifs
  · exact hG _
  · simp
  · simp

theorem disc_cases {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) {ω : Config}
    (hω : ∀ e, ω e = true → 0 < bondRate L e) :
    (disc (run (nextBond L m) ω (rangeCount L * m)) = cluster ω 0 ∧
      (disc (run (nextBond L m) ω (rangeCount L * m))).ncard < m) ∨
    (disc (run (nextBond L m) ω (rangeCount L * m))).ncard = m := by
  by_cases hlt : (disc (run (nextBond L m) ω (rangeCount L * m))).ncard < m
  · exact Or.inl ⟨exhausted hm hω (stop_at_budget hL m hm ω) hlt, hlt⟩
  · exact Or.inr (le_antisymm (disc_control L m hm ω _).2 (not_lt.mp hlt))

theorem finLift_cluster_eq {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    {G : Finset Site → ℝ} (hG0 : ∀ S : Finset Site, m ≤ S.card → G S = 0) {ω : Config}
    (hω : ∀ e, ω e = true → 0 < bondRate L e) :
    finLift G (cluster ω 0) = Yfun m G (run (nextBond L m) ω (rangeCount L * m)) := by
  rcases disc_cases hL hm hω with ⟨hd, hlt⟩ | hc
  · have hlt' : (cluster ω 0).ncard < m := hd ▸ hlt
    simp only [Yfun, hd, hlt', ↓reduceIte]
  · have hnot : ¬ (disc (run (nextBond L m) ω (rangeCount L * m))).ncard < m := by omega
    simp only [Yfun, hnot, ↓reduceIte]
    by_cases hfin : (cluster ω 0).Finite
    · rw [finLift]; simp only [hfin, ↓reduceDIte]
      apply hG0
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      calc m = _ := hc.symm
        _ ≤ _ := Set.ncard_le_ncard (disc_control L m hm ω _).1.2 hfin
    · rw [finLift]; simp only [hfin, ↓reduceDIte]

theorem cauchy_schwarz {μ : Measure Config} {f g : Config → ℝ}
    (hf : Integrable (fun ω => f ω ^ 2) μ) (hg : Integrable (fun ω => g ω ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have key : ∀ t : ℝ, 0 ≤ (∫ ω, f ω ^ 2 ∂μ) * (t * t) + (-2 * ∫ ω, f ω * g ω ∂μ) * t +
      ∫ ω, g ω ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have e : ∀ ω, (t * f ω - g ω) ^ 2 =
        (t * t) * f ω ^ 2 - (2 * t) * (f ω * g ω) + g ω ^ 2 := fun ω => by ring
    simp_rw [e] at h0
    have h1 : Integrable (fun ω => (t * t) * f ω ^ 2) μ := hf.const_mul _
    have h2 : Integrable (fun ω => (2 * t) * (f ω * g ω)) μ := hfg.const_mul _
    have h3 : Integrable (fun ω => (t * t) * f ω ^ 2 - (2 * t) * (f ω * g ω)) μ := h1.sub h2
    rw [integral_add h3 hg, integral_sub h1 h2, integral_const_mul,
      integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  have hI : (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
    unfold discrim at hd
    nlinarith
  calc |∫ ω, f ω * g ω ∂μ| = Real.sqrt ((∫ ω, f ω * g ω ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ) := Real.sqrt_le_sqrt hI
    _ = _ := Real.sqrt_mul hA _

def ScoreOut (L m : ℕ) (G : Finset Site → ℝ) : Prop :=
  ∀ β : ℝ, 0 < β →
      HasDerivAt (fun b : ℝ => ∫ ω, Yfun m G (run (nextBond L m) ω (rangeCount L * m))
          ∂percolationMeasure L b.toNNReal)
        (∫ ω, Yfun m G (run (nextBond L m) ω (rangeCount L * m)) *
          scoreF L β (run (nextBond L m) ω (rangeCount L * m))
          ∂percolationMeasure L β.toNNReal) β ∧
      ∫ ω, scoreF L β (run (nextBond L m) ω (rangeCount L * m))
          ∂percolationMeasure L β.toNNReal = 0 ∧
      ∫ ω, scoreF L β (run (nextBond L m) ω (rangeCount L * m)) ^ 2
          ∂percolationMeasure L β.toNNReal ≤
        β⁻¹ ^ 2 * ∫ ω, (((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) - 1)
          ∂percolationMeasure L β.toNNReal

theorem score_inst {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (hm : 1 ≤ m) (G : Finset Site → ℝ)
    (hG : ∀ S, |G S| ≤ 1)
    (h : (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
        (Y : List (Bond × Bool) → ℝ),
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
        ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
        ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
          β⁻¹ ^ 2 *
            ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal)) :
    ScoreOut L m G := by
  unfold ScoreOut
  have key := h 0 (nextBond L m) (rangeCount L * m) (Yfun m G)
  dsimp only at key
  refine key ?_ ?_ ?_ ⟨1, abs_Yfun_le hG⟩
  · exact fun ω => stop_at_budget hL m hm ω
  · intro ω k e hk
    exact (query_spec hk).2.1
  · intro ω k e hk
    obtain ⟨_, _, v, w, he, hv, hw⟩ := (query_spec hk).2
    exact ⟨v, w, he, hv, hw⟩

noncomputable def Xf (m : ℕ) (ω : Config) : ℝ :=
  ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)

theorem measurable_Xf (m : ℕ) : Measurable (Xf m) :=
  (measurable_from_top (f := fun e : ℕ∞ => ((min e (m : ℕ∞)).toNat : ℝ))).comp
    (measurable_encard.comp (Bridge.measurable_cluster 0))

theorem Xf_nonneg (m : ℕ) (ω : Config) : 0 ≤ Xf m ω := Nat.cast_nonneg _

theorem Xf_le (m : ℕ) (ω : Config) : Xf m ω ≤ m := by
  unfold Xf
  have := ENat.toNat_le_toNat (min_le_right (cluster ω 0).encard (m : ℕ∞)) (ENat.natCast_ne_top m)
  rw [ENat.toNat_natCast] at this
  exact_mod_cast this

theorem ncard_disc_le_Xf {L m : ℕ} (hm : 1 ≤ m) (ω : Config) :
    ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) ≤ Xf m ω := by
  have hc := disc_control L m hm ω (rangeCount L * m)
  have h1 : ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℕ∞) ≤
      min (cluster ω 0).encard (m : ℕ∞) :=
    le_min (by rw [hc.1.1.cast_ncard_eq]; exact Set.encard_le_encard hc.1.2)
      (by exact_mod_cast hc.2)
  have h2 := ENat.toNat_le_toNat h1
    (ne_top_of_le_ne_top (ENat.natCast_ne_top m) (min_le_right _ _))
  rw [ENat.toNat_natCast] at h2
  unfold Xf
  exact_mod_cast h2

theorem scoreB_nonneg (L : ℕ) (b : ℝ) : 0 ≤ scoreB L b :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem le_of_Yfun_ne_zero {m k : ℕ} {G : Finset Site → ℝ}
    (hGk : ∀ S : Finset Site, G S ≠ 0 → k ≤ S.card) {T : Transcript}
    (hne : Yfun m G T ≠ 0) : k ≤ (disc T).ncard := by
  unfold Yfun at hne
  by_cases hlt : (disc T).ncard < m
  · simp only [hlt, ↓reduceIte] at hne
    unfold finLift at hne
    by_cases hf : (disc T).Finite
    · simp only [hf, ↓reduceDIte] at hne
      have := hGk _ hne
      rwa [← Set.ncard_eq_toFinset_card _ hf] at this
    · simp [hf] at hne
  · simp [hlt] at hne

theorem band_core {L : ℕ} (hL : 1 ≤ L) {m k : ℕ} (hm : 1 ≤ m) {G : Finset Site → ℝ}
    (hG : ∀ S, |G S| ≤ 1) (hG0 : ∀ S : Finset Site, m ≤ S.card → G S = 0)
    (hGk : ∀ S : Finset Site, G S ≠ 0 → k ≤ S.card) (hsc : ScoreOut L m G) (β : ℝ≥0)
    (hβ : 0 < (β : ℝ)) :
    Integrable (fun ω : Config => finLift G (cluster ω 0)) (percolationMeasure L β) ∧
    DifferentiableAt ℝ
      (fun b : ℝ => ∫ ω, finLift G (cluster ω 0) ∂percolationMeasure L b.toNNReal) (β : ℝ) ∧
    |deriv (fun b : ℝ => ∫ ω, finLift G (cluster ω 0) ∂percolationMeasure L b.toNNReal)
        (β : ℝ)| ≤
      (β : ℝ)⁻¹ * Real.sqrt
        ((percolationMeasure L β {ω | ((k : ℕ) : ℕ∞) ≤ (cluster ω 0).encard}).toReal *
          ∫ ω, Xf m ω ∂percolationMeasure L β) := by
  have hmean : (fun b : ℝ => ∫ ω, finLift G (cluster ω 0) ∂percolationMeasure L b.toNNReal) =
      fun b : ℝ => ∫ ω, Yfun m G (run (nextBond L m) ω (rangeCount L * m))
        ∂percolationMeasure L b.toNNReal :=
    funext fun b => integral_congr_ae ((ae_supported L b.toNNReal).mono fun ω hω =>
      finLift_cluster_eq hL hm hG0 hω)
  have hYm : Measurable fun ω : Config => Yfun m G (run (nextBond L m) ω (rangeCount L * m)) :=
    measurable_run_comp _ _ _
  have hsm : Measurable fun ω : Config =>
      scoreF L (β : ℝ) (run (nextBond L m) ω (rangeCount L * m)) :=
    measurable_run_comp _ _ (scoreF L (β : ℝ))
  obtain ⟨hd, -, hv⟩ := hsc (β : ℝ) hβ
  simp only [Real.toNNReal_coe] at hd hv
  have hYi : Integrable (fun ω : Config => Yfun m G (run (nextBond L m) ω (rangeCount L * m)))
      (percolationMeasure L β) := integrable_of_abs_le hYm fun _ => abs_Yfun_le hG _
  refine ⟨?_, ?_, ?_⟩
  · exact hYi.congr ((ae_supported L β).mono fun ω hω =>
      (finLift_cluster_eq hL hm hG0 hω).symm)
  · rw [hmean]; exact hd.differentiableAt
  rw [hmean, hd.deriv]
  have hbd : ∀ ω : Config, |scoreF L (β : ℝ) (run (nextBond L m) ω (rangeCount L * m))| ≤
      ((rangeCount L * m : ℕ) : ℝ) * scoreB L (β : ℝ) := fun ω =>
    (abs_scoreF_le _ _ _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast run_length_le _ _ _) (scoreB_nonneg _ _))
  have hsi2 : Integrable (fun ω : Config =>
      scoreF L (β : ℝ) (run (nextBond L m) ω (rangeCount L * m)) ^ 2) (percolationMeasure L β) :=
    integrable_of_abs_le (hsm.pow_const 2) (C := (((rangeCount L * m : ℕ) : ℝ) *
      scoreB L (β : ℝ)) ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd ω) 2
  have hYsi : Integrable (fun ω : Config =>
      Yfun m G (run (nextBond L m) ω (rangeCount L * m)) *
        scoreF L (β : ℝ) (run (nextBond L m) ω (rangeCount L * m))) (percolationMeasure L β) :=
    integrable_of_abs_le (hYm.mul hsm) (C := 1 * (((rangeCount L * m : ℕ) : ℝ) *
      scoreB L (β : ℝ))) fun ω => by
      rw [abs_mul]; exact mul_le_mul (abs_Yfun_le hG _) (hbd ω) (abs_nonneg _) zero_le_one
  have hYi2 : Integrable (fun ω : Config =>
      Yfun m G (run (nextBond L m) ω (rangeCount L * m)) ^ 2) (percolationMeasure L β) :=
    integrable_of_abs_le (hYm.pow_const 2) (C := 1) fun ω => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_Yfun_le hG _)
  have CS := cauchy_schwarz hYi2 hsi2 hYsi
  -- the tail factor
  have hS'm : MeasurableSet {ω : Config | k ≤ (disc (run (nextBond L m) ω
      (rangeCount L * m))).ncard} :=
    measurableSet_run_pred _ _ (fun T => k ≤ (disc T).ncard)
  have hpt : ∀ ω : Config, Yfun m G (run (nextBond L m) ω (rangeCount L * m)) ^ 2 ≤
      {ω : Config | k ≤ (disc (run (nextBond L m) ω (rangeCount L * m))).ncard}.indicator
        (1 : Config → ℝ) ω := by
    intro ω
    by_cases h : ω ∈ {ω : Config | k ≤ (disc (run (nextBond L m) ω
      (rangeCount L * m))).ncard}
    · rw [Set.indicator_of_mem h]
      exact ((sq_le_one_iff_abs_le_one _).2 (abs_Yfun_le hG _))
    · rw [Set.indicator_of_notMem h]
      have : Yfun m G (run (nextBond L m) ω (rangeCount L * m)) = 0 := by
        by_contra hne
        exact h (le_of_Yfun_ne_zero hGk hne)
      rw [this]; simp
  have hY2 : ∫ ω, Yfun m G (run (nextBond L m) ω (rangeCount L * m)) ^ 2
        ∂percolationMeasure L β ≤
      (percolationMeasure L β {ω | ((k : ℕ) : ℕ∞) ≤ (cluster ω 0).encard}).toReal := by
    calc _ ≤ ∫ ω, {ω : Config | k ≤ (disc (run (nextBond L m) ω
          (rangeCount L * m))).ncard}.indicator (1 : Config → ℝ) ω ∂percolationMeasure L β :=
          integral_mono hYi2 ((integrable_const (1 : ℝ)).indicator hS'm) hpt
      _ = (percolationMeasure L β).real {ω : Config | k ≤ (disc (run (nextBond L m) ω
          (rangeCount L * m))).ncard} := integral_indicator_one hS'm
      _ ≤ _ := by
        rw [measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        refine (ae_supported L β).mono fun ω _ hmem => ?_
        have hc := disc_control L m hm ω (rangeCount L * m)
        show ((k : ℕ) : ℕ∞) ≤ (cluster ω 0).encard
        calc ((k : ℕ) : ℕ∞) ≤ ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℕ∞) :=
              by exact_mod_cast hmem
          _ = (disc (run (nextBond L m) ω (rangeCount L * m))).encard := hc.1.1.cast_ncard_eq
          _ ≤ _ := Set.encard_le_encard hc.1.2
  -- the mean factor
  have hXi : Integrable (Xf m) (percolationMeasure L β) :=
    integrable_of_abs_le (measurable_Xf m) (C := m) fun ω => by
      rw [abs_of_nonneg (Xf_nonneg _ _)]; exact Xf_le _ _
  have hni : Integrable (fun ω : Config =>
      (((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) - 1))
      (percolationMeasure L β) :=
    integrable_of_abs_le (measurable_run_comp _ _ (fun T => (((disc T).ncard : ℝ) - 1)))
      (C := m) fun ω => by
      have hc := (disc_control L m hm ω (rangeCount L * m)).2
      have h1 : ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) ≤ m := by
        exact_mod_cast hc
      have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h3 := Nat.cast_nonneg (α := ℝ) (disc (run (nextBond L m) ω (rangeCount L * m))).ncard
      rw [abs_le]; constructor <;> linarith
  have hnX : ∫ ω, (((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) - 1)
      ∂percolationMeasure L β ≤ ∫ ω, Xf m ω ∂percolationMeasure L β :=
    integral_mono hni hXi fun ω => by
      have := ncard_disc_le_Xf (L := L) hm ω
      linarith
  have hS2 : Real.sqrt (∫ ω, scoreF L (β : ℝ)
      (run (nextBond L m) ω (rangeCount L * m)) ^ 2 ∂percolationMeasure L β) ≤
      (β : ℝ)⁻¹ * Real.sqrt (∫ ω, Xf m ω ∂percolationMeasure L β) := by
    have h1 := hv.trans (mul_le_mul_of_nonneg_left hnX (by positivity))
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine CS.trans ?_
  calc _ ≤ Real.sqrt (percolationMeasure L β {ω | ((k : ℕ) : ℕ∞) ≤ (cluster ω 0).encard}).toReal *
        ((β : ℝ)⁻¹ * Real.sqrt (∫ ω, Xf m ω ∂percolationMeasure L β)) :=
        mul_le_mul (Real.sqrt_le_sqrt hY2) hS2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul ENNReal.toReal_nonneg]; ring

noncomputable def ell (x : ℝ) : ℝ := (Real.log x / 2) ^ (2 / 7 : ℝ)

theorem ell_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ ell x :=
  Real.rpow_nonneg (by have := Real.log_nonneg hx; positivity) _

theorem ell_le {x n : ℝ} (hx : 1 ≤ x) (hxn : x ≤ n ^ 2) (hn : 1 ≤ n) :
    ell x ≤ 2 * ell n := by
  have hl : Real.log x ≤ 2 * Real.log n := by
    have := Real.log_le_log (by linarith) hxn
    rw [Real.log_pow] at this
    exact_mod_cast this
  have hlx := Real.log_nonneg hx
  have hln := Real.log_nonneg hn
  unfold ell
  calc (Real.log x / 2) ^ (2 / 7 : ℝ) ≤ (Real.log n) ^ (2 / 7 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = (2 * (Real.log n / 2)) ^ (2 / 7 : ℝ) := by congr 1; ring
    _ = 2 ^ (2 / 7 : ℝ) * (Real.log n / 2) ^ (2 / 7 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 * (Real.log n / 2) ^ (2 / 7 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        calc (2 : ℝ) ^ (2 / 7 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2

theorem final_bound {C₁ Q βc β n k m t e : ℝ} (hC₁ : 0 < C₁) (hQ : 0 ≤ Q)
    (hβc : 0 < βc) (hβ : βc / 2 ≤ β) (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hm2 : 2 ≤ m)
    (hkn : k ≤ n ^ 2) (hmn : m ≤ n ^ 2) (hmk : m ≤ Q * k) (he0 : 0 ≤ e)
    (ht : t ≤ C₁ * ell k / Real.sqrt k) (he : e ≤ C₁ * Real.sqrt m * ell m) :
    β⁻¹ * Real.sqrt (t * e) ≤ (4 * C₁ * (Q + 1) / βc) * ell n := by
  have hellk := ell_le (by linarith) hkn hn
  have hellm := ell_le (by linarith) hmn hn
  have hk0 : 0 ≤ ell k := ell_nonneg (by linarith)
  have hm0 : 0 ≤ ell m := ell_nonneg (by linarith)
  have hn0 : 0 ≤ ell n := ell_nonneg hn
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have hsm : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hsmk : Real.sqrt m / Real.sqrt k ≤ Real.sqrt Q := by
    rw [div_le_iff₀ hsk]
    calc Real.sqrt m ≤ Real.sqrt (Q * k) := Real.sqrt_le_sqrt hmk
      _ = Real.sqrt Q * Real.sqrt k := Real.sqrt_mul hQ _
  have hP : t * e ≤ (2 * C₁ * ell n) ^ 2 * Real.sqrt Q := by
    calc t * e ≤ (C₁ * ell k / Real.sqrt k) * (C₁ * Real.sqrt m * ell m) :=
          mul_le_mul ht he he0 (by positivity)
      _ = (C₁ * C₁ * ell k * ell m) * (Real.sqrt m / Real.sqrt k) := by field_simp
      _ ≤ (C₁ * C₁ * ell k * ell m) * Real.sqrt Q :=
          mul_le_mul_of_nonneg_left hsmk (by positivity)
      _ ≤ (C₁ * C₁ * (2 * ell n) * (2 * ell n)) * Real.sqrt Q := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have h1 : ell k * ell m ≤ (2 * ell n) * (2 * ell n) :=
            mul_le_mul hellk hellm hm0 (by positivity)
          calc C₁ * C₁ * ell k * ell m = (C₁ * C₁) * (ell k * ell m) := by ring
            _ ≤ (C₁ * C₁) * ((2 * ell n) * (2 * ell n)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
      _ = _ := by ring
  have hsq : Real.sqrt (Real.sqrt Q) ≤ Q + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : ((Q + 1) ^ 2) ^ 2 = Q ^ 4 + 4 * Q ^ 3 + 6 * Q ^ 2 + 4 * Q + 1 := by ring
    rw [this]
    nlinarith [pow_nonneg hQ 2, pow_nonneg hQ 3, pow_nonneg hQ 4]
  have hrt : Real.sqrt (t * e) ≤ 2 * C₁ * ell n * (Q + 1) := by
    calc Real.sqrt (t * e) ≤ Real.sqrt ((2 * C₁ * ell n) ^ 2 * Real.sqrt Q) :=
          Real.sqrt_le_sqrt hP
      _ = 2 * C₁ * ell n * Real.sqrt (Real.sqrt Q) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ 2 * C₁ * ell n * (Q + 1) := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hβ0 : 0 < β := by linarith
  have hinv : β⁻¹ ≤ 2 / βc := by
    rw [inv_eq_one_div, div_le_div_iff₀ hβ0 hβc]
    linarith
  calc β⁻¹ * Real.sqrt (t * e) ≤ (2 / βc) * (2 * C₁ * ell n * (Q + 1)) :=
        mul_le_mul hinv hrt (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

theorem integral_Xf_mono (L m : ℕ) {β β' : ℝ≥0} (h : β ≤ β') :
    ∫ ω, Xf m ω ∂percolationMeasure L β ≤ ∫ ω, Xf m ω ∂percolationMeasure L β' := by
  have hint : ∀ b : ℝ≥0, ∫ ω, Xf m ω ∂percolationMeasure L b =
      (∫⁻ ω, ENNReal.ofReal (Xf m ω) ∂percolationMeasure L b).toReal := fun b =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (Xf_nonneg m))
      (measurable_Xf m).aestronglyMeasurable
  rw [hint, hint]
  refine ENNReal.toReal_mono ?_ ?_
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := m)) ?_
    calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (m : ℝ) ∂percolationMeasure L β' :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Xf_le m ω)
      _ = _ := by simp
  · refine lintegral_cluster_mono L h (Φ := fun K => ENNReal.ofReal (((min K.encard (m : ℕ∞)).toNat : ℝ)))
      ((measurable_from_top (f := fun e : ℕ∞ =>
        ENNReal.ofReal (((min e (m : ℕ∞)).toNat : ℝ)))).comp measurable_encard) ?_
    intro K K' hKK'
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : min K.encard (m : ℕ∞) ≤ min K'.encard (m : ℕ∞) :=
      min_le_min (Set.encard_le_encard hKK') le_rfl
    exact_mod_cast ENat.toNat_le_toNat h1
      (ne_top_of_le_ne_top (ENat.natCast_ne_top m) (min_le_right _ _))

end Auxiliary797

end Z6
