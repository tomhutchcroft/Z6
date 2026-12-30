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
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.TwoPoint

/-! # Truncated cluster size: intensity derivative bound -/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical
open scoped NNReal ENNReal Topology ComplexConjugate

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

private theorem disc_control (L cap : ℕ) (ω : Config) (n : ℕ) :
    ((disc (run (nextBond L cap) ω n)).Finite ∧
    disc (run (nextBond L cap) ω n) ⊆ cluster ω 0) ∧
    (disc (run (nextBond L cap) ω n)).ncard ≤ cap + 1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa [run, Auxiliary218.runF, disc, singleton_subset_iff] using mem_cluster_self ω (0 : Site)
    · simp [run, Auxiliary218.runF, disc]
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
  let D := (disc_control L cap ω n).1.1.toFinset
  let E := (T.map Prod.fst).toFinset
  have hs (e : E) : ∃ v w, e.1.1 = s(v, w) ∧ v ∈ D ∧ w - v ∈ steps L := by
    obtain ⟨hr, v, w, he, hv⟩ := (queried_spec L cap ω n).2 e
      (List.mem_toFinset.mp e.2)
    exact ⟨v, w, he, (disc_control L cap ω n).1.1.mem_toFinset.mpr hv, displacement_mem he hr⟩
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
  refine (disc_control L cap ω n).1.2.antisymm ?_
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

section Run

local instance instMeasurableSpaceListBondBool : MeasurableSpace (List (Bond × Bool)) := ⊤

local instance instMeasurableSingletonClassListBondBool : MeasurableSingletonClass (List (Bond × Bool)) := ⟨fun _ => trivial⟩

private theorem measurable_run (next : Rule) (n : ℕ) :
    Measurable fun ω => run next ω n :=
  measurable_to_countable' fun T => by
    have h := Auxiliary218.measurableSet_runF (fun _ => next)
      (fun T e => MeasurableSet.const (next T = some e)) n T
    exact (measurable_id.prodMk measurable_id) h

private theorem measurable_comp_run (next : Rule) (n : ℕ) (g : Transcript → ℝ) :
    Measurable fun ω : Config => g (run next ω n) :=
  (measurable_of_countable g).comp (measurable_run next n)

end Run

private theorem run_length_le (next : Rule) (ω : Config) (n : ℕ) :
    (run next ω n).length ≤ n := by
  induction n with
  | zero => simp [run, Auxiliary218.runF]
  | succ n ih =>
    rw [run_succ]
    cases next (run next ω n) with
    | none => exact ih.trans (Nat.le_succ n)
    | some e => simpa using ih

private theorem open_term_bounds {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    0 ≤ x * Real.exp (-(b * x)) / (1 - Real.exp (-(b * x))) ∧
      x * Real.exp (-(b * x)) / (1 - Real.exp (-(b * x))) ≤ b⁻¹ := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hb.le]
  · have hE : Real.exp (-(b * x)) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith
    have hE0 := Real.exp_pos (-(b * x))
    refine ⟨div_nonneg (mul_nonneg hx.le hE0.le) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    have h1 : b * x + 1 ≤ Real.exp (b * x) := by linarith [Real.add_one_le_exp (b * x)]
    have h2 : Real.exp (-(b * x)) * Real.exp (b * x) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : b * (x * Real.exp (-(b * x))) ≤ 1 - Real.exp (-(b * x)) := by
      nlinarith
    calc x * Real.exp (-(b * x)) = b⁻¹ * (b * (x * Real.exp (-(b * x)))) := by
          field_simp
      _ ≤ b⁻¹ * (1 - Real.exp (-(b * x))) := by gcongr

private theorem term_abs_le (L : ℕ) {b : ℝ} (hb : 0 < b) (p : Bond × Bool) :
    |(if p.2 = true then bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
        (1 - Real.exp (-(b * bondRate L p.1))) else -bondRate L p.1)| ≤ b⁻¹ + entryJ L := by
  have hx0 := Auxiliary218.bondRate_nonneg L p.1
  have hJ := Auxiliary218.entryJ_nonneg' L
  have hxJ : bondRate L p.1 ≤ entryJ L := by
    rcases Auxiliary218.bondRate_cases L p.1 with h | h
    · rw [h]; exact hJ
    · rw [h]
  have hbi : 0 ≤ b⁻¹ := (inv_pos.mpr hb).le
  split_ifs
  · obtain ⟨h1, h2⟩ := open_term_bounds hb hx0
    rw [abs_of_nonneg h1]
    linarith
  · rw [abs_neg, abs_of_nonneg hx0]
    linarith

private theorem score_abs_le (L : ℕ) {b : ℝ} (hb : 0 < b) (T : Transcript) :
    |(T.map fun p => if p.2 = true then
        bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
          (1 - Real.exp (-(b * bondRate L p.1)))
      else -bondRate L p.1).sum| ≤ T.length * (b⁻¹ + entryJ L) := by
  induction T with
  | nil => simp
  | cons p T ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith [term_abs_le L hb p]

/-- Cauchy-Schwarz type bound used for the score. -/
private theorem score_bound_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Y S Z : Ω → ℝ) (m : ℕ) {β : ℝ} (hβ : 0 < β)
    (hYm : Measurable Y) (hSm : Measurable S) (hZm : Measurable Z)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hYle : ∀ ω, Y ω ≤ m) (B : ℝ) (hSb : ∀ ω, |S ω| ≤ B)
    (hZ1 : ∀ ω, -1 ≤ Z ω) (hZY : ∀ ω, Z ω ≤ Y ω)
    (hvar : ∫ ω, S ω ^ 2 ∂μ ≤ β⁻¹ ^ 2 * ∫ ω, Z ω ∂μ) :
    |∫ ω, Y ω * S ω ∂μ| ≤ β⁻¹ * Real.sqrt m * ∫ ω, Y ω ∂μ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hY : ∀ ω, Y ω = 0 := fun ω => le_antisymm (by simpa using hYle ω) (hY0 ω)
    simp [hY]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set s := Real.sqrt m with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hmR
  have hs2 : s ^ 2 = m := Real.sq_sqrt hmR.le
  set c : ℝ := (β * s)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hYb : ∀ ω, |Y ω| ≤ m := fun ω => by rw [abs_of_nonneg (hY0 ω)]; exact hYle ω
  have iY : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable m
    (ae_of_all _ fun ω => by simpa using hYb ω)
  have iY2 : Integrable (fun ω => Y ω ^ 2) μ :=
    Integrable.of_bound (hYm.pow_const 2).aestronglyMeasurable ((m : ℝ) ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hYb ω) 2)
  have iS2 : Integrable (fun ω => S ω ^ 2) μ :=
    Integrable.of_bound (hSm.pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2)
  have iYS : Integrable (fun ω => Y ω * S ω) μ :=
    Integrable.of_bound (hYm.mul hSm).aestronglyMeasurable (m * B)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hYb ω) (hSb ω) (abs_nonneg _) (by positivity))
  have iZ : Integrable Z μ :=
    Integrable.of_bound hZm.aestronglyMeasurable (m + 1)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hZ1 ω, hZY ω, hYle ω])
  have hpt : ∀ ω, |Y ω * S ω| ≤ c / 2 * Y ω ^ 2 + 1 / (2 * c) * S ω ^ 2 := by
    intro ω
    rw [abs_mul]
    have hsqY : Y ω ^ 2 = |Y ω| ^ 2 := (sq_abs _).symm
    have hsqS : S ω ^ 2 = |S ω| ^ 2 := (sq_abs _).symm
    rw [hsqY, hsqS]
    have key : c / 2 * |Y ω| ^ 2 + 1 / (2 * c) * |S ω| ^ 2 - |Y ω| * |S ω| =
        (c * |Y ω| - |S ω|) ^ 2 / (2 * c) := by
      field_simp
      ring
    have : 0 ≤ (c * |Y ω| - |S ω|) ^ 2 / (2 * c) := by positivity
    linarith
  have hint1 : |∫ ω, Y ω * S ω ∂μ| ≤ ∫ ω, |Y ω * S ω| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun ω => Y ω * S ω)
  have hint2 : ∫ ω, |Y ω * S ω| ∂μ ≤
      ∫ ω, (c / 2 * Y ω ^ 2 + 1 / (2 * c) * S ω ^ 2) ∂μ :=
    integral_mono iYS.abs ((iY2.const_mul _).add (iS2.const_mul _)) hpt
  rw [integral_add (iY2.const_mul _) (iS2.const_mul _), integral_const_mul,
    integral_const_mul] at hint2
  have hY2 : ∫ ω, Y ω ^ 2 ∂μ ≤ m * ∫ ω, Y ω ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono iY2 (iY.const_mul _) (fun ω => by
      have h1 := hY0 ω
      have h2 := hYle ω
      nlinarith)
  have hZint : ∫ ω, Z ω ∂μ ≤ ∫ ω, Y ω ∂μ := integral_mono iZ iY hZY
  have hI0 : 0 ≤ ∫ ω, Y ω ∂μ := integral_nonneg hY0
  have hβ2 : 0 ≤ β⁻¹ ^ 2 := by positivity
  have hS2 : ∫ ω, S ω ^ 2 ∂μ ≤ β⁻¹ ^ 2 * ∫ ω, Y ω ∂μ :=
    hvar.trans (mul_le_mul_of_nonneg_left hZint hβ2)
  have hfin : c / 2 * (m * ∫ ω, Y ω ∂μ) + 1 / (2 * c) * (β⁻¹ ^ 2 * ∫ ω, Y ω ∂μ) =
      β⁻¹ * s * ∫ ω, Y ω ∂μ := by
    rw [hc, ← hs2]
    field_simp
    ring
  calc |∫ ω, Y ω * S ω ∂μ| ≤ _ := hint1.trans hint2
    _ ≤ c / 2 * (m * ∫ ω, Y ω ∂μ) + 1 / (2 * c) * (β⁻¹ ^ 2 * ∫ ω, Y ω ∂μ) := by
      gcongr
    _ = _ := hfin

/-- The cardinality is truncated before it is converted to a real, so infinite clusters contribute m.
The intensity derivative is the ordinary one even at a finite critical intensity, since the finite
exploration also makes sense above it. -/
theorem truncated_cluster_size_intensity_derivative_bound_of_inputs
    (h_exploration_score : ∀ (L : ℕ) (_hL : 1 ≤ L),
      (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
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
              ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → (β : ℝ) ≤ flowB L β)
    (L : ℕ) (hL : 1 ≤ L) (m : ℕ) (β : ℝ≥0) (hβ : 0 < β)
    (_hβc : (β : ℝ≥0∞) ≤ criticalIntensity L) :
    let X := fun ω : Bond → Bool => ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
    let mean := fun b : ℝ => ∫ ω, X ω ∂percolationMeasure L b.toNNReal
    DifferentiableAt ℝ mean (β : ℝ) ∧
    |deriv mean (β : ℝ)| ≤ (β : ℝ)⁻¹ * Real.sqrt m * mean β := by
  intro X mean
  obtain ⟨hmain, -⟩ := h_exploration_score L hL
  have key := hmain 0 (nextBond L m) (rangeCount L * m)
    (fun T => min ((disc T).ncard : ℝ) m)
    (fun ω => stop_at_budget hL m ω)
    (fun _ _ _ h => (query_spec h).2.1)
    (fun _ _ _ h => by
      obtain ⟨_, _, _, v, w, he, hv, hw⟩ := query_spec h
      exact ⟨v, w, he, hv, hw⟩)
    ⟨m, fun T => by
      rw [abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_right _ _⟩
    (β : ℝ) (NNReal.coe_pos.mpr hβ)
  obtain ⟨hderiv, -, hvar⟩ := key
  have hXY : ∀ b : ℝ≥0, ∀ᵐ ω ∂percolationMeasure L b,
      X ω = min ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) m := by
    intro b
    filter_upwards [ae_supported L b] with ω hω
    have hD := disc_control L m ω (rangeCount L * m)
    have hex := exhausted hω (stop_at_budget hL m ω)
    by_cases hlt : (disc (run (nextBond L m) ω (rangeCount L * m))).ncard < m
    · have hK := hex hlt
      change (((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℕ) : ℝ) = _
      rw [← hK, ← hD.1.1.cast_ncard_eq,
        min_eq_left (by exact_mod_cast hlt.le : (_ : ℕ∞) ≤ (m : ℕ∞)), ENat.toNat_natCast,
        min_eq_left (by exact_mod_cast hlt.le)]
    · have hle : m ≤ (disc (run (nextBond L m) ω (rangeCount L * m))).ncard := not_lt.mp hlt
      have hK : (m : ℕ∞) ≤ (cluster ω 0).encard := by
        calc (m : ℕ∞) ≤ ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℕ∞) := by
              exact_mod_cast hle
          _ = (disc (run (nextBond L m) ω (rangeCount L * m))).encard := hD.1.1.cast_ncard_eq
          _ ≤ _ := Set.encard_le_encard hD.1.2
      change (((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℕ) : ℝ) = _
      rw [min_eq_right hK, ENat.toNat_natCast, min_eq_right (by exact_mod_cast hle)]
  have hmean : mean = fun b : ℝ => ∫ ω, min
      ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) m
        ∂percolationMeasure L b.toNNReal := by
    funext b
    exact integral_congr_ae (hXY _)
  have hd : HasDerivAt mean (∫ ω, min ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) m *
      ((fun T : Transcript => (T.map fun p => if p.2 = true then bondRate L p.1 * Real.exp (-((β : ℝ) * bondRate L p.1)) / (1 - Real.exp (-((β : ℝ) * bondRate L p.1))) else -bondRate L p.1).sum) (run (nextBond L m) ω (rangeCount L * m))) ∂percolationMeasure L β) (β : ℝ) := by
    rw [hmean]
    simp only [Real.toNNReal_coe] at hderiv
    exact hderiv
  have hβ0 : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  have hmβ : mean (β : ℝ) = ∫ ω, min
      ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) m
        ∂percolationMeasure L β := by
    rw [hmean]
    simp only [Real.toNNReal_coe]
  rw [hmβ]
  simp only [Real.toNNReal_coe] at hvar
  have hrun := fun ω : Bond → Bool => run_length_le (nextBond L m) ω (rangeCount L * m)
  exact score_bound_aux (μ := percolationMeasure L β)
    (fun ω => min ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) m)
    (fun ω => ((fun T : Transcript => (T.map fun p => if p.2 = true then bondRate L p.1 * Real.exp (-((β : ℝ) * bondRate L p.1)) / (1 - Real.exp (-((β : ℝ) * bondRate L p.1))) else -bondRate L p.1).sum) (run (nextBond L m) ω (rangeCount L * m))))
    (fun ω => ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) - 1) m hβ0
    (measurable_comp_run (nextBond L m) (rangeCount L * m) fun T => min ((disc T).ncard : ℝ) m)
    (measurable_comp_run (nextBond L m) (rangeCount L * m) (fun T : Transcript => (T.map fun p => if p.2 = true then bondRate L p.1 * Real.exp (-((β : ℝ) * bondRate L p.1)) / (1 - Real.exp (-((β : ℝ) * bondRate L p.1))) else -bondRate L p.1).sum))
    (measurable_comp_run (nextBond L m) (rangeCount L * m) fun T => ((disc T).ncard : ℝ) - 1)
    (fun ω => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun ω => min_le_right _ _)
    ((rangeCount L * m : ℕ) * ((β : ℝ)⁻¹ + entryJ L))
    (fun ω => (score_abs_le L hβ0 _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hrun ω)
        (by have := Auxiliary218.entryJ_nonneg' L; positivity)))
    (fun ω => by linarith [(Nat.cast_nonneg (α := ℝ) ((disc (run (nextBond L m) ω
      (rangeCount L * m))).ncard))])
    (fun ω => by
      have h := (disc_control L m ω (rangeCount L * m)).2
      have h' : ((disc (run (nextBond L m) ω (rangeCount L * m))).ncard : ℝ) ≤ m + 1 := by
        exact_mod_cast h
      exact le_min (by linarith) (by linarith))
    hvar

end Z6
