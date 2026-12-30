module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Bridge.Critical
import Z6.Bridge.Law
import Z6.Combinatorics.TreeWitnesses
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Transcript score moments

The exploration score is a martingale for the filtration of transcripts.
The discovered set bounds the number of open answers. The interaction row sums
control the sum of the squared rates of closed answers.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

universe u

namespace Z6

namespace Auxiliary108

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Transcript := List (Bond × Bool)
private abbrev Rule := Transcript → Option Bond

private def run (next : Rule) (ω : Config) (n : ℕ) : Transcript :=
  (fun T : Transcript => (next T).elim T fun e => T ++ [(e, ω e)])^[n] []

private theorem run_succ (next : Rule) (ω : Config) (n : ℕ) :
    run next ω (n + 1) =
      (next (run next ω n)).elim (run next ω n) fun e => run next ω n ++ [(e, ω e)] :=
  Function.iterate_succ_apply' _ _ _

private theorem run_length_le (next : Rule) (ω : Config) (n : ℕ) :
    (run next ω n).length ≤ n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run_succ]
    cases next (run next ω n) <;> simp <;> omega

private theorem run_length_of_query {next : Rule} {ω : Config} {n : ℕ}
    (h : next (run next ω n) ≠ none) : (run next ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hn : next (run next ω n) with
    | none => exact (h (by simp [run_succ, hn])).elim
    | some e => simp [run_succ, hn, ih (by simp [hn])]

private theorem run_take (next : Rule) (ω : Config) (n : ℕ) :
    (run next ω (n + 1)).take n = run next ω n := by
  cases hn : next (run next ω n) with
  | none => simpa [run_succ, hn] using run_length_le next ω n
  | some e =>
    have hl := run_length_of_query (next := next) (ω := ω) (n := n) (by simp [hn])
    rw [run_succ, hn, Option.elim_some]
    calc
      _ = (run next ω n ++ [(e, ω e)]).take (run next ω n).length :=
        congrArg (fun k => (run next ω n ++ [(e, ω e)]).take k) hl.symm
      _ = _ := by simp

private theorem mem_run_succ (next : Rule) (ω : Config) (n : ℕ) :
    ∀ p ∈ run next ω n, p ∈ run next ω (n + 1) := by
  intro p hp
  rw [← run_take next ω n] at hp
  exact List.mem_of_mem_take hp

private theorem run_answer {next : Rule} {ω : Config} {p : Bond × Bool} {n : ℕ}
    (hp : p ∈ run next ω n) : ω p.1 = p.2 := by
  induction n with
  | zero => simp [run] at hp
  | succ n ih =>
    cases hn : next (run next ω n) with
    | none => exact ih (by simpa [run_succ, hn] using hp)
    | some e =>
      simp only [run_succ, hn, Option.elim_some, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ih hp
      · rfl

private theorem run_congr (next : Rule) (ω ω' : Config) (n : ℕ)
    (h : ∀ p ∈ run next ω n, ω p.1 = ω' p.1) : run next ω n = run next ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr := ih fun p hp => h p (mem_run_succ next ω n p hp)
    rw [run_succ next ω, run_succ next ω', ← hr]
    cases hn : next (run next ω n) with
    | none => rfl
    | some e =>
      have he := h (e, ω e) (by simp [run_succ, hn])
      simp [he]

private theorem measurable_run (next : Rule) (n : ℕ) :
    @Measurable Config Transcript _ ⊤ (fun ω => run next ω n) := by
  let _ : MeasurableSpace Transcript := ⊤
  refine measurable_to_countable' fun T => ?_
  change MeasurableSet {ω : Config | run next ω n = T}
  by_cases h : ∃ ω, run next ω n = T
  · obtain ⟨ω₀, h₀⟩ := h
    have heq : {ω : Config | run next ω n = T} =
        ⋂ p : {p // p ∈ T}, {ω : Config | ω p.1.1 = p.1.2} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hω p => run_answer (show p.1 ∈ run next ω n by rw [hω]; exact p.2), fun hω => ?_⟩
      rw [← h₀]
      exact (run_congr next ω₀ ω n fun p hp =>
        (run_answer hp).trans (hω ⟨p, h₀ ▸ hp⟩).symm).symm
    rw [heq]
    exact MeasurableSet.iInter fun p => measurable_pi_apply p.1.1 (measurableSet_singleton _)
  · have heq : {ω : Config | run next ω n = T} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ω hω => h ⟨ω, hω⟩
    rw [heq]
    exact MeasurableSet.empty

private theorem run_closeAt (U : Finset Site) (next : Rule)
    (havoid : ∀ ω n e, next (run next (closeAt U ω) n) = some e →
      ∀ x, x ∈ e.1 → x ∉ U) (ω : Config) (n : ℕ) :
    run next (closeAt U ω) n = run next ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ next (closeAt U ω), run_succ next ω, ← ih]
    cases hn : next (run next (closeAt U ω) n) with
    | none => rfl
    | some e =>
      classical
      have he : ¬ ∃ a ∈ U, a ∈ e.1 := by
        rintro ⟨a, ha, hae⟩
        exact havoid ω n e hn a hae ha
      simp [closeAt, he]

private def disc (u : Site) (T : Transcript) : Set Site :=
  insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

private noncomputable def answerScore (L : ℕ) (β : ℝ) (p : Bond × Bool) : ℝ :=
  if p.2 = true then bondRate L p.1 * Real.exp (-(β * bondRate L p.1)) /
    (1 - Real.exp (-(β * bondRate L p.1))) else -bondRate L p.1

private noncomputable def score (L : ℕ) (β : ℝ) (T : Transcript) : ℝ :=
  (T.map (answerScore L β)).sum

private theorem score_step (next : Rule) (L : ℕ) (β : ℝ) (ω : Config) (n : ℕ) :
    score L β (run next ω (n + 1)) - score L β (run next ω n) =
      (next (run next ω n)).elim 0 fun e => answerScore L β (e, ω e) := by
  rw [run_succ]
  cases next (run next ω n) <;> simp [score]

private theorem rate_at_pair (L : ℕ) (e : Bond) (a b : Site) (he : e.1 = s(a, b)) :
    bondRate L e = interaction L (b - a) := by
  rw [bondRate_eq, he]
  rfl

private theorem row_le_one (L : ℕ) : (∑' a : Site, interaction L a) ≤ 1 := by
  cases L with
  | zero => simp [interaction]
  | succ k => rw [Auxiliary269.tsum_interaction_eq_one (by omega : 1 ≤ k + 1)]

private theorem rate_le_one (L : ℕ) (e : Bond) : bondRate L e ≤ 1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    rw [rate_at_pair L ⟨s(a, b), he⟩ a b rfl]
    exact ((Bridge.summable_interaction L).le_tsum (b - a)
      (fun z _ => Bridge.interaction_nonneg L z)).trans (row_le_one L)

private theorem open_score_bounds (L : ℕ) (β : ℝ) (hβ : 0 < β) (e : Bond) :
    0 ≤ answerScore L β (e, true) ∧ answerScore L β (e, true) ≤ β⁻¹ := by
  have hr := Auxiliary218.bondRate_nonneg L e
  by_cases hz : bondRate L e = 0
  · simp [answerScore, hz, hβ.le]
  let x := β * bondRate L e
  have hx : 0 < x := mul_pos hβ (lt_of_le_of_ne hr (Ne.symm hz))
  have hd : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have haux : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at h
    linarith
  change 0 ≤ bondRate L e * Real.exp (-x) / (1 - Real.exp (-x)) ∧
    bondRate L e * Real.exp (-x) / (1 - Real.exp (-x)) ≤ β⁻¹
  constructor
  · exact div_nonneg (mul_nonneg hr (Real.exp_pos _).le) hd.le
  · rw [← one_div β]
    apply (le_div_iff₀ hβ).2
    calc
      bondRate L e * Real.exp (-x) / (1 - Real.exp (-x)) * β =
          x * Real.exp (-x) / (1 - Real.exp (-x)) := by dsimp [x]; ring
      _ ≤ 1 := (div_le_one hd).2 haux

private theorem answerScore_bound (L : ℕ) (β : ℝ) (hβ : 0 < β) (p : Bond × Bool) :
    |answerScore L β p| ≤ max β⁻¹ 1 := by
  obtain ⟨e, b⟩ := p
  cases b
  · simp only [answerScore, Bool.false_eq_true, ite_false, abs_neg,
      abs_of_nonneg (Auxiliary218.bondRate_nonneg L e)]
    exact (rate_le_one L e).trans (le_max_right _ _)
  · obtain ⟨h₀, h₁⟩ := open_score_bounds L β hβ e
    exact (abs_of_nonneg h₀ ▸ h₁).trans (le_max_left _ _)

private theorem centered_on_event (L : ℕ) (β : ℝ) (hβ : 0 < β) (e : Bond)
    (A : Set Config) (hA : MeasurableSet A)
    (hdep : ∀ ω ω' : Config, (∀ f ∈ ({e}ᶜ : Set Bond), ω f = ω' f) →
      (ω ∈ A ↔ ω' ∈ A)) :
    ∫ ω in A, answerScore L β (e, ω e) ∂percolationMeasure L β.toNNReal = 0 := by
  let P := percolationMeasure L β.toNNReal
  let B : Set Config := {ω | ω e = true}
  let q : ℝ := Real.exp (-(β * bondRate L e))
  have hB : MeasurableSet B := by
    change MeasurableSet ((fun ω : Config => ω e) ⁻¹' {true})
    exact measurable_pi_apply e (measurableSet_singleton true)
  have hq : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hβ.le (Auxiliary218.bondRate_nonneg L e)))
  have hBt : P.real B = 1 - q := by
    rw [Measure.real, Auxiliary218.percolation_eval_true, Real.coe_toNNReal _ hβ.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq)]
  have hBf : P.real Bᶜ = q := by rw [probReal_compl_eq_one_sub hB, hBt]; ring
  have hprod (D : Set Config) (hD : MeasurableSet D)
      (hDd : ∀ ω ω' : Config, ω e = ω' e → (ω ∈ D ↔ ω' ∈ D)) :
      P.real (A ∩ D) = P.real A * P.real D := by
    rw [Measure.real, Auxiliary218.indep_percolation L β.toNNReal
      (S := ({e}ᶜ : Set Bond)) (T := {e}) disjoint_compl_left hA hD hdep
      (fun ω ω' hag => hDd ω ω' (hag e rfl)), ENNReal.toReal_mul]
    rfl
  have hd (ω ω' : Config) (h : ω e = ω' e) : ω ∈ B ↔ ω' ∈ B := by
    change (ω e = true) ↔ (ω' e = true)
    rw [h]
  have ht := hprod B hB hd
  have hf := hprod Bᶜ hB.compl fun ω ω' h => not_congr (hd ω ω' h)
  have hmeas : Measurable fun ω : Config => answerScore L β (e, ω e) :=
    (measurable_of_countable fun b : Bool => answerScore L β (e, b)).comp (measurable_pi_apply e)
  have hint : Integrable (fun ω : Config => answerScore L β (e, ω e)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable (max β⁻¹ 1)
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using answerScore_bound L β hβ (e, ω e))
  have hopen :
      ∫ ω in A ∩ B, answerScore L β (e, ω e) ∂P =
        (P.real A * (1 - q)) * answerScore L β (e, true) := by
    rw [setIntegral_congr_fun (hA.inter hB)
      (g := fun _ => answerScore L β (e, true)) (fun ω hω => by
        have he : ω e = true := hω.2
        rw [he]), setIntegral_const, smul_eq_mul, ht, hBt]
  have hclosed :
      ∫ ω in A ∩ Bᶜ, answerScore L β (e, ω e) ∂P =
        (P.real A * q) * answerScore L β (e, false) := by
    rw [setIntegral_congr_fun (hA.inter hB.compl)
      (g := fun _ => answerScore L β (e, false)) (fun ω hω => by
        have he : ω e = false := Bool.eq_false_iff.mpr hω.2
        rw [he]), setIntegral_const, smul_eq_mul, hf, hBf]
  rw [← integral_inter_add_sdiff hB hint.integrableOn, Set.sdiff_eq, hopen, hclosed]
  change P.real A * (1 - q) * (bondRate L e * q / (1 - q)) +
    P.real A * q * -bondRate L e = 0
  by_cases hr : bondRate L e = 0
  · simp [hr]
  · have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (mul_pos hβ (lt_of_le_of_ne (Auxiliary218.bondRate_nonneg L e) (Ne.symm hr))))))
    field_simp
    ring

private theorem score_step_bound (L : ℕ) (β : ℝ) (hβ : 0 < β) (next : Rule)
    (ω : Config) (n : ℕ) :
    |score L β (run next ω (n + 1)) - score L β (run next ω n)| ≤ max β⁻¹ 1 := by
  rw [score_step]
  cases next (run next ω n) with
  | none => simp [zero_le_one.trans (le_max_right β⁻¹ (1 : ℝ))]
  | some e => exact answerScore_bound L β hβ (e, ω e)

private theorem score_bound (L : ℕ) (β : ℝ) (hβ : 0 < β) (next : Rule)
    (ω : Config) (n : ℕ) :
    |score L β (run next ω n)| ≤ n * max β⁻¹ 1 := by
  induction n with
  | zero => simp [score, run]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    have heq : score L β (run next ω (n + 1)) =
      (score L β (run next ω (n + 1)) - score L β (run next ω n)) +
        score L β (run next ω n) := by simp
    calc
      _ = |(score L β (run next ω (n + 1)) - score L β (run next ω n)) +
          score L β (run next ω n)| := congrArg abs heq
      _ ≤ _ + |score L β (run next ω n)| := abs_add_le _ _
      _ ≤ _ := (add_le_add (score_step_bound L β hβ next ω n) ih).trans_eq (add_comm _ _)

private def history (next : Rule) : Filtration ℕ (inferInstance : MeasurableSpace Config) where
  seq n := (⊤ : MeasurableSpace Transcript).comap (fun ω => run next ω n)
  mono' := monotone_nat_of_le_succ fun n _ ⟨W, _, hW⟩ =>
    ⟨List.take n ⁻¹' W, trivial, by
      rw [← hW]
      ext ω
      simp [run_take]⟩
  le' n := (measurable_run next n).comap_le

private theorem score_measurable (next : Rule) (L : ℕ) (β : ℝ) (n : ℕ) :
    Measurable[history next n] (fun ω => score L β (run next ω n)) :=
  fun s _ => ⟨score L β ⁻¹' s, trivial, rfl⟩

private theorem centered_on_fiber (L : ℕ) (β : ℝ) (hβ : 0 < β) (next : Rule)
    (hfresh : ∀ ω n e, next (run next ω n) = some e → e ∉ (run next ω n).map Prod.fst)
    (n : ℕ) (T : Transcript) :
    ∫ ω in {ω : Config | run next ω n = T},
      (score L β (run next ω (n + 1)) - score L β (run next ω n))
        ∂percolationMeasure L β.toNNReal = 0 := by
  let A : Set Config := {ω | run next ω n = T}
  have hA : MeasurableSet A := (measurable_run next n) (t := {T}) trivial
  cases hn : next T with
  | none =>
    rw [setIntegral_congr_fun (s := A) hA (g := fun _ => 0) (fun ω hω => by
      have hT : run next ω n = T := hω
      rw [score_step, hT, hn]
      rfl), integral_zero]
  | some e =>
    rw [setIntegral_congr_fun (s := A) hA (g := fun ω => answerScore L β (e, ω e))
      (fun ω hω => by
        have hT : run next ω n = T := hω
        rw [score_step, hT, hn]
        rfl)]
    apply centered_on_event L β hβ e A hA
    have key (ω ω' : Config) (hag : ∀ f ∈ ({e}ᶜ : Set Bond), ω f = ω' f)
        (hω : ω ∈ A) : ω' ∈ A := by
      have hT : run next ω n = T := hω
      have he := hfresh ω n e (hT.symm ▸ hn)
      have heq := run_congr next ω ω' n fun p hp =>
        hag p.1 (by
          intro hpe
          have hpe' : p.1 = e := hpe
          exact he (hpe' ▸ List.mem_map_of_mem hp))
      exact heq.symm.trans hT
    exact fun ω ω' hag => ⟨key ω ω' hag, key ω' ω fun f hf => (hag f hf).symm⟩

private theorem score_martingale (L : ℕ) (β : ℝ) (hβ : 0 < β) (next : Rule)
    (hfresh : ∀ ω n e, next (run next ω n) = some e → e ∉ (run next ω n).map Prod.fst) :
    Martingale (fun n ω => score L β (run next ω n)) (history next)
      (percolationMeasure L β.toNNReal) := by
  let P := percolationMeasure L β.toNNReal
  let M := fun n ω => score L β (run next ω n)
  have hM (n : ℕ) : StronglyMeasurable[history next n] (M n) :=
    (score_measurable next L β n).stronglyMeasurable
  have hI (n : ℕ) : Integrable (M n) P :=
    Integrable.of_bound ((hM n).mono ((history next).le n)).aestronglyMeasurable
      (n * max β⁻¹ 1) (ae_of_all _ fun ω => by
        simpa only [Real.norm_eq_abs] using score_bound L β hβ next ω n)
  refine martingale_of_setIntegral_eq_succ (μ := P) hM hI fun n s hs => ?_
  obtain ⟨W, _, rfl⟩ := hs
  let A (T : W) : Set Config := {ω | run next ω n = T.1}
  have hA (T : W) : MeasurableSet (A T) := (measurable_run next n) (t := {T.1}) trivial
  have hd : Pairwise (fun T T' : W => Disjoint (A T) (A T')) := by
    intro T T' hne
    exact Set.disjoint_left.mpr fun ω (h : run next ω n = T.1) (h' : run next ω n = T'.1) =>
      hne (Subtype.ext (h.symm.trans h'))
  have hUnion : (fun ω => run next ω n) ⁻¹' W = ⋃ T : W, A T := by
    ext ω
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨_, h⟩, rfl⟩
    · rintro ⟨T, h⟩
      exact (show run next ω n = T.1 from h) ▸ T.2
  have hz : ∫ ω in ⋃ T : W, A T, (M (n + 1) - M n) ω ∂P = 0 := by
    rw [integral_iUnion hA hd ((hI (n + 1)).sub (hI n)).integrableOn]
    simp only [Pi.sub_apply, A, M, P, centered_on_fiber L β hβ next hfresh n, tsum_zero]
  simp only [Pi.sub_apply] at hz
  rw [integral_sub (hI (n + 1)).integrableOn (hI n).integrableOn, sub_eq_zero] at hz
  rw [hUnion]
  exact hz.symm

private noncomputable def liftFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) : Filtration ℕ (inferInstance : MeasurableSpace (ULift.{u} Ω)) where
  seq n := (F n).comap ULift.down
  mono' _ _ h := MeasurableSpace.comap_mono (F.mono h)
  le' n := (MeasurableSpace.comap_mono (F.le n)).trans measurable_down.comap_le

private theorem lift_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (hM : Martingale M F P) :
    Martingale (fun n (ω : ULift.{u} Ω) => M n ω.down) (liftFiltration.{u} F)
      (P.map (ULift.up : Ω → ULift.{u} Ω)) := by
  let e : Ω ≃ᵐ ULift.{u} Ω := MeasurableEquiv.ulift.symm
  let _ : IsProbabilityMeasure (P.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  change Martingale (fun n ω => M n (e.symm ω)) _ (P.map e)
  refine martingale_of_setIntegral_eq_succ
    (fun n => (hM.stronglyMeasurable n).comp_measurable (comap_measurable ULift.down))
    (fun n => e.measurableEmbedding.integrable_map_iff.mpr (hM.integrable n)) ?_
  intro n s hs
  obtain ⟨S, hS, rfl⟩ := hs
  rw [setIntegral_map_equiv, setIntegral_map_equiv]
  exact hM.setIntegral_eq (Nat.le_succ n) hS

private theorem disc_mono {u : Site} {T T' : Transcript}
    (hTT' : ∀ p ∈ T, p ∈ T') : disc u T ⊆ disc u T' := by
  intro v hv
  simp only [disc, mem_insert_iff, mem_ofPred_eq] at hv ⊢
  rcases hv with hv | ⟨p, hp, htrue, hend⟩
  · exact Or.inl hv
  · exact Or.inr ⟨p, hTT' p hp, htrue, hend⟩

private theorem disc_closed (u : Site) (T : Transcript) (e : Bond) :
    disc u (T ++ [(e, false)]) = disc u T := by
  refine Subset.antisymm ?_ (disc_mono fun p hp => List.mem_append_left _ hp)
  intro v hv
  simp only [disc, mem_insert_iff, mem_ofPred_eq, List.mem_append, List.mem_singleton] at hv ⊢
  rcases hv with hv | ⟨p, hp | rfl, htrue, hend⟩
  · exact Or.inl hv
  · exact Or.inr ⟨p, hp, htrue, hend⟩
  · cases htrue

private theorem disc_open (u : Site) (T : Transcript) (e : Bond) (a b : Site)
    (he : e.1 = s(a, b)) (ha : a ∈ disc u T) :
    disc u (T ++ [(e, true)]) = insert b (disc u T) := by
  refine Subset.antisymm ?_ ?_
  · intro v hv
    rw [Set.mem_insert_iff]
    simp only [disc, mem_insert_iff, mem_ofPred_eq, List.mem_append, List.mem_singleton] at hv
    rcases hv with rfl | ⟨p, hp | rfl, htrue, hend⟩
    · exact Or.inr (mem_insert _ _)
    · exact Or.inr (Or.inr ⟨p, hp, htrue, hend⟩)
    · rw [he, Sym2.mem_iff] at hend
      rcases hend with rfl | rfl
      · exact Or.inr ha
      · exact Or.inl rfl
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact Or.inr ⟨(e, true), List.mem_append_right _ (by simp), rfl, by rw [he]; simp⟩
    · exact disc_mono (fun p hp => List.mem_append_left _ hp) hv

private theorem disc_control (next : Rule) (U : Finset Site) (u : Site) (hu : u ∉ U) (R : ℝ)
    (hcross : ∀ ω n e, next (run next (closeAt U ω) n) = some e →
      ∃ a b, e.1 = s(a, b) ∧ a ∈ disc u (run next (closeAt U ω) n) ∧
        b ∉ disc u (run next (closeAt U ω) n))
    (hstop : ∀ ω n, ⌊R⌋₊ + 1 ≤ (disc u (run next (closeAt U ω) n)).ncard →
      next (run next (closeAt U ω) n) = none)
    (ω : Config) (n : ℕ) :
    (disc u (run next (closeAt U ω) n)).Finite ∧
      disc u (run next (closeAt U ω) n) ⊆ clusterOff U ω u ∧
      (disc u (run next (closeAt U ω) n)).ncard ≤ ⌊R⌋₊ + 1 := by
  rw [clusterOff_of_notMem hu]
  induction n with
  | zero =>
    simpa [run, disc, Set.singleton_subset_iff] using mem_cluster_self (closeAt U ω) u
  | succ n ih =>
    cases hn : next (run next (closeAt U ω) n) with
    | none => simpa only [run_succ, hn, Option.elim_none] using ih
    | some e =>
      obtain ⟨a, b, he, ha, hb⟩ := hcross ω n e hn
      cases hstate : closeAt U ω e with
      | false => simpa only [run_succ, hn, Option.elim_some, hstate, disc_closed] using ih
      | true =>
        rw [run_succ, hn, Option.elim_some, hstate, disc_open _ _ _ _ _ he ha]
        refine ⟨ih.1.insert b, insert_subset ?_ ih.2.1, ?_⟩
        · have hne : a ≠ b := fun eq => hb (eq ▸ ha)
          have he' : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = e :=
            Subtype.ext he.symm
          exact (TreeWitnesses.mem_cluster_iff.mp (ih.2.1 ha)).tail
            (show TreeWitnesses.adj (closeAt U ω) a b from ⟨hne, he' ▸ hstate⟩)
        · rw [Set.ncard_insert_of_notMem hb ih.1]
          have hlt : (disc u (run next (closeAt U ω) n)).ncard < ⌊R⌋₊ + 1 :=
            lt_of_not_ge fun h => Option.some_ne_none _ (hn.symm.trans (hstop ω n h))
          omega

private noncomputable def queried (T : Transcript) : Finset Bond :=
  (T.map Prod.fst).toFinset

private theorem queried_append (T : Transcript) (e : Bond) (b : Bool) :
    queried (T ++ [(e, b)]) = insert e (queried T) := by
  classical
  ext f
  simp [queried]

private theorem queried_has_endpoint (next : Rule) (u : Site)
    (ω : Config)
    (hcross : ∀ n e, next (run next ω n) = some e →
      ∃ a b, e.1 = s(a, b) ∧ a ∈ disc u (run next ω n) ∧ b ∉ disc u (run next ω n))
    (n : ℕ) :
    ∀ e ∈ queried (run next ω n), ∃ a b, e.1 = s(a, b) ∧ a ∈ disc u (run next ω n) := by
  induction n with
  | zero => simp [queried, run]
  | succ n ih =>
    intro e he
    have hsub : disc u (run next ω n) ⊆ disc u (run next ω (n + 1)) :=
      disc_mono (mem_run_succ next ω n)
    have hold (he : e ∈ queried (run next ω n)) :
        ∃ a b, e.1 = s(a, b) ∧ a ∈ disc u (run next ω (n + 1)) := by
      obtain ⟨a, b, hab, ha⟩ := ih e he
      exact ⟨a, b, hab, hsub ha⟩
    cases hn : next (run next ω n) with
    | none => exact hold (by simpa only [run_succ, hn, Option.elim_none] using he)
    | some f =>
      rw [run_succ, hn, Option.elim_some, queried_append, Finset.mem_insert] at he
      rcases he with rfl | he
      · obtain ⟨a, b, hab, ha, _⟩ := hcross n e hn
        exact ⟨a, b, hab, hsub ha⟩
      · exact hold he

private theorem sum_incident_rates (L : ℕ) (E : Finset Bond) (D : Finset Site)
    (hE : ∀ e ∈ E, ∃ a b, e.1 = s(a, b) ∧ a ∈ D) :
    (∑ e ∈ E, bondRate L e) ≤ D.card := by
  classical
  have h (e : E) : ∃ a b, e.1.1 = s(a, b) ∧ a ∈ D := hE e e.2
  choose a b hab ha using h
  let g : E → Site × Site := fun e => (a e, b e)
  let B : Finset Site := Finset.univ.image b
  have hinj : Function.Injective g := by
    intro e f hef
    apply Subtype.ext
    apply Subtype.ext
    exact (hab e).trans ((congrArg (fun p : Site × Site => s(p.1, p.2)) hef).trans (hab f).symm)
  have hsub : Finset.univ.image g ⊆ D ×ˢ B := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨ha e, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
  calc
    (∑ e ∈ E, bondRate L e) = ∑ e : E, bondRate L e := by rw [Finset.sum_coe_sort E]
    _ = ∑ p ∈ Finset.univ.image g, interaction L (p.2 - p.1) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      exact Finset.sum_congr rfl fun e _ => rate_at_pair L e (a e) (b e) (hab e)
    _ ≤ ∑ p ∈ D ×ˢ B, interaction L (p.2 - p.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Bridge.interaction_nonneg L _
    _ = ∑ x ∈ D, ∑ y ∈ B, interaction L (y - x) := Finset.sum_product ..
    _ ≤ ∑ _ ∈ D, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hs : Summable fun y : Site => interaction L (y - x) :=
        (Equiv.subRight x).summable_iff.mpr (Bridge.summable_interaction L)
      have hsum : (∑' y : Site, interaction L (y - x)) = ∑' z : Site, interaction L z :=
        (Equiv.subRight x).tsum_eq (interaction L)
      exact (hs.sum_le_tsum B (fun y _ => Bridge.interaction_nonneg L _)).trans
        (hsum.symm ▸ row_le_one L)
    _ = _ := by simp

private theorem variation_le_rates (L : ℕ) (β : ℝ) (hβ : 0 < β) (next : Rule)
    (u : Site) (ω : Config)
    (hfresh : ∀ n e, next (run next ω n) = some e → e ∉ (run next ω n).map Prod.fst)
    (hcross : ∀ n e, next (run next ω n) = some e →
      ∃ a b, e.1 = s(a, b) ∧ a ∈ disc u (run next ω n) ∧ b ∉ disc u (run next ω n))
    (hfinite : ∀ n, (disc u (run next ω n)).Finite) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (score L β (run next ω (n + 1)) - score L β (run next ω n)) ^ 2 ≤
      β⁻¹ ^ 2 * (disc u (run next ω N)).ncard + ∑ e ∈ queried (run next ω N), bondRate L e := by
  classical
  induction N with
  | zero => simpa [run, queried, disc] using sq_nonneg β
  | succ n ih =>
    rw [Finset.sum_range_succ, score_step]
    cases hn : next (run next ω n) with
    | none => simpa [run_succ, hn] using ih
    | some e =>
      have hnew : e ∉ queried (run next ω n) := by
        simpa [queried] using hfresh n e hn
      have hr := Auxiliary218.bondRate_nonneg L e
      have hclose : bondRate L e ^ 2 ≤ bondRate L e := by
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (rate_le_one L e) hr
      rw [Option.elim_some, run_succ, hn, Option.elim_some, queried_append,
        Finset.sum_insert hnew]
      cases hω : ω e with
      | false =>
        simp only [disc_closed, answerScore, Bool.false_eq_true, ite_false, neg_sq]
        linarith only [ih, hclose]
      | true =>
        obtain ⟨a, b, hab, ha, hb⟩ := hcross n e hn
        rw [disc_open _ _ _ _ _ hab ha, Set.ncard_insert_of_notMem hb (hfinite n), Nat.cast_add,
          Nat.cast_one]
        have hopen := open_score_bounds L β hβ e
        have hs := pow_le_pow_left₀ hopen.1 hopen.2 2
        linarith only [ih, hs, hr]

private theorem variation_bound (L : ℕ) (β : ℝ) (hβ : 0 < β) (next : Rule)
    (u : Site) (ω : Config)
    (hfresh : ∀ n e, next (run next ω n) = some e → e ∉ (run next ω n).map Prod.fst)
    (hcross : ∀ n e, next (run next ω n) = some e →
      ∃ a b, e.1 = s(a, b) ∧ a ∈ disc u (run next ω n) ∧ b ∉ disc u (run next ω n))
    (hfinite : ∀ n, (disc u (run next ω n)).Finite) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (score L β (run next ω (n + 1)) - score L β (run next ω n)) ^ 2 ≤
      (1 + (β ^ 2)⁻¹) * (disc u (run next ω N)).ncard := by
  have hD := hfinite N
  have hsum := sum_incident_rates L (queried (run next ω N)) hD.toFinset fun e he => by
    obtain ⟨a, b, hab, ha⟩ := queried_has_endpoint next u ω hcross N e he
    exact ⟨a, b, hab, hD.mem_toFinset.mpr ha⟩
  have hvar := variation_le_rates L β hβ next u ω hfresh hcross hfinite N
  rw [← Set.ncard_eq_toFinset_card _ hD] at hsum
  rw [← inv_pow, add_mul, one_mul]
  linarith only [hvar, hsum]

end Auxiliary108

/-- The fresh-coordinate law gives centered score increments, including when the queried rate is
zero. The interaction row sum bounds the total squared rate of closed answers assigned to each
discovered vertex. The exploration score input is a hypothesis but is not used. The centering proof
uses the Bernoulli marginals at every range. -/
theorem transcript_score_moment_of_inputs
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
    (h_martingale_moment_inequality : ∀ (j : ℕ) (_hj : 1 ≤ j),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
        (_hP : IsProbabilityMeasure P) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
        Martingale M ℱ P → (∀ ω, M 0 ω = 0) →
        (∃ K : ℝ, ∀ n ω, |M (n + 1) ω - M n ω| ≤ K) →
        ∀ (N : ℕ) (Q : Ω → ℝ),
          (∀ ω, ∑ n ∈ Finset.range N, (M (n + 1) ω - M n ω) ^ 2 ≤ Q ω) →
          ∫⁻ ω, ENNReal.ofReal (|M N ω| ^ (2 * j)) ∂P ≤
            ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (Q ω ^ j) ∂P)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ,
      ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
        ∀ R : ℝ, 0 < R → ∀ next : List (Bond × Bool) → Option Bond,
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
          (T.map fun p => if p.2 = true then
              bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                (1 - Real.exp (-(b * bondRate L p.1)))
            else -bondRate L p.1).sum
        (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
        (∀ ω m e, next (run ω m) = some e →
          ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
        (∀ ω m e, next (run ω m) = some e → ∀ x, x ∈ (e : Bond).1 → x ∉ U) →
        (∀ ω m, ⌊R⌋₊ + 1 ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
        ∀ N : ℕ,
          ∫⁻ ω, ENNReal.ofReal (|score β (run ω N)| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
            ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) *
              ∫⁻ ω, min ((clusterOff U ω u).encard : ℝ≥0∞) (ENNReal.ofReal (R + 1)) ^ j
                ∂percolationMeasure L β.toNNReal := by
  have _ := h_exploration_score
  obtain ⟨C, hC, hMoment⟩ := h_martingale_moment_inequality j hj
  refine ⟨C, ?_⟩
  intro L β hβ U u hu R hR next run disc score hfresh hcross havoid hstop N
  let P := percolationMeasure L β.toNNReal
  let M (n : ℕ) (ω : Auxiliary108.Config) := Auxiliary108.score L β (Auxiliary108.run next ω n)
  let k := 1 + (β ^ 2)⁻¹
  let D (ω : Auxiliary108.Config) := (disc (run ω N)).ncard
  let Q (ω : Auxiliary108.Config) := k * (D ω : ℝ)
  let bound (ω : Auxiliary108.Config) :=
    min ((clusterOff U ω u).encard : ℝ≥0∞) (ENNReal.ofReal (R + 1))
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hRun (ω : Auxiliary108.Config) (n : ℕ) : run ω n = Auxiliary108.run next ω n :=
    Auxiliary108.run_closeAt U next havoid ω n
  have hDisc (T : Auxiliary108.Transcript) : Auxiliary108.disc u T = disc T := rfl
  have hfresh' (ω : Auxiliary108.Config) (n : ℕ) (e : Bond)
      (he : next (Auxiliary108.run next ω n) = some e) : e ∉ (Auxiliary108.run next ω n).map Prod.fst := by
    simpa only [hRun] using hfresh ω n e (by simpa only [hRun] using he)
  have hdisc (ω : Auxiliary108.Config) (n : ℕ) :
      (disc (run ω n)).Finite ∧ disc (run ω n) ⊆ clusterOff U ω u ∧
        (disc (run ω n)).ncard ≤ ⌊R⌋₊ + 1 :=
    Auxiliary108.disc_control next U u hu R hcross hstop ω n
  have hQ (ω : Auxiliary108.Config) : ∑ n ∈ Finset.range N, (M (n + 1) ω - M n ω) ^ 2 ≤ Q ω := by
    unfold Q D
    rw [hRun]
    refine Auxiliary108.variation_bound L β hβ next u ω (hfresh' ω) ?_ ?_ N
    · intro n e he
      simpa only [hRun, hDisc] using hcross ω n e (by simpa only [hRun] using he)
    · intro n
      simpa only [hRun, hDisc] using (hdisc ω n).1
  let e : Auxiliary108.Config ≃ᵐ ULift.{u} Auxiliary108.Config := MeasurableEquiv.ulift.symm
  let P' := P.map e
  have hP' : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hlift := Auxiliary108.lift_martingale.{u} (Auxiliary108.score_martingale L β hβ next hfresh')
  have hm := hMoment (ULift.{u} Auxiliary108.Config) _ P' hP'
    (Auxiliary108.liftFiltration.{u} (Auxiliary108.history next)) (fun n ω => M n ω.down) hlift
    (fun _ => rfl) ⟨max β⁻¹ 1, fun n ω => Auxiliary108.score_step_bound L β hβ next ω.down n⟩
    N (fun ω => Q ω.down) (fun ω => hQ ω.down)
  change (∫⁻ ω : ULift.{u} Auxiliary108.Config, ENNReal.ofReal (|M N ω.down| ^ (2 * j)) ∂(P.map e)) ≤
    ENNReal.ofReal C * ∫⁻ ω : ULift.{u} Auxiliary108.Config, ENNReal.ofReal (Q ω.down ^ j) ∂(P.map e) at hm
  rw [e.measurableEmbedding.lintegral_map, e.measurableEmbedding.lintegral_map] at hm
  have hD (ω : Auxiliary108.Config) : (D ω : ℝ≥0∞) ≤ bound ω := by
    obtain ⟨hfin, hsub, hcap⟩ := hdisc ω N
    apply le_min
    · exact ENat.natCast_le_toENNReal.mpr (hfin.cast_ncard_eq.symm ▸ Set.encard_mono hsub)
    · rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      have hc : (D ω : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast hcap
      linarith only [hc, Nat.floor_le hR.le]
  have hM (ω : Auxiliary108.Config) : M N ω = score β (run ω N) := by
    rw [hRun]
    rfl
  change (∫⁻ ω, ENNReal.ofReal (|score β (run ω N)| ^ (2 * j)) ∂P) ≤
    ENNReal.ofReal (C * k ^ j) * ∫⁻ ω, bound ω ^ j ∂P
  simp_rw [← hM]
  refine hm.trans ?_
  rw [ENNReal.ofReal_mul hC, mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  change ENNReal.ofReal ((k * (D ω : ℝ)) ^ j) ≤ ENNReal.ofReal (k ^ j) * bound ω ^ j
  rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hk _), ENNReal.ofReal_pow (Nat.cast_nonneg _) _,
    ENNReal.ofReal_natCast]
  exact mul_le_mul_right (pow_le_pow_left' (hD ω) j) _

end Z6

end
