module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Moments
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Stopped likelihood bound for small clusters

The stopped transcript determines the truncated volume on the support of each law. The tilt is
applied to the transcript cylinders, followed by a ghost hitting comparison.
-/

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

private noncomputable abbrev runOff (U : Finset Site) (next : Rule) (ω : Config) (n : ℕ) : Transcript :=
  Auxiliary218.runF (fun _ => next) (ω, closeAt U ω) n

private abbrev disc (u : Site) (T : Transcript) : Set Site :=
  insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

private abbrev ValidQueries (L : ℕ) (U : Finset Site) (u : Site) (next : Rule) : Prop :=
  ∀ ω m e, next (runOff U next ω m) = some e →
    e ∉ (runOff U next ω m).map Prod.fst ∧ 0 < bondRate L e ∧
      (∀ x ∈ e.1, x ∉ U) ∧
      ∃ v w, e.1 = s(v, w) ∧ v ∈ disc u (runOff U next ω m) ∧
        w ∉ disc u (runOff U next ω m)

private theorem runOff_eq_run {L : ℕ} {U : Finset Site} {u : Site} {next : Rule}
    (hquery : ValidQueries L U u next) (ω : Config) (n : ℕ) :
    runOff U next ω n = run next ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runOff, run, Auxiliary218.runF_succ, Auxiliary218.stp, ← ih]
    change (next (runOff U next ω n)).elim (runOff U next ω n)
      (fun e => runOff U next ω n ++ [(e, closeAt U ω e)]) =
      (next (runOff U next ω n)).elim (runOff U next ω n)
        (fun e => runOff U next ω n ++ [(e, ω e)])
    cases he : next (runOff U next ω n) with
    | none => rfl
    | some e =>
      have ha : ¬ ∃ a ∈ U, a ∈ e.1 := fun ⟨a, ha, he'⟩ => (hquery ω n e he).2.2.1 a he' ha
      simp [closeAt, ha]

private theorem disc_finite (u : Site) (T : Transcript) : (disc u T).Finite := by
  refine ((finite_singleton u).union
    (T.toFinset.finite_toSet.biUnion (t := fun a => (a.1.1 : Set Site)) (fun a _ => ?_))).subset ?_
  · induction a.1.1 using Sym2.ind with
    | _ v w => simp
  · intro v hv
    rcases hv with (rfl | ⟨a, ha, _, hv⟩)
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion₂.mpr ⟨a, List.mem_toFinset.mpr ha, hv⟩)

private theorem disc_subset_cluster {L : ℕ} {U : Finset Site} {u : Site} {next : Rule}
    (hu : u ∉ U) (hquery : ValidQueries L U u next) (ω : Config) (n : ℕ) :
    disc u (runOff U next ω n) ⊆ clusterOff U ω u := by
  rw [clusterOff_of_notMem hu]
  induction n with
  | zero =>
    intro v hv
    have hv' : v = u := by simpa [disc, runOff, Auxiliary218.runF] using hv
    subst v
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    have hstep := Auxiliary218.runF_succ (fun _ => next) (ω, closeAt U ω) n
    change runOff U next ω (n + 1) = (next (runOff U next ω n)).elim (runOff U next ω n)
      (fun e => runOff U next ω n ++ [(e, closeAt U ω e)]) at hstep
    rw [hstep]
    cases he : next (runOff U next ω n) with
    | none => exact ih
    | some e =>
      obtain ⟨v, w, hvw, hv, _⟩ := (hquery ω n e he).2.2.2
      intro z hz
      simp only [Option.elim_some, disc, mem_insert_iff, mem_ofPred_eq, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with (rfl | ⟨a, ha | rfl, hb, hz⟩)
      · exact ih (Or.inl rfl)
      · exact ih (Or.inr ⟨a, ha, hb, hz⟩)
      · rw [hvw, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact ih hv
        · exact Auxiliary218.mem_cluster_of_bond e hvw (ih hv) hb

private theorem run_succ (next : Rule) (ω : Config) (n : ℕ) :
    run next ω (n + 1) =
      (next (run next ω n)).elim (run next ω n) fun e => run next ω n ++ [(e, ω e)] :=
  Auxiliary218.runF_succ (fun _ => next) (ω, ω) n

private theorem run_length_le (next : Rule) (ω : Config) (n : ℕ) :
    (run next ω n).length ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [run_succ]
    cases h : next (run next ω n) with
    | none => exact ih.trans (Nat.le_succ _)
    | some e => simpa using Nat.succ_le_succ ih

private theorem queried_spec {L : ℕ} {next : Rule}
    (hquery : ∀ ω m e, next (run next ω m) = some e →
      e ∉ (run next ω m).map Prod.fst ∧ 0 < bondRate L e)
    (ω : Config) (n : ℕ) :
    ((run next ω n).map Prod.fst).Nodup ∧
      ∀ e ∈ (run next ω n).map Prod.fst, 0 < bondRate L e := by
  induction n with
  | zero => simp [run, Auxiliary218.runF]
  | succ n ih =>
    rw [run_succ]
    cases he : next (run next ω n) with
    | none => exact ih
    | some e =>
      have h := hquery ω n e he
      simp only [Option.elim_some, List.map_append, List.map_cons, List.map_nil,
        List.nodup_append, List.nodup_singleton,
        List.mem_append, List.mem_singleton, true_and]
      refine ⟨⟨ih.1, ?_⟩, fun f hf => hf.elim (ih.2 f) (fun hfe => hfe ▸ h.2)⟩
      rintro f hf _ rfl rfl
      exact h.1 hf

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

private theorem measurable_size {U : Finset Site} {u : Site} (hu : u ∉ U) :
    Measurable (fun ω : Config => ((clusterOff U ω u).encard : ℝ≥0∞)) := by
  simp only [clusterOff_of_notMem hu]
  exact Bridge.measurable_coe_encard.comp (measurable_clusterOff U u)

private theorem stopped_size {L : ℕ} {U : Finset Site} {u : Site} {next : Rule}
    (hu : u ∉ U) (hquery : ValidQueries L U u next) {R : ℝ} (hR : 0 ≤ R)
    {N : ℕ} {ω : Config}
    (hex : (disc u (runOff U next ω N)).ncard < ⌊R⌋₊ + 1 →
      disc u (runOff U next ω N) = clusterOff U ω u) :
    ({η | ((clusterOff U η u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R} : Set Config).indicator
        (fun η => ((clusterOff U η u).encard : ℝ≥0∞)) ω =
      if (disc u (run next ω N)).ncard < ⌊R⌋₊ + 1
        then ((disc u (run next ω N)).encard : ℝ≥0∞) else 0 := by
  rw [← runOff_eq_run hquery]
  have hD := disc_finite u (runOff U next ω N)
  have htest : ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ↔
      (disc u (runOff U next ω N)).ncard < ⌊R⌋₊ + 1 := by
    refine ⟨fun h => (small_iff hD hR).mp
      ((ENat.toENNReal_mono (encard_le_encard (disc_subset_cluster hu hquery ω N))).trans h),
      fun h => ?_⟩
    rw [← hex h]
    exact (small_iff hD hR).mpr h
  by_cases h : (disc u (runOff U next ω N)).ncard < ⌊R⌋₊ + 1
  · rw [ite_eq_left h, Set.indicator_of_mem (htest.mpr h), hex h]
  · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (htest.mp hm))]

private noncomputable def pOpen (L : ℕ) (β : ℝ≥0) : ℝ :=
  1 - Real.exp (-((β : ℝ) * entryJ L))

private noncomputable def answerMass (L : ℕ) (β : ℝ≥0) (b : Bool) : ℝ :=
  if b = true then pOpen L β else 1 - pOpen L β

private theorem answerMass_nonneg (L : ℕ) (β : ℝ≥0) (b : Bool) :
    0 ≤ answerMass L β b := by
  cases b
  · simp [answerMass, pOpen, (Real.exp_pos _).le]
  · simpa [answerMass, pOpen, sub_nonneg, Real.exp_le_one_iff] using
      mul_nonneg β.coe_nonneg (Auxiliary218.entryJ_nonneg' L)

private noncomputable def answerRatio (L : ℕ) (βy βx : ℝ≥0) (b : Bool) : ℝ :=
  if b = true then pOpen L βx / pOpen L βy else (1 - pOpen L βx) / (1 - pOpen L βy)

private theorem answerRatio_nonneg (L : ℕ) (βy βx : ℝ≥0) (b : Bool) :
    0 ≤ answerRatio L βy βx b := by
  have h : answerRatio L βy βx b = answerMass L βx b / answerMass L βy b := by
    cases b <;> rfl
  rw [h]
  exact div_nonneg (answerMass_nonneg L βx b) (answerMass_nonneg L βy b)

private noncomputable def likelihood (L : ℕ) (βy βx : ℝ≥0) (T : Transcript) : ℝ :=
  (T.map fun a => answerRatio L βy βx a.2).prod

private theorem likelihood_nonneg (L : ℕ) (βy βx : ℝ≥0) (T : Transcript) :
    0 ≤ likelihood L βy βx T := by
  exact List.prod_nonneg fun _ hm => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact answerRatio_nonneg L βy βx a.2

private noncomputable def transcriptMass (L : ℕ) (β : ℝ≥0) (T : Transcript) : ℝ≥0∞ :=
  (T.map fun a => ENNReal.ofReal (answerMass L β a.2)).prod

private theorem transcript_tilt (L : ℕ) (βy βx βt : ℝ≥0) (r m : ℝ) (hm : 0 ≤ m)
    (hlocal : ∀ b, answerMass L βy b * answerRatio L βy βx b ^ r = m * answerMass L βt b)
    (T : Transcript) :
    ENNReal.ofReal (likelihood L βy βx T ^ r) * transcriptMass L βy T =
      ENNReal.ofReal (m ^ T.length) * transcriptMass L βt T := by
  induction T with
  | nil => simp [likelihood, transcriptMass]
  | cons a T ih =>
    have ha : ENNReal.ofReal (answerRatio L βy βx a.2 ^ r) *
        ENNReal.ofReal (answerMass L βy a.2) =
        ENNReal.ofReal m * ENNReal.ofReal (answerMass L βt a.2) := by
      rw [mul_comm, ← ENNReal.ofReal_mul (answerMass_nonneg L βy a.2), hlocal,
        ENNReal.ofReal_mul hm]
    have hcons : likelihood L βy βx (a :: T) = answerRatio L βy βx a.2 * likelihood L βy βx T :=
      rfl
    rw [hcons, Real.mul_rpow (answerRatio_nonneg L βy βx a.2) (likelihood_nonneg L βy βx T),
      ENNReal.ofReal_mul (Real.rpow_nonneg (answerRatio_nonneg L βy βx a.2) _)]
    simp only [transcriptMass, List.map_cons, List.prod_cons, List.length_cons, pow_succ',
      ENNReal.ofReal_mul hm] at ih ⊢
    rw [mul_mul_mul_comm, ha, ih, ← mul_mul_mul_comm]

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

private theorem fiber_mass {L : ℕ} {next : Rule}
    (hquery : ∀ ω m e, next (run next ω m) = some e →
      e ∉ (run next ω m).map Prod.fst ∧ 0 < bondRate L e)
    (β : ℝ≥0) (ω : Config) (n : ℕ) :
    percolationMeasure L β {η | run next η n = run next ω n} =
      transcriptMass L β (run next ω n) := by
  rw [fiber_eq_pi, percolationMeasure_eq_bernoulliPi, bernoulliPi_eq,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  let T := run next ω n
  change (∏ e ∈ (T.map Prod.fst).toFinset,
    ProbabilityTheory.bernoulliMeasure true false (percolationProfile L β e) {ω e}) = _
  have he (e : Bond) (h : e ∈ (T.map Prod.fst).toFinset) :
      ProbabilityTheory.bernoulliMeasure true false (percolationProfile L β e) {ω e} =
        ENNReal.ofReal (answerMass L β (ω e)) := by
    have hr := (queried_spec hquery ω n).2 e (List.mem_toFinset.mp h)
    have hp := Auxiliary218.bondRate_eq_entryJ hr
    cases hb : ω e
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
        (measurableSet_singleton _) (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal]
      simp [answerMass, pOpen, unitInterval.coe_symm_eq, coe_percolationProfile, hp]
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        (measurableSet_singleton _) (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal]
      simp [answerMass, pOpen, coe_percolationProfile, hp]
  rw [Finset.prod_congr rfl he, List.prod_toFinset _ (queried_spec hquery ω n).1, List.map_map]
  unfold transcriptMass
  congr 1
  apply List.map_congr_left
  intro a ha
  have hs : ω a.1 = a.2 := Auxiliary218.runF_snd (fun _ => next) (ω, ω) n a ha
  rw [Function.comp_apply, hs]

local instance Auxiliary1216.transcriptMeasurableSpace : MeasurableSpace (List (Bond × Bool)) := ⊤
local instance Auxiliary1216.transcriptMeasurableSingletonClass : MeasurableSingletonClass (List (Bond × Bool)) := ⟨fun _ => trivial⟩

private theorem measurable_run (next : Rule) (n : ℕ) :
    Measurable fun ω => run next ω n :=
  measurable_to_countable' fun T => by
    have h := Auxiliary218.measurableSet_runF (fun _ => next)
      (fun T e => MeasurableSet.const (next T = some e)) n T
    exact (measurable_id.prodMk measurable_id) h

private theorem lintegral_run_tilt {L : ℕ} {next : Rule}
    (hquery : ∀ ω m e, next (run next ω m) = some e →
      e ∉ (run next ω m).map Prod.fst ∧ 0 < bondRate L e)
    (βy βx βt : ℝ≥0) (r m C : ℝ) (hm : 0 ≤ m) (N : ℕ)
    (hlocal : ∀ b, answerMass L βy b * answerRatio L βy βx b ^ r = m * answerMass L βt b)
    (hproduct : ∀ n : ℕ, n ≤ N → m ^ n ≤ C)
    (F : Transcript → ℝ≥0∞) :
    (∫⁻ ω, F (run next ω N) * ENNReal.ofReal (likelihood L βy βx (run next ω N) ^ r)
      ∂percolationMeasure L βy) ≤
      ENNReal.ofReal C * ∫⁻ ω, F (run next ω N) ∂percolationMeasure L βt := by
  let ρ := fun ω => run next ω N
  have hρ : Measurable ρ := measurable_run _ _
  let Fy := fun T => F T * ENNReal.ofReal (likelihood L βy βx T ^ r)
  let Ft := fun T => ENNReal.ofReal C * F T
  change (∫⁻ ω, Fy (ρ ω) ∂percolationMeasure L βy) ≤
    ENNReal.ofReal C * ∫⁻ ω, F (ρ ω) ∂percolationMeasure L βt
  rw [← lintegral_const_mul' _ (fun ω => F (ρ ω)) ENNReal.ofReal_ne_top]
  change (∫⁻ ω, Fy (ρ ω) ∂percolationMeasure L βy) ≤
    ∫⁻ ω, Ft (ρ ω) ∂percolationMeasure L βt
  rw [← lintegral_map (measurable_of_countable Fy) hρ,
    ← lintegral_map (measurable_of_countable Ft) hρ, lintegral_countable', lintegral_countable']
  apply tsum_le_tsum
  intro T
  dsimp only
  rw [Measure.map_apply hρ (measurableSet_singleton T),
    Measure.map_apply hρ (measurableSet_singleton T)]
  by_cases hT : ∃ ω, ρ ω = T
  · obtain ⟨ω, rfl⟩ := hT
    change (F (ρ ω) * ENNReal.ofReal (likelihood L βy βx (ρ ω) ^ r)) *
        percolationMeasure L βy {η | ρ η = ρ ω} ≤
      (ENNReal.ofReal C * F (ρ ω)) * percolationMeasure L βt {η | ρ η = ρ ω}
    rw [fiber_mass hquery, fiber_mass hquery, mul_assoc, transcript_tilt L βy βx βt r m hm hlocal,
      mul_comm (ENNReal.ofReal C), mul_assoc]
    gcongr
    exact hproduct _ (run_length_le next ω N)
  · have he : ρ ⁻¹' {T} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hw => hT ⟨ω, hw⟩
    simp [he]

private abbrev Marks := Site → Bool

private noncomputable abbrev markLaw (h : unitInterval) : Measure Marks :=
  Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h

private def hit (K : Set Site) : Set Marks :=
  {η | ∃ v ∈ K, η v = true}

private def ghostHit (U : Finset Site) (u : Site) : Set (Config × Marks) :=
  {q | q.2 ∈ hit (clusterOff U q.1 u)}

private theorem measurableSet_hit (K : Set Site) : MeasurableSet (hit K) := by
  have he : hit K = ⋃ v : K, {η : Marks | η v = true} := by
    ext η
    simp [hit]
  rw [he]
  refine MeasurableSet.iUnion fun v => ?_
  change MeasurableSet ((fun η : Marks => η v) ⁻¹' {true})
  exact measurable_pi_apply (v : Site) (measurableSet_singleton true)

private theorem measurableSet_ghostHit {U : Finset Site} {u : Site} (hu : u ∉ U) :
    MeasurableSet (ghostHit U u) := by
  have he : ghostHit U u = ⋃ v : Site, {q : Config × Marks |
      v ∈ clusterOff U q.1 u ∧ q.2 v = true} := by
    ext q
    simp [ghostHit, hit]
  rw [he]
  refine MeasurableSet.iUnion fun v => ?_
  simp only [clusterOff_of_notMem hu]
  have hm : Measurable (fun q : Config × Marks => q.2 v) :=
    (measurable_pi_apply v).comp measurable_snd
  exact (((measurable_clusterOff U u) (measurableSet_mem v)).preimage
    (measurable_fst : Measurable (Prod.fst : Config × Marks → Config))).inter
    (hm (measurableSet_singleton true))

private theorem mark_probability (h : unitInterval) (v : Site) :
    markLaw h {η : Marks | η v = true} = ENNReal.ofReal (h : ℝ) := by
  change markLaw h ((fun η : Marks => η v) ⁻¹' {true}) = _
  rw [← Measure.map_apply (measurable_pi_apply v) (measurableSet_singleton true), markLaw,
    Measure.infinitePi_map_eval]
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
    (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private theorem ghost_mass_le (L : ℕ) (β : ℝ≥0) (h : unitInterval) (hh : 0 < (h : ℝ))
    {U : Finset Site} {u : Site} (hu : u ∉ U) :
    ((percolationMeasure L β).prod (markLaw h)) (ghostHit U u) ≤
      ENNReal.ofReal (h : ℝ) * offMoment L β U 1 u := by
  simp only [offMoment, pow_one]
  rw [Measure.prod_apply (measurableSet_ghostHit hu),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  let K := clusterOff U ω u
  change markLaw h (hit K) ≤ ENNReal.ofReal (h : ℝ) * (K.encard : ℝ≥0∞)
  rcases K.finite_or_infinite with hK | hK
  · let S := hK.toFinset
    have he : hit K = ⋃ v ∈ S, {η : Marks | η v = true} := by
      ext η
      simp [hit, S]
    rw [he, hK.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    calc
      _ ≤ ∑ v ∈ S, markLaw h {η : Marks | η v = true} := measure_biUnion_finset_le _ _
      _ = _ := by simp [mark_probability, S, mul_comm]
  · rw [hK.encard_eq, ENat.toENNReal_top, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hh))]
    exact le_top

private theorem miss_probability (h : unitInterval) {K : Set Site} (hK : K.Finite) :
    markLaw h (hit K)ᶜ = ENNReal.ofReal ((1 - (h : ℝ)) ^ hK.toFinset.card) := by
  have he : (hit K)ᶜ = Set.pi (↑hK.toFinset : Set Site) (fun _ => {false}) := by
    ext η
    simp only [hit, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and,
      Set.mem_pi, Finset.mem_coe, hK.mem_toFinset, Set.mem_singleton_iff]
    simp
  rw [he, markLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [Finset.prod_const, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
    (measurableSet_singleton false) (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, ENNReal.ofReal_pow (sub_nonneg.mpr h.2.2)]

private theorem half_mul_le_hit (h : unitInterval) {K : Set Site} (hK : K.Finite)
    (hsize : (h : ℝ) * (hK.toFinset.card : ℝ) ≤ 1) :
    ENNReal.ofReal ((h : ℝ) / 2) * (K.encard : ℝ≥0∞) ≤ markLaw h (hit K) := by
  let n := hK.toFinset.card
  let x := (h : ℝ) * (n : ℝ)
  have hx : 0 ≤ x := mul_nonneg h.2.1 (Nat.cast_nonneg _)
  have hmiss : (1 - (h : ℝ)) ^ n ≤ Real.exp (-x) := by
    calc
      _ ≤ Real.exp (-(h : ℝ)) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr h.2.2) (by linarith [Real.add_one_le_exp (-(h : ℝ))]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
  have hExp : 0 < Real.exp x := Real.exp_pos _
  have hxexp : Real.exp (-x) ≤ 1 - x / 2 := by
    have h₁ : 0 ≤ 1 - x / 2 := by linarith
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) h₁
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hExp, mul_comm (1 - x / 2)]
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - x from sub_nonneg.mpr hsize)]
  have hprob := probReal_add_probReal_compl (μ := markLaw h) (measurableSet_hit K)
  rw [Measure.real, Measure.real, miss_probability h hK,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr h.2.2) _)] at hprob
  rw [hK.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg h.2.1 (by norm_num : (0 : ℝ) ≤ 2)),
    ← ENNReal.ofReal_toReal (measure_ne_top (markLaw h) _)]
  apply ENNReal.ofReal_le_ofReal
  change (h : ℝ) / 2 * (n : ℝ) ≤ (markLaw h (hit K)).toReal
  calc
    _ = x / 2 := by dsimp [x]; ring
    _ ≤ _ := by linarith [hmiss.trans hxexp]

private theorem truncated_mass_le_ghost (L : ℕ) (β : ℝ≥0) {R : ℝ} (hR : 0 ≤ R)
    (h : unitInterval) (hhR : (h : ℝ) * R ≤ 1)
    {U : Finset Site} {u : Site} (hu : u ∉ U) :
    ENNReal.ofReal ((h : ℝ) / 2) *
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ((clusterOff U ω u).encard : ℝ≥0∞) ∂percolationMeasure L β) ≤
      ((percolationMeasure L β).prod (markLaw h)) (ghostHit U u) := by
  rw [← lintegral_indicator (measurableSet_le (measurable_size hu) measurable_const),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.prod_apply (measurableSet_ghostHit hu)]
  apply lintegral_mono
  intro ω
  let K := clusterOff U ω u
  let A : Set Config := {η | ((clusterOff U η u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}
  change ENNReal.ofReal ((h : ℝ) / 2) *
    A.indicator (fun η => ((clusterOff U η u).encard : ℝ≥0∞)) ω ≤ markLaw h (hit K)
  by_cases hn : (K.encard : ℝ≥0∞) ≤ ENNReal.ofReal R
  · have hK : K.Finite := by
      by_contra h
      simp [Set.Infinite.encard_eq h] at hn
    have hsize : (hK.toFinset.card : ℝ) ≤ R := by
      rwa [hK.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff hR] at hn
    rw [Set.indicator_of_mem (show ω ∈ A from hn)]
    exact half_mul_le_hit h hK ((mul_le_mul_of_nonneg_left hsize h.2.1).trans hhR)
  · simp [Set.indicator_of_notMem (show ω ∉ A from hn)]

set_option linter.unusedVariables false in
/-- The exhaustion condition is only on the support of the positive-rate percolation model. No
subcriticality premise is imposed on this unnormalized estimate. -/
theorem small_seed_stopped_likelihood_bound_of_inputs
    (h_small_seed_tilted_query_bounds : ∀ (r : ℝ) (hr : 1 ≤ r),
      ∃ C₁ : ℝ, ∀ C₀ : ℝ, ∃ C₂ : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
          1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
          ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
          let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
          let py := p βy
          let px := p βx
          let lo := px / py
          let lc := (1 - px) / (1 - py)
          let mr := py * lo ^ r + (1 - py) * lc ^ r
          let pt := py * lo ^ r / mr
          let ν (b : Bool) : ℝ := if b then pt else 1 - pt
          (∀ b : Bool,
            (if b then py else 1 - py) * (if b then lo else lc) ^ r = mr * ν b) ∧
          mr - 1 ≤ C₁ * (px - py) ^ 2 / (py * (1 - py)) ∧
          (px - py) ^ 2 / (py * (1 - py)) ≤
            C₁ * entryJ L * ((βx : ℝ) - βy) ^ 2 ∧
          (∀ N : ℕ, (N : ℝ) ≤ (rangeCount L : ℝ) * (R + 1) → mr ^ N ≤ C₂) ∧
          ∃ βt : ℝ≥0, p βt = pt ∧
            Real.log (Real.exp ((βt : ℝ) * entryJ L) - 1) -
                Real.log (Real.exp ((βy : ℝ) * entryJ L) - 1) =
              r * (Real.log (Real.exp ((βx : ℝ) * entryJ L) - 1) -
                Real.log (Real.exp ((βy : ℝ) * entryJ L) - 1)) ∧
            (βt : ℝ) - βy ≤ C₂ * ((βx : ℝ) - βy))
    (h_ghost_hitting_intensity_comparison : ∀ (L : ℕ) (β₁ β₂ : ℝ≥0)
      (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂)
      (h : Set.Icc (0 : ℝ) 1) (hh : 0 < (h : ℝ)) (hhalf : (h : ℝ) ≤ 1 / 2)
      (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      let marks : Measure ((Fin 6 → ℤ) → Bool) :=
          Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false h
      let hit : (Bond → Bool) → ((Fin 6 → ℤ) → Bool) → Finset (Fin 6 → ℤ) →
            (Fin 6 → ℤ) → Prop := fun ω η U u => ∃ v ∈ clusterOff U ω u, η v = true
      let mass : ℝ≥0 → ℝ := fun b =>
          ((percolationMeasure L b).prod marks {p | hit p.1 p.2 U u}).toReal
      let factor := Real.exp (((β₂ : ℝ) - β₁) / ((β₁ : ℝ) * Real.sqrt (h : ℝ)))
      mass β₂ ≤ mass β₁ * factor)
    (r C₀ : ℝ) (hr : 1 ≤ r) :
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
        ENNReal.ofReal C * offMoment L βy U 1 u := by
  obtain ⟨C₁, hC₁⟩ := h_small_seed_tilted_query_bounds r hr
  obtain ⟨C₂, hC₂⟩ := hC₁ C₀
  let B := Real.exp (2 * C₂ * max C₀ 4)
  refine ⟨C₂ * (2 * B), ?_⟩
  intro L hL βy βx R hy hyx hx hR hnear U u hu next
  dsimp only
  intro hquery _ _ hex
  let cap := ⌊R⌋₊ + 1
  let N := rangeCount L * cap
  let size := fun ω : Config => ((clusterOff U ω u).encard : ℝ≥0∞)
  let A := {ω | size ω ≤ ENNReal.ofReal R}
  let F := fun T : Transcript => if (disc u T).ncard < cap then ((disc u T).encard : ℝ≥0∞) else 0
  let m := pOpen L βy * answerRatio L βy βx true ^ r +
    (1 - pOpen L βy) * answerRatio L βy βx false ^ r
  let pt := pOpen L βy * answerRatio L βy βx true ^ r / m
  have hvalid : ValidQueries L U u next := hquery
  have hraw (ω : Config) (n : ℕ) (e : Bond) (he : next (run next ω n) = some e) :
      e ∉ (run next ω n).map Prod.fst ∧ 0 < bondRate L e := by
    rw [← runOff_eq_run hvalid ω n] at he ⊢
    exact ⟨(hvalid ω n e he).1, (hvalid ω n e he).2.1⟩
  have hA : MeasurableSet A := measurableSet_le (measurable_size hu) measurable_const
  have hstopped (β : ℝ≥0) : ∀ᵐ ω ∂percolationMeasure L β,
      A.indicator size ω = F (run next ω N) :=
    (ae_supported L β).mono fun ω hω => stopped_size hu hvalid hR (hex ω hω)
  obtain ⟨hlocal, _, _, hproduct, βt, hpt, hlog, htBound⟩ :=
    hC₂ L hL βy βx R hy hyx hx hR hnear
  change ∀ b : Bool, answerMass L βy b * answerRatio L βy βx b ^ r =
    m * (if b then pt else 1 - pt) at hlocal
  change pOpen L βt = pt at hpt
  have htLocal (b : Bool) :
      answerMass L βy b * answerRatio L βy βx b ^ r = m * answerMass L βt b := by
    simpa only [answerMass, hpt] using hlocal b
  have hN : (N : ℝ) ≤ (rangeCount L : ℝ) * (R + 1) := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [cap, Nat.cast_add, Nat.cast_one] using add_le_add_left (Nat.floor_le hR) 1
  have hprod (n : ℕ) (hn : n ≤ N) : m ^ n ≤ C₂ :=
    hproduct n ((Nat.cast_le.mpr hn).trans hN)
  have hC₂pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (by simpa using hprod 0 (Nat.zero_le N))
  have hypos : 0 < (βy : ℝ) := by linarith
  have hyx' : (βy : ℝ) < βx := hyx
  have hOpen (β : ℝ≥0) (hβ : 0 < (β : ℝ)) : 0 < pOpen L β := by
    simp only [pOpen, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos hβ (entryJ_pos hL)
  have hopenTerm : 0 < pOpen L βy * answerRatio L βy βx true ^ r :=
    mul_pos (hOpen βy hypos)
      (Real.rpow_pos_of_pos (div_pos (hOpen βx (hypos.trans hyx')) (hOpen βy hypos)) _)
  have hm : 0 < m := add_pos_of_pos_of_nonneg hopenTerm
    (mul_nonneg (answerMass_nonneg L βy false) (Real.rpow_nonneg (answerRatio_nonneg L βy βx false) _))
  have htpos : 0 < (βt : ℝ) := by
    have ht : 0 < pOpen L βt := hpt.symm ▸ div_pos hopenTerm hm
    simp only [pOpen, sub_pos, Real.exp_lt_one_iff, neg_lt_zero] at ht
    exact pos_of_mul_pos_left ht (entryJ_pos hL).le
  have hlogMono {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      Real.log (Real.exp (a * entryJ L) - 1) < Real.log (Real.exp (b * entryJ L) - 1) := by
    apply Real.log_lt_log
    · exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha (entryJ_pos hL)))
    · exact sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab (entryJ_pos hL))) _
  have hyt : βy < βt := by
    by_contra! h
    have hn : ¬ (βy : ℝ) < βt := not_lt.mpr (show (βt : ℝ) ≤ βy from h)
    have h₂ := mul_pos (show 0 < r by linarith) (sub_pos.mpr (hlogMono hypos hyx'))
    rcases lt_or_eq_of_le (le_of_not_gt hn) with hh | hh
    · linarith [hlogMono htpos hh]
    · rw [hh, sub_self] at hlog
      exact (ne_of_gt h₂) hlog.symm
  -- Density at most one half also covers the small radii.
  let S := max 2 R
  have hS : 2 ≤ S := le_max_left _ _
  have hSpos : 0 < S := by linarith
  let h : unitInterval := ⟨S⁻¹, (inv_pos.mpr hSpos).le, inv_le_one_of_one_le₀ (by linarith)⟩
  have hh : 0 < (h : ℝ) := inv_pos.mpr hSpos
  have hhalf : (h : ℝ) ≤ 1 / 2 := by
    change S⁻¹ ≤ 1 / 2
    rw [inv_eq_one_div, div_le_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 2)]
    simpa using hS
  have hhR : (h : ℝ) * R ≤ 1 := by
    rw [show (h : ℝ) = S⁻¹ from rfl, ← div_eq_inv_mul, div_le_iff₀ hSpos, one_mul]
    exact le_max_right _ _
  have hnearS : ((βx : ℝ) - βy) * Real.sqrt S ≤ max C₀ 4 := by
    rcases le_total R 2 with hR₂ | h₂R
    · have hs : Real.sqrt 2 ≤ 2 :=
        (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      rw [show S = 2 from max_eq_left hR₂]
      exact (mul_le_mul (show (βx : ℝ) - βy ≤ 2 by linarith) hs
        (Real.sqrt_nonneg _) (by norm_num)).trans ((by norm_num : (2 : ℝ) * 2 ≤ 4).trans (le_max_right C₀ 4))
    · rw [show S = R from max_eq_right h₂R]
      exact hnear.trans (le_max_left _ _)
  have hfactor : Real.exp (((βt : ℝ) - βy) / ((βy : ℝ) * Real.sqrt (h : ℝ))) ≤ B := by
    apply Real.exp_le_exp.mpr
    have hdenom : (((βt : ℝ) - βy) / ((βy : ℝ) * Real.sqrt (h : ℝ))) =
        ((βt : ℝ) - βy) * Real.sqrt S / (βy : ℝ) := by
      rw [show (h : ℝ) = S⁻¹ from rfl, Real.sqrt_inv]
      field_simp [(Real.sqrt_pos.mpr hSpos).ne', hypos.ne']
    rw [hdenom, div_le_iff₀ hypos]
    calc
      _ ≤ C₂ * (((βx : ℝ) - βy) * Real.sqrt S) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right htBound (Real.sqrt_nonneg _)
      _ ≤ C₂ * max C₀ 4 := mul_le_mul_of_nonneg_left hnearS hC₂pos.le
      _ ≤ (2 * C₂ * max C₀ 4) * (βy : ℝ) := by
        rw [mul_assoc 2 C₂, mul_comm 2, mul_assoc]
        exact le_mul_of_one_le_right (mul_nonneg hC₂pos.le (le_trans (by norm_num)
          (le_max_right C₀ 4))) (by linarith)
  let G := fun β => ((percolationMeasure L β).prod (markLaw h)) (ghostHit U u)
  have hcompare : G βt ≤ ENNReal.ofReal B * G βy := by
    have hc := h_ghost_hitting_intensity_comparison L βy βt (show 0 < βy from hypos) hyt
      h hh hhalf U u
    change (G βt).toReal ≤ (G βy).toReal *
      Real.exp (((βt : ℝ) - βy) / ((βy : ℝ) * Real.sqrt (h : ℝ))) at hc
    calc
      _ = ENNReal.ofReal (G βt).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((G βy).toReal * B) :=
        ENNReal.ofReal_le_ofReal (hc.trans (mul_le_mul_of_nonneg_left hfactor ENNReal.toReal_nonneg))
      _ = _ := by rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol : (∫⁻ ω in A, size ω ∂percolationMeasure L βt) ≤
      ENNReal.ofReal (2 * B) * offMoment L βy U 1 u := by
    have hh' : 0 < (h : ℝ) / 2 := div_pos hh (by norm_num)
    apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hh').ne' ENNReal.ofReal_ne_top).mp
    rw [mul_comm _ (ENNReal.ofReal ((h : ℝ) / 2)), mul_right_comm]
    have he : ENNReal.ofReal ((h : ℝ) / 2) * ENNReal.ofReal (2 * B) =
        ENNReal.ofReal B * ENNReal.ofReal (h : ℝ) := by
      rw [← ENNReal.ofReal_mul hh'.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      ring
    rw [mul_comm (ENNReal.ofReal (2 * B)), he, mul_assoc]
    exact (truncated_mass_le_ghost L βt hR h hhR hu).trans
      (hcompare.trans (mul_le_mul_right (ghost_mass_le L βy h hh hu) _))
  change (∫⁻ ω in A, size ω * ENNReal.ofReal (likelihood L βy βx (runOff U next ω N) ^ r)
      ∂percolationMeasure L βy) ≤ ENNReal.ofReal (C₂ * (2 * B)) * offMoment L βy U 1 u
  calc
    _ = ∫⁻ ω, F (run next ω N) * ENNReal.ofReal (likelihood L βy βx (run next ω N) ^ r)
        ∂percolationMeasure L βy := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr_ae
      filter_upwards [hstopped βy] with ω hw
      by_cases ha : ω ∈ A
      · rw [Set.indicator_of_mem ha] at hw ⊢
        rw [hw, runOff_eq_run hvalid]
      · rw [Set.indicator_of_notMem ha] at hw ⊢
        rw [← hw, zero_mul]
    _ ≤ ENNReal.ofReal C₂ * ∫⁻ ω, F (run next ω N) ∂percolationMeasure L βt :=
      lintegral_run_tilt hraw βy βx βt r m C₂ hm.le N htLocal hprod F
    _ = ENNReal.ofReal C₂ * ∫⁻ ω in A, size ω ∂percolationMeasure L βt := by
      rw [← lintegral_indicator hA]
      exact congrArg (ENNReal.ofReal C₂ * ·) (lintegral_congr_ae (EventuallyEq.symm (hstopped βt)))
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hC₂pos.le, mul_assoc]
      exact mul_le_mul_right hvol _
end Z6
