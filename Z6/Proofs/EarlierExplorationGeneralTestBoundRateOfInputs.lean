module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
public import Z6.Proofs.EarlierExplorationGeneralTestBoundRateOfInputsAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Foundations.Brackets
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.CovarianceSign
import Z6.Bridge.Law

/-!
# The rate piece of the general exploration estimate (conditional on the tail piece)

Proof. Pointwise: conditional on the terminal cluster `C`, the earlier configuration off `C` has
its original law (last clause of the premise); every boundary bond of `C` was tested, so `p D_L
∑_j J_C(j) min(H_g(K_j), a) ≤ a P_N`; with `a S_N ≤ H_g(C)` this gives `½ p D_L Υ^a ≤ H_g + a(u +
E_u)` with `E_u` the conditional mean of (a measurable majorant of) `(P_N/2 - S_N - u)_+` given
the terminal cluster, at the root moved to `0` (translation invariance of the truncated rate and
the tested sum). Moment: rerooting, Cauchy-Schwarz with `𝔼|K_0|² = χ ζ`, and the exponential tail
of the premise summed over the levels `k/2`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2456

section Copies

open Classical

/-- The tested sum of the cluster of `i` off `C` is measurable in the configuration. -/
private theorem measurable_testedSum_clusterOff (g : (Fin 6 → ℤ) → ℝ≥0∞) (C : Finset (Fin 6 → ℤ))
    (i w : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => testedSum g (clusterOff C ω i) w := by
  have h : (fun ω : Bond → Bool => testedSum g (clusterOff C ω i) w) = fun ω =>
      ∑' v, {ω' | v ∈ clusterOff C ω' i}.indicator (fun _ => g (v - w)) ω := by
    funext ω
    unfold testedSum
    rw [tsum_subtype (clusterOff C ω i) (fun v => g (v - w))]
    congr 1
  rw [h]
  exact Measurable.tsum fun v =>
    measurable_const.indicator (Auxiliary257.measurableSet_mem_clusterOff C i v)
/-- From the factorization of events to integrals: if `P(E ∩ φ⁻¹ A) = P(E) Q(ψ⁻¹ A)` for every
measurable `A`, then `∫_E F ∘ φ dP = P(E) ∫ F ∘ ψ dQ`. Applied with `E` the event `terminal = C`,
`φ = closeAt C ∘ fst`, `ψ = closeAt C`, `Q = P_βy` (the last clause of the transcript input):
conditional on the terminal cluster, the earlier configuration off `C` has its original law. -/
private theorem setLIntegral_comp_eq_of_factor {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) (Q : Measure Y) {E : Set Ω}
    {φ : Ω → X} {ψ : Y → X} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h : ∀ A : Set X, MeasurableSet A → P {ω | ω ∈ E ∧ φ ω ∈ A} = P E * Q {y | ψ y ∈ A})
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in E, F (φ ω) ∂P = P E * ∫⁻ y, F (ψ y) ∂Q := by
  have hm : (P.restrict E).map φ = P E • Q.map ψ := by
    ext A hA
    rw [Measure.map_apply hφ hA, Measure.restrict_apply (hφ hA), smul_apply,
      Measure.map_apply hψ hA, smul_eq_mul]
    rw [show φ ⁻¹' A ∩ E = {ω | ω ∈ E ∧ φ ω ∈ A} by ext; simp [and_comm]]
    exact h A hA
  rw [← lintegral_map hF hφ, hm, lintegral_smul_measure, lintegral_map hF hψ, smul_eq_mul]
/-- Every entry of the transcript after `n` steps was produced by a test at some step `i < n`. -/
private theorem exists_step_of_mem_runF (nx : (Bond → Bool) → Auxiliary218.Tr → Option Bond) (ω : Auxiliary218.Om)
    {n : ℕ} {p : Bond × Bool} (hp : p ∈ Auxiliary218.runF nx ω n) :
    ∃ i < n, nx ω.1 (Auxiliary218.runF nx ω i) = some p.1 := by
  induction n with
  | zero => simp [Auxiliary218.runF] at hp
  | succ n ih =>
    rw [Auxiliary218.runF_succ] at hp
    unfold Auxiliary218.stp at hp
    cases hn : nx ω.1 (Auxiliary218.runF nx ω n) with
    | none =>
      rw [hn] at hp
      obtain ⟨i, hi, h⟩ := ih hp
      exact ⟨i, by omega, h⟩
    | some e =>
      rw [hn] at hp
      simp only [Option.elim_some, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · obtain ⟨i, hi, h⟩ := ih hp
        exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, hn⟩

/-- The boundary-bond count, deterministic part: every boundary bond `⟨c, j⟩` of the terminal
cluster `C` (`c ∈ C`, `j ∉ C`, positive rate) was tested at a distinct step whose far end is `j`.
Hence the sum of `f` over the outer ends of boundary bonds is at most the sum of `f` over the far
ends of all tests. With `f j = min(H_g(K_j)/a, 1)` this gives `p D_L Σ_j J_C(j) v_j ≤ P_N`. -/
private theorem boundary_tsum_le (L : ℕ) (nx : (Bond → Bool) → Auxiliary218.Tr → Option Bond)
    (far : (Bond → Bool) → Auxiliary218.Tr → (Fin 6 → ℤ)) (ω : Auxiliary218.Om) (w : Fin 6 → ℤ) (N : ℕ)
    (C : Finset (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → ℝ≥0∞)
    (hstep : ∀ i e, nx ω.1 (Auxiliary218.runF nx ω i) = some e →
      ∃ u ∈ Auxiliary218.disc w ω.1 (Auxiliary218.runF nx ω i), e.1 = s(u, far ω.1 (Auxiliary218.runF nx ω i)))
    (hdisc : Auxiliary218.disc w ω.1 (Auxiliary218.runF nx ω N) = (C : Set (Fin 6 → ℤ)))
    (hbd : ∀ (e : Bond) u v, e.1 = s(u, v) → 0 < bondRate L e → u ∈ C → v ∉ C →
      (e, false) ∈ Auxiliary218.runF nx ω N) :
    ∑' p : {p : (Fin 6 → ℤ) × (Fin 6 → ℤ) //
        p.1 ∈ C ∧ p.2 ∉ C ∧ 0 < interaction L (p.2 - p.1)}, f p.1.2 ≤
      ∑ i ∈ Finset.range N, (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0
        (fun _ => f (far ω.1 (Auxiliary218.runF nx ω i))) := by
  classical
  set D := {p : (Fin 6 → ℤ) × (Fin 6 → ℤ) // p.1 ∈ C ∧ p.2 ∉ C ∧ 0 < interaction L (p.2 - p.1)}
  have hne : ∀ p : D, p.1.1 ≠ p.1.2 := fun p h => p.2.2.1 (h ▸ p.2.1)
  have hex : ∀ p : D, ∃ i < N,
      nx ω.1 (Auxiliary218.runF nx ω i) = some (Auxiliary218.mkBond p.1.1 p.1.2) := by
    intro p
    have hmem := hbd (Auxiliary218.mkBond p.1.1 p.1.2) p.1.1 p.1.2 (Auxiliary218.mkBond_val (hne p))
      (by rw [Auxiliary218.mkBond_eq (hne p), Auxiliary218.bondRate_mk]; exact p.2.2.2) p.2.1 p.2.2.1
    exact exists_step_of_mem_runF nx ω hmem
  choose idx hidxN hidx using hex
  have hfar : ∀ p : D, far ω.1 (Auxiliary218.runF nx ω (idx p)) = p.1.2 := by
    intro p
    obtain ⟨u, hu, he⟩ := hstep _ _ (hidx p)
    have huC : u ∈ C := by
      have := Auxiliary218.disc_mono (Auxiliary218.runF_prefix nx ω (hidxN p).le) hu
      rw [hdisc] at this
      exact_mod_cast this
    rw [Auxiliary218.mkBond_val (hne p), Sym2.eq_iff] at he
    rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.symm
    · exact absurd (h2 ▸ huC) p.2.2.1
  have hinj : Function.Injective idx := by
    intro p q hpq
    have h := (hidx p).symm.trans (hpq ▸ hidx q)
    have h' := congrArg Subtype.val (Option.some_injective _ h)
    rw [Auxiliary218.mkBond_val (hne p), Auxiliary218.mkBond_val (hne q), Sym2.eq_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exact absurd (h1 ▸ p.2.1) q.2.2.1
  set F : ℕ → ℝ≥0∞ := fun i => if i < N then (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0
    (fun _ => f (far ω.1 (Auxiliary218.runF nx ω i))) else 0
  have hval : ∀ p : D, f p.1.2 = F (idx p) := by
    intro p
    simp only [F, hidxN p, ↓reduceIte, hidx p, Option.elim_some, hfar p]
  calc ∑' p : D, f p.1.2 = ∑' p : D, F (idx p) := tsum_congr hval
    _ ≤ ∑' i, F i := tsum_comp_le_tsum_of_injective hinj F
    _ = ∑ i ∈ Finset.range N, F i := by
        refine tsum_eq_sum fun i hi => ?_
        simp only [Finset.mem_range] at hi
        simp [F, hi]
    _ = _ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        simp [F, hi]

/-- A positive interaction value is `1 / D_L = entryJ L`. -/
private theorem interaction_eq_entryJ {L : ℕ} {x : Fin 6 → ℤ} (h : 0 < interaction L x) :
    interaction L x = entryJ L := by
  unfold interaction at *
  split_ifs at * with hx
  · rfl
  · exact absurd h (lt_irrefl 0)

/-- `D_L J_C(j)` counts the boundary bonds `⟨c, j⟩`, `c ∈ C`: the attachment rate sum equals
`entryJ L` times the sum over boundary pairs. -/
private theorem tsum_attachWeight_eq (L : ℕ) (C : Finset (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' j : {j : Fin 6 → ℤ // j ∉ C}, ENNReal.ofReal (attachWeight L C j) * f j =
      ENNReal.ofReal (entryJ L) *
        ∑' p : {p : (Fin 6 → ℤ) × (Fin 6 → ℤ) //
          p.1 ∈ C ∧ p.2 ∉ C ∧ 0 < interaction L (p.2 - p.1)}, f p.1.2 := by
  classical
  have hJ0 : 0 ≤ entryJ L := by unfold entryJ; positivity
  have hpt : ∀ j c, ENNReal.ofReal (interaction L (j - c)) * f j =
      ENNReal.ofReal (entryJ L) * (if 0 < interaction L (j - c) then f j else 0) := by
    intro j c
    by_cases h : 0 < interaction L (j - c)
    · rw [ite_eq_left h, interaction_eq_entryJ h]
    · have h0 : interaction L (j - c) = 0 :=
        le_antisymm (not_lt.mp h) (Bridge.interaction_nonneg L _)
      simp [h0]
  have hj : ∀ j, ENNReal.ofReal (attachWeight L C j) * f j =
      ENNReal.ofReal (entryJ L) * ∑ c ∈ C, (if 0 < interaction L (j - c) then f j else 0) := by
    intro j
    unfold attachWeight
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => Bridge.interaction_nonneg L _, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => hpt j c
  simp_rw [hj]
  rw [ENNReal.tsum_mul_left]
  congr 1
  set D : Set ((Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
    {p | p.1 ∈ C ∧ p.2 ∉ C ∧ 0 < interaction L (p.2 - p.1)}
  rw [show (∑' p : {p : (Fin 6 → ℤ) × (Fin 6 → ℤ) //
      p.1 ∈ C ∧ p.2 ∉ C ∧ 0 < interaction L (p.2 - p.1)}, f p.1.2) =
      ∑' p : D, f (p : (Fin 6 → ℤ) × (Fin 6 → ℤ)).2 from rfl,
    tsum_subtype D (fun p => f p.2), tsum_prod', tsum_comm]
  refine (tsum_subtype {j : Fin 6 → ℤ | j ∉ C}
      (fun j => ∑ c ∈ C, (if 0 < interaction L (j - c) then f j else 0))).trans ?_
  refine tsum_congr fun j => ?_
  by_cases hjC : j ∈ C
  · rw [Set.indicator_of_notMem (by simpa using hjC)]
    symm
    refine tsum_eq_zero_iff.2 fun c => ?_
    rw [Set.indicator_of_notMem]
    simp [D, hjC]
  · rw [Set.indicator_of_mem (by simpa using hjC)]
    rw [tsum_eq_sum (s := C) fun c hc => ?_]
    · refine Finset.sum_congr rfl fun c hc => ?_
      by_cases h : 0 < interaction L (j - c)
      · rw [ite_eq_left h, Set.indicator_of_mem]
        exact ⟨hc, hjC, h⟩
      · rw [ite_eq_right h, Set.indicator_of_notMem]
        simp [D, h]
    · rw [Set.indicator_of_notMem]
      simp [D, hc]

/-- The attachment sum over the outside of the terminal cluster is at most `entryJ L` times the sum
over all tests: combined with `p D_L = p / entryJ L` this is `p D_L Σ_j J_C(j) f(j) ≤ Σ_tests p
f(far)`. -/
private theorem tsum_attachWeight_le_tests (L : ℕ) (nx : (Bond → Bool) → Auxiliary218.Tr → Option Bond)
    (far : (Bond → Bool) → Auxiliary218.Tr → (Fin 6 → ℤ)) (ω : Auxiliary218.Om) (w : Fin 6 → ℤ) (N : ℕ)
    (C : Finset (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → ℝ≥0∞)
    (hstep : ∀ i e, nx ω.1 (Auxiliary218.runF nx ω i) = some e →
      ∃ u ∈ Auxiliary218.disc w ω.1 (Auxiliary218.runF nx ω i), e.1 = s(u, far ω.1 (Auxiliary218.runF nx ω i)))
    (hdisc : Auxiliary218.disc w ω.1 (Auxiliary218.runF nx ω N) = (C : Set (Fin 6 → ℤ)))
    (hbd : ∀ (e : Bond) u v, e.1 = s(u, v) → 0 < bondRate L e → u ∈ C → v ∉ C →
      (e, false) ∈ Auxiliary218.runF nx ω N) :
    ∑' j : {j : Fin 6 → ℤ // j ∉ C}, ENNReal.ofReal (attachWeight L C j) * f j ≤
      ENNReal.ofReal (entryJ L) * ∑ i ∈ Finset.range N, (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0
        (fun _ => f (far ω.1 (Auxiliary218.runF nx ω i))) := by
  rw [tsum_attachWeight_eq]
  gcongr
  exact boundary_tsum_le L nx far ω w N C f hstep hdisc hbd

/-- Closing the bonds at `C` does not change a cluster that avoids `C`. Used on
the event `terminal = C`: for `j ∉ C` the earlier cluster `K_j` is the cluster of `j` off `C`. -/
private theorem cluster_closeAt_eq_of_avoid {C : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    {j : Fin 6 → ℤ} (h : ∀ y ∈ cluster ω j, y ∉ C) :
    cluster (closeAt C ω) j = cluster ω j := by
  classical
  refine Set.Subset.antisymm (fun y hy => Auxiliary13.mem_cluster_of_closeAt hy) fun y hy => ?_
  change Relation.ReflTransGen _ j y at hy
  change Relation.ReflTransGen _ j y
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    rename_i b c
    obtain ⟨hne, hω⟩ := hbc
    refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
    have hb : b ∈ cluster ω j := hab
    have hc : c ∈ cluster ω j := Relation.ReflTransGen.tail hab ⟨hne, hω⟩
    have hn : ¬ ∃ a ∈ C, a ∈ s(b, c) := by
      rintro ⟨a, haC, ha⟩
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact h _ hb haC
      · exact h _ hc haC
    unfold closeAt
    rw [ite_eq_right hn]
    exact hω

/-- On the terminal cluster `C` of the two-stage exploration, for `j ∉ C` the earlier cluster
of `j` is its cluster off `C` in the earlier configuration: `K_j(ω₁) = K_j^C(ω₁)`. -/
private theorem cluster_eq_clusterOff_of_terminal {C : Finset (Fin 6 → ℤ)} {ω : Auxiliary218.Om}
    {w j : Fin 6 → ℤ} (hterm : cluster (Auxiliary218.supC ω) w = (C : Set (Fin 6 → ℤ))) (hj : j ∉ C) :
    clusterOff C ω.1 j = cluster ω.1 j := by
  have havoid : ∀ y ∈ cluster ω.1 j, y ∉ C := by
    intro y hy hyC
    have hy' : y ∈ cluster (Auxiliary218.supC ω) j := Auxiliary218.cluster_le_supC ω j hy
    have hyw : y ∈ cluster (Auxiliary218.supC ω) w := by rw [hterm]; exact_mod_cast hyC
    have hjw : cluster (Auxiliary218.supC ω) j = cluster (Auxiliary218.supC ω) w := by
      rw [← cluster_eq_of_mem hy', ← cluster_eq_of_mem hyw]
    have : j ∈ cluster (Auxiliary218.supC ω) w := hjw ▸ mem_cluster_self _ j
    rw [hterm] at this
    exact hj (by exact_mod_cast this)
  ext y
  simp only [clusterOff, Set.mem_ofPred_eq, hj, not_false_eq_true, true_and]
  rw [cluster_closeAt_eq_of_avoid havoid]

/-- Truncating every term at `a` does not change the sum truncated at `a`. -/
private theorem min_tsum_min_eq {ι : Type*} (g : ι → ℝ≥0∞) (a : ℝ≥0∞) :
    min (∑' i, min (g i) a) a = min (∑' i, g i) a := by
  by_cases h : ∃ i, a ≤ g i
  · obtain ⟨i, hi⟩ := h
    have h1 : a ≤ ∑' i, min (g i) a :=
      le_trans (le_of_eq (min_eq_right hi).symm) (le_tsum (fun j => min (g j) a) i)
    have h2 : a ≤ ∑' i, g i := le_trans hi (le_tsum g i)
    rw [min_eq_right h1, min_eq_right h2]
  · push Not at h
    simp_rw [min_eq_left (h _).le]

/-- The transcript input takes a real test. With the real truncation
`g_a(x) = (min (g x) a).toReal`, on a finite cluster the real tested sum truncated at `a` is
the `ℝ≥0∞` tested sum of `g` truncated at `a`; so the threshold variables `v_i` of the paper are the
same for `g` and `g_a`. -/
private theorem min_real_testedSum_trunc (g : (Fin 6 → ℤ) → ℝ≥0∞) {K : Set (Fin 6 → ℤ)}
    (hK : K.Finite) (w : Fin 6 → ℤ) {a : ℝ} (ha : 0 ≤ a) :
    min (∑' v : K, (min (g ((v : Fin 6 → ℤ) - w)) (ENNReal.ofReal a)).toReal) a =
      (min (testedSum g K w) (ENNReal.ofReal a)).toReal := by
  have hfin : ∀ v : K, min (g ((v : Fin 6 → ℤ) - w)) (ENNReal.ofReal a) ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hX : ∑' v : K, min (g ((v : Fin 6 → ℤ) - w)) (ENNReal.ofReal a) ≠ ⊤ := by
    have : Fintype K := hK.fintype
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun v _ => hfin v
  rw [← ENNReal.tsum_toReal_eq hfin]
  have hm : min (∑' v : K, min (g ((v : Fin 6 → ℤ) - w)) (ENNReal.ofReal a)).toReal a =
      (min (∑' v : K, min (g ((v : Fin 6 → ℤ) - w)) (ENNReal.ofReal a))
        (ENNReal.ofReal a)).toReal := by
    rw [ENNReal.toReal_min hX ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha]
  rw [hm, min_tsum_min_eq (fun v : K => g ((v : Fin 6 → ℤ) - w))]
  rfl

end Copies

/-- Closing the bonds at `C` twice is closing them once. -/
private theorem closeAt_idem (C : Finset (Fin 6 → ℤ)) (η : Bond → Bool) :
    closeAt C (closeAt C η) = closeAt C η := by
  funext e
  unfold closeAt
  split_ifs <;> rfl

/-- The supremum configuration of the two stages is measurable. -/
private theorem measurable_supC : Measurable Auxiliary218.supC := by
  refine measurable_pi_iff.mpr fun e => ?_
  unfold Auxiliary218.supC
  fun_prop

/-- Deterministic part of the pointwise bound at a configuration where the exploration (rooted at `0`)
has ended at step `N` with terminal cluster `C`. -/
private theorem det_bound (L : ℕ) (g : (Fin 6 → ℤ) → ℝ≥0∞) {a : ℝ} (ha : 0 < a) (u p : ℝ)
    (hp : 0 ≤ p) (hJ : 0 < entryJ L)
    (nx : (Bond → Bool) → Auxiliary218.Tr → Option Bond) (far : (Bond → Bool) → Auxiliary218.Tr → (Fin 6 → ℤ))
    (ω : Auxiliary218.Om) (C : Finset (Fin 6 → ℤ)) (N : ℕ) (gr : (Fin 6 → ℤ) → ℝ)
    (hgr : ∀ x, gr x = (min (g x) (ENNReal.ofReal a)).toReal)
    (hstep : ∀ i e, nx ω.1 (Auxiliary218.runF nx ω i) = some e →
      ∃ x ∈ Auxiliary218.disc 0 ω.1 (Auxiliary218.runF nx ω i), e.1 = s(x, far ω.1 (Auxiliary218.runF nx ω i)))
    (hterm : cluster (Auxiliary218.supC ω) 0 = (C : Set (Fin 6 → ℤ)))
    (hdisc : Auxiliary218.disc 0 ω.1 (Auxiliary218.runF nx ω N) = (C : Set (Fin 6 → ℤ)))
    (hbd : ∀ (e : Bond) x y, e.1 = s(x, y) → 0 < bondRate L e → x ∈ C → y ∉ C →
      (e, false) ∈ Auxiliary218.runF nx ω N)
    (hS : a * SS gr a nx far ω N ≤ ∑' y : (C : Set (Fin 6 → ℤ)), gr ((y : Fin 6 → ℤ) - 0))
    (hfin : ∀ x, (cluster ω.1 x).Finite) :
    ENNReal.ofReal (p / entryJ L / 2) *
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          min (testedSum g (clusterOff C ω.1 i) 0) (ENNReal.ofReal a) ≤
      testedSum g C 0 + ENNReal.ofReal a * (ENNReal.ofReal u +
        ENNReal.ofReal (PP p gr a nx far ω N / 2 - SS gr a nx far ω N - u)) := by
  set f : (Fin 6 → ℤ) → ℝ≥0∞ := fun j =>
    min (testedSum g (cluster ω.1 j) 0) (ENNReal.ofReal a) with hf
  have h1 : ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
      min (testedSum g (clusterOff C ω.1 i) 0) (ENNReal.ofReal a) =
      ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) * f i := by
    refine tsum_congr fun i => ?_
    rw [cluster_eq_clusterOff_of_terminal hterm i.2]
  have h2 := tsum_attachWeight_le_tests L nx far ω 0 N C f hstep hdisc hbd
  have hv0 : ∀ i, 0 ≤ vv gr a nx far ω i := by
    intro i
    unfold vv
    refine le_min (div_nonneg (tsum_nonneg fun y => ?_) ha.le) zero_le_one
    rw [hgr]; exact ENNReal.toReal_nonneg
  have h3 : ∀ i, (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0 (fun _ => f (far ω.1 (Auxiliary218.runF nx ω i))) =
      ENNReal.ofReal a * ENNReal.ofReal ((nx ω.1 (Auxiliary218.runF nx ω i)).elim 0 (fun _ => (1 : ℝ)) *
        vv gr a nx far ω i) := by
    intro i
    have hv : ENNReal.ofReal a * ENNReal.ofReal (vv gr a nx far ω i) =
        f (far ω.1 (Auxiliary218.runF nx ω i)) := by
      have hm := min_real_testedSum_trunc g (hfin (far ω.1 (Auxiliary218.runF nx ω i))) 0 ha.le
      have hvv : vv gr a nx far ω i = (min (testedSum g (cluster ω.1 (far ω.1
          (Auxiliary218.runF nx ω i))) 0) (ENNReal.ofReal a)).toReal / a := by
        unfold vv
        simp only [hgr]
        rw [show (1 : ℝ) = a / a from (div_self ha.ne').symm, min_div_div_right ha.le, hm]
      rw [hvv, ← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ _ ha.ne', ENNReal.ofReal_toReal]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    cases hn : nx ω.1 (Auxiliary218.runF nx ω i) with
    | none => simp
    | some e => simp only [Option.elim_some, one_mul]; exact hv.symm
  have ht : ∀ i, 0 ≤ (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0 (fun _ => (1 : ℝ)) *
      vv gr a nx far ω i := by
    intro i
    refine mul_nonneg ?_ (hv0 i)
    cases nx ω.1 (Auxiliary218.runF nx ω i) <;> simp
  have hPP : PP p gr a nx far ω N = p * ∑ i ∈ Finset.range N,
      (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0 (fun _ => (1 : ℝ)) * vv gr a nx far ω i := by
    unfold PP
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  set PPN := PP p gr a nx far ω N
  set SSN := SS gr a nx far ω N
  have hHr : ENNReal.ofReal (∑' y : (C : Set (Fin 6 → ℤ)), gr ((y : Fin 6 → ℤ) - 0)) ≤
      testedSum g C 0 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y => by rw [hgr]; exact ENNReal.toReal_nonneg)
      (Summable.of_finite)]
    unfold testedSum
    refine tsum_le_tsum fun y => ?_
    rw [hgr, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  have hSS : ENNReal.ofReal a * ENNReal.ofReal SSN ≤ testedSum g C 0 := by
    rw [← ENNReal.ofReal_mul ha.le]
    exact (ENNReal.ofReal_le_ofReal hS).trans hHr
  have hsplit : ENNReal.ofReal (PPN / 2) ≤ ENNReal.ofReal SSN +
      (ENNReal.ofReal u + ENNReal.ofReal (PPN / 2 - SSN - u)) := by
    calc ENNReal.ofReal (PPN / 2) = ENNReal.ofReal (SSN + (u + (PPN / 2 - SSN - u))) := by
          congr 1; ring
      _ ≤ ENNReal.ofReal SSN + ENNReal.ofReal (u + (PPN / 2 - SSN - u)) := ENNReal.ofReal_add_le
      _ ≤ _ := by gcongr; exact ENNReal.ofReal_add_le
  calc _ = ENNReal.ofReal (p / entryJ L / 2) *
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) * f i := by rw [h1]
    _ ≤ ENNReal.ofReal (p / entryJ L / 2) * (ENNReal.ofReal (entryJ L) *
        ∑ i ∈ Finset.range N, (nx ω.1 (Auxiliary218.runF nx ω i)).elim 0
          (fun _ => f (far ω.1 (Auxiliary218.runF nx ω i)))) := by gcongr
    _ = ENNReal.ofReal a * ENNReal.ofReal (PPN / 2) := by
        rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum,
          ← ENNReal.ofReal_sum_of_nonneg fun i _ => ht i, ← ENNReal.ofReal_mul ha.le,
          ← ENNReal.ofReal_mul hJ.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul ha.le, hPP]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal SSN +
        (ENNReal.ofReal u + ENNReal.ofReal (PPN / 2 - SSN - u))) := by gcongr
    _ = ENNReal.ofReal a * ENNReal.ofReal SSN +
        ENNReal.ofReal a * (ENNReal.ofReal u + ENNReal.ofReal (PPN / 2 - SSN - u)) := by
        rw [mul_add]
    _ ≤ _ := by gcongr

/-- From the conditional law off `C` and the pointwise bound on the event `terminal = C` to the
pointwise bound for the truncated rate at `(C, 0)`. -/
private theorem pointwise_of_factor (L : ℕ) (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞) (a u c : ℝ)
    (C : Finset (Fin 6 → ℤ)) {Pm : Measure Auxiliary218.Om} [IsFiniteMeasure Pm] {Ev : Set Auxiliary218.Om}
    (hEv : MeasurableSet Ev) (G : Auxiliary218.Om → ℝ≥0∞)
    (hfac : ∀ A : Set (Bond → Bool), MeasurableSet A →
      Pm {ω | ω ∈ Ev ∧ closeAt C ω.1 ∈ A} =
        Pm Ev * percolationMeasure L βy {ω | closeAt C ω ∈ A})
    (hpt : ∀ᵐ ω ∂Pm, ω ∈ Ev → ENNReal.ofReal c *
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          min (testedSum g (clusterOff C ω.1 i) 0) (ENNReal.ofReal a) ≤
        testedSum g C 0 + ENNReal.ofReal a * (ENNReal.ofReal u + G ω))
    (h0 : Pm Ev ≠ 0) :
    ENNReal.ofReal c * ua L βy g a ((C : Set (Fin 6 → ℤ)), 0) ≤
      testedSum g C 0 + ENNReal.ofReal a *
        (ENNReal.ofReal u + (∫⁻ ω in Ev, G ω ∂Pm) / Pm Ev) := by
  set F : (Bond → Bool) → ℝ≥0∞ := fun η => ∑' i : {i : (Fin 6 → ℤ) // i ∉ C},
    ENNReal.ofReal (attachWeight L C i) *
      min (testedSum g (clusterOff C η i) 0) (ENNReal.ofReal a) with hF
  have hFi : ∀ i : {i : Fin 6 → ℤ // i ∉ C}, Measurable fun η : Bond → Bool =>
      ENNReal.ofReal (attachWeight L C i) *
        min (testedSum g (clusterOff C η i) 0) (ENNReal.ofReal a) := fun i =>
    ((measurable_testedSum_clusterOff g C i 0).min measurable_const).const_mul _
  have hFm : Measurable F := Measurable.tsum fun i => hFi i
  have hFc : ∀ η, F (closeAt C η) = F η := by
    intro η
    simp only [hF, clusterOff, closeAt_idem]
  have hua : ua L βy g a ((C : Set (Fin 6 → ℤ)), 0) = ∫⁻ η, F η ∂percolationMeasure L βy := by
    unfold ua
    rw [finLift_coe]
    simp only [hF]
    rw [lintegral_tsum fun i => (hFi i).aemeasurable]
    refine tsum_congr fun i => ?_
    rw [lintegral_const_mul _ ((measurable_testedSum_clusterOff g C i 0).min measurable_const)]
  have hcond := setLIntegral_comp_eq_of_factor Pm (percolationMeasure L βy) (E := Ev)
    (φ := fun ω : Auxiliary218.Om => closeAt C ω.1) (ψ := closeAt C)
    ((measurable_closeAt C).comp measurable_fst) (measurable_closeAt C) hfac hFm
  simp only [hFc] at hcond
  have hfinE : Pm Ev ≠ ⊤ := measure_ne_top _ _
  have hmain : ENNReal.ofReal c * ua L βy g a ((C : Set (Fin 6 → ℤ)), 0) * Pm Ev ≤
      Pm Ev * (testedSum g C 0 + ENNReal.ofReal a * ENNReal.ofReal u) +
        ENNReal.ofReal a * ∫⁻ ω in Ev, G ω ∂Pm := by
    calc ENNReal.ofReal c * ua L βy g a ((C : Set (Fin 6 → ℤ)), 0) * Pm Ev
        = ENNReal.ofReal c * (Pm Ev * ∫⁻ η, F η ∂percolationMeasure L βy) := by
          rw [hua]; ring
      _ = ENNReal.ofReal c * ∫⁻ ω in Ev, F ω.1 ∂Pm := by rw [hcond]
      _ = ∫⁻ ω in Ev, ENNReal.ofReal c * F ω.1 ∂Pm :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ω in Ev, ((testedSum g C 0 + ENNReal.ofReal a * ENNReal.ofReal u) +
            ENNReal.ofReal a * G ω) ∂Pm := by
          refine lintegral_mono_ae ((ae_restrict_iff' hEv).2 (hpt.mono fun ω h hω => ?_))
          rw [add_assoc, ← mul_add]; exact h hω
      _ = _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (Pm Ev)]
  have hdiv : ENNReal.ofReal c * ua L βy g a ((C : Set (Fin 6 → ℤ)), 0) ≤
      (Pm Ev * (testedSum g C 0 + ENNReal.ofReal a * ENNReal.ofReal u) +
        ENNReal.ofReal a * ∫⁻ ω in Ev, G ω ∂Pm) / Pm Ev := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hfinE)]
    exact hmain
  refine hdiv.trans (le_of_eq ?_)
  rw [ENNReal.add_div, mul_comm (Pm Ev), ENNReal.mul_div_cancel_right h0 hfinE, mul_div_assoc]
  ring

end Auxiliary2456

/-- The premise `h_earlier_exploration_general_test_bound_tail` is used once, at `(L, β_y, β, a)`,
root `0` and the real test `(min g a).toReal`, when `β_y < β`; its exploration clauses give the
pointwise bound, its tail the moment bound, its last clause the conditional law off the terminal
cluster. -/
theorem earlier_exploration_general_test_bound_rate_of_inputs
    (h_earlier_exploration_general_test_bound_tail : ∀ (L : ℕ) (_hL : 1 ≤ L)
      (βy β : ℝ≥0) (_hβy : βy < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (a : ℝ) (_ha : 0 < a) (g : (Fin 6 → ℤ) → ℝ) (_hg : ∀ x, 0 ≤ g x) (w : (Fin 6 → ℤ)),
      let Ω := (Bond → Bool) × (Bond → Bool)
      let Transcript := List (Bond × Bool)
      let P : Measure Ω := (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
      let terminal := fun ω : Ω => cluster (fun e => ω.1 e || ω.2 e) w
      let discovered := fun (ω : Bond → Bool) (T : Transcript) =>
        cluster ω w ∪ {v : (Fin 6 → ℤ) | ∃ p ∈ T, p.2 = true ∧ ∃ u ∈ p.1.1, v ∈ cluster ω u}
      ∃ next : (Bond → Bool) → Transcript → Option Bond,
      ∃ far : (Bond → Bool) → Transcript → (Fin 6 → ℤ),
        let run := fun (ω : Ω) (n : ℕ) =>
          (fun T : Transcript => (next ω.1 T).elim T (fun e => T ++ [(e, ω.2 e)]))^[n] []
        let earlier := fun (ω : Ω) (i : ℕ) => cluster ω.1 (far ω.1 (run ω i))
        let Hg := fun C : Set (Fin 6 → ℤ) => ∑' v : C, g ((v : (Fin 6 → ℤ)) - w)
        let v := fun ω i => min (Hg (earlier ω i) / a) 1
        let X := fun (ω : Ω) i => (next ω.1 (run ω i)).elim 0 (fun e => if ω.2 e then (1 : ℝ) else 0)
        let p := 1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L))
        let Pn := fun (ω : Ω) (n : ℕ) => ∑ i ∈ Finset.range n,
          p * (next ω.1 (run ω i)).elim 0 (fun _ => (1 : ℝ)) * v ω i
        let Sn := fun (ω : Ω) (n : ℕ) => ∑ i ∈ Finset.range n, X ω i * v ω i
        (∀ T e, MeasurableSet {ω : Bond → Bool | next ω T = some e}) ∧
        (∀ T z, MeasurableSet {ω : Bond → Bool | far ω T = z}) ∧
        (∀ (T : Transcript) (e : Bond) (i : ℕ), ∀ A : Set (Bond → Bool), MeasurableSet A →
          let event := {ω : Ω | ω.1 ∈ A ∧ run ω i = T ∧ next ω.1 T = some e}
          P (event ∩ {ω | ω.2 e = true}) = ENNReal.ofReal p * P event) ∧
        (∀ᵐ ω ∂P,
          (∀ i e, next ω.1 (run ω i) = some e →
            0 < bondRate L e ∧ e ∉ (run ω i).map Prod.fst ∧
            ∃ u ∈ discovered ω.1 (run ω i),
              far ω.1 (run ω i) ∉ discovered ω.1 (run ω i) ∧
                e.1 = s(u, far ω.1 (run ω i))) ∧
          ∃ N : ℕ, next ω.1 (run ω N) = none ∧ discovered ω.1 (run ω N) = terminal ω ∧
            (∀ i < N, X ω i = 1 → earlier ω i ⊆ terminal ω) ∧
            (∀ i < N, ∀ j < N, i ≠ j → X ω i = 1 → X ω j = 1 →
              Disjoint (earlier ω i) (earlier ω j)) ∧
            a * (∑ i ∈ Finset.range N, X ω i * v ω i) ≤ Hg (terminal ω) ∧
            (∀ (e : Bond) u v, e.1 = s(u, v) → 0 < bondRate L e → u ∈ terminal ω →
              v ∉ terminal ω → (e, false) ∈ run ω N)) ∧
        (∀ u : ℝ, 1 ≤ u →
          P {ω | ∃ N : ℕ, next ω.1 (run ω N) = none ∧ u < Pn ω N / 2 - Sn ω N} ≤
            ENNReal.ofReal (Real.exp (1 - u) / a) *
              ∑' x : (Fin 6 → ℤ), twoPoint L β x * ENNReal.ofReal (g x)) ∧
        ∀ (C : Finset (Fin 6 → ℤ)) (A : Set (Bond → Bool)), MeasurableSet A →
          P {ω | terminal ω = (C : Set (Fin 6 → ℤ)) ∧ closeAt C ω.1 ∈ A} =
            P {ω | terminal ω = (C : Set (Fin 6 → ℤ))} *
              percolationMeasure L βy {ω | closeAt C ω ∈ A})
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (βy : ℝ≥0) (hβy : βy ≤ β)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (a : ℝ) (ha : 0 < a) (u : ℝ) (hu : 1 ≤ u) :
    let p := 1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L))
    let Ua := fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => finLift (fun C =>
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          ∫⁻ ω, min (testedSum g (clusterOff C ω i) q.2) (ENNReal.ofReal a)
            ∂percolationMeasure L βy) q.1
    ∃ E : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ),
        ENNReal.ofReal (p / entryJ L / 2) * Ua q ≤
          testedSum g q.1 q.2 + ENNReal.ofReal a * (ENNReal.ofReal u + E q)) ∧
      ∫⁻ q, E q ∂rootedLaw L β ≤
        ENNReal.ofReal (3 * Real.exp (-u / 2)) *
          (ENNReal.ofReal (zetaReal L β) * (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) /
            ENNReal.ofReal (chiReal L β * a)) ^ (1 / 2 : ℝ) := by
  intro p Ua
  have hJ0 : 0 ≤ entryJ L := by unfold entryJ; positivity
  have hp0 : 0 ≤ p := by
    have h : 0 ≤ ((β : ℝ) - βy) * entryJ L :=
      mul_nonneg (sub_nonneg.2 (by exact_mod_cast hβy)) hJ0
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 h)
    show 0 ≤ 1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L))
    linarith
  rcases eq_or_lt_of_le hβy with heq | hlt
  · -- `β_y = β`: `p = 0`
    have hp : p = 0 := by
      show 1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L)) = 0
      rw [heq, sub_self, zero_mul, neg_zero, Real.exp_zero, sub_self]
    refine ⟨fun _ => 0, fun q => ?_, ?_⟩
    · rw [hp, zero_div, zero_div, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    · rw [lintegral_zero]; exact zero_le
  have hβyc : (βy : ℝ≥0∞) < criticalIntensity L :=
    lt_trans (by exact_mod_cast hlt) hβ
  set gr : (Fin 6 → ℤ) → ℝ := fun x => (min (g x) (ENNReal.ofReal a)).toReal with hgr
  have hgr0 : ∀ x, 0 ≤ gr x := fun x => ENNReal.toReal_nonneg
  obtain ⟨next, far, -, -, -, hae, htail, hfac⟩ :=
    h_earlier_exploration_general_test_bound_tail L hL βy β hlt hβ a ha gr hgr0 0
  set Pm : Measure Auxiliary218.Om := (percolationMeasure L βy).prod (percolationMeasure L (β - βy))
    with hPm
  set T : Auxiliary218.Om → Set (Fin 6 → ℤ) := fun ω => cluster (Auxiliary218.supC ω) 0 with hT
  have hTm : ∀ B : Set (Fin 6 → ℤ), MeasurableSet {ω : Auxiliary218.Om | T ω = B} := fun B =>
    Auxiliary2456.measurable_supC (measurableSet_cluster_eq 0 B)
  have hae' : ∀ᵐ ω ∂Pm, (∀ i e, next ω.1 (Auxiliary218.runF next ω i) = some e →
        ∃ x ∈ Auxiliary218.disc 0 ω.1 (Auxiliary218.runF next ω i), e.1 = s(x, far ω.1 (Auxiliary218.runF next ω i))) ∧
      ∃ N, next ω.1 (Auxiliary218.runF next ω N) = none ∧
        Auxiliary218.disc 0 ω.1 (Auxiliary218.runF next ω N) = T ω ∧
        a * Auxiliary2456.SS gr a next far ω N ≤ ∑' y : T ω, gr ((y : Fin 6 → ℤ) - 0) ∧
        (∀ (e : Bond) x y, e.1 = s(x, y) → 0 < bondRate L e → x ∈ T ω → y ∉ T ω →
          (e, false) ∈ Auxiliary218.runF next ω N) := by
    filter_upwards [hae] with ω h
    obtain ⟨hs, N, hN, hd, -, -, hS, hb⟩ := h
    exact ⟨fun i e he => by
      obtain ⟨-, -, x, hx, -, hxe⟩ := hs i e he
      exact ⟨x, hx, hxe⟩, N, hN, hd, hS, hb⟩
  have hfinP : ∀ᵐ ω ∂Pm, ∀ x, (cluster ω.1 x).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Auxiliary45.ae_all_clusters_finite hβyc)
  -- the level sets of `(P_N/2 - S_N - u)_+` and their tail (the premise)
  set S : ℕ → Set Auxiliary218.Om := fun k => {ω | ∃ N : ℕ, next ω.1 (Auxiliary218.runF next ω N) = none ∧
      u + (k : ℝ) / 2 < Auxiliary2456.PP p gr a next far ω N / 2 - Auxiliary2456.SS gr a next far ω N}
    with hS
  have hSanti : Antitone S := by
    intro j k hjk ω hω
    obtain ⟨N, hN, h⟩ := hω
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact ⟨N, hN, by linarith⟩
  set K := ∑' v : (Fin 6 → ℤ), twoPoint L β v * g v with hK
  have hSP : ∀ k : ℕ, Pm (S k) ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) / 2))) *
      (ENNReal.ofReal (Real.exp (1 - u) / a) * K) := by
    intro k
    have hk : (1 : ℝ) ≤ u + (k : ℝ) / 2 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have h1 : Pm (S k) ≤ ENNReal.ofReal (Real.exp (1 - (u + (k : ℝ) / 2)) / a) *
        ∑' x : (Fin 6 → ℤ), twoPoint L β x * ENNReal.ofReal (gr x) := htail (u + (k : ℝ) / 2) hk
    refine h1.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr ?_ * ?_
    · apply le_of_eq
      congr 1
      rw [← mul_div_assoc, ← Real.exp_add]
      congr 2
      ring
    · refine tsum_le_tsum fun x => ?_
      gcongr
      show ENNReal.ofReal ((min (g x) (ENNReal.ofReal a)).toReal) ≤ g x
      rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))]
      exact min_le_left _ _
  obtain ⟨D, hDm, hDmaj, hD2⟩ := Auxiliary2456.exists_majorant Pm S hSanti _ hSP
  -- the conditional mean `E_u` given the terminal cluster (root `0`)
  set E0 : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun B => if Pm {ω | T ω = B} = 0 then ⊤ else
    (∫⁻ ω in {ω | T ω = B}, D ω ∂Pm) / Pm {ω | T ω = B} with hE0
  have hE0mul : ∀ B, Pm {ω | T ω = B} * E0 B = ∫⁻ ω in {ω | T ω = B}, D ω ∂Pm := by
    intro B
    by_cases h : Pm {ω | T ω = B} = 0
    · rw [h, zero_mul, Measure.restrict_eq_zero.2 h, lintegral_zero_measure]
    · simp only [hE0, h, ↓reduceIte]
      exact ENNReal.mul_div_cancel h (measure_ne_top _ _)
  refine ⟨fun q => E0 ((· + -q.2) '' q.1), fun q => ?_, ?_⟩
  · -- the pointwise bound
    obtain ⟨A, v⟩ := q
    change ENNReal.ofReal (p / entryJ L / 2) * Auxiliary2456.ua L βy g a (A, v) ≤
      testedSum g A v + ENNReal.ofReal a * (ENNReal.ofReal u + E0 ((· + -v) '' A))
    rw [← Auxiliary2456.ua_image_add L βy g a A v (-v), ← Auxiliary2456.testedSum_image_add g A v (-v),
      add_neg_cancel]
    by_cases hJ : entryJ L = 0
    · rw [hJ, div_zero, zero_div, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    have hJp : 0 < entryJ L := lt_of_le_of_ne hJ0 (Ne.symm hJ)
    by_cases hB : ((· + -v) '' A).Finite
    swap
    · have h0 : Auxiliary2456.ua L βy g a ((· + -v) '' A, 0) = 0 := by
        unfold Auxiliary2456.ua finLift; simp only [hB, ↓reduceDIte]
      rw [h0, mul_zero]; exact zero_le
    obtain ⟨C, hC⟩ := hB.exists_finset_coe
    rw [← hC]
    by_cases h0 : Pm {ω | T ω = (C : Set (Fin 6 → ℤ))} = 0
    · simp only [hE0, h0, ↓reduceIte]
      rw [add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne', add_top]
      exact le_top
    · have hpt : ∀ᵐ ω ∂Pm, ω ∈ {ω | T ω = (C : Set (Fin 6 → ℤ))} →
          ENNReal.ofReal (p / entryJ L / 2) *
            ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
              min (testedSum g (clusterOff C ω.1 i) 0) (ENNReal.ofReal a) ≤
            testedSum g C 0 + ENNReal.ofReal a * (ENNReal.ofReal u + D ω) := by
        filter_upwards [hae', hfinP] with ω hω hfin hωC
        obtain ⟨hs, N, hN, hd, hSN, hb⟩ := hω
        have hω' : T ω = (C : Set (Fin 6 → ℤ)) := hωC
        rw [hω'] at hSN hb
        have h1 := Auxiliary2456.det_bound L g ha u p hp0 hJp next far ω C N gr (fun x => rfl) hs hω'
          (hd.trans hω') hb hSN hfin
        refine h1.trans ?_
        gcongr
        exact hDmaj ω _ fun k hk => ⟨N, hN, by linarith⟩
      have := Auxiliary2456.pointwise_of_factor L βy g a u (p / entryJ L / 2) C (Pm := Pm) (hTm _) D
        (fun A hA => hfac C A hA) hpt h0
      simp only [hE0, h0, ↓reduceIte]
      exact this
  · -- the moment bound
    have hEinv : ∀ (A : Set (Fin 6 → ℤ)) (w x : Fin 6 → ℤ),
        (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => E0 ((· + -q.2) '' q.1)) ((· + x) '' A, w + x) =
          (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => E0 ((· + -q.2) '' q.1)) (A, w) := by
      intro A w x
      simp only [Set.image_image]
      rw [show (fun y : Fin 6 → ℤ => y + x + -(w + x)) = (· + -w) from funext fun y => by abel]
    rw [lintegral_rootedLaw_of_invariant hβ _ hEinv]
    simp only [neg_zero, add_zero, Set.image_id']
    have hsup : Pm.map Auxiliary218.supC = percolationMeasure L β :=
      Auxiliary59.superposition_law L βy β hβy
    have hPB : ∀ B : Finset (Fin 6 → ℤ), percolationMeasure L β
        {ω | cluster ω 0 = (B : Set (Fin 6 → ℤ))} = Pm {ω | T ω = (B : Set (Fin 6 → ℤ))} := by
      intro B
      rw [← hsup, Measure.map_apply Auxiliary2456.measurable_supC (measurableSet_cluster_eq 0 _)]
      rfl
    have hA : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * E0 (cluster ω 0) ∂percolationMeasure L β ≤
        ∫⁻ ω, ((T ω).encard : ℝ≥0∞) * D ω ∂Pm := by
      rw [lintegral_comp_cluster_eq_tsum hβ (fun A => (A.encard : ℝ≥0∞) * E0 A)]
      calc ∑' B : Finset (Fin 6 → ℤ), percolationMeasure L β
              {ω | cluster ω 0 = (B : Set (Fin 6 → ℤ))} *
              (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * E0 (B : Set (Fin 6 → ℤ)))
          = ∑' B : Finset (Fin 6 → ℤ), ∫⁻ ω, {ω | T ω = (B : Set (Fin 6 → ℤ))}.indicator
              (fun ω => ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * D ω) ω ∂Pm := by
            refine tsum_congr fun B => ?_
            rw [hPB, lintegral_indicator (hTm _), lintegral_const_mul _ hDm, ← hE0mul]
            ring
        _ = ∫⁻ ω, ∑' B : Finset (Fin 6 → ℤ), {ω | T ω = (B : Set (Fin 6 → ℤ))}.indicator
              (fun ω => ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * D ω) ω ∂Pm :=
            (lintegral_tsum fun B => ((hDm.const_mul _).indicator (hTm _)).aemeasurable).symm
        _ ≤ _ := by
            refine lintegral_mono fun ω => ?_
            by_cases hfin : (T ω).Finite
            · obtain ⟨B0, hB0⟩ := hfin.exists_finset_coe
              rw [tsum_eq_single B0 fun B hB => Set.indicator_of_notMem (fun h => hB
                (Finset.coe_injective ((show T ω = (B : Set (Fin 6 → ℤ)) from h).symm.trans
                  hB0.symm))) _]
              rw [Set.indicator_of_mem (show T ω = (B0 : Set (Fin 6 → ℤ)) from hB0.symm), hB0]
            · rw [tsum_congr fun B => Set.indicator_of_notMem (fun h => hfin (by
                rw [show T ω = (B : Set (Fin 6 → ℤ)) from h]; exact B.finite_toSet)) _, tsum_zero]
              exact zero_le
    have hTae : AEMeasurable (fun ω => ((T ω).encard : ℝ≥0∞)) Pm := by
      have h1 : AEMeasurable (fun η : Bond → Bool => ((cluster η 0).encard : ℝ≥0∞))
          (Pm.map Auxiliary218.supC) := by
        rw [hsup]; exact aemeasurable_comp_cluster' hβ fun A => (A.encard : ℝ≥0∞)
      exact h1.comp_aemeasurable Auxiliary2456.measurable_supC.aemeasurable
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq Pm Real.HolderConjugate.two_two hTae
      hDm.aemeasurable
    simp only [Pi.mul_apply] at hH
    have hV : ∫⁻ ω, ((T ω).encard : ℝ≥0∞) ^ (2 : ℝ) ∂Pm = volumeSecondMoment L β := by
      simp_rw [ENNReal.rpow_two]
      unfold volumeSecondMoment
      have h1 : AEMeasurable (fun η : Bond → Bool => ((cluster η 0).encard : ℝ≥0∞) ^ 2)
          (Pm.map Auxiliary218.supC) := by
        rw [hsup]; exact aemeasurable_comp_cluster' hβ fun A => (A.encard : ℝ≥0∞) ^ 2
      rw [← hsup, lintegral_map' h1 Auxiliary2456.measurable_supC.aemeasurable]
    have hD2' : ∫⁻ ω, D ω ^ (2 : ℝ) ∂Pm ≤ ENNReal.ofReal (9 * Real.exp (-u) / a) * K := by
      simp_rw [ENNReal.rpow_two]
      refine hD2.trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [Real.exp_sub, Real.exp_neg]
      field_simp
    have hz : zetaReal L β = (volumeSecondMoment L β).toReal / (susceptibility L β).toReal := by
      unfold zetaReal
      rw [Real.toNNReal_coe, chiReal_coe]
    rw [hz, chiReal_coe]
    calc (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * E0 (cluster ω 0) ∂percolationMeasure L β) /
          susceptibility L β
        ≤ (∫⁻ ω, ((T ω).encard : ℝ≥0∞) * D ω ∂Pm) / susceptibility L β := by gcongr
      _ ≤ (volumeSecondMoment L β) ^ (1 / 2 : ℝ) * (∫⁻ ω, D ω ^ (2 : ℝ) ∂Pm) ^ (1 / 2 : ℝ) /
          susceptibility L β := by
          gcongr
          rw [← hV]
          exact hH
      _ ≤ _ := Auxiliary2456.final_arith _ _ _ _ (volumeSecondMoment_lt_top hβ).ne
          (one_le_susceptibility L β) (susceptibility_lt_top hβ).ne ha hD2'

end Z6
