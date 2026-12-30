module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec10
public import Z6.Proofs.MomentGeneratorAux
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux2
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux3
import Z6.Foundations.TwoPoint
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Model.Monotonicity
import Z6.Combinatorics.PivotalMonotone
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux2
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux3

/-!
# The root term of the labelled clock identity

Tests may grow linearly in the clock, `‖ψ N‖ ≤ B (N + 1)` (the clock generator test does), so the
root functional is weighted by `|K_0|² + |K_0|`.
-/

open Filter MeasureTheory
open scoped NNReal ENNReal Topology
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

/-! ### The window keeps the clock of a contained cluster -/

theorem window_update_false' (S : Finset Site) (ω : Bond → Bool) (e : Bond) :
    Auxiliary818.window S (Function.update ω e false) = Function.update (Auxiliary818.window S ω) e false := by
  classical
  funext f
  by_cases hf : f = e
  · subst f
    simp [Auxiliary818.window]
  · simp only [Auxiliary818.window, Function.update_of_ne hf]

/-- Restriction to a box that contains the entire cluster preserves the clock. -/
theorem pivotalDist_window_eq' (S : Finset Site) (ω : Bond → Bool) (b c : Site)
    (hS : cluster ω b ⊆ (S : Set Site)) :
    pivotalDist (Auxiliary818.window S ω) b c = pivotalDist ω b c := by
  classical
  have hK := Auxiliary818.cluster_window_eq S ω b hS
  have hcut (e : Bond) :
      cluster (Function.update (Auxiliary818.window S ω) e false) b =
        cluster (Function.update ω e false) b := by
    rw [← window_update_false']
    refine Auxiliary818.cluster_window_eq S _ b ((cluster_mono ?_ _).trans hS)
    intro f
    by_cases hf : f = e
    · simp [hf]
    · simp [Function.update_of_ne hf]
  have heq : pivotalBonds (Auxiliary818.window S ω) b c = pivotalBonds ω b c := by
    ext e
    simp only [pivotalBonds, Set.mem_ofPred_eq, hK, hcut]
    constructor
    · rintro ⟨ho, hc, hd⟩
      exact ⟨Bool.le_iff_imp.mp (Auxiliary818.window_le S ω e) ho, hc, hd⟩
    · rintro ⟨_, hc, hd⟩
      refine ⟨?_, hc, hd⟩
      cases ho : Auxiliary818.window S ω e
      · have he : Function.update (Auxiliary818.window S ω) e false = Auxiliary818.window S ω :=
          by simpa only [ho] using Function.update_eq_self e (Auxiliary818.window S ω)
        exact (hd (hcut e ▸ he.symm ▸ hK.symm ▸ hc)).elim
      · rfl
  rw [pivotalDist, pivotalDist, heq]

/-- A function of the window configuration is measurable. -/
theorem measurable_window_comp {β : Type*} [MeasurableSpace β] (D : Finset Site)
    (H : (Bond → Bool) → β) : Measurable fun ω => H (Auxiliary818.window D ω) := by
  classical
  let E := Auxiliary839.edges D
  let get := fun (ω : Bond → Bool) (e : E) => ω e
  let put := fun (η : E → Bool) (e : Bond) => if h : e ∈ E then η ⟨e, h⟩ else false
  have hid (ω : Bond → Bool) : Auxiliary818.window D ω = put (get ω) := by
    funext e
    by_cases h : ∀ a ∈ e.1, a ∈ D <;> simp [Auxiliary818.window, put, get, E, Auxiliary839.mem_edges, h]
  have hm : Measurable get := measurable_pi_iff.mpr fun e => measurable_pi_apply e.1
  simp only [hid]
  exact (measurable_of_finite (fun q : E → Bool => H (put q))).comp hm

/-! ### Root-anchored functionals -/

/-- The root-anchored functional `H(η, K_0)/|K_0|` of a configuration `η`. -/
noncomputable def rootFun (H : (Bond → Bool) → Finset Site → ℂ) (η : Bond → Bool) : ℂ :=
  finLift (H η) (cluster η 0) / (((cluster η 0).encard : ℝ≥0∞).toReal : ℂ)

theorem rootFun_coe (H : (Bond → Bool) → Finset Site → ℂ) {η : Bond → Bool} {F : Finset Site}
    (h : cluster η 0 = (F : Set Site)) : rootFun H η = H η F / (F.card : ℂ) := by
  simp only [rootFun, h, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Complex.ofReal_natCast]

/-- The pivotal distance inside a finite root cluster is at most its size. -/
theorem pivotalDist_le_card {η : Bond → Bool} {F : Finset Site} {b c : Site}
    (hF : cluster η 0 = (F : Set Site)) (hb : b ∈ F) :
    pivotalDist η b c ≤ F.card := by
  by_cases hc : c ∈ cluster η b
  · have he : cluster η b = (F : Set Site) :=
      (cluster_eq_of_mem (show b ∈ cluster η 0 by simpa [hF])).trans hF
    obtain ⟨p, hp⟩ := ((SimpleGraph.reachable_iff_reflTransGen
      (G := TreeWitnesses.openGraph η) b c).2 hc).exists_isPath
    have hed := Set.ncard_le_ncard_of_injOn (s := pivotalBonds η b c)
      (t := (p.edges.toFinset : Set (Sym2 Site))) Subtype.val
      (fun e he => List.mem_toFinset.mpr (Auxiliary21.mem_edges p he)) Subtype.val_injective.injOn
      p.edges.toFinset.finite_toSet
    have hsub : (p.support.toFinset : Set Site) ⊆ cluster η b := by
      intro z hz
      exact (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph η) b z).1
        ⟨p.takeUntil z (List.mem_toFinset.mp hz)⟩
    rw [he] at hsub
    have hlen := Set.ncard_le_ncard hsub F.finite_toSet
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, p.length_support,
      Set.ncard_coe_finset] at hlen
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
      p.length_edges] at hed
    exact hed.trans ((Nat.le_succ _).trans hlen)
  · have : pivotalBonds η b c = ∅ := by
      ext e
      simp only [pivotalBonds, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc h.2.1
    rw [pivotalDist, this, Set.ncard_empty]
    exact Nat.zero_le _

theorem norm_div_card_le {a : ℂ} {n : ℕ} {C : ℝ} (h : ‖a‖ ≤ C * (n ^ 2 + n) * n) :
    ‖a / n‖ ≤ C * (n ^ 2 + n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
    exact h

/-- The root weight `|K_0|² + |K_0|`. -/
noncomputable def rootWeight (η : Bond → Bool) : ℝ≥0∞ :=
  ((cluster η 0).encard : ℝ≥0∞) ^ 2 + ((cluster η 0).encard : ℝ≥0∞)

theorem measurable_rootWeight : Measurable rootWeight :=
  ((measurable_encard_cluster 0).pow_const 2).add (measurable_encard_cluster 0)

theorem rootWeight_coe {η : Bond → Bool} {F : Finset Site} (h : cluster η 0 = (F : Set Site)) :
    rootWeight η = ENNReal.ofReal ((F.card : ℝ) ^ 2 + F.card) := by
  rw [rootWeight, h, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]

theorem rootWeight_mono {η η' : Bond → Bool} (h : η ≤ η') : rootWeight η ≤ rootWeight η' := by
  have hK : ((cluster η 0).encard : ℝ≥0∞) ≤ (cluster η' 0).encard :=
    ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono h 0))
  unfold rootWeight
  gcongr

theorem enorm_rootFun_le (H : (Bond → Bool) → Finset Site → ℂ) {C : ℝ}
    (hH : ∀ (η : Bond → Bool) (F : Finset Site), cluster η 0 = (F : Set Site) →
      ‖H η F‖ ≤ C * (F.card ^ 2 + F.card) * F.card)
    (η : Bond → Bool) :
    ‖rootFun H η‖ₑ ≤ ENNReal.ofReal C * rootWeight η := by
  by_cases hfin : (cluster η 0).Finite
  · obtain ⟨F, hK⟩ : ∃ F : Finset Site, cluster η 0 = (F : Set Site) :=
      ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
    rw [rootFun_coe H hK, rootWeight_coe hK, ← ofReal_norm]
    by_cases hC : 0 ≤ C
    · rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (norm_div_card_le (hH η F hK))
    · have h1 := hH η F hK
      have h2 : C * ((F.card : ℝ) ^ 2 + F.card) * F.card ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC)
          (by positivity)) (by positivity)
      have h3 : H η F = 0 := norm_le_zero_iff.mp (h1.trans h2)
      simp [h3]
  · simp [rootFun, finLift, hfin]

/-- Two root functionals of configurations with the same root cluster `F`. -/
theorem norm_rootFun_sub_le (H₁ H₂ : (Bond → Bool) → Finset Site → ℂ) {η₁ η₂ : Bond → Bool}
    {F : Finset Site} (h₁ : cluster η₁ 0 = (F : Set Site)) (h₂ : cluster η₂ 0 = (F : Set Site))
    {C : ℝ} (h : ‖H₁ η₁ F - H₂ η₂ F‖ ≤ C * (F.card ^ 2 + F.card) * F.card) :
    ‖rootFun H₁ η₁ - rootFun H₂ η₂‖ ≤ C * (F.card ^ 2 + F.card) := by
  rw [rootFun_coe H₁ h₁, rootFun_coe H₂ h₂, ← sub_div]
  exact norm_div_card_le h

theorem norm_sum_sum_le (F : Finset Site) (a : Site → Site → ℂ) {C : ℝ}
    (h : ∀ b ∈ F, ∀ c ∈ F, ‖a b c‖ ≤ C) : ‖∑ b ∈ F, ∑ c ∈ F, a b c‖ ≤ C * F.card ^ 2 := by
  calc _ ≤ ∑ b ∈ F, ∑ c ∈ F, C := (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => h b hb c hc))
    _ = C * F.card ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- A test of linear growth at a pivotal distance inside the root cluster. -/
theorem norm_test_pivotal_le {ψ : ℕ → ℂ} {Bψ : ℝ} (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1))
    {η : Bond → Bool} {F : Finset Site} (hF : cluster η 0 = (F : Set Site)) {b : Site}
    (hb : b ∈ F) (c : Site) : ‖ψ (pivotalDist η b c)‖ ≤ Bψ * (F.card + 1) := by
  have hBψ : 0 ≤ Bψ := by simpa using (norm_nonneg _).trans (hψ 0)
  refine (hψ _).trans (mul_le_mul_of_nonneg_left ?_ hBψ)
  have := pivotalDist_le_card (c := c) hF hb
  have : (pivotalDist η b c : ℝ) ≤ F.card := by exact_mod_cast this
  linarith

/-- The pair functional of the free-box window. -/
noncomputable def boxPair (L : ℕ) (β : ℝ≥0) (D : Finset Site) (f : Site → ℂ) (ψ : ℕ → ℂ) :
    (Bond → Bool) → Finset Site → ℂ := fun η F =>
  ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist η b c) * boxContact L β D F f b c

/-- The lattice pair functional. -/
noncomputable def latPair (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) :
    (Bond → Bool) → Finset Site → ℂ := fun η F =>
  ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist η b c) * latContact L β F f b c

/-- The root term of the free-box window `D`. -/
noncomputable def boxRoot (L : ℕ) (β : ℝ≥0) (D : Finset Site) (f : Site → ℂ) (ψ : ℕ → ℂ) :
    ℂ :=
  ∫ ω, rootFun (boxPair L β D f ψ) (Auxiliary818.window D ω) ∂percolationMeasure L β

/-- The lattice root term. -/
noncomputable def latRoot (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
  ∫ ω, rootFun (latPair L β f ψ) ω ∂percolationMeasure L β

/-- The lattice root term at the phase is the phased clock bracket. -/
theorem latRoot_phase (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (ψ : ℕ → ℂ) :
    latRoot L β (fun d => UnitAddTorus.mFourier d θ) ψ = labelledPhasedClockH L β θ ψ := by
  rfl

section bounds

variable {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
  {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) {ψ : ℕ → ℂ} {Bψ : ℝ} (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1))
include hβ₂ hβ hf hψ

theorem norm_boxPair_le (D : Finset Site) (η : Bond → Bool) (F : Finset Site)
    (hF : cluster η 0 = (F : Set Site)) :
    ‖boxPair L β D f ψ η F‖ ≤
      (Bψ * (labelBound L β₂).toReal) * (F.card ^ 2 + F.card) * F.card := by
  have h := norm_sum_sum_le F (fun b c => ψ (pivotalDist η b c) * boxContact L β D F f b c)
    (C := Bψ * (F.card + 1) * (labelBound L β₂).toReal) fun b hb c _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_test_pivotal_le hψ hF hb c) (norm_boxContact_le hβ₂ hβ D F hf b c)
        (norm_nonneg _) ((norm_nonneg _).trans (norm_test_pivotal_le hψ hF hb c))
  refine h.trans (le_of_eq ?_)
  ring

theorem norm_latPair_le (η : Bond → Bool) (F : Finset Site) (hF : cluster η 0 = (F : Set Site)) :
    ‖latPair L β f ψ η F‖ ≤
      (Bψ * (labelBound L β₂).toReal) * (F.card ^ 2 + F.card) * F.card := by
  have h := norm_sum_sum_le F (fun b c => ψ (pivotalDist η b c) * latContact L β F f b c)
    (C := Bψ * (F.card + 1) * (labelBound L β₂).toReal) fun b hb c _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_test_pivotal_le hψ hF hb c) (norm_latContact_le hβ₂ hβ F hf b c)
        (norm_nonneg _) ((norm_nonneg _).trans (norm_test_pivotal_le hψ hF hb c))
  refine h.trans (le_of_eq ?_)
  ring

theorem enorm_boxIntegrand_le (D : Finset Site) (ω : Bond → Bool) :
    ‖rootFun (boxPair L β D f ψ) (Auxiliary818.window D ω)‖ₑ ≤
      ENNReal.ofReal (Bψ * (labelBound L β₂).toReal) * rootWeight ω :=
  (enorm_rootFun_le _ (norm_boxPair_le hβ₂ hβ hf hψ D) _).trans
    (mul_le_mul_right (rootWeight_mono (Auxiliary818.window_le D ω)) _)

theorem enorm_latIntegrand_le (ω : Bond → Bool) :
    ‖rootFun (latPair L β f ψ) ω‖ₑ ≤
      ENNReal.ofReal (Bψ * (labelBound L β₂).toReal) * rootWeight ω :=
  enorm_rootFun_le _ (norm_latPair_le hβ₂ hβ hf hψ) ω

omit hβ₂ hβ hf in
/-- **Agreement off the exit event.** If the root cluster is a finite `F` inside the window,
the two root functionals differ by at most the contact error times `|F|² + |F|`. -/
theorem norm_root_sub_le (D F : Finset Site) (ω : Bond → Bool)
    (hK : cluster ω 0 = (F : Set Site)) (hFD : F ⊆ D) {ε : ℝ}
    (hc : ∀ b ∈ F, ∀ c ∈ F, ‖boxContact L β D F f b c - latContact L β F f b c‖ ≤ ε) :
    ‖rootFun (boxPair L β D f ψ) (Auxiliary818.window D ω) - rootFun (latPair L β f ψ) ω‖ ≤
      Bψ * ε * (F.card ^ 2 + F.card) := by
  have hsub : cluster ω 0 ⊆ (D : Set Site) := hK ▸ (by exact_mod_cast hFD)
  have hW : cluster (Auxiliary818.window D ω) 0 = (F : Set Site) := by
    rw [Auxiliary818.cluster_window_eq D ω 0 hsub, hK]
  refine norm_rootFun_sub_le _ _ hW hK ?_
  simp only [boxPair, latPair, ← Finset.sum_sub_distrib]
  have h := norm_sum_sum_le F (fun b c => ψ (pivotalDist ω b c) *
    (boxContact L β D F f b c - latContact L β F f b c))
    (C := Bψ * (F.card + 1) * ε) fun b hb c hc' => by
      rw [norm_mul]
      exact mul_le_mul (norm_test_pivotal_le hψ hK hb c) (hc b hb c hc') (norm_nonneg _)
        ((norm_nonneg _).trans (norm_test_pivotal_le hψ hK hb c))
  calc _ = ‖∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        (boxContact L β D F f b c - latContact L β F f b c)‖ := by
        congr 1
        refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => ?_
        have hb' : cluster ω b ⊆ (D : Set Site) := by
          rw [cluster_eq_of_mem (hK ▸ (by exact_mod_cast hb : b ∈ (F : Set Site)))]
          exact hsub
        rw [pivotalDist_window_eq' D ω b c hb', ← mul_sub]
    _ ≤ _ := h
    _ = _ := by ring

end bounds

theorem tendsto_boxSites : Tendsto Auxiliary818.boxSites atTop atTop :=
  tendsto_atTop.mpr fun D => by
    filter_upwards [Auxiliary818.eventually_subset_boxSites D.finite_toSet] with n hn
    exact_mod_cast hn

theorem mul_div_two_mul_succ_le {X ε : ℝ} (hX : 0 ≤ X) (hε : 0 < ε) :
    X * (ε / (2 * (X + 1))) ≤ ε / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The bound `𝔼|K_0|² + χ` of the root weight at `β₂`. -/
noncomputable def rootWeightBound (L : ℕ) (β₂ : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β₂ + susceptibility L β₂

theorem rootWeightBound_ne_top {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) :
    rootWeightBound L β₂ ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨(lintegral_encard_pow_lt_top hβ₂ 2).ne, (susceptibility_lt_top hβ₂).ne⟩

theorem lintegral_rootWeight_le (L : ℕ) {β β₂ : ℝ≥0} (hβ : β ≤ β₂) :
    ∫⁻ ω, rootWeight ω ∂percolationMeasure L β ≤ rootWeightBound L β₂ := by
  rw [show (fun ω => rootWeight ω) = fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2 +
    ((cluster ω 0).encard : ℝ≥0∞) from rfl,
    lintegral_add_left ((measurable_encard_cluster 0).pow_const 2)]
  exact add_le_add (lintegral_cluster_mono L hβ (Bridge.measurable_coe_encard.pow_const 2)
      fun K K' hK => pow_le_pow_left₀ zero_le (ENat.toENNReal_le.2 (Set.encard_le_encard hK)) 2)
    (susceptibility_mono L hβ)

section limits

variable {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
  {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) {ψ : ℕ → ℂ} {Bψ : ℝ} (hψ : ∀ N, ‖ψ N‖ ≤ Bψ * (N + 1))
include hβ₂ hf hψ

omit hf hψ in
theorem lintegral_bound_lt_top {β : ℝ≥0} (hβ : β ≤ β₂) (C : ℝ) :
    ∫⁻ ω, ENNReal.ofReal C * rootWeight ω ∂percolationMeasure L β < ⊤ := by
  rw [lintegral_const_mul _ measurable_rootWeight]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt
    (lintegral_rootWeight_le L hβ) (rootWeightBound_ne_top hβ₂).lt_top)

theorem integrable_boxIntegrand {β : ℝ≥0} (hβ : β ≤ β₂) (D : Finset Site) :
    Integrable (fun ω => rootFun (boxPair L β D f ψ) (Auxiliary818.window D ω))
      (percolationMeasure L β) := by
  refine ⟨(measurable_window_comp D _).aestronglyMeasurable, ?_⟩
  show ∫⁻ ω, ‖rootFun (boxPair L β D f ψ) (Auxiliary818.window D ω)‖ₑ ∂percolationMeasure L β < ⊤
  exact lt_of_le_of_lt (lintegral_mono fun ω => enorm_boxIntegrand_le hβ₂ hβ hf hψ D ω)
    (lintegral_bound_lt_top hβ₂ hβ _)

/-- Pointwise convergence of the window root functional for a finite root cluster. -/
theorem tendsto_boxIntegrand {β : ℝ≥0} (hβ : β ≤ β₂) (ω : Bond → Bool)
    (hfin : (cluster ω 0).Finite) :
    Tendsto (fun D : Finset Site => rootFun (boxPair L β D f ψ) (Auxiliary818.window D ω)) atTop
      (𝓝 (rootFun (latPair L β f ψ) ω)) := by
  obtain ⟨F, hK⟩ : ∃ F : Finset Site, cluster ω 0 = (F : Set Site) :=
    ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
  have hBψ : 0 ≤ Bψ := by simpa using (norm_nonneg _).trans (hψ 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set X : ℝ := Bψ * ((F.card : ℝ) ^ 2 + F.card)
  have hX : 0 ≤ X := by positivity
  have hδ : 0 < ε / (2 * (X + 1)) := by positivity
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp
    ((contact_tendsto_ball hβ₂ hf F hδ).and (eventually_ge_atTop F))
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨hc, hFD⟩ := hD₀ D hD
  rw [dist_eq_norm]
  have h := norm_root_sub_le hψ D F ω hK hFD
    (fun b hb c hc' => hc F le_rfl b hb c hc' β hβ)
  have h2 := mul_div_two_mul_succ_le hX hε
  calc _ ≤ _ := h
    _ = X * (ε / (2 * (X + 1))) := by ring
    _ < ε := by linarith

theorem aestronglyMeasurable_latIntegrand {β : ℝ≥0} (hβ : β ≤ β₂) :
    AEStronglyMeasurable (fun ω => rootFun (latPair L β f ψ) ω) (percolationMeasure L β) := by
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n ω => rootFun (boxPair L β (Auxiliary818.boxSites n) f ψ)
      (Auxiliary818.window (Auxiliary818.boxSites n) ω))
    (fun n => (measurable_window_comp _ _).aestronglyMeasurable) ?_
  filter_upwards [ae_encard_cluster_ne_top hβc] with ω hω
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h
    exact hω (by rw [h]; rfl)
  exact (tendsto_boxIntegrand hβ₂ hf hψ hβ ω hfin).comp tendsto_boxSites

theorem integrable_latIntegrand {β : ℝ≥0} (hβ : β ≤ β₂) :
    Integrable (fun ω => rootFun (latPair L β f ψ) ω) (percolationMeasure L β) := by
  refine ⟨aestronglyMeasurable_latIntegrand hβ₂ hf hψ hβ, ?_⟩
  show ∫⁻ ω, ‖rootFun (latPair L β f ψ) ω‖ₑ ∂percolationMeasure L β < ⊤
  exact lt_of_le_of_lt (lintegral_mono fun ω => enorm_latIntegrand_le hβ₂ hβ hf hψ ω)
    (lintegral_bound_lt_top hβ₂ hβ _)

omit hf in
theorem norm_root_le {β : ℝ≥0} (hβ : β ≤ β₂) (G : (Bond → Bool) → ℂ)
    (hG : ∀ ω, ‖G ω‖ₑ ≤ ENNReal.ofReal (Bψ * (labelBound L β₂).toReal) * rootWeight ω) :
    ‖∫ ω, G ω ∂percolationMeasure L β‖ ≤
      Bψ * (labelBound L β₂).toReal * (rootWeightBound L β₂).toReal := by
  have hBψ : 0 ≤ Bψ := by simpa using (norm_nonneg _).trans (hψ 0)
  have hC : 0 ≤ Bψ * (labelBound L β₂).toReal := mul_nonneg hBψ ENNReal.toReal_nonneg
  have h := norm_le_toReal_of_enorm_le (z := ∫ ω, G ω ∂percolationMeasure L β)
    (B := ENNReal.ofReal (Bψ * (labelBound L β₂).toReal) * rootWeightBound L β₂)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rootWeightBound_ne_top hβ₂))
    ((eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hG).trans (by
      rw [lintegral_const_mul _ measurable_rootWeight]
      exact mul_le_mul_right (lintegral_rootWeight_le L hβ) _)))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h

/-- **The root term converges**, uniformly on `[0, β₂]`, along finite windows. -/
theorem root_tendsto {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ‖boxRoot L β D f ψ - latRoot L β f ψ‖ ≤ ε := by
  set C := Bψ * (labelBound L β₂).toReal with hCdef
  have hBψ : 0 ≤ Bψ := by simpa using (norm_nonneg _).trans (hψ 0)
  have hC : 0 ≤ C := mul_nonneg hBψ ENNReal.toReal_nonneg
  set W := (rootWeightBound L β₂).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hδ : 0 < ε / (2 * (Bψ * W + 1)) := by positivity
  have hη : 0 < ε / (2 * (4 * C + 1)) := by positivity
  obtain ⟨R₁, hR₁⟩ := uniform_exit hβ₂ 1 (ε := ENNReal.ofReal (ε / (2 * (4 * C + 1))))
    (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨R₂, hR₂⟩ := uniform_exit hβ₂ 2 (ε := ENNReal.ofReal (ε / (2 * (4 * C + 1))))
    (ENNReal.ofReal_pos.mpr hη)
  set R := max R₁ R₂
  filter_upwards [contact_tendsto_ball hβ₂ hf (supBall 0 R) hδ,
    eventually_ge_atTop (supBall 0 R)] with D hc hD β hβ
  rw [boxRoot, latRoot, ← integral_sub (integrable_boxIntegrand hβ₂ hf hψ hβ D)
    (integrable_latIntegrand hβ₂ hf hψ hβ)]
  refine (norm_le_toReal_of_enorm_le ENNReal.ofReal_ne_top ?_).trans
    (ENNReal.toReal_ofReal hε.le).le
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hpt (ω : Bond → Bool) :
      ‖rootFun (boxPair L β D f ψ) (Auxiliary818.window D ω) - rootFun (latPair L β f ψ) ω‖ₑ ≤
        ENNReal.ofReal (Bψ * (ε / (2 * (Bψ * W + 1)))) * rootWeight ω +
          (exitSet 0 R).indicator (fun ω => ENNReal.ofReal (2 * C) * rootWeight ω) ω := by
    by_cases hex : ω ∈ exitSet 0 R
    · rw [Set.indicator_of_mem hex]
      refine le_add_left ?_
      calc _ ≤ _ := eNorm_sub_le
        _ ≤ ENNReal.ofReal C * rootWeight ω + ENNReal.ofReal C * rootWeight ω :=
          add_le_add (enorm_boxIntegrand_le hβ₂ hβ hf hψ D ω)
            (enorm_latIntegrand_le hβ₂ hβ hf hψ ω)
        _ = ENNReal.ofReal (2 * C) * rootWeight ω := by
          rw [two_mul, ENNReal.ofReal_add hC hC, add_mul]
    · rw [Set.indicator_of_notMem hex, add_zero]
      have hsub : cluster ω 0 ⊆ (supBall 0 R : Set Site) := cluster_subset_supBall hex
      have hfin : (cluster ω 0).Finite := (supBall 0 R).finite_toSet.subset hsub
      obtain ⟨F, hK⟩ : ∃ F : Finset Site, cluster ω 0 = (F : Set Site) :=
        ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
      have hFB : F ⊆ supBall 0 R := by
        rw [← Finset.coe_subset, ← hK]
        exact hsub
      have h := norm_root_sub_le hψ D F ω hK (hFB.trans hD)
        (fun b hb c hc' => hc F hFB b (hFB hb) c (hFB hc') β hβ)
      rw [← ofReal_norm, rootWeight_coe hK, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_rootWeight.const_mul _),
    lintegral_const_mul _ measurable_rootWeight,
    lintegral_indicator (measurableSet_exitSet 0 R),
    lintegral_const_mul _ measurable_rootWeight]
  have h1 : ∫⁻ ω, rootWeight ω ∂percolationMeasure L β ≤ ENNReal.ofReal W := by
    rw [hW, ENNReal.ofReal_toReal (rootWeightBound_ne_top hβ₂)]
    exact lintegral_rootWeight_le L hβ
  have h2 : ∫⁻ ω in exitSet 0 R, rootWeight ω ∂percolationMeasure L β ≤
      ENNReal.ofReal (2 * (ε / (2 * (4 * C + 1)))) := by
    rw [show (fun ω => rootWeight ω) = fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2 +
      ((cluster ω 0).encard : ℝ≥0∞) from rfl,
      lintegral_add_left ((measurable_encard_cluster 0).pow_const 2), two_mul,
      ENNReal.ofReal_add hη.le hη.le]
    refine add_le_add (hR₂ R (le_max_right _ _) β hβ 0) ?_
    simpa only [pow_one] using hR₁ R (le_max_left _ _) β hβ 0
  calc _ ≤ ENNReal.ofReal (Bψ * (ε / (2 * (Bψ * W + 1)))) * ENNReal.ofReal W +
        ENNReal.ofReal (2 * C) * ENNReal.ofReal (2 * (ε / (2 * (4 * C + 1)))) :=
        add_le_add (by gcongr) (by gcongr)
    _ = ENNReal.ofReal (Bψ * W * (ε / (2 * (Bψ * W + 1))) +
          4 * C * (ε / (2 * (4 * C + 1)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        have h3 := mul_div_two_mul_succ_le (mul_nonneg hBψ hW0) hε
        have h4 := mul_div_two_mul_succ_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC) hε
        linarith

end limits

end Auxiliary2343
end Z6
