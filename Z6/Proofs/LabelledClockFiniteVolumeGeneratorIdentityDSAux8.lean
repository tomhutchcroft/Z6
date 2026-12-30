module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux7
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux6

/-!
# The deficit derivative split along the first root

At fixed seed `V`, the phase-weighted deficit `∑_(x',y') f(y'-x') D^V(x,x',y,y')` is the average
over the root cluster `K_x^V` of `G(K) = ∑_(x' ∈ K, y') f(y'-x') [τ^V(y,y') - τ^(V ∪ K)(y,y')]`
(conditioning on `K_x^V`). Differentiating this identity at every intensity, the opening sum on
`K_x^V` appends a cluster `C`, and `G(K ∪ C) - G(K)` splits into the attachment part (the `C`-sum
with domain difference `V → V ∪ K`), the appended-cluster part (the `C`-sum with `V ∪ K → V ∪ K ∪
C`) and the seed part (the `K`-sum with `V ∪ K → V ∪ K ∪ C`).
-/

open MeasureTheory
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open Z6.TreeWitnesses (Site)
open PercLib.Probability.FiniteProfile

theorem p3_PR_eq (L : ℕ) (box : Finset Site) (s : ℝ) (S : Set (Bond → Bool)) :
    open Classical in
    (PR L box s S : ℂ) = Ex L box s (fun ω => if ω ∈ S then 1 else 0) := by
  classical
  unfold PR Ex
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Complex.ofReal_mul]
  congr 1
  by_cases h : ext box η ∈ S <;> simp [h]

theorem p3_closeAt_closeAt {W W' : Finset Site} (h : W ⊆ W') (ω : Bond → Bool) :
    closeAt W' (closeAt W ω) = closeAt W' ω := by
  funext e
  unfold closeAt
  by_cases h1 : ∃ a ∈ W', a ∈ e.1
  · simp [h1]
  · have h2 : ¬ ∃ a ∈ W, a ∈ e.1 := fun ⟨a, ha, hae⟩ => h1 ⟨a, h ha, hae⟩
    simp [h1, h2]

theorem p3_clusterOff_closeAt {W W' : Finset Site} (h : W ⊆ W') (ω : Bond → Bool) (u : Site) :
    clusterOff W' (closeAt W ω) u = clusterOff W' ω u := by
  ext y
  simp only [clusterOff, Set.mem_ofPred_eq, p3_closeAt_closeAt h]

theorem p3_cl_closeAt (box : Finset Site) {W W' : Finset Site} (h : W ⊆ W')
    (ω : Bond → Bool) (u : Site) :
    p3_cl box W' (closeAt W ω) u = p3_cl box W' ω u := by
  ext y
  rw [p3_mem_cl, p3_mem_cl, p3_clusterOff_closeAt h]

theorem p3_cl_union (box : Finset Site) {V A : Finset Site} {ω : Bond → Bool} {x y : Site}
    (hA : clusterOff V ω x = (A : Set Site)) (hyA : y ∉ A) :
    p3_cl box (V ∪ A) ω y = p3_cl box V ω y := by
  ext z
  rw [p3_mem_cl, p3_mem_cl, p3_clusterOff_union hA hyA]

theorem p3_cl_union_mem (box : Finset Site) {V A : Finset Site} {ω : Bond → Bool} {y : Site}
    (hyA : y ∈ A) : p3_cl box (V ∪ A) ω y = ∅ := by
  ext z
  rw [p3_mem_cl, p3_clusterOff_union_of_mem hyA]
  simp

theorem p3_cl_of_mem (box : Finset Site) {V : Finset Site} {ω : Bond → Bool} {y : Site}
    (hyV : y ∈ V) : p3_cl box V ω y = ∅ := by
  ext z
  rw [p3_mem_cl, p3_clusterOff_of_mem hyV]
  simp

theorem p3_mem_cl_comm {box V : Finset Site} {ω : Bond → Bool} {x y : Site} (hx : x ∈ box)
    (hy : y ∈ box) : y ∈ p3_cl box V ω x ↔ x ∈ p3_cl box V ω y := by
  rw [p3_mem_cl, p3_mem_cl]
  by_cases hxV : x ∈ V
  · simp only [clusterOff, hxV, not_true_eq_false, false_and, and_false, Set.mem_ofPred_eq,
      false_iff, not_and]
    exact fun _ hyV' h => p3_not_mem_of_cluster hyV' h hxV
  by_cases hyV : y ∈ V
  · simp only [clusterOff, hyV, not_true_eq_false, false_and, and_false, Set.mem_ofPred_eq,
      iff_false, not_and]
    exact fun _ hxV' h => p3_not_mem_of_cluster hxV' h hyV
  rw [p3_clusterOff_of_not_mem hxV, p3_clusterOff_of_not_mem hyV, mem_cluster_comm]
  tauto

theorem p3_cl_eq_of_mem {box V : Finset Site} {ω : Bond → Bool} {x y : Site}
    (h : y ∈ p3_cl box V ω x) : p3_cl box V ω y = p3_cl box V ω x := by
  have h' := (p3_mem_cl.1 h).2
  have hxV : x ∉ V := h'.1
  have hyV : y ∉ V := p3_not_mem_of_cluster hxV h'.2
  ext z
  rw [p3_mem_cl, p3_mem_cl, p3_clusterOff_of_not_mem hxV, p3_clusterOff_of_not_mem hyV,
    cluster_eq_of_mem h'.2]

open Classical in
/-- Conditioning on `K_x^V` for observables that see only the configuration off `V ∪ A` on
`K_x^V = A`. -/
theorem p3_condI (L : ℕ) (box : Finset Site) (s : ℝ) (V : Finset Site) {x : Site}
    (hx : x ∈ box) (H : Finset Site → (Bond → Bool) → ℂ)
    (hinv : ∀ A ω, H A (closeAt (V ∪ A) ω) = H A ω) :
    Ex L box s (fun ω => H (p3_cl box V ω x) ω) =
      ∑ A ∈ box.powerset,
        Ex L box s (fun ω => if clusterOff V ω x = (A : Set Site) then (1 : ℂ) else 0) *
          Ex L box s (fun ω => H A ω) := by
  rw [p3_condE L box s V hx H H fun η A _ => (hinv A _).symm]
  simp only [hinv]

theorem p3_Ex_const (L : ℕ) (box : Finset Site) (s : ℝ) (c : ℂ) :
    Ex L box s (fun _ => c) = c := by
  unfold Ex
  rw [← Finset.sum_mul, ← Complex.ofReal_sum,
    show (∑ i, weight (prof L box s) i) = 1 by convert sum_weight (prof L box s),
    Complex.ofReal_one, one_mul]

/-- The `S`-sum of phase-weighted two-point differences `τ^(W₁)(y,y') - τ^(W₂)(y,y')`. -/
def p3_T (box : Finset Site) (P : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (y : Site)
    (S W₁ W₂ : Finset Site) : ℂ :=
  ∑ w ∈ S, ∑ y' ∈ box, f (y' - w) * ((tauF P W₁ y y' - tauF P W₂ y y' : ℝ) : ℂ)

theorem p3_T_union (box : Finset Site) (P : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (y : Site) {A C : Finset Site} (h : Disjoint A C) (W₁ W₂ : Finset Site) :
    p3_T box P f y (A ∪ C) W₁ W₂ = p3_T box P f y A W₁ W₂ + p3_T box P f y C W₁ W₂ := by
  unfold p3_T
  rw [Finset.sum_union h]

theorem p3_T_trans (box : Finset Site) (P : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (y : Site) (S W₁ W₂ W₃ : Finset Site) :
    p3_T box P f y S W₁ W₃ = p3_T box P f y S W₁ W₂ + p3_T box P f y S W₂ W₃ := by
  unfold p3_T
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y' _ => ?_
  push_cast
  ring

/-- `G(K) = ∑_(x' ∈ K, y') f(y'-x') [τ^V(y,y') - τ^(V ∪ K)(y,y')]`. -/
def p3_G (box : Finset Site) (P : Set (Bond → Bool) → ℝ) (V : Finset Site)
    (f : Site → ℂ) (y : Site) (A : Finset Site) : ℂ :=
  p3_T box P f y A V (V ∪ A)

/-- The split of `G(K ∪ C) - G(K)`: attachment, appended-cluster and seed parts. -/
theorem p3_G_union (box : Finset Site) (P : Set (Bond → Bool) → ℝ) (V : Finset Site)
    (f : Site → ℂ) (y : Site) {A C : Finset Site} (h : Disjoint A C) :
    p3_G box P V f y (A ∪ C) - p3_G box P V f y A =
      p3_T box P f y C V (V ∪ A) + p3_T box P f y C (V ∪ A) (V ∪ A ∪ C) +
        p3_T box P f y A (V ∪ A) (V ∪ A ∪ C) := by
  unfold p3_G
  rw [p3_T_union box P f y h, ← Finset.union_assoc,
    p3_T_trans box P f y A V (V ∪ A) (V ∪ A ∪ C),
    p3_T_trans box P f y C V (V ∪ A) (V ∪ A ∪ C)]
  ring

open Classical in
/-- The two-point function off `W` as a box average. -/
theorem p3_tau_eq (L : ℕ) (box : Finset Site) (s : ℝ) (W : Finset Site) (y y' : Site) :
    (tauF (PR L box s) W y y' : ℂ) =
      Ex L box s (fun ω => if y' ∈ clusterOff W ω y then 1 else 0) := by
  rw [tauF, p3_PR_eq]
  rfl

open Classical in
/-- Conditioning identity: the phase-weighted deficit is the average of `G(K_x^V)`. -/
theorem p3_I1 (L : ℕ) (box : Finset Site) (s : ℝ) (V : Finset Site) (f : Site → ℂ)
    {x : Site} (hx : x ∈ box) (y : Site) :
    ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (DF (PR L box s) V x x' y y' : ℂ) =
      Ex L box s (fun ω => p3_G box (PR L box s) V f y (p3_cl box V ω x)) := by
  set pK : Finset Site → ℂ := fun A =>
    Ex L box s (fun ω => if clusterOff V ω x = (A : Set Site) then (1 : ℂ) else 0) with hpK
  have hR := p3_condI L box s V hx (fun A _ => p3_G box (PR L box s) V f y A)
    fun _ _ => rfl
  simp only [p3_Ex_const] at hR
  rw [hR]
  -- the two-point function of the first root
  have hτ : ∀ x', (tauF (PR L box s) V x x' : ℂ) =
      ∑ A ∈ box.powerset, pK A * if x' ∈ A then 1 else 0 := by
    intro x'
    rw [p3_tau_eq]
    have := p3_condI L box s V hx (fun A _ => if x' ∈ A then (1 : ℂ) else 0) fun _ _ => rfl
    simp only [p3_Ex_const] at this
    rw [← this]
    unfold Ex
    refine Finset.sum_congr rfl fun η _ => ?_
    congr 1
    dsimp only
    rw [← p3_coe_cl η hx]
    by_cases h : x' ∈ p3_cl box V (ext box η) x <;> simp [h]
  -- the disjoint-connection probability
  have hD : ∀ x' y', (PR L box s (disjEv V x x' y y') : ℂ) =
      ∑ A ∈ box.powerset, pK A *
        ((if x' ∈ A then 1 else 0) * (tauF (PR L box s) (V ∪ A) y y' : ℂ)) := by
    intro x' y'
    have := p3_condI L box s V hx (fun A ω => (if x' ∈ A then (1 : ℂ) else 0) *
      if y' ∈ clusterOff (V ∪ A) ω y then 1 else 0) fun A ω => by
        simp only [p3_clusterOff_closeAt (subset_refl _)]
    have e2 : ∀ A : Finset Site, Ex L box s (fun ω => (if x' ∈ A then (1 : ℂ) else 0) *
        if y' ∈ clusterOff (V ∪ A) ω y then 1 else 0) =
        (if x' ∈ A then 1 else 0) * (tauF (PR L box s) (V ∪ A) y y' : ℂ) := by
      intro A
      rw [p3_tau_eq]
      unfold Ex
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ => by ring
    simp only [e2] at this
    rw [← this, p3_PR_eq]
    unfold Ex
    refine Finset.sum_congr rfl fun η _ => ?_
    congr 1
    dsimp only
    set A := p3_cl box V (ext box η) x
    have hA : clusterOff V (ext box η) x = (A : Set Site) := (p3_coe_cl η hx).symm
    by_cases hyA : y ∈ A
    · have h1 : ¬ ext box η ∈ disjEv V x x' y y' := fun h => h.2.2 (by
        rw [hA]; exact hyA)
      rw [p3_clusterOff_union_of_mem hyA]
      simp [h1]
    · rw [p3_clusterOff_union hA hyA]
      have h1 : ext box η ∈ disjEv V x x' y y' ↔ x' ∈ A ∧ y' ∈ clusterOff V (ext box η) y := by
        simp only [disjEv, Set.mem_ofPred_eq, hA, Finset.mem_coe]
        tauto
      by_cases h2 : x' ∈ A <;> by_cases h3 : y' ∈ clusterOff V (ext box η) y <;>
        simp [h1, h2, h3]
  -- assemble
  have hsub : ∀ A ∈ box.powerset, ∀ h : Site → ℂ,
      ∑ x' ∈ box, (if x' ∈ A then (1 : ℂ) else 0) * h x' = ∑ x' ∈ A, h x' := by
    intro A hA h
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.mem_powerset.1 hA)]
  calc _ = ∑ x' ∈ box, ∑ y' ∈ box, ∑ A ∈ box.powerset, pK A *
        ((if x' ∈ A then (1 : ℂ) else 0) * (f (y' - x') *
          ((tauF (PR L box s) V y y' : ℂ) - (tauF (PR L box s) (V ∪ A) y y' : ℂ)))) := by
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [DF]
        push_cast
        rw [hτ, hD, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        ring
    _ = ∑ A ∈ box.powerset, pK A * p3_G box (PR L box s) V f y A := by
        rw [Finset.sum_congr rfl fun x' _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [p3_G, p3_T, ← hsub A hA (fun x' => ∑ y' ∈ box, f (y' - x') *
          ((tauF (PR L box s) V y y' - tauF (PR L box s) (V ∪ A) y y' : ℝ) : ℂ)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        push_cast
        ring

theorem p3_mem_cl_self {box V : Finset Site} (ω : Bond → Bool) {z : Site} (hz : z ∈ box)
    (hzV : z ∉ V) : z ∈ p3_cl box V ω z := by
  rw [p3_mem_cl, p3_clusterOff_of_not_mem hzV]
  exact ⟨hz, mem_cluster_self _ z⟩

theorem p3_disjoint_cl {box V : Finset Site} (ω : Bond → Bool) {x z : Site} (hz : z ∈ box)
    (hzV : z ∉ V) (hzx : z ∉ p3_cl box V ω x) :
    Disjoint (p3_cl box V ω x) (p3_cl box V ω z) := by
  refine Finset.disjoint_left.2 fun w hw hw' => hzx ?_
  rw [← p3_cl_eq_of_mem hw, p3_cl_eq_of_mem hw']
  exact p3_mem_cl_self ω hz hzV

theorem p3_hasDerivAt_G (L : ℕ) (box : Finset Site) (t : ℝ) (V : Finset Site) (f : Site → ℂ)
    (y : Site) (A : Finset Site) :
    HasDerivAt (fun s => p3_G box (PR L box s) V f y A) (p3_G box (PR' L box t) V f y A) t := by
  unfold p3_G p3_T
  refine HasDerivAt.fun_sum fun w _ => HasDerivAt.fun_sum fun y' _ => ?_
  refine HasDerivAt.const_mul _ ?_
  exact ((hasDerivAt_PR L box t _).sub (hasDerivAt_PR L box t _)).ofReal_comp

/-- The derivative of the phase-weighted deficit, split along the first root: the opening sum on
`K_x^V` (attachment, appended-cluster and seed parts) plus the average of `G'(K_x^V)`. -/
theorem p3_D1 (L : ℕ) (box : Finset Site) (t : ℝ) (V : Finset Site) (f : Site → ℂ)
    {x : Site} (hx : x ∈ box) (hxV : x ∉ V) (y : Site) :
    ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (DF' (PR L box t) (PR' L box t) V x x' y y' : ℂ) =
      ∑ η, (weight (prof L box t) η : ℂ) *
        ((∑ z ∈ (box \ V) \ p3_cl box V (ext box η) x,
            (attachWeight L (p3_cl box V (ext box η) x) z : ℂ) *
              (p3_T box (PR L box t) f y (p3_cl box V (ext box η) z) V
                  (V ∪ p3_cl box V (ext box η) x) +
                p3_T box (PR L box t) f y (p3_cl box V (ext box η) z)
                  (V ∪ p3_cl box V (ext box η) x)
                  (V ∪ p3_cl box V (ext box η) x ∪ p3_cl box V (ext box η) z) +
                p3_T box (PR L box t) f y (p3_cl box V (ext box η) x)
                  (V ∪ p3_cl box V (ext box η) x)
                  (V ∪ p3_cl box V (ext box η) x ∪ p3_cl box V (ext box η) z))) +
          p3_G box (PR' L box t) V f y (p3_cl box V (ext box η) x)) := by
  have h1 : HasDerivAt (fun s => ∑ x' ∈ box, ∑ y' ∈ box,
      f (y' - x') * (DF (PR L box s) V x x' y y' : ℂ))
      (∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (DF' (PR L box t) (PR' L box t) V x x' y y' : ℂ))
      t := by
    refine HasDerivAt.fun_sum fun x' _ => HasDerivAt.fun_sum fun y' _ => ?_
    exact (hasDerivAt_DF (fun S => hasDerivAt_PR L box t S) V x x' y y').ofReal_comp.const_mul _
  have hI : (fun s => ∑ x' ∈ box, ∑ y' ∈ box,
      f (y' - x') * (DF (PR L box s) V x x' y y' : ℂ)) =
      fun s => ∑ η, (weight (prof L box s) η : ℂ) *
        p3_G box (PR L box s) V f y (p3_cl box V (ext box η) x) := by
    funext s
    rw [p3_I1 L box s V f hx y]
    rfl
  rw [hI] at h1
  have h2 := hasDerivAt_sum_weight_dep L box t
    (c := fun s η => p3_G box (PR L box s) V f y (p3_cl box V (ext box η) x))
    fun η => p3_hasDerivAt_G L box t V f y _
  rw [h1.unique h2]
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 2
  rw [p3_russo_cl L box V hxV]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_sdiff.1 hz
  have hz'' := Finset.mem_sdiff.1 hz'.1
  rw [p3_G_union box _ V f y (p3_disjoint_cl _ hz''.1 hz''.2 hz'.2)]

/-! ### The appended-cluster term: Markov property and switching -/

/-- The appended-cluster sum `Φ(K,A) = ∑_(a ∈ A) g^(K ∪ A)[f](a,c)`. -/
def p3_Phi (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (K A : Finset Site) (c : Site) : ℂ :=
  ∑ a ∈ A, gF L box Pf (K ∪ A) f a c

/-- The appended-cluster term `∑_(x ∉ K) J(x-b) E[Φ(K, K_x^K)]` of the seed `K`. -/
def p3_RG (L : ℕ) (box : Finset Site) (t : ℝ) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (K : Finset Site) (b c : Site) : ℂ :=
  ∑ x ∈ box \ K, (interaction L (x - b) : ℂ) *
    Ex L box t (fun ω => p3_Phi L box Pf f K (p3_cl box K ω x) c)

theorem p3_cl_eq_boxCl {box K : Finset Site} {ω : Bond → Bool} {b x : Site}
    (hK : cluster ω b = (K : Set Site)) (hx : x ∉ K) : p3_cl box K ω x = boxCl box ω x := by
  classical
  ext y
  rw [p3_mem_cl, p3_clusterOff_of_not_mem hx, cluster_closeAt_eq hK hx]
  unfold boxCl
  rw [Finset.mem_filter]

open Classical in
/-- Markov property: given the seed `K_b = K`, the appended cluster `K_x^K` may be read in the
same configuration. -/
theorem p3_markov_RG (L : ℕ) (box : Finset Site) (t : ℝ) (Pf : Set (Bond → Bool) → ℝ)
    (f : Site → ℂ) (ψ : ℕ → ℂ) {b : Site} (hb : b ∈ box) (c : Site) :
    ∑ η, (weight (prof L box t) η : ℂ) * (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) *
          p3_RG L box t Pf f (boxCl box (ext box η) b) b c else 0) =
      ∑ η, (weight (prof L box t) η : ℂ) * (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) * ∑ x ∈ box \ boxCl box (ext box η) b,
          (interaction L (x - b) : ℂ) * p3_Phi L box Pf f (boxCl box (ext box η) b)
            (boxCl box (ext box η) x) c else 0) := by
  set X : Finset Site → (boxBonds box → Bool) → ℂ := fun K η => ∑ x ∈ box \ K,
    (interaction L (x - b) : ℂ) * p3_Phi L box Pf f K (p3_cl box K (ext box η) x) c with hX
  have hFX : ∀ K η, Fk box ψ K b c η * (∑ x ∈ box \ K, (interaction L (x - b) : ℂ) *
      p3_Phi L box Pf f K (boxCl box (ext box η) x) c) = Fk box ψ K b c η * X K η := by
    intro K η
    by_cases h : boxCl box (ext box η) b = K ∧ c ∈ cluster (ext box η) b
    · have hK : cluster (ext box η) b = (K : Set Site) := by rw [← h.1, coe_boxCl η hb]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [p3_cl_eq_boxCl hK (Finset.mem_sdiff.1 hx).2]
    · have h0 : Fk box ψ K b c η = 0 := itF h _ _
      rw [h0, zero_mul, zero_mul]
  have hind : ∀ K, ∑ η, (weight (prof L box t) η : ℂ) * (Fk box ψ K b c η * X K η) =
      ∑ η, (weight (prof L box t) η : ℂ) *
        (Fk box ψ K b c η * p3_RG L box t Pf f K b c) := by
    intro K
    rw [sum_indepC (fun e : boxBonds box => ∃ z ∈ K, z ∈ e.1.1) (prof L box t)
      (Fk box ψ K b c) (X K) (Fk_agree box ψ hb c K) (fun η1 η2 hη => by
        simp only [hX]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← p3_cl_closeAt box (subset_refl K) (ext box η1), closeAt_ext_agree box K η1 η2 hη,
          p3_cl_closeAt box (subset_refl K) (ext box η2)])]
    have hE : ∑ η, (weight (prof L box t) η : ℂ) * X K η = p3_RG L box t Pf f K b c := by
      simp only [hX, p3_RG, Ex, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun η _ => by ring
    rw [hE, Finset.sum_mul]
    exact Finset.sum_congr rfl fun η _ => by ring
  calc _ = ∑ K ∈ box.powerset, ∑ η, (weight (prof L box t) η : ℂ) *
          (Fk box ψ K b c η * p3_RG L box t Pf f K b c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [ite_eq_sum_Fk box ψ b c η (fun K => p3_RG L box t Pf f K b c), Finset.mul_sum]
    _ = ∑ K ∈ box.powerset, ∑ η, (weight (prof L box t) η : ℂ) *
          (Fk box ψ K b c η * X K η) := Finset.sum_congr rfl fun K _ => (hind K).symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [ite_eq_sum_Fk box ψ b c η (fun K => ∑ x ∈ box \ K, (interaction L (x - b) : ℂ) *
          p3_Phi L box Pf f K (boxCl box (ext box η) x) c), Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => by rw [hFX]

theorem p3_sep_iff_update {ω : Bond → Bool} {e : Bond} {a b c x : Site} (heq : e.1 = s(b, x))
    (he : ω e = false) :
    p3_sep (Function.update ω e true) a c b x ↔
      x ∉ cluster ω b ∧ c ∈ cluster ω b ∧ a ∈ cluster ω x := by
  have hne := ne_of_bond heq
  unfold p3_sep
  constructor
  · rintro ⟨h, -, h2, h3, h4⟩
    rw [bond_eq_of_mk heq h, update_update_self_false he] at h2 h3 h4
    exact ⟨h2, h3, h4⟩
  · rintro ⟨h2, h3, h4⟩
    refine ⟨hne, ?_⟩
    rw [bond_eq_of_mk heq hne, update_update_self_false he, Function.update_self]
    exact ⟨rfl, h2, h3, h4⟩

open Classical in
/-- Switching the bond `b x`: the appended cluster across a closed bond becomes the `x`-side of an
open separating bond, at the price `a_β`. -/
theorem p3_switch_x (L : ℕ) (box : Finset Site) {β : ℝ≥0} (hβ : 0 < β)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) {b x : Site} (hb : b ∈ box)
    (hx : x ∈ box) (c : Site) :
    ∑ η, (weight (prof L box β) η : ℂ) *
        (if c ∈ cluster (ext box η) b ∧ x ∉ cluster (ext box η) b then
          ψ (pivotalDist (ext box η) b c) * ((interaction L (x - b) : ℂ) *
            p3_Phi L box Pf f (boxCl box (ext box η) b) (boxCl box (ext box η) x) c) else 0) =
      (switchingFactor L β : ℂ) * ∑ η, (weight (prof L box β) η : ℂ) * ∑ a ∈ box,
        (if p3_sep (ext box η) a c b x then
          ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) a) f a c
        else 0) := by
  by_cases hbx : b = x
  · subst hbx
    rw [Finset.sum_eq_zero fun η _ => by
        rw [itF (fun h => h.2 (mem_cluster_self _ b)), mul_zero],
      Finset.sum_eq_zero fun η _ => by
        rw [Finset.sum_eq_zero fun a _ => itF (fun h => h.fst rfl) _ _, mul_zero], mul_zero]
  have heB : (⟨s(b, x), Sym2.mk_isDiag_iff.not.mpr hbx⟩ : Bond) ∈ boxBonds box := by
    rw [mem_boxBonds]
    intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hb
    · exact hx
  set e' : boxBonds box := ⟨⟨s(b, x), Sym2.mk_isDiag_iff.not.mpr hbx⟩, heB⟩ with he'
  have heq : e'.1.1 = s(b, x) := rfl
  set Z : (boxBonds box → Bool) → ℂ := fun η => ∑ a ∈ box,
    (if p3_sep (ext box η) a c b x then
      ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) a) f a c
    else 0) with hZ
  have h1 : ∀ η, (if c ∈ cluster (ext box η) b ∧ x ∉ cluster (ext box η) b then
      ψ (pivotalDist (ext box η) b c) * ((interaction L (x - b) : ℂ) *
        p3_Phi L box Pf f (boxCl box (ext box η) b) (boxCl box (ext box η) x) c) else 0) =
      (bondRate L e'.1 : ℂ) * if η e' = false then Z (force e' true η) else 0 := by
    intro η
    cases hη : η e'
    · have hω : ext box η e'.1 = false := by rw [ext_val, hη]
      simp only [hZ, ite_true]
      rw [ext_force_true]
      simp only [p3_sep_iff_update heq hω]
      by_cases hc : c ∈ cluster (ext box η) b ∧ x ∉ cluster (ext box η) b
      · rw [itT hc]
        have hN : pivotalDist (Function.update (ext box η) e'.1 true) b c =
            pivotalDist (ext box η) b c := by
          unfold pivotalDist
          rw [pivotalBonds_update_eq heq hω hc.1 fun h => hc.2 h.2]
        have hcl := cluster_update_true heq (mem_cluster_self (ext box η) b)
        have hbox : ∀ a, a ∈ cluster (ext box η) x →
            boxCl box (Function.update (ext box η) e'.1 true) a =
              boxCl box (ext box η) b ∪ boxCl box (ext box η) x := by
          intro a ha
          have ha' : a ∈ cluster (Function.update (ext box η) e'.1 true) b := by
            rw [hcl]
            exact Or.inr ha
          have hab : boxCl box (Function.update (ext box η) e'.1 true) a =
              boxCl box (Function.update (ext box η) e'.1 true) b := by
            unfold boxCl
            rw [cluster_eq_of_mem ha']
          rw [hab, boxCl_union hcl]
        have hs : ∑ a ∈ box, (if x ∉ cluster (ext box η) b ∧ c ∈ cluster (ext box η) b ∧
              a ∈ cluster (ext box η) x then
            ψ (pivotalDist (Function.update (ext box η) e'.1 true) b c) *
              gF L box Pf (boxCl box (Function.update (ext box η) e'.1 true) a) f a c
            else 0) = ψ (pivotalDist (ext box η) b c) *
              p3_Phi L box Pf f (boxCl box (ext box η) b) (boxCl box (ext box η) x) c := by
          rw [p3_Phi, Finset.mul_sum, boxCl, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ cluster (ext box η) x
          · rw [itT ⟨hc.2, hc.1, ha⟩, itT ha, hN, hbox a ha]
            rfl
          · rw [itF (fun h => ha h.2.2), itF ha]
        rw [hs]
        show _ = (interaction L (x - b) : ℂ) * _
        ring
      · rw [itF hc, Finset.sum_eq_zero fun a _ => itF (fun h => hc ⟨h.2.1, h.1⟩) _ _, mul_zero]
    · have hω : ext box η e'.1 = true := by rw [ext_val, hη]
      have hxb : x ∈ cluster (ext box η) b :=
        p3_mem_of_open heq hω (mem_cluster_self _ b)
      rw [itF (fun h => h.2 hxb)]
      simp
  rw [Finset.sum_congr rfl fun η _ => by rw [h1 η], switch_sum L box hβ e' Z]
  congr 1
  refine Finset.sum_congr rfl fun η _ => ?_
  cases hη : η e'
  · have hω : ext box η e'.1 = false := by rw [ext_val, hη]
    simp only [Bool.false_eq_true, ite_false, hZ]
    rw [Finset.sum_eq_zero fun a _ => itF (fun h => by
      obtain ⟨_, h1, -⟩ := h
      rw [show (⟨s(b, x), _⟩ : Bond) = e'.1 from rfl, hω] at h1
      exact Bool.false_ne_true h1) _ _, mul_zero]
  · simp [hZ]

open Classical in
theorem p3_switch_bc (L : ℕ) (box : Finset Site) {β : ℝ≥0} (hβ : 0 < β)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) {b : Site} (hb : b ∈ box)
    (c : Site) :
    ∑ η, (weight (prof L box β) η : ℂ) * (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) *
          p3_RG L box β Pf f (boxCl box (ext box η) b) b c else 0) =
      (switchingFactor L β : ℂ) * ∑ η, (weight (prof L box β) η : ℂ) * ∑ x ∈ box, ∑ a ∈ box,
        (if p3_sep (ext box η) a c b x then
          ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) a) f a c
        else 0) := by
  rw [p3_markov_RG L box β Pf f ψ hb c]
  have h1 : ∀ η : boxBonds box → Bool, (if c ∈ cluster (ext box η) b then
      ψ (pivotalDist (ext box η) b c) * ∑ x ∈ box \ boxCl box (ext box η) b,
        (interaction L (x - b) : ℂ) * p3_Phi L box Pf f (boxCl box (ext box η) b)
          (boxCl box (ext box η) x) c else 0) =
      ∑ x ∈ box, (if c ∈ cluster (ext box η) b ∧ x ∉ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) * ((interaction L (x - b) : ℂ) *
          p3_Phi L box Pf f (boxCl box (ext box η) b) (boxCl box (ext box η) x) c) else 0) := by
    intro η
    have hsd : box \ boxCl box (ext box η) b = box.filter (· ∉ cluster (ext box η) b) := by
      ext y
      simp only [boxCl, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    by_cases hc : c ∈ cluster (ext box η) b
    · rw [itT hc, hsd, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∉ cluster (ext box η) b
      · rw [itT hy, itT ⟨hc, hy⟩]
      · rw [itF hy, itF (fun h => hy h.2), mul_zero]
    · rw [itF hc]
      exact (Finset.sum_eq_zero fun y _ => itF (fun h => hc h.1) _ _).symm
  rw [Finset.sum_congr rfl fun η _ => by rw [h1 η, Finset.mul_sum], Finset.sum_comm,
    Finset.sum_congr rfl fun x hx => p3_switch_x L box hβ Pf f ψ hb hx c, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => (Finset.mul_sum _ _ _).symm

open Classical in
/-- The appended-cluster term in the bracket is `a_β μ(∑_(j<N) ψ(j))`. -/
theorem p3_RG_bracket (L : ℕ) (box : Finset Site) {β : ℝ≥0} (hβ : 0 < β)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) :
    bracketF box (Ex L box β) (fun ω F => ∑ b ∈ F, ∑ c ∈ F,
        ψ (pivotalDist ω b c) * p3_RG L box β Pf f F b c) =
      (switchingFactor L β : ℂ) * bracketF box (Ex L box β)
        (labObs L box Pf f (fun N => ∑ j ∈ Finset.range N, ψ j)) := by
  unfold labObs
  rw [bracket_pair, bracket_pair]
  have hpt : ∀ η : boxBonds box → Bool, ∑ b ∈ box, ∑ c ∈ box, ∑ x ∈ box, ∑ a ∈ box,
      (if p3_sep (ext box η) a c b x then
        ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) a) f a c else 0) =
      ∑ a ∈ box, ∑ c ∈ box, (if c ∈ cluster (ext box η) a then
        (∑ j ∈ Finset.range (pivotalDist (ext box η) a c), ψ j) *
          gF L box Pf (boxCl box (ext box η) a) f a c else 0) := by
    intro η
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ =>
      (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hs := p3_sum_sep box (ω := ext box η) (fun e h => mem_boxBonds_of_ext h) a c
      (fun j => ψ j * gF L box Pf (boxCl box (ext box η) a) f a c)
    rw [hs, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ =>
    p3_switch_bc L box hβ Pf f ψ hb c]
  simp only [← Finset.mul_sum]
  rw [← swap3 box (fun η => (weight (prof L box β) η : ℂ)) (fun η b c => ∑ x ∈ box, ∑ a ∈ box,
      (if p3_sep (ext box η) a c b x then
        ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) a) f a c else 0)),
    ← swap3 box (fun η => (weight (prof L box β) η : ℂ)) (fun η a c =>
      if c ∈ cluster (ext box η) a then
        (∑ j ∈ Finset.range (pivotalDist (ext box η) a c), ψ j) *
          gF L box Pf (boxCl box (ext box η) a) f a c else 0)]
  simp only [hpt]
  ring

end Auxiliary2576
end Z6
