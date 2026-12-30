module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.Brackets
public import Z6.Proofs.TripleContactPairMoments

/-! # One-contact weighted polynomial threshold -/

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

public section

namespace Z6.Auxiliary531

/-- Pointwise AM-GM in `ℝ≥0∞` with the constants `a b` satisfying `4ab = 1`. -/
theorem amgm_ennreal {x y a b : ℝ≥0∞} (ha0 : a ≠ 0) (haT : a ≠ ⊤) (hb0 : b ≠ 0)
    (hbT : b ≠ ⊤) (hab : 4 * a * b = 1) : x * y ≤ a * x ^ 2 + b * y ^ 2 := by
  by_cases hx : x = ⊤
  · simp [hx, ha0]
  by_cases hy : y = ⊤
  · simp [hy, hb0]
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  lift a to ℝ≥0 using haT
  lift b to ℝ≥0 using hbT
  have ha : (0 : ℝ) < a := by
    have : (a : ℝ≥0∞) ≠ 0 := ha0
    exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast this))
  have hab' : (4 : ℝ) * a * b = 1 := by exact_mod_cast hab
  have h4 : 4 * (a : ℝ) * (a * x ^ 2 + b * y ^ 2 - x * y) = (2 * a * x - y) ^ 2 := by
    linear_combination (y : ℝ) ^ 2 * hab'
  have hE : 0 ≤ 4 * (a : ℝ) * (a * x ^ 2 + b * y ^ 2 - x * y) := by
    rw [h4]; positivity
  have key : (x : ℝ) * y ≤ a * x ^ 2 + b * y ^ 2 := by
    have := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 4 * a)).1 hE
    linarith
  have : ((x * y : ℝ≥0) : ℝ) ≤ ((a * x ^ 2 + b * y ^ 2 : ℝ≥0) : ℝ) := by
    push_cast; exact key
  exact_mod_cast this

/-- Pointwise splitting at a threshold: `x ≤ t + K x^(s+1)` when `t^s K = 1`. -/
theorem split_pt (x t K : ℝ≥0∞) (s : ℕ) (ht : t ^ s * K = 1) :
    x ≤ t + K * x ^ (s + 1) := by
  by_cases h : x ≤ t
  · exact h.trans le_self_add
  push Not at h
  have h1 : t ^ s ≤ x ^ s := pow_le_pow_left₀ zero_le h.le s
  have h2 : 1 ≤ K * x ^ s := by
    rw [← ht, mul_comm (t ^ s)]
    gcongr
  calc x = 1 * x := (one_mul x).symm
    _ ≤ (K * x ^ s) * x := by gcongr
    _ = K * x ^ (s + 1) := by rw [pow_succ]; ring
    _ ≤ t + K * x ^ (s + 1) := le_add_self

/-- Measurability of a root-free sum over a cluster-valued set. -/
theorem measurable_tsum_clusterSet (x : Fin 6 → ℤ) (φ : (Bond → Bool) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hφ : ∀ z, Measurable fun ω => φ ω z) :
    Measurable fun ω => ∑' z : (Z6.cluster ω x), φ ω z := by
  simp_rw [tsum_subtype]
  refine Measurable.tsum fun z => ?_
  refine Measurable.ite ?_ (hφ z) measurable_const
  exact Bridge.measurable_cluster x (measurableSet_mem z)

theorem mem_cluster_self' (ω : Bond → Bool) (x : Fin 6 → ℤ) : x ∈ cluster ω x := by
  rw [Bridge.cluster_eq_ofBondConfig]
  exact PercLib.Percolation.Bond.mem_cluster_self _ _

theorem cluster_eq_of_mem' (ω : Bond → Bool) {z x : Fin 6 → ℤ} (hx : x ∈ cluster ω z) :
    cluster ω x = cluster ω z := by
  have hx' : (PercLib.Percolation.Bond.openGraph (Bridge.ofBondConfig ω)).Reachable z x := by
    simpa only [Bridge.cluster_eq_ofBondConfig, PercLib.Percolation.Bond.cluster,
      Set.mem_ofPred_eq] using hx
  ext y
  simp only [Bridge.cluster_eq_ofBondConfig, PercLib.Percolation.Bond.cluster, Set.mem_ofPred_eq]
  exact ⟨fun h => hx'.trans h, fun h => hx'.symm.trans h⟩

/-- Reindexing a sum over the clusters of a configuration by the least-coded site of each. -/
theorem tsum_clusters_reindex (enc : (Fin 6 → ℤ) → ℕ) (henc : Function.Injective enc)
    (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)) (H : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A}, H F.val =
      ∑' x : Fin 6 → ℤ, (if (∀ y, y ∈ cluster ω x → enc x ≤ enc y) ∧ cluster ω x ≠ A then
        H (cluster ω x) else 0) := by
  classical
  let S : Set (Fin 6 → ℤ) := {x | (∀ y, y ∈ cluster ω x → enc x ≤ enc y) ∧ cluster ω x ≠ A}
  let g : S → {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A} := fun x =>
    ⟨cluster ω x.1, ⟨⟨x.1, rfl⟩, x.2.2⟩⟩
  have hbij : Function.Bijective g := by
    constructor
    · rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
      have h' : cluster ω x = cluster ω x' := congrArg Subtype.val h
      have h1 : enc x ≤ enc x' := hx.1 x' (by rw [h']; exact mem_cluster_self' ω x')
      have h2 : enc x' ≤ enc x := hx'.1 x (by rw [← h']; exact mem_cluster_self' ω x)
      exact Subtype.ext (henc (le_antisymm h1 h2))
    · rintro ⟨F, ⟨⟨z, rfl⟩, hFA⟩⟩
      have hex : ∃ n, ∃ y, y ∈ cluster ω z ∧ enc y = n :=
        ⟨enc z, z, mem_cluster_self' ω z, rfl⟩
      obtain ⟨y0, hy0, hy0eq⟩ := Nat.find_spec hex
      have hmin : ∀ y ∈ cluster ω z, enc y0 ≤ enc y := by
        intro y hy
        have := Nat.find_min' hex ⟨y, hy, rfl⟩
        rw [hy0eq]
        exact this
      have hcl : cluster ω y0 = cluster ω z := cluster_eq_of_mem' ω hy0
      refine ⟨⟨y0, ⟨?_, ?_⟩⟩, ?_⟩
      · intro y hy
        rw [hcl] at hy
        exact hmin y hy
      · rw [hcl]; exact hFA
      · exact Subtype.ext hcl
  let e := Equiv.ofBijective g hbij
  calc ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A}, H F.val
      = ∑' x : S, H (cluster ω x.1) := (e.tsum_eq (fun F => H F.val)).symm
    _ = ∑' x : Fin 6 → ℤ, S.indicator (fun x => H (cluster ω x)) x :=
        tsum_subtype S (fun x => H (cluster ω x))
    _ = _ := tsum_congr fun x => by
      split_ifs with hx
      · rw [Set.indicator_of_mem (show x ∈ S from hx)]
      · rw [Set.indicator_of_notMem (show x ∉ S from hx)]

theorem lintegral_add_div_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v e : α → ℝ≥0∞) (hu : AEMeasurable u μ) (he : Measurable e) :
    ∫⁻ a, (u a / e a + v a / e a) ∂μ = ∫⁻ a, u a / e a ∂μ + ∫⁻ a, v a / e a ∂μ := by
  apply lintegral_add_left'
  simp only [div_eq_mul_inv]
  exact hu.mul he.inv.aemeasurable

/-- The summand of a root-cluster bracket at a site-determined cluster is measurable. -/
theorem meas_cluster_inner (L : ℕ)
    (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ (A : Set (Fin 6 → ℤ)) (c y x : Fin 6 → ℤ), Measurable fun ω => f ω A (cluster ω x) c y)
    (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : cluster ω x,
      ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
        ∑' y : cluster ω x, f ω A (cluster ω x) c y := by
  refine measurable_const.mul (Measurable.tsum fun b => ?_)
  refine measurable_tsum_clusterSet x (fun ω c => ENNReal.ofReal (interaction L (c - (b : Fin 6 → ℤ))) *
    ∑' y : cluster ω x, f ω A (cluster ω x) c y) fun c => ?_
  exact measurable_const.mul (measurable_tsum_clusterSet x (fun ω y => f ω A (cluster ω x) c y)
    fun y => hf A c y x)

theorem measurableSet_rep_ne (enc : (Fin 6 → ℤ) → ℕ) (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | (∀ y, y ∈ cluster ω x → enc x ≤ enc y) ∧ cluster ω x ≠ A} := by
  have h1 : MeasurableSet {ω : Bond → Bool | ∀ y, y ∈ cluster ω x → enc x ≤ enc y} := by
    have hset : {ω : Bond → Bool | ∀ y, y ∈ cluster ω x → enc x ≤ enc y} =
        ⋂ y, {ω : Bond → Bool | y ∈ cluster ω x → enc x ≤ enc y} := by
      ext ω
      simp
    rw [hset]
    refine MeasurableSet.iInter fun y => ?_
    by_cases hxy : enc x ≤ enc y
    · simp [hxy]
    · simp only [hxy, imp_false]
      exact (Bridge.measurable_cluster x (measurableSet_mem y)).compl
  exact h1.inter (measurableSet_cluster_eq x A).compl

theorem meas_inner_sum (L : ℕ)
    (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ (A : Set (Fin 6 → ℤ)) (c y x : Fin 6 → ℤ), Measurable fun ω => f ω A (cluster ω x) c y)
    (enc : (Fin 6 → ℤ) → ℕ) (henc : Function.Injective enc) (A : Set (Fin 6 → ℤ)) :
    Measurable fun ω : Bond → Bool =>
      ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A}, (A.encard : ℝ≥0∞) * ∑' b : A,
        ∑' c : F.val, ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
          ∑' y : F.val, f ω A F.val c y := by
  have hfun : (fun ω : Bond → Bool =>
      ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A}, (A.encard : ℝ≥0∞) * ∑' b : A,
        ∑' c : F.val, ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
          ∑' y : F.val, f ω A F.val c y) =
      fun ω => ∑' x : Fin 6 → ℤ, (if (∀ y, y ∈ cluster ω x → enc x ≤ enc y) ∧ cluster ω x ≠ A then
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : cluster ω x,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
            ∑' y : cluster ω x, f ω A (cluster ω x) c y else 0) :=
    funext fun ω => tsum_clusters_reindex enc henc ω A (fun F => (A.encard : ℝ≥0∞) * ∑' b : A,
        ∑' c : F, ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
          ∑' y : F, f ω A F c y)
  rw [hfun]
  exact Measurable.tsum fun x => Measurable.ite (measurableSet_rep_ne enc A x)
    (meas_cluster_inner L f hf A x) measurable_const

theorem one_mono (L : ℕ) (β : ℝ≥0) (D : ℝ≥0∞)
    (f h : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hfh : ∀ ω A F c y, f ω A F c y ≤ h ω A F c y) :
    rootBracket L β (fun ω A => ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, f ω A F.val c y) / D ≤
    rootBracket L β (fun ω A => ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, h ω A F.val c y) / D := by
  unfold rootBracket
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro ω
  dsimp only
  apply ENNReal.div_le_div_right
  gcongr with F
  exact hfh _ _ _ _ _

theorem one_scal (L : ℕ) (β : ℝ≥0) (D : ℝ≥0∞) (k : ℝ≥0∞) (hk : k ≠ ⊤)
    (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :
    rootBracket L β (fun ω A => ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, k * f ω A F.val c y) / D ≤
    k * (rootBracket L β (fun ω A => ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, f ω A F.val c y) / D) := by
  unfold rootBracket
  have hin : ∀ (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)),
      (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, k * f ω A F.val c y) =
      k * ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, f ω A F.val c y := by
    intro ω A
    rw [← ENNReal.tsum_mul_left]
    congr 1
    funext F
    simp only [ENNReal.tsum_mul_left, mul_left_comm _ k]
  simp only [hin, mul_div_assoc]
  rw [lintegral_const_mul' _ _ (by simpa using hk)]
  rw [mul_div_assoc]

theorem one_add (L : ℕ) (β : ℝ≥0) (D : ℝ≥0∞) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f h : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ (A : Set (Fin 6 → ℤ)) (c y x : Fin 6 → ℤ), Measurable fun ω => f ω A (cluster ω x) c y) :
    rootBracket L β (fun ω A => ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
          ∑' y : F.val, (fun ω A F c y => f ω A F c y + h ω A F c y) ω A F.val c y) / D ≤
    rootBracket L β (fun ω A => ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, f ω A F.val c y) / D +
    rootBracket L β (fun ω A => ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, h ω A F.val c y) / D := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Fin 6 → ℤ)
  have hF : ∀ A : Finset (Fin 6 → ℤ), Measurable fun ω : Bond → Bool =>
      ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ (A : Set (Fin 6 → ℤ))},
        ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * ∑' b : (A : Set (Fin 6 → ℤ)), ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, f ω _ F.val c y :=
    fun A => meas_inner_sum L f hf enc henc (A : Set (Fin 6 → ℤ))
  have hAE := aemeasurable_comp_cluster (F := fun ω (A : Set (Fin 6 → ℤ)) =>
    ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, f ω A F.val c y) hβ hF
  unfold rootBracket
  dsimp only
  have hin : ∀ (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)),
      (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
            ∑' y : F.val, (f ω A F.val c y + h ω A F.val c y)) =
      (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, f ω A F.val c y) +
      (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, h ω A F.val c y) := by
    intro ω A
    simp only [tsum_add, mul_add]
  simp only [hin, ENNReal.add_div]
  rw [lintegral_add_div_aux _ _ _ hAE measurable_encard_cluster, ENNReal.add_div]

/-- The pointwise split of `Y g` at the threshold, with AM-GM on the upper part. -/
theorem pointwise_bound (Y g t K a b : ℝ≥0∞) (s : ℕ) (ha0 : a ≠ 0) (haT : a ≠ ⊤)
    (hb0 : b ≠ 0) (hbT : b ≠ ⊤) (hab : 4 * a * b = 1) (hsplit : t ^ s * K = 1) :
    Y * g ≤ t * Y + (K * a * Y ^ 2 + K * b * g ^ (2 * s + 2)) := by
  have h1 : Y * g ≤ Y * (t + K * g ^ (s + 1)) := by
    gcongr
    exact split_pt g t K s hsplit
  have h2 : Y * g ^ (s + 1) ≤ a * Y ^ 2 + b * (g ^ (s + 1)) ^ 2 :=
    amgm_ennreal ha0 haT hb0 hbT hab
  have h3 : (g ^ (s + 1)) ^ 2 = g ^ (2 * s + 2) := by
    rw [← pow_mul]; ring_nf
  have h4 : Y * (K * g ^ (s + 1)) ≤ K * a * Y ^ 2 + K * b * g ^ (2 * s + 2) := by
    calc Y * (K * g ^ (s + 1)) = K * (Y * g ^ (s + 1)) := by ring
      _ ≤ K * (a * Y ^ 2 + b * (g ^ (s + 1)) ^ 2) := by gcongr
      _ = K * a * Y ^ 2 + K * b * g ^ (2 * s + 2) := by rw [h3]; ring
  calc Y * g ≤ Y * (t + K * g ^ (s + 1)) := h1
    _ = t * Y + Y * (K * g ^ (s + 1)) := by ring
    _ ≤ t * Y + (K * a * Y ^ 2 + K * b * g ^ (2 * s + 2)) := by gcongr

/-- Abstract assembly: the bracket of `Y g` is bounded through the three moment brackets. -/
theorem bound_abstract
    (Q : ((Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) → ℝ≥0∞)
    (hmono : ∀ f h : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ ω A F c y, f ω A F c y ≤ h ω A F c y) → Q f ≤ Q h)
    (hadd : ∀ f h : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (A : Set (Fin 6 → ℤ)) (c y x : Fin 6 → ℤ), Measurable fun ω => f ω A (cluster ω x) c y) →
        Q (fun ω A F c y => f ω A F c y + h ω A F c y) ≤ Q f + Q h)
    (hscal : ∀ k : ℝ≥0∞, k ≠ ⊤ → ∀ f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞,
      Q (fun ω A F c y => k * f ω A F c y) ≤ k * Q f)
    (Y : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (n : ℕ) (t K a b : ℝ≥0∞) (ht : t ≠ ⊤) (hK : K ≠ ⊤) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hpt : ∀ ω A F c y, Y A F * g ω A F c y ≤
      t * Y A F + (K * a * Y A F ^ 2 + K * b * g ω A F c y ^ n))
    (hY1 : ∀ (A : Set (Fin 6 → ℤ)) (_c _y x : Fin 6 → ℤ), Measurable fun ω => t * Y A (cluster ω x))
    (hY2 : ∀ (A : Set (Fin 6 → ℤ)) (_c _y x : Fin 6 → ℤ),
      Measurable fun ω => K * a * Y A (cluster ω x) ^ 2) :
    Q (fun ω A F c y => Y A F * g ω A F c y) ≤
      t * Q (fun _ A F _ _ => Y A F) + K * a * Q (fun _ A F _ _ => Y A F ^ 2) +
        K * b * Q (fun ω A F c y => g ω A F c y ^ n) := by
  have h1 := hmono _ _ hpt
  have h2 := hadd (fun _ A F _ _ => t * Y A F) (fun ω A F c y => K * a * Y A F ^ 2 + K * b * g ω A F c y ^ n) hY1
  have h3 := hadd (fun _ A F _ _ => K * a * Y A F ^ 2) (fun ω A F c y => K * b * g ω A F c y ^ n) hY2
  have h4 := hscal t ht (fun _ A F _ _ => Y A F)
  have h5 := hscal (K * a) (ENNReal.mul_ne_top hK ha) (fun _ A F _ _ => Y A F ^ 2)
  have h6 := hscal (K * b) (ENNReal.mul_ne_top hK hb) (fun ω A F c y => g ω A F c y ^ n)
  calc Q (fun ω A F c y => Y A F * g ω A F c y)
      ≤ Q (fun ω A F c y => t * Y A F + (K * a * Y A F ^ 2 + K * b * g ω A F c y ^ n)) := h1
    _ ≤ Q (fun _ A F _ _ => t * Y A F) + Q (fun ω A F c y => K * a * Y A F ^ 2 + K * b * g ω A F c y ^ n) := h2
    _ ≤ Q (fun _ A F _ _ => t * Y A F) + (Q (fun _ A F _ _ => K * a * Y A F ^ 2) +
          Q (fun ω A F c y => K * b * g ω A F c y ^ n)) := by exact add_le_add le_rfl h3
    _ ≤ t * Q (fun _ A F _ _ => Y A F) + (K * a * Q (fun _ A F _ _ => Y A F ^ 2) +
          K * b * Q (fun ω A F c y => g ω A F c y ^ n)) := add_le_add h4 (add_le_add h5 h6)
    _ = _ := by ring

theorem meas_mergeRate_cluster (L : ℕ) (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => mergeRate L A (cluster ω x) := by
  unfold mergeRate
  exact Measurable.tsum fun a => measurable_tsum_clusterSet x
    (fun _ b => ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a))) fun _ => measurable_const

theorem rpow_identities (lam ε : ℝ) (s : ℕ) (hlam : 0 < lam) :
    lam ^ (-(ε / 2)) * lam = lam ^ (1 - ε / 2) ∧
    lam ^ ((s : ℝ) * ε / 2) * lam⁻¹ = lam ^ ((s : ℝ) * ε / 2 - 1) ∧
    lam * lam ^ (-2 : ℝ) = lam⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 - ε / 2 : ℝ) = -(ε / 2) + 1 by ring, Real.rpow_add hlam, Real.rpow_one]
  · rw [show (s : ℝ) * ε / 2 - 1 = (s : ℝ) * ε / 2 + (-1 : ℝ) by ring, Real.rpow_add hlam,
      Real.rpow_neg_one]
  · calc lam * lam ^ (-2 : ℝ) = lam ^ (1 : ℝ) * lam ^ (-2 : ℝ) := by rw [Real.rpow_one]
      _ = lam ^ ((1 : ℝ) + -2) := (Real.rpow_add hlam 1 (-2)).symm
      _ = lam ^ (-1 : ℝ) := by norm_num
      _ = lam⁻¹ := Real.rpow_neg_one lam

/-- The numerical assembly of the three moment brackets into the target constant. -/
theorem final_bound (L : ℕ) (Gr χ lam ε : ℝ) (s : ℕ)
    (hlam0 : 0 < lam) (C1 C2 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (Q : ((Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) → ℝ≥0∞)
    (hmono : ∀ f h : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ ω A F c y, f ω A F c y ≤ h ω A F c y) → Q f ≤ Q h)
    (hadd : ∀ f h : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (A : Set (Fin 6 → ℤ)) (c y x : Fin 6 → ℤ), Measurable fun ω => f ω A (cluster ω x) c y) →
        Q (fun ω A F c y => f ω A F c y + h ω A F c y) ≤ Q f + Q h)
    (hscal : ∀ k : ℝ≥0∞, k ≠ ⊤ → ∀ f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞,
      Q (fun ω A F c y => k * f ω A F c y) ≤ k * Q f)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hQY : Q (fun _ A F _ _ => mergeRate L A F / ENNReal.ofReal (Gr * χ)) ≤ ENNReal.ofReal (6 * lam))
    (hQY2 : Q (fun _ A F _ _ => (mergeRate L A F / ENNReal.ofReal (Gr * χ)) ^ 2) ≤ ENNReal.ofReal C1)
    (hQg : Q (fun ω A F c y => g ω A F c y ^ (2 * s + 2)) ≤ ENNReal.ofReal (C2 * lam ^ (-(2 : ℝ)))) :
    Q (fun ω A F c y => mergeRate L A F / ENNReal.ofReal (Gr * χ) * g ω A F c y) ≤
      ENNReal.ofReal (6 * lam ^ (1 - ε / 2) + (C1 + C2 / 4) * lam ^ ((s : ℝ) * ε / 2 - 1)) := by
  obtain ⟨R1, R2, R3⟩ := rpow_identities lam ε s hlam0
  have p1 : 0 ≤ lam ^ (-(ε / 2)) := Real.rpow_nonneg hlam0.le _
  have p2 : 0 ≤ lam ^ ((s : ℝ) * ε / 2) := Real.rpow_nonneg hlam0.le _
  have hsplit : ENNReal.ofReal (lam ^ (-(ε / 2))) ^ s * ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)) = 1 := by
    rw [← ENNReal.ofReal_pow p1, ← ENNReal.ofReal_mul (pow_nonneg p1 _)]
    have h1 : (lam ^ (-(ε / 2))) ^ s * lam ^ ((s : ℝ) * ε / 2) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, ← Real.rpow_add hlam0,
        show -(ε / 2) * ((s : ℕ) : ℝ) + (s : ℝ) * ε / 2 = 0 by ring, Real.rpow_zero]
    rw [h1, ENNReal.ofReal_one]
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by rw [ENNReal.ofReal_ofNat]
  have hab : 4 * ENNReal.ofReal (lam⁻¹) * ENNReal.ofReal (lam / 4) = 1 := by
    rw [h4, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (inv_nonneg.2 hlam0.le))]
    rw [show (4 : ℝ) * lam⁻¹ * (lam / 4) = 1 by field_simp]
    exact ENNReal.ofReal_one
  have hY1 : ∀ (A : Set (Fin 6 → ℤ)) (_c _y x : Fin 6 → ℤ),
      Measurable fun ω : Bond → Bool => ENNReal.ofReal (lam ^ (-(ε / 2))) *
        (mergeRate L A (cluster ω x) / ENNReal.ofReal (Gr * χ)) := by
    intro A _c _y x
    exact (((meas_mergeRate_cluster L A x).div_const _)).const_mul _
  have hY2 : ∀ (A : Set (Fin 6 → ℤ)) (_c _y x : Fin 6 → ℤ),
      Measurable fun ω : Bond → Bool => ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)) *
        ENNReal.ofReal lam⁻¹ * (mergeRate L A (cluster ω x) / ENNReal.ofReal (Gr * χ)) ^ 2 := by
    intro A _c _y x
    exact ((((meas_mergeRate_cluster L A x).div_const _).pow_const 2)).const_mul _
  have key := bound_abstract Q hmono hadd hscal
    (fun A F => mergeRate L A F / ENNReal.ofReal (Gr * χ)) g (2 * s + 2)
    (ENNReal.ofReal (lam ^ (-(ε / 2)))) (ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)))
    (ENNReal.ofReal lam⁻¹) (ENNReal.ofReal (lam / 4))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun ω A F c y => pointwise_bound _ _ _ _ _ _ s
      (ENNReal.ofReal_pos.2 (inv_pos.2 hlam0)).ne' ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top hab hsplit)
    hY1 hY2
  refine key.trans ?_
  have e1 : ENNReal.ofReal (lam ^ (-(ε / 2))) * Q (fun _ A F _ _ => mergeRate L A F / ENNReal.ofReal (Gr * χ))
      ≤ ENNReal.ofReal (lam ^ (-(ε / 2))) * ENNReal.ofReal (6 * lam) := by gcongr
  have e2 : ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)) * ENNReal.ofReal lam⁻¹ *
      Q (fun _ A F _ _ => (mergeRate L A F / ENNReal.ofReal (Gr * χ)) ^ 2)
      ≤ ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)) * ENNReal.ofReal lam⁻¹ * ENNReal.ofReal C1 := by
    gcongr
  have e3 : ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)) * ENNReal.ofReal (lam / 4) *
      Q (fun ω A F c y => g ω A F c y ^ (2 * s + 2))
      ≤ ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)) * ENNReal.ofReal (lam / 4) *
        ENNReal.ofReal (C2 * lam ^ (-(2 : ℝ))) := by gcongr
  refine le_trans (add_le_add (add_le_add e1 e2) e3) (le_of_eq ?_)
  have n1 : ENNReal.ofReal (lam ^ (-(ε / 2))) * ENNReal.ofReal (6 * lam) =
      ENNReal.ofReal (6 * lam ^ (1 - ε / 2)) := by
    rw [← ENNReal.ofReal_mul p1]
    congr 1
    rw [← R1]; ring
  have n2 : ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)) * ENNReal.ofReal lam⁻¹ * ENNReal.ofReal C1 =
      ENNReal.ofReal (C1 * lam ^ ((s : ℝ) * ε / 2 - 1)) := by
    rw [← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← R2]; ring
  have n3 : ENNReal.ofReal (lam ^ ((s : ℝ) * ε / 2)) * ENNReal.ofReal (lam / 4) *
      ENNReal.ofReal (C2 * lam ^ (-(2 : ℝ))) =
      ENNReal.ofReal (C2 / 4 * lam ^ ((s : ℝ) * ε / 2 - 1)) := by
    rw [← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← R2, ← R3]; ring
  rw [n1, n2, n3, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem one_contact_weighted_polynomial_threshold_of_inputs
    (h_resolved_one_contact_polynomial_moments : ∀ (s j₁ j₂ j₃ j₄ : ℕ) (δ M c₀ : ℝ)
      (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
      ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let pair (f : Set Site → Set Site → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
              ENNReal.ofReal (G * χ ^ 2)
          let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                  ENNReal.ofReal (interaction L ((c : Site) - b)) *
                    ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
          let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
            let q := (pivotalDist ω c y : ℝ) /
              (clockScale L β * Real.sqrt (normalizedVolume L β F))
            ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
              (1 + finLift (shapeSpread L β) A) ^ j₂ *
              (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
          one (fun _ _ _ _ _ => 1) = 1 ∧
          (∀ f : Set Site → Set Site → ℝ≥0∞, one (fun _ A F _ _ => f A F) = pair f) ∧
          one (fun ω A F c y => g ω A F c y ^ s) ≤
            ENNReal.ofReal (C * (1 + flowTime L β) * G⁻¹ * flowB L β ^ (s * j₄)) ∧
          ENNReal.ofReal (C * (1 + flowTime L β) * G⁻¹ * flowB L β ^ (s * j₄)) ≤
            ENNReal.ofReal (C' * lam ^ (-(2 : ℝ))) ∧
          one (fun _ A F _ _ => Y A F) ≤ ENNReal.ofReal (6 * lam) ∧
          one (fun _ A F _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C)
    (ε : ℝ) (hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ) (s : ℕ) (hs : 4 / ε ≤ (s : ℝ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        one (fun ω A F c y => Y A F * g ω A F c y) ≤
          ENNReal.ofReal (6 * lam ^ (1 - ε / 2) + C * lam ^ ((s : ℝ) * ε / 2 - 1)) ∧
        ENNReal.ofReal (6 * lam ^ (1 - ε / 2) + C * lam ^ ((s : ℝ) * ε / 2 - 1)) ≤
          ENNReal.ofReal ((6 + C) * lam ^ (1 - ε / 2)) := by
  obtain ⟨C1, hC1, C2, hC2, L₀, hL₀⟩ :=
    h_resolved_one_contact_polynomial_moments (2 * s + 2) j₁ j₂ j₃ j₄ δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨C1 + C2 / 4, by positivity, max L₀ (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hTH β hβ hs' hT'
  have hL₁ : 1 ≤ L := le_trans (le_max_of_le_right (le_max_left _ _)) hL
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := le_trans (le_max_of_le_right (le_max_right _ _)) hL
  have hLL₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
  obtain ⟨hlam0, hlam1⟩ := Auxiliary242.lambda_le_one hL₁ hLc hTH hβ hs' hT'
  obtain ⟨-, -, hA3, hA4, hA5, hA6⟩ := hL₀ L hLL₀ T hTH β hβ hs' hT'
  intro Site G χ lam one Y g
  have hQg := hA3.trans hA4
  have hfin := final_bound L (flowG L β) (chiReal L β) (flowLambda L β) ε s hlam0 C1 C2 hC1 hC2
    (fun f => rootBracket L β (fun ω A => ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' y : F.val, f ω A F.val c y) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
    (fun f h hfh => one_mono L β _ f h hfh)
    (fun f h hf => one_add L β _ hβ f h hf)
    (fun k hk f => one_scal L β _ k hk f)
    g hA5 hA6 hQg
  refine ⟨hfin, ?_⟩
  have hsε : 4 ≤ (s : ℝ) * ε := (div_le_iff₀ hε).1 hs
  have hpow : flowLambda L β ^ ((s : ℝ) * ε / 2 - 1) ≤ flowLambda L β ^ (1 - ε / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1 (by linarith)
  apply ENNReal.ofReal_le_ofReal
  have hC : 0 ≤ C1 + C2 / 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow hC]

end Z6.Auxiliary531

end
