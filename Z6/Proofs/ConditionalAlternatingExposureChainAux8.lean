module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.ConditionalAlternatingExposureChainAux6
public import Z6.Proofs.ConditionalAlternatingExposureChainAux7

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-!
# Cell expansions and the two Harris steps of the identification bound

The cell expansion of exposure sums whose odd positions are clusters of the shared configuration
with coincidences allowed, the label decomposition of the coefficient of a product test, and the
two Harris steps: independent odd cells off the even union below odd cells of one configuration
there (even root), and independent even cells off the odd union below even cells of the
configuration of the odd clusters (odd root).
-/

@[expose] public section

namespace Z6
namespace Aux8X

variable {g : ContactGraph}

/-! ### Expansion with coincidences allowed -/

/-- Admissible tuples with coincidences of the odd shapes allowed. -/
def validN (g : ContactGraph) (E O : Set Site) (ω : Auxiliary164.Ex.Sample g) (A : Auxiliary164.Ex.Shapes g) :
    Prop :=
  (∀ i ∈ g.parityClass false, Auxiliary164.Ex.hit E (A i) (ω (some i))) ∧
  (∀ i ∈ g.parityClass true, Auxiliary164.Ex.hit O (A i) (ω none))

/-- The coordinate events of a cell tuple. -/
def sidesN (g : ContactGraph) (E O : Set Site) (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Option (Fin g.n) → Set Config
  | none => jointN g O A B
  | some i => if g.odd i = false then Auxiliary164.Ex.cell E (A i) (B i) else Set.univ

/-- The cell event of a tuple. -/
def atomN (g : ContactGraph) (E O : Set Site) (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Set (Auxiliary164.Ex.Sample g) :=
  Set.univ.pi (sidesN g E O A B)

theorem meas_atomN (E O : Set Site) (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    MeasurableSet (atomN g E O A B) := by
  apply MeasurableSet.univ_pi
  rintro (_ | i)
  · exact meas_joint g O A B
  · rw [sidesN]
    split_ifs
    · exact Auxiliary164.Ex.meas_cell _ _ _
    · exact MeasurableSet.univ

theorem mem_atomN (E O : Set Site) (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g)
    (ω : Auxiliary164.Ex.Sample g) :
    ω ∈ atomN g E O A B ↔ validN g E O ω A ∧
      ∀ i, Auxiliary164.Ex.records (A i) (B i) (Auxiliary164.Ex.effective g E O ω i) := by
  have parity (i : Fin g.n) (p : Bool) : i ∈ g.parityClass p ↔ g.odd i = p := by
    simp [ContactGraph.parityClass]
  constructor
  · intro h
    have ho : ω none ∈ jointN g O A B := h none (Set.mem_univ _)
    have he (i) (hi : i ∈ g.parityClass false) : ω (some i) ∈ Auxiliary164.Ex.cell E (A i) (B i) := by
      simpa only [sidesN, (parity i false).mp hi, ↓reduceIte] using h (some i) (Set.mem_univ _)
    refine ⟨⟨fun i hi => ((Auxiliary164.Ex.mem_cell _ _ _ _).mp (he i hi)).1,
      fun i hi => ((Auxiliary164.Ex.mem_cell _ _ _ _).mp (ho i hi)).1⟩, fun i => ?_⟩
    cases hi : g.odd i
    · simpa [Auxiliary164.Ex.effective, hi] using (he i ((parity i false).mpr hi)).2.2
    · simpa [Auxiliary164.Ex.effective, hi] using (ho i ((parity i true).mpr hi)).2.2
  · rintro ⟨⟨he, ho⟩, hr⟩ (_ | i) _
    · show ∀ i ∈ g.parityClass true, ω none ∈ Auxiliary164.Ex.cell O (A i) (B i)
      intro i hi
      refine (Auxiliary164.Ex.mem_cell _ _ _ _).mpr ⟨ho i hi, ?_⟩
      simpa [Auxiliary164.Ex.effective, (parity i true).mp hi] using hr i
    · show ω (some i) ∈ sidesN g E O A B (some i)
      rw [sidesN]
      split_ifs with hi
      · exact (Auxiliary164.Ex.mem_cell _ _ _ _).mpr ⟨he i ((parity i false).mpr hi),
          by simpa [Auxiliary164.Ex.effective, hi] using hr i⟩
      · exact Set.mem_univ _

variable {a : Fin g.n → ℕ}

theorem split_weightN (L : ℕ) (root : Fin g.n) (F : LabelledTest g a) (hF : Auxiliary164.Ex.Internal F)
    (E O : Set Site) (ω : Auxiliary164.Ex.Sample g) (A : Auxiliary164.Ex.Shapes g) :
    (if validN g E O ω A ∧ (0 : Site) ∈ A root then
      labelledWeight L g a F (Auxiliary164.Ex.effective g E O ω) A / ((A root).card : ℝ≥0∞) else 0) =
    ∑' B : Auxiliary164.Ex.Marks g, (atomN g E O A B).indicator
      (fun _ => Auxiliary164.Ex.coeff L root F A B) ω := by
  choose B hB using fun i => Auxiliary164.Ex.exists_records (A i) (Auxiliary164.Ex.effective g E O ω i)
  rw [tsum_eq_single B]
  · rw [Set.indicator_apply, mem_atomN, Auxiliary164.Ex.weight_eq L F hF _ A B hB]
    simp [Auxiliary164.Ex.coeff, hB, ite_and]
  · intro C hC
    apply Set.indicator_of_notMem
    intro h
    have hc := ((mem_atomN _ _ _ _ _).mp h).2
    apply hC
    funext i
    exact Finset.ext fun e => (hc i e).trans (hB i e).symm

theorem expandN (L : ℕ) (β : ℝ≥0) (root : Fin g.n) (F : LabelledTest g a)
    (hF : Auxiliary164.Ex.Internal F) (E O : Auxiliary164.Ex.Shapes g → Set Site)
    (law : Auxiliary164.Ex.Sample g → Auxiliary164.Ex.Shapes g → Prop)
    (η : Auxiliary164.Ex.Sample g → Auxiliary164.Ex.Shapes g → Fin g.n → Config)
    (hl : ∀ ω A, law ω A ↔ validN g (E A) (O A) ω A)
    (he : ∀ ω A, η ω A = Auxiliary164.Ex.effective g (E A) (O A) ω) :
    exposureSum L β g root law η a F =
      ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Auxiliary164.Ex.coeff L root F A B *
        (percolationMeasure L β (jointN g (O A) A B) *
          ∏ i, (if g.odd i = false then percolationMeasure L β (Auxiliary164.Ex.cell (E A) (A i) (B i))
            else 1)) := by
  let f := fun (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) =>
    (atomN g (E A) (O A) A B).indicator (fun _ => Auxiliary164.Ex.coeff L root F A B)
  have hm (A B) : Measurable (f A B) := measurable_const.indicator (meas_atomN _ _ _ _)
  calc
    _ = ∫⁻ ω, ∑' A, ∑' B, f A B ω ∂Auxiliary164.Ex.lawMeasure g L β := by
      unfold exposureSum
      apply lintegral_congr
      intro ω
      apply tsum_congr
      intro A
      simp only [hl, he]
      exact split_weightN L root F hF _ _ ω A
    _ = _ := by
      rw [lintegral_tsum fun A => (Measurable.tsum (hm A)).aemeasurable]
      apply tsum_congr
      intro A
      rw [lintegral_tsum fun B => (hm A B).aemeasurable]
      apply tsum_congr
      intro B
      rw [lintegral_indicator_const (meas_atomN _ _ _ _)]
      congr 1
      rw [Auxiliary164.Ex.lawMeasure, atomN, Measure.pi_pi, Fintype.prod_option]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [sidesN]
      split_ifs <;> simp

/-! ### Label decomposition -/

theorem swap4 {α β γ δ : Type*} (F : α → β → γ → δ → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, ∑' d, F a b c d = ∑' c, ∑' d, ∑' a, ∑' b, F a b c d := by
  calc ∑' a, ∑' b, ∑' c, ∑' d, F a b c d = ∑' a, ∑' c, ∑' d, ∑' b, F a b c d :=
        tsum_congr fun a => by
          rw [tsum_comm]
          exact tsum_congr fun c => tsum_comm
    _ = _ := by
        rw [tsum_comm]
        exact tsum_congr fun c => tsum_comm

/-- On a cycle or a path, a position other than a given one has a contact. -/
theorem exists_contact
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (i j : Fin g.n) (hij : i ≠ j) : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i := by
  rcases hg with ⟨k, rfl⟩ | ⟨r, c, rfl⟩
  · exact ⟨i, Or.inl rfl⟩
  · by_cases hi : i.val < r
    · exact ⟨⟨i.val, hi⟩, Or.inl (Fin.ext rfl)⟩
    · have hjr : j.val < r := by
        have h1 := j.2
        have h2 := i.2
        have h3 : i.val ≠ j.val := fun h => hij (Fin.ext h)
        change j.val < r + 1 at h1
        change i.val < r + 1 at h2
        omega
      refine ⟨⟨r - 1, (by change r - 1 < r; omega)⟩, Or.inr (Fin.ext ?_)⟩
      have h2 := i.2
      change i.val < r + 1 at h2
      change r - 1 + 1 = i.val
      omega

/-- A label point of position `i`. -/
noncomputable def lab (g : ContactGraph) (ℓ : Fin g.m → Site × Site) (i : Fin g.n) : Site :=
  if h : ∃ e, (g.ends e).1 = i then (ℓ h.choose).1
  else if h' : ∃ e, (g.ends e).2 = i then (ℓ h'.choose).2 else 0

/-- The label-free part of the weight. -/
noncomputable def Kw (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) : ℝ≥0∞ :=
  b (ℓ, v) * ∏ e, ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))

/-- The root weight. -/
noncomputable def Rt (A : Finset Site) : ℝ≥0∞ :=
  if (0 : Site) ∈ A then ((A.card : ℝ≥0∞))⁻¹ else 0

/-- The one-position weight. -/
noncomputable def Ψw (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) (i : Fin g.n)
    (A : Finset Site) (C : Finset Bond) : ℝ≥0∞ :=
  (∏ e ∈ Finset.univ.filter (fun e => (g.ends e).1 = i), if (ℓ e).1 ∈ A then 1 else 0) *
    (∏ e ∈ Finset.univ.filter (fun e => (g.ends e).2 = i), if (ℓ e).2 ∈ A then 1 else 0) *
    (∏ s, if v i s ∈ A then 1 else 0) *
    (if flowLambda L β ^ γ ≤ normalizedVolume L β (A : Set Site) then 1 else 0) *
    f i (ℓ, v) (A, {e : Bond | decide (e ∈ C) = true ∧ ∀ x ∈ e.1, x ∈ A})

theorem ind_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ≥0∞) else 0) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp [hp]

theorem Ψw_mono (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l)) (ℓ : Fin g.m → Site × Site)
    (v : (i : Fin g.n) → Fin (a i) → Site) (i : Fin g.n) (A A' : Finset Site)
    (C C' : Finset Bond) (hA : A ⊆ A') (hC : C ⊆ C') :
    Ψw L β γ g a f ℓ v i A C ≤ Ψw L β γ g a f ℓ v i A' C' := by
  unfold Ψw
  have hv : normalizedVolume L β (A : Set Site) ≤ normalizedVolume L β (A' : Set Site) := by
    unfold normalizedVolume
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_ ?_) ?_
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact ENNReal.coe_ne_top
    · exact_mod_cast Set.encard_le_encard (Finset.coe_subset.mpr hA)
    · unfold zetaReal
      exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' ?_ ?_) ?_) ?_) ?_
  · exact Finset.prod_le_prod fun e _ => ind_mono fun h => hA h
  · exact Finset.prod_le_prod fun e _ => ind_mono fun h => hA h
  · exact Finset.prod_le_prod fun s _ => ind_mono fun h => hA h
  · exact ind_mono fun h => h.trans hv
  · refine hf i (ℓ, v) ⟨hA, fun e he => ⟨?_, fun x hx => hA (he.2 x hx)⟩⟩
    have := he.1
    simp only [decide_eq_true_eq] at this ⊢
    exact hC this

theorem Ψw_pin (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) (i : Fin g.n)
    (hex : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) (A : Finset Site) (C : Finset Bond)
    (hne : Ψw L β γ g a f ℓ v i A C ≠ 0) : lab g ℓ i ∈ A := by
  unfold lab
  split_ifs with h1 h2
  · by_contra hc
    apply hne
    unfold Ψw
    rw [Finset.prod_eq_zero (i := h1.choose)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.choose_spec⟩) (by simp [hc])]
    simp
  · by_contra hc
    apply hne
    unfold Ψw
    rw [Finset.prod_eq_zero (s := Finset.univ.filter (fun e => (g.ends e).2 = i))
      (i := h2.choose) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.choose_spec⟩) (by simp [hc])]
    simp
  · exfalso
    obtain ⟨e, he | he⟩ := hex
    · exact h1 ⟨e, he⟩
    · exact h2 ⟨e, he⟩

/-- The product test under the cutoff. -/
noncomputable abbrev cutT (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (γ : ℝ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞) :
    LabelledTest g a :=
  withCutoff L β g a γ fun η A ℓ v => b (ℓ, v) *
    ∏ i, f i (ℓ, v) (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})

theorem coeff_decomp (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (root : Fin g.n)
    (a : Fin g.n → ℕ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Auxiliary164.Ex.coeff L root (cutT L β g a γ b f) A B =
      ∑' ℓ, ∑' v, Kw L g a b ℓ v * (Rt (A root) * ∏ i, Ψw L β γ g a f ℓ v i (A i) (B i)) := by
  unfold Auxiliary164.Ex.coeff labelledWeight
  split_ifs with h0
  · rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun v => ?_
    have e1 : (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) =
        (∏ e, ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
          ((∏ e, if (ℓ e).1 ∈ A (g.ends e).1 then (1 : ℝ≥0∞) else 0) *
            ∏ e, if (ℓ e).2 ∈ A (g.ends e).2 then (1 : ℝ≥0∞) else 0) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases h1 : (ℓ e).1 ∈ A (g.ends e).1 <;> by_cases h2 : (ℓ e).2 ∈ A (g.ends e).2 <;>
        simp [h1, h2]
    have e2 : (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 then (1 : ℝ≥0∞) else 0) =
        ∏ i, ∏ e ∈ Finset.univ.filter (fun e => (g.ends e).1 = i),
          if (ℓ e).1 ∈ A i then (1 : ℝ≥0∞) else 0 := by
      rw [← Finset.prod_fiberwise Finset.univ (fun e => (g.ends e).1)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.1 he).2]
    have e3 : (∏ e, if (ℓ e).2 ∈ A (g.ends e).2 then (1 : ℝ≥0∞) else 0) =
        ∏ i, ∏ e ∈ Finset.univ.filter (fun e => (g.ends e).2 = i),
          if (ℓ e).2 ∈ A i then (1 : ℝ≥0∞) else 0 := by
      rw [← Finset.prod_fiberwise Finset.univ (fun e => (g.ends e).2)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.1 he).2]
    rw [e1, e2, e3]
    simp only [Ψw, Kw, Rt, h0, ↓reduceIte, Finset.prod_mul_distrib, withCutoff, cutoffWeight,
      Auxiliary164.Ex.readMarks]
    ring
  · simp [Rt, h0]

/-- The cell sum of a product test, label by label. -/
theorem sum_decomp (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (root : Fin g.n)
    (a : Fin g.n → ℕ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (M : Auxiliary164.Ex.Shapes g → Auxiliary164.Ex.Marks g → ℝ≥0∞) :
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
        Auxiliary164.Ex.coeff L root (cutT L β g a γ b f) A B * M A B =
      ∑' ℓ, ∑' v, Kw L g a b ℓ v * ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
        Rt (A root) * (∏ i, Ψw L β γ g a f ℓ v i (A i) (B i)) * M A B := by
  calc _ = ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, ∑' ℓ, ∑' v, Kw L g a b ℓ v *
        (Rt (A root) * (∏ i, Ψw L β γ g a f ℓ v i (A i) (B i)) * M A B) := by
        refine tsum_congr fun A => tsum_congr fun B => ?_
        rw [coeff_decomp, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun ℓ => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun v => ?_
        ring
    _ = _ := by
        rw [swap4]
        refine tsum_congr fun ℓ => tsum_congr fun v => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun A => ?_
        rw [← ENNReal.tsum_mul_left]

theorem coeff_mono (L : ℕ) (root : Fin g.n)
    {H H' : LabelledTest g a} (h : ∀ η A ℓ v, H η A ℓ v ≤ H' η A ℓ v)
    (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Auxiliary164.Ex.coeff L root H A B ≤ Auxiliary164.Ex.coeff L root H' A B := by
  unfold Auxiliary164.Ex.coeff
  split_ifs
  · apply ENNReal.div_le_div_right
    unfold labelledWeight
    exact tsum_le_tsum fun ℓ => tsum_le_tsum fun v => mul_le_mul_right (h _ _ _ _) _
  · exact le_rfl

/-! ### The two Harris steps -/

/-- The indicator that two odd shapes coincide. -/
noncomputable def nonInj (g : ContactGraph) (A : Auxiliary164.Ex.Shapes g) : ℝ≥0∞ :=
  if Set.InjOn A (g.parityClass true : Set (Fin g.n)) then 0 else 1

theorem nonInj_congr {A A' : Auxiliary164.Ex.Shapes g} (h : ∀ i, g.odd i = true → A i = A' i) :
    nonInj g A = nonInj g A' := by
  have : Set.InjOn A (g.parityClass true : Set (Fin g.n)) ↔
      Set.InjOn A' (g.parityClass true : Set (Fin g.n)) := by
    rw [Auxiliary164.Ex.inj, Auxiliary164.Ex.inj]
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hi =>
      forall_congr' fun hj => ?_
    rw [h i hi, h j hj]
  unfold nonInj
  exact if_congr this rfl rfl

theorem Upar_odd (A : Auxiliary164.Ex.Shapes g) : Upar g.odd A = g.oddUnion A := rfl

theorem Upar_even (A : Auxiliary164.Ex.Shapes g) : Upar (fun i => !g.odd i) A = g.evenUnion A := by
  unfold Upar ContactGraph.evenUnion
  congr 1

/-- Even independent cells off the odd union below even cells of the configuration of the odd
clusters, odd root, at the cell level. -/
theorem harris_even (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (hroot : g.odd root = true)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l)) :
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
      Auxiliary164.Ex.coeff L root (cutT L β g a γ b f) A B * (nonInj g A *
        (percolationMeasure L β (jointN g Set.univ A B) *
          ∏ i, (if g.odd i = false then percolationMeasure L β
            (Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)) else 1))) ≤
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
      Auxiliary164.Ex.coeff L root (cutT L β g a γ b f) A B * (nonInj g A *
        percolationMeasure L β {ω | ω ∈ jointN g Set.univ A B ∧ ∀ i, g.odd i = false →
          ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)}) := by
  rw [sum_decomp, sum_decomp]
  refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => mul_le_mul_right ?_ _
  have key := main_labels L β hβ g.odd (Ψw L β γ g a f ℓ v) (fun A => Rt (A root) * nonInj g A)
    (fun A A' h => congrArg₂ (· * ·) (congrArg Rt (h root hroot)) (nonInj_congr h))
    (fun A B => jointN g Set.univ A B) (fun A A' B B' h => joint_congr _ h)
    (fun A B => meas_joint g _ A B) (fun A B => joint_det A B) (lab g ℓ)
    (fun i _ A A' C C' hA hC => Ψw_mono L β γ g a f hf ℓ v i A A' C C' hA hC)
    (fun i hi A C hne => Ψw_pin L β γ g a f ℓ v i
      (exists_contact hg i root fun h => by rw [h, hroot] at hi; exact Bool.noConfusion hi) A C hne)
  simp only [Upar_odd] at key
  refine (Eq.le ?_).trans (key.trans (Eq.le ?_))
  · exact tsum_congr fun A => tsum_congr fun B => by ring
  · exact tsum_congr fun A => tsum_congr fun B => by ring

/-- Odd independent cells off the even union below odd cells of one configuration there, even
root, at the cell level. -/
theorem harris_odd (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (hroot : g.odd root = false)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l)) :
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
      Auxiliary164.Ex.coeff L root (cutT L β g a γ b f) A B *
        ∏ i, percolationMeasure L β (Auxiliary164.Ex.cell
          (if g.odd i then Set.univ \ (g.evenUnion A : Set Site) else Set.univ) (A i) (B i)) ≤
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
      Auxiliary164.Ex.coeff L root (cutT L β g a γ b f) A B *
        (percolationMeasure L β (jointN g (Set.univ \ (g.evenUnion A : Set Site)) A B) *
          ∏ i, (if g.odd i = false then percolationMeasure L β
            (Auxiliary164.Ex.cell Set.univ (A i) (B i)) else 1)) := by
  rw [sum_decomp, sum_decomp]
  refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => mul_le_mul_right ?_ _
  let μ := percolationMeasure L β
  let Ψ' : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞ := fun i x y =>
    Ψw L β γ g a f ℓ v i x y * (if g.odd i = false then μ (Auxiliary164.Ex.cell Set.univ x y) else 1)
  have key := main_labels L β hβ (fun i => !g.odd i) Ψ' (fun A => Rt (A root))
    (fun A A' h => congrArg Rt (h root (by simp [hroot])))
    (fun _ _ => Set.univ) (fun _ _ _ _ _ => rfl) (fun _ _ => MeasurableSet.univ)
    (fun _ _ _ _ _ => Iff.rfl) (lab g ℓ)
    (fun i hi A A' C C' hA hC => by
      have hi' : g.odd i = true := by simpa using hi
      simp only [Ψ', hi', Bool.true_eq_false, ↓reduceIte, mul_one]
      exact Ψw_mono L β γ g a f hf ℓ v i A A' C C' hA hC)
    (fun i hi A C hne => by
      have hi' : g.odd i = true := by simpa using hi
      simp only [Ψ', hi', Bool.true_eq_false, ↓reduceIte, mul_one] at hne
      exact Ψw_pin L β γ g a f ℓ v i
        (exists_contact hg i root fun h => by rw [h, hroot] at hi'; exact Bool.noConfusion hi')
        A C hne)
  simp only [Upar_even, measure_univ, one_mul, Set.mem_univ, true_and] at key
  have hpar : ∀ i, ((!g.odd i) = false) ↔ g.odd i = true := by simp
  simp only [hpar] at key
  have hprod : ∀ (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g),
      ∏ i, Ψ' i (A i) (B i) = (∏ i, Ψw L β γ g a f ℓ v i (A i) (B i)) *
        ∏ i, (if g.odd i = false then μ (Auxiliary164.Ex.cell Set.univ (A i) (B i)) else 1) :=
    fun A B => Finset.prod_mul_distrib
  have hJ : ∀ (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g),
      jointN g (Set.univ \ (g.evenUnion A : Set Site)) A B = {ω | ∀ i, g.odd i = true →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.evenUnion A : Set Site)) (A i) (B i)} := by
    intro A B
    ext ω
    simp only [jointN, Set.mem_ofPred_eq, mem_parity]
  have hdom : ∀ (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g),
      ∏ i, μ (Auxiliary164.Ex.cell (if g.odd i then Set.univ \ (g.evenUnion A : Set Site)
        else Set.univ) (A i) (B i)) =
      (∏ i, (if g.odd i = false then μ (Auxiliary164.Ex.cell Set.univ (A i) (B i)) else 1)) *
        ∏ i, (if g.odd i = true then μ (Auxiliary164.Ex.cell (Set.univ \ (g.evenUnion A : Set Site))
          (A i) (B i)) else 1) := by
    intro A B
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases g.odd i <;> simp
  simp only [hprod] at key
  refine (Eq.le ?_).trans (key.trans (Eq.le ?_))
  · refine tsum_congr fun A => tsum_congr fun B => ?_
    rw [hdom]
    ring
  · refine tsum_congr fun A => tsum_congr fun B => ?_
    rw [hJ]
    ring

end Aux8X
end Z6
