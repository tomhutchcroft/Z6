module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Model.Monotonicity
import Z6.Combinatorics.TreeWitnesses

/-!
# Free-box truncation

sec:foundations
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private noncomputable def boxConfig (n : ℕ) (ω : Bond → Bool) (e : Bond) : Bool :=
  open Classical in
  if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false

private theorem boxConfig_le (n : ℕ) (ω : Bond → Bool) : boxConfig n ω ≤ ω := by
  intro e
  simp only [boxConfig]
  split_ifs <;> simp

private theorem box_step (L n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool)
    (hmargin : ∀ i, |x i| + R + L ≤ (n : ℤ))
    (hrange : ∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1,
      ∀ i, |a i - b i| ≤ (L : ℤ))
    {a b : Fin 6 → ℤ} (ha : ∀ i, |a i - x i| ≤ (R : ℤ))
    (hab : TreeWitnesses.adj ω a b) : TreeWitnesses.adj (boxConfig n ω) a b := by
  obtain ⟨hne, hopen⟩ := hab
  have hdist (i : Fin 6) : |a i - b i| ≤ (L : ℤ) :=
    hrange ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ hopen
      a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b) i
  have hboxa0 (i : Fin 6) : |a i| ≤ |x i| + (R : ℤ) := by
    calc |a i| = |(a i - x i) + x i| := by congr 1; ring
      _ ≤ |a i - x i| + |x i| := abs_add_le _ _
      _ ≤ |x i| + (R : ℤ) := by have := ha i; omega
  have hboxa (i : Fin 6) : |a i| ≤ (n : ℤ) := by
    have := hboxa0 i
    have := hmargin i
    omega
  have hboxb (i : Fin 6) : |b i| ≤ (n : ℤ) := by
    calc |b i| = |(b i - a i) + a i| := by congr 1; ring
      _ ≤ |b i - a i| + |a i| := abs_add_le _ _
      _ ≤ (n : ℤ) := by
        rw [abs_sub_comm]
        have := hdist i
        have := hboxa0 i
        have := hmargin i
        omega
  have hbox : ∀ z ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)), ∀ i, |z i| ≤ (n : ℤ) := by
    intro z hz i
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hboxa i
    · exact hboxb i
  refine ⟨hne, ?_⟩
  simp [boxConfig, hbox, hopen]

private theorem box_step_inside (L n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool)
    (hmargin : ∀ i, |x i| + R + L ≤ (n : ℤ))
    {a b : Fin 6 → ℤ}
    (ha : ∀ i, |a i - x i| ≤ (R : ℤ))
    (hb : ∀ i, |b i - x i| ≤ (R : ℤ))
    (hab : TreeWitnesses.adj ω a b) : TreeWitnesses.adj (boxConfig n ω) a b := by
  obtain ⟨hne, hopen⟩ := hab
  have hcoord (y : Fin 6 → ℤ) (hy : ∀ i, |y i - x i| ≤ (R : ℤ))
      (i : Fin 6) : |y i| ≤ (n : ℤ) := by
    calc |y i| = |(y i - x i) + x i| := by congr 1; ring
      _ ≤ |y i - x i| + |x i| := abs_add_le _ _
      _ ≤ (n : ℤ) := by have := hy i; have := hmargin i; omega
  have hbox : ∀ z ∈ (s(a, b) : Sym2 (Fin 6 → ℤ)), ∀ i, |z i| ≤ (n : ℤ) := by
    intro z hz i
    rcases Sym2.mem_iff.mp hz with h | h
    · rw [h]
      exact hcoord a ha i
    · rw [h]
      exact hcoord b hb i
  refine ⟨hne, ?_⟩
  simp [boxConfig, hbox, hopen]

private theorem box_cluster_inside (L n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool)
    (hmargin : ∀ i, |x i| + R + L ≤ (n : ℤ))
    (hinside : ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) :
    cluster (boxConfig n ω) x = cluster ω x := by
  apply Set.Subset.antisymm (cluster_mono (boxConfig_le n ω) x)
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hay hab ih =>
    exact ih.tail (box_step_inside L n R x ω hmargin
      (hinside a hay) (hinside b (hay.tail hab)) hab)

private theorem exit_or_cluster {ω ω' : Bond → Bool} {x y : Fin 6 → ℤ}
    (S : Set (Fin 6 → ℤ))
    (hstep : ∀ a b, a ∈ S → TreeWitnesses.adj ω a b → TreeWitnesses.adj ω' a b)
    (hy : y ∈ cluster ω x) :
    (∃ z ∈ cluster ω' x, z ∉ S) ∨ y ∈ cluster ω' x := by
  induction hy with
  | refl => exact Or.inr Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    rcases ih with h | ha
    · exact Or.inl h
    · by_cases has : a ∈ S
      · exact Or.inr (ha.tail (hstep a b has hab))
      · exact Or.inl ⟨a, ha, has⟩

private theorem box_cluster_comparison (L n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool)
    (hmargin : ∀ i, |x i| + R + L ≤ (n : ℤ))
    (hrange : ∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1,
      ∀ i, |a i - b i| ≤ (L : ℤ)) :
    ((∃ y ∈ cluster (boxConfig n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
      (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|)) ∧
    ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
      cluster (boxConfig n ω) x = cluster ω x) := by
  let S : Set (Fin 6 → ℤ) := {y | ∀ i, |y i - x i| ≤ (R : ℤ)}
  have hstep : ∀ a b, a ∈ S → TreeWitnesses.adj ω a b →
      TreeWitnesses.adj (boxConfig n ω) a b := by
    intro a b ha hab
    exact box_step L n R x ω hmargin hrange ha hab
  have hsub := cluster_mono (boxConfig_le n ω) x
  constructor
  · constructor
    · rintro ⟨y, hy, i, hi⟩
      exact ⟨y, hsub hy, i, hi⟩
    · rintro ⟨y, hy, i, hi⟩
      rcases exit_or_cluster S hstep hy with ⟨z, hz, hzS⟩ | hy'
      · have hnot : ¬ ∀ j, |z j - x j| ≤ (R : ℤ) := hzS
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        exact ⟨z, hz, j, hj⟩
      · exact ⟨y, hy', i, hi⟩
  · intro hinside
    apply Set.Subset.antisymm hsub
    intro y hy
    rcases exit_or_cluster S hstep hy with ⟨z, hz, hzS⟩ | hy'
    · exact False.elim (hzS (hinside z (hsub hz)))
    · exact hy'

private theorem box_card (n : ℕ) :
    (Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))).card =
      (2 * n + 1) ^ 6 := by
  classical
  rw [Pi.Icc_eq, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_fin]
  have h : ((n : ℤ) + 1 + (n : ℤ)).toNat = 2 * n + 1 := by
    omega
  simp only [sub_neg_eq_add, h]

private theorem inner_box_eq (n m : ℕ) (hm : m ≤ n) :
    (Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))).filter
      (fun x => ∀ i, |x i| + (m : ℤ) ≤ (n : ℤ)) =
    Finset.Icc (fun _ : Fin 6 => -((n - m : ℕ) : ℤ))
      (fun _ => ((n - m : ℕ) : ℤ)) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨_, hx⟩
    constructor
    · intro i
      have hi := hx i
      have hn : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by omega
      rw [hn]
      have ha := le_abs_self (x i)
      have hb := neg_le_abs (x i)
      omega
    · intro i
      have hi := hx i
      have hn : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by omega
      rw [hn]
      have ha := le_abs_self (x i)
      have hb := neg_le_abs (x i)
      omega
  · rintro ⟨hlo, hhi⟩
    have hn : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by omega
    constructor
    · constructor
      · intro i
        have hi := hlo i
        rw [hn] at hi
        omega
      · intro i
        have hi := hhi i
        rw [hn] at hi
        omega
    · intro i
      have habs : |x i| ≤ ((n - m : ℕ) : ℤ) := abs_le.mpr ⟨hlo i, hhi i⟩
      rw [hn] at habs
      omega

private theorem boundary_ratio_eq (n m : ℕ) (hm : m ≤ n) :
    (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
      fun x => ¬ ∀ i, |x i| + (m : ℤ) ≤ (n : ℤ)).card : ℝ) /
        ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ) =
      1 - (1 - (2 * (m : ℝ)) / (2 * (n : ℝ) + 1)) ^ 6 := by
  classical
  let B := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))
  let P : (Fin 6 → ℤ) → Prop := fun x => ∀ i, |x i| + (m : ℤ) ≤ (n : ℤ)
  have hc := Finset.card_filter_add_card_filter_not (s := B) P
  have hgood : (B.filter P).card = (2 * (n - m) + 1) ^ 6 := by
    rw [inner_box_eq n m hm, box_card]
  have hbox : B.card = (2 * n + 1) ^ 6 := box_card n
  have hcR : ((B.filter (fun x => ¬ P x)).card : ℝ) +
      (2 * ((n - m : ℕ) : ℝ) + 1) ^ 6 = (2 * (n : ℝ) + 1) ^ 6 := by
    exact_mod_cast (show (B.filter (fun x => ¬ P x)).card +
      (2 * (n - m) + 1) ^ 6 = (2 * n + 1) ^ 6 from by omega)
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm
  have hd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hd6 : (2 * (n : ℝ) + 1) ^ 6 ≠ 0 := pow_ne_zero _ hd
  change ((B.filter (fun x => ¬ P x)).card : ℝ) / (B.card : ℝ) = _
  rw [hbox]
  push_cast
  rw [hcast] at hcR
  field_simp
  nlinarith [hcR]

private theorem boundary_ratio_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ =>
      (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
        fun x => ¬ ∀ i, |x i| + (m : ℤ) ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
      atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right _ _
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hsmall : Tendsto (fun n : ℕ => (2 * (m : ℝ)) / (2 * (n : ℝ) + 1))
      atTop (𝓝 0) := Filter.Tendsto.const_div_atTop hden _
  have hlim : Tendsto (fun n : ℕ =>
      1 - (1 - (2 * (m : ℝ)) / (2 * (n : ℝ) + 1)) ^ 6) atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub ((tendsto_const_nhds.sub hsmall).pow 6) using 1;
      norm_num
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (boundary_ratio_eq n m hn).symm

private theorem weighted_exit_tendsto (L k : ℕ) (β₂ : ℝ≥0)
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
      ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
        ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
      atTop (𝓝 0) := by
  classical
  let W (K : Set (Fin 6 → ℤ)) : ℝ≥0∞ := (K.encard : ℝ≥0∞) ^ k
  let E (R : ℕ) : Set (Set (Fin 6 → ℤ)) :=
    {K | ∃ y ∈ K, ∃ i, (R : ℤ) < |y i|}
  let F (R : ℕ) : Set (Fin 6 → ℤ) → ℝ≥0∞ := (E R).indicator W
  have hW : Measurable W := Bridge.measurable_coe_encard.pow_const k
  have hWmono : Monotone W := by
    intro A B hAB
    exact pow_le_pow_left₀ zero_le (ENat.toENNReal_le.2 (encard_le_encard hAB)) _
  have hE (R : ℕ) : MeasurableSet (E R) := by
    exact measurableSet_setOfPred.2 (Measurable.exists fun y =>
      (measurable_set_mem y).and measurable_const)
  have hF (R : ℕ) : Measurable (F R) := hW.indicator (hE R)
  have hFmono (R : ℕ) : Monotone (F R) := by
    intro A B hAB
    by_cases hA : A ∈ E R
    · have hB : B ∈ E R := by
        obtain ⟨y, hy, i, hi⟩ := hA
        exact ⟨y, hAB hy, i, hi⟩
      simpa [F, indicator_of_mem hA, indicator_of_mem hB] using hWmono hAB
    · simp [F, indicator_of_notMem hA]
  have hid (R : ℕ) (β : ℝ≥0) :
      ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β =
      ∫⁻ ω, F R (cluster ω 0) ∂percolationMeasure L β := by
    exact (lintegral_indicator (Bridge.measurable_cluster 0 (hE R)) _).symm
  have heq (R : ℕ) :
      (⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω, F R (cluster ω 0) ∂percolationMeasure L β) =
      ∫⁻ ω, F R (cluster ω 0) ∂percolationMeasure L β₂ := by
    exact le_antisymm
      (iSup₂_le fun _ h => lintegral_cluster_mono L h (hF R) (hFmono R))
      (le_iSup₂_of_le β₂ le_rfl le_rfl)
  simp_rw [hid, heq]
  have hfin : ∫⁻ ω, W (cluster ω 0) ∂percolationMeasure L β₂ < ⊤ :=
    lintegral_encard_pow_lt_top hβ₂ k
  have hfin1 : ∀ᵐ ω ∂percolationMeasure L β₂,
      (cluster ω 0).Finite := by
    have hm : Measurable (fun ω => ((cluster ω 0).encard : ℝ≥0∞)) :=
      Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)
    filter_upwards [ae_lt_top hm (by simpa only [pow_one] using (lintegral_encard_pow_lt_top hβ₂ 1).ne)] with ω hω
    have hh : (cluster ω 0).encard < ⊤ := ENat.toENNReal_lt_top.mp hω
    exact Set.encard_lt_top_iff.mp hh
  have hlim : ∀ᵐ ω ∂percolationMeasure L β₂,
      Tendsto (fun R : ℕ => F R (cluster ω 0)) atTop (𝓝 0) := by
    filter_upwards [hfin1] with ω hω
    have hev : ∀ᶠ R : ℕ in atTop, ∀ y ∈ cluster ω 0, ∀ i : Fin 6,
        ¬ (R : ℤ) < |y i| := by
      rw [hω.eventually_all]
      intro y hy
      rw [eventually_all]
      intro i
      filter_upwards [eventually_ge_atTop (Int.natAbs (y i))] with R hR
      exact not_lt.mpr (by simpa only [Int.natCast_natAbs] using (show (Int.natAbs (y i) : ℤ) ≤ R from by exact_mod_cast hR))
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with R hR
    have hnot : cluster ω 0 ∉ E R := by
      rintro ⟨y, hy, i, hi⟩
      exact (hR y hy i) hi
    simp [F, indicator_of_notMem hnot]
  simpa only [Function.comp_apply, lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence
      (μ := percolationMeasure L β₂) (f := fun _ => 0)
      (fun ω => W (cluster ω 0))
      (fun R => (hF R).comp (Bridge.measurable_cluster 0))
      (fun R => Eventually.of_forall fun ω => Set.indicator_le_self (E R) W (cluster ω 0))
      hfin.ne hlim

/-- The free-box truncation agrees with lattice exploration away from the boundary, the boundary
fraction vanishes, and discarded explorations have vanishing weighted mass on compact subcritical
intervals. -/
theorem box_truncation_of_inputs
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
        (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
          susceptibility L β ≤ ENNReal.ofReal C ∧
          (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
          (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
                ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
              ∂percolationMeasure L β) atTop (𝓝 0)))
    (L : ℕ) :
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)) := by
  have _hUI := h_subcritical_uniform_integrability
  refine ⟨?_, ?_, ?_⟩
  · intro n R x ω hmargin
    constructor
    · intro hrange
      exact (box_cluster_comparison L n R x ω hmargin hrange).1
    · intro hinside
      exact box_cluster_inside L n R x ω hmargin hinside
  · intro R
    simpa only [Nat.cast_add, add_assoc] using boundary_ratio_tendsto (R + L)
  · intro β₂ hβ₂ k
    exact weighted_exit_tendsto L k β₂ hβ₂

end Z6
