module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.External.Russo
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.TwoPointDerivPivotalAux

/-!
# Russo's formula with a fixed allowed bond set

clk:thinning
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary640

open Classical Auxiliary817
noncomputable section

abbrev Config := Bond → Bool

def mask (E : Set Bond) (ω : Config) : Config :=
  fun e => if e ∈ E then ω e else false

def conn (E : Set Bond) (x : (Fin 6 → ℤ)) : Set Config :=
  {ω | x ∈ cluster (mask E ω) 0}

def pivotal (E : Set Bond) (x : (Fin 6 → ℤ)) (e : Bond) : Set Config :=
  PivotalEvent (conn E x) e ∩ {ω | ω e = false}

private theorem mask_mono (E : Set Bond) : Monotone (mask E) := by
  intro ω η h e
  by_cases he : e ∈ E <;> simp [mask, he, h e]

private theorem mask_le (E : Set Bond) (ω : Config) : mask E ω ≤ ω := by
  intro e
  by_cases he : e ∈ E <;> simp [mask, he]

theorem mask_update (E : Set Bond) (ω : Config) {e : Bond} (he : e ∈ E) (t : Bool) :
    mask E (Function.update ω e t) = Function.update (mask E ω) e t := by
  funext f
  by_cases hf : f = e
  · subst f
    simp [mask, he]
  · simp [mask, Function.update_of_ne hf]

private theorem mask_update_out (E : Set Bond) (ω : Config) {e : Bond} (he : e ∉ E) (t : Bool) :
    mask E (Function.update ω e t) = mask E ω := by
  funext f
  by_cases hf : f = e
  · subst f
    simp [mask, he]
  · simp [mask, Function.update_of_ne hf]

theorem pivotal_out {E : Set Bond} (x : (Fin 6 → ℤ)) {e : Bond} (he : e ∉ E) :
    pivotal E x e = ∅ := by
  ext ω
  simp [pivotal, PivotalEvent, conn, mask_update_out E ω he]

private theorem pivotal_in {E : Set Bond} (x : (Fin 6 → ℤ)) {e : Bond} (he : e ∈ E) :
    pivotal E x e = mask E ⁻¹' Pv x e := by
  ext ω
  simp [pivotal, PivotalEvent, conn, mask_update E ω he, mask, he]

private def trim (E : Set Bond) (n : ℕ) : Set Bond :=
  E ∩ {e | InBox n e}

private theorem trim_finite (E : Set Bond) (n : ℕ) : (trim E n).Finite :=
  (inBox_finite n).subset fun _ h => h.2

private theorem trim_mask (E : Set Bond) (n : ℕ) (ω : Config) :
    mask (trim E n) ω = tr n (mask E ω) := by
  funext e
  by_cases he : e ∈ E <;> by_cases hb : InBox n e <;> simp [trim, tr, mask, he, hb]

private theorem trim_pivotal {E : Set Bond} {n : ℕ} (x : (Fin 6 → ℤ)) {e : Bond} (he : e ∈ E) :
    pivotal (trim E n) x e = mask E ⁻¹' Pn n x e := by
  ext ω
  simp [pivotal, PivotalEvent, conn, trim_mask, mask_update E ω he, mask, he]

private theorem pivotal_sub_D (E : Set Bond) (x a b : (Fin 6 → ℤ)) (h : ¬ (s(a,b)).IsDiag) :
    pivotal E x ⟨s(a,b),h⟩ ⊆ D x a b ∪ D x b a := by
  by_cases he : (⟨s(a,b),h⟩ : Bond) ∈ E
  · rw [pivotal_in x he]
    intro ω hω
    rcases pv_sub_D (x := x) a b h hω with h | h
    · exact Or.inl (D_mono (mask_le E ω) h)
    · exact Or.inr (D_mono (mask_le E ω) h)
  · rw [pivotal_out x he]
    exact empty_subset _

private theorem pivotal_diff (E : Set Bond) (n : ℕ) (x : (Fin 6 → ℤ)) (e : Bond)
    {μ : Measure Config} [IsFiniteMeasure μ] {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h0 : μ.real (Bad0 n) ≤ ρ) (hx : μ.real (Badx n x) ≤ ρ) :
    |μ.real (pivotal (trim E n) x e) - μ.real (pivotal E x e)| ≤ 2 * ρ := by
  by_cases he : e ∈ E
  · rw [trim_pivotal x he, pivotal_in x he]
    have hb0 : mask E ⁻¹' Bad0 n ⊆ Bad0 n := fun ω ⟨y, hy, hi⟩ =>
      ⟨y, cluster_mono (mask_le E ω) 0 hy, hi⟩
    have hbx : mask E ⁻¹' Badx n x ⊆ Badx n x := fun ω ⟨y, hy, hi⟩ =>
      ⟨y, cluster_mono (mask_le E ω) x hy, hi⟩
    have h₁ : mask E ⁻¹' Pn n x e ⊆ (mask E ⁻¹' Pv x e) ∪ Bad0 n := by
      intro ω h
      exact (pn_sub_pv n x e h).imp id (fun h => hb0 h)
    have h₂ : mask E ⁻¹' Pv x e ⊆ (mask E ⁻¹' Pn n x e) ∪ Bad0 n ∪ Badx n x := by
      intro ω h
      exact (pv_sub_pn n x e h).imp (fun hh => hh.imp id (fun hb => hb0 hb)) (fun hb => hbx hb)
    have ha := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)
    have hb := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
    have hc := measureReal_union_le (μ := μ) (mask E ⁻¹' Pn n x e) (Bad0 n)
    rw [abs_le]
    constructor <;> linarith
  · have he' : e ∉ trim E n := fun h => he h.1
    rw [pivotal_out x he, pivotal_out x he']
    simpa using hρ

private def f (L : ℕ) (E : Set Bond) (x : (Fin 6 → ℤ)) (t : ℝ) :=
  (percolationMeasure L t.toNNReal).real (conn E x)

private def g (L : ℕ) (E : Set Bond) (x : (Fin 6 → ℤ)) (t : ℝ) :=
  ∑' e : Bond, bondRate L e * (percolationMeasure L t.toNNReal).real (pivotal E x e)

private theorem finite_deriv (L : ℕ) (E : Set Bond) (hE : E.Finite) (x : (Fin 6 → ℤ))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (f L E x) (g L E x t) (Ici 0) t := by
  have hdep (ω η : Config) (h : ∀ e ∈ hE.toFinset, ω e = η e) : ω ∈ conn E x ↔ η ∈ conn E x := by
    have heq : mask E ω = mask E η := by
      funext e
      by_cases he : e ∈ E
      · simpa [mask, he] using h e (hE.mem_toFinset.2 he)
      · simp [mask, he]
    simp only [conn, Set.mem_ofPred_eq, heq]
  have hd := percolationMeasure_russo L hE.toFinset ht
    (fun ω η h hc => cluster_mono (mask_mono E h) 0 hc) hdep
  rw [g, tsum_eq_sum (s := hE.toFinset)]
  · exact hd
  · intro e he
    rw [pivotal_out x (fun h => he (hE.mem_toFinset.2 h))]
    simp

private theorem trim_limit (L : ℕ) (E : Set Bond) (x : (Fin 6 → ℤ)) (N : ℕ) (t : ℝ) :
    Tendsto (fun n : ℕ => f L (trim E (n + N)) x t) atTop (𝓝 (f L E x t)) := by
  let S (n : ℕ) := conn (trim E (n + N)) x
  have hS : Monotone S := by
    intro n m h ω hw
    change x ∈ cluster (mask (trim E (n + N)) ω) 0 at hw
    change x ∈ cluster (mask (trim E (m + N)) ω) 0
    rw [trim_mask] at hw ⊢
    exact cluster_mono (tr_mono_nat (Nat.add_le_add_right h N) (mask E ω)) 0 hw
  have hu : ⋃ n, S n = conn E x := by
    ext ω
    simp only [S, conn, Set.mem_iUnion, Set.mem_ofPred_eq, trim_mask]
    constructor
    · rintro ⟨n, hn⟩
      exact cluster_mono (tr_le _ _) 0 hn
    · intro h
      obtain ⟨n, hn⟩ := exists_tr_of_mem h
      exact ⟨n, cluster_mono (tr_mono_nat (Nat.le_add_right n N) _) 0 hn⟩
  have h := tendsto_measure_iUnion_atTop (μ := percolationMeasure L t.toNNReal) hS
  rw [hu] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

private theorem uniform_g (E : Set Bond) {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (x : (Fin 6 → ℤ)) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h3 : ∀ β : ℝ≥0, β ≤ γ → ∀ n : ℕ,
      percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))
    (N0 : ℕ) (hN0 : ∀ i, |x i| ≤ (N0 : ℤ)) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ b : ℝ, 0 ≤ b → b ≤ γ →
      |g L (trim E (m + N0)) x b - g L E x b| ≤ ε := by
  intro ε hε
  have hM := summable_Mfun hL hγ x
  set Mr : Bond → ℝ := fun e => (Mfun L γ x e).toReal with hMr
  have hev : ∀ᶠ s : Finset Bond in atTop, (∑' e, Mr e) - ε / 2 < ∑ e ∈ s, Mr e :=
    hM.hasSum.eventually (lt_mem_nhds (by linarith))
  obtain ⟨S, hS⟩ := hev.exists
  set Js : ℝ := ∑ e ∈ S, bondRate L e with hJs
  have hJs0 : 0 ≤ Js := Finset.sum_nonneg fun e _ => bondRate_nonneg L e
  have hρ0 : Tendsto (fun m : ℕ => C * Real.exp (-(c * m))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => c * (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa using h2.const_mul C
  have hpos : 0 < ε / (4 * (Js + 1)) := by positivity
  obtain ⟨M, hM'⟩ := eventually_atTop.1 (hρ0.eventually (gt_mem_nhds hpos))
  refine ⟨M, fun m hm b hb0 hbγ => ?_⟩
  have hb' : b.toNNReal ≤ γ := Real.toNNReal_le_iff_le_coe.2 hbγ
  set μ := percolationMeasure L b.toNNReal with hμ
  set ρ : ℝ := C * Real.exp (-(c * m)) with hρ
  have hρlt : ρ < ε / (4 * (Js + 1)) := hM' m hm
  have hρ0' : 0 ≤ ρ := mul_nonneg hC (Real.exp_pos _).le
  obtain ⟨t0, tx⟩ := real_bound_of_tail L hc hC h3 x N0 hN0 hb' m
  have hQn (e : Bond) : 0 ≤ bondRate L e * μ.real (pivotal (trim E (m + N0)) x e) ∧
      bondRate L e * μ.real (pivotal (trim E (m + N0)) x e) ≤ Mr e :=
    ⟨mul_nonneg (bondRate_nonneg L e) ENNReal.toReal_nonneg,
      term_le L hb' x (pivotal (trim E (m + N0)) x) (pivotal_sub_D (trim E (m + N0)) x) e⟩
  have hQ (e : Bond) : 0 ≤ bondRate L e * μ.real (pivotal E x e) ∧
      bondRate L e * μ.real (pivotal E x e) ≤ Mr e :=
    ⟨mul_nonneg (bondRate_nonneg L e) ENNReal.toReal_nonneg,
      term_le L hb' x (pivotal E x) (pivotal_sub_D E x) e⟩
  have hsQn : Summable (fun e => bondRate L e * μ.real (pivotal (trim E (m + N0)) x e)) :=
    Summable.of_nonneg_of_le (fun e => (hQn e).1) (fun e => (hQn e).2) hM
  have hsQ : Summable (fun e => bondRate L e * μ.real (pivotal E x e)) :=
    Summable.of_nonneg_of_le (fun e => (hQ e).1) (fun e => (hQ e).2) hM
  have hdiff : g L (trim E (m + N0)) x b - g L E x b = ∑' e, (bondRate L e * μ.real (pivotal (trim E (m + N0)) x e) -
      bondRate L e * μ.real (pivotal E x e)) := by
    unfold g
    rw [← hsQn.tsum_sub hsQ]
  set w : Bond → ℝ := fun e => if e ∈ S then bondRate L e * (2 * ρ) else Mr e with hw
  have hwS : Summable (fun e => w e - Mr e) :=
    summable_of_ne_finset_zero (s := S) (fun e he => by simp [hw, he])
  have hwsum : Summable w := (hwS.add hM).congr (fun e => sub_add_cancel _ _)
  have hwt : ∑' e, w e = (∑ e ∈ S, (w e - Mr e)) + ∑' e, Mr e := by
    have h1 : ∑' e, w e = ∑' e, ((w e - Mr e) + Mr e) := by simp
    rw [h1, hwS.tsum_add hM, tsum_eq_sum (s := S) (fun e he => by simp [hw, he])]
  have hwS2 : ∑ e ∈ S, (w e - Mr e) = 2 * ρ * Js - ∑ e ∈ S, Mr e := by
    rw [Finset.sum_sub_distrib, hJs, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    simp [hw, he]
    ring
  have hbound : ‖∑' e, (bondRate L e * μ.real (pivotal (trim E (m + N0)) x e) -
      bondRate L e * μ.real (pivotal E x e))‖ ≤ ∑' e, w e := by
    refine tsum_of_norm_bounded hwsum.hasSum fun e => ?_
    rw [Real.norm_eq_abs]
    by_cases he : e ∈ S
    · simp only [hw, he, ite_true]
      rw [← mul_sub, abs_mul, abs_of_nonneg (bondRate_nonneg L e)]
      exact mul_le_mul_of_nonneg_left (pivotal_diff E (m + N0) x e hρ0' t0 tx) (bondRate_nonneg L e)
    · simp only [hw, he, ite_false]
      rw [abs_le]
      constructor <;> linarith [(hQn e).1, (hQn e).2, (hQ e).1, (hQ e).2]
  have hfin : 2 * ρ * Js ≤ ε / 2 := by
    have h1 : ρ * (4 * (Js + 1)) < ε := (lt_div_iff₀ (by positivity)).1 hρlt
    nlinarith
  rw [hdiff, ← Real.norm_eq_abs]
  refine hbound.trans ?_
  rw [hwt, hwS2]
  linarith

theorem masked_deriv {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} {E : Set Bond}
    (hE : E.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L) (x : (Fin 6 → ℤ)) :
    HasDerivWithinAt (fun b : ℝ => (percolationMeasure L b.toNNReal).real (conn E x))
      (∑' e : Bond, bondRate L e * (percolationMeasure L β).real (pivotal E x e))
      (Ici 0) (β : ℝ) := by
  have h : HasDerivWithinAt (f L E x) (g L E x β) (Ici 0) (β : ℝ) := by
    rcases hE with hf | hs
    · exact finite_deriv L E hf x β.2
    · obtain ⟨γ, hβγ, hγ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
      have hβγ' : (β : ℝ) < (γ : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hβγ)
      obtain ⟨⟨c, hc, C, hC⟩, -, -⟩ := subcritical_uniform_integrability hL hγ
      have h3 : ∀ b : ℝ≥0, b ≤ γ → ∀ n : ℕ,
          percolationMeasure L b {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
            ENNReal.ofReal (max C 0 * Real.exp (-(c * n))) := fun b hb n =>
        ((hC b hb).2.2 n).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      obtain ⟨N, hN⟩ := exists_nat_bound x
      exact hasDerivWithinAt_of_uniform
        (fun m => f L (trim E (m + N)) x) (fun m => g L (trim E (m + N)) x)
        (f L E x) (g L E x) (γ := (γ : ℝ)) (β := (β : ℝ)) β.2 hβγ'
        (fun m b hb => finite_deriv L _ (trim_finite E _) x hb)
        (fun b _ => trim_limit L E x N b) (uniform_g E hL hγ x hc (le_max_right C 0) h3 N hN)
  unfold g at h
  rw [Real.toNNReal_coe] at h
  exact h

end
end Z6.Auxiliary640
