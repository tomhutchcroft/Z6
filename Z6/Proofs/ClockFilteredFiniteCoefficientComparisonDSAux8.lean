module

public import Mathlib
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux7
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux3
import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux

/-! # Filtered finite coefficients: the closure test over the family -/

@[expose] public section

open Finset
open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Topology

namespace Z6

namespace Auxiliary2574

theorem cfgs_sub (c : Code) (N : ℕ) (p : ℕ → ℕ) :
    c.cfgs N p ⊆ range (N + 1) ×ˢ range (N + 1) := by
  intro y hy
  rw [mem_product, mem_range, mem_range]
  cases c <;> simp only [Code.cfgs] at hy
  all_goals first
    | (simp only [mem_singleton] at hy; subst hy; omega)
    | (simp only [mem_product, mem_range, mem_singleton] at hy; omega)
    | (simp only [mem_filter, mem_product, mem_range] at hy; omega)
    | (simp only [mem_product, mem_filter, mem_range, mem_singleton] at hy; omega)
    | (split_ifs at hy with h
       · simp only [mem_singleton] at hy; subst hy; omega
       · simp at hy)

theorem conf_choose_le (c : Code) (N : ℕ) (p : ℕ → ℕ) (hp : VAdm N c.i p) (o : ℕ → ℕ) :
    c.conf N p (fun l M => (M.choose (o l) : ℝ)) ≤
      ((N + 1 : ℕ) : ℝ) ^ (2 + ∑ l ∈ range c.k, o l) := by
  unfold Code.conf
  have hcard : ((c.cfgs N p).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
    have := card_le_card (cfgs_sub c N p)
    rw [card_product, card_range] at this
    exact_mod_cast (show (c.cfgs N p).card ≤ (N + 1) ^ 2 by nlinarith)
  calc ∑ y ∈ c.cfgs N p, ∏ l ∈ range c.k, ((c.len N p y l).choose (o l) : ℝ)
      ≤ ∑ _y ∈ c.cfgs N p, ((N + 1 : ℕ) : ℝ) ^ (∑ l ∈ range c.k, o l) := by
        refine sum_le_sum fun y hy => ?_
        rw [← prod_pow_eq_pow_sum]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun l hl => ?_
        have hlen : c.len N p y l ≤ N := by
          have := c.len_sum N p hp y hy
          have := single_le_sum (f := fun l => c.len N p y l) (fun _ _ => Nat.zero_le _) hl
          omega
        have h1 := Nat.choose_le_pow (c.len N p y l) (o l)
        have h2 : c.len N p y l ^ o l ≤ (N + 1) ^ o l := Nat.pow_le_pow_left (by omega) _
        exact_mod_cast h1.trans h2
    _ = ((c.cfgs N p).card : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (∑ l ∈ range c.k, o l) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ) ^ (∑ l ∈ range c.k, o l) := by
        gcongr
    _ = _ := by rw [pow_add]

theorem clockTest_mem (n x : ℝ) (hn : 0 < n) (hx0 : 0 ≤ x) (hxn : x ≤ n) (M : ℕ) :
    0 ≤ clockTest n x M ∧ clockTest n x M ≤ 1 := by
  have h1 : 0 ≤ 1 - x / n := by rw [sub_nonneg, div_le_one hn]; exact hxn
  have h2 : 1 - x / n ≤ 1 := by have := div_nonneg hx0 hn.le; linarith
  exact ⟨pow_nonneg h1 _, pow_le_one₀ h1 h2⟩

theorem hT_nonneg (n x : ℝ) (hn : 0 < n) (hx0 : 0 ≤ x) (hxn : x ≤ n) (i : ℕ) {κ : ℕ}
    (u : Mem κ) (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    0 ≤ hT n x i u F E b c N := by
  unfold hT
  refine mul_nonneg (by positivity) (sum_nonneg fun v _ => sum_nonneg fun S _ => ?_)
  split_ifs
  · exact prod_nonneg fun t _ => (clockTest_mem n x hn hx0 hxn _).1
  · exact le_rfl

theorem hU_nonneg (n : ℝ) (hn : 0 < n) (i : ℕ) {κ : ℕ} (u : Mem κ) (F : Finset Site)
    (E : Finset Bond) (b c : Site) (N : ℕ) : 0 ≤ hU n i u F E b c N := by
  unfold hU Code.conf
  exact mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)

theorem hT_le (n x : ℝ) (hn : 1 ≤ n) (hx0 : 0 ≤ x) (hxn : x ≤ n) (i : ℕ) {κ : ℕ}
    (u : Mem κ) (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    hT n x i u F E b c N ≤ ((F.card + N + 1 : ℕ) : ℝ) ^ (i + 2 + u.1.total (ordOf u.2)) := by
  have hn0 : (0 : ℝ) < n := by linarith
  set T := u.1.total (ordOf u.2)
  have hinv : (n ^ T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn)
  have hsum : ∑ v : Fin i → F, ∑ S ∈ (range N).powersetCard T,
      (if (∀ s : Fin u.1.i, cntBelow S (pvec E b c i v N s) + 1 = pivN u.1 (ordOf u.2) s) then
        ∏ t : Fin u.2.2.card, clockTest n x (seedGapsN N S (tposN u.1 u.2 t)) else 0) ≤
      ((F.card : ℝ)) ^ i * ((N.choose T : ℕ) : ℝ) := by
    calc _ ≤ ∑ _v : Fin i → F, ∑ _S ∈ (range N).powersetCard T, (1 : ℝ) := by
          refine sum_le_sum fun v _ => sum_le_sum fun S _ => ?_
          split_ifs
          · exact prod_le_one₀ (fun t _ => (clockTest_mem n x hn0 hx0 hxn _).1)
              fun t _ => (clockTest_mem n x hn0 hx0 hxn _).2
          · exact zero_le_one
      _ = _ := by
          simp [sum_const, card_powersetCard, card_range]
  have hB : (1 : ℝ) ≤ ((F.card + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hF : ((F.card : ℝ)) ≤ ((F.card + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hC : ((N.choose T : ℕ) : ℝ) ≤ ((F.card + N + 1 : ℕ) : ℝ) ^ T := by
    have h1 := Nat.choose_le_pow N T
    have h2 : N ^ T ≤ (F.card + N + 1) ^ T := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast h1.trans h2
  have hS0 : 0 ≤ ∑ v : Fin i → F, ∑ S ∈ (range N).powersetCard T,
      (if (∀ s : Fin u.1.i, cntBelow S (pvec E b c i v N s) + 1 = pivN u.1 (ordOf u.2) s) then
        ∏ t : Fin u.2.2.card, clockTest n x (seedGapsN N S (tposN u.1 u.2 t)) else 0) := by
    refine sum_nonneg fun v _ => sum_nonneg fun S _ => ?_
    split_ifs
    · exact prod_nonneg fun t _ => (clockTest_mem n x hn0 hx0 hxn _).1
    · exact le_rfl
  unfold hT
  calc (n ^ T)⁻¹ * _ ≤ 1 * (((F.card : ℝ)) ^ i * ((N.choose T : ℕ) : ℝ)) :=
        mul_le_mul hinv hsum hS0 zero_le_one
    _ ≤ ((F.card + N + 1 : ℕ) : ℝ) ^ i * ((F.card + N + 1 : ℕ) : ℝ) ^ T := by
        rw [one_mul]; gcongr
    _ ≤ ((F.card + N + 1 : ℕ) : ℝ) ^ (i + 2 + T) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hB (by omega)

theorem hU_le (n : ℝ) (hn : 1 ≤ n) (i : ℕ) {κ : ℕ} (u : Mem κ) (hi : u.1.i = i)
    (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    hU n i u F E b c N ≤ ((F.card + N + 1 : ℕ) : ℝ) ^ (i + 2 + u.1.total (ordOf u.2)) := by
  set T := u.1.total (ordOf u.2)
  have hinv : (n ^ T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn)
  have hB : (1 : ℝ) ≤ ((F.card + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hN : ((N + 1 : ℕ) : ℝ) ≤ ((F.card + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hF : ((F.card : ℝ)) ≤ ((F.card + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hsum : ∑ v : Fin i → F, u.1.conf N (pvec E b c i v N)
      (fun l M => (M.choose (ordOf u.2 l) : ℝ)) ≤
      ((F.card : ℝ)) ^ i * ((F.card + N + 1 : ℕ) : ℝ) ^ (2 + T) := by
    calc _ ≤ ∑ _v : Fin i → F, ((F.card + N + 1 : ℕ) : ℝ) ^ (2 + T) := by
          refine sum_le_sum fun v _ => ?_
          refine (conf_choose_le u.1 N _ (hi ▸ pvec_adm E b c i v N) (ordOf u.2)).trans ?_
          refine (pow_le_pow_left₀ (by positivity) hN _).trans (pow_le_pow_right₀ hB ?_)
          rw [show T = u.1.d + osum u.2 from total_eq u.1 u.2, sum_ordOf]; omega
      _ = _ := by simp [sum_const]
  have hS0 : 0 ≤ ∑ v : Fin i → F, u.1.conf N (pvec E b c i v N)
      (fun l M => (M.choose (ordOf u.2 l) : ℝ)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  unfold hU
  calc (n ^ T)⁻¹ * _ ≤ 1 * (((F.card : ℝ)) ^ i * ((F.card + N + 1 : ℕ) : ℝ) ^ (2 + T)) :=
        mul_le_mul hinv hsum hS0 zero_le_one
    _ ≤ ((F.card + N + 1 : ℕ) : ℝ) ^ i * ((F.card + N + 1 : ℕ) : ℝ) ^ (2 + T) := by
        rw [one_mul]; gcongr
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- A closure sum of a part bounded by a moment is finite. -/
theorem closureSum_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (e : ℕ)
    (h : Finset Site → Finset Bond → Site → Site → ℕ → ℝ)
    (hle : ∀ F E b c N, h F E b c N ≤ ((F.card + N + 1 : ℕ) : ℝ) ^ e) :
    closureSum L β (fun F E b c N => ENNReal.ofReal (h F E b c N)) < ⊤ := by
  refine lt_of_le_of_lt (closureSum_mono L β (g := fun F _ _ _ N =>
    (((F.card + N + 1 : ℕ) : ℝ≥0∞)) ^ e) fun F E b c N => ?_) ?_
  · refine (ENNReal.ofReal_le_ofReal (hle F E b c N)).trans ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  · have := closure_lintegral_pow_lt_top hβ e
    rw [lintegral_clockClosureMeasure] at this
    exact this

/-- The closure test at one seed, summed over the labelled seed vertices. -/
theorem seed_total (n x : ℝ) (hn : 1 ≤ n) (hx0 : 0 < x) (hxn : x ≤ n) (q : ℕ) {κ : ℕ}
    (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (i j : ℕ) (hij : i + j ≤ 2)
    (hP : Prem n q Tg i j)
    (hev : ∀ c : Code, ∀ a ∈ Tg c.i c.d c.k, a.2.Nonempty → Even (c.d + osum a))
    (ζ : ℝ) (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    clockTest n x N * ((F.card : ℝ) * ζ⁻¹) ^ i * ((N : ℝ) / n) ^ j /
        ((i.factorial : ℝ) * (j.factorial : ℝ)) =
      ∑ u ∈ Unt Tg i j, scal n i j u.1.d * (polyR n u.1.d u.2).eval x * (ζ⁻¹) ^ i *
          hU n i u F E b c N +
        ∑ u ∈ Fam Tg i j, scal n i j u.1.d * (polyR n u.1.d u.2).eval x * (ζ⁻¹) ^ i *
          hT n x i u F E b c N := by
  have e : clockTest n x N * ((F.card : ℝ) * ζ⁻¹) ^ i * ((N : ℝ) / n) ^ j /
        ((i.factorial : ℝ) * (j.factorial : ℝ)) =
      ∑ _v : Fin i → F, (ζ⁻¹) ^ i * (clockTest n x N * (N : ℝ) ^ j /
        (n ^ j * ((i.factorial : ℝ) * (j.factorial : ℝ)))) := by
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      Nat.cast_pow, mul_pow, div_pow]
    ring
  rw [e, sum_congr rfl fun v _ => by
    rw [seed_expansion n x hn hx0 hxn q Tg i j hij hP hev N (pvec E b c i v N)
      (pvec_adm E b c i v N)]]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · simp only [mul_sum, hU]
    rw [sum_comm (s := (univ : Finset (Fin i → F))) (t := Unt Tg i j)]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    ring
  · simp only [mul_sum, hT]
    rw [sum_comm (s := (univ : Finset (Fin i → F))) (t := Fam Tg i j)]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun S _ => ?_
    ring

theorem Unt_i {κ : ℕ} {Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))} {i j : ℕ}
    {u : Mem κ} (hu : u ∈ Unt Tg i j) : u.1.i = i ∧ ¬ u.2.2.Nonempty := by
  simp only [Unt, mem_sigma, mem_filter, codesUp, mem_univ, true_and] at hu
  exact ⟨hu.1.1, hu.2.2⟩

theorem Fam_i {κ : ℕ} {Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))} {i j : ℕ}
    {u : Mem κ} (hu : u ∈ Fam Tg i j) :
    u.1.i = i ∧ u.1.d ≤ j ∧ u.2 ∈ Tg u.1.i u.1.d u.1.k ∧ u.2.2.Nonempty ∧ Canon u.1 u.2 := by
  simp only [Fam, mem_sigma, mem_filter, codesUp, mem_univ, true_and] at hu
  exact ⟨hu.1.1, hu.1.2, hu.2.1, hu.2.2.1, hu.2.2.2⟩

/-- The closure test as the finite combination of the member closures. -/
theorem data_expand {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n x : ℝ)
    (hn : 1 ≤ n) (hx0 : 0 < x) (hxn : x ≤ n) (q : ℕ) {κ : ℕ}
    (Tg : (i d k : ℕ) → Finset ((Fin k → Fin κ) × Finset (Fin k))) (i j : ℕ) (hij : i + j ≤ 2)
    (hP : Prem n q Tg i j)
    (hev : ∀ c : Code, ∀ a ∈ Tg c.i c.d c.k, a.2.Nonempty → Even (c.d + osum a)) :
    clockClosure L β (fun Z N => clockTest n x N * Z ^ i * scaledClock n N ^ j /
        ((i.factorial : ℝ) * (j.factorial : ℝ))) =
      ∑ u ∈ Unt Tg i j, scal n i j u.1.d * (polyR n u.1.d u.2).eval x * (zetaReal L β)⁻¹ ^ i *
          (closureSum L β fun F E b c N => ENNReal.ofReal (hU n i u F E b c N)).toReal +
        ∑ u ∈ Fam Tg i j, scal n i j u.1.d * (polyR n u.1.d u.2).eval x *
          (zetaReal L β)⁻¹ ^ i *
          (closureSum L β fun F E b c N => ENNReal.ofReal (hT n x i u F E b c N)).toReal := by
  classical
  have hn0 : (0 : ℝ) < n := by linarith
  set ζ := zetaReal L β with hζdef
  have hζ : 0 ≤ ζ := by
    rw [hζdef]; unfold zetaReal chiReal
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hint := closure_integrable_test_of_le hβ hn (i, j) x ⟨hx0.le, hxn⟩
  have hnv : ∀ F : Finset Site, normalizedVolume L β (F : Set Site) = F.card * ζ⁻¹ := by
    intro F; simp [normalizedVolume, div_eq_mul_inv, hζdef]
  set φ : Finset Site → Finset Bond → Site → Site → ℕ → ℝ := fun F _ _ _ N =>
    clockTest n x N * normalizedVolume L β (F : Set Site) ^ i * scaledClock n N ^ j /
      ((i.factorial : ℝ) * (j.factorial : ℝ)) with hφ
  have hφ0 : ∀ F E b c N, 0 ≤ φ F E b c N := by
    intro F E b c N
    simp only [hφ, hnv, scaledClock]
    have := (clockTest_mem n x hn0 hx0.le hxn N).1
    positivity
  unfold clockClosure
  change ∫ p, φ p.1 ∅ 0 0 p.2 ∂clockClosureMeasure L β = _
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : Finset Site × ℕ => φ p.1 ∅ 0 0 p.2)
    (Filter.Eventually.of_forall fun p => hφ0 p.1 ∅ 0 0 p.2)
    hint.aestronglyMeasurable, lintegral_clockClosureMeasure]
  have hdisj : Disjoint (Unt Tg i j) (Fam Tg i j) :=
    disjoint_left.2 fun u hu hu' => (Unt_i hu).2 (Fam_i hu').2.2.2.1
  set hh : Mem κ → Finset Site → Finset Bond → Site → Site → ℕ → ℝ := fun u F E b c N =>
    if u.2.2.Nonempty then hT n x i u F E b c N else hU n i u F E b c N with hhdef
  have hexp := closureSum_toReal_expand L β (Unt Tg i j ∪ Fam Tg i j) φ
    (fun u => scal n i j u.1.d * (polyR n u.1.d u.2).eval x * ζ⁻¹ ^ i) hh hφ0
    (fun u F E b c N => by
      simp only [hhdef]; split_ifs
      · exact hT_nonneg n x hn0 hx0.le hxn i u F E b c N
      · exact hU_nonneg n hn0 i u F E b c N)
    (fun u hu => by
      refine closureSum_fin hβ (i + 2 + u.1.total (ordOf u.2)) _ fun F E b c N => ?_
      simp only [hhdef]; split_ifs with hne
      · exact hT_le n x hn hx0.le hxn i u F E b c N
      · rcases mem_union.1 hu with hu | hu
        · exact hU_le n hn i u (Unt_i hu).1 F E b c N
        · exact absurd (Fam_i hu).2.2.2.1 hne)
    (fun F E b c N => by
      rw [sum_union hdisj]
      simp only [hφ, hnv, scaledClock]
      rw [seed_total n x hn hx0 hxn q Tg i j hij hP hev ζ F E b c N]
      congr 1
      · refine sum_congr rfl fun u hu => ?_
        simp only [hhdef, (Unt_i hu).2, ↓reduceIte]
      · refine sum_congr rfl fun u hu => ?_
        simp only [hhdef, (Fam_i hu).2.2.2.1, ↓reduceIte])
  refine hexp.trans ?_
  rw [sum_union hdisj]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    simp only [hhdef, (Unt_i hu).2, ↓reduceIte]
  · refine sum_congr rfl fun u hu => ?_
    simp only [hhdef, (Fam_i hu).2.2.2.1, ↓reduceIte]

/-- The statement of the closure-cycle identification, as a proposition. -/
def IdentStmt : Prop :=
  ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞),
    let n := clockScale L β
    let weight (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
            ∂percolationMeasure L β
    let chainPos (E : Finset Bond) (b c u : Site) : ℕ :=
      (pivotalBonds (fun e => decide (e ∈ E)) b c ∩
        pivotalBonds (fun e => decide (e ∈ E)) b u).ncard
    let seedGaps (N : ℕ) (S : Finset ℕ) (p : Fin (2 * k)) : ℕ :=
      if p.val = 0 then 0 else
        ((Finset.range N).filter fun e =>
          e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card
    let seedPos (S : Finset ℕ) (t : ℕ) : Fin (2 * k) :=
      ⟨((S.filter fun e => e < t).card + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let closure : ℝ≥0∞ :=
      ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N : ℕ, F18.seedClockMass L β F E b c N *
          (weight F b c * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) *
          (ENNReal.ofReal ((n ^ (2 * k - 2))⁻¹) *
            ∑ S ∈ (Finset.range N).powersetCard (2 * k - 2), ∑ v : Fin i → F,
              Φ (seedGaps N S) (fun s => seedPos S (chainPos E b c (v s : Site))))
    let g := ContactGraph.cycle k
    let law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset Site) → Prop :=
      fun ω A => (∀ l, (A l : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A
    let marks (π : Fin i → Fin (2 * k)) : Fin g.n → ℕ := fun l =>
      (if l.val = 0 then 2 else 0) + (Finset.univ.filter fun s => (π s).val = l.val).card
    let cycleGaps (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (p : Fin (2 * k)) :
        ℕ :=
      if p.val = 0 then 0 else
        pivotalDist (η p) (ℓ ((finRotate (2 * k)).symm p)).2 (ℓ p).1
    closure = ENNReal.ofReal ((cycleUnitU L β (2 * k))⁻¹) *
      ∑ π : Fin i → Fin (2 * k),
        if ∀ s, (π s).val ≠ 0 then
          exposureSum L β g ⟨0, show 0 < 2 * k by omega⟩ law (fun ω _ _ => ω none) (marks π)
            (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π)
        else 0

theorem cntBelow_min (S : Finset ℕ) (N t : ℕ) (hS : S ⊆ range N) :
    cntBelow S (min t N) = cntBelow S t := by
  unfold cntBelow
  congr 1
  ext e
  simp only [mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> have := mem_range.1 (hS h1) <;> omega

theorem exposureSum_zero (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool) (a : Fin g.n → ℕ) :
    exposureSum L β g i₀ law η a (fun _ _ _ _ => 0) = 0 := by
  simp [exposureSum, labelledWeight]

theorem cycleUnitU_nonneg (L : ℕ) (β : ℝ≥0) (kk : ℕ) : 0 ≤ cycleUnitU L β (2 * kk) := by
  unfold cycleUnitU
  have hχ : 0 ≤ chiReal L β := ENNReal.toReal_nonneg
  have hs : 0 ≤ flowS L β := by
    unfold flowS xiSqReal chiReal
    exact div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have hl : 0 ≤ flowLambda L β := by
    unfold flowLambda continuumC4
    positivity
  have hp : 0 ≤ (flowG L β * chiReal L β) ^ (2 * kk) := by
    rw [pow_mul]; positivity
  positivity

/-- The closure of the tested part of a canonical member. -/
theorem tested_closure (hI : IdentStmt) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : ℝ) (hn : 0 < clockScale L β) (hx0 : 0 ≤ x)
    (hxn : x ≤ clockScale L β) {κ : ℕ} (c : Code) (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2)
    (pos : Fin a.2.card → Fin (2 * kk)) (hpos : ∀ t, (pos t).val = tposN c a t) (i : ℕ)
    (hi : c.i = i) :
    (closureSum L β fun F E b c' N =>
        ENNReal.ofReal (hT (clockScale L β) x i ⟨c, a⟩ F E b c' N)).toReal =
      (cycleUnitU L β (2 * kk))⁻¹ * (exposureSum L β (ContactGraph.cycle kk)
        ⟨0, show 0 < 2 * kk by omega⟩
        (fun ω A => (∀ l, (A l : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
        (fun ω _ _ => ω none)
        (fun l => (if l.val = 0 then 2 else 0) +
          (univ.filter fun s => (c.piv (ordOf a) kk hkk s).val = l.val).card)
        (fun η _ ℓ _ => ENNReal.ofReal (∏ t, clockTest (clockScale L β) x
          (pivotalDist (η (pos t)) (ℓ ((finRotate (2 * kk)).symm (pos t))).2
            (ℓ (pos t)).1)))).toReal := by
  classical
  subst hi
  have hk : 1 ≤ kk := by omega
  set n := clockScale L β with hndef
  set piv := c.piv (ordOf a) kk hkk with hpiv
  set Φ : (Fin (2 * kk) → ℕ) → (Fin c.i → Fin (2 * kk)) → ℝ≥0∞ := fun g π =>
    if π = piv then ENNReal.ofReal (∏ t, clockTest n x (g (pos t))) else 0 with hΦ
  have hI' := hI L hL β hβ0 hβ kk hk c.i Φ
  dsimp only at hI'
  have hI'' : (closureSum L β fun F E b c' N =>
      ENNReal.ofReal ((n ^ (2 * kk - 2))⁻¹) * ∑ S ∈ (range N).powersetCard (2 * kk - 2),
        ∑ v : Fin c.i → F, Φ (seedGapsF kk N S)
          (fun s => seedPosF kk (by omega) S (chainPosE E b c' (v s : Site)))) =
      ENNReal.ofReal ((cycleUnitU L β (2 * kk))⁻¹) * ∑ π : Fin c.i → Fin (2 * kk),
        if ∀ s, (π s).val ≠ 0 then
          exposureSum L β (ContactGraph.cycle kk) ⟨0, show 0 < 2 * kk by omega⟩
            (fun ω A => (∀ l, (A l : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none)
            (fun l => (if l.val = 0 then 2 else 0) +
              (univ.filter fun s => (π s).val = l.val).card)
            (fun η _ ℓ _ => Φ (fun p => if p.val = 0 then 0 else
              pivotalDist (η p) (ℓ ((finRotate (2 * kk)).symm p)).2 (ℓ p).1) π)
        else 0 := hI'
  have h2 : 2 * kk - 2 = c.total (ordOf a) := by omega
  have hpt : (closureSum L β fun F E b c' N => ENNReal.ofReal (hT n x c.i ⟨c, a⟩ F E b c' N)) =
      closureSum L β fun F E b c' N =>
        ENNReal.ofReal ((n ^ (2 * kk - 2))⁻¹) * ∑ S ∈ (range N).powersetCard (2 * kk - 2),
          ∑ v : Fin c.i → F, Φ (seedGapsF kk N S)
            (fun s => seedPosF kk (by omega) S (chainPosE E b c' (v s : Site))) := by
    unfold closureSum
    refine tsum_congr fun F => sum_congr rfl fun E _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c' _ => tsum_congr fun N => ?_
    congr 1
    simp only [hT]
    rw [h2, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun v _ => sum_nonneg fun S _ => ?_, sum_comm]
    · congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun S _ => ?_]
      · refine sum_congr rfl fun S hS => ?_
        have hS' := mem_powersetCard.1 hS
        have hcond : (∀ s : Fin c.i, cntBelow S (pvec E b c' c.i v N s) + 1 =
            pivN c (ordOf a) s) ↔
            (fun s => seedPosF kk (by omega) S (chainPosE E b c' (v s : Site))) = piv := by
          rw [funext_iff]
          refine forall_congr' fun s => ?_
          rw [Fin.ext_iff]
          simp only [seedPosF, hpiv, Code.piv, pivN, pvec, s.2, dite_true, Fin.eta]
          rw [cntBelow_min S N _ hS'.1]
          have hle : (S.filter fun e => e < chainPosE E b c' (v s : Site)).card ≤ S.card :=
            card_filter_le _ _
          unfold cntBelow
          rw [Nat.mod_eq_of_lt (by omega)]
        simp only [hΦ]
        by_cases hc : (∀ s : Fin c.i, cntBelow S (pvec E b c' c.i v N s) + 1 =
            pivN c (ordOf a) s)
        · rw [itp hc, itp (hcond.1 hc)]
          congr 1
          refine prod_congr rfl fun t _ => ?_
          simp only [seedGapsF, seedGapsN, hpos]
        · rw [itn hc, itn (fun h => hc (hcond.2 h)), ENNReal.ofReal_zero]
      · split_ifs
        · exact prod_nonneg fun t _ => (clockTest_mem n x hn hx0 hxn _).1
        · exact le_rfl
    · split_ifs
      · exact prod_nonneg fun t _ => (clockTest_mem n x hn hx0 hxn _).1
      · exact le_rfl
  rw [hpt, hI'', Fintype.sum_eq_single piv fun π hπ => by simp [hΦ, hπ, exposureSum_zero]]
  have hpv : ∀ s, (piv s).val ≠ 0 := fun s =>
    Nat.one_le_iff_ne_zero.mp (piv_pos c (ordOf a) kk hkk s)
  rw [itp hpv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 (cycleUnitU_nonneg L β kk))]
  congr 3
  funext η A ℓ v
  simp only [hΦ, ite_true]
  congr 2
  funext t
  have h4 : (pos t).val ≠ 0 := by
    have := (tposN_bounds c a h7 t).1
    rw [hpos]; omega
  simp only [h4, ite_false]

end Auxiliary2574

end Z6
