module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Zero-frequency transforms bounded by the damped recursion

Conditional on the factorized hierarchy and on the continuation theorem: at zero frequency the
factorized equation is a damped recursion for the transforms, with damping `n - 1 + n v` and `n v
→ 0`; boundedness follows by induction on `n` with a barrier argument in the intensity.
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate Classical

namespace Z6
namespace Auxiliary2512

/-- Barrier argument for a damped linear equation in the intensity variable. -/
theorem barrier {y q A g : ℝ → ℝ} {a c K : ℝ} (hac : a ≤ c) (ha0 : 0 ≤ a)
    (hdiff : ∀ x ∈ Set.Icc a c, DifferentiableWithinAt ℝ y (Set.Ici 0) x)
    (hq : ∀ x ∈ Set.Icc a c, 0 < q x)
    (hode : ∀ x ∈ Set.Icc a c, derivWithin y (Set.Ici 0) x = q x * (g x - A x * y x))
    (hA : ∀ x ∈ Set.Icc a c, 1 / 2 ≤ A x) (hg : ∀ x ∈ Set.Icc a c, |g x| ≤ K) (hK : 0 ≤ K) :
    |y c| ≤ max |y a| (2 * K + 1) := by
  set M : ℝ := max |y a| (2 * K + 1) with hM
  have hM1 : 2 * K + 1 ≤ M := le_max_right _ _
  have hMa : |y a| ≤ M := le_max_left _ _
  have hMpos : 0 < M := by linarith
  have hhas : ∀ x ∈ Set.Icc a c, HasDerivWithinAt y (derivWithin y (Set.Ici 0) x)
      (Set.Ici x) x := fun x hx =>
    ((hdiff x hx).hasDerivWithinAt).mono (Set.Ici_subset_Ici.2 (ha0.trans hx.1))
  have hcont : ContinuousOn y (Set.Icc a c) := fun x hx =>
    ((hdiff x hx).continuousWithinAt).mono (fun z hz => ha0.trans hz.1)
  have key := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun x => y x ^ 2) (f' := fun x => 2 * y x * derivWithin y (Set.Ici 0) x)
    (a := a) (b := c) (hcont.pow 2)
    (fun x hx => (hhas x ⟨hx.1, hx.2.le⟩).pow 2 |>.congr_deriv (by simp))
    (B := fun _ => M ^ 2) (B' := fun _ => 0)
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) hMa 2)
    continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
    (by
      intro x hx hxM
      have hxc : x ∈ Set.Icc a c := ⟨hx.1, hx.2.le⟩
      have habs : |y x| = M :=
        (sq_eq_sq₀ (abs_nonneg _) hMpos.le).1 (by rw [sq_abs]; exact hxM)
      have h1 : y x * g x ≤ M * K := by
        calc y x * g x ≤ |y x * g x| := le_abs_self _
          _ = |y x| * |g x| := abs_mul _ _
          _ ≤ M * K := by rw [habs]; exact mul_le_mul_of_nonneg_left (hg x hxc) hMpos.le
      have h2 : 1 / 2 * y x ^ 2 ≤ A x * y x ^ 2 :=
        mul_le_mul_of_nonneg_right (hA x hxc) (sq_nonneg _)
      have h3 : y x ^ 2 = M ^ 2 := hxM
      have hneg : 2 * y x * (g x - A x * y x) < 0 := by nlinarith
      show 2 * y x * derivWithin y (Set.Ici 0) x < 0
      rw [hode x hxc, ← mul_assoc, mul_comm (2 * y x) (q x), mul_assoc]
      exact mul_neg_of_pos_of_neg (hq x hxc) hneg)
  have := key (x := c) ⟨hac, le_rfl⟩
  exact abs_le_of_sq_le_sq this hMpos.le

theorem flowTime_mono_real {L : ℕ} {a c : ℝ} (hac : a ≤ c)
    (hc : ENNReal.ofReal c < criticalIntensity L) : flowTime L a ≤ flowTime L c := by
  have hpos : 0 < chiReal L a := chiReal_pos (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hac) hc)
  have hcnn : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := by
    exact hc
  rw [flowTime, flowTime]
  refine Real.log_le_log hpos ?_
  exact ENNReal.toReal_mono (susceptibility_lt_top hcnn).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hac))

theorem flowTime_strict {L : ℕ} {a c : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hc : ENNReal.ofReal c < criticalIntensity L) (hG : 0 < flowG L a) :
    flowTime L a < flowTime L c := by
  by_contra hcon
  replace hcon := not_lt.1 hcon
  have ha' : ENNReal.ofReal a < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hac.le) hc
  have hder := derivWithin_flowTime (L := L) ha ha'
  have hpos : 0 < flowG L a * chiReal L a := mul_pos hG (chiReal_pos ha')
  have hdiff : DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) a :=
    differentiableWithinAt_of_derivWithin_ne_zero (by rw [hder]; exact hpos.ne')
  have h1 : HasDerivWithinAt (flowTime L) (flowG L a * chiReal L a) (Set.Icc a c) a := by
    rw [← hder]
    exact (hdiff.hasDerivWithinAt).mono (fun z hz => ha.trans hz.1)
  have h2 : HasDerivWithinAt (flowTime L) 0 (Set.Icc a c) a := by
    refine (hasDerivWithinAt_const a (Set.Icc a c) (flowTime L a)).congr (fun x hx => ?_) rfl
    have l1 : flowTime L a ≤ flowTime L x := flowTime_mono_real hx.1 (lt_of_le_of_lt
      (ENNReal.ofReal_le_ofReal hx.2) hc)
    have l2 : flowTime L x ≤ flowTime L c := flowTime_mono_real hx.2 hc
    exact le_antisymm (by linarith) l1
  have := (uniqueDiffOn_Icc hac a ⟨le_rfl, hac.le⟩).eq_deriv (Set.Icc a c) h1 h2
  exact hpos.ne' this

theorem psiAtFrequency_zero (L : ℕ) (β : ℝ≥0) : F22.psiAtFrequency L β 0 = 1 := by
  simp [F22.psiAtFrequency, torusFreqNorm, profilePsi]

theorem markedTransform_congr_zero {L : ℕ} {β : ℝ≥0} {m : ℕ} {h : Fin (m + 2) → UnitAddTorus (Fin 6)}
    (hh : ∑ i, h i = 0) (hz : h = fun _ => 0) :
    markedTransform L β h hh = markedTransform L β (fun _ : Fin (m + 2) => 0) (by simp) := by
  subst hz
  rfl

theorem clause2 {L : ℕ}
    (h1 : ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ),
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β →
        ∀ (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
          (∀ i, torusFreqNorm (h i) * corrLength L β ≤ R) →
          let F := fun b : ℝ => markedTransform L b.toNNReal h hh
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          let sub := fun (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) =>
            let g : Fin (I.card - 1 + 1) → UnitAddTorus (Fin 6) :=
              fun i => h ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm i)
            markedTransform L β (Fin.cons (-∑ i, g i) g) (by rw [Fin.sum_univ_succ]; simp)
          let forcing := ∑ I : parts,
            have hp := (mem_filter.mp I.property).2
            sub I.1 (le_trans (by decide : 1 ≤ 2) hp.2.1) *
              sub (I.1)ᶜ (le_trans (by decide : 1 ≤ 2) hp.2.2)
          let parallel := (∑ i, F22.psiAtFrequency L β (h i) : ℝ)
          0 < flowG L β ∧ DifferentiableWithinAt ℝ F (Set.Ici 0) (β : ℝ) ∧
          ‖(flowG L β * chiReal L β)⁻¹ • derivWithin F (Set.Ici 0) (β : ℝ) +
            (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * F β - (parallel • F β + forcing)‖ < ε)
    (hv : ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      t₀ ≤ flowTime L β → |vRate L β| < ε) :
    ∀ n : ℕ, 2 ≤ n → ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          let b := fun (n : ℕ) (c : ℝ) =>
            (markedTransform L c.toNNReal (n := n) 0 (by simp)).re
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          0 < flowG L β ∧
          DifferentiableWithinAt ℝ (b n) (Set.Ici 0) (β : ℝ) ∧
          |(n : ℝ) * vRate L β| < ε ∧
          |timeDeriv L (b n) β + ((n : ℝ) - 1 + (n : ℝ) * vRate L β) * b n β -
            ∑ I ∈ parts, b (I.card - 1) β * b (Iᶜ.card - 1) β| < ε := by
  intro n hn ε hε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨t₁, ht₁⟩ := h1 n (by omega) 0 le_rfl ε hε
  obtain ⟨t₂, ht₂⟩ := hv (ε / n) (by positivity)
  refine ⟨max t₁ t₂, fun β hβ ht => ?_⟩
  have key := ht₁ β hβ ((le_max_left _ _).trans ht) (fun _ => 0) (by simp)
    (by intro i; simp [torusFreqNorm])
  dsimp only at key
  obtain ⟨hG, hD, hN⟩ := key
  intro b parts
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hbm : ∀ m : ℕ, markedTransform L β (n := m) 0 (by simp) = ((b m β : ℝ) : ℂ) := by
    intro m
    have h0 := markedTransform_zero hβ m
    have : b m β = volumeBiasedReal L β (fun A => normalizedVolume L β A ^ m) := by
      show (markedTransform L (β : ℝ).toNNReal (n := m) 0 (by simp)).re = _
      rw [Real.toNNReal_coe]
      exact (congrArg Complex.re h0).trans (Complex.ofReal_re _)
    rw [this]; exact h0
  have hd : HasDerivWithinAt (b n) (derivWithin (fun x : ℝ => markedTransform L x.toNNReal
      (fun _ : Fin (n + 2) => 0) (by simp)) (Set.Ici 0) (β : ℝ)).re (Set.Ici 0) (β : ℝ) := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt (β : ℝ) hD.hasDerivWithinAt
    exact this
  have hq : 0 < flowG L (β : ℝ) * chiReal L (β : ℝ) := mul_pos hG (chiReal_pos hβ')
  have hder : derivWithin (b n) (Set.Ici 0) (β : ℝ) = (derivWithin (fun x : ℝ =>
      markedTransform L x.toNNReal (fun _ : Fin (n + 2) => 0) (by simp)) (Set.Ici 0) (β : ℝ)).re :=
    hd.derivWithin (uniqueDiffOn_Ici 0 _ (NNReal.coe_nonneg β))
  have hTD : timeDeriv L (b n) β = (derivWithin (fun x : ℝ =>
      markedTransform L x.toNNReal (fun _ : Fin (n + 2) => 0) (by simp)) (Set.Ici 0) (β : ℝ)).re /
        (flowG L β * chiReal L β) := by
    rw [timeDeriv_eq (b n) (NNReal.coe_nonneg β) hβ', hder]
  have hsub : ∀ (m : ℕ) (hh : ∑ i, (Fin.cons (-∑ i : Fin (m + 1), (0 : UnitAddTorus (Fin 6)))
      (fun _ : Fin (m + 1) => (0 : UnitAddTorus (Fin 6))) : Fin (m + 2) → UnitAddTorus (Fin 6)) i = 0),
      markedTransform L β (Fin.cons (-∑ i : Fin (m + 1), (0 : UnitAddTorus (Fin 6)))
        (fun _ : Fin (m + 1) => (0 : UnitAddTorus (Fin 6)))) hh = ((b m β : ℝ) : ℂ) := by
    intro m hh
    rw [markedTransform_congr_zero hh (by
      funext i
      refine Fin.cases ?_ ?_ i <;> simp)]
    exact hbm m
  have hbm' : markedTransform L (β : ℝ).toNNReal (fun _ : Fin (n + 2) => 0) (by simp) =
      ((b n β : ℝ) : ℂ) := by
    rw [Real.toNNReal_coe]; exact hbm n
  refine ⟨hG, hd.differentiableWithinAt, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    have := ht₂ β hβ ((le_max_right _ _).trans ht)
    calc (n : ℝ) * |vRate L β| < n * (ε / n) := mul_lt_mul_of_pos_left this hn0
      _ = ε := by field_simp
  · simp only [hsub, hbm', psiAtFrequency_zero] at hN
    have hsum : (∑ x : ↥parts, ((b (x.1.card - 1) β : ℝ) : ℂ) * ((b (x.1ᶜ.card - 1) β : ℝ) : ℂ)) =
        ((∑ I ∈ parts, b (I.card - 1) β * b (Iᶜ.card - 1) β : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_coe_sort parts
        (fun I => ((b (I.card - 1) β : ℝ) : ℂ) * ((b (Iᶜ.card - 1) β : ℝ) : ℂ))
    rw [hsum] at hN
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)) hN
    congr 1
    rw [hTD]
    simp only [Complex.sub_re, Complex.add_re, Complex.smul_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
      smul_eq_mul, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, zero_mul, add_zero, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
      Complex.mul_im]
    push_cast
    ring

theorem bound_all {L : ℕ} (b : ℕ → ℝ → ℝ)
    (hb0 : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → |b 0 β| ≤ 1 ∧ |b 1 β| ≤ 1)
    (hrec : ∀ n : ℕ, 2 ≤ n → ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
      0 < flowG L β ∧ DifferentiableWithinAt ℝ (b n) (Set.Ici 0) (β : ℝ) ∧
      |(n : ℝ) * vRate L β| < ε ∧
      |timeDeriv L (b n) β + ((n : ℝ) - 1 + (n : ℝ) * vRate L β) * b n β -
        ∑ I ∈ (univ : Finset (Fin (n + 2))).powerset.filter
          (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card),
          b (I.card - 1) β * b (Iᶜ.card - 1) β| < ε) :
    ∀ n : ℕ, ∃ t₀ : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      t₀ ≤ flowTime L β → ∀ m ≤ n, |b m β| ≤ C := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, 1, one_pos, fun β hβ _ m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    exact (hb0 β hβ).1
  | succ n ih =>
    obtain ⟨t', C', hC'pos, hC'⟩ := ih
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, 1, one_pos, fun β hβ _ m hm => ?_⟩
      interval_cases m
      exacts [(hb0 β hβ).1, (hb0 β hβ).2]
    have hN : 2 ≤ n + 1 := by omega
    obtain ⟨T, hT⟩ := hrec (n + 1) hN (1 / 2) (by norm_num)
    by_cases hex : ∃ β₁ : ℝ≥0, (β₁ : ℝ≥0∞) < criticalIntensity L ∧ max T t' ≤ flowTime L β₁
    swap
    · refine ⟨max T t', C', hC'pos, fun β hβ ht m hm => ?_⟩
      by_cases hmn : m ≤ n
      · exact hC' β hβ ((le_max_right _ _).trans ht) m hmn
      · exact absurd ⟨β, hβ, ht⟩ hex
    obtain ⟨β₁, hβ₁, hβ₁t⟩ := hex
    have hK0 : 0 ≤ (2 : ℝ) ^ (n + 3) * C' ^ 2 + 1 / 2 := by positivity
    set K : ℝ := (2 : ℝ) ^ (n + 3) * C' ^ 2 + 1 / 2 with hK
    refine ⟨flowTime L β₁, max C' (max |b (n + 1) β₁| (2 * K + 1)),
      lt_max_of_lt_left hC'pos, fun β hβ ht m hm => ?_⟩
    have hβt : max T t' ≤ flowTime L β := hβ₁t.trans ht
    by_cases hmn : m ≤ n
    · exact (hC' β hβ ((le_max_right _ _).trans hβt) m hmn).trans (le_max_left _ _)
    obtain rfl : m = n + 1 := by omega
    have hcrit : ∀ x : ℝ, x ≤ β → ENNReal.ofReal x < criticalIntensity L := fun x hx =>
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx) (by rwa [ENNReal.ofReal_coe_nnreal])
    have hβ₁β : (β₁ : ℝ) ≤ β := by
      by_contra hcon
      have hlt : (β : ℝ) < β₁ := not_le.1 hcon
      have hle : flowTime L β ≤ flowTime L β₁ :=
        flowTime_mono_real hlt.le (by rwa [ENNReal.ofReal_coe_nnreal])
      have hG := (hT β hβ ((le_max_left _ _).trans hβt)).1
      have := flowTime_strict (NNReal.coe_nonneg β) hlt
        (by rwa [ENNReal.ofReal_coe_nnreal]) hG
      linarith
    have hxn : ∀ x ∈ Set.Icc (β₁ : ℝ) β, ∃ xn : ℝ≥0, (xn : ℝ) = x ∧
        (xn : ℝ≥0∞) < criticalIntensity L ∧ max T t' ≤ flowTime L xn := by
      intro x hx
      have hx0 : 0 ≤ x := (NNReal.coe_nonneg β₁).trans hx.1
      have hcoe : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
      have hcr : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L := by
        have := hcrit x hx.2
        exact this
      refine ⟨x.toNNReal, hcoe, hcr, ?_⟩
      rw [hcoe]
      exact hβ₁t.trans (flowTime_mono_real hx.1 (hcrit x hx.2))
    have hSig : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L → t' ≤ flowTime L x →
        |∑ I ∈ (univ : Finset (Fin (n + 1 + 2))).powerset.filter
          (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card),
          b (I.card - 1) x * b (Iᶜ.card - 1) x| ≤ (2 : ℝ) ^ (n + 3) * C' ^ 2 := by
      intro x hx htx
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ I ∈ (univ : Finset (Fin (n + 1 + 2))).powerset.filter
          (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card),
          |b (I.card - 1) x * b (Iᶜ.card - 1) x| ≤ C' ^ 2 := by
        intro I hI
        have hI2 := (Finset.mem_filter.1 hI).2
        have hc : I.card + Iᶜ.card = n + 3 := by
          simp
        rw [abs_mul, sq]
        exact mul_le_mul (hC' x hx htx _ (by omega)) (hC' x hx htx _ (by omega)) (abs_nonneg _)
          hC'pos.le
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := Finset.card_filter_le ((univ : Finset (Fin (n + 1 + 2))).powerset)
        (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
      have h2 : ((2 ^ (n + 1 + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (n + 3) := by push_cast; ring
      rw [← h2]
      exact_mod_cast this
    have key := barrier (y := b (n + 1)) (q := fun x => flowG L x * chiReal L x)
      (A := fun x => ((n + 1 : ℕ) : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) * vRate L x)
      (g := fun x => timeDeriv L (b (n + 1)) x +
        (((n + 1 : ℕ) : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) * vRate L x) * b (n + 1) x)
      (a := (β₁ : ℝ)) (c := (β : ℝ)) (K := K) hβ₁β (NNReal.coe_nonneg β₁) ?_ ?_ ?_ ?_ ?_ hK0
    · exact key.trans (le_max_right _ _)
    · intro x hx
      obtain ⟨xn, rfl, hxc, hxt⟩ := hxn x hx
      exact (hT xn hxc ((le_max_left _ _).trans hxt)).2.1
    · intro x hx
      obtain ⟨xn, rfl, hxc, hxt⟩ := hxn x hx
      exact mul_pos (hT xn hxc ((le_max_left _ _).trans hxt)).1
        (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal]))
    · intro x hx
      obtain ⟨xn, rfl, hxc, hxt⟩ := hxn x hx
      have hpos : 0 < flowG L xn * chiReal L xn := mul_pos
        (hT xn hxc ((le_max_left _ _).trans hxt)).1
        (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal]))
      show _ = (flowG L xn * chiReal L xn) * (timeDeriv L (b (n + 1)) xn +
        (((n + 1 : ℕ) : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) * vRate L xn) * b (n + 1) xn -
        (((n + 1 : ℕ) : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) * vRate L xn) * b (n + 1) xn)
      rw [timeDeriv_eq (b (n + 1)) (NNReal.coe_nonneg xn) (by rwa [ENNReal.ofReal_coe_nnreal])]
      have hG0 : flowG L xn ≠ 0 := (hT xn hxc ((le_max_left _ _).trans hxt)).1.ne'
      have hχ0 : chiReal L xn ≠ 0 := (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])).ne'
      rw [add_sub_cancel_right]
      field_simp
    · intro x hx
      obtain ⟨xn, rfl, hxc, hxt⟩ := hxn x hx
      have h4 := (hT xn hxc ((le_max_left _ _).trans hxt)).2.2.1
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have := (abs_lt.1 h4).1
      show 1 / 2 ≤ ((n + 1 : ℕ) : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) * vRate L xn
      push_cast at this ⊢
      nlinarith
    · intro x hx
      obtain ⟨xn, rfl, hxc, hxt⟩ := hxn x hx
      have h4 := (hT xn hxc ((le_max_left _ _).trans hxt)).2.2.2
      have h5 := hSig xn hxc ((le_max_right _ _).trans hxt)
      show |timeDeriv L (b (n + 1)) xn +
        (((n + 1 : ℕ) : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) * vRate L xn) * b (n + 1) xn| ≤ K
      set S := ∑ I ∈ (univ : Finset (Fin (n + 1 + 2))).powerset.filter
          (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card),
          b (I.card - 1) xn * b (Iᶜ.card - 1) xn with hS
      have := abs_add_le (timeDeriv L (b (n + 1)) xn +
        (((n + 1 : ℕ) : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) * vRate L xn) * b (n + 1) xn - S) S
      rw [sub_add_cancel] at this
      linarith

theorem mt_zero_re {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    (markedTransform L (β : ℝ).toNNReal (n := m) 0 (by simp)).re =
      volumeBiasedReal L β (fun A => normalizedVolume L β A ^ m) := by
  rw [Real.toNNReal_coe]
  exact (congrArg Complex.re (markedTransform_zero hβ m)).trans (Complex.ofReal_re _)

end Auxiliary2512
/-- Zero-frequency transforms are real. At k = n+2 ≥ 4 the exact coefficient after collecting
singletons is k-3+(k-2)v. The error in the lower-order forcing and the perturbation of the damping
both tend to zero. -/
theorem zero_frequency_transforms_bounded_by_damped_recursion_of_inputs_v2
    (h_marked_transform_factorized_equation :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ),
        ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          t₀ ≤ flowTime L β →
          ∀ (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
            (∀ i, torusFreqNorm (h i) * corrLength L β ≤ R) →
            let F := fun b : ℝ => markedTransform L b.toNNReal h hh
            let parts := (univ : Finset (Fin (n + 2))).powerset.filter
              (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
            let sub := fun (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) =>
              let g : Fin (I.card - 1 + 1) → UnitAddTorus (Fin 6) :=
                fun i => h ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm i)
              markedTransform L β (Fin.cons (-∑ i, g i) g) (by rw [Fin.sum_univ_succ]; simp)
            let forcing := ∑ I : parts,
              have hp := (mem_filter.mp I.property).2
              sub I.1 (le_trans (by decide : 1 ≤ 2) hp.2.1) *
                sub (I.1)ᶜ (le_trans (by decide : 1 ≤ 2) hp.2.2)
            let parallel := (∑ i, F22.psiAtFrequency L β (h i) : ℝ)
            0 < flowG L β ∧ DifferentiableWithinAt ℝ F (Set.Ici 0) (β : ℝ) ∧
            ‖(flowG L β * chiReal L β)⁻¹ • derivWithin F (Set.Ici 0) (β : ℝ) +
              (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * F β - (parallel • F β + forcing)‖ < ε)
    (h_occupation_continuation_and_operator_limit :
      ∀ (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar) (δe : ℝ)
        (_hδe : 0 < δe) (_hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
      let M := 4 * Bbar
      ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
      ∃ K K' : ℕ → ℝ,
      ∀ (ε ς τ W P wide : ℝ),
        0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
      ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
      ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
      ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
      ∀ Klook : ℝ, 0 ≤ Klook →
      ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
        0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
      ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
        radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
      ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
      ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
      ∃ Cfixed > (0 : ℝ),
      ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
        (∀ T ≥ entryS0 L,
          EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
          ClockStoppedBounds L δ M (entryS0 L) T ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (entryS0 L) T →
            flowB L β ≤ M / 2 ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
              volumeMoment L β k < ⊤ ∧
              (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
        ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
            |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
            ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
              F22.operatorProfileError L β θ < ENNReal.ofReal ε') :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let b := fun (n : ℕ) (c : ℝ) =>
        (markedTransform L c.toNNReal (n := n) 0 (by simp)).re
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        markedTransform L β (n := 0) 0 (by simp) = 1 ∧
        markedTransform L β (n := 1) 0 (by simp) = 1) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          DifferentiableWithinAt ℝ (b n) (Set.Ici 0) (β : ℝ) ∧
          |(n : ℝ) * vRate L β| < ε ∧
          |timeDeriv L (b n) β + ((n : ℝ) - 1 + (n : ℝ) * vRate L β) * b n β -
            ∑ I ∈ parts, b (I.card - 1) β * b (Iᶜ.card - 1) β| < ε) ∧
      ∀ n : ℕ, ∃ t₀ : ℝ, ∃ C > (0 : ℝ), ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        ‖markedTransform L β (n := n) 0 (by simp)‖ ≤ C := by
  obtain ⟨L₁, hL₁⟩ := h_marked_transform_factorized_equation
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, hCe, hCbd, K, K', hK⟩ :=
    h_occupation_continuation_and_operator_limit 1e-8 2 (by norm_num) le_rfl (by norm_num)
      1e-10 (by norm_num) (by norm_num) 0
  obtain ⟨rankMax, -, -, -, γ, ce, hγ, hce, hK2⟩ :=
    hK 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r₁, a₁, r₂, a₂, hr₁, ha₁, hr₂, ha₂, hK3⟩ := hK2 0 0 0 0 1 le_rfl (0 : ℝ) le_rfl
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, hCf, Cmom, hCm, L₂, -, hL₂⟩ :=
    hK3 r₁ a₁ r₂ a₂ le_rfl le_rfl le_rfl le_rfl
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  intro b
  have hv : ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      t₀ ≤ flowTime L β → |vRate L β| < ε := by
    intro ε hε
    obtain ⟨t, -, ht⟩ := (hL₂ L ((le_max_right _ _).trans hL)).2.2.2 0 le_rfl ε hε
    refine ⟨t, fun β hβ h => lt_of_le_of_lt ?_ (ht β hβ h).1⟩
    have := abs_nonneg (flowLambda L β)
    have := abs_nonneg (uRate L β)
    linarith
  have hrec := Auxiliary2512.clause2 (hL₁ L ((le_max_left _ _).trans hL)) hv
  have hone : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      markedTransform L β (n := 0) 0 (by simp) = 1 ∧
      markedTransform L β (n := 1) 0 (by simp) = 1 := by
    intro β hβ
    refine ⟨?_, ?_⟩
    · have h0 := markedTransform_zero hβ 0
      simp only [pow_zero, Auxiliary49.volumeBiasedReal_one hβ, Complex.ofReal_one] at h0
      exact h0
    · exact markedTransform_three_zero hβ
  have hb0 : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → |b 0 β| ≤ 1 ∧ |b 1 β| ≤ 1 := by
    intro β hβ
    have e0 : b 0 β = 1 := by
      show (markedTransform L (β : ℝ).toNNReal (n := 0) 0 (by simp)).re = 1
      rw [Real.toNNReal_coe, (hone β hβ).1]; simp
    have e1 : b 1 β = 1 := by
      show (markedTransform L (β : ℝ).toNNReal (n := 1) 0 (by simp)).re = 1
      rw [Real.toNNReal_coe, (hone β hβ).2]; simp
    rw [e0, e1]; simp
  refine ⟨hone, fun n hn ε hε => ?_, fun n => ?_⟩
  · obtain ⟨t, ht⟩ := hrec n hn ε hε
    exact ⟨t, fun β hβ h => (ht β hβ h).2⟩
  · obtain ⟨t, C, hC, h⟩ := Auxiliary2512.bound_all b hb0 hrec n
    refine ⟨t, C, hC, fun β hβ ht => ?_⟩
    have := h β hβ ht n le_rfl
    have e : markedTransform L β (n := n) 0 (by simp) = ((b n β : ℝ) : ℂ) := by
      rw [show b n β = _ from Auxiliary2512.mt_zero_re hβ n]
      exact markedTransform_zero hβ n
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact this

end Z6

end
