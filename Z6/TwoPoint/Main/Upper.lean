module

public import Z6.TwoPoint.Main.Basics
public import Z6.TwoPoint.Lower

/-!
# Closure of the upper bound

Source: `tp:upper`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-- The conclusion of `differential` at fixed range and parameter. -/
structure DiffBound (L : ℕ) (α C c η t₁ r₁ : ℝ) : Prop where
  hC : 0 < C
  hc : 0 < c
  hη : 0 < η
  ht₁ : 1 ≤ t₁
  hr₁ : 6 ≤ r₁
  bound : ∀ N ≥ t₁, ∀ t ∈ Icc t₁ N, ∀ x : Pt, r₁ ≤ rad x →
      0 ≤ unitFactor L t (rad x) * smoothKernelH (t^(-α)) (rad x / len L t) ∧
      unitFactor L t (rad x) * smoothKernelH (t^(-α)) (rad x / len L t) ≤
        C * envelope η c (rad x / len L t) ∧
      |deriv (relTau L x) t - unitFactor L t (rad x) * smoothKernelH (t^(-α)) (rad x / len L t)| ≤
        C * supRel L N * t^(-η) * envelope η c (rad x / len L t)

/-- The conclusion of `upper` at fixed range. -/
structure UpBound (L : ℕ) (βc : ℝ≥0) (C c η t₁ r₁ : ℝ) : Prop where
  hC : 0 < C
  hc : 0 < c
  hη : 0 < η
  ht₁ : 1 ≤ t₁
  hr₁ : 6 ≤ r₁
  bound : ∀ t ≥ t₁, ∀ x : Pt, 2 ≤ rad x → relTau L x t ≤ C * Real.exp (-c * (rad x / len L t))
  crit : ∀ u ≥ t₁, ∀ x : Pt, r₁ ≤ rad x →
    tau L βc x / gaugeU (rad x) - relTau L x u ∈ Icc 0 (C * (rad x / len L u)^η)

variable {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ}

/-- From some time on the length has the slope bounds. -/
theorem Clock.slope_from (H : Clock L βc cG cS) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t ≥ T,
      ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 H.slope
  exact ⟨max T 1, le_max_right _ _, fun t ht => (hT t ((le_max_left _ _).trans ht)).2⟩

theorem Clock.len_mono_late (H : Clock L βc cG cS) {T : ℝ} (hT1 : 1 ≤ T)
    (hT : ∀ t ≥ T, ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t)
    {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) : len L s ≤ len L t := by
  have hm : MonotoneOn (fun s => Real.log (len L s)) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) ?_ ?_ ?_
    · intro x hx
      obtain ⟨u, -, hu⟩ := hT x hx
      exact hu.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      obtain ⟨u, -, hu⟩ := hT x (le_of_lt hx)
      exact hu.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      obtain ⟨u, hu1, hu⟩ := hT x (le_of_lt hx)
      rw [hu.deriv]
      linarith [hu1.1]
  have h := hm hs (hs.trans hst) hst
  exact (Real.log_le_log_iff (H.len_pos (by linarith)) (H.len_pos (by linarith))).1 h

/-- The assumptions of `integrateBounds` hold for the ratio of a fixed radius to the length. -/
theorem Clock.ratio_ok (H : Clock L βc cG cS) {T : ℝ} (hT1 : 1 ≤ T)
    (hT : ∀ t ≥ T, ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : T ≤ t) :
    0 < r / len L t ∧ ContDiffAt ℝ 1 (fun s => r / len L s) t ∧
      deriv (fun s => Real.log (r / len L s)) t ≤ -(1/3 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hl := H.len_pos ht0
  refine ⟨by positivity, contDiffAt_const.div (H.len_diff t ht0) hl.ne', ?_⟩
  obtain ⟨u, hu, hd⟩ := hT t ht
  have h1 : (fun s => Real.log (r / len L s)) =ᶠ[𝓝 t]
      fun s => Real.log r - Real.log (len L s) := by
    filter_upwards [lt_mem_nhds ht0] with s hs
    rw [Real.log_div hr.ne' (H.len_pos hs).ne']
  rw [h1.deriv_eq, (hd.const_sub (Real.log r)).deriv]
  linarith [hu.1]

/-- Increment of the rescaled two-point function over a late interval, before absorption. -/
theorem Clock.increment (H : Clock L βc cG cS) {α C c η t₁ r₁ T I : ℝ}
    (D : DiffBound L α C c η t₁ r₁) (hT1 : 1 ≤ T) (htT : t₁ ≤ T)
    (hT : ∀ t ≥ T, ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t)
    (hI : ∀ (a u : ℝ) (ρ : ℝ → ℝ), a ≤ u →
      (∀ t ∈ Icc a u, 0 < ρ t ∧ ContDiffAt ℝ 1 ρ t ∧
        deriv (fun s => Real.log (ρ s)) t ≤ -(1/3 : ℝ)) →
      (∫ t in a..u, envelope η c (ρ t)) ≤
        I * min ((ρ a)^η) (Real.exp (-c * ρ u / 2)))
    {a N : ℝ} (ha : T ≤ a) (haN : a ≤ N) (x : Pt) (hx : r₁ ≤ rad x) :
    relTau L x N - relTau L x a ≤ C * (1 + supRel L N * a ^ (-η)) *
      (I * min ((rad x / len L a)^η) (Real.exp (-c * (rad x / len L N) / 2))) := by
  have hr0 : 0 < rad x := by linarith [D.hr₁]
  have hC := D.hC
  have hcap := one_le_supRel L N
  have ha0 : 0 < a := by linarith
  have hok : ∀ t ∈ Icc a N, 0 < rad x / len L t ∧ ContDiffAt ℝ 1 (fun s => rad x / len L s) t ∧
      deriv (fun s => Real.log (rad x / len L s)) t ≤ -(1/3 : ℝ) := fun t ht =>
    H.ratio_ok hT1 hT hr0 (ha.trans ht.1)
  have hcont : ContinuousOn (fun t => envelope η c (rad x / len L t)) (Icc a N) := by
    intro t ht
    have h1 := (hok t ht).2.1.continuousAt
    have h2 : ContinuousAt (fun t => envelope η c (rad x / len L t)) t := by
      unfold envelope
      exact (h1.rpow_const (Or.inl (hok t ht).1.ne')).mul
        ((h1.const_mul (-c)).rexp)
    exact h2.continuousWithinAt
  set M := C * (1 + supRel L N * a ^ (-η)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hder : ∀ t ∈ Icc a N, HasDerivAt (relTau L x) (deriv (relTau L x) t) t := fun t ht =>
    (H.hasDeriv_relTau (by linarith [ht.1]) x).differentiableAt.hasDerivAt
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := relTau L x) (g' := deriv (relTau L x))
    (φ := fun t => M * envelope η c (rad x / len L t)) haN
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
    ((hcont.const_mul M).integrableOn_Icc) (by
      intro t ht
      have ht' : t ∈ Icc a N := ⟨ht.1.le, ht.2.le⟩
      obtain ⟨-, h1, h2⟩ := D.bound N (htT.trans (ha.trans haN)) t
        ⟨htT.trans (ha.trans ht'.1), ht'.2⟩ x hx
      have h3 := (abs_le.1 h2).2
      have henv : 0 ≤ envelope η c (rad x / len L t) := by
        have := (hok t ht').1
        unfold envelope; positivity
      have h4 : t ^ (-η) ≤ a ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos ha0 ht'.1 (by linarith [D.hη])
      have h5 : C * supRel L N * t ^ (-η) * envelope η c (rad x / len L t) ≤
          C * supRel L N * a ^ (-η) * envelope η c (rad x / len L t) := by gcongr
      rw [hM]
      linarith)
  refine key.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have := hI a N (fun t => rad x / len L t) haN hok
  gcongr

/-- Source: `tp:upper`. -/
theorem Clock.upper (H : Clock L βc cG cS) {α C c η t₁ r₁ : ℝ}
    (D : DiffBound L α C c η t₁ r₁) :
    ∃ C' c' t₁', UpBound L βc C' c' η t₁' r₁ := by
  obtain ⟨T₀, hT₀1, hT₀⟩ := H.slope_from
  obtain ⟨I, hI, hint⟩ := integrateBounds.2 η c D.hη D.hc
  have hC := D.hC
  have hc := D.hc
  have hη := D.hη
  -- the starting time makes the error absorbable
  have hlim : Tendsto (fun a : ℝ => C * I * a ^ (-η)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hη).const_mul (C * I)
  obtain ⟨a, ha1, ha2⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).and
    (eventually_ge_atTop (max T₀ t₁))).exists
  have haT : T₀ ≤ a := (le_max_left _ _).trans ha2
  have hat : t₁ ≤ a := (le_max_right _ _).trans ha2
  have ha0 : 0 < a := by linarith
  have hT : ∀ t ≥ a, ∃ u ∈ Icc (1/3 : ℝ) (2/3),
      HasDerivAt (fun s => Real.log (len L s)) u t := fun t ht => hT₀ t (haT.trans ht)
  have hla := H.len_pos ha0
  -- the value at the starting time
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := (modelLimits L H.hL).2.2.1 _ (H.sub_int a ha0.le)
  obtain ⟨K, hK, hKU⟩ := exp_le_gaugeU (by positivity : 0 < c₂ / 2)
  set c' := min (c / 2) (c₂ / 2 * len L a) with hc'
  have hc'0 : 0 < c' := by positivity
  have hratio : ∀ N ≥ a, ∀ x : Pt, 2 ≤ rad x → rad x / len L N ≤ rad x / len L a := by
    intro N hN x hx
    have := H.len_mono_late hT₀1 hT₀ haT hN
    gcongr
  have hstart : ∀ N ≥ a, ∀ x : Pt, 2 ≤ rad x →
      relTau L x a ≤ C₂ * K * Real.exp (-c' * (rad x / len L N)) := by
    intro N hN x hx
    have hrN : 0 ≤ rad x / len L N := by
      have := H.len_pos (ha0.trans_le hN); positivity
    rw [relTau, div_le_iff₀ (gaugeU_pos hx)]
    have e1 : Real.exp (-c₂ * rad x) =
        Real.exp (-(c₂ / 2) * rad x) * Real.exp (-(c₂ / 2) * rad x) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(c₂ / 2) * rad x) ≤ Real.exp (-c' * (rad x / len L N)) := by
      refine Real.exp_le_exp.2 ?_
      have h3 : c' * (rad x / len L N) ≤ c₂ / 2 * len L a * (rad x / len L a) :=
        mul_le_mul (min_le_right _ _) (hratio N hN x hx) hrN (by positivity)
      have h4 : c₂ / 2 * len L a * (rad x / len L a) = c₂ / 2 * rad x := by field_simp
      linarith
    have hUp := (gaugeU_pos hx).le
    calc _ ≤ C₂ * Real.exp (-c₂ * rad x) := h2 _ le_rfl x
      _ ≤ C₂ * (K * gaugeU (rad x) * Real.exp (-c' * (rad x / len L N))) := by
          rw [e1]; gcongr; exact hKU _ hx
      _ = _ := by ring
  -- small radii
  have hU₁ : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ N ≥ a, ∀ x : Pt, 2 ≤ rad x → rad x < r₁ →
      relTau L x N ≤ K₁ * Real.exp (-c' * (rad x / len L N)) := by
    have hr0 : 0 < r₁ := by linarith [D.hr₁]
    refine ⟨r₁ ^ 4 * Real.exp (c' * (r₁ / len L a)), by positivity, fun N hN x hx hxr => ?_⟩
    have h3 : relTau L x N ≤ r₁ ^ 4 := by
      rw [relTau, div_le_iff₀ (gaugeU_pos hx)]
      have h4 := one_div_le_gaugeU hx
      have hx0 : 0 < rad x := by linarith
      have h5 : tau L (intAt L N) x ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L (intAt L N) x)
        simpa [tau] using this
      calc _ ≤ (1 : ℝ) := h5
        _ = rad x ^ 4 * (1 / rad x ^ 4) := by field_simp
        _ ≤ r₁ ^ 4 * gaugeU (rad x) := by gcongr
    have h6 : rad x / len L N ≤ r₁ / len L a :=
      (hratio N hN x hx).trans (by gcongr)
    refine h3.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
    nlinarith
  obtain ⟨K₁, hK₁, hsmall⟩ := hU₁
  -- large radii before absorption
  have hlarge : ∀ N ≥ a, ∀ x : Pt, r₁ ≤ rad x →
      relTau L x N ≤ (C₂ * K + C * I * (1 + supRel L N * a ^ (-η))) *
        Real.exp (-c' * (rad x / len L N)) := by
    intro N hN x hx
    have hx2 : 2 ≤ rad x := by linarith [D.hr₁]
    have hrN : 0 ≤ rad x / len L N := by
      have := H.len_pos (ha0.trans_le hN); positivity
    have h3 := H.increment D (hT₀1.trans haT) hat hT hint le_rfl hN x hx
    have h4 : min ((rad x / len L a)^η) (Real.exp (-c * (rad x / len L N) / 2)) ≤
        Real.exp (-c' * (rad x / len L N)) := by
      refine (min_le_right _ _).trans (Real.exp_le_exp.2 ?_)
      have := min_le_left (c / 2) (c₂ / 2 * len L a)
      nlinarith
    have hcap := one_le_supRel L N
    have h5 : C * (1 + supRel L N * a ^ (-η)) *
        (I * min ((rad x / len L a)^η) (Real.exp (-c * (rad x / len L N) / 2))) ≤
        C * (1 + supRel L N * a ^ (-η)) * (I * Real.exp (-c' * (rad x / len L N))) := by
      gcongr
    have h6 := hstart N hN x hx2
    linarith
  -- absorption
  set B := 2 * (1 + (C₂ * K + C * I + K₁)) with hB
  have hB0 : 0 < B := by positivity
  have hcapB : ∀ N ≥ a, supRel L N ≤ B := by
    intro N hN
    have hcap := one_le_supRel L N
    have habs : C * I * (supRel L N * a ^ (-η)) ≤ supRel L N / 2 := by nlinarith
    have h3 : supRel L N ≤ 1 + ((C₂ * K + C * I + K₁) + supRel L N / 2) := by
      refine supRel_le_of_forall (by positivity) fun x hx => ?_
      have hrN : 0 ≤ rad x / len L N := by
        have := H.len_pos (ha0.trans_le hN); positivity
      have he : Real.exp (-c' * (rad x / len L N)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      rcases lt_or_ge (rad x) r₁ with h | h
      · have h4 := hsmall N hN x hx h
        have : K₁ * Real.exp (-c' * (rad x / len L N)) ≤ K₁ := mul_le_of_le_one_right hK₁.le he
        have : 0 < C₂ * K := by positivity
        have : 0 < C * I := by positivity
        linarith
      · have h4 := hlarge N hN x h
        have h5 : (C₂ * K + C * I * (1 + supRel L N * a ^ (-η))) *
            Real.exp (-c' * (rad x / len L N)) ≤ C₂ * K + C * I * (1 + supRel L N * a ^ (-η)) :=
          mul_le_of_le_one_right (by positivity) he
        linarith
    linarith
  have ha21 : a ^ (-η) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hT₀1.trans haT) (by linarith)
  have hMB : ∀ N ≥ a, ∀ s ≥ a, 1 + supRel L N * s ^ (-η) ≤ 1 + B := by
    intro N hN s hs
    have h1 := hcapB N hN
    have hcap := one_le_supRel L N
    have h2 : s ^ (-η) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ((hT₀1.trans haT).trans hs) (by linarith)
    have h3 : 0 ≤ s ^ (-η) := by have : 0 < s := ha0.trans_le hs
                                 positivity
    nlinarith
  refine ⟨C₂ * K + C * I * (1 + B) + K₁, c', a, ?_⟩
  refine ⟨by positivity, hc'0, hη, hT₀1.trans haT, D.hr₁, ?_, ?_⟩
  · intro t ht x hx
    have he := (Real.exp_pos (-c' * (rad x / len L t))).le
    rcases lt_or_ge (rad x) r₁ with h | h
    · refine (hsmall t ht x hx h).trans ?_
      gcongr
      have : 0 < C₂ * K + C * I * (1 + B) := by positivity
      linarith
    · refine (hlarge t ht x h).trans (mul_le_mul_of_nonneg_right ?_ he)
      have h3 : C * I * (1 + supRel L t * a ^ (-η)) ≤ C * I * (1 + B) :=
        mul_le_mul_of_nonneg_left (hMB t ht a le_rfl) (by positivity)
      linarith
  · intro u hu x hx
    have hx2 : 2 ≤ rad x := by linarith [D.hr₁]
    have hu0 : 0 < u := ha0.trans_le hu
    have hlu := H.len_pos hu0
    have hρu : 0 ≤ (rad x / len L u) ^ η := by positivity
    have hlimN : Tendsto (fun N => relTau L x N) atTop (𝓝 (tau L βc x / gaugeU (rad x))) := by
      have h3 := ((modelLimits L H.hL).2.1 x βc H.pos).comp H.int_lim
      exact h3.div_const _
    constructor
    · refine sub_nonneg.2 (ge_of_tendsto hlimN ?_)
      filter_upwards [eventually_ge_atTop u] with N hN
      exact div_le_div_of_nonneg_right (H.tau_mono_time hu0.le hN x) (gaugeU_pos hx2).le
    · refine le_of_tendsto (hlimN.sub_const (relTau L x u)) ?_
      filter_upwards [eventually_ge_atTop u] with N hN
      have hu' : T₀ ≤ u := haT.trans hu
      refine (H.increment D (hT₀1.trans haT) hat hT hint hu hN x hx).trans ?_
      have h3 := hMB N (hu.trans hN) u hu
      have h4 := min_le_left ((rad x / len L u) ^ η) (Real.exp (-c * (rad x / len L N) / 2))
      have hcap := one_le_supRel L N
      calc _ ≤ C * (1 + B) * (I * (rad x / len L u) ^ η) := by gcongr
        _ = C * I * (1 + B) * (rad x / len L u) ^ η := by ring
        _ ≤ _ := by
          have : 0 < C₂ * K := by positivity
          gcongr
          linarith

end Z6.TwoPoint.Main
end
