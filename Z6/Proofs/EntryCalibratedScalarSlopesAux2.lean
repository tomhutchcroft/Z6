module

public import Mathlib
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.EntryCalibratedScalarSlopesAux

/-! # Assembly of the damped integration along the entry window -/

public section

open Set Filter
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary603

/-- Damped integration of one scalar slope error from the level `s₀/8` to a later point. -/
theorem decay {L : ℕ} {b₁ β : ℝ} (hab : b₁ ≤ β) {e α : ℝ → ℝ} {ρ K : ℝ}
    (hΔ : entryS0 L / 8 ≤ flowTime L β - flowTime L b₁)
    (hdt : ∀ x ∈ Icc b₁ β, HasDerivAt (flowTime L) (flowG L x * chiReal L x) x)
    (hT : ∀ x ∈ Icc b₁ β, 0 ≤ flowG L x * chiReal L x)
    (hde : ∀ x ∈ Icc b₁ β,
      HasDerivAt e (timeDeriv L e x * (flowG L x * chiReal L x)) x)
    (hr : ∀ x ∈ Icc b₁ β, |timeDeriv L e x + (1 + α x) * e x| ≤ ρ)
    (hα : ∀ x ∈ Icc b₁ β, |α x| ≤ 1 / 2) (hK : |e b₁| ≤ K) :
    e β ^ 2 ≤ 4 * ρ ^ 2 + K ^ 2 * Real.exp (-(entryS0 L / 16)) := by
  have hb := barrier (t := flowTime L) (e := e) (T := fun x => flowG L x * chiReal L x)
    (r := fun x => timeDeriv L e x + (1 + α x) * e x) (α := α) hab hdt hT
    (fun x hx => (hde x hx).congr_deriv (by ring)) hr hα
  refine hb.trans ?_
  have h1 : e b₁ ^ 2 ≤ K ^ 2 := by
    have := abs_le.1 hK
    nlinarith [this.1, this.2]
  have h2 : Real.exp (-(flowTime L β - flowTime L b₁) / 2) ≤ Real.exp (-(entryS0 L / 16)) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 := Real.exp_pos (-(flowTime L β - flowTime L b₁) / 2)
  have h4 : e b₁ ^ 2 * Real.exp (-(flowTime L β - flowTime L b₁) / 2) ≤
      K ^ 2 * Real.exp (-(entryS0 L / 16)) :=
    mul_le_mul h1 h2 h3.le (sq_nonneg K)
  linarith

/-- The facts needed at one point of the window `[s₀/8, s₀]` of the entry history. -/
structure PF (L : ℕ) (C₂ c ε x : ℝ) : Prop where
  G_pos : 0 < flowG L x
  chi_pos : 0 < chiReal L x
  lam_pos : 0 < flowLambda L x
  dt : DifferentiableWithinAt ℝ (flowTime L) (Ici 0) x
  dl : DifferentiableWithinAt ℝ (flowLambda L) (Ici 0) x
  dv : DifferentiableWithinAt ℝ (vRate L) (Ici 0) x
  du : DifferentiableWithinAt ℝ (uRate L) (Ici 0) x
  tdl : timeDeriv L (flowLambda L) x = (2 * vRate L x - 3 * uRate L x) * flowLambda L x
  res : |timeDeriv L (fun b => vRate L b + 6 * flowLambda L b) x +
        (1 + (gRate L x + vRate L x / 3)) * (vRate L x + 6 * flowLambda L x)| +
      |timeDeriv L (fun b => uRate L b + flowLambda L b / 2) x +
        (1 + (gRate L x + uRate L x)) * (uRate L x + flowLambda L x / 2)| ≤
      5 * (ε * flowLambda L x) +
        20 * ((|gRate L x| + |vRate L x| + |uRate L x|) * flowLambda L x)
  force : |gRate L x + 3 * flowLambda L x| ≤ ε * flowLambda L x
  lo : c * entryJ L ≤ flowLambda L x
  hi : flowLambda L x ≤ C₂ * entryJ L
  S : |gRate L x| + |vRate L x| + |uRate L x| ≤ C₂ * entryJ L

/-- The damped integration: the slope errors at a late point are small. -/
theorem assemble {L : ℕ} (hL : 1 ≤ L) {C₂ c ε γ : ℝ} (hC₂ : 0 < C₂) (hc : 0 < c)
    (hε : 0 ≤ ε) (hj : C₂ * entryJ L ≤ 1 / 4)
    (hsmall : 4 * (entryJ L * (5 * ε * C₂ + 20 * C₂ ^ 2 * entryJ L)) ^ 2 +
      (7 * C₂ * entryJ L) ^ 2 * Real.exp (-(entryS0 L / 16)) ≤ (γ * (c * entryJ L)) ^ 2)
    (hγ : 0 ≤ γ) (hlog : Real.log 2 < entryS0 L / 8)
    (hwin : ∀ x : ℝ, 1 / 2 ≤ x → ENNReal.ofReal x < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L x → flowTime L x ≤ entryS0 L → PF L C₂ c ε x)
    {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L)
    (hlow : entryS0 L / 4 ≤ flowTime L β) (hhigh : flowTime L β ≤ entryS0 L) :
    1 / 2 ≤ β ∧ |vRate L β + 6 * flowLambda L β| ≤ γ * flowLambda L β ∧
      |uRate L β + flowLambda L β / 2| ≤ γ * flowLambda L β := by
  have hj0 : 0 ≤ entryJ L := (entryJ_pos hL).le
  have hs0 : 0 ≤ entryS0 L := by rw [entryS0]; positivity
  obtain ⟨hhalf, b₁, hb₁, htb₁⟩ := exists_start hL hβ hlog (by linarith)
  have hmem : ∀ x ∈ Icc b₁ β, 1 / 2 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      entryS0 L / 8 ≤ flowTime L x ∧ flowTime L x ≤ entryS0 L := by
    intro x hx
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx.2) hβ
    refine ⟨hb₁.1.trans hx.1, hxc, ?_, ?_⟩
    · rw [← htb₁]; exact flowTime_mono hx.1 hxc
    · exact (flowTime_mono hx.2 hβ).trans hhigh
  have hPF : ∀ x ∈ Icc b₁ β, PF L C₂ c ε x := fun x hx =>
    let h := hmem x hx
    hwin x h.1 h.2.1 h.2.2.1 h.2.2.2
  have hΔ : entryS0 L / 8 ≤ flowTime L β - flowTime L b₁ := by linarith
  have hdt : ∀ x ∈ Icc b₁ β, HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := fun x hx =>
    hasDerivAt_flowTime (by linarith [(hmem x hx).1]) (hmem x hx).2.1
  have hT : ∀ x ∈ Icc b₁ β, 0 ≤ flowG L x * chiReal L x := fun x hx =>
    (mul_pos (hPF x hx).G_pos (hPF x hx).chi_pos).le
  have hρ : ∀ x ∈ Icc b₁ β, 5 * (ε * flowLambda L x) +
      20 * ((|gRate L x| + |vRate L x| + |uRate L x|) * flowLambda L x) ≤
      entryJ L * (5 * ε * C₂ + 20 * C₂ ^ 2 * entryJ L) := by
    intro x hx
    have p := hPF x hx
    have h1 : ε * flowLambda L x ≤ ε * (C₂ * entryJ L) := mul_le_mul_of_nonneg_left p.hi hε
    have h2 : (|gRate L x| + |vRate L x| + |uRate L x|) * flowLambda L x ≤
        (C₂ * entryJ L) * (C₂ * entryJ L) :=
      mul_le_mul p.S p.hi p.lam_pos.le (by positivity)
    nlinarith
  have hα1 : ∀ x ∈ Icc b₁ β, |gRate L x + vRate L x / 3| ≤ 1 / 2 := by
    intro x hx
    have p := hPF x hx
    have h1 := abs_add_le (gRate L x) (vRate L x / 3)
    have h2 : |vRate L x / 3| = |vRate L x| / 3 := by rw [abs_div]; norm_num
    linarith [abs_nonneg (gRate L x), abs_nonneg (vRate L x), abs_nonneg (uRate L x), p.S]
  have hα2 : ∀ x ∈ Icc b₁ β, |gRate L x + uRate L x| ≤ 1 / 2 := by
    intro x hx
    have p := hPF x hx
    have h1 := abs_add_le (gRate L x) (uRate L x)
    linarith [abs_nonneg (gRate L x), abs_nonneg (vRate L x), abs_nonneg (uRate L x), p.S]
  have hdiff : ∀ {f : ℝ → ℝ}, (∀ x ∈ Icc b₁ β, DifferentiableWithinAt ℝ f (Ici 0) x) →
      ∀ x ∈ Icc b₁ β, HasDerivAt f (timeDeriv L f x * (flowG L x * chiReal L x)) x :=
    fun hf x hx => hasDerivAt_of_timeDeriv (by linarith [(hmem x hx).1]) (hmem x hx).2.1
      (hPF x hx).G_pos (hf x hx)
  have hdV : ∀ x ∈ Icc b₁ β, DifferentiableWithinAt ℝ
      (fun b => vRate L b + 6 * flowLambda L b) (Ici 0) x := fun x hx =>
    (hPF x hx).dv.add ((hPF x hx).dl.const_mul 6)
  have hdS : ∀ x ∈ Icc b₁ β, DifferentiableWithinAt ℝ
      (fun b => uRate L b + flowLambda L b / 2) (Ici 0) x := fun x hx =>
    (hPF x hx).du.add ((hPF x hx).dl.div_const 2)
  have hβmem : β ∈ Icc b₁ β := ⟨hb₁.2, le_rfl⟩
  have hb₁mem : b₁ ∈ Icc b₁ β := ⟨le_rfl, hb₁.2⟩
  have pβ := hPF β hβmem
  have pb := hPF b₁ hb₁mem
  have hρ0 : 0 ≤ entryJ L * (5 * ε * C₂ + 20 * C₂ ^ 2 * entryJ L) := by positivity
  have hfin : ∀ E : ℝ, E ^ 2 ≤ (γ * flowLambda L β) ^ 2 → |E| ≤ γ * flowLambda L β := by
    intro E hE
    have h0 : 0 ≤ γ * flowLambda L β := mul_nonneg hγ pβ.lam_pos.le
    exact abs_le.2 (abs_le_of_sq_le_sq' hE h0)
  have hcmp : (γ * (c * entryJ L)) ^ 2 ≤ (γ * flowLambda L β) ^ 2 := by
    have := pβ.lo
    have h0 : 0 ≤ γ * (c * entryJ L) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hγ]
  have hK1 : |vRate L b₁ + 6 * flowLambda L b₁| ≤ 7 * C₂ * entryJ L := by
    have h1 := abs_add_le (vRate L b₁) (6 * flowLambda L b₁)
    have h2 : |6 * flowLambda L b₁| = 6 * flowLambda L b₁ := by
      rw [abs_of_pos]; have := pb.lam_pos; positivity
    linarith [abs_nonneg (gRate L b₁), abs_nonneg (vRate L b₁), abs_nonneg (uRate L b₁), pb.S,
      pb.hi]
  have hK2 : |uRate L b₁ + flowLambda L b₁ / 2| ≤ 7 * C₂ * entryJ L := by
    have h1 := abs_add_le (uRate L b₁) (flowLambda L b₁ / 2)
    have h2 : |flowLambda L b₁ / 2| = flowLambda L b₁ / 2 := by
      rw [abs_of_pos]; have := pb.lam_pos; positivity
    linarith [abs_nonneg (gRate L b₁), abs_nonneg (vRate L b₁), abs_nonneg (uRate L b₁), pb.S,
      pb.hi]
  have hrV : ∀ x ∈ Icc b₁ β, |timeDeriv L (fun b => vRate L b + 6 * flowLambda L b) x +
      (1 + (gRate L x + vRate L x / 3)) * (vRate L x + 6 * flowLambda L x)| ≤
      entryJ L * (5 * ε * C₂ + 20 * C₂ ^ 2 * entryJ L) := fun x hx => by
    have := (hPF x hx).res
    have := hρ x hx
    linarith [abs_nonneg (timeDeriv L (fun b => uRate L b + flowLambda L b / 2) x +
          (1 + (gRate L x + uRate L x)) * (uRate L x + flowLambda L x / 2))]
  have hrS : ∀ x ∈ Icc b₁ β, |timeDeriv L (fun b => uRate L b + flowLambda L b / 2) x +
      (1 + (gRate L x + uRate L x)) * (uRate L x + flowLambda L x / 2)| ≤
      entryJ L * (5 * ε * C₂ + 20 * C₂ ^ 2 * entryJ L) := fun x hx => by
    have := (hPF x hx).res
    have := hρ x hx
    linarith [abs_nonneg (timeDeriv L (fun b => vRate L b + 6 * flowLambda L b) x +
        (1 + (gRate L x + vRate L x / 3)) * (vRate L x + 6 * flowLambda L x))]
  refine ⟨hhalf, hfin _ ?_, hfin _ ?_⟩
  · have := decay hb₁.2 hΔ hdt hT (hdiff hdV) hrV hα1 hK1
    linarith
  · have := decay hb₁.2 hΔ hdt hT (hdiff hdS) hrS hα2 hK2
    linarith

theorem tendsto_entryS0 : Tendsto entryS0 atTop atTop := by
  have h : Tendsto (fun L : ℕ => Real.log (rangeCount L)) atTop atTop := tendsto_log_rangeCount
  refine tendsto_atTop_mono (fun L => ?_) h
  rw [entryS0_eq]
  have : 0 ≤ Real.log (rangeCount L) := Real.log_natCast_nonneg _
  nlinarith

theorem tendsto_entryR : Tendsto entryR atTop atTop := by
  have h : Tendsto (fun L : ℕ => Real.log (rangeCount L)) atTop atTop := tendsto_log_rangeCount
  refine tendsto_atTop_mono (fun L => ?_) h
  rw [entryR_eq]
  have : 0 ≤ Real.log (rangeCount L) := Real.log_natCast_nonneg _
  linarith

theorem tendsto_entryJ : Tendsto entryJ atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => ((rangeCount L : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono two_mul_le_rangeCount
      (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
  exact tendsto_inv_atTop_zero.comp h

theorem tendsto_exp_entryS0 : Tendsto (fun L => Real.exp (-(entryS0 L / 16))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_entryS0.atTop_div_const (by norm_num))

theorem small_aux {j C₂ ε Q X γ c : ℝ} (hj0 : 0 ≤ j) (hC₂ : 0 < C₂) (hε : 0 ≤ ε)
    (h1 : 5 * ε * C₂ ≤ Q / 8) (h2 : 20 * C₂ ^ 2 * j ≤ Q / 8)
    (hX : 49 * C₂ ^ 2 * X ≤ Q ^ 2 / 2) (hQ : Q = γ * c) :
    4 * (j * (5 * ε * C₂ + 20 * C₂ ^ 2 * j)) ^ 2 + (7 * C₂ * j) ^ 2 * X ≤
      (γ * (c * j)) ^ 2 := by
  have hA : 5 * ε * C₂ + 20 * C₂ ^ 2 * j ≤ Q / 4 := by linarith
  have hA0 : 0 ≤ 5 * ε * C₂ + 20 * C₂ ^ 2 * j := by positivity
  have h3 : j * (5 * ε * C₂ + 20 * C₂ ^ 2 * j) ≤ j * (Q / 4) :=
    mul_le_mul_of_nonneg_left hA hj0
  have h4 : (j * (5 * ε * C₂ + 20 * C₂ ^ 2 * j)) ^ 2 ≤ (j * (Q / 4)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (7 * C₂ * j) ^ 2 * X = j ^ 2 * (49 * C₂ ^ 2 * X) := by ring
  have h6 : (γ * (c * j)) ^ 2 = j ^ 2 * Q ^ 2 := by rw [hQ]; ring
  rw [h5, h6]
  have h7 : j ^ 2 * (49 * C₂ ^ 2 * X) ≤ j ^ 2 * (Q ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hX (sq_nonneg j)
  nlinarith [sq_nonneg j, sq_nonneg Q]

/-- The conclusion of the entry slope transfer from the point facts and the slope errors. -/
theorem conclusion {L : ℕ} {C₂ c ε γ δ : ℝ} (hC₂ : 0 < C₂) (hc0 : 0 < c) (hδ : 0 < δ)
    (hε1 : ε ≤ δ / 20) (hγdef : γ = δ / 56) {β : ℝ} (pβ : PF L C₂ c ε β)
    (hV : |vRate L β + 6 * flowLambda L β| ≤ γ * flowLambda L β)
    (hS : |uRate L β + flowLambda L β / 2| ≤ γ * flowLambda L β) :
    let lam := flowLambda L β
    let eV (b : ℝ) := vRate L b + 6 * flowLambda L b
    let eS (b : ℝ) := uRate L b + flowLambda L b / 2
    let aV := gRate L β + vRate L β / 3
    let aS := gRate L β + uRate L β
    0 < lam ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ eV (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ eS (Set.Ici 0) β ∧
      |aV| + |aS| ≤ (2 * C₂ + 20 * C₂ / c + 1) * entryJ L ∧
      |timeDeriv L eV β + (1 + aV) * eV β| +
        |timeDeriv L eS β + (1 + aS) * eS β| ≤
          δ * lam / 4 + (2 * C₂ + 20 * C₂ / c + 1) * lam ^ 2 ∧
      timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * lam ∧
      |gRate L β / lam + 3| + |vRate L β / lam + 6| + |uRate L β / lam + 1 / 2| +
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δ / 4 := by
  intro lam eV eS aV aS
  have hlam := pβ.lam_pos
  have hj0 : 0 ≤ entryJ L := by
    have := pβ.lo
    have h2 := pβ.hi
    by_contra h
    have h' : entryJ L < 0 := not_le.1 h
    nlinarith
  have hjl : entryJ L ≤ flowLambda L β / c := by
    rw [le_div_iff₀ hc0]; linarith [pβ.lo]
  have hSj : |gRate L β| + |vRate L β| + |uRate L β| ≤ C₂ * entryJ L := pβ.S
  refine ⟨hlam, pβ.G_pos, pβ.chi_pos, pβ.dt, pβ.dl,
    pβ.dv.add (pβ.dl.const_mul 6), pβ.du.add (pβ.dl.div_const 2), ?_, ?_, pβ.tdl, ?_⟩
  · have h1 := abs_add_le (gRate L β) (vRate L β / 3)
    have h2 : |vRate L β / 3| = |vRate L β| / 3 := by rw [abs_div]; norm_num
    have h3 := abs_add_le (gRate L β) (uRate L β)
    have h4 : 0 ≤ 20 * C₂ / c := by positivity
    have h5 : (2 * C₂) * entryJ L ≤ (2 * C₂ + 20 * C₂ / c + 1) * entryJ L := by
      have := mul_nonneg h4 hj0
      nlinarith
    show |gRate L β + vRate L β / 3| + |gRate L β + uRate L β| ≤ _
    linarith [abs_nonneg (gRate L β), abs_nonneg (vRate L β), abs_nonneg (uRate L β)]
  · have h1 : (|gRate L β| + |vRate L β| + |uRate L β|) * flowLambda L β ≤
        (C₂ * (flowLambda L β / c)) * flowLambda L β :=
      mul_le_mul (hSj.trans (mul_le_mul_of_nonneg_left hjl hC₂.le)) le_rfl hlam.le (by positivity)
    have h2 : (C₂ * (flowLambda L β / c)) * flowLambda L β =
        (C₂ / c) * flowLambda L β ^ 2 := by ring
    have h3 : 5 * (ε * flowLambda L β) ≤ δ * flowLambda L β / 4 := by
      have := mul_le_mul_of_nonneg_right hε1 hlam.le
      linarith
    have h4' : 20 * (C₂ / c) * flowLambda L β ^ 2 ≤
        (2 * C₂ + 20 * C₂ / c + 1) * flowLambda L β ^ 2 := by
      have : 20 * (C₂ / c) = 20 * C₂ / c := by ring
      rw [this]
      have h6 : 0 ≤ flowLambda L β ^ 2 := sq_nonneg _
      have h7 : 0 ≤ C₂ * flowLambda L β ^ 2 := by positivity
      nlinarith
    have hres := pβ.res
    show |timeDeriv L (fun b => vRate L b + 6 * flowLambda L b) β +
        (1 + (gRate L β + vRate L β / 3)) * (vRate L β + 6 * flowLambda L β)| +
      |timeDeriv L (fun b => uRate L b + flowLambda L b / 2) β +
        (1 + (gRate L β + uRate L β)) * (uRate L β + flowLambda L β / 2)| ≤
      δ * flowLambda L β / 4 + (2 * C₂ + 20 * C₂ / c + 1) * flowLambda L β ^ 2
    linarith
  · have hfb := final_bound (ε := ε) (γ := γ) hlam pβ.tdl pβ.force hV hS
    have : ε + 7 * γ ≤ δ / 4 := by rw [hγdef]; linarith
    exact hfb.trans this

end Auxiliary603
end Z6
