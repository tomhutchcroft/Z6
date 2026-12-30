module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
public import Z6.Proofs.CoarseHistoryCalibrationParameterChoiceV3OfInputsAux
import Z6.Proofs.CoarseHistoryCalibrationParameterChoiceV3OfInputsAux2
import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Assembly.OneLoopLossConstantsRationalValues
import Z6.Assembly.PathDeficitFamiliesNonnegAndReflection
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2

/-!
# Proof of the coarse-history calibration parameter choice

The proof restarts the hierarchy at the later time `a' = a + (K1p + K1h) log (1 / j)`, where the
start bounds come from the crude clause of the first application of the hierarchy, from the
finiteness of all cycle sums at subcritical intensity, and from an intensity at which the clock
reaches `a'` (intermediate value theorem).
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2727

/-- Shrinking the moment order and the time window preserves the history block. -/
theorem HistP.mono {L : ℕ} {j : ℝ} {J J' : ℕ} {M c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ}
    {Cpiv : ℕ → ℝ} {S S' : ℝ≥0 → Prop} (hJ : J' ≤ J) (hS : ∀ β, S' β → S β)
    (h : HistP L j J M c₀ C₀ Cmom Cpair Cpiv S) : HistP L j J' M c₀ C₀ Cmom Cpair Cpiv S' := by
  intro β hβ
  obtain ⟨hLam₀, hLam₁, hG₀, hG₁, hV₀, hV₁, hM, hrate, heta, hPlt, hloss, hβ₀, hβ₁, hsupport,
    hclock, hm, hsq, hΔ, hprofile, htriple, hop, hhs, hH, hmass, hp2, hpk, hpair, he, hpiv,
    hsep, hexp⟩ := h β (hS β hβ)
  exact ⟨hLam₀, hLam₁, hG₀, hG₁, hV₀, hV₁, hM, hrate, heta, hPlt, hloss, hβ₀, hβ₁, hsupport,
    hclock, fun k hk hkJ => hm k hk (hkJ.trans hJ), hsq, hΔ, hprofile, htriple, hop, hhs,
    hH, hmass, hp2, fun k hk hkJ => hpk k hk (hkJ.trans hJ), hpair, he,
    fun q hq hqJ => hpiv q hq (hqJ.trans hJ), hsep, hexp⟩

/-- Every intensity of the window lies in the range one half to two. -/
theorem HistP.beta_range {L : ℕ} {j : ℝ} {J : ℕ} {M c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ}
    {Cpiv : ℕ → ℝ} {S : ℝ≥0 → Prop} (h : HistP L j J M c₀ C₀ Cmom Cpair Cpiv S) {β : ℝ≥0}
    (hβ : S β) : 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hβ₀, hβ₁, _⟩ := h β hβ
  exact ⟨hβ₀, hβ₁⟩

/-- A power of a small positive number times a constant is eventually below any bound. -/
theorem eventually_small (A p e : ℝ) (hp : 0 < p) (he : 0 < e) :
    ∀ᶠ j in 𝓝[>] (0 : ℝ), A * j ^ p ≤ e := by
  have ht : Tendsto (fun j : ℝ => A * j ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun j : ℝ => j ^ p) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp.ne'] using
        (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul A
  exact (ht.eventually (gt_mem_nhds he)).mono fun _ h => h.le

/-- Extraction of a threshold from an eventual statement at zero from the right. -/
theorem exists_j0 {P : ℝ → Prop} (h : ∀ᶠ j in 𝓝[>] (0 : ℝ), P j) :
    ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℝ, 0 < j → j < j₀ → P j := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨min u (1 / 2), ⟨lt_min hu (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun j hj hjj => hsub ⟨hj, hjj.trans_le (min_le_left _ _)⟩⟩

/-- The start bound transfers to the weaker exponent two for small `j`. -/
theorem eventually_start (Cs : ℝ) :
    ∀ᶠ j in 𝓝[>] (0 : ℝ), 0 < j ∧ Cs * j ^ (-(1 / 2 : ℝ)) ≤ j ^ (-(2 : ℝ)) := by
  filter_upwards [eventually_small Cs (3 / 2) 1 (by norm_num) (by norm_num), self_mem_nhdsWithin] with j hj hj0
  refine ⟨hj0, ?_⟩
  have hj0' : (0 : ℝ) < j := hj0
  have : j ^ (-(1 / 2 : ℝ)) = j ^ (3 / 2 : ℝ) * j ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hj0']; norm_num
  calc Cs * j ^ (-(1 / 2 : ℝ)) = (Cs * j ^ (3 / 2 : ℝ)) * j ^ (-(2 : ℝ)) := by rw [this]; ring
    _ ≤ 1 * j ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hj0'.le _)
    _ = _ := one_mul _

/-- An intensity at which the clock takes any prescribed value between two window values. -/
theorem exists_intensity_at {L : ℕ} {βa β : ℝ≥0} (ha : (βa : ℝ≥0∞) < criticalIntensity L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (ha0 : 1 / 2 ≤ (βa : ℝ)) (hb0 : 1 / 2 ≤ (β : ℝ))
    {t : ℝ} (h1 : flowTime L βa ≤ t) (h2 : t ≤ flowTime L β) :
    ∃ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x = t := by
  have hbound : ∀ x ∈ Set.uIcc (βa : ℝ) β, 1 / 2 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L := by
    intro x hx
    rcases le_total (βa : ℝ) β with h | h
    · rw [Set.uIcc_of_le h] at hx
      exact ⟨ha0.trans hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by
        rwa [ENNReal.ofReal_coe_nnreal])⟩
    · rw [Set.uIcc_of_ge h] at hx
      exact ⟨hb0.trans hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by
        rwa [ENNReal.ofReal_coe_nnreal])⟩
  have hcont : ContinuousOn (flowTime L) (Set.uIcc (βa : ℝ) β) := fun x hx =>
    (Z6.Auxiliary616.hasDerivAt_flowTime (by linarith [(hbound x hx).1]) (hbound x hx).2).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxt⟩ := intermediate_value_uIcc hcont
    (Set.mem_uIcc.2 (Or.inl ⟨h1, h2⟩))
  have hx0 : 0 ≤ x := by linarith [(hbound x hx).1]
  refine ⟨x.toNNReal, ?_, ?_⟩
  · have := (hbound x hx).2
    rwa [ENNReal.ofReal] at this
  · rw [Real.coe_toNNReal x hx0]; exact hxt

/-- The damped initial term after the lookback `K₁ + K₂` is at most `j`. -/
theorem damped (C K₁ K₂ a t j : ℝ) (hK₂ : 2 * (C + 1) < K₂) (hj : 0 < j) (hj1 : j < 1)
    (ht : a + (K₁ + K₂) * Real.log (1 / j) ≤ t) :
    Real.exp (-(t - (a + K₁ * Real.log (1 / j))) / 2) * j ^ (-C) ≤ j := by
  have hℓ : 0 ≤ Real.log (1 / j) := Real.log_nonneg ((le_div_iff₀ hj).2 (by linarith))
  rw [Real.rpow_def_of_pos hj, ← Real.exp_add]
  conv_rhs => rw [← Real.exp_log hj]
  rw [Real.exp_le_exp]
  have hbound : (2 * (C + 1)) * Real.log (1 / j) ≤ t - (a + K₁ * Real.log (1 / j)) := by
    have hh := mul_le_mul_of_nonneg_right hK₂.le hℓ
    linarith only [hh, ht]
  have hlogeq : Real.log (1 / j) = -Real.log j := by
    rw [Real.log_div one_ne_zero hj.ne', Real.log_one, zero_sub]
  have haux : -(2 * (C + 1) * Real.log j) ≤ t - (a + K₁ * Real.log (1 / j)) := calc
    _ = (2 * (C + 1)) * Real.log (1 / j) := by rw [hlogeq]; ring
    _ ≤ _ := hbound
  nlinarith only [haux]

/-- The product of the polynomial weights for the marks of two coincident marks. -/
theorem poly_prod_double (m : ℕ) [NeZero m] (x : ℝ) :
    ∏ i : Fin (2 * m), (fun (d : ℕ) (z : ℝ) =>
      if d = 0 then (1 : ℝ) else if d = 1 then z else z + 2 * z ^ 2)
        (markVector (r := 2 * m) [0, 0] i) x = x + 2 * x ^ 2 := by
  have h0 : (0 : Fin (2 * m)) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.prod_eq_single (0 : Fin (2 * m))]
  · simp [markVector]
  · intro i _ hi
    simp [markVector, hi.symm]
  · intro h; exact absurd h0 h

/-- The alternating measure with trivial tests is the exposure at the trivial test. -/
theorem alt_one (L : ℕ) (β : ℝ≥0) (k : ℕ) [NeZero k] (a : Fin (2 * k) → ℕ) :
    alternatingCycleMeasure L β k a (fun _ _ => 1) =
      exposureIe L β (ContactGraph.cycle k) ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩ a
        (fun _ _ _ _ => 1) := by
  unfold alternatingCycleMeasure
  congr 1
  funext η _ ℓ _
  simp

/-- The proof of the conditional target. -/
theorem main (hH : HierV2) (hP : ParamV2) (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (c₀ C₀ M A₀ : ℝ)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ)
    (Cpiv : ℕ → ℝ) : Concl K₀ c₀ C₀ M A₀ Cmom Cpair Csmall Cpiv := by
  obtain ⟨CMf, hCMf, hPS⟩ := hP K₀ c₀ C₀ A₀ hK₀ hc₀ hC₀ hA₀ Cmom Cpair Csmall Cpiv
  let CM := 240 * (CMf M + 18)
  have hCMpos : 0 < CM := by have := hCMf M; dsimp [CM]; positivity
  unfold Concl
  refine ⟨CM, hCMpos, ?_⟩
  intro n₀ hn₀ ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * CM / ε)
  let N := 2 * (max 2701 (n₀ + 1) + m) + 1
  have hN : max 2701 (n₀ + 1) ≤ N := by dsimp [N]; omega
  have hNo : Odd N := ⟨max 2701 (n₀ + 1) + m, by dsimp [N]⟩
  have hposN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast (show m ≤ N by dsimp [N]; omega)
  have hbudget : CM / (N : ℝ) ≤ ε / 3 := by
    apply (div_le_iff₀ hposN).2
    have h := (div_lt_iff₀ hε).1 (hm.trans_le hmN)
    linarith
  refine ⟨N, hN, hNo, hbudget, ?_⟩
  intro c hc
  have hlarge : 2701 ≤ N := (le_max_left _ _).trans hN
  have hn₀N : n₀ + 1 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨γ₀, hγ₀, hγ⟩ := hPS N hlarge hNo
  obtain ⟨cp, hcp, hps⟩ := hγ γ₀ hγ₀ le_rfl
  obtain ⟨Jp, hJp, K1p, hK1p, Cp, hCp, jp, hjp, hpsL⟩ := hps M 1 le_rfl
  obtain ⟨c1, hc1, h1⟩ := hH N hlarge hNo (1 / 2) (by norm_num) (by norm_num) K₀ c₀ C₀ A₀ hK₀
    hc₀ hC₀ hA₀ Cmom Cpair Csmall Cpiv
  obtain ⟨J1, hJ1, K1h, hK1h, Cs1, hCs1, D1, hD1, j1, hj1, hH1⟩ := h1 M
  obtain ⟨c2, hc2, h2⟩ := hH N hlarge hNo (1 / 2) (by norm_num) (by norm_num) K₀ c₀ C₀ 2 hK₀
    hc₀ hC₀ (by norm_num) Cmom Cpair Csmall Cpiv
  obtain ⟨J2, hJ2, K1h2, hK1h2, Cs2, hCs2, D2, hD2, j2, hj2, hH2⟩ := h2 M
  let C := max D2 (max Cp 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans' (le_max_right _ _))
  have hD2C : D2 ≤ C := le_max_left _ _
  let K₂ := 2 * (C + 2)
  let K₁ := K1p + K1h + K1h2
  let K := K₁ + K₂
  let J := max (max Jp J1) J2
  have hK₂ : 2 * (C + 1) < K₂ := by dsimp [K₂]; linarith
  have hev : ∀ᶠ j in 𝓝[>] (0 : ℝ), (0 < j ∧ j < jp ∧ j < j1 ∧ j < j2) ∧
      (C * j ≤ ε / 64 ∧ C * j ^ c ≤ ε / 3 ∧ D2 * j ^ c2 ≤ ε / 64) ∧
      30 * (N : ℝ) ^ 2 * Cp * j ^ cp ≤ ε / 32 ∧ Cp * j ^ cp ≤ ε / 4 ∧
      (0 < j ∧ Cs1 * j ^ (-(1 / 2 : ℝ)) ≤ j ^ (-(2 : ℝ))) := by
    have e1 : ∀ᶠ j in 𝓝[>] (0 : ℝ), 0 < j := self_mem_nhdsWithin
    have e2 : ∀ᶠ j in 𝓝[>] (0 : ℝ), j < jp := Filter.mem_of_superset (Ioo_mem_nhdsGT hjp.1) fun _ h => h.2
    have e3 : ∀ᶠ j in 𝓝[>] (0 : ℝ), j < j1 := Filter.mem_of_superset (Ioo_mem_nhdsGT hj1.1) fun _ h => h.2
    have e4 : ∀ᶠ j in 𝓝[>] (0 : ℝ), j < j2 := Filter.mem_of_superset (Ioo_mem_nhdsGT hj2.1) fun _ h => h.2
    have e5 : ∀ᶠ j in 𝓝[>] (0 : ℝ), C * j ≤ ε / 64 := by
      filter_upwards [eventually_small C 1 (ε / 64) one_pos (by positivity)] with j hj
      simpa using hj
    exact ((e1.and (e2.and (e3.and e4))).and ((e5.and ((eventually_small C c (ε / 3) hc
      (by positivity)).and (eventually_small D2 c2 (ε / 64) hc2 (by positivity)))).and
      ((eventually_small (30 * (N : ℝ) ^ 2 * Cp) cp (ε / 32) hcp (by positivity)).and
      ((eventually_small Cp cp (ε / 4) hcp (by positivity)).and (eventually_start Cs1))))).mono
      fun j h => by tauto
  obtain ⟨j₀, hj₀, hj₀P⟩ := exists_j0 hev
  refine ⟨J, (hJp.trans (le_max_left _ _)).trans (le_max_left _ _), K₁, ?_, C, hC, K₂, hK₂, K, rfl,
    j₀, hj₀, ?_⟩
  · dsimp [K₁]; linarith
  intro L hL a b j hab hj hjj htime Site S hhist hsmall hquery βa hβa hflow hcyc0 hpath0
  obtain ⟨⟨_, hjjp, hjj1, hjj2⟩, ⟨hCj, hCjc, hD2j⟩, hPN, hPe, _, hst⟩ := hj₀P j hj hjj
  have hj1lt : j < 1 := hjj.trans hj₀.2
  have hℓ : 0 ≤ Real.log (1 / j) := Real.log_nonneg ((le_div_iff₀ hj).2 (by linarith))
  have hdampC : ∀ t, a + K * Real.log (1 / j) ≤ t →
      Real.exp (-(t - (a + K₁ * Real.log (1 / j))) / 2) * j ^ (-C) ≤ j :=
    fun t ht => damped C K₁ K₂ a t j hK₂ hj hj1lt ht
  have hSmem : ∀ β : ℝ≥0, S β ↔
      ((β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b) := fun β => Iff.rfl
  refine ⟨fun β _ ht => ⟨?_, by linarith only [hCj, hCjc, hε]⟩, ?_⟩
  · calc
      _ = C * (Real.exp (-(flowTime L β - (a + K₁ * Real.log (1 / j))) / 2) * j ^ (-C)) :=
        mul_assoc _ _ _
      _ ≤ C * j := mul_le_mul_of_nonneg_left (hdampC _ ht) hC.le
  intro β hβ ht
  have hβm := (hSmem β).1 hβ
  have : NeZero N := ⟨by omega⟩
  let a' := a + (K1p + K1h) * Real.log (1 / j)
  have hK1nn : 0 ≤ K1p + K1h := by linarith
  have ha_a' : a ≤ a' := by
    have := mul_nonneg hK1nn hℓ
    dsimp [a']; linarith
  have haK : a' + K1h2 * Real.log (1 / j) = a + K₁ * Real.log (1 / j) := by
    dsimp [a', K₁]; ring
  have ha'β : a' + K1h2 * Real.log (1 / j) ≤ flowTime L β := by
    have h1 : 0 ≤ K₂ * Real.log (1 / j) := mul_nonneg (by dsimp [K₂]; linarith) hℓ
    have : a + K * Real.log (1 / j) = a + K₁ * Real.log (1 / j) + K₂ * Real.log (1 / j) := by
      dsimp [K]; ring
    linarith
  have ha'f : a' ≤ flowTime L β :=
    (le_add_of_nonneg_right (mul_nonneg hK1h2.le hℓ)).trans ha'β
  have ha'b : a' ≤ b := ha'f.trans hβm.2.2
  let S' : ℝ≥0 → Prop := fun β => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a' b
  have hS'S : ∀ β, S' β → S β := fun β h => (hSmem β).2 ⟨h.1, ⟨ha_a'.trans h.2.1, h.2.2⟩⟩
  have hβam := (hSmem βa).1 hβa
  obtain ⟨βa', hβa'c, hβa'f⟩ := exists_intensity_at hβam.1 hβm.1 (hhist.beta_range hβa).1
    (hhist.beta_range hβ).1 (t := a') (by rw [hflow]; exact ha_a') ha'f
  have hSa' : S βa' := (hSmem _).2 ⟨hβa'c, ⟨ha_a'.trans hβa'f.ge, hβa'f.le.trans ha'b⟩⟩
  have hSa'' : S' βa' := ⟨hβa'c, ⟨hβa'f.ge, hβa'f.le.trans ha'b⟩⟩
  have hJpJ : Jp ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have hJ1J : J1 ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  have hJ2J : J2 ≤ J := le_max_right _ _
  have hlb1 : a + K1h * Real.log (1 / j) ≤ flowTime L βa' := by
    rw [hβa'f]
    have := mul_nonneg hK1p.le hℓ
    have h2 : a' = a + K1h * Real.log (1 / j) + K1p * Real.log (1 / j) := by
      simp only [a']; ring
    linarith
  have hdata1 := hH1 L hL a b j hab hj hjj1 htime (hhist.mono hJ1J fun _ h => h)
    hsmall hquery βa hβa hflow hcyc0 hpath0 βa' hSa' hlb1
  simp only [Real.toNNReal_coe] at hdata1
  obtain ⟨hp1, hc1', _⟩ := hdata1
  have hstart2 : ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
      (∀ i : Fin r, i ≠ 0 → cycleSum L βa' r (markVector [0, i]) < ⊤ ∧
        |normalizedCycleSum L βa' r (markVector [0, i])| + |spatialCycleCoeff L βa' r i| ≤
          j ^ (-(2 : ℝ))) ∧
      ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        cycleSum L βa' r (markVector (List.ofFn m)) < ⊤ ∧
        |normalizedCycleSum L βa' r (markVector (List.ofFn m))| ≤ j ^ (-(2 : ℝ)) := by
    intro r _ hr hr'
    obtain ⟨_, hi, hm⟩ := hc1' r hr hr'
    refine ⟨fun i hi0 => ⟨Auxiliary2972.cycle_finite hβa'c _, ?_⟩,
      fun mm hmm => ⟨Auxiliary2972.cycle_finite hβa'c _, ?_⟩⟩
    · obtain ⟨_, _, hb, _⟩ := hi i hi0
      exact hb.trans hst
    · obtain ⟨_, hb, _⟩ := hm mm hmm
      exact hb.trans hst
  have hpath2 : ∀ (n : ℕ) [NeZero n], n ≤ N + 2 → ∀ i : Fin n,
      |normalizedPathDeficit L βa' n| + |normalizedMarkedPathDeficit L βa' n i| +
        |normalizedSecondMomentPathDeficit L βa' n| + |spatialPathDeficitCoeff L βa' n| ≤
          j ^ (-(2 : ℝ)) := by
    intro n _ hn i
    obtain ⟨_, hi⟩ := hp1 n hn
    obtain ⟨_, _, _, _, hb, _⟩ := hi i
    exact hb.trans hst
  have hdata2 := hH2 L hL a' b j ha'b hj hjj2 htime (hhist.mono hJ2J hS'S)
    (fun βy βx hy hx => hsmall βy βx (hS'S _ hy) (hS'S _ hx))
    (fun βy βx hy hx => hquery βy βx (hS'S _ hy) (hS'S _ hx)) βa' hSa'' hβa'f hstart2 hpath2 β
    ⟨hβm.1, ⟨ha'f, hβm.2.2⟩⟩ ha'β
  simp only [Real.toNNReal_coe] at hdata2
  obtain ⟨_, _, hcycles, hpaths⟩ := hdata2
  have herr_exp : D2 * Real.exp (-(flowTime L β - (a' + K1h2 * Real.log (1 / j))) / 2) *
      j ^ (-D2) ≤ C * j := by
    rw [haK]
    have hpow : j ^ (-D2) ≤ j ^ (-C) :=
      Real.rpow_le_rpow_of_exponent_ge hj hj1lt.le (neg_le_neg hD2C)
    calc _ ≤ C * Real.exp (-(flowTime L β - (a + K₁ * Real.log (1 / j))) / 2) * j ^ (-C) := by
          gcongr
      _ = C * (Real.exp (-(flowTime L β - (a + K₁ * Real.log (1 / j))) / 2) * j ^ (-C)) :=
          mul_assoc _ _ _
      _ ≤ C * j := mul_le_mul_of_nonneg_left (hdampC _ ht) hC.le
  have herr : D2 * j ^ c2 +
      D2 * Real.exp (-(flowTime L β - (a' + K1h2 * Real.log (1 / j))) / 2) * j ^ (-D2) ≤
        ε / 32 := by linarith only [hD2j, herr_exp, hCj]
  have hrN : ∀ r, r ≤ n₀ + 2 → r ≤ N + 3 := fun r hr => by omega
  have hscalar : ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ n₀ + 2 → ∀ i : Fin r, i ≠ 0 →
      |normalizedCycleSum L β r (markVector [0, i]) - cycleConst r| +
        |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ ε / 32 :=
    fun r _ hr hr' i hi => ((hcycles r hr (hrN r hr')).1 i hi).trans herr
  have hthree : ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ n₀ + 2 → ∀ m : Fin 3 → Fin r,
      2 ≤ (Finset.univ.image m).card →
      |normalizedCycleSum L β r (markVector (List.ofFn m)) -
        (if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r)| ≤
          ε / 32 :=
    fun r _ hr hr' m hm => ((hcycles r hr (hrN r hr')).2 m hm).trans herr
  let B := CMf M * (N : ℝ) ^ (-(3 : ℤ)) + Cp * j ^ cp + 18 / (N : ℝ) ^ 3
  have hB : 0 ≤ B := by have := hCMf M; dsimp [B]; positivity
  have hlbp (β' : ℝ≥0) (hlb : a' + K1h2 * Real.log (1 / j) ≤ flowTime L β') :
      a + K1p * Real.log (1 / j) ≤ flowTime L β' := by
    have h1 := mul_nonneg hK1h.le hℓ
    have h2 := mul_nonneg hK1h2.le hℓ
    have h3 : a' = a + K1p * Real.log (1 / j) + K1h * Real.log (1 / j) := by
      simp only [a']; ring
    linarith
  have hwindow : ∀ β' : ℝ≥0,
      ((β' : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β' ∈ Set.Icc a' b) →
      a' + K1h2 * Real.log (1 / j) ≤ flowTime L β' → flowTime L β' ≤ flowTime L β →
      ∀ i : Fin N,
        max (max |normalizedPathDeficit L β' N - cycleConst (N + 1)|
          |normalizedMarkedPathDeficit L β' N i - cycleConst (N + 2)|)
        (max |normalizedSecondMomentPathDeficit L β' N - cycleConst (N + 1) -
          2 * cycleConst (N + 2)|
          |spatialPathDeficitCoeff L β' N -
            (2 * cycleConst (N + 1) + ((N : ℝ) + 2) * spatialConst (N + 3))|) ≤ B := by
    intro β' hβ' hlb _ i
    have hβ'S : S β' := hS'S _ hβ'
    have hβ'pos : 0 < β' := by
      have := (hhist.beta_range hβ'S).1
      exact_mod_cast (by linarith : (0 : ℝ) < β')
    obtain ⟨_, _, _, _, hpa⟩ := hpsL L hL a b j hab hj hjjp htime (hhist.mono hJpJ fun _ h => h)
      hsmall hquery βa hβa hflow hcyc0 hpath0 β' hβ'S (hlbp β' hlb)
    obtain ⟨_, _, _, hmax, _⟩ := hpa N (by omega)
    have hm := hmax hlarge hNo i
    obtain ⟨_, _, _, _, _, _, _, hnn⟩ := path_deficit_families_nonneg_and_reflection L hL β'
      hβ'.1 N
    obtain ⟨_, _, _, h0x, h0z, h0w, h0y⟩ := hnn hβ'pos
    exact centered_boundary (N := N) (by omega)
      ⟨h0x, (le_max_left _ _).trans ((le_max_left _ _).trans hm)⟩
      ⟨h0y i, (le_max_left _ _).trans ((le_max_right _ _).trans hm)⟩
      ⟨h0z, (le_max_right _ _).trans ((le_max_left _ _).trans hm)⟩
      ⟨h0w, (le_max_right _ _).trans ((le_max_right _ _).trans hm)⟩
  have hbudgetB : 30 * (N : ℝ) ^ 2 * B ≤ ε / 24 + ε / 32 := by
    have hz : (N : ℝ) ^ (-(3 : ℤ)) = 1 / (N : ℝ) ^ 3 := by simp [zpow_neg]
    have heq : 30 * (N : ℝ) ^ 2 * B =
        30 * (CMf M + 18) / (N : ℝ) + 30 * (N : ℝ) ^ 2 * Cp * j ^ cp := by
      dsimp only [B]
      rw [hz]
      field_simp
      ring
    have h1 : 30 * (CMf M + 18) / (N : ℝ) ≤ ε / 24 := by
      have : 30 * (CMf M + 18) / (N : ℝ) = (CM / N) / 8 := by
        dsimp [CM]; field_simp; ring
      rw [this]; linarith only [hbudget]
    rw [heq]
    linarith only [h1, hPN]
  have hp (n : ℕ) [NeZero n] (hn : n ≤ n₀) (i : Fin n) :
      |normalizedPathDeficit L β n - cycleConst (n + 1)| +
      |normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)| +
      |normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)| +
      |spatialPathDeficitCoeff L β n -
        (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))| ≤ ε / 2 := by
    have hnN : n ≤ N := by omega
    obtain ⟨hh, ha, hk, hs⟩ := hpaths B hB hwindow n hnN
    have h := path_error_sum n N (NeZero.pos n) hnN B _ _ _ _ _ hB hh (ha i) hk hs
    linarith only [h, hbudgetB, herr, hε]
  have hlbβ : a + K1p * Real.log (1 / j) ≤ flowTime L β := hlbp β ha'β
  obtain ⟨_, _, hcycPS, _, _⟩ := hpsL L hL a b j hab hj hjjp htime
    (hhist.mono hJpJ fun _ h => h) hsmall hquery βa hβa hflow hcyc0 hpath0 β hβ hlbβ
  refine ⟨?_, fun n _ hn i => (hp n hn i).trans (by linarith only [hε]), ?_⟩
  · intro r inst hr hr'
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hs := hscalar r hr hr' i hi
      exact ⟨Auxiliary2972.cycle_finite hβm.1 _,
        by linarith only [hs, hε, abs_nonneg (spatialCycleCoeff L β r i - spatialCycleConst r i.val)],
        by linarith only [hs, hε, abs_nonneg (normalizedCycleSum L β r (markVector [0, i]) -
          cycleConst r)]⟩
    · intro m hm
      exact ⟨Auxiliary2972.cycle_finite hβm.1 _, (hthree r hr hr' m hm).trans (by linarith only [hε])⟩
    · intro hrlarge hreven
      obtain ⟨m, hm⟩ := hreven
      obtain rfl : r = 2 * m := by omega
      have : NeZero m := ⟨by omega⟩
      obtain ⟨hA, _, hC⟩ := hcycPS m (by omega) (by omega)
      have hmk : ∀ i, (markVector (r := 2 * m) [0, 0]) i ≤ 2 := fun i =>
        (List.count_le_length (a := i) (l := [0, 0])).trans (by simp)
      have hsum : ∑ i : Fin (2 * m), markVector (r := 2 * m) [0, 0] i = 2 := by
        rw [sum_markVector]; rfl
      obtain ⟨_, halt, _, _, _, _, _, hGI, _⟩ := hA (markVector (r := 2 * m) [0, 0]) hmk
        (le_of_eq hsum.symm) (by exact hsum.le.trans (by norm_num))
      have hmodel : ∀ p : EuclideanSpace ℝ (Fin 6), profilePsi p ^ (2 * m) *
          ∏ i : Fin (2 * m), (fun (d : ℕ) (z : ℝ) =>
            if d = 0 then (1 : ℝ) else if d = 1 then z else z + 2 * z ^ 2)
              (markVector (r := 2 * m) [0, 0] i) (profilePsi p) =
          profilePsi p ^ (2 * m + 1) * (1 + 2 * profilePsi p) := fun p => by
        rw [poly_prod_double]; ring
      have hhalt : |alternatingCycleMeasure L β m (markVector (r := 2 * m) [0, 0])
          (fun _ _ => 1) -
          ∫ p, profilePsi p ^ (2 * m + 1) * (1 + 2 * profilePsi p) ∂omegaMeasure| ≤
            Cp * j ^ cp := by
        refine le_trans (le_of_eq ?_) halt
        congr 3
        funext p
        exact (hmodel p).symm
      rw [alt_one] at hhalt
      have hdb : |exposureG L β (ContactGraph.cycle m) ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
          (markVector (r := 2 * m) [0, 0]) (fun _ _ _ _ => 1) -
          ∫ p, profilePsi p ^ (2 * m + 1) * (1 + 2 * profilePsi p) ∂omegaMeasure| < ε := by
        have h := abs_sub_le (exposureG L β (ContactGraph.cycle m)
          ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩ (markVector (r := 2 * m) [0, 0])
            (fun _ _ _ _ => 1))
          (exposureIe L β (ContactGraph.cycle m) ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
            (markVector (r := 2 * m) [0, 0]) (fun _ _ _ _ => 1))
          (∫ p, profilePsi p ^ (2 * m + 1) * (1 + 2 * profilePsi p) ∂omegaMeasure)
        linarith only [h, hGI, hhalt, hPe, hε]
      have hd := double_mark_from_exposure hβm.1 (by omega) hdb
      refine ⟨Auxiliary2972.cycle_finite hβm.1 _, hd.le, ?_⟩
      intro i hi w hw f
      obtain ⟨hint, hnorm⟩ := hC i hi w hw
      exact ⟨hint, hnorm.trans (by linarith only [hPe, hε])⟩
  · obtain ⟨hk₂, hk₃, _, hσ, hs₂, _⟩ := Z6.one_loop_loss_constants_rational_values
    obtain ⟨hP, hPfin, hQ, hP₂, hP₂fin, _⟩ :=
      Z6.rank_one_path_deficit_loss_identities L β hβm.1 0
    let mm : Fin 3 → Fin 2 := ![0, 0, 1]
    have hmm : 2 ≤ (Finset.univ.image mm).card := by decide
    have hmi : ¬Function.Injective mm := by
      intro hi
      have h := hi (show mm 0 = mm 1 by rfl)
      exact (by decide : (0 : Fin 3) ≠ 1) h
    have ht₃ := hthree 2 le_rfl (by omega) mm hmm
    rw [ite_eq_right hmi] at ht₃
    have hmark : markVector (List.ofFn mm) = markVector [0, 0, 1] := by rfl
    rw [hmark] at ht₃
    exact one_loop hε hk₂ hk₃ hσ hs₂ hP hPfin hQ hP₂ hP₂fin
      ((hscalar 2 le_rfl (by omega) 1 (by decide)).trans_lt (by linarith only [hε]))
      (ht₃.trans_lt (by linarith only [hε]))
      (by simpa only [Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num] using hp 1 hn₀ 0)

end Z6.Auxiliary2727

end
