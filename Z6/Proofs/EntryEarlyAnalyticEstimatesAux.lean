module
public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.DeficitPositivity
import Z6.Proofs.MarkedContactShortStretchMomentAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Proofs.MarkedContactShortStretchMoment
import all Z6.Proofs.PairContactInterpolationBounds
import all Z6.Evolution.StoppedPositiveLossBounds
import Z6.Assembly.PhiBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.TwoEndDeficitAndPathChordBounds
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import all Z6.Proofs.MarkedFourierEnvelopeOfContractionAux
import all Z6.Proofs.MarkedFourierEnvelopeOfContraction
import all Z6.Proofs.AugmentedProvisionalBoundsAtAllSubcriticalTimes
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Assembly.ChiDerivLeChiSq
import Z6.Proofs.EntryWalkPathDomination
import all Z6.Proofs.EntryStoppedVolumeAndSpatialMoments
import all Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.EntryFourierGapAtInitialTimeOrCrossing
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkHeatKernel

/-!
# Contact and Fourier estimates on the early interval

They use the early moment, loss and pivotal inputs directly.
-/

public section
open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6.Auxiliary598
private abbrev Site := Fin 6 → ℤ
private theorem early_cutoff_product {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (Y W : PairTest)
    {d ε C B : ℝ} {m : ℕ} (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε)
    (hm : 1 ≤ ε * m) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {D : ℝ} (hD : 0 ≤ D) (h₁ : pair L β Y ≤ ENNReal.ofReal (D * d))
    (h₂ : pair L β (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal C)
    (hW : pair L β (fun A D => W A D ^ (2 * (m + 1))) ≤ ENNReal.ofReal B) :
    pair L β (fun A D => Y A D * W A D) ≤ ENNReal.ofReal ((D + C + B) * d ^ (1 - ε)) := by
  calc
    _ ≤ pair L β (fun A D => ENNReal.ofReal (d ^ (-ε)) * Y A D + ENNReal.ofReal d * (Y A D ^ 2 + W A D ^ (2 * (m + 1)))) :=
      pair_mono hβ fun A D => cutoff_product hd hd' hm (Y A D) (W A D)
    _ ≤ ENNReal.ofReal (d ^ (-ε)) * ENNReal.ofReal (D * d) + ENNReal.ofReal d * (ENNReal.ofReal C + ENNReal.ofReal B) := by
      rw [pair_add hβ, pair_mul hβ ENNReal.ofReal_ne_top, pair_mul hβ ENNReal.ofReal_ne_top, pair_add hβ]
      exact add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right (add_le_add h₂ hW) _)
    _ = ENNReal.ofReal (D * d ^ (1 - ε) + d * (C + B)) := by
      have hexp : (-ε) + 1 = 1 - ε := by ring
      have heq : d ^ (-ε) * d = d ^ (1 - ε) := by rw [← hexp, Real.rpow_add hd, Real.rpow_one]
      rw [← ENNReal.ofReal_add hC hB, ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [mul_comm (D : ℝ), ← mul_assoc, heq, mul_comm (D : ℝ)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hdd : d ≤ d ^ (1 - ε) := (Real.rpow_one d).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith))
      calc
        _ ≤ D * d ^ (1 - ε) + d ^ (1 - ε) * (C + B) := add_le_add_right (mul_le_mul_of_nonneg_right hdd (add_nonneg hC hB)) _
        _ = _ := by ring

private theorem first_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hP : lossP L β < ⊤) {D : ℝ}
    (hl : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ D) :
    pair L β (contact L β) ≤ ENNReal.ofReal D := by
  have hQ := (deficit_positivity hL hβ).2.2.2.2.2.2.2.2
  have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hcontact : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hE : rootBracket L β (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β))) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
    rw [pair_loss_bracket_div L β _ hcontact]
    have hproduct : ENNReal.ofReal (flowG L β * chiReal L β) * ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
      rw [← ENNReal.ofReal_mul (mul_pos hG hχ).le]
      congr 1
      ring
    rw [← hproduct]; simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcontact) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
  refine hE.le.trans ?_
  have hp := mul_pos (pow_pos hG 2) (pow_pos hχ 3); rw [← ENNReal.ofReal_toReal hP.ne, ← ENNReal.ofReal_div_of_pos hp]
  exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (le_add_of_nonneg_right hQ) hp.le).trans hl)

private theorem marginal {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {c : ℝ} (hc : 0 < c) (hg : c ≤ flowG L β)
    {k : ℕ} {M : ℝ} (hM : (volumeMoment L β (k+1)).toReal / (chiReal L β * zetaReal L β ^ k) ≤ M) :
    pair L β (fun A _ => volumeMark L β A ^ k) ≤ ENNReal.ofReal (c⁻¹ * M) ∧
    pair L β (fun _ A => volumeMark L β A ^ k) ≤ ENNReal.ofReal (c⁻¹ * M) := by
  have hG := hc.trans_le hg
  have hD (K : Set Site) : ENNReal.ofReal (finLift (attachRate L β 1) K) ≤ ENNReal.ofReal (flowG L β)⁻¹ := by
    unfold finLift
    split_ifs with h
    · apply ENNReal.ofReal_le_ofReal
      rcases h.toFinset.eq_empty_or_nonempty with he | hn
      · rw [he]; simp [attachRate]; positivity
      exact (first_second_attach_rate_bounds hL hβ _ hn).1
    simp
  let F := fun A => volumeMark L β A ^ k
  have hv : ENNReal.ofReal (flowG L β)⁻¹ * volumeBiased L β F ≤ ENNReal.ofReal (c⁻¹ * M) := by
    unfold F volumeMark; rw [Auxiliary253.volumeBiased_Z_eq hβ, Auxiliary2967.volumeBiased_normalizedVolume_pow hβ, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    gcongr
  exact ⟨(Auxiliary415.pair_left_le hL hβ hD F).trans hv, (Auxiliary415.pair_right_le hL hβ hD F (Auxiliary415.Z_shift_inv _ k)).trans hv⟩

private theorem sq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

private theorem early_contacts {ε c Cco Ct : ℝ} (hc : 0 < c) (hco : 0 < Cco) (ht : 0 < Ct) (hε : 0 < ε) (h N m : ℕ) (hm : 1 ≤ ε * m)
    (Cmom Cp : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : ℝ, ∀ C₁ : ℝ, M ≤ C₁ → ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0,
    (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) → c ≤ flowG L β →
    lossP L β < ⊤ →
    ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ Cco * entryJ L →
    (∀ k : ℕ, k = 2 * N ∨ k = r * (2 * (m + 1)) → (volumeMoment L β (k+1)).toReal / (chiReal L β * zetaReal L β ^ k) ≤ Cmom (k+1)) →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    (∀ j : ℕ, 1 ≤ j → ∀ (U : Finset Site) (u : Site),
      let z := volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      offIntegral L β U u (fun ω v => ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)) ≤
        ENNReal.ofReal (Cp j * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)) →
    (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      offIntegral L β U u (fun ω v => if shortStretch (closeAt U ω) u v m R then 1 else 0) /
        susceptibility L β ≤ ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2) →
    (∀ q : ℕ, 2 ≤ q → q ≤ 2 * h → pair L β (fun A C => contact L β A C ^ q) ≤ ENNReal.ofReal (Ct * entryJ L ^ (1 + 1 / 500 : ℝ))) →
    ∀ j ∈ Icc 1 h, F20b.EarlyMarkedContacts ε j r N C₁ C₁ C₁ L β := by
  let k := 4 * r; let C := Cp k; let Dp := Real.sqrt (max (Cp (2*r)) 0) * 2 ^ r; let M (n : ℕ) := c⁻¹ * max (Cmom (n+1)) 0
  let t := r * (2 * (m+1)); let H : ℝ := 128 * Real.exp 1; let D : ℝ := 2 ^ k * (1 + max C 0 * 2 ^ k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨max (max Cco Ct) (max (max (Cco + Ct + M t) (Ct + M (2*N) + M (2*N))) (max Dp (H ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)))), ?_⟩
  intro C₁ hC₁ L hL₁ β hβ hβhalf hg hP hl hvol rate hpm hps htr j hj; simp only [max_le_iff] at hC₁
  obtain ⟨⟨hc₁,ht₁⟩,⟨hm₁,hm₂⟩,hp₁,hp₂⟩ := hC₁
  have hd := entryJ_pos hL₁; have hrange : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL₁
  have hd' : entryJ L ≤ 1 := inv_le_one_of_one_le₀ hrange; have hfirst := first_bound hL₁ hβ (hc.trans_le hg) hP hl
  have hpow (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 2*h) : pair L β (fun A D => contact L β A D ^ i) ≤ ENNReal.ofReal Ct := by
    refine (htr i hi hi').trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right ht.le (Real.rpow_le_one hd.le hd' (by norm_num))
  have hmar (n : ℕ) (hn : n = 2 * N ∨ n = t) := marginal hL₁ hβ hc hg ((hvol n hn).trans (le_max_left _ (0:ℝ)))
  have hm₀ (n) : 0 ≤ M n := by unfold M; positivity
  have ⟨hj₁,hj₂⟩ := hj; unfold F20b.EarlyMarkedContacts; intro G χ pair Y Z z ν a nχ E
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hj₁ with he | hlt
    · subst j
      simp only [pow_one]
      apply hfirst.trans
      exact ENNReal.ofReal_le_ofReal (mul_le_mul hc₁ ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hd hd'
          (by linarith))) hd.le (hco.le.trans hc₁))
    exact (htr j hlt (by omega)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul ht₁ (Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith))
        (by positivity) (ht.le.trans ht₁)))
  · have hv := (hmar t (Or.inr rfl)).1
    simp only [t, pow_mul _ r] at hv
    exact (early_cutoff_product hβ Y (fun A _ => Z A ^ r) hd hd' hε hm ht.le (hm₀ t)
      hco.le hfirst (hpow 2 le_rfl (by omega)) hv).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm₁ (by positivity)))
  · intro b _
    obtain ⟨h1,h2⟩ := hmar (2*N) (Or.inl rfl)
    exact (pair_cutoff_tail hβ hd b j N ht.le (hm₀ _) (hpow _ (by omega) (by omega))
      h1 h2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm₂ (by positivity)))
  ·
    have hβr : 0 < (β : ℝ) := by linarith
    have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hG : 0 < G := hc.trans_le hg; have hχ : 0 < χ := chiReal_pos hsub
    have ha : 0 < a := div_pos (entryJ_pos hL₁) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβr (entryJ_pos hL₁))))
    have hnχ : 0 < nχ := div_pos (mul_pos hG hχ) ha; have hζ : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal hsub)
    let q := susceptibility L β; have hq : q = ENNReal.ofReal χ := by
      dsimp only [q, χ]; rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    have hq₀ : q ≠ 0 := hq ▸ ENNReal.ofReal_ne_zero_iff.mpr hχ; have hqt : q ≠ ⊤ := (susceptibility_lt_top hβ).ne; let B := flowB L β
    have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) hG.le; let scale := ((β : ℝ) * (G * χ))⁻¹
    have hscale : 0 ≤ scale := inv_nonneg.mpr (mul_nonneg hβr.le (mul_nonneg hG.le hχ.le))
    have hscale_eq : scale * Real.sqrt (zetaReal L β) = B / (β : ℝ) := by
      dsimp only [scale, B]; rw [flowB, flowV, Real.sqrt_div hζ, Real.sqrt_sq hχ.le]
      change ((β : ℝ) * (G * χ))⁻¹ * Real.sqrt (zetaReal L β) = Real.sqrt (zetaReal L β) / χ / G / (β : ℝ)
      rw [div_div, div_div, ← div_eq_inv_mul]
      congr 1
      ring
    have hscale_le : scale * Real.sqrt (zetaReal L β) ≤ 2 * B := by
      rw [hscale_eq, div_le_iff₀ hβr]
      nlinarith only [mul_nonneg hB (sub_nonneg.mpr hβhalf)]
    let x (ω : Config) (u w : Site) := (pivotalDist ω u w : ℝ) / nχ; have hx (ω : Config) (u w : Site) : 0 ≤ x ω u w := by dsimp [x]; positivity
    have hxmeas (u w : Site) : Measurable (fun ω => x ω u w) := (measurable_from_nat (f := fun k : ℕ => (k : ℝ) / nχ)).comp
        (Auxiliary107.pivotalDist_measurable u w)
    have hscaled' (k : ℕ) (hk : 1 ≤ k) (U : Finset Site) (u : Site) : offIntegral L β U u (fun ω w => ENNReal.ofReal (x (closeAt U ω) u w ^ k)) ≤
          ENNReal.ofReal (max (Cp k) 0 * (2 * B) ^ k) * q * (1 + z (k + 2)) ^ (1 / 2 : ℝ) := by
      let V := 1 + z (k+2); let C := Cp k; have hC := hpm k hk; have hζpow : zetaReal L β ^ ((k : ℝ) / 2) = Real.sqrt (zetaReal L β) ^ k := by
        rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hζ]
        congr 1
        ring
      let C' := max C 0 * (2 * B) ^ k; have hC' : 0 ≤ C' := mul_nonneg (le_max_right _ _) (pow_nonneg (by positivity) _)
      have hcoeff : scale ^ k * (C * zetaReal L β ^ ((k : ℝ) / 2)) ≤ C' := by
        calc
          _ ≤ scale ^ k * (max C 0 * zetaReal L β ^ ((k : ℝ) / 2)) := by
            gcongr
            exact le_max_left _ _
          _ = max C 0 * (scale * Real.sqrt (zetaReal L β)) ^ k := by
            rw [hζpow, mul_pow]; ring
          _ ≤ C' := by dsimp only [C']; gcongr
      have hsplit (ω : Config) (w : Site) :
          ENNReal.ofReal (x ω u w ^ k) = ENNReal.ofReal (scale ^ k) * ENNReal.ofReal (((β : ℝ) * a * pivotalDist ω u w) ^ k) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hscale _), ← mul_pow]
        congr 2
        dsimp only [x, nχ, scale]
        field_simp [hG.ne', hχ.ne', ha.ne', hβr.ne']
      have hzindex : k + 2 - 1 = k + 1 := by omega
      have hvol : (∫⁻ ω, ∑' w : clusterOff U ω u, ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u w) ^ k) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (C * zetaReal L β ^ ((k : ℝ) / 2)) * q * V ^ (1 / 2 : ℝ) := by
        simpa only [offIntegral, q, V, z, Z, hzindex] using hC U u
      simp_rw [offIntegral, hsplit, ENNReal.tsum_mul_left]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right hvol _).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hscale _)]; gcongr
    constructor
    · intro i
      have hDp : 0 ≤ Dp := by unfold Dp; positivity
      have hDpow : (Dp * B ^ r) ^ 2 = max (Cp (2*r)) 0 * (2 * B) ^ (2 * r) := by
        rw [show Dp * B ^ r = Real.sqrt (max (Cp (2*r)) 0) * (2 * B) ^ r by
          simp only [Dp, mul_pow, mul_assoc]]
        rw [mul_pow, Real.sq_sqrt (le_max_right (Cp (2*r)) 0), pow_mul']
      let F (ω : Config) (u w : Site) := ENNReal.ofReal (((pivotalDist ω u w : ℝ) / nχ) ^ r)
      have hF (u w : Site) : Measurable (fun ω => F ω u w) := (measurable_from_nat (f := fun k => ENNReal.ofReal (((k : ℝ) / nχ) ^ r))).comp
          (Auxiliary107.pivotalDist_measurable u w)
      let E := ENNReal.ofReal ((Dp * B ^ r) ^ 2) * (1 + z (2 * r + 2)) ^ (1 / 2 : ℝ)
      have hE (U : Finset Site) (u : Site) : (∫⁻ ω, ∑' w : clusterOff U ω u, F (closeAt U ω) u w ^ 2
            ∂percolationMeasure L β) ≤ susceptibility L β * E := by
        have hh := hscaled' (2*r) (by omega) U u
        have hxx (ω : Config) (u w : Site) : F ω u w ^ 2 = ENNReal.ofReal (x ω u w ^ (2*r)) := by
          change ENNReal.ofReal (x ω u w ^ r) ^ 2 = _; rw [← ENNReal.ofReal_pow (pow_nonneg (hx _ _ _) _) 2, ← pow_mul']
        simp_rw [hxx]
        refine hh.trans_eq ?_
        unfold E q; rw [hDpow]
        ac_rfl
      have hmarked := Auxiliary88.marked_contact_cs hL₁ hβ j i F hF E hE; change ν j (fun ω _ u w => F ω (u i) w) ≤ _
      refine hmarked.trans (le_trans (le_of_eq (b :=
        ENNReal.ofReal (Dp * G ^ (-(1 / 2) : ℝ) * B ^ r) * (pair (fun A C => Y A C ^ (2*j))) ^ (1 / 2 : ℝ) * (1 + z (2*r+2)) ^ (1 / 4 : ℝ)) ?_) ?_)
      · change ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) * (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) = _
        dsimp only [E]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
          ENNReal.ofReal_pow (mul_nonneg hDp (pow_nonneg hB _)), sq_half]
        rw [ENNReal.ofReal_mul (mul_nonneg hDp (Real.rpow_nonneg hG.le _))]; rw [ENNReal.ofReal_mul hDp, ENNReal.ofReal_mul hDp]
        ac_rfl
      · exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₁ (by positivity)) (pow_nonneg hB _))) _) _
    intro i m R hm hR; have hmr : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    let V := 1 + z (4 * r + 2); have hV : 1 ≤ V := le_add_of_nonneg_right zero_le
    have hVhalf : 1 ≤ V ^ (1 / 2 : ℝ) := ENNReal.one_le_rpow hV (by norm_num)
    let C' := max C 0 * (2 * B) ^ k; have hC' : 0 ≤ C' := by dsimp [C']; positivity
    have hscaled := hscaled' k (by unfold k; omega)
    let moment := ENNReal.ofReal (D * (1 + B) ^ k) * V ^ (1 / 2 : ℝ)
    have hshifted (U : Finset Site) (u : Site) : offIntegral L β U u (fun ω w => ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ k)) ≤
          q * moment := by
      let f (ω : Config) (w : Site) := ENNReal.ofReal (x (closeAt U ω) u w ^ k)
      have hsplit : offIntegral L β U u (fun ω w => ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ k)) ≤
            ENNReal.ofReal (2 ^ k) * (offIntegral L β U u (fun _ _ => 1) + offIntegral L β U u f) := by
        unfold offIntegral
        rw [← lintegral_add_left (measurable_offSum U u _ (fun _ => measurable_const)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro ω; dsimp only; rw [← tsum_add, ← ENNReal.tsum_mul_left]
        apply tsum_le_tsum
        intro w; dsimp only [f]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (pow_nonneg (hx _ _ _) _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (shifted_power_le k (hx _ _ _))
      have hC'le : C' ≤ max C 0 * 2 ^ k * (1 + B) ^ k := by
        rw [mul_assoc, ← mul_pow]; dsimp only [C']; gcongr
        linarith
      have hDle : 2 ^ k * (1 + C') ≤ D * (1 + B) ^ k := by
        dsimp only [D]; rw [mul_assoc, add_mul, one_mul]; have hBpow : 1 ≤ (1 + B) ^ k := one_le_pow₀ (by linarith)
        gcongr
      calc
        _ ≤ ENNReal.ofReal (2 ^ k) * (q + ENNReal.ofReal C' * q * V ^ (1 / 2 : ℝ)) :=
          hsplit.trans (mul_le_mul_right (add_le_add (offIntegral_one_le L β U u) (hscaled U u)) _)
        _ ≤ ENNReal.ofReal (2 ^ k) * (q * V ^ (1 / 2 : ℝ) + ENNReal.ofReal C' * q * V ^ (1 / 2 : ℝ)) := by
          gcongr
          simpa only [mul_one] using mul_le_mul_right hVhalf q
        _ = q * (ENNReal.ofReal (2 ^ k * (1 + C')) * V ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_mul (p := 2 ^ k) (by positivity), ENNReal.ofReal_add zero_le_one hC', ENNReal.ofReal_one, ← add_mul, ← one_add_mul]
          ac_rfl
        _ ≤ q * moment := by
          dsimp only [moment]; gcongr
    let s := (β : ℝ) * a * (m : ℝ) / (8 * Real.sqrt R); let tail := ENNReal.ofReal (H * Real.exp (-s)) * (q / ENNReal.ofReal (a * m)) ^ 2
    let F (ω : Config) (u w : Site) := if shortStretch ω u w m R then ENNReal.ofReal ((1 + x ω u w) ^ r) else 0
    have hF (u w : Site) : Measurable (fun ω => F ω u w) := Measurable.ite (measurableSet_shortStretch u w m R)
        ((measurable_const.add (hxmeas u w)).pow_const r).ennreal_ofReal measurable_const
    let D₂ := tail ^ (1 / 2 : ℝ) * moment ^ (1 / 2 : ℝ)
    have hRow (U : Finset Site) (u : Site) : (∫⁻ ω, ∑' w : clusterOff U ω u, F (closeAt U ω) u w ^ 2 ∂percolationMeasure L β) ≤ q * D₂ := by
      let event (ω : Config) (w : Site) := shortStretch (closeAt U ω) u w m R
      let f (ω : Config) (w : Site) := ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ (2 * r))
      have hmask (ω : Config) (w : Site) : F (closeAt U ω) u w ^ 2 = if event ω w then f ω w else 0 := by
        change (if event ω w then ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ r) else 0) ^ 2 = _
        split_ifs
        · dsimp only [f]
          rw [← ENNReal.ofReal_pow (pow_nonneg (add_nonneg zero_le_one (hx _ _ _)) _) 2, ← pow_mul']
        · simp
      have hf2 (ω : Config) (w : Site) : f ω w ^ 2 = ENNReal.ofReal ((1 + x (closeAt U ω) u w) ^ k) := by
        dsimp only [f]
        rw [← ENNReal.ofReal_pow (pow_nonneg (add_nonneg zero_le_one (hx _ _ _)) _) 2, ← pow_mul', show 2 * (2 * r) = k by dsimp [k]; omega]
      have htail : offIntegral L β U u (fun ω w => if event ω w then 1 else 0) / q ≤ tail := hps U u m R hm hR
      have hs := offIntegral_cs L β U u event (fun w => (measurableSet_shortStretch u w m R).preimage (measurable_closeAt U))
          f (fun w => ((measurable_const.add ((hxmeas u w).comp (measurable_closeAt U))).pow_const (2 * r)).ennreal_ofReal)
      change (offIntegral L β U u (fun ω w => if event ω w then f ω w else 0) / q) ^ 2 ≤ _ at hs
      have hmoment : offIntegral L β U u (fun ω w => f ω w ^ 2) / q ≤ moment := by
        simp_rw [hf2]
        exact (ENNReal.div_le_iff' hq₀ hqt).mpr (hshifted U u)
      simp_rw [hmask]
      apply (ENNReal.div_le_iff' hq₀ hqt).mp
      have hsq := hs.trans (mul_le_mul' htail hmoment); have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have h := ENNReal.rpow_le_rpow hsq hhalf
      simpa only [← ENNReal.rpow_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hhalf, D₂, offIntegral] using h
    have hmarked := Auxiliary88.marked_contact_cs hL₁ hβ j i F hF D₂ hRow; change ν j (fun ω _ u w => F ω (u i) w) ≤ _
    refine hmarked.trans ?_
    change ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) * (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) * D₂ ^ (1 / 2 : ℝ) ≤ _
    dsimp only [D₂, tail, moment, k]
    rw [hq, short_stretch_factors r G χ a m H D s (1 + B) hG hχ ha hmr hH hD (by positivity)]
    have hs : s / 4 = (β : ℝ) * a * (m : ℝ) / (32 * Real.sqrt R) := by dsimp only [s]; ring
    rw [hs]; change _ ≤ ENNReal.ofReal (C₁ * G⁻¹ * (1+B) ^ r * (nχ / (m : ℝ)) ^ (1 / 2 : ℝ) * Real.exp _) * _ * _; gcongr

open Auxiliary536

-- Two smoothed factors use the height bound. Three use Young and Hölder.
private theorem diagram_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ) ≤ 2) {x : ℝ≥0∞} (hx : ENNReal.ofReal (entryJ L) ≤ x)
    (hm : (∑' z, smoothed L β z ^ (3 / 2 : ℝ)) ^ 2 ≤ x) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let t := twoPoint L β
    (⨆ z, (J ⋆ᵣ₊ (t ⋆ᵣ₊ (t ⋆ᵣ₊ t))) z) ≤ 15 * x := by
  intro J t; let j := ENNReal.ofReal (entryJ L); let p := smoothed L β; let M := ∑' z, p z ^ (3 / 2 : ℝ)
  let atom := fun z : Site => if z = 0 then (1 : ℝ≥0∞) else 0
  have ht : t ≤ fun z => atom z + 2 * p z := by
    intro z
    by_cases hz : z = 0
    · exact (twoPoint_le_one L β z).trans (by simp [atom, hz])
    · refine (Auxiliary17.twoPoint_le_firstEdge L β hz).trans ?_
      simp only [atom, hz, ite_false, zero_add, p, smoothed, Auxiliary519.conv_eq_tsum]; rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun y => by
        rw [ENNReal.ofReal_mul β.coe_nonneg, mul_assoc, sub_eq_neg_add]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hb |>.trans_eq (by simp)) _
  have hJ (z : Site) : J z ≤ j := by unfold J j; rw [interaction_eq_ite]; split <;> simp
  have hJs : ∑' z, (J z) ^ (3 : ℝ) = j ^ 2 := by
    have h (z : Site) : J z ^ (3 : ℝ) = j ^ 2 * J z := by unfold J; rw [interaction_eq_ite]; split <;> simp [j, pow_succ]
    simp_rw [h, ENNReal.tsum_mul_left]
    rw [show (∑' z, J z) = 1 by
      unfold J
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
        Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one], mul_one]
  have hl (z : Site) : (J ⋆ᵣ₊ p) z ≤ x := by
    have hh := tsum_mul_rpow_three_le (fun y => J y ^ (3 : ℝ)) (fun y => p (-y + z) ^ (3 / 2 : ℝ)) (fun _ => (0 : ℝ≥0∞))
      (α := 1 / 3) (β := 2 / 3) (γ := 0) (by norm_num) (by norm_num) le_rfl (by norm_num)
    simp only [ENNReal.rpow_zero, mul_one, ← ENNReal.rpow_mul, show (3 * (1 / 3) : ℝ) = 1 by norm_num, show (3 / 2 * (2 / 3) : ℝ) = 1 by norm_num,
      ENNReal.rpow_one] at hh
    rw [show (∑' y, p (-y + z) ^ (3 / 2 : ℝ)) = M by
      simpa [M, Equiv.subLeft, sub_eq_add_neg, add_comm] using (Equiv.subLeft z).tsum_eq (fun y => p y ^ (3 / 2 : ℝ)), hJs] at hh
    rw [Auxiliary519.conv_eq_tsum]
    refine hh.trans ?_
    rw [show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num, ENNReal.rpow_mul, ENNReal.rpow_two]
    exact (mul_le_mul' (ENNReal.rpow_le_rpow (pow_le_pow_left' hx 2) (by norm_num)) (ENNReal.rpow_le_rpow hm (by norm_num))).trans_eq (by
        rw [← ENNReal.rpow_two x, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num)
  have hp (z : Site) : p z ≤ 3 * x := by
    change (J ⋆ᵣ₊ t) z ≤ _
    refine (conv_mono J t J _ le_rfl ht z).trans ?_
    rw [conv_atom_scale]; exact (add_le_add ((hJ z).trans hx) (mul_le_mul_right (hl z) _)).trans_eq (by ring)
  have hp₂ (z : Site) : (p ⋆ᵣ₊ p) z ≤ 2 * x := by
    have hh := tsum_mul_rpow_three_le (fun y => p y ^ (2 : ℝ)) (fun y => p (-y + z) ^ (2 : ℝ)) (fun _ => (0 : ℝ≥0∞))
      (α := 1 / 2) (β := 1 / 2) (γ := 0) (by norm_num) (by norm_num) le_rfl (by norm_num)
    simp only [ENNReal.rpow_zero, mul_one, ← ENNReal.rpow_mul, show (2 * (1 / 2) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hh
    rw [show (∑' y, p (-y + z) ^ (2 : ℝ)) = ∑' y, p y ^ (2 : ℝ) by
      simpa [Equiv.subLeft, sub_eq_add_neg, add_comm] using (Equiv.subLeft z).tsum_eq (fun y => p y ^ (2 : ℝ)),
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hh
    simp only [ENNReal.rpow_two] at hh; have hsum : ∑' y, p y ^ 2 ≤ M * (3 * x) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun y => ?_
      conv_lhs => rw [← ENNReal.rpow_two, show (2 : ℝ) = 3 / 2 + 1 / 2 by norm_num, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (hp y) (by norm_num : (0 : ℝ) ≤ 1 / 2)) _
    have hs : M ≤ x ^ (1 / 2 : ℝ) := by
      have h := ENNReal.rpow_le_rpow hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
      change (M ^ 2) ^ (1 / 2 : ℝ) ≤ _ at h
      rwa [← ENNReal.rpow_two M, ← ENNReal.rpow_mul, show (2 * (1 / 2) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h
    have hbound := mul_le_mul_left hs ((3*x) ^ (1 / 2 : ℝ))
    conv_rhs at hbound => rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      show x * (3*x) = 3 * x ^ 2 by ring, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hpow : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
    rw [hpow] at hbound; have hconst : (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), ← ENNReal.rpow_mul]
      norm_num [ENNReal.rpow_two]
    rw [Auxiliary519.conv_eq_tsum]
    refine hh.trans (hsum.trans (hbound.trans ?_))
    exact mul_le_mul_left hconst x
  have hpt (z : Site) : (p ⋆ᵣ₊ t) z ≤ 7 * x := (conv_mono p t p _ le_rfl ht z).trans (by
      rw [conv_atom_scale]; exact (add_le_add (hp z) (mul_le_mul_right (hp₂ z) _)).trans_eq (by ring))
  refine iSup_le fun z => ?_
  simp only [← Auxiliary527.conv_assoc]; change ((p ⋆ᵣ₊ t) ⋆ᵣ₊ t) z ≤ _
  refine (conv_mono _ t _ _ le_rfl ht z).trans ?_
  rw [conv_atom_scale, Auxiliary527.conv_assoc p t p, Auxiliary527.conv_comm t p, ← Auxiliary527.conv_assoc p p t]; have hlast := (conv_mono (p ⋆ᵣ₊ p) t _ _ le_rfl ht z)
  rw [conv_atom_scale, Auxiliary519.conv_assoc p p p] at hlast
  calc
    _ ≤ 7 * x + 2 * (2 * x + 2 * x) := add_le_add (hpt z) (mul_le_mul_right (hlast.trans (add_le_add (hp₂ z)
        (mul_le_mul_right ((conv_three_le p z).trans hm) _))) _)
    _ = _ := by ring

theorem power_log_decay {a : ℝ} (ha : 0 < a) (n : ℕ) : Tendsto (fun L => entryJ L ^ a * entryR L ^ n) atTop (𝓝 0) := by
  have hR : Tendsto entryR atTop atTop := by exact tendsto_atTop_mono (fun L => by rw [entryR_eq]; linarith) tendsto_log_rangeCount
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (hR.const_mul_atTop ha); rw [← mul_zero (Real.exp a / a ^ n)]
  refine (h.const_mul (Real.exp a / a ^ n)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  change (Real.exp a / a ^ n) * ((a * entryR L)^n * Real.exp (-(a * entryR L))) = _
  have hr : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have he : Real.exp a * Real.exp (-(a * entryR L)) = entryJ L ^ a := by
    rw [← Real.exp_add, entryR_eq, entryJ, Real.inv_rpow hr.le, Real.rpow_def_of_pos hr, ← Real.exp_neg]
    congr 1
    ring
  rw [mul_pow, ← he]
  field_simp

theorem deletion_history {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : (β : ℝ) ≤ 2) {x : ℝ} (hx : entryJ L ≤ x)
    (hm : (∑' z, smoothed L β z ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal (Real.sqrt x))
    (b : ℝ≥0) (hb : b ≤ β) :
    1 - flowG L b ≤ 15 * x ∧ earlyDeletionError L b ≤ 45 * x := by
  have hx₀ := (entryJ_pos hL).le.trans hx; have hsub := (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  let J := fun z => ENNReal.ofReal (interaction L z)
  let t := twoPoint L b; let K := J ⋆ᵣ₊ (t ⋆ᵣ₊ (t ⋆ᵣ₊ t))
  have hmono : smoothed L b ≤ smoothed L β := fun z => Auxiliary527.conv_mono (fun _ => le_rfl) (Auxiliary519.twoPoint_mono_intensity L hb) z
  have hmass : (∑' z, smoothed L b z ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal (Real.sqrt x) :=
    (tsum_le_tsum fun z => ENNReal.rpow_le_rpow (hmono z) (by norm_num)).trans hm
  have hK : (⨆ z, K z) ≤ ENNReal.ofReal (15 * x) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    refine diagram_bound hL ((NNReal.coe_le_coe.mpr hb).trans hi) (ENNReal.ofReal_le_ofReal hx) ?_
    exact (pow_le_pow_left' hmass 2).trans_eq (by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hx₀])
  refine ⟨Auxiliary758.deficit_le_triangle hL hsub (by positivity) ((le_iSup K 0).trans hK), ?_⟩
  have hfour : (⨆ z, (K ⋆ᵣ₊ t) z) ≤ ENNReal.ofReal (15 * x) * susceptibility L b := by
    refine iSup_le fun z => ?_
    rw [Auxiliary527.conv_eq_tsum, ← tsum_twoPoint, ← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum fun y => mul_le_mul_left ((le_iSup K y).trans hK) (t (z-y))).trans_eq ?_
    exact (Equiv.subLeft z).tsum_eq (fun y => ENNReal.ofReal (15*x) * t y)
  have hU : (⨆ z, (J ⋆ᵣ₊ ((t ⋆ᵣ₊ t) ⋆ᵣ₊ (t ⋆ᵣ₊ t))) z) / susceptibility L b ≤ ENNReal.ofReal (15 * x) := by
    simp only [K, ← Auxiliary527.conv_assoc] at hfour ⊢
    exact (ENNReal.div_le_div_right hfour _).trans_eq (ENNReal.mul_div_cancel_right
      (zero_lt_one.trans_le (one_le_susceptibility L b)).ne' (susceptibility_lt_top hsub).ne)
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (add_le_add hK (mul_le_mul_right hU _)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem early_spatial_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    let f := fun x => flowS L x / entryQJ L
    ∃ d, HasDerivWithinAt f d (Ici 0) b ∧ d ≤ 1 + 2 * (1 - flowG L b) * chiReal L b * f b := by
  intro f; have hq := Auxiliary519.qpos hL; have hχ := chiReal_pos (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hc : HasDerivWithinAt (chiReal L) (flowG L b * chiReal L b ^ 2) (Ici 0) b := by
    rw [flowG, div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]; exact (chi_deriv_le_chi_sq hL hb).1.hasDerivWithinAt
  have hl (a : ℝ≥0) (ha : (a : ℝ≥0∞) < criticalIntensity L) : Auxiliary519.Loss L a :=
    ⟨fun z => (entry_first_merger_loss ha z).1, fun z => (entry_first_merger_loss ha z).2.1, fun z => (entry_first_merger_loss ha z).2.2.2.1,
      fun z => (entry_first_merger_loss ha z).2.2.2.2⟩
  obtain ⟨hd, hs⟩ := Auxiliary519.s_deriv hL hb hl
  have hs₀ : 0 ≤ Auxiliary519.s L b := ENNReal.toReal_nonneg
  have ht : (∑' z, ‖latticeEuclid z‖ ^ 2 * Auxiliary519.D L b z) ≤ entryQJ L * chiReal L b ^ 2 + 2 * Auxiliary519.s L b * chiReal L b := by
    obtain ⟨hm, hm'⟩ := Auxiliary519.real_M (f := Auxiliary519.K L b) (by rw [Auxiliary519.M_K hL hb]; exact ENNReal.ofReal_ne_top)
    rw [Auxiliary519.M_K hL hb, ENNReal.toReal_ofReal (by positivity)] at hm'
    exact (hs.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left (sub_nonneg.mp ((hl b hb).leK z)) (sq_nonneg _)) hm).trans_eq hm'
  have hf : f = fun x => Auxiliary519.s L x / (entryQJ L * chiReal L x ^ 2) := by
    funext x
    change flowS L x / entryQJ L = _; rw [Auxiliary519.S_eq]; simp only [div_div, mul_comm (chiReal L x ^ 2)]
  rw [hf]
  refine ⟨_, hd.div ((hc.pow 2).const_mul _) (by positivity), ?_⟩
  apply (div_le_div_of_nonneg_right (sub_le_sub_right
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ entryQJ L * chiReal L b ^ 2)) _) (sq_nonneg _)).trans_eq
  field_simp
  ring

theorem early_antitone {f d : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Ici 0) x ∧ d x ≤ 0) :
    AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _) ?_ ?_ ?_
  · exact fun x hx => (hd x hx).1.continuousWithinAt.mono fun y hy => ha.trans hy.1
  · exact fun x hx => (hd x (interior_subset hx)).1.mono fun y hy => ha.trans (interior_subset hy).1
  · exact fun x hx => (hd x (interior_subset hx)).2

theorem early_scales {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/10)
    (hG : ∀ b : ℝ≥0, b ≤ β → 1 - flowG L b ≤ δ) :
    let f := fun b => flowS L b / entryQJ L
    (β : ℝ) ≤ 1 + δ * β ∧
    AntitoneOn (fun b => Real.exp (-(4 * δ) * flowTime L b) * f b - b) (Icc 0 (β : ℝ)) := by
  intro f; have cast (b : ℝ) (hb : b ∈ Icc 0 (β : ℝ)) := Real.coe_toNNReal b hb.1
  have sub (b : ℝ) (hb : b ∈ Icc 0 (β : ℝ)) := (ENNReal.ofReal_le_ofReal hb.2).trans_lt (by simpa using hβ)
  have hg (b : ℝ) (hb : b ∈ Icc 0 (β : ℝ)) : 1 - flowG L b ≤ δ := by simpa only [cast b hb] using hG b.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hb.2)
  have hc (b : ℝ) (hb : b ∈ Icc 0 (β : ℝ)) := Auxiliary745.chi_deriv hL hb.1 (sub b hb)
  have hh := early_antitone (a := 0) (b := (β : ℝ)) (f := fun b => (chiReal L b)⁻¹ + (1-δ)*b)
    (d := fun b => -flowG L b + (1-δ)) le_rfl (fun b hb => by
      refine ⟨?_, by linarith [hg b hb]⟩
      convert (((hc b hb).2.inv (chiReal_pos (sub b hb)).ne').add ((hasDerivAt_id' b).const_mul (1-δ)).hasDerivWithinAt) using 1
      field_simp [(chiReal_pos (sub b hb)).ne'])
  have hzero : chiReal L 0 = 1 := by simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  have hβχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
  have hbnd := hh ⟨le_rfl, β.coe_nonneg⟩ ⟨β.coe_nonneg, le_rfl⟩ β.coe_nonneg; simp only [hzero, inv_one, mul_zero, add_zero] at hbnd
  refine ⟨by linarith [inv_nonneg.mpr hβχ.le], ?_⟩
  apply early_antitone (d := fun b => Real.exp (-(4*δ) * flowTime L b) * (derivWithin f (Ici 0) b - 4*δ * (flowG L b * chiReal L b) * f b) - 1) le_rfl
  intro b hb
  obtain ⟨d, hd, hle⟩ := early_spatial_derivative hL (b := b.toNNReal) (sub b hb)
  rw [cast b hb] at hd hle; rw [hd.derivWithin (uniqueDiffOn_Ici _ _ hb.1)]
  have ht := ((hc b hb).2.log (chiReal_pos (sub b hb)).ne').congr_deriv (show _ = flowG L b * chiReal L b by field_simp)
  refine ⟨?_, ?_⟩
  · convert (((ht.const_mul (-(4*δ))).exp).mul hd).sub (hasDerivAt_id' b).hasDerivWithinAt using 1
    · funext x; rfl
    · dsimp [flowTime]; ring
  · have hχ := (chiReal_pos (sub b hb)).le
    have hf : 0 ≤ f b := div_nonneg (div_nonneg (div_nonneg ENNReal.toReal_nonneg hχ) hχ) (Auxiliary519.qpos hL).le
    have h := mul_le_mul_of_nonneg_right (show 2*(1-flowG L b) ≤ 4*δ*flowG L b by
      nlinarith [hg b hb, mul_nonneg hδ (show 0 ≤ flowG L b - 1/2 by linarith [hg b hb])])
      (mul_nonneg (chiReal_pos (sub b hb)).le hf)
    have hT : 0 ≤ flowTime L b := Real.log_nonneg (one_le_chiReal (sub b hb))
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ 4 * δ)) hT)
    nlinarith [mul_le_mul_of_nonneg_left (show d - 4*δ*(flowG L b*chiReal L b)*f b ≤ 1 by linarith [hle])
      (Real.exp_pos (-(4*δ)*flowTime L b)).le]

-- Multiplying the marked equation by V removes its logarithmic derivative.
theorem marked_damping {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb0 : 0 < (b : ℝ)) (θ : UnitAddTorus (Fin 6))
    {U B d e : ℝ} {n : ℕ} (hU : 1 ≤ U) (hB : 0 ≤ B) (he : 0 < e)
    (hm : volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ (n+2)) ≤ ENNReal.ofReal B)
    (hv : eta1 L b + eta2 L b + ⨆ θ, markVariance L b θ ≤ ENNReal.ofReal (2*d))
    (hr : (markRayleigh L b θ).re ≤ e) :
    let q (x : ℝ) := (markedKernelHat L x.toNNReal θ).re; let Q (x : ℝ) := flowV L x * q x
    DifferentiableAt ℝ Q b ∧ (max (B / U ^ n) (4 * U * d / e ^ 2) < Q b → timeDeriv L Q b + (2 - 6*e) * Q b < 0) := by
  intro q Q; have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hpos := Ici_mem_nhds hb0
  obtain ⟨hg, _, hV, hV1⟩ := flowG_flowV_bounds hL hb
  have hS := mul_pos hg (chiReal_pos hb')
  have hid (x : ℝ≥0) (hx : (x : ℝ≥0∞) < criticalIntensity L) := (mark_residual_and_kernel_identities hL hx θ).2.2.2.2.1
  have hi := (mark_residual_and_kernel_identities hL hb θ).2.2.2.1
  obtain ⟨hd, hflow⟩ := Auxiliary1002.early_flow hL hb hb0 θ hid hi
  have hlog := (moment_generator hL hb).2.2.2.2.1.hasDerivWithinAt; have hder := (hlog.hasDerivAt hpos).exp
  have hVlog : derivWithin (fun x => Real.log (flowV L x)) (Ici 0) b = vRate L b * (flowG L b * chiReal L b) := by
    rw [vRate, timeDeriv_eq _ b.coe_nonneg hb', div_mul_cancel₀ _ hS.ne']
  rw [Real.exp_log hV, hVlog] at hder
  have hVd := hder.congr_of_eventuallyEq ((ENNReal.continuous_ofReal.tendsto (b : ℝ)).eventually
    (gt_mem_nhds hb') |>.mono fun x hx => (Real.exp_log (flowV_pos hx)).symm)
  have hQ : HasDerivAt Q _ b := hVd.mul hd.hasDerivAt
  refine ⟨hQ.differentiableAt, fun hbig => ?_⟩
  have hF : 0 < Q b := lt_of_le_of_lt (by positivity : 0 ≤ max (B / U ^ n) (4 * U * d / e ^ 2)) hbig
  have hq0 : 0 < q b := pos_of_mul_pos_right hF hV.le; have hle : Q b ≤ q b := mul_le_of_le_one_left hq0.le hV1
  obtain ⟨_, herror⟩ := Auxiliary1002.cut_estimate hL hb θ hU hB he hm (hid b hb) hi (fourier_mark_norm hb θ)
    (by simp only [q, Real.toNNReal_coe]) hv ((le_max_left _ _).trans (hbig.le.trans hle)) hq0
    (by simpa only [mul_comm (e ^ 2)] using (div_le_iff₀ (sq_pos_of_pos he)).mp ((le_max_right _ _).trans (hbig.le.trans hle)))
  have hQD : timeDeriv L Q b = flowV L b * (vRate L b * q b + timeDeriv L q b) := by
    rw [timeDeriv_eq Q b.coe_nonneg hb', timeDeriv_eq q b.coe_nonneg hb', derivWithin_of_mem_nhds hpos, derivWithin_of_mem_nhds hpos, hQ.deriv]
    unfold q
    field_simp [hS.ne', (chiReal_pos hb').ne']
  have hbound : timeDeriv L Q b + (2 - 2*(markRayleigh L b θ).re) * Q b ≤ 3*e*Q b := calc
    _ = flowV L b * (timeDeriv L q b + (2 + vRate L b - 2*(markRayleigh L b θ).re) * q b) := by rw [hQD]; unfold Q; ring
    _ ≤ flowV L b * (3*e*q b) := mul_le_mul_of_nonneg_left (hflow.trans_le (by
      simpa only [normalizedVolume, Complex.ofReal_div] using herror)) hV.le
    _ = _ := by unfold Q; ring
  nlinarith only [hbound, mul_le_mul_of_nonneg_right hr hF.le, mul_pos he hF]

private theorem marked_capped {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {P Cs R e : ℝ} (hR : 0 < R) (he : 0 < e) (he₁ : e ≤ 1/14)
    (hsrc : F20b.EarlyPositiveSource 1 P Cs L β)
    (hlocal : ∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / entryJ L) ≤ flowTime L b → 0 < (b : ℝ) ∧ 1/2 ≤ flowV L b ∧
      |xiSqReal L b / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L b))) - 1| ≤ 1/2 ∧
      eta1 L b + eta2 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (2 * entryJ L ^ (5/4 : ℝ)) ∧
      (R ≤ torusFreqNorm θ * corrLength L b → (markRayleigh L b θ).re ≤ e)) :
    let w := torusFreqNorm θ * corrLength L β
    (markedKernelHat L β θ).re ≤ 2 * ((2+2*R)^4 + 16*(Auxiliary1319.V 10 + 4/e^2)) * (1 + min w (entryJ L ^ (-(1/4) : ℝ))) ^ (-4+12*e) := by
  intro w; let A := 1+2*R; let j := entryJ L; let U := j ^ (-(1/4) : ℝ); let m := max 1 (min w U / A); let F := (Auxiliary1319.V 10 + 4/e^2) * j
  let q (b : ℝ) := flowV L b * (markedKernelHat L b.toNNReal θ).re; have hj := entryJ_pos hL; have hj₁ := (Auxiliary521.entryJ_lt_one hL).le
  have hU := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj₁ (by norm_num : (-(1/4) : ℝ) ≤ 0)
  have hA : 1 ≤ A := by unfold A; linarith
  have hm : 1 ≤ m := le_max_left _ _; have hm₀ := zero_lt_one.trans_le hm
  have hmU : m ≤ U := max_le hU ((div_le_iff₀ (by linarith)).mpr ((min_le_right _ _).trans (le_mul_of_one_le_right (by positivity) hA)))
  have htime : 2*Real.log m ≤ Real.log (1/j) := by
    have h := Real.log_le_log hm₀ hmU; rw [Real.log_rpow hj] at h; rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos hj.le hj₁]
  have hq (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) : q b ≤ 1 := by
    have h := Auxiliary1002.q_le_one hb θ (mark_residual_and_kernel_identities hL hb θ).2.2.2.2.1
    simpa only [q, Real.toNNReal_coe] using (mul_le_of_le_one_right (flowG_flowV_bounds hL hb).2.2.1.le h).trans (flowG_flowV_bounds hL hb).2.2.2
  have hB : 0 ≤ Auxiliary1319.V 10 := by simp [Auxiliary1319.V]
  have hF : 0 ≤ F := by unfold F; positivity
  have hqβ : q β ≤ Real.exp (-(2-6*e)*(2*Real.log m)) + F := by
    rcases hm.eq_or_lt with heq | hlt
    · simp only [← heq, Real.log_one, mul_zero, Real.exp_zero]; exact (hq β hβ).trans (le_add_of_nonneg_right hF)
    obtain ⟨invχ, _, _, hinv, _⟩ := hsrc
    let χ := chiReal L β; let b := invχ (Real.exp (-(2*Real.log m))*χ)
    have hx := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    have hexp : j ≤ Real.exp (-(2*Real.log m)) := by
      apply (Real.log_le_iff_le_exp hj).mp
      rw [one_div, Real.log_inv] at htime
      linarith
    obtain ⟨hb, hc⟩ := hinv (Real.exp (-(2*Real.log m))*χ) ⟨by
      rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hexp hx.le,
      mul_le_of_le_one_left hx.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (Real.log_nonneg hm))))⟩
    have htb : flowTime L b = flowTime L β - 2*Real.log m := by
      rw [flowTime, hc, Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp, flowTime]; ring
    have hl (x : ℝ≥0) (hx : b ≤ x) (hx' : x ≤ β) := hlocal x hx' ((by linarith : flowTime L β - Real.log (1/j) ≤ flowTime L b).trans
        (Auxiliary269.time_mono hx (susceptibility_lt_top ((ENNReal.coe_le_coe.mpr hx').trans_lt hβ)).ne))
    rw [← show flowTime L β - flowTime L b = 2*Real.log m by linarith]
    refine Auxiliary1002.compare hL (hl b le_rfl hb).1 hb hβ hF (by linarith) (hq b ((ENNReal.coe_le_coe.mpr hb).trans_lt hβ)) ?_
    intro x hx hx'; have hsub := (ENNReal.coe_le_coe.mpr hx').trans_lt hβ
    obtain ⟨hx0, hV, hξ, hv, hr⟩ := hl x hx hx'
    have hw := Auxiliary1002.exterior (k := torusFreqNorm θ) hm₀ (by unfold torusFreqNorm; positivity) hR
      (by have hm' : m = min w U / A := max_eq_right (by by_contra! h; exact hlt.not_ge (max_le le_rfl h.le))
          have hA' : 0 < A := by linarith
          have h' := (le_div_iff₀ hA').mp hm'.le; change 2 * R * m ≤ w
          nlinarith only [h', min_le_left w U, hm])
      (by linarith [Auxiliary269.time_mono hx (susceptibility_lt_top hsub).ne]) hξ
    obtain ⟨hd, hd'⟩ := marked_damping hL hsub hx0 θ hU hB he (Auxiliary1319.vb hsub hV 10) hv (hr hw)
    refine ⟨hd, fun h => hd' (lt_of_le_of_lt ?_ h)⟩
    have hU8 : U ^ 8 = (j ^ 2)⁻¹ := by
      rw [show U = j ^ (-(1/4):ℝ) from rfl, ← Real.rpow_mul_natCast hj.le,
        show -(1/4:ℝ) * ↑(8:ℕ) = -(2:ℝ) by norm_num, Real.rpow_neg hj.le, Real.rpow_two]
    have hdj : U * j ^ (5/4:ℝ) = j := by
      rw [show U = j ^ (-(1/4):ℝ) from rfl, ← Real.rpow_add hj, show -(1/4:ℝ)+5/4 = 1 by norm_num, Real.rpow_one]
    rw [hU8, div_inv_eq_mul, mul_assoc 4, hdj, max_le_iff]; have hj2 : j^2 ≤ j := by nlinarith [mul_nonneg hj.le (sub_nonneg.mpr hj₁)]
    exact ⟨(mul_le_mul_of_nonneg_left hj2 hB).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hj.le),
      by unfold F; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hj.le⟩
  -- The exponential and the forcing floor are both bounded at the capped scale.
  have hY : 1 + min w U ≤ (1+A)*m := by linarith [(div_le_iff₀ (by linarith : 0 < A)).mp (le_max_right (1:ℝ) (min w U/A))]
  have hY₀ : 1 ≤ 1 + min w U := le_add_of_nonneg_right
    (le_min (mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg L β)) (zero_le_one.trans hU))
  have hscale : q β ≤ ((1+A)^4 + 16*(Auxiliary1319.V 10 + 4/e^2)) * (1 + min w U)^(-4+12*e) := by
    have hpow : Real.exp (-(2-6*e)*(2*Real.log m)) = m^(-4+12*e) := by rw [Real.rpow_def_of_pos hm₀]; congr 1; ring
    rw [hpow] at hqβ; have hneg : -4+12*e ≤ 0 := by linarith
    have hfloor : j ≤ 16*(1 + min w U)^(-4+12*e) := by
      have h := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1+min w U)
        (show 1+min w U ≤ 2*U by linarith [min_le_right w U]) (by norm_num : (-4:ℝ) ≤ 0)
      have hU' : (2*U)^(-4:ℝ) = j/16 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), show U = j ^ (-(1/4):ℝ) from rfl, ← Real.rpow_mul hj.le]
        norm_num [Real.rpow_neg, Real.rpow_natCast]; ring
      rw [hU'] at h
      nlinarith only [h, Real.rpow_le_rpow_of_exponent_le hY₀ (by linarith : (-4:ℝ) ≤ -4+12*e)]
    rw [add_mul]
    refine hqβ.trans (add_le_add ?_ ?_)
    · have ht := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1+min w U) hY hneg
      have hA' : 0 < 1+A := by linarith
      rw [Real.mul_rpow hA'.le hm₀.le, show -4+12*e = -(4-12*e) by ring,
        Real.rpow_neg hA'.le, ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hA' _)] at ht
      have ht' : m ^ (-4+12*e) ≤ (1+min w U)^(-4+12*e) * (1+A)^(4-12*e) := by
        simpa only [show -(4-12*e) = -4+12*e by ring] using ht
      have hcoef : (1+A)^(4-12*e) ≤ (1+A)^4 := by
        rw [← Real.rpow_natCast (1+A) 4]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hA]) (by norm_num; linarith only [he])
      exact ht'.trans ((mul_le_mul_of_nonneg_left hcoef (Real.rpow_nonneg (by linarith only [hY₀]) _)).trans_eq (mul_comm _ _))
    · unfold F; nlinarith only [mul_le_mul_of_nonneg_left hfloor (show 0 ≤ Auxiliary1319.V 10 + 4/e^2 by positivity)]
  have hV := (hlocal β le_rfl (sub_le_self _ (Real.log_nonneg (one_le_div hj |>.2 hj₁)))).2.1; have hqnon : 0 ≤ (markedKernelHat L β θ).re := by
    rw [(mark_residual_and_kernel_identities hL hβ θ).2.2.2.2.1, Complex.ofReal_re]
    rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun A => mul_nonneg (Auxiliary214.normalizedVolume_nonneg hβ A) (sq_nonneg _))]
    exact ENNReal.toReal_nonneg
  simp only [q, Real.toNNReal_coe] at hscale
  nlinarith only [hscale, mul_le_mul_of_nonneg_right hV hqnon]

-- At the initial intensity or at a frequency-dependent crossing, a fixed scalar
-- gap starts the comparison for the reciprocal multiplier.
private theorem early_scalar_forward {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    {d E : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (_hE : 0 ≤ E) (hE' : E ≤ d/4)
    (hsmall : Real.exp (E * (flowTime L b - flowTime L a)) ≤ 2)
    (ha : phi L a θ ≤ 1-d)
    (hr : ∀ x ∈ Icc a b, (markRayleigh L x θ).re ≤ phi L x θ + E) :
    phi L b θ ≤ (4 / d) * (chiReal L a / chiReal L b) := by
  have ha' := (ENNReal.coe_le_coe.mpr hab).trans_lt hb; have he : 0 < 1-E := by linarith
  let B := (1-E)⁻¹; let z (x : ℝ) := (phi L x.toNNReal θ)⁻¹; let w (x : ℝ) := Real.exp (-(1-E)*(flowTime L x-flowTime L a))
  let f (x : ℝ) := -(w x * (z x - B)); have hm : AntitoneOn f (Icc (a : ℝ) b) := by
    apply Auxiliary598.early_antitone (a := (a : ℝ)) (d := fun x =>
      w x * (flowG L x * chiReal L x) * (z x * ((markRayleigh L x.toNNReal θ).re - E) - 1)) a.coe_nonneg
    intro x hx; have hx0 := a.coe_nonneg.trans hx.1; have hx' := Real.coe_toNNReal x hx0
    have hsub : ENNReal.ofReal x < criticalIntensity L := (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hb)
    have hq := chiReal_pos hsub; have ⟨hg, hc⟩ := Auxiliary745.chi_deriv hL hx0 hsub
    have ht := (hc.log hq.ne').congr_deriv (show _ = flowG L x * chiReal L x by field_simp)
    have hp : 0 < phi L x.toNNReal θ := (phi_bounds hL (β := x.toNNReal) hsub θ).2.2.1.trans_le (phi_bounds hL (β := x.toNNReal) hsub θ).2.2.2
    obtain ⟨hdp, hp'⟩ := phi_time_derivative_rayleigh hL (β := x.toNNReal) hsub θ
    rw [hx'] at hdp; rw [hx', timeDeriv_eq _ hx0 hsub, div_eq_iff (mul_pos hg hq).ne'] at hp'
    have hdz := ((hdp.hasDerivWithinAt.congr_deriv hp').inv hp.ne')
    have h := hr x.toNNReal ⟨by rw [← NNReal.coe_le_coe, hx']; exact hx.1, Real.toNNReal_le_iff_le_coe.mpr hx.2⟩
    have hcancel : z x * phi L x.toNNReal θ = 1 := inv_mul_cancel₀ hp.ne'
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos (by unfold w; positivity) (by
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (show (markRayleigh L x.toNNReal θ).re - E ≤ phi L x.toNNReal θ by linarith only [h])
        (inv_nonneg.mpr hp.le)).trans_eq hcancel))⟩
    apply (((((ht.sub_const _).const_mul (-(1-E))).exp).mul (hdz.sub_const B)).neg).congr_deriv
    dsimp only [w, z, B, flowTime, Pi.inv_apply]
    field_simp [hp.ne', he.ne']
    ring
  have hp : 0 < phi L a θ := (phi_bounds hL ha' θ).2.2.1.trans_le (phi_bounds hL ha' θ).2.2.2; have hz : 1 + d ≤ z a := by
    have ha0 : (a : ℝ).toNNReal = a := Real.toNNReal_coe; change 1 + d ≤ (phi L (a : ℝ).toNNReal θ)⁻¹; rw [ha0, ← one_div, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left ha hd.le]
  have hB : B ≤ 1+d/2 := by
    dsimp only [B]; rw [← one_div, div_le_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_right hE' hd.le, mul_le_mul_of_nonneg_left hd₁ hd.le]
  have h := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ (show (a : ℝ) ≤ b from hab); have hwb : w b ≤ 2 * (chiReal L a / chiReal L b) := by
    dsimp only [w]
    rw [show -(1-E)*(flowTime L b-flowTime L a) = E*(flowTime L b-flowTime L a)+(flowTime L a-flowTime L b) by ring,
      Real.exp_add, Real.exp_sub, exp_flowTime (show ENNReal.ofReal (a:ℝ) < criticalIntensity L by simpa using ha'),
      exp_flowTime (show ENNReal.ofReal (b:ℝ) < criticalIntensity L by simpa using hb)]
    exact mul_le_mul_of_nonneg_right hsmall (div_nonneg (chiReal_pos (L := L) (β := (a:ℝ)) (by simpa using ha')).le
      (chiReal_pos (L := L) (β := (b:ℝ)) (by simpa using hb)).le)
  have hza : d/2 ≤ w b * z b := by
    have hz' : 0 ≤ w b * B := by unfold w B; positivity
    change -(w b * (z b - B)) ≤ -(w a * (z a - B)) at h; have hwa : w a = 1 := by simp [w]
    rw [hwa, one_mul] at h
    nlinarith only [neg_le_neg_iff.mp h, hz, hB, hz']
  have hzb : z b = (phi L b θ)⁻¹ := by simp [z]
  have hpb : 0 < phi L b θ := (phi_bounds hL hb θ).2.2.1.trans_le (phi_bounds hL hb θ).2.2.2; rw [hzb, ← div_eq_mul_inv, le_div_iff₀ hpb] at hza
  rw [mul_comm (4/d), ← mul_div_assoc, le_div_iff₀ hd]
  linarith only [hza, hwb]

private theorem early_coarse_phi {D M : ℝ} (hD : 0 < D) (hM : 0 < M) :
    ∃ C g : ℝ, 0 < C ∧ 0 < g ∧ g ≤ 1 ∧ ∀ L : ℕ, 1 ≤ L → ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ b → ∀ E : ℝ, 0 ≤ E → E ≤ g/4 →
      Real.exp (E * flowTime L b) ≤ 2 →
      (∀ x ∈ Icc (1/2 : ℝ≥0) b, entryQJ L ≤ D * flowS L x ∧ Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x z) ∧
        twoPointMoment L x 4 ≤ M * (entryQJ L * chiReal L x)^2 ∧
        ∀ θ, (markRayleigh L x θ).re ≤ phi L x θ + E) →
      ∀ θ, phi L b θ ≤ C / (1 + chiReal L b * (1 - (∑' z, (interaction L z : ℂ) * mFourier z θ).re)) := by
  obtain ⟨a,B,ha,hB,hq⟩ := entry_parameters.2
  obtain ⟨H,k,R,hH,hk,_, hheat⟩ := entry_walk_heat_kernel
  let c := min (Real.exp (-1) / 16) (a/(24*D*H)); let ρ := min 1 (min (k/2) (k/(72*D*M*B))); let g := min 1 (c*ρ)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hρ : 0 < ρ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hg : 0 < g := lt_min one_pos (mul_pos hc hρ)
  refine ⟨1 + 16/g + ρ, g, by positivity, hg, min_le_left _ _, ?_⟩
  intro L hL b hb hhalf E hE he hexp hhist θ; let d := 1 - (∑' z, (interaction L z : ℂ) * mFourier z θ).re
  have hd : 0 ≤ d := sub_nonneg.mpr (Auxiliary616.re_Jhat_le_one hL θ); have hbb := (phi_bounds hL hb θ).2.1; have hden : 0 < 1 + chiReal L b * d := by
    linarith only [mul_nonneg (chiReal_pos (L := L) (β := (b:ℝ)) (by simpa using hb)).le hd]
  change _ ≤ (1 + 16/g + ρ) / (1 + chiReal L b * d); rw [le_div_iff₀ hden]
  by_cases hρb : ρ ≤ chiReal L b * d
  · have ha' := (ENNReal.coe_le_coe.mpr hhalf).trans_lt hb
    have hχ : chiReal L (1 / 2 : ℝ≥0) ≤ 2 := by
      have h := (entry_walk_path_domination L (1/2 : ℝ≥0) (by norm_num)).2.1
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rwa [← chiReal_coe, ENNReal.toReal_ofReal (by norm_num), show (1-(↑(1/2 : ℝ≥0) : ℝ))⁻¹ = 2 by norm_num] at hm
    have hgap := Auxiliary2962.initial_gap hL ha' hχ hc (fun x hx => Auxiliary2962.pair_lower hL hx (min_le_left _ _)) θ
    obtain ⟨x, hx, hxφ, hx'⟩ := Auxiliary2962.exists_start hL hb hhalf θ hc hρ hχ hgap hρb (by
      intro y hy hyc _ hy'
      obtain ⟨hs,h4,hm,_⟩ := hhist y hy
      exact Auxiliary2962.crossing_gap hyc θ hk hD hM hc hH hB
        ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
        (min_le_right _ _) (hq L hL).1 (hq L hL).2.1
        ((hheat L hL).2.2.2.1 θ) ((hheat L hL).2.2.2.2 θ) hy' hs h4 hm)
    have hxD : chiReal L x * d ≤ 4 := by
      split_ifs at hx' with h
      · have hd2 : d ≤ 2 := by dsimp only [d]; linarith only [Auxiliary616.neg_one_le_re_Jhat hL θ]
        rw [hx']; nlinarith only [mul_le_mul hχ hd2 hd (by norm_num : (0:ℝ) ≤ 2)]
      · rw [hx'.1]; exact (min_le_left _ _).trans (by norm_num)
    have hxsub := (ENNReal.coe_le_coe.mpr hx.2).trans_lt hb
    have ht := Real.log_nonneg (one_le_chiReal (L := L) (β := (x:ℝ)) (by simpa using hxsub))
    have hbnd := early_scalar_forward hL hx.2 hb θ hg (min_le_left _ _) hE he
      ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ ht) hE)).trans hexp)
      (hxφ.trans (sub_le_sub_left (min_le_right _ _) _))
      (fun z hz => (hhist z ⟨hx.1.trans hz.1,hz.2⟩).2.2.2 θ)
    have hχb := chiReal_pos (L := L) (β := (b:ℝ)) (by simpa using hb)
    rw [← mul_div_assoc] at hbnd; have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hχb).mp hbnd) hd
    nlinarith only [hmul, hbb, hρ.le, mul_le_mul_of_nonneg_left hxD (by positivity : 0 ≤ 4/g), show (4/g)*4 = 16/g by ring]
  · nlinarith only [mul_le_mul_of_nonneg_right hbb hden.le, (not_le.mp hρb).le, show 0 ≤ 16/g by positivity]

end Z6.Auxiliary598
