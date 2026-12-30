module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.StoppedCrudeVolumeMomentInductionAux
import Z6.Foundations.TreeGraph

/-!
# Stopped crude volume moment induction

At a fixed terminal time, the proof uses half the terminal value of G as a common lower bound for
the earlier scales in the moment equation. The window comparison transfers the resulting estimate
to the requested lookback scale.
-/

public section

open MeasureTheory UnitAddTorus Set Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

namespace Auxiliary71

private theorem flowG_le_two {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb₀ : 1 / 2 ≤ (b : ℝ)) (hV : (b : ℝ) ^ 2 * flowG L b ^ 2 ≤ flowV L b) :
    flowG L b ≤ 2 := by
  have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (b : ℝ) < _)
  have htree := volumeMoment_le_tree L b (k := 2) (by decide)
  change volumeMoment L b 2 ≤ (1 : ℕ) * susceptibility L b ^ 3 at htree
  simp only [Nat.cast_one, one_mul, volumeMoment_two] at htree
  have hm := ENNReal.toReal_mono (ENNReal.pow_ne_top (susceptibility_lt_top hb).ne) htree
  rw [volumeSecondMoment_toReal_eq hb, ENNReal.toReal_pow, ← chiReal_coe] at hm
  have hV₁ : flowV L b ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hχ)).2
    apply le_of_mul_le_mul_left (a := chiReal L b) _ hχ
    simpa only [pow_succ, mul_comm] using hm
  have hbt : (1/2 : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right hbt (sq_nonneg (flowG L b))]

private theorem eventually_entry_large (t : ℝ) :
    ∃ n : ℕ, ∀ L ≥ n, t ≤ entryS0 L / 2 := by
  have h := (tendsto_atTop.mp tendsto_log_rangeCount (|t| + 2))
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  refine ⟨n, fun L hL => ?_⟩
  have hlog := hn L hL
  rw [entryS0_eq]
  nlinarith [sq_nonneg (Real.log (rangeCount L) - 1), le_abs_self t]

private noncomputable def delay (L : ℕ) (W : ℝ) (b : ℝ≥0) :=
  W * Real.log (1 / flowLambda L b)

private noncomputable def errorFactor (L : ℕ) (W : ℝ) (b s : ℝ≥0) :=
  (1 + delay L W b) * Real.sqrt (flowLambda L b / flowG L s ^ 3)

private structure Window (L : ℕ) (W Q Cp : ℝ) (b s : ℝ≥0) : Prop where
  pos : 0 < flowG L b
  le_two : flowG L b ≤ 2
  lower : flowG L b / 2 ≤ flowG L s
  upper : flowG L s ≤ 2 * flowG L b
  dpos : 0 < flowLambda L b
  dsmall : flowLambda L b ≤ 1
  vbound : -(1/16) ≤ vRate L b
  err_nonneg : 0 ≤ errorFactor L W b s
  err_pair : Q * errorFactor L W b s ≤ 1/16
  err_target : Cp * errorFactor L W b s ≤ 1/16

end Auxiliary71

open Auxiliary71

/-- The pure terms are the two endpoints of the sum for k ≥ 3. The damping uses the coefficient Cp of
the first one-end estimate. The entry volume bounds are discussed at base:moments. -/
theorem stopped_crude_volume_moment_induction_of_inputs
    (h_normalized_volume_moment_evolution : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (_hk : 1 ≤ k),
      let Site := Fin 6 → ℤ
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
        rootBracket L b (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
          ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
      let moment := fun b i j =>
        E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
          (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
      (∀ i : ℕ, i ∈ Finset.Icc 1 k → moment β (i - 1) (k - i) < ⊤) ∧
      DifferentiableWithinAt ℝ (fun b : ℝ => z b.toNNReal k) (Set.Ici 0) (β : ℝ) ∧
      timeDeriv L (fun b : ℝ => z b.toNNReal k) β +
          (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L β) * z β k =
        (∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (moment β (i - 1) (k - i)).toReal) / 2)
    (h_stopped_pair_volume_moment_bounds : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let z := fun (b : ℝ≥0) k =>
              (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
            let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
              rootBracket L b (fun ω A =>
                ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
                ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
            let moment := fun b i j =>
              E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
                (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
            let G := flowG L βs
            ∀ i : ℕ, 1 ≤ i → i < n →
              moment βt i 0 ≤ ENNReal.ofReal ((1 + C * (1 + h) * Real.sqrt (d / G ^ 3)) * z βt (i + 1) + C * d) ∧
              ∀ j : ℕ, 1 ≤ j → j < n →
                moment βt i j ≤ ENNReal.ofReal (C / G * z βt (i + 1) * z βt (j + 1) + C * d))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (n : ℕ) (Cp : ℝ) (hCp : 0 < Cp)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let moment := fun b i j =>
          E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
            (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
        let G := flowG L βs
        (∀ k : ℕ, 3 ≤ k → k ≤ n →
          moment βt (k - 1) 0 < ⊤ ∧ moment βt 0 (k - 1) < ⊤ ∧
          ((k : ℝ) + 1) * ((moment βt 0 (k - 1)).toReal + (moment βt (k - 1) 0).toReal) / 2 =
            ((k : ℝ) + 1) * (moment βt (k - 1) 0).toReal ∧
          ((k : ℝ) - 2) / 2 ≤ 2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L βt -
            ((k : ℝ) + 1) * (1 + Cp * (1 + h) * Real.sqrt (d / G ^ 3))) ∧
        ∀ k : ℕ, 2 ≤ k → k ≤ n →
          z βt k ≤ C k / G ^ (k - 2) := by
  classical
  let W := 10 * ((n : ℝ) + 1)
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨Q, hQ, Lp, hp⟩ := h_stopped_pair_volume_moment_bounds n δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, Cw, _, _, _, Lw, hw⟩ :=
    h_stopped_scale_window W 1 hW.le zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨η, hη, hsmall⟩ := small_errors (Cw := Cw) hW.le hc (lt_max_of_lt_right hCp : 0 < max Q Cp)
  obtain ⟨Le, hLe⟩ := eventually_entry_large (Ct / η)
  obtain ⟨D, hD, hind⟩ := all_ranks Q hQ K' n
  refine ⟨fun k => D * 4 ^ (k-2), fun k => by positivity, max (max 1 Lp) (max Lw Le), ?_⟩
  intro L hL T H
  have h1 : 1 ≤ L := by omega
  have heL : Le ≤ L := by omega
  have win := hw L (by omega) T H
  have pair := hp L (by omega) T H
  have ev : Evolution L :=
    ⟨fun b hb k hk => (h_normalized_volume_moment_evolution L h1 b hb k hk).1,
      fun b hb k hk => (h_normalized_volume_moment_evolution L h1 b hb k hk).2.1,
      fun b hb k hk => (h_normalized_volume_moment_evolution L h1 b hb k hk).2.2⟩
  let post := fun b : ℝ≥0 => Auxiliary71.Sub L b ∧ entryS0 L ≤ flowTime L b ∧ flowTime L b ≤ T
  have earlier (b : ℝ≥0) (hb : post b) : ∃ s : ℝ≥0, s ≤ b ∧ entryS0 L / 2 ≤ flowTime L s ∧
      flowTime L s = flowTime L b - delay L W b :=
    (win.2.1 b hb.1 hb.2.1 hb.2.2).2.2.2.2
  -- The lookback in the conclusion is specified only by its flow time.
  have localWindow (b : ℝ≥0) (hb : post b) (s : ℝ≥0)
      (hs : flowTime L s = flowTime L b - delay L W b) : Window L W Q Cp b s := by
    obtain ⟨a, _, ha, he⟩ := earlier b hb
    have hs₀ : 0 < entryS0 L/2 := (div_pos hCt hη).trans_le (hLe L heL)
    have hhalf : entryS0 L / 2 ≤ flowTime L b := by linarith [hb.2.1]
    obtain ⟨hhalfβ, _, htime, hgl, hV, _⟩ := win.2.2 b hb.1 hhalf hb.2.2
    have hd := flowLambda_pos h1 (show 0 < (b : ℝ) by linarith)
      (show ENNReal.ofReal (b : ℝ) < criticalIntensity L by rw [ENNReal.ofReal_coe_nnreal]; exact hb.1)
    have hG : 0 < flowG L b := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hgl
    have hρε : Ct / η ≤ flowTime L b := (hLe L heL).trans hhalf
    have hdη : flowLambda L b ≤ η := by
      have ht : 0 < flowTime L b := hs₀.trans_le hhalf
      apply (mul_le_mul_iff_right₀ ht).mp
      linarith only [(le_div_iff₀ hd).mp htime, (div_le_iff₀ hη).mp hρε]
    obtain ⟨hdsmall, hwsmall, herr⟩ := hsmall _ ⟨hd, hdη⟩
    have hl : 0 < Real.log (1 / flowLambda L b) := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
    have hdelay : 0 < delay L W b := mul_pos hW hl
    have hspos : 0 < flowTime L s := by linarith
    have hsfin : susceptibility L s ≠ ⊤ := by
      intro htop
      rw [flowTime_coe, htop] at hspos
      simp at hspos
    have hsb : s ≤ b := by
      by_contra! h
      have ht := time_mono h.le hsfin
      linarith
    have hwin := win.2.1 b hb.1 hb.2.1 hb.2.2
    have hlen : flowTime L b - flowTime L s ≤ W * Real.log (1/flowLambda L b) := by
      change _ ≤ delay L W b
      linarith
    have hratio := (hwin.2.2.2.1 s hsb hlen).2.1.trans hwsmall
    have hlo : flowG L b / 2 ≤ flowG L s := by
      have hh : 1/2 ≤ flowG L s / flowG L b := by linarith [(abs_le.mp hratio).1]
      linarith only [(le_div_iff₀ hG).mp hh]
    have hhi : flowG L s ≤ 2 * flowG L b := by
      have hh : flowG L s / flowG L b ≤ 2 := by linarith [(abs_le.mp hratio).2]
      exact (div_le_iff₀ hG).mp hh
    have herr' := herr (flowG L s) (show c/2*flowLambda L b^(0.287 : ℝ) ≤ _ by linarith)
    have herr'' : max Q Cp * errorFactor L W b s ≤ 1/16 := by
      simpa only [errorFactor, delay, ← mul_assoc] using herr'
    have hnon : 0 ≤ errorFactor L W b s := by unfold errorFactor; positivity
    refine ⟨hG, flowG_le_two hb.1 hhalfβ hV, hlo, hhi, hd, by linarith, ?_, hnon,
      (mul_le_mul_of_nonneg_right (le_max_left ..) hnon).trans herr'',
      (mul_le_mul_of_nonneg_right (le_max_right ..) hnon).trans herr''⟩
    linarith [hwin.2.1, abs_nonneg (gRate L b), abs_nonneg (uRate L b), neg_le_abs (vRate L b)]
  intro t ht hentry hstop d h s b hb Site' z' E' m' G'
  have hpost : post t := ⟨ht, hentry, hstop⟩
  have wt := localWindow t hpost b hb
  constructor
  · intro k hk _
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hf := ev.finite t ht k (by omega) k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have heq := moment_swap ht 0 (k-1)
    change moment L t (k-1) 0 < ⊤ ∧ moment L t 0 (k-1) < ⊤ ∧ _
    rw [heq]
    have hfin : moment L t (k-1) 0 < ⊤ := by simpa only [Nat.sub_self] using hf
    refine ⟨hfin, hfin, ?_, ?_⟩
    · change ((k : ℝ)+1) * ((moment L t 0 (k-1)).toReal + (moment L t (k-1) 0).toReal)/2 = _
      rw [heq]
      change _ = ((k : ℝ)+1) * (moment L t (k-1) 0).toReal
      ring
    · simpa only [errorFactor, delay, ← mul_assoc] using damping hk' wt.vbound wt.err_target
  · -- Compare every earlier post-entry point to the same terminal scale.
    obtain ⟨a, hat, ha⟩ := entry_exists ev ht hentry
    let g := flowG L t / 2
    have hg : 0 < g := half_pos wt.pos
    have subx (x : ℝ≥0) (hx : x ≤ t) : Auxiliary71.Sub L x := (ENNReal.coe_le_coe.mpr hx).trans_lt ht
    have postx (x : ℝ≥0) (hx : x ∈ Icc a t) : post x := by
      refine ⟨subx x hx.2, ?_, (time_mono hx.2 (susceptibility_lt_top ht).ne).trans hstop⟩
      rw [← ha]
      exact time_mono hx.1 (susceptibility_lt_top (subx x hx.2)).ne
    have ctx : Interval L n a t g Q K' := by
      refine ⟨ht, ev, hg, by dsimp [g]; linarith [wt.le_two], ?_, ?_, ?_, ?_⟩
      · intro k hk
        exact (H.2 a (subx a hat) (by rw [ha]; exact half_le_self (sq_nonneg (entryR L))) ha.le).2.2.2.2.2.2.2 k hk
      · intro x hx
        obtain ⟨y, _, _, hy⟩ := earlier x (postx x hx)
        exact (localWindow x (postx x hx) y hy).pos
      · intro x hx k hk hkn
        have hpx := postx x hx
        obtain ⟨y, _, _, hy⟩ := earlier x hpx
        have wx := localWindow x hpx y hy
        have hpair := (pair x hpx.1 hpx.2.1 hpx.2.2 y hy (k-1) (by omega) (by omega)).1
        let e := Q * errorFactor L W x y
        have he₀ : 0 ≤ e := mul_nonneg hQ.le wx.err_nonneg
        have hz := z_nonneg L x k
        have hnn : 0 ≤ (1+e)*z L x k + Q*flowLambda L x := by have := wx.dpos; positivity
        have hpair' : moment L x (k-1) 0 ≤ ENNReal.ofReal ((1+e)*z L x k + Q*flowLambda L x) := by
          simpa only [e, errorFactor, delay, W, ← mul_assoc, Nat.sub_add_cancel (show 1 ≤ k by omega),
            Auxiliary71.moment, Auxiliary71.weight, Auxiliary71.z] using hpair
        refine ⟨e, (ENNReal.toReal_le_of_le_ofReal hnn hpair').trans ?_, damping (by exact_mod_cast hk)
          wx.vbound wx.err_pair⟩
        linarith only [mul_le_mul_of_nonneg_left wx.dsmall hQ.le]
      · intro x hx i j hi hin hj hjn
        have hpx := postx x hx
        obtain ⟨y, _, _, hy⟩ := earlier x hpx
        have wx := localWindow x hpx y hy
        have hpair := (pair x hpx.1 hpx.2.1 hpx.2.2 y hy i hi hin).2 j hj hjn
        have hmono := ((win.2.1 t ht hentry hstop).2.2.1 x hx.2 hpx.2.1).1
        have hgy : g ≤ flowG L y := (div_le_div_of_nonneg_right hmono (by norm_num : (0:ℝ) ≤ 2)).trans wx.lower
        have hypos := hg.trans_le hgy
        have hz₁ := z_nonneg L x (i+1)
        have hz₂ := z_nonneg L x (j+1)
        have hdpos := wx.dpos
        have hpair' : moment L x i j ≤ ENNReal.ofReal (Q / flowG L y * z L x (i+1) * z L x (j+1) +
            Q * flowLambda L x) := hpair
        apply (ENNReal.toReal_le_of_le_ofReal (by positivity) hpair').trans
        apply add_le_add
        · gcongr
        · exact mul_le_of_le_one_right hQ.le wx.dsmall
    intro k hk hkn
    have hz := hind L n a t g ctx t ⟨hat, le_rfl⟩ k hk hkn hkn
    change z L t k ≤ D * 4^(k-2) / flowG L b^(k-2)
    refine hz.trans ((div_le_div_iff₀ (pow_pos hg _) (pow_pos (hg.trans_le wt.lower) _)).2 ?_)
    rw [mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply pow_le_pow_left₀ (hg.trans_le wt.lower).le
    dsimp [g]
    linarith only [wt.upper]

end Z6
