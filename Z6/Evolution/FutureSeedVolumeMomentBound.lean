module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.FutureSeedVolumeMomentBoundAux

/-! # Future seed volume moments -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

private theorem window_error_le {d H : ℝ} (hd : 0 < d) (hH : 0 ≤ H) :
    H*d*Real.log (1/d) ≤ H := by
  rw [mul_assoc]
  apply mul_le_of_le_one_right hH
  calc
    _ ≤ d*(1/d - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hd.le
    _ = 1 - d := by field_simp
    _ ≤ 1 := by linarith

private theorem time_mono_finite {L : ℕ} {b c : ℝ≥0} (hbc : b ≤ c)
    (hc : susceptibility L c ≠ ⊤) :
    flowTime L b ≤ flowTime L c := by
  rw [flowTime_coe, flowTime_coe]
  have hm := susceptibility_mono L hbc
  have hb : susceptibility L b ≠ ⊤ := (hm.trans_lt (lt_top_iff_ne_top.mpr hc)).ne
  have hpos := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L b))) hb
  exact Real.log_le_log hpos (ENNReal.toReal_mono hc hm)

private theorem lookback_ratio {L : ℕ} {b c : ℝ≥0} (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) :
    chiReal L b / chiReal L c = Real.exp (-(flowTime L c - flowTime L b)) := by
  have hb := (ENNReal.coe_le_coe.mpr hbc).trans_lt hc
  rw [neg_sub, Real.exp_sub, exp_flowTime (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (b : ℝ) < _),
    exp_flowTime (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (c : ℝ) < _)]

set_option linter.unusedVariables false in
theorem future_seed_volume_moment_bound_of_inputs
    (h_future_volume_exterior_formula : ∀ (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty),
    let Site := Fin 6 → ℤ
    let seedLaw := fun (b c : ℝ≥0) =>
      (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let Δ := (βt : ℝ) - βs
    let θ := chiReal L βs / chiReal L βt
    let hit := fun C : Set Site => ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal)))
    let total := ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * hit C
      ∂percolationMeasure L βt
    total < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤ ∧
    (seedSpatialMoment L βs βt 0 A).toReal = θ + θ / A.card * total.toReal ∧
    ∀ w : Site → ℂ,
      (∫⁻ q, ∑' z : later A q, ‖w z‖ₑ ∂seedLaw βs βt) < ⊤ →
      (∀ᵐ q ∂seedLaw βs βt, Summable (fun z : later A q => w z)) ∧
      (∀ᵐ ω ∂percolationMeasure L βt,
        (∀ C : clustersOff A ω, Summable (fun z : (C : Set Site) => w z)) ∧
          Summable (fun C : clustersOff A ω => (hit C).toReal • (∑' z : (C : Set Site), w z))) ∧
      Integrable (fun q => ∑' z : later A q, w z) (seedLaw βs βt) ∧
      Integrable (fun ω => ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z))
        (percolationMeasure L βt) ∧
      (θ / A.card) • (∫ q, ∑' z : later A q, w z ∂seedLaw βs βt) =
        (θ / A.card) • ((∑ a ∈ A, w a) + ∫ ω,
          ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z) ∂percolationMeasure L βt))
    (h_future_volume_sprinkling : ∀ (κ : ℝ) (hκ : κ < 1),
    ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
        let Site := Fin 6 → ℤ
        let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
        let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
        (∀ A : Finset Site, A.Nonempty → ∀ v : Site,
          let term := fun w : Site =>
            (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
          Summable term ∧
          futureJoinProb L βs βt A v ≤
            (if v ∈ A then 1 else 0) + ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w)) ∧
        (∀ A : Finset Site, A.Nonempty →
          seedSpatialMoment L βs βt 0 A < ⊤ ∧
          D βs βt A ≤ chiReal L βs / chiReal L βt +
            chiReal L βs * ((βt : ℝ) - βs)) ∧
        chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs ∧
        Dinf ≤ ENNReal.ofReal (C / flowG L βs))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_stopped_tree_normalized_volume_bound : ∀ (k : ℕ) (hk : 1 ≤ k)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βt → flowTime L βt ≤ T →
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        z βt k ≤ C / flowG L βt ^ (2 * (k - 1)))
    (n i : ℕ) (hi : i < n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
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
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        ∀ A : Finset Site, A.Nonempty →
          let G := flowG L βs
          let Z := normalizedVolume L βs (A : Set Site)
          U βs βt i A ≤ ENNReal.ofReal (C / G * z βt (i + 1) +
            C * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) * (1 + Z ^ i)) := by
  classical
  clear hi h_future_volume_exterior_formula
  let W := 10 * ((n : ℝ) + 1)
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨c₁, hc₁, Ct, hCt, Cw, hCw, Ca, _, Lw, hw⟩ :=
    h_stopped_scale_window W 1 hW.le zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cs, hCs, hs⟩ := h_future_volume_sprinkling (1/2) (by norm_num)
  have trees (j : ℕ) := h_stopped_tree_normalized_volume_bound (j+1) (by omega)
    δ M c₀ K K' hc₀ hc₀1
  choose H hH Lk hk using trees
  let Hsum := ∑ j ∈ Finset.range (i+1), H j
  have hHsum : 0 ≤ Hsum := Finset.sum_nonneg fun j _ => (hH j).le
  let B := 1 + Cs + Cw + Hsum
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hCs, hCw, hHsum]
  have hBs : Cs ≤ B := by dsimp [B]; linarith only [hCs, hCw, hHsum]
  have hBw : 1+Cw ≤ B := by dsimp [B]; linarith only [hCs, hCw, hHsum]
  have hBH (j) (hj : j < i+1) : H j ≤ B := by
    have hh : H j ≤ Hsum := Finset.single_le_sum (fun j _ => (hH j).le) (Finset.mem_range.mpr hj)
    dsimp [B]; linarith only [hh, hCs, hCw]
  obtain ⟨C, hC, hseed⟩ := Auxiliary65.seed_estimate i hB
  obtain ⟨Ls, hLs⟩ := Filter.eventually_atTop.mp (tendsto_log_rangeCount.eventually_ge_atTop (100*Ct+1))
  let Lt := ∑ j ∈ Finset.range (i+1), Lk j
  refine ⟨C, hC, 1 + Lw + Ls + Lt, ?_⟩
  intro L hL T hist t ht ht₀ htT d h s b hbs
  have hL1 : 1 ≤ L := by omega
  have hs₀ : 100*Ct < entryS0 L := by
    have hl := hLs L (by omega)
    rw [entryS0_eq]
    nlinarith only [hl, hCt, sq_nonneg (Real.log (rangeCount L))]
  have hs₀pos : 0 < entryS0 L := by linarith only [hs₀, hCt]
  have hhalf : entryS0 L / 2 ≤ flowTime L t := by linarith only [hs₀pos, ht₀]
  have win := hw L (by omega) T hist
  have pre := win.2.2 t ht hhalf htT
  have htr : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have htpos : 0 < (t : ℝ) := by linarith only [pre.1]
  have hd : 0 < d := flowLambda_pos hL1 htpos htr
  have hdt : flowTime L t * d ≤ Ct := (le_div_iff₀ hd).mp pre.2.2.1
  have hsmall : d < 1/100 := by
    by_contra! hh
    nlinarith only [mul_lt_mul_of_pos_right (hs₀.trans_le ht₀) hd, hdt, mul_le_mul_of_nonneg_left hh hCt.le]
  have hd1 : d < 1 := by linarith only [hsmall]
  have hlog : 0 < Real.log (1/d) := Real.log_pos ((one_lt_div hd).2 hd1)
  have hlen : 0 < h := mul_pos hW hlog
  have hbtime : flowTime L b = flowTime L t - h := hbs
  have hshort : flowTime L t - flowTime L b = h := by linarith only [hbtime]
  have w := win.2.1 t ht ht₀ htT
  obtain ⟨earlier, _, hehalf, heTime⟩ := w.2.2.2.2
  have hbhalf : entryS0 L / 2 ≤ flowTime L b := by
    change flowTime L earlier = flowTime L t - h at heTime
    rwa [hbtime, ← heTime]
  have hbT : flowTime L b ≤ T := by linarith only [hbtime, htT, hlen]
  have hbfin : susceptibility L b ≠ ⊤ := by
    intro htop
    have he : flowTime L b = 0 := by rw [flowTime_coe, htop]; simp
    linarith only [he, hbhalf, hs₀pos]
  have hbt : b ≤ t := by
    by_contra! hh
    have := time_mono_finite hh.le hbfin
    linarith only [this, hbtime, hlen]
  have hb := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have hbr : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have pb := win.2.2 b hb hbhalf hbT
  have hDb := flowLambda_pos hL1 (by linarith only [pb.1]) hbr
  have hGb : 0 < flowG L b :=
    (mul_pos hc₁ (Real.rpow_pos_of_pos hDb _)).trans_le pb.2.2.2.1
  have hGt : 0 < flowG L t :=
    (mul_pos hc₁ (Real.rpow_pos_of_pos hd _)).trans_le pre.2.2.2.1
  have rate (u : ℝ≥0) (hbu : b ≤ u) (hut : u ≤ t) : |gRate L u| ≤ 1/2 := by
    have hu := (ENNReal.coe_le_coe.mpr hut).trans_lt ht
    have hur : ENNReal.ofReal (u : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
    have htu := time_mono_finite hbu (susceptibility_lt_top hu).ne
    have hut' := time_mono_finite hut (susceptibility_lt_top ht).ne
    have hdu := flowLambda_pos hL1 (lt_of_lt_of_le (by linarith only [pb.1] : 0 < (b : ℝ)) (by exact_mod_cast hbu)) hur
    have hh : flowTime L t - flowTime L u ≤ W * Real.log (1/d) := by
      change _ ≤ h
      linarith only [htu, hshort]
    have hdu2 := (w.2.2.2.1 u hut hh).1
    change flowLambda L u ≤ 2*d at hdu2
    have hg := (hist.1.2.2.2 (u : ℝ) u.coe_nonneg hur (hbhalf.trans htu) (hut'.trans htT)).1
    have hδ := hist.1.2.1
    obtain ⟨hlo, hhi⟩ := abs_le.mp hg
    have hm := (le_div_iff₀ hdu).mp (by linarith only [hlo, hδ] : -4 ≤ gRate L u / flowLambda L u)
    have hp := (div_le_iff₀ hdu).mp (by linarith only [hhi, hδ] : gRate L u / flowLambda L u ≤ 4)
    exact abs_le.mpr ⟨by linarith only [hm, hdu2, hsmall], by linarith only [hp, hdu2, hsmall]⟩
  have sp := (hs L hL1 b t hbt ht rate).2.2.1
  have sp₀ := (hs L hL1 b b le_rfl hb (fun u hu hub => rate u hu (hub.trans hbt))).2.2.1
  have hGbB : flowG L b ≤ B := by
    simp only [div_self (chiReal_pos hbr).ne', sub_self, mul_zero, add_zero] at sp₀
    exact ((one_le_div hGb).mp sp₀).trans hBs
  have hΔ : chiReal L b * ((t : ℝ)-b) ≤ B/flowG L b :=
    (le_add_of_nonneg_left (div_nonneg (chiReal_pos hbr).le (chiReal_pos htr).le)).trans
      (sp.trans (div_le_div_of_nonneg_right hBs hGb.le))
  let θ := chiReal L b / chiReal L t
  have hθ : θ = Real.exp (-h) := (lookback_ratio hbt ht).trans (by rw [hshort])
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact Real.exp_le_one_iff.mpr (by linarith only [hlen])
  have hθd : θ = d ^ (10*(n+1)) := hθ.trans (Auxiliary65.exp_lookback hd n)
  have heps := window_error_le hd hCw.le
  have comp := w.2.2.2.1 b hbt (le_of_eq hshort)
  have hgcomp := (abs_le.mp comp.2.1).2
  change flowG L b / flowG L t - 1 ≤ Cw*d*Real.log (1/d) at hgcomp
  have hGG : flowG L b / flowG L t ≤ B := by linarith only [hBw, hgcomp, heps]
  have hzcomp := (abs_le.mp comp.2.2.2).2
  change zetaReal L b / (zetaReal L t * Real.exp (-2*(flowTime L t-flowTime L b))) - 1 ≤
    Cw*d*Real.log (1/d) at hzcomp
  rw [hshort, show -2*h = -h + -h by ring, Real.exp_add, ← hθ, ← sq] at hzcomp
  have hζt : 0 < zetaReal L t := zero_lt_one.trans_le (one_le_zetaReal htr)
  have hθpos : 0 < θ := hθ ▸ Real.exp_pos _
  have hzratio : zetaReal L b ≤ B*θ^2*zetaReal L t := by
    have hh := (div_le_iff₀ (mul_pos hζt (sq_pos_of_pos hθpos))).mp
      (by linarith only [hzcomp, heps, hBw] : zetaReal L b / (zetaReal L t * θ^2) ≤ B)
    linarith only [hh]
  have hinv : (flowG L t)⁻¹ ≤ B/flowG L b := by
    rw [le_div_iff₀ hGb, inv_mul_eq_div]
    exact hGG
  have hzk (k : ℕ) (h1 : 1 ≤ k) (hki : k ≤ i+1) :
      (volumeMoment L t k).toReal / (chiReal L t * zetaReal L t ^ (k-1)) ≤
        B * (B/flowG L b)^(2*(k-1)) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj : j < i+1 := by omega
    have hLj : Lk j ≤ Lt := Finset.single_le_sum (f := Lk) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    have tree := hk j L (by omega) T hist t ht hhalf htT
    refine tree.trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    gcongr
    exact hBH _ hj
  intro Site z seedLaw later U A hA
  have ans := hseed L hL1 b t hbt ht hGb hGbB hθ1 hΔ hzratio hzk A hA
  change _ ≤ ENNReal.ofReal (C / flowG L b * _ + C * θ / flowG L b ^ (2*(i+1)) * _) at ans
  rw [hθd, show 2*(i+1) = 2*i+2 by omega] at ans
  exact ans

end Z6

end
