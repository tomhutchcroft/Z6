module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Proofs.SeparatedTripleShortStretchErrorsAux3

/-!
# Parameters on the short stretch of the separated-triple transport

For `y ≤ χ_b ≤ χ_β`, the intensity `b` lies in the entry history `[s₀/2, T]`, and the
window, the provisional bounds, the pair moment (history form below `s₀`, interpolation form
above) and the normalized volume moments give uniform parameter bounds at `b`.
-/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary2366

theorem a_lower {j b : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (hb : 0 < b) (hb2 : b ≤ 2) :
    1 / 16 ≤ j / (Real.exp (b * j) - 1) := by
  have hx : 0 < b * j := mul_pos hb hj
  have hepos : 0 < Real.exp (b * j) := Real.exp_pos _
  have hden : 0 < Real.exp (b * j) - 1 := by linarith [Real.add_one_le_exp (b * j)]
  have h1 : Real.exp (b * j) - 1 ≤ b * j * Real.exp (b * j) := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (b * j)) hepos.le
    have he : Real.exp (b * j) * Real.exp (-(b * j)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [he] at h
    linarith
  have h2 : Real.exp (b * j) ≤ 8 := by
    have h3 : Real.exp (b * j) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by nlinarith)
    have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h5 := Real.exp_one_lt_d9
    have h6 : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_pos 1]
    linarith
  have h7 : b * j * Real.exp (b * j) ≤ 2 * j * 8 := by
    have : b * j ≤ 2 * j := by nlinarith
    exact mul_le_mul this h2 hepos.le (by positivity)
  rw [le_div_iff₀ hden]
  linarith

theorem range_big {ℓ : ℝ} (hℓ : 10 ≤ ℓ) : 1 + (1 + ℓ) ^ 2 ≤ Real.exp ℓ := by
  have h := Real.pow_div_factorial_le_exp ℓ (by linarith) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have hl2 : 100 ≤ ℓ ^ 2 := by nlinarith
  have h4 : ℓ ^ 4 = ℓ ^ 2 * ℓ ^ 2 := by ring
  have h2 : 100 * ℓ ^ 2 ≤ ℓ ^ 4 := by
    rw [h4]; exact mul_le_mul_of_nonneg_right hl2 (sq_nonneg ℓ)
  nlinarith [sq_nonneg ℓ]

theorem ennreal_rpow_le_self {x : ℝ≥0∞} (hx : 1 ≤ x) {q : ℝ} (hq : q ≤ 1) : x ^ q ≤ x := by
  simpa using ENNReal.rpow_le_rpow_of_exponent_le hx hq

set_option linter.unusedVariables false in
/-- The parameters on the short stretch `y ≤ χ_b`, `b ≤ β`. -/
theorem params
    (h_pair_contact_interpolation_bounds : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ (C₁ C₂ : ℕ → ℝ → ℝ) (C₃ : ℕ → ℕ → ℝ),
      ∀ (j r N : ℕ), 1 ≤ j → ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let d := flowLambda L β
          pair (fun A C => Y A C ^ j) ≤ ENNReal.ofReal (C₁ j ε * d ^ (1 - ε)) ∧
            pair (fun A C => Y A C * Z A ^ r) ≤ ENNReal.ofReal (C₂ r ε * d ^ (1 - ε)) ∧
            ∀ a : ℝ, 0 < a →
              pair (fun A C => if ENNReal.ofReal (d ^ (-a)) < max (Z A) (Z C) then
                Y A C ^ j else 0) ≤ ENNReal.ofReal (C₃ j N * d ^ (a * N)))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_pair_normalized_contact_moment_on_history : ∀ (j : ℕ) (hj : 1 ≤ j)
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀),
    ∃ K₁ > (0 : ℝ), ∃ C₁ : ℝ, ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b jₕ : ℝ), a ≤ b → 0 < jₕ → jₕ < j₀ →
      1 + b ≤ jₕ ^ (-K₀) →
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2) →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / jₕ) ≤ flowTime L β →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        pair (fun A C => Y A C ^ j) ≤
          ENNReal.ofReal (C₁ * flowB L β ^ j) *
            (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ Mb ≥ (1 : ℝ), ∃ cG > (0 : ℝ), ∃ Kp ≥ (0 : ℝ), ∃ Kz ≥ (0 : ℝ), ∃ Ca > (0 : ℝ),
    ∀ d₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T →
      1 ≤ L ∧ 0 < flowLambda L β ∧ flowLambda L β ≤ d₀ ∧ flowLambda L β ≤ 1 / 2 ∧
      0 < chiReal L β ∧ 0 < zetaReal L β ∧
      ∀ b : ℝ≥0, b ≤ β → chiReal L β * flowLambda L β ^ (2 * (11 / 5000 : ℝ)) ≤ chiReal L b →
        (b : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L / 2 ≤ flowTime L b ∧
        flowTime L b ≤ T ∧ 1 / 2 ≤ (b : ℝ) ∧
        cG * flowLambda L β ^ (287 / 1000 : ℝ) ≤ flowG L b ∧ 0 < flowG L b ∧
        0 < chiReal L b ∧ 0 < zetaReal L b ∧
        (b : ℝ) ≤ flowB L b ∧ flowB L b ≤ Mb ∧
        Real.sqrt (zetaReal L b) = flowB L b * flowG L b * chiReal L b ∧
        1 / 16 ≤ entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1) ∧
        (flowG L b * chiReal L b / (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)))⁻¹ ≤
          Ca * flowLambda L b ^ (21 : ℝ) ∧
        0 ≤ flowLambda L b ∧ flowLambda L b ≤ 2 * flowLambda L β ∧
        zetaReal L β / chiReal L β ^ 2 ≤ zetaReal L b / chiReal L b ^ 2 ∧
        rootBracket L b (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C *
                  (mergeRate L A C / ENNReal.ofReal (flowG L b * chiReal L b)) ^ 4) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal Kp ∧
        volumeBiased L b (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ 3) ≤ ENNReal.ofReal Kz ∧
        volumeBiased L b (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ 5) ≤ ENNReal.ofReal Kz := by
  set κ : ℝ := 11 / 5000 with hκ
  obtain ⟨cw, hcw, Ct, hCt, Cw, _hCw, Ca, hCa, Lw, hW⟩ :=
    stopped_scale_window (4 * κ) 21 (by norm_num [hκ]) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨C₁f, _C₂f, _C₃f, h3'⟩ := h_pair_contact_interpolation_bounds δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L3, h3L⟩ := h3' 4 0 0 (by norm_num) (1 / 2) (by norm_num)
  obtain ⟨Cz, _hCz, L4, h4L⟩ := h_stopped_normalized_volume_moments 6 δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨K₁, hK₁, Cp, j₀, hj₀, h5L⟩ :=
    h_pair_normalized_contact_moment_on_history 4 (by norm_num) 1 le_rfl
  clear h_pair_normalized_contact_moment_on_history h_stopped_normalized_volume_moments
    h_pair_contact_interpolation_bounds h3'
  set Mb : ℝ := max M 1 with hMb
  set Kz : ℝ := |K' 4| + |K' 6| + |Cz| with hKz
  set Kp : ℝ := |C₁f 4 (1 / 2)| + |Cp| * Mb ^ 4 * 2 * (1 + |K' 9|) with hKp
  refine ⟨Mb, le_max_right _ _, cw, hcw, Kp, by positivity, Kz, by positivity, Ca, hCa, ?_⟩
  intro d₀ hd₀
  set d₁ : ℝ := min d₀ (1 / 2) with hd₁
  have hd₁pos : 0 < d₁ := lt_min hd₀ (by norm_num)
  set Λ : ℝ := max (max (4 * K₁) (Ct / d₁)) (max (Real.log (1 / j₀) + 1) 10) with hΛ
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (tendsto_log_rangeCount.eventually_ge_atTop Λ)
  refine ⟨max (max Lw L3) (max L4 (max L₁ 1)), ?_⟩
  intro L hL T hist β hβ ht₀ htT
  have hLw : Lw ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL3 : L3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL4 : L4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1' : L₁ ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hL
  have hℓ := hL₁ L hL1'
  set ℓ := Real.log (rangeCount L) with hℓdef
  have hΛ10 : 10 ≤ Λ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hℓ10 : 10 ≤ ℓ := hΛ10.trans hℓ
  have hs0 : entryS0 L = (1 + ℓ) ^ 2 := entryS0_eq L
  obtain ⟨hw1, hw2, hw3⟩ := hW L hLw T hist
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  obtain ⟨hβhalf, -, htCt, hGβ, -, -, -⟩ := hw3 β hβ (by nlinarith [hs0]) htT
  have hβpos : 0 < (β : ℝ) := by linarith
  have hdpos : 0 < flowLambda L β := flowLambda_pos hL1 hβpos hβ'
  set d := flowLambda L β with hd
  have ht0 : ℓ ≤ flowTime L β := by nlinarith [hs0]
  have hdle : d ≤ d₁ := by
    have hΛd : Ct / d₁ ≤ ℓ := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hℓ
    have htpos : 0 < flowTime L β := by linarith
    have h1 : d * flowTime L β ≤ Ct := by
      have := (le_div_iff₀ hdpos).mp htCt
      linarith
    have h2 : Ct / d₁ ≤ flowTime L β := hΛd.trans ht0
    rw [div_le_iff₀ hd₁pos] at h2
    nlinarith
  have hd0 : d ≤ d₀ := hdle.trans (min_le_left _ _)
  have hdhalf : d ≤ 1 / 2 := hdle.trans (min_le_right _ _)
  have hχβ : 0 < chiReal L β := chiReal_pos hβ'
  have hζβ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  refine ⟨hL1, hdpos, hd0, hdhalf, hχβ, hζβ, ?_⟩
  intro b hbβ hy
  have hbβ' : (b : ℝ≥0∞) ≤ β := by exact_mod_cast hbβ
  have hb : (b : ℝ≥0∞) < criticalIntensity L := hbβ'.trans_lt hβ
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχb : 0 < chiReal L b := chiReal_pos hb'
  have hζb : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hb')
  -- times
  have hH : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hdpos]; linarith)
  have hlogd : Real.log d = - Real.log (1 / d) := by
    rw [one_div, Real.log_inv]; ring
  have hty : flowTime L β - 2 * κ * Real.log (1 / d) ≤ flowTime L b := by
    have h1 := Real.log_le_log (by positivity) hy
    rw [Real.log_mul hχβ.ne' (Real.rpow_pos_of_pos hdpos _).ne', Real.log_rpow hdpos, hlogd] at h1
    simp only [flowTime]
    linarith
  obtain ⟨-, -, -, -, ⟨βs, -, hβs, hβst⟩⟩ := hw2 β hβ ht₀ htT
  have hκ0 : 0 ≤ κ := by rw [hκ]; norm_num
  have h34 : 3 * entryS0 L / 4 ≤ flowTime L b := by
    have : 0 ≤ 2 * κ * Real.log (1 / d) := by positivity
    linarith
  have hs0pos : 0 ≤ entryS0 L := by rw [hs0]; positivity
  have hbhalf : entryS0 L / 2 ≤ flowTime L b := by linarith
  have hbT : flowTime L b ≤ T :=
    (flowTime_mono' (by exact_mod_cast hbβ) hβ').trans htT
  obtain ⟨hb12, hb2, -, -, hbGV, -, hnb⟩ := hw3 b hb hbhalf hbT
  have hbpos : 0 < (b : ℝ) := by linarith
  obtain ⟨hlb, -, -, -⟩ := (hw2 β hβ ht₀ htT).2.2.2.1 b hbβ (by
    have : 0 ≤ 2 * κ * Real.log (1 / d) := by positivity
    linarith)
  have hlb0 : 0 < flowLambda L b := flowLambda_pos hL1 hbpos hb'
  obtain ⟨hGbpos, hGβb, hVβb⟩ := entry_antitone hL1 hist.1 hbβ hbpos hβ hbhalf htT
  have hcGb : cw * d ^ (287 / 1000 : ℝ) ≤ flowG L b := by
    have : (0.287 : ℝ) = 287 / 1000 := by norm_num
    rw [this] at hGβ
    exact hGβ.trans hGβb
  -- B and ζ
  have hV : flowV L b = zetaReal L b / chiReal L b ^ 2 := rfl
  have hsqrtV : Real.sqrt (flowV L b) = Real.sqrt (zetaReal L b) / chiReal L b := by
    rw [hV, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hχb.le]
  have hBdef : flowB L b = Real.sqrt (flowV L b) / flowG L b := rfl
  have hBζ : Real.sqrt (zetaReal L b) = flowB L b * flowG L b * chiReal L b := by
    rw [hBdef, hsqrtV]
    field_simp
  have hbB : (b : ℝ) ≤ flowB L b := by
    rw [hBdef, le_div_iff₀ hGbpos]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact hbGV
  obtain ⟨-, -, hM2, hPB⟩ := hist.1
  have hPBb := hPB b b.coe_nonneg hb' hbhalf hbT
  have hBM : flowB L b ≤ Mb := hPBb.2.2.2.2.trans (le_max_left _ _)
  -- the switching rate
  have hrc : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL1
  have hjpos : 0 < entryJ L := by unfold entryJ; positivity
  have hj1 : entryJ L ≤ 1 := by unfold entryJ; exact inv_le_one_of_one_le₀ hrc
  have ha16 := a_lower hjpos hj1 hbpos hb2
  -- n⁻¹
  have hn : (flowG L b * chiReal L b / (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)))⁻¹ ≤
      Ca * flowLambda L b ^ (21 : ℝ) := by
    have h0 : 0 ≤ ((rangeCount L : ℝ) * flowG L b * chiReal L b)⁻¹ := by
      have := hGbpos.le
      positivity
    linarith [hnb]
  have hlb1 : flowLambda L b ≤ 1 := by linarith
  -- the volume moments
  have ha4 := abs_nonneg (K' 4)
  have ha6 := abs_nonneg (K' 6)
  have haz := abs_nonneg Cz
  have hK4 : |K' 4| ≤ Kz := by rw [hKz]; linarith
  have hK6 : |K' 6| ≤ Kz := by rw [hKz]; linarith
  have hKC : |Cz| ≤ Kz := by rw [hKz]; linarith
  have hz (k : ℕ) (hk : 1 ≤ k) (hk6 : k ≤ 6) (hK : |K' k| ≤ Kz) :
      volumeBiased L b (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (k - 1)) ≤ ENNReal.ofReal Kz := by
    rw [volumeBiased_Z_pow hb (k - 1), Nat.sub_add_cancel hk]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total (flowTime L b) (entryS0 L) with hearly | hlate
    · have := (hist.2 b hb hbhalf hearly).2.2.2.2.2.2.2 k hk
      exact this.trans ((le_abs_self _).trans hK)
    · have := (h4L L hL4 T hist b hb hlate hbT k hk hk6).2.1
      exact this.trans ((le_abs_self _).trans hKC)
  have hz3 := hz 4 (by norm_num) (by norm_num) hK4
  have hz5 := hz 6 (by norm_num) (by norm_num) hK6
  refine ⟨hb, hbhalf, hbT, hb12, hcGb, hGbpos, hχb, hζb, hbB, hBM, hBζ, ha16, hn, hlb0.le, hlb,
    by simpa [flowV] using hVβb, ?_, hz3, hz5⟩
  -- the pair moment
  rcases le_total (flowTime L b) (entryS0 L) with hearly | hlate
  · have hjlt : entryJ L < j₀ := by
      have hl : Real.log (1 / j₀) + 1 ≤ ℓ :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hℓ
      have hrcpos : (0 : ℝ) < rangeCount L := by linarith
      have hexp : Real.exp ℓ = rangeCount L := Real.exp_log hrcpos
      have h1 : 1 / j₀ < rangeCount L := by
        rw [← hexp, ← Real.exp_log (show 0 < 1 / j₀ by have := hj₀.1; positivity)]
        exact Real.exp_lt_exp.mpr (by linarith)
      unfold entryJ
      rw [inv_lt_comm₀ hrcpos hj₀.1]
      simpa using h1
    have hrange : 1 + entryS0 L ≤ entryJ L ^ (-(1 : ℝ)) := by
      have hrcpos : (0 : ℝ) < rangeCount L := by linarith
      rw [Real.rpow_neg_one, entryJ, inv_inv, hs0, ← Real.exp_log hrcpos]
      exact range_big hℓ10
    have hS : ∀ β' : ℝ≥0, ((β' : ℝ≥0∞) < criticalIntensity L ∧
        flowTime L β' ∈ Set.Icc (entryS0 L / 2) (entryS0 L)) → 1 / 2 ≤ (β' : ℝ) ∧ (β' : ℝ) ≤ 2 := by
      rintro β' ⟨h1, h2, h3⟩
      obtain ⟨-, -, -, h4, h5, -⟩ := hist.2 β' h1 h2 h3
      exact ⟨h4, by linarith⟩
    have hmargin : entryS0 L / 2 + K₁ * Real.log (1 / entryJ L) ≤ flowTime L b := by
      have hlj : Real.log (1 / entryJ L) = ℓ := by
        rw [entryJ, one_div, inv_inv]
      have hK4 : 4 * K₁ ≤ ℓ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hℓ
      rw [hlj]
      have e1 : 4 * K₁ * ℓ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_right hK4 (by linarith)
      have e2 : ℓ * ℓ ≤ (1 + ℓ) ^ 2 := by nlinarith only [hℓ10]
      have : K₁ * ℓ ≤ entryS0 L / 4 := by
        rw [hs0]; linarith
      linarith
    have h5 := h5L L hL1 (entryS0 L / 2) (entryS0 L) (entryJ L) (by linarith) hjpos hjlt hrange
      hS b ⟨hb, hbhalf, hearly⟩ hmargin
    refine h5.trans ?_
    have hBpow : ENNReal.ofReal (Cp * flowB L b ^ 4) ≤ ENNReal.ofReal (|Cp| * Mb ^ 4) := by
      apply ENNReal.ofReal_le_ofReal
      have hB0 : 0 ≤ flowB L b := by linarith
      have : flowB L b ^ 4 ≤ Mb ^ 4 := pow_le_pow_left₀ hB0 hBM 4
      calc Cp * flowB L b ^ 4 ≤ |Cp| * flowB L b ^ 4 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |Cp| * Mb ^ 4 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have heta : (1 + eta1 L b) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal 2 := by
      have he : eta1 L b ≤ ENNReal.ofReal 1 := by
        have h := hPBb.2.2.2.1
        rw [Real.toNNReal_coe] at h
        refine le_trans (le_trans le_self_add (le_trans le_self_add h)) ?_
        exact ENNReal.ofReal_le_ofReal hlb1
      refine (ennreal_rpow_le_self le_self_add (by norm_num)).trans ?_
      rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_one]
      exact add_le_add le_rfl (by simpa using he)
    have hz9 : (1 + volumeBiased L b (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (2 * 4 + 1 - 1))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (1 + |K' 9|) := by
      refine (ennreal_rpow_le_self le_self_add (by norm_num)).trans ?_
      rw [show 2 * 4 + 1 - 1 = 8 from rfl, volumeBiased_Z_pow hb,
        ENNReal.ofReal_add (by norm_num) (abs_nonneg _), ENNReal.ofReal_one]
      refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
      have := (hist.2 b hb hbhalf hearly).2.2.2.2.2.2.2 9 (by norm_num)
      have h9 : (volumeMoment L b (8 + 1)).toReal / (chiReal L b * zetaReal L b ^ 8) ≤ K' 9 := by
        simpa using this
      exact h9.trans (le_abs_self _)
    calc _ ≤ ENNReal.ofReal (|Cp| * Mb ^ 4) * ENNReal.ofReal 2 * ENNReal.ofReal (1 + |K' 9|) := by
          gcongr
      _ = ENNReal.ofReal (|Cp| * Mb ^ 4 * 2 * (1 + |K' 9|)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal Kp := by
          apply ENNReal.ofReal_le_ofReal
          rw [hKp]
          linarith [abs_nonneg (C₁f 4 (1 / 2))]
  · have h3 := (h3L L hL3 T hist b hb hlate hbT).1
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : flowLambda L b ^ (1 - 1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hlb0.le hlb1 (by norm_num)
    have hp0 : 0 ≤ flowLambda L b ^ (1 - 1 / 2 : ℝ) := by positivity
    calc C₁f 4 (1 / 2) * flowLambda L b ^ (1 - 1 / 2 : ℝ)
        ≤ |C₁f 4 (1 / 2)| * flowLambda L b ^ (1 - 1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hp0
      _ ≤ |C₁f 4 (1 / 2)| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ ≤ Kp := by
          rw [hKp, mul_one]
          have : 0 ≤ |Cp| * Mb ^ 4 * 2 * (1 + |K' 9|) := by positivity
          linarith

end Auxiliary2366

end Z6
