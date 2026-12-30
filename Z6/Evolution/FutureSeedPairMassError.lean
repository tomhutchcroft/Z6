module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.FutureSeedPairMassErrorAux

/-! # Comparison of the two future seed masses -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary60

private theorem time_mono {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have ha : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.coe_le_coe.mpr hab).trans_lt hb
  apply Real.log_le_log (chiReal_pos ha)
  simpa only [chiReal_coe] using ENNReal.toReal_mono (susceptibility_lt_top hb).ne
    (susceptibility_mono L hab)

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

private theorem deriv_from_slope {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (f : ℝ → ℝ)
    (h : timeDeriv L f x ≠ 0) :
    HasDerivAt f (timeDeriv L f x * (flowG L x * chiReal L x)) x := by
  rw [timeDeriv_eq _ hx.le hc, derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at h ⊢
  have hd : deriv f x ≠ 0 := fun hz => h (by simp [hz])
  have hw : flowG L x * chiReal L x ≠ 0 := fun hz => h (by simp [hz])
  rw [div_mul_cancel₀ _ hw]
  exact (differentiableAt_of_deriv_ne_zero hd).hasDerivAt

private theorem slopes_on_history {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T x : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L)
    (hs : entryS0 L / 2 ≤ flowTime L x) (ht : flowTime L x ≤ T) :
    0 < flowG L x ∧ 0 < flowLambda L x ∧
    (-4 * flowLambda L x ≤ gRate L x ∧ gRate L x ≤ 0) ∧
    eta1 L x.toNNReal ≤ ENNReal.ofReal (flowLambda L x) ∧
    HasDerivAt (flowTime L) (flowG L x * chiReal L x) x ∧
    HasDerivAt (fun z => Real.log (flowG L z)) (gRate L x * (flowG L x * chiReal L x)) x ∧
    HasDerivAt (flowLambda L) (timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x)) x ∧
    timeDeriv L (flowLambda L) x < 0 := by
  obtain ⟨_, hδ, _, hp⟩ := H.1
  obtain ⟨hg, _, hr, heta, _⟩ := hp x hx.le hc hs ht
  have hl := flowLambda_pos hL hx hc
  obtain ⟨hg₁, hg₂⟩ := abs_le.mp hg
  have h1 : -4 * flowLambda L x ≤ gRate L x :=
    (le_div_iff₀ hl).mp (by linarith)
  have h2 : gRate L x < 0 := by
    have : gRate L x / flowLambda L x < 0 := by linarith
    simpa using (div_lt_iff₀ hl).mp this
  have h3 : timeDeriv L (flowLambda L) x < 0 := by
    have ht : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 < 0 := by linarith [(abs_le.mp hr).2]
    simpa using (div_lt_iff₀ (sq_pos_of_pos hl)).mp ht
  have hG : 0 < flowG L x := (flowG_nonneg hc).lt_of_ne' (by
    intro hz
    unfold gRate at h2
    rw [timeDeriv_eq _ hx.le hc, hz] at h2
    simp at h2)
  have ht' := derivWithin_flowTime hx.le hc
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at ht'
  have hd := (differentiableAt_of_deriv_ne_zero (ht'.trans_ne (mul_pos hG (chiReal_pos hc)).ne')).hasDerivAt
  exact ⟨hG, hl, ⟨h1, h2.le⟩, le_trans (by exact le_add_right (le_add_right le_rfl)) heta,
    ht' ▸ hd, deriv_from_slope hx hc _ h2.ne, deriv_from_slope hx hc _ h3.ne, h3⟩

private theorem history_estimates {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) (b c : ℝ≥0) (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < (b : ℝ))
    (hs : entryS0 L / 2 ≤ flowTime L b) (ht : flowTime L c ≤ T)
    (hsmall : flowLambda L b ≤ 1 / 8) :
    let h := flowTime L c - flowTime L b
    let J := fun x : ℝ => flowG L x * chiReal L x * Real.sqrt (eta1 L x.toNNReal).toReal
    0 < flowG L b ∧ 0 < flowG L c ∧ 0 < flowLambda L b ∧
    eta1 L b ≤ ENNReal.ofReal (flowLambda L b) ∧
    (∀ a : ℝ≥0, b ≤ a → a ≤ c → |gRate L a| ≤ 1 / 2) ∧
    (IntervalIntegrable J volume (b : ℝ) (c : ℝ) →
      ∫ x in (b : ℝ)..(c : ℝ), J x ≤ Real.sqrt (flowLambda L b) * h) ∧
    1 - flowG L c / flowG L b ≤ 4 * flowLambda L b * h := by
  let I := Icc (b : ℝ) (c : ℝ)
  have hab : (b : ℝ) ≤ c := hbc
  have hleft : (b : ℝ) ∈ I := left_mem_Icc.mpr hab
  have hright : (c : ℝ) ∈ I := right_mem_Icc.mpr hab
  have hcx (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by rwa [ENNReal.ofReal_coe_nnreal])
  have hloc (x : ℝ) (hx : x ∈ I) := by
    have hxpos := hb₀.trans_le hx.1
    have hbx : b ≤ x.toNNReal := by
      exact_mod_cast (show (b : ℝ) ≤ (x.toNNReal : ℝ) by simpa only [Real.coe_toNNReal _ hxpos.le] using hx.1)
    have hxc : x.toNNReal ≤ c := by
      exact_mod_cast (show (x.toNNReal : ℝ) ≤ c by simpa only [Real.coe_toNNReal _ hxpos.le] using hx.2)
    have htime₁ := time_mono hbx ((ENNReal.coe_le_coe.mpr hxc).trans_lt hc)
    have htime₂ := time_mono hxc hc
    rw [Real.coe_toNNReal _ hxpos.le] at htime₁ htime₂
    exact slopes_on_history hL H hxpos (hcx x hx) (hs.trans htime₁) (htime₂.trans ht)
  have hlam := antitoneOn_of_hasDerivWithinAt_nonpos (D := I) (convex_Icc _ _)
    (fun x hx => (hloc x hx).2.2.2.2.2.2.1.continuousAt.continuousWithinAt)
    (fun x hx => (hloc x (interior_subset hx)).2.2.2.2.2.2.1.hasDerivWithinAt)
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (hloc x (interior_subset hx)).2.2.2.2.2.2.2.le
      (mul_nonneg (hloc x (interior_subset hx)).1.le (chiReal_pos (hcx x (interior_subset hx))).le))
  have hcmp (x : ℝ) (hx : x ∈ I) := hlam hleft hx hx.1
  have hlog (x : ℝ) (hx : x ∈ I) :=
    (hloc x hx).2.2.2.2.2.1.add ((hloc x hx).2.2.2.2.1.const_mul (4 * flowLambda L b))
  have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (D := I) (convex_Icc _ _)
    (fun x hx => (hlog x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hlog x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => by
      obtain ⟨hG, _, ⟨hg, _⟩, _⟩ := hloc x (interior_subset hx)
      rw [← add_mul]
      exact mul_nonneg (by linarith [hcmp x (interior_subset hx)])
        (mul_nonneg hG.le (chiReal_pos (hcx x (interior_subset hx))).le))
  refine ⟨(hloc b hleft).1, (hloc c hright).1, (hloc b hleft).2.1,
    by simpa using (hloc b hleft).2.2.2.1, ?_, ?_, ?_⟩
  · intro a ha ha'
    have hx : (a : ℝ) ∈ I := ⟨ha, ha'⟩
    obtain ⟨_, _, ⟨hg, hn⟩, _⟩ := hloc a hx
    rw [abs_of_nonpos hn]
    linarith [hcmp a hx]
  · intro hJ
    have hd (x : ℝ) (hx : x ∈ I) :=
      (hloc x hx).2.2.2.2.1.const_mul (Real.sqrt (flowLambda L b))
    have hle := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hJ) (fun x hx => by
        have hx' := Ioo_subset_Icc_self hx
        obtain ⟨hG, hl, _, he, _⟩ := hloc x hx'
        have hη := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
        rw [ENNReal.toReal_ofReal hl.le] at hη
        exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hη.trans (hcmp x hx')))
          (mul_nonneg hG.le (chiReal_pos (hcx x hx')).le)).trans_eq (mul_comm _ _))
    simpa only [mul_sub] using hle
  · have hdiff := hmon hleft hright hab
    change Real.log (flowG L b) + 4 * flowLambda L b * flowTime L b ≤
      Real.log (flowG L c) + 4 * flowLambda L b * flowTime L c at hdiff
    have hexp := Real.add_one_le_exp (Real.log (flowG L c / flowG L b))
    rw [Real.exp_log (div_pos (hloc c hright).1 (hloc b hleft).1),
      Real.log_div (hloc c hright).1.ne' (hloc b hleft).1.ne'] at hexp
    linarith

private theorem scalar_error_bound (C G k h R : ℝ) (hC : 0 < C) (hG : 0 < G)
    (hG₂ : G ≤ 2) (hk : 0 ≤ k) (hh : 0 ≤ h) (hR : 1 - R ≤ 4 * k * h) :
    let V := C * (Real.sqrt k * h) / Real.sqrt G
    1 + (V ^ 2 + (C / G + 1) * (Real.sqrt k * V)) - R ≤
      (2 * C ^ 2 + (C + 2) * C + 16) * (h + h ^ 2) * k / G ^ (3 / 2 : ℝ) := by
  dsimp only
  have hs := Real.sqrt_pos.mpr hG
  have hsq := Real.sq_sqrt hG.le
  have hkq := Real.sq_sqrt hk
  have h₂ : Real.sqrt G ≤ 2 := by nlinarith
  have hpow : G ^ (3 / 2 : ℝ) = G * Real.sqrt G := by
    rw [show (3 / 2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hG, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow]
  apply (le_div_iff₀ (mul_pos hG hs)).mpr
  have heq : ((C * (Real.sqrt k * h) / Real.sqrt G) ^ 2 +
      (C / G + 1) * (Real.sqrt k * (C * (Real.sqrt k * h) / Real.sqrt G))) *
      (G * Real.sqrt G) =
      (C ^ 2 * h ^ 2 * k) * Real.sqrt G + (C + G) * (C * h * k) := by
    field_simp
    ring_nf
    rw [hkq, hsq]
    ring
  have hGG : G * Real.sqrt G ≤ 4 := by
    exact (mul_le_mul hG₂ h₂ hs.le (by norm_num)).trans_eq (by norm_num)
  have hrest := (mul_le_mul_of_nonneg_right hR (mul_pos hG hs).le).trans
    (mul_le_mul_of_nonneg_left hGG (show 0 ≤ 4 * k * h by positivity))
  have hA := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C ^ 2 * h ^ 2 * k by positivity)
  have hB := mul_le_mul_of_nonneg_right (show C + G ≤ C + 2 by linarith)
    (show 0 ≤ C * h * k by positivity)
  have hlin : (1 + ((C * (Real.sqrt k * h) / Real.sqrt G) ^ 2 +
      (C / G + 1) * (Real.sqrt k * (C * (Real.sqrt k * h) / Real.sqrt G))) - R) *
      (G * Real.sqrt G) ≤ 4 * k * h * 4 + (C ^ 2 * h ^ 2 * k) * 2 +
        (C + 2) * (C * h * k) := by linarith only [hrest, heq, hA, hB]
  refine hlin.trans ?_
  nlinarith only [mul_nonneg (show 0 ≤ 2 * C ^ 2 by positivity) (mul_nonneg hh hk),
    mul_nonneg (show 0 ≤ (C + 2) * C + 16 by positivity) (mul_nonneg (sq_nonneg h) hk)]

end Auxiliary60

open Auxiliary60

/-- The earlier times include the available entry history. Tuple domination makes the total variation
of the difference the upper mass minus the lower mass. -/
theorem future_seed_pair_mass_error_of_inputs
    (h_future_wired_seed_tuple_domination : ∀ (L : ℕ) (_hL : 1 ≤ L) (βs βt : ℝ≥0) (_hst : βs ≤ βt)
        (_hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
      let single := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
      let scale := fun (A B : Finset Site) =>
        susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
      ∀ A B : Finset Site, A.Nonempty → B.Nonempty → Disjoint A B →
        (∀ u v : Site,
          scale A B * seedLaw {q | u ∈ merged A B q ∧ v ∈ merged B A q ∧
            merged A B q ≠ merged B A q} ≤
            scale A B * futureJoinProb L βs βt A u * futureJoinProb L βs βt B v) ∧
        ∀ (i j : ℕ) (u : Fin i → Site) (v : Fin j → Site),
          scale A B * seedLaw {q | (∀ a, u a ∈ merged A B q) ∧
            (∀ b, v b ∈ merged B A q) ∧ merged A B q ≠ merged B A q} ≤
            scale A B * seedLaw {q | ∀ a, u a ∈ single A q} *
              seedLaw {q | ∀ b, v b ∈ single B q})
    (h_future_distinct_seed_mean_mass : ∀ (L : ℕ) (_hL : 1 ≤ L) (βs βt : ℝ≥0) (_hst : βs ≤ βt)
        (_hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
      let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
      let scale := fun (A B : Finset Site) =>
        susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
      let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
        rootBracket L βs (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
      let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
        E (fun A B => finLift (fun A' => finLift (f A') B) A)
      let lower := fun A B => scale A B *
        ∫⁻ q in {q | merged A B q ≠ merged B A q},
          ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
      pairFin lower = ENNReal.ofReal (flowG L βt / flowG L βs))
    (h_future_volume_transport : ∀ (κ : ℝ) (_hκ : κ < 1),
      ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) =>
          (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
        let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
        let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) •
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
        let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) •
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
        let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
        (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
        (∀ f : Set Site → ℝ≥0∞, Measurable f →
          (∀ A : Finset Site, A.Nonempty →
            Ppos βs βt 0 A = 0 ∧
            (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
            ∀ g : Set Site → ℝ≥0∞, Measurable g →
              Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
          (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
            Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
          volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
        (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
          Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
          (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
            ∫ q, f q.1 ∂rootedLaw L βt) ∧
        (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
          MemLp (fun q => f q.1) p (rootedLaw L βt) →
          (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
            Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
              (seedLaw βs βt)) ∧
          eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
            Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
        (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
          let X := fourierMark θ
          let J := fun b : ℝ =>
            (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
              Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
          Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
          (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
              (seedLaw βs b)) ∧
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
            ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
        ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
          Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
          (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
          ∀ A : Finset Site, A.Nonempty →
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
              (seedLaw βs βt) ∧
            HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
              (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
            let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
            IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
            D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
          let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          eLpNorm e 2 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
        (∀ k : ℕ, 1 ≤ k →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
          HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
            ((rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
            (Set.Ici 0) β) ∧
        volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f A) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f B) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        vRate L β = 3 * vbCov L β (attachRate L β 1)
          (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
    let Site := Fin 6 → ℤ
    let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
    let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
    let scale := fun (A B : Finset Site) =>
      susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L βs (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
    let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) =>
      E (fun A B => finLift (fun A' => finLift (f A') B) A)
    let lower := fun A B => scale A B *
      ∫⁻ q in {q | merged A B q ≠ merged B A q},
        ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
    let upper := fun A B => seedSpatialMoment L βs βt 0 A * seedSpatialMoment L βs βt 0 B
    let h := flowTime L βt - flowTime L βs
    pairFin upper < ⊤ ∧ pairFin lower < ⊤ ∧
    pairFin (fun A B => upper A B - lower A B) ≤
      ENNReal.ofReal (C * (h + h ^ 2) * flowLambda L βs / (flowG L βs ^ (3 / 2 : ℝ))) := by
  classical
  obtain ⟨C, hC, hvol⟩ := h_future_volume_transport (1 / 2) (by norm_num)
  obtain ⟨_, _, Ct, hCt, _, _, _, _, n, hwin⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨m, hm⟩ := eventually_entry_large (8 * Ct)
  refine ⟨2 * C ^ 2 + (C + 2) * C + 16, by positivity, max 1 (max n m), ?_⟩
  intro L hL T H b c hbc hc hs ht Site seedLaw merged scale E pairFin lower upper h
  have hL₁ : 1 ≤ L := le_trans (le_max_left ..) hL
  have hnL : n ≤ L := le_trans (le_max_left n m) (le_trans (le_max_right 1 _) hL)
  have hmL : m ≤ L := le_trans (le_max_right n m) (le_trans (le_max_right 1 _) hL)
  have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbc).trans_lt hc
  have htime := time_mono hbc hc
  have hh : 0 ≤ h := sub_nonneg.mpr htime
  obtain ⟨hbhalf, _, hCt', _, hGs, _⟩ := (hwin L hnL T H).2.2 b hb hs (htime.trans ht)
  have hbpos : 0 < (b : ℝ) := by linarith
  have hk := flowLambda_pos hL₁ hbpos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hsmall : flowLambda L b ≤ 1 / 8 := by
    have hsize := mul_le_mul_of_nonneg_right ((hm L hmL).trans hs) hk.le
    have hmul := (le_div_iff₀ hk).mp hCt'
    apply (mul_le_mul_iff_right₀ hCt).mp
    linarith only [hmul, hsize]
  obtain ⟨hG, hGc, _, heta, hslope, hintBound, hratio⟩ :=
    history_estimates hL₁ H b c hbc hc hbpos hs ht hsmall
  obtain ⟨hP, hsem, _, _, _, hnorms⟩ := hvol L hL₁ b c hbc hc
  obtain ⟨hDTop, _, hint, _, hX⟩ := hnorms hslope
  have hseed := mean_seed_of_transport L b c hb hc _ hP ((hsem 1 measurable_one).2.2)
  obtain ⟨_, hr, hleft, hright, _⟩ := h_moment_generator L hL₁ b hb
  let V := C * (Real.sqrt (flowLambda L b) * h) / Real.sqrt (flowG L b)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hVbound := hX.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hintBound hint) hC.le)
      (Real.sqrt_nonneg _)))
  have hweight := weighted_seed_bound L b c hb hG hr heta hk.le (C / flowG L b) V
    (by positivity) hV hseed hVbound hDTop
  let D := seedSpatialMoment L b c 0
  let F := finLift (fun A : Finset Site => D A ^ 2)
  have hinv : ∀ (z : Site) (A : Set Site), F ((· + z) '' A) = F A :=
    lift_shift _ fun z A => congrArg (fun x : ℝ≥0∞ => x ^ 2) (moment_shift L b c z A)
  have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (b : ℝ) < _)
  have hn : ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let err := V ^ 2 + (C / flowG L b + 1) * (Real.sqrt (flowLambda L b) * V)
  have hupper : pairFin upper ≤ ENNReal.ofReal (1 + err) := by
    apply pair_upper L b hb D
    · exact (normalize_pair_marginal hn ENNReal.ofReal_ne_top (hleft F)).le.trans
        (by simpa only [err, add_assoc] using hweight)
    · exact (normalize_pair_marginal hn ENNReal.ofReal_ne_top (hright F hinv)).le.trans
        (by simpa only [err, add_assoc] using hweight)
  have hlower : pairFin lower = ENNReal.ofReal (flowG L c / flowG L b) :=
    h_future_distinct_seed_mean_mass L hL₁ b c hbc hc
  have hgap := pair_gap L b hb upper lower (fun A B hA hB hd =>
    weighted_sum_domination L b c A B hA hB seedLaw (merged A B) (merged B A)
      (measurable_merged A B) (measurable_merged B A) (scale A B) rfl
      (h_future_wired_seed_tuple_domination L hL₁ b c hbc hc A B hA hB hd).1)
  exact gap_of_bounds (div_nonneg hGc.le hG.le) hupper hlower hgap
    (scalar_error_bound C (flowG L b) (flowLambda L b) h (flowG L c / flowG L b)
      hC hG (flowG_le_two hb hbhalf hGs) hk.le hh hratio)

end Z6
