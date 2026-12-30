module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.StoppedPairVolumeMomentBoundsAux
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning

/-!
# Stopped pair volume moment bounds

Cap each transported volume mark at the leading term of its seed bound. Its biased mean controls
the capped first marginal, and the pair remainder estimates control the discarded terms. In the
one-mark case the second endpoint carries the transported constant mark.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

open Auxiliary60 Auxiliary69

private theorem small_log_error {d : ℝ} (hd : 0 < d) (h₁ : d ≤ 1) :
    d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  let q := Real.sqrt d
  have hq : 0 < q := Real.sqrt_pos.mpr hd
  have hq₁ : q ≤ 1 := by simpa [q] using Real.sqrt_le_sqrt h₁
  have hl' := (neg_le_abs (Real.log q * q)).trans_lt (Real.abs_log_mul_self_lt q hq hq₁)
  have hlog : Real.log (1 / d) = -(2 * Real.log q) := by
    rw [one_div, Real.log_inv, ← Real.sq_sqrt hd.le, Real.log_pow]
    norm_num [q, Real.sq_sqrt hd.le]
  rw [hlog]
  change d * _ ≤ 2 * q
  rw [← show q ^ 2 = d from Real.sq_sqrt hd.le]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl'.le) hq.le]

private theorem square_root_scales {d G : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hG : 0 < G) (hG₂ : G ≤ 2) :
    let k := Real.sqrt (2 * d)
    let w := Real.sqrt (d / G ^ 3)
    d ≤ 3 * w ∧ k / G ≤ 2 * w ∧ k / (G * Real.sqrt G) ≤ 2 * w := by
  intro k w
  let q := Real.sqrt d
  let r := Real.sqrt G
  have hq : 0 < q := Real.sqrt_pos.mpr hd
  have hr : 0 < r := Real.sqrt_pos.mpr hG
  have hqq : q ^ 2 = d := Real.sq_sqrt hd.le
  have hrr : r ^ 2 = G := Real.sq_sqrt hG.le
  have hprod : w * (G * r) = q := by
    dsimp [w, r, q]
    rw [Real.sqrt_div hd.le, show G ^ 3 = G ^ 2 * G by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hG.le, div_mul_cancel₀ _ (mul_pos hG (Real.sqrt_pos.mpr hG)).ne']
  have hkq : k ≤ 2 * q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [show k ^ 2 = 2*d from Real.sq_sqrt (by positivity), mul_pow, hqq]
    linarith
  have hr₁ : r ≤ 3/2 := by nlinarith [hrr]
  have hq₁ : q ≤ 1 := by nlinarith [hqq]
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  refine ⟨?_, ?_, (div_le_iff₀ (mul_pos hG hr)).mpr (by nlinarith only [hkq,hprod])⟩
  · have hscale : G * r ≤ 3 := by nlinarith [mul_le_mul_of_nonneg_left hr₁ hG.le]
    nlinarith only [mul_le_mul_of_nonneg_left hscale hw, hprod, mul_le_mul_of_nonneg_left hq₁ hq.le, hqq]
  · apply (div_le_iff₀ hG).mpr
    have hkr : k * r ≤ 2 * q := by
      have hsqk : k ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, hsqk, hrr, mul_pow, hqq]
      nlinarith only [mul_le_mul_of_nonneg_left hG₂ hd.le]
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith only [hkr, hprod]

private theorem window_estimates {L n : ℕ} (hL₁ : 1 ≤ L) {βs βt : ℝ≥0}
    {δ M c₀ T Ct Cw c : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (ht : entryS0 L ≤ flowTime L βt) (hT : flowTime L βt ≤ T)
    (hc : 0 < c) (hCt : 0 < Ct) (hCw : 0 < Cw)
    (hlog : 32 * Ct + 32 * Ct * Cw ^ 2 + 2 ≤ Real.log (rangeCount L)) :
    let W := 10 * ((n : ℝ)+1)
    let d := flowLambda L βt
    let h := W * Real.log (1/d)
    let s := flowTime L βt - h
    let G := flowG L βs
    let k := Real.sqrt (2*d)
    let w := Real.sqrt (d/G^3)
    flowTime L βs = s →
    (∃ b : ℝ≥0, b ≤ βt ∧ entryS0 L/2 ≤ flowTime L b ∧ flowTime L b = s) →
    (∀ x : ℝ≥0, x ≤ βt → flowTime L βt - flowTime L x ≤ h →
      flowLambda L x ≤ 2*d ∧ |flowG L x / flowG L βt - 1| ≤ Cw*d*Real.log (1/d)) →
    (∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L → entryS0 L/2 ≤ flowTime L x →
      flowTime L x ≤ T → 1/2 ≤ (x : ℝ) ∧ flowTime L x ≤ Ct/flowLambda L x ∧
        c * flowLambda L x ^ (0.287 : ℝ) ≤ flowG L x ∧ (x : ℝ)^2 * flowG L x ^ 2 ≤ flowV L x) →
    βs ≤ βt ∧ (βs : ℝ≥0∞) < criticalIntensity L ∧ 0 < (βs : ℝ) ∧
    0 < d ∧ 0 < h ∧ 0 < G ∧ 0 < flowG L βt ∧
    (∀ x : ℝ≥0, βs ≤ x → x ≤ βt → 0 < flowG L x ∧ (eta1 L x).toReal ≤ 2*d ∧ |gRate L x| ≤ 1/2) ∧
    eta1 L βs ≤ ENNReal.ofReal (2*d) ∧
    G / flowG L βt ≤ 2 ∧ G / flowG L βt ≤ 1 + 3*Cw*h*w ∧ k ≤ 1 ∧ k/G ≤ 4/c ∧
      k / G ≤ 2*w ∧ k / (G * Real.sqrt G) ≤ 2*w := by
  intro W d h s G k₀ w₀ hs hexists hwin hdata
  have hlarge₀ := mul_nonneg (by positivity : 0 ≤ 32 * Ct) (sq_nonneg Cw)
  have hhalf : 0 < entryS0 L / 2 := by
    rw [entryS0_eq]
    have := sq_nonneg (Real.log (rangeCount L) - 1)
    nlinarith
  have ht₀ : entryS0 L / 2 ≤ flowTime L βt := by linarith
  obtain ⟨hwt₁,hwt₂,hwt₃,hwt₄⟩ := hdata βt hβt ht₀ hT
  have hd : 0 < d := flowLambda_pos hL₁ (by linarith [hwt₁])
    (by rwa [ENNReal.ofReal_coe_nnreal])
  have htime := (le_div_iff₀ hd).mp hwt₂
  have hbig : 16 * Ct < flowTime L βt := by
    rw [entryS0_eq] at ht
    nlinarith [sq_nonneg (Real.log (rangeCount L))]
  have hds : d < 1 / 16 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (hhalf.le.trans ht₀)]
  have hpos : 0 < h := by
    apply mul_pos (by positivity)
    exact Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  obtain ⟨b, hbt, hbhalf, hbs⟩ := hexists
  have hs₀ : entryS0 L / 2 ≤ flowTime L βs := by linarith only [hbhalf, hbs, hs]
  have hsχ : susceptibility L βs ≠ ⊤ := by
    intro hz
    rw [flowTime, chiReal_coe, hz, ENNReal.toReal_top, Real.log_zero] at hs₀
    linarith
  have hst : βs ≤ βt := by
    by_contra! hlt
    have hχ := ENNReal.toReal_mono hsχ (susceptibility_mono L hlt.le)
    have htt := Real.log_le_log (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] :
      ENNReal.ofReal (βt : ℝ) < criticalIntensity L)) (by simpa only [chiReal_coe] using hχ)
    rw [← chiReal_coe] at htt
    change flowTime L βt ≤ flowTime L βs at htt
    dsimp only [s] at hs
    linarith
  have hβs := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  have hwindow := hwin βs hst
    (show flowTime L βt - flowTime L βs ≤ W * Real.log (1 / d) by change _ ≤ h; dsimp only [s] at hs; linarith only [hs])
  have hsT : flowTime L βs ≤ T := by dsimp only [s] at hs; linarith
  have hws := hdata βs hβs hs₀ hsT
  have hG : 0 < G := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos
    (flowLambda_pos hL₁ (by linarith [hws.1]) (by rwa [ENNReal.ofReal_coe_nnreal])) _)) hws.2.2.1
  have hlocal (x : ℝ≥0) (h₁ : βs ≤ x) (h₂ : x ≤ βt) :
      0 < flowG L x ∧ (eta1 L x).toReal ≤ 2 * d ∧ |gRate L x| ≤ 1 / 2 := by
    have hxβ := (ENNReal.coe_le_coe.mpr h₂).trans_lt hβt
    have hleft := time_mono h₁ hxβ
    have hright := time_mono h₂ hβt
    have hstop := hdata x hxβ (hs₀.trans hleft) (hright.trans hT)
    have hxwin := hwin x h₂
      (show flowTime L βt - flowTime L x ≤ h by dsimp only [s] at hs; linarith)
    have hsub : ENNReal.ofReal (x : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
    have hl := flowLambda_pos hL₁ (by linarith [hstop.1]) hsub
    obtain ⟨_, hδ, _, hpb⟩ := H.1
    obtain ⟨hg, _, _, heta, _⟩ := hpb x x.coe_nonneg hsub (hs₀.trans hleft) (hright.trans hT)
    have he : eta1 L x ≤ ENNReal.ofReal (flowLambda L x) := by
      simpa only [Real.toNNReal_coe] using (le_trans (le_add_right (le_add_right le_rfl)) heta)
    have her := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal hl.le] at her
    refine ⟨lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hl _)) hstop.2.2.1,
      her.trans hxwin.1, ?_⟩
    obtain ⟨g₁, g₂⟩ := abs_le.mp hg
    have lhs := (le_div_iff₀ hl).mp (show -4 ≤ gRate L x / flowLambda L x by linarith)
    have rhs := (div_le_iff₀ hl).mp (show gRate L x / flowLambda L x ≤ 0 by linarith)
    apply abs_le.mpr
    constructor <;> linarith [hxwin.1]
  have hG₂ := flowG_le_two hβs hws.1 hws.2.2.2
  have hGₜ := (hlocal βt hst le_rfl).1
  have hsharp : Cw * Real.sqrt d ≤ 1 / 4 := by
    have hbig' : 16 * Ct * Cw^2 ≤ flowTime L βt := by
      rw [entryS0_eq] at ht
      nlinarith only [ht, hlog, hCt, hlarge₀, sq_nonneg (Real.log (rangeCount L))]
    have hbound := (mul_le_mul_of_nonneg_right hbig' hd.le).trans htime
    have hsq : (Cw * Real.sqrt d)^2 ≤ (1/4 : ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt hd.le]
      apply le_of_mul_le_mul_left (a := 16 * Ct) _ (by positivity)
      nlinarith only [hbound]
    nlinarith only [hsq, mul_nonneg hCw.le (Real.sqrt_nonneg d)]
  let ratio := G / flowG L βt
  have hrange : |ratio - 1| ≤ 1/2 := by
    refine hwindow.2.trans ?_
    have hlog' := small_log_error hd (by linarith : d ≤ 1)
    nlinarith only [mul_le_mul_of_nonneg_left hlog' hCw.le, hsharp]
  have hratio : 0 ≤ ratio := div_nonneg hG.le hGₜ.le
  have hratio₂ : ratio ≤ 2 := by linarith [(abs_le.mp hrange).2]
  have hratio₁ : (1 / 2 : ℝ) ≤ ratio := by linarith [(abs_le.mp hrange).1]
  let k := Real.sqrt (2*d)
  let w := Real.sqrt (d / G^3)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hk₁ : k ≤ 1 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ 2*d)
    change Real.sqrt (2*d) ≤ 1
    nlinarith
  have hpow : Real.sqrt d ≤ d ^ (0.287 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hd (by linarith) (by norm_num)
  have hkc : k / G ≤ 4 / c := by
    apply (div_le_div_iff₀ hG hc).mpr
    have hq : k ≤ 2 * Real.sqrt d := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [show k^2 = 2*d from Real.sq_sqrt (by positivity),mul_pow, Real.sq_sqrt hd.le]
      linarith only [hd]
    have hGcomp := (le_div_iff₀ hGₜ).mp hratio₁
    have hcg := (mul_le_mul_of_nonneg_left hpow hc.le).trans hwt₃
    nlinarith only [mul_le_mul_of_nonneg_right hq hc.le, hGcomp, hcg]
  obtain ⟨hdw, hkw, hkw'⟩ := square_root_scales hd (by linarith) hG hG₂
  have hratio' : ratio ≤ 1 + 3 * Cw * h * w := by
    have hhlog : Real.log (1 / d) ≤ h := by
      have hl : 0 < Real.log (1 / d) := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith only [hds]))
      dsimp only [h,W]
      nlinarith only [hl, mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hl.le]
    have hdh : d * Real.log (1 / d) ≤ (3*w) * h :=
      mul_le_mul hdw hhlog (Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))) (by positivity)
    have hrw := (abs_le.mp hwindow.2).2
    change ratio - 1 ≤ Cw * d * Real.log (1 / d) at hrw
    nlinarith only [hrw, mul_le_mul_of_nonneg_left hdh hCw.le]
  have he : eta1 L βs ≤ ENNReal.ofReal (2*d) := by
    have hpb := (H.1.2.2.2 (βs : ℝ) βs.coe_nonneg
      (by rwa [ENNReal.ofReal_coe_nnreal]) hs₀ hsT).2.2.2.1
    exact (show eta1 L βs ≤ _ by
      simpa only [Real.toNNReal_coe] using (le_trans (le_add_right (le_add_right le_rfl)) hpb)).trans
      (ENNReal.ofReal_le_ofReal hwindow.1)
  exact ⟨hst,hβs,by linarith [hws.1],hd,hpos,hG,hGₜ,hlocal,he,hratio₂,hratio',hk₁,hkc,hkw,hkw'⟩

private theorem scalar_one {C S d G h w k Cv Cr Cw r z m : ℝ}
    (hd : 0 ≤ d) (hG : 0 < G) (hh : 0 ≤ h) (hw : 0 ≤ w) (hk : 0 ≤ k) (hk₁ : k ≤ 1)
    (hCv : 0 ≤ Cv) (hCr : 0 ≤ Cr) (hCw : 0 ≤ Cw) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (hmS : m ≤ S) (hr₂ : r ≤ 2) (hr₁ : r ≤ 1 + 3*Cw*h*w)
    (hkG : k/G ≤ 2*w) (hkG' : k/(G * Real.sqrt G) ≤ 2*w)
    (hC₁ : 3*Cw + 4*S + 8*S*Cv ≤ C) (hC₂ : 2*Cr ≤ C) :
    let cap := m/G*z
    let V := Cv*(k*h)/Real.sqrt G
    r * (z + k*cap + cap*(V + k*V) + Cr*d) ≤ (1 + C*(1+h)*w)*z + C*d := by
  intro cap V
  have hS := hm.trans hmS
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have ha : 0 ≤ cap := by dsimp [cap]; positivity
  have hV₂ : V + k * V ≤ 2 * V := by linarith only [mul_le_mul_of_nonneg_right hk₁ hv]
  have h₁ : k*cap ≤ S*z*(2*w) := calc
    _ = m*z*(k/G) := by dsimp [cap]; ring
    _ ≤ _ := by gcongr
  have h₂ : cap*(V+k*V) ≤ (S*z*2*Cv*h)*(2*w) := calc
    _ ≤ cap*(2*V) := by gcongr
    _ = (m*z*2*Cv*h)*(k/(G*Real.sqrt G)) := by dsimp [cap,V]; ring
    _ ≤ _ := by gcongr
  have ht : 0 ≤ k*cap + cap*(V+k*V) + Cr*d := by positivity
  calc
    _ = r*z + r*(k*cap + cap*(V+k*V) + Cr*d) := by ring
    _ ≤ (1+3*Cw*h*w)*z + 2*(S*z*(2*w) + (S*z*2*Cv*h)*(2*w) + Cr*d) := by gcongr
    _ ≤ (1+(3*Cw+4*S+8*S*Cv)*(1+h)*w)*z + (2*Cr)*d := by
      nlinarith only [mul_nonneg (mul_nonneg hCw hw) hz,
        mul_nonneg (mul_nonneg (mul_nonneg hS hh) hw) hz,
        mul_nonneg (mul_nonneg (mul_nonneg hS hCv) hw) hz]
    _ ≤ _ := by gcongr

private theorem scalar_two {C S d G k Cr c r z y m l : ℝ}
    (hd : 0 ≤ d) (hG : 0 < G) (hk : 0 ≤ k) (hCr : 0 ≤ Cr) (_hc : 0 < c)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hm : 0 ≤ m) (hmS : m ≤ S) (hl : 0 ≤ l) (hlS : l ≤ S)
    (hr : r ≤ 2) (hkG : k/G ≤ 4/c) (hC₁ : 2*S*(1+4*S/c) ≤ C) (hC₂ : 4*Cr ≤ C) :
    r*((l/G*y)*(z + k*(m/G*z)) + Cr*d + Cr*d) ≤ C/G*z*y + C*d := by
  have hS := hm.trans hmS
  have h₁ : z+k*(m/G*z) ≤ (1+4*S/c)*z := calc
    _ = (1+m*(k/G))*z := by ring
    _ ≤ (1+S*(4/c))*z := by gcongr
    _ = _ := by ring
  calc
    _ ≤ 2*((S/G*y)*((1+4*S/c)*z) + Cr*d + Cr*d) := by gcongr
    _ = (2*S*(1+4*S/c))/G*z*y + (4*Cr)*d := by ring
    _ ≤ _ := by gcongr

set_option linter.unusedVariables false in
/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. -/
theorem stopped_pair_volume_moment_bounds_of_inputs
    (h_future_volume_pair_moment_upper : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
            let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
              ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
            let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
              susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
                ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
            let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
              rootBracket L b (fun ω A =>
                ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
                ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
            let Efin := fun b (f : Finset Site → Finset Site → ℝ≥0∞) =>
              E b (fun A B => finLift (fun A' => finLift (f A') B) A)
            let moment := fun b i j =>
              E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
                (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
            ∀ i j : ℕ,
              Efin βs (fun A B => U βs βt i A * U βs βt j B) < ⊤ ∧
              moment βt i j ≤ ENNReal.ofReal (flowG L βs / flowG L βt) *
                Efin βs (fun A B => U βs βt i A * U βs βt j B))
    (h_future_seed_volume_moment_bound : ∀ (n i : ℕ) (hi : i < n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
                C * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) * (1 + Z ^ i)))
    (h_future_seed_moment_remainder_pairs : ∀ (n : ℕ) (Cs : ℕ → ℝ) (hCs : ∀ i, i < n → 0 < Cs i)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
            let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
              ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
            let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
              susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
                ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
            let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
              rootBracket L b (fun ω A =>
                ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
                ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
            let Efin := fun b (f : Finset Site → Finset Site → ℝ≥0∞) =>
              E b (fun A B => finLift (fun A' => finLift (f A') B) A)
            let G := flowG L βs
            let R := fun i (A : Finset Site) => ENNReal.ofReal
              (Cs i * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) *
                (1 + normalizedVolume L βs (A : Set Site) ^ i))
            ∀ i : ℕ, i < n →
              Efin βs (fun A _ => R i A) ≤ ENNReal.ofReal (C * d) ∧
              Efin βs (fun _ B => R i B) ≤ ENNReal.ofReal (C * d) ∧
              ∀ j : ℕ, j < n →
                Efin βs (fun A B => R i A * U βs βt j B) ≤ ENNReal.ofReal (C * d) ∧
                Efin βs (fun A B => U βs βt j A * R i B) ≤ ENNReal.ofReal (C * d))
    (h_future_volume_transport : ∀ (κ : ℝ) (hκ : κ < 1),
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
    (n : ℕ)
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
            moment βt i j ≤ ENNReal.ofReal (C / G * z βt (i + 1) * z βt (j + 1) + C * d) := by
  classical
  obtain ⟨Lp, hp⟩ := h_future_volume_pair_moment_upper n δ M c₀ K K' hc₀ hc₀1
  have hseed (i : Fin n) := h_future_seed_volume_moment_bound n i i.isLt δ M c₀ K K' hc₀ hc₀1
  choose Cs hCs Ls hLs using hseed
  let Cseed (i : ℕ) := if hi : i < n then Cs ⟨i, hi⟩ else 1
  have hCseed (i : ℕ) (hi : i < n) : 0 < Cseed i := by
    simpa [Cseed, hi] using hCs ⟨i, hi⟩
  obtain ⟨Cr, hCr, Lr, hr⟩ :=
    h_future_seed_moment_remainder_pairs n Cseed hCseed δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cv, hCv, hv⟩ := h_future_volume_transport (1 / 2) (by norm_num)
  let W := 10 * ((n : ℝ) + 1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hw⟩ :=
    h_stopped_scale_window W 1 hW (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_log_rangeCount (32 * Ct + 32 * Ct * Cw ^ 2 + 2))
  let S := 1 + ∑ i : Fin n, Cs i
  let C := 1 + (3 * Cw + 4 * S + 8 * S * Cv) + 2 * S * (1 + 4 * S / c) + 4 * Cr
  have hS : 0 ≤ S := by
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hCs i).le)
  refine ⟨C, by dsimp [C]; positivity, max 1 (max (Finset.univ.sup Ls) (max Lp (max Lr (max Lw m)))), ?_⟩
  intro L hL T H βt hβt ht hT d h s βs hs Site z E moment G i hi hin
  have hp' := hp L (by omega) T H βt hβt ht hT βs hs
  have hr' := hr L (by omega) T H βt hβt ht hT βs hs
  have hw' := hw L (by omega) T H
  have hu (k : Fin n) := hLs k L
    (le_trans (Finset.le_sup (f := Ls) (Finset.mem_univ k)) (by omega)) T H βt hβt ht hT βs hs
  have hL₁ : 1 ≤ L := by omega
  have hlog := hm L (by omega)
  obtain ⟨hst,hβs,hbspos,hd,hpos,hG,hGₜ,hlocal,he,hratio₂,hratio',hk₁,hkc,hkw,hkw'⟩ :=
    window_estimates (n := n) hL₁ H hβt ht hT hc hCt hCw hlog hs
      (hw'.2.1 βt hβt ht hT).2.2.2.2 (fun x hx hwx => by
        have Hx := (hw'.2.1 βt hβt ht hT).2.2.2.1 x hx hwx
        exact ⟨Hx.1,Hx.2.1⟩) (fun x hx hx₁ hx₂ => by
        have X := hw'.2.2 x hx hx₁ hx₂
        exact ⟨X.1,X.2.2.1,X.2.2.2.1,X.2.2.2.2.1⟩)
  let k := Real.sqrt (2*d)
  let V := Cv * (k * h) / Real.sqrt G
  let w := Real.sqrt (d / G^3)
  let ratio := G / flowG L βt
  have hratio : 0 ≤ ratio := div_nonneg hG.le hGₜ.le
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hvol := hv L hL₁ βs βt hst hβt
  have hnorm := hvol.2.2.2.2.2 (fun x h₁ h₂ => (hlocal x h₁ h₂).2.2)
  have hJ := sqrt_integral_le hst hβt hbspos (2 * d)
    (fun x h₁ h₂ => ⟨(hlocal x h₁ h₂).1, (hlocal x h₁ h₂).2.1⟩) hnorm.2.2.1
  let Z (j : ℕ) := z βt (j+1)
  have hz (j : ℕ) : 0 ≤ Z j := by
    have hζ := one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (βt : ℝ) < _)
    have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (βt : ℝ) < criticalIntensity L)
    exact div_nonneg ENNReal.toReal_nonneg (mul_nonneg hχ.le (pow_nonneg (zero_le_one.trans hζ) _))
  let cap (j : ℕ) := Cseed j / G * Z j
  let R (j : ℕ) (A : Finset Site) := ENNReal.ofReal (Cseed j * d ^ (10 * (n+1)) / G ^ (2*j+2) *
    (1 + normalizedVolume L βs (A : Set Site) ^ j))
  let law := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
  let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let U (j : ℕ) (A : Finset Site) :=
    susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L βt)^j) *
      ∫⁻ q, ((later A q).encard : ℝ≥0∞)^(j+1) ∂law
  let pair := fun (f : Finset Site → Finset Site → ℝ≥0∞) => pairEval L βs (pairLift f)
  have hcap (j : ℕ) (hj : j < n) : 0 ≤ cap j := mul_nonneg (div_nonneg (hCseed j hj).le hG.le) (hz j)
  have hU (j : ℕ) (hj : j < n) (A : Finset Site) (hA : A.Nonempty) :
      U j A ≤ ENNReal.ofReal (cap j) + R j A := by
    have heq : Cseed j = Cs ⟨j,hj⟩ := by simp [Cseed,hj]
    rw [show R j A = _ from rfl, ← ENNReal.ofReal_add (hcap j hj) (by
      have hZ₀ : 0 ≤ normalizedVolume L βs (A : Set Site) := div_nonneg ENNReal.toReal_nonneg
        (zero_le_one.trans (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal])))
      have := (hCseed j hj).le
      positivity)]
    simpa only [cap,heq] using hu ⟨j,hj⟩ A hA
  have hmean (j : ℕ) : volumeBiased L βs (finLift (U j)) = ENNReal.ofReal (Z j) := by
    simp only [Z,z,Nat.add_sub_cancel]
    apply seed_volume_mean βs βt hβt j
    exact ((hvol.2.1 _ (((Bridge.measurable_coe_encard).pow_const j).div_const _)).2.2)
  have hD := mean_seed_of_transport L βs βt hβs hβt _ hvol.1 ((hvol.2.1 1 measurable_one).2.2)
  have hUV (A : Finset Site) (hA : A.Nonempty) : U 0 A = seedSpatialMoment L βs βt 0 A := by
    simpa [U,law,later] using hvol.1 A hA
  have htimeeq : flowTime L βt - flowTime L βs = h := by dsimp only [s] at hs; linarith
  rw [htimeeq] at hJ
  have hVX := hnorm.2.2.2.2.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hCv.le) (Real.sqrt_nonneg _)))
  have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (βs : ℝ) < _)
  have hn : ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  obtain ⟨_, _, _, hrate, hleft, hright⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL₁ hβs
  have hrate₂ := rate_norm hβs hrate (by positivity : 0 ≤ 2*d) he
  have hcapmean (j : ℕ) :
      pair (fun A _ => min (U j A) (ENNReal.ofReal (cap j))) ≤
        ENNReal.ofReal (Z j) + ENNReal.ofReal k * ENNReal.ofReal (cap j) := by
    refine (cap_left_le L βs _).trans ((normalize_pair_marginal hn ENNReal.ofReal_ne_top
      (hleft _)).le.trans ?_)
    exact (capped_marginal hβs (U j) _ _ hrate₂).trans_eq (by rw [hmean])
  have herror : pair (fun _ B => U 0 B - 1) ≤ ENNReal.ofReal V + ENNReal.ofReal k * ENNReal.ofReal V := by
    let f := fun A => seedSpatialMoment L βs βt 0 A - 1
    have hinv := lift_shift f (fun z A => congrArg (fun x : ℝ≥0∞ => x - 1) (moment_shift L βs βt z A))
    refine (excess_right_le L βs _ f (fun A ha => congrArg (fun x : ℝ≥0∞ => x - 1) (hUV A ha))).trans
      ((normalize_pair_marginal hn ENNReal.ofReal_ne_top (hright _ hinv)).le.trans ?_)
    exact excess_marginal hβs _ _ hrate₂ hD hVX
  have hSbound (j : ℕ) (hj : j < n) : Cseed j ≤ S := by
    have hs₁ := Finset.single_le_sum (f := Cs) (s := Finset.univ)
      (fun x _ => (hCs x).le) (Finset.mem_univ (⟨j,hj⟩ : Fin n))
    dsimp only [S]
    simpa [Cseed,hj] using hs₁.trans (le_add_of_nonneg_left zero_le_one)
  have hA : 0 ≤ 3*Cw + 4*S + 8*S*Cv := by positivity
  have hB : 0 ≤ 2*S*(1+4*S/c) := by positivity
  have hC₁ : 3*Cw + 4*S + 8*S*Cv ≤ C := by dsimp only [C]; linarith only [hB,hCr]
  have hC₂ : 2*S*(1+4*S/c) ≤ C := by dsimp only [C]; linarith only [hA,hCr]
  have hC₃ : 4*Cr ≤ C := by dsimp only [C]; linarith only [hA,hB]
  constructor
  · have hd₀ : 0 < n := by omega
    have hrem := (hr' i hin).2.2 0 hd₀ |>.1
    have hbound := one_mark_estimate L βs hβs (U i) (U 0) (R i) _ ENNReal.ofReal_ne_top (hU i hin)
    have hval : pair (fun A B => U i A * U 0 B) ≤
        ENNReal.ofReal (Z i + k*cap i + cap i*(V+k*V) + Cr*d) := by
      refine hbound.trans ((add_le_add (add_le_add (hcapmean i) (mul_le_mul_right herror _)) hrem).trans_eq ?_)
      have hi₀ := hz i
      have ha := hcap i hin
      simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul]
      rfl
    refine (hp' i 0).2.trans ((mul_le_mul_right hval _).trans ?_)
    rw [← ENNReal.ofReal_mul hratio]
    exact ENNReal.ofReal_le_ofReal (scalar_one hd.le hG hpos.le hw₀ hk hk₁ hCv.le hCr.le hCw.le
      (hz i) (hCseed i hin).le (hSbound i hin) hratio₂ hratio' hkw hkw' hC₁
      (by linarith only [hC₃,hCr]))
  · intro j hj hjn
    have hrem₁ := ((hr' i hin).2.2 j hjn).1
    have hrem₂ := ((hr' j hjn).2.2 i hin).2
    have hbound := two_mark_estimate L βs hβs (U i) (U j) (R i) (R j) _ _ ENNReal.ofReal_ne_top
      (hU i hin) (hU j hjn)
    have hval : pair (fun A B => U i A * U j B) ≤
        ENNReal.ofReal (cap j*(Z i+k*cap i) + Cr*d + Cr*d) := by
      refine hbound.trans ((add_le_add (add_le_add (mul_le_mul_right (hcapmean i) _) hrem₁) hrem₂).trans_eq ?_)
      have hi₀ := hz i
      have ha := hcap i hin
      have hb := hcap j hjn
      simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul]
      rfl
    refine (hp' i j).2.trans ((mul_le_mul_right hval _).trans ?_)
    rw [← ENNReal.ofReal_mul hratio]
    exact ENNReal.ofReal_le_ofReal (scalar_two hd.le hG hk hCr.le hc (hz i) (hz j)
      (hCseed i hin).le (hSbound i hin) (hCseed j hjn).le (hSbound j hjn) hratio₂ hkc hC₂ hC₃)

end Z6

end
