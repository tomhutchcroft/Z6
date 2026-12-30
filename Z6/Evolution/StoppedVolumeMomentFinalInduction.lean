module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.StoppedVolumeMomentFinalInductionAux

/-!
# Final induction for the stopped normalized volume moments

-/

public section

open MeasureTheory UnitAddTorus Set Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

namespace Auxiliary74

open Finset

private theorem damping {k v e : ℝ} (hk : 3 ≤ k) (hv : -(1 / 16) ≤ v)
    (he : e ≤ 1 / 16) :
    (k - 2) / 2 ≤ 2 * k - 1 + (k - 1) * v - (k + 1) * (1 + e) := by
  nlinarith [mul_nonneg (show 0 ≤ k - 1 by linarith) (show 0 ≤ v + 1 / 16 by linarith),
    mul_nonneg (show 0 ≤ k + 1 by linarith) (sub_nonneg.mpr he)]

private abbrev Sub (L : ℕ) (b : ℝ≥0) := (b : ℝ≥0∞) < criticalIntensity L

private structure Evolution (L : ℕ) : Prop where
  finite : ∀ b, Sub L b → ∀ k, 1 ≤ k → ∀ i ∈ Finset.Icc 1 k,
    moment L b (i - 1) (k - i) < ⊤
  diff : ∀ b, Sub L b → ∀ k, 1 ≤ k →
    DifferentiableWithinAt ℝ (fun x : ℝ => z L x.toNNReal k) (Ici 0) (b : ℝ)
  eqn : ∀ b, Sub L b → ∀ k, 1 ≤ k →
    timeDeriv L (fun x => z L x.toNNReal k) b +
      (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L b) * z L b k =
      (∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (moment L b (i-1) (k-i)).toReal) / 2

private theorem time_mono {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : susceptibility L b ≠ ⊤) : flowTime L a ≤ flowTime L b := by
  rw [flowTime_coe, flowTime_coe]
  have ha := (ne_top_of_le_ne_top hb (susceptibility_mono L hab))
  exact Real.log_le_log (ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_susceptibility L a)).ne'
    ha) (ENNReal.toReal_mono hb (susceptibility_mono L hab))

private theorem entry_exists {L : ℕ} (ev : Evolution L) {b : ℝ≥0} (hb : Sub L b)
    (ht : entryS0 L ≤ flowTime L b) : ∃ a : ℝ≥0, a ≤ b ∧ flowTime L a = entryS0 L := by
  have hc : ContinuousOn (flowTime L) (Icc (0 : ℝ) b) := by
    intro x hx
    let u : ℝ≥0 := ⟨x, hx.1⟩
    have hu : Sub L u := (ENNReal.coe_le_coe.mpr (show u ≤ b from hx.2)).trans_lt hb
    have hχ : 0 < chiReal L x := chiReal_pos (by
      change ENNReal.ofReal (u : ℝ) < _
      rwa [ENNReal.ofReal_coe_nnreal])
    have hd : derivWithin (chiReal L) (Ici 0) x ≠ 0 := by
      intro hzero
      have hG : flowG L u = 0 := by change derivWithin _ _ x / _ = 0; rw [hzero, zero_div]
      have he := ev.eqn u hu 1 le_rfl
      have hz : z L u 1 = 1 := by
        rw [z, volumeMoment_one, ← chiReal_coe]
        have hχu : chiReal L u ≠ 0 := hχ.ne'
        simp [hχu]
      rw [timeDeriv_eq (β := (u : ℝ)) _ (show 0 ≤ (u : ℝ) from u.property)
        (show ENNReal.ofReal (u : ℝ) < criticalIntensity L by rwa [ENNReal.ofReal_coe_nnreal]), hG, hz] at he
      norm_num [moment, hG, ENNReal.toReal_div] at he
    exact ((differentiableWithinAt_of_derivWithin_ne_zero hd).log hχ.ne').continuousWithinAt.mono
      (fun _ hy => hy.1)
  have h0 : flowTime L (0 : ℝ) = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc b.2 hc
    (show entryS0 L ∈ Icc (flowTime L 0) (flowTime L b) from
      ⟨by rw [h0]; exact sq_nonneg (entryR L), ht⟩)
  exact ⟨⟨x, hx.1⟩, hx.2, he⟩

private def slopeConstant (n : ℕ) : ℝ := ((n : ℝ) + 1) + 3 * n * 2^(n+1)

private theorem slope {L n : ℕ} {b : ℝ≥0} (hb : Sub L b) (ev : Evolution L)
    {e err : ℝ} (he : e ≤ 1/16) (herr : err ≤ 1)
    (hv : -(1/16) ≤ vRate L b)
    (hmark : ∀ i j : ℕ, i < n → j ≤ 1 →
      (moment L b i j).toReal ≤ (1 + e) * z L b (i+1) + err)
    (k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) :
    timeDeriv L (fun x : ℝ => z L x.toNNReal k) b +
      ((k : ℝ) - 2) / 2 * z L b k ≤ slopeConstant n * z L b (k-1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  let F (j : ℕ) := (moment L b j (m+1-j)).toReal
  let Z := z L b (m+2)
  let Y := z L b (m+1)
  have hZ : 0 ≤ Z := z_nonneg hb _
  have hY : 1 ≤ Y := one_le_z hb m (by omega)
  have hp := hmark (m+1) 0 (by omega) (by decide)
  have hP : (moment L b (m+1) 0).toReal ≤ (1+e)*Z + Y := by linarith only [hp,herr,hY]
  have hp0 : F 0 ≤ (1+e)*Z + Y := by simpa [F, moment_swap hb 0 (m+1)] using hP
  have hp1 : F (m+1) ≤ (1+e)*Z + Y := by simpa [F] using hP
  have hmix (j : ℕ) (hj : j ∈ range m) : F (j+1) ≤ 3 * Y := by
    obtain hj' := Finset.mem_range.mp hj
    have h := mixed_le hb j (m-j-1)
    rw [show j+(m-j-1)+1=m by omega, show m-j-1+1=m+1-(j+1) by omega] at h
    have hf := ev.finite b hb (m+2) (by omega) (m+1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show m+1-1=m by omega, show m+2-(m+1)=1 by omega] at hf
    apply (ENNReal.toReal_mono hf.ne h).trans
    have hm := hmark m 1 (by omega) le_rfl
    change (moment L b m 1).toReal ≤ (1+e)*Y+err at hm
    nlinarith only [hm,herr,hY,mul_nonneg (show 0 ≤ 1-e by linarith) (show 0 ≤ Y by linarith)]
  have hsum := entryVolumeRank_binomial_forcing_upper m n hkn F (by linarith : 0 ≤ 3*Y)
    hp0 hp1 hmix
  have hflow := ev.eqn b hb (m+2) (by omega)
  have hindex : (∑ i ∈ Finset.Icc 1 (m+2), (((m+2+1).choose i : ℕ) : ℝ) *
      (moment L b (i-1) (m+2-i)).toReal) =
      ∑ j ∈ range (m+2), (((m+3).choose (j+1) : ℕ) : ℝ)*F j := by
    refine Finset.sum_bij' (fun i _ => i-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      omega
    · intro j _
      omega
    · intro i hi
      have := Finset.mem_Icc.mp hi
      simp only [F, show i-1+1=i by omega, show m+1-(i-1)=m+2-i by omega]
  rw [hindex] at hflow
  have hd := damping (by exact_mod_cast hk : (3:ℝ) ≤ ((m+2:ℕ):ℝ)) hv he
  have hdz := mul_le_mul_of_nonneg_right hd hZ
  have hny := mul_le_mul_of_nonneg_right
    (show ((m+3:ℕ):ℝ) ≤ n+1 by exact_mod_cast (by omega : m+3 ≤ n+1)) (show 0 ≤ Y by linarith)
  change timeDeriv _ _ _ + _ * Z ≤ slopeConstant n * Y
  change timeDeriv _ _ _ + _ * Z = _ at hflow
  unfold slopeConstant
  push_cast at hsum hflow hdz hny ⊢
  linarith only [hsum,hflow,hdz,hny]

private theorem fence {L k : ℕ} {a b : ℝ≥0} {B : ℝ} (hb : Sub L b) (ev : Evolution L)
    (hk : 1 ≤ k) (ha : z L a k ≤ B) (hG : ∀ x ∈ Icc a b, 0 < flowG L x)
    (hneg : ∀ x ∈ Icc a b, z L x k = B → timeDeriv L (fun u => z L u.toNNReal k) x < 0) :
    ∀ x ∈ Icc a b, z L x k ≤ B := by
  let f := fun u : ℝ => z L u.toNNReal k
  let S := Icc (a : ℝ) (b : ℝ)
  have hxab (u : ℝ) (hu : u ∈ S) : u.toNNReal ∈ Icc a b := by
    have hu₀ := a.2.trans hu.1
    exact ⟨by exact_mod_cast (show (a : ℝ) ≤ (u.toNNReal : ℝ) by rw [Real.coe_toNNReal _ hu₀]; exact hu.1),
      by exact_mod_cast (show (u.toNNReal : ℝ) ≤ (b : ℝ) by rw [Real.coe_toNNReal _ hu₀]; exact hu.2)⟩
  have hdiff (u : ℝ) (hu : u ∈ S) : DifferentiableWithinAt ℝ f (Ici 0) u := by
    have hx := hxab u hu
    have hd := ev.diff u.toNNReal ((ENNReal.coe_le_coe.mpr hx.2).trans_lt hb) k (by omega)
    rwa [Real.coe_toNNReal _ (a.2.trans hu.1)] at hd
  have hcont : ContinuousOn f S := fun u hu =>
    (hdiff u hu).continuousWithinAt.mono fun _ hy => a.2.trans hy.1
  let df := fun u => derivWithin f (Ici 0) u
  have hright (u : ℝ) (hu : u ∈ Ico (a : ℝ) (b : ℝ)) :
      HasDerivWithinAt f (df u) (Ici u) u :=
    ((hdiff u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt).mono (Ici_subset_Ici.mpr (a.2.trans hu.1))
  have hstart : f a ≤ B := by simpa only [f, Real.toNNReal_coe] using ha
  have hbounds := image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := df)
    (B := fun _ => B) (B' := fun _ => 0) hcont hright hstart
    (fun _ => hasDerivAt_const _ _) (fun u hu heq => by
      have hx := hxab u ⟨hu.1, hu.2.le⟩
      have hs := hneg u.toNNReal hx heq
      have hsub := (ENNReal.coe_le_coe.mpr hx.2).trans_lt hb
      have hcrit : ENNReal.ofReal (u.toNNReal : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
      rw [timeDeriv_eq (β := (u.toNNReal : ℝ)) _ (NNReal.coe_nonneg _) hcrit] at hs
      have hpos := mul_pos (hG _ hx) (chiReal_pos hcrit)
      have := (div_lt_iff₀ hpos).mp hs
      rw [zero_mul] at this
      rwa [Real.coe_toNNReal _ (a.2.trans hu.1)] at this)
  intro x hx
  simpa [f] using hbounds (x := (x : ℝ)) (show (x : ℝ) ∈ S from hx)

private noncomputable def bound (S D : ℝ) (K' : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 1 D
  | k+1 => bound S D K' k + |K' (k+1)| + 2*S*bound S D K' k + 1

private theorem bound_pos {S D : ℝ} (K' : ℕ → ℝ) (hS : 0 ≤ S) (k : ℕ) :
    0 < bound S D K' k := by
  induction k with
  | zero => exact zero_lt_one.trans_le (le_max_left _ _)
  | succ k ih => rw [bound]; positivity

private theorem bound_mono {S D : ℝ} (K' : ℕ → ℝ) (hS : 0 ≤ S) :
    Monotone (bound S D K') := by
  apply monotone_nat_of_le_succ
  intro k
  have hp := bound_pos (D := D) K' hS k
  change _ ≤ bound S D K' k + _ + 2*S*bound S D K' k + 1
  linarith [abs_nonneg (K' (k+1)), mul_nonneg (by linarith : 0 ≤ 2*S) hp.le]

private theorem stopped_bounds {L n : ℕ} {a b : ℝ≥0} {D : ℝ} {K' : ℕ → ℝ}
    (hb : Sub L b) (ev : Evolution L) (hG : ∀ x ∈ Icc a b, 0 < flowG L x)
    (hentry : ∀ k, 1 ≤ k → z L a k ≤ K' k)
    (hlow : ∀ x ∈ Icc a b, ∀ k, 3 ≤ k → k ≤ 6 → z L x k ≤ D)
    (hs : ∀ x ∈ Icc a b, ∀ k, 3 ≤ k → k ≤ n →
      timeDeriv L (fun u => z L u.toNNReal k) x + ((k:ℝ)-2)/2 * z L x k ≤
        slopeConstant n * z L x (k-1)) (k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) :
    ∀ x ∈ Icc a b, z L x k ≤ bound (slopeConstant n) D K' k := by
  have hS : 0 ≤ slopeConstant n := by unfold slopeConstant; positivity
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hl : k+1 ≤ 6
    · intro x hx
      exact (hlow x hx _ hk hl).trans ((le_max_right 1 D).trans
        (bound_mono K' hS (Nat.zero_le (k+1))))
    have ih' := ih (by omega) (by omega)
    let B := bound (slopeConstant n) D K' k
    have hB : 0 < B := bound_pos K' hS k
    have hstart := hentry (k+1) (by omega)
    apply fence hb ev (by omega)
    · rw [bound]
      change _ ≤ B + _ + 2 * slopeConstant n * B + 1
      linarith [le_abs_self (K' (k+1)), mul_nonneg (by linarith : 0 ≤ 2*slopeConstant n) hB.le]
    · exact hG
    · intro x hx heq
      have h := hs x hx _ hk hkn
      rw [heq, Nat.add_one_sub_one] at h
      have hprev := mul_le_mul_of_nonneg_left (ih' x hx) hS
      change _ ≤ slopeConstant n * B at hprev
      have hpos := bound_pos (D := D) K' hS (k+1)
      have hcoeff : (1:ℝ)/2 ≤ (((k+1:ℕ):ℝ)-2)/2 := by
        have hcast : (3:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast hk
        linarith
      have hprod := mul_le_mul_of_nonneg_right hcoeff hpos.le
      have hbnd : bound (slopeConstant n) D K' (k+1) = B + |K' (k+1)| + 2*slopeConstant n*B+1 := rfl
      linarith only [h,hprev,hprod,hbnd,hB,abs_nonneg (K' (k+1))]

private theorem tolerance (A : ℝ) : ∃ η > (0 : ℝ), ∀ d ∈ Set.Ioc 0 η,
    A * d^(1/5:ℝ) ≤ 1/16 ∧ A*d ≤ 1 ∧ 10*d ≤ 1/16 := by
  have hp : ContinuousAt (fun d : ℝ => A * d^(1/5:ℝ)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by norm_num)))
  have hp' : Tendsto (fun d : ℝ => A * d^(1/5:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1/5:ℝ) ≠ 0)] using hp.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hlin (a : ℝ) : Tendsto (fun d : ℝ => a*d) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun d : ℝ => a*d) 0 := continuousAt_const.mul continuousAt_id
    simpa only [mul_zero] using hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have h : {d : ℝ | A * d^(1/5:ℝ) ≤ 1/16 ∧ A*d ≤ 1 ∧ 10*d ≤ 1/16} ∈ 𝓝[>] 0 := by
    filter_upwards [hp'.eventually_le_const (by norm_num : (0:ℝ)<1/16),
      (hlin A).eventually_le_const zero_lt_one,
      (hlin 10).eventually_le_const (by norm_num : (0:ℝ)<1/16)] with d h1 h2 h3
    exact ⟨h1,h2,h3⟩
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp h

end Auxiliary74

open Auxiliary74

/-- Interpolate the mixed pair moments and induct from bounded entry data. -/
theorem stopped_volume_moment_final_induction_of_inputs
    (h_stopped_refined_pair_volume_moment_bound : ∀
    (n : ℕ)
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
        let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
        E βs (fun A _ => finLift (fun F => if 2 < attachRate L βs 1 F then 1 else 0) A) ≤ 2 * eta1 L βs ∧
        ∀ (i j : ℕ), i < n → j ≤ 1 →
          moment βt i j ≤ ENNReal.ofReal ((1 + C * err) * z βt (i + 1) + C * d) ∧
          moment βt i j ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * z βt (i + 1) + C * d))
    (h_normalized_volume_moment_evolution : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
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
    (h_stopped_low_normalized_volume_moments : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 3 ≤ k → k ≤ 6 → z βt k ≤ C)
    (h_stopped_scale_window : ∀
    (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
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
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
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
      ∀ k : ℕ, 3 ≤ k → k ≤ n →
        (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = k - 1 →
          moment βt i j ≤ max (moment βt (k - 2) 1) (moment βt 1 (k - 2))) ∧
        timeDeriv L (fun b : ℝ => z b.toNNReal k) βt + ((k : ℝ) - 2) / 2 * z βt k ≤
          C * z βt (k - 1) ∧
        z βt k ≤ C := by
  obtain ⟨A, hA, La, hpair⟩ := h_stopped_refined_pair_volume_moment_bound n δ M c₀ K K' hc₀ hc₀1
  obtain ⟨D, hD, Ld, hlow⟩ := h_stopped_low_normalized_volume_moments δ M c₀ K K' hc₀ hc₀1
  let W := 10 * ((n:ℝ)+1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨c,hc,Ct,hCt,Cw,_,Ca,_,Lw,hwin⟩ := h_stopped_scale_window W 1 hW
    (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨η,hη,hsmall⟩ := tolerance A
  obtain ⟨Lj,hj⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp tendsto_log_rangeCount (Ct/η+1))
  let S := slopeConstant n
  have hS : 0 < S := by dsimp [S,slopeConstant]; positivity
  refine ⟨max S (bound S D K' n), hS.trans_le (le_max_left _ _),
    max 1 (max La (max Ld (max Lw Lj))), ?_⟩
  intro L hL T H b hb ht hT
  have hL1 : 1 ≤ L := by omega
  have ev0 := h_normalized_volume_moment_evolution L hL1
  have ev : Evolution L := ⟨fun x hx k hk => (ev0 x hx k hk).1,
    fun x hx k hk => (ev0 x hx k hk).2.1, fun x hx k hk => (ev0 x hx k hk).2.2⟩
  obtain ⟨a, hab, ha⟩ := entry_exists ev hb ht
  have hentry := H.2 a ((ENNReal.coe_le_coe.mpr hab).trans_lt hb)
    (show entryS0 L/2 ≤ flowTime L a by rw [ha,entryS0]; nlinarith [sq_nonneg (entryR L)]) ha.le
  have hw := hwin L (by omega) T H
  have hl := hlow L (by omega) T H
  have hp := hpair L (by omega) T H
  have hlog := hj L (by omega)
  have hh : 0 ≤ entryS0 L := sq_nonneg _
  have hsub (x : ℝ≥0) (hx : x ∈ Set.Icc a b) : (x : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hx.2).trans_lt hb
  have htime (x : ℝ≥0) (hx : x ∈ Set.Icc a b) :
      entryS0 L ≤ flowTime L x ∧ flowTime L x ≤ T :=
    ⟨ha ▸ time_mono hx.1 (susceptibility_lt_top (hsub x hx)).ne,
      (time_mono hx.2 (susceptibility_lt_top hb).ne).trans hT⟩
  have hlocal (x : ℝ≥0) (hx : x ∈ Set.Icc a b) :
      0 < flowG L x ∧ ∀ k : ℕ, 3 ≤ k → k ≤ n →
      timeDeriv L (fun u : ℝ => Auxiliary74.z L u.toNNReal k) x + ((k:ℝ)-2)/2 * Auxiliary74.z L x k ≤
        S * Auxiliary74.z L x (k-1) := by
    obtain ⟨hstart,hend⟩ := htime x hx
    have hsubx := hsub x hx
    have hstop := hw.2.2 x hsubx (by linarith) hend
    let d := flowLambda L x
    have hd : 0 < d := flowLambda_pos hL1 (by linarith [hstop.1]) (by simpa using hsubx)
    have hbig : Ct/η ≤ flowTime L x := by
      rw [entryS0_eq] at hstart
      nlinarith [sq_nonneg (Real.log (rangeCount L)), div_pos hCt hη]
    have hde : d ≤ η := by
      have h1 := (le_div_iff₀ hd).mp hstop.2.2.1
      have h2 := mul_le_mul_of_nonneg_right hbig hd.le
      have h3 : (Ct/η)*d ≤ Ct := h2.trans h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h3
      exact le_of_mul_le_mul_left h3 hCt
    obtain ⟨he,herr,hdv⟩ := hsmall d ⟨hd,hde⟩
    have hg := hstop.2.2.2.1
    have hpost := hw.2.1 x hsubx hstart hend
    obtain ⟨xs,_,_,hxs⟩ := hpost.2.2.2.2
    have hmark := (hp x hsubx hstart hend xs hxs).2
    refine ⟨lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hd _)) hg, ?_⟩
    intro k hk hkn
    apply slope hsubx ev he herr _ _ k hk hkn
    · have hv := hpost.2.1
      change _ ≤ 10*d at hv
      linarith [neg_le_abs (vRate L x),abs_nonneg (gRate L x),abs_nonneg (uRate L x)]
    · intro i j hi hj
      have h := (hmark i j hi hj).2
      have hpos := z_nonneg hsubx (i+1)
      have hpow := Real.rpow_nonneg hd.le (1/5:ℝ)
      have hreal : 0 ≤ (1 + A * d ^ (1/5:ℝ)) * Auxiliary74.z L x (i+1) + A*d := by positivity
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hreal)
  intro Site z E moment k hk hkn
  have hxb : b ∈ Set.Icc a b := ⟨hab,le_rfl⟩
  refine ⟨?_, ((hlocal b hxb).2 k hk hkn).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (z_nonneg hb _)), ?_⟩
  · intro i j hi hj hij
    obtain ⟨u,rfl⟩ : ∃ u, i = u+1 := ⟨i-1, by omega⟩
    obtain ⟨v,rfl⟩ : ∃ v, j = v+1 := ⟨j-1, by omega⟩
    exact (mixed_le hb u v).trans ((show u+v+1=k-2 by omega) ▸ le_max_left _ _)
  · have hz := stopped_bounds hb ev (fun x hx => (hlocal x hx).1)
      hentry.2.2.2.2.2.2.2
      (fun x hx => hl x (hsub x hx) (htime x hx).1 (htime x hx).2)
      (fun x hx => (hlocal x hx).2) k hk hkn b hxb
    exact hz.trans ((bound_mono K' hS.le hkn).trans (le_max_right _ _))

end Z6

end
