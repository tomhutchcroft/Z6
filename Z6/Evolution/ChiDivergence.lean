module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Model.CriticalFinite
import PercLib.Percolation.Bond.Intensity

/-!
# Divergence of susceptibility at the critical intensity

The finite-volume reciprocal bound is passed to the lattice limit before the critical endpoint is
approached.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary39

private theorem critical_pos (L : ℕ) (hL : 1 ≤ L) :
    0 < (criticalIntensity L).toReal := by
  open PercLib.Percolation.Bond in
  have hrow : ∀ v : Fin 6 → ℤ,
      rowSum (fun e => (Bridge.boxKernel L e : ℝ≥0∞)) v ≤ 1 := by
    intro v
    classical
    rw [rowSum_def]
    have hs : Summable (fun w : Fin 6 → ℤ => interaction L (w - v)) :=
      (Equiv.subRight v).summable_iff.mpr (Bridge.summable_interaction L)
    calc
      (∑' w : Fin 6 → ℤ, if w = v then 0 else (Bridge.boxKernel L s(v, w) : ℝ≥0∞))
          ≤ ∑' w : Fin 6 → ℤ, ENNReal.ofReal (interaction L (w - v)) :=
            tsum_le_tsum fun w => by
              split_ifs <;> simp [← ENNReal.ofReal_coe_nnreal, Bridge.coe_boxKernel_mk]
      _ = ENNReal.ofReal (∑' w : Fin 6 → ℤ, interaction L (w - v)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun w => Bridge.interaction_nonneg L _) hs).symm
      _ = 1 := by
        have ht : (∑' w : Fin 6 → ℤ, interaction L (w - v)) =
            ∑' w : Fin 6 → ℤ, interaction L w := (Equiv.subRight v).tsum_eq _
        rw [ht, Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  have hχ : susceptibility L (1 / 2 : ℝ≥0) < ⊤ := by
    rw [Bridge.susceptibility_eq_chi]
    exact PercLib.Percolation.Bond.chi_intensity_lt_top (Bridge.boxKernel L) 1 hrow
      (1 / 2) (by norm_num) 0
  have hle : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ criticalIntensity L := by
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤
      ⨆ (β : ℝ≥0) (_ : susceptibility L β < ⊤), (β : ℝ≥0∞)
    exact le_iSup₂ (f := fun (β : ℝ≥0) (_ : susceptibility L β < ⊤) =>
      (β : ℝ≥0∞)) (1 / 2) hχ
  have hpos : 0 < criticalIntensity L := lt_of_lt_of_le (by norm_num) hle
  exact ENNReal.toReal_pos hpos.ne' (criticalIntensity_lt_top L hL).ne

private theorem susceptibility_top_above_critical (L : ℕ) {c : ℝ}
    (hc : criticalIntensity L < ENNReal.ofReal c) :
    susceptibility L c.toNNReal = ⊤ := by
  by_contra h
  have hfinite : susceptibility L c.toNNReal < ⊤ := lt_top_iff_ne_top.mpr h
  have hle : (c.toNNReal : ℝ≥0∞) ≤ criticalIntensity L := by
    change (c.toNNReal : ℝ≥0∞) ≤
      ⨆ (β : ℝ≥0) (_ : susceptibility L β < ⊤), (β : ℝ≥0∞)
    exact le_iSup₂ (f := fun (β : ℝ≥0) (_ : susceptibility L β < ⊤) =>
      (β : ℝ≥0∞)) (c.toNNReal) hfinite
  have heq : (c.toNNReal : ℝ≥0∞) = ENNReal.ofReal c := rfl
  exact (not_le.mpr hc) (heq ▸ hle)

private theorem reciprocal_le_before_top
    (f : ℕ → ℝ → ℝ) (χ : ℝ → ℝ≥0∞)
    (hpos : ∀ n b, 0 ≤ b → 1 ≤ f n b)
    (hmono : ∀ n, MonotoneOn (fun b => 1 / f n b + b) (Set.Ici 0))
    (hlim : ∀ b, 0 ≤ b → Tendsto (fun n => ENNReal.ofReal (f n b)) atTop (𝓝 (χ b)))
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : χ c = ⊤) :
    (χ b)⁻¹ ≤ ENNReal.ofReal (c - b) := by
  have hpoint (n : ℕ) : 1 / f n b ≤ 1 / f n c + (c - b) := by
    have h := hmono n hb (hb.trans hbc) hbc
    dsimp at h
    linarith
  have hpoint' (n : ℕ) :
      (ENNReal.ofReal (f n b))⁻¹ ≤
        (ENNReal.ofReal (f n c))⁻¹ + ENNReal.ofReal (c - b) := by
    have hp := hpos n b hb
    have hq := hpos n c (hb.trans hbc)
    rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < f n b),
      ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < f n c)]
    rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr hbc)]
    exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hpoint n)
  have hb_lim := hlim b hb
  have hc_lim := hlim c (hb.trans hbc)
  have hb_inv : Tendsto (fun n => (ENNReal.ofReal (f n b))⁻¹) atTop (𝓝 (χ b)⁻¹) :=
    tendsto_inv_iff.mpr hb_lim
  have hc_inv : Tendsto (fun n => (ENNReal.ofReal (f n c))⁻¹) atTop (𝓝 (χ c)⁻¹) :=
    tendsto_inv_iff.mpr hc_lim
  have hsum : Tendsto (fun n => (ENNReal.ofReal (f n c))⁻¹ + ENNReal.ofReal (c - b))
      atTop (𝓝 ((χ c)⁻¹ + ENNReal.ofReal (c - b))) :=
    hc_inv.add tendsto_const_nhds
  have h := le_of_tendsto_of_tendsto' hb_inv hsum hpoint'
  simpa [hc] using h

private theorem reciprocal_real_le_critical
    (L : ℕ) (hfinite : criticalIntensity L < ⊤)
    (f : ℕ → ℝ → ℝ)
    (hpos : ∀ n b, 0 ≤ b → 1 ≤ f n b)
    (hmono : ∀ n, MonotoneOn (fun b => 1 / f n b + b) (Set.Ici 0))
    (hlim : ∀ b, 0 ≤ b → Tendsto (fun n => ENNReal.ofReal (f n b)) atTop
      (𝓝 (susceptibility L b.toNNReal)))
    {b : ℝ} (hb : 0 ≤ b) (hbc : b ≤ (criticalIntensity L).toReal) :
    ((susceptibility L b.toNNReal)⁻¹).toReal ≤ (criticalIntensity L).toReal - b := by
  have hcrit0 : 0 ≤ (criticalIntensity L).toReal := ENNReal.toReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  have htop : susceptibility L ((criticalIntensity L).toReal + ε).toNNReal = ⊤ := by
    apply susceptibility_top_above_critical L
    calc
      criticalIntensity L = ENNReal.ofReal (criticalIntensity L).toReal :=
        (ENNReal.ofReal_toReal hfinite.ne).symm
      _ < ENNReal.ofReal ((criticalIntensity L).toReal + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hcrit0).mpr (by linarith)
  have h := reciprocal_le_before_top f (fun t => susceptibility L t.toNNReal)
    hpos hmono hlim hb (by linarith : b ≤ (criticalIntensity L).toReal + ε) htop
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ (criticalIntensity L).toReal + ε - b)] at hr
  linarith

private theorem susceptibility_critical_eq_top
    (L : ℕ) (hfinite : criticalIntensity L < ⊤)
    (f : ℕ → ℝ → ℝ)
    (hpos : ∀ n b, 0 ≤ b → 1 ≤ f n b)
    (hmono : ∀ n, MonotoneOn (fun b => 1 / f n b + b) (Set.Ici 0))
    (hlim : ∀ b, 0 ≤ b → Tendsto (fun n => ENNReal.ofReal (f n b)) atTop
      (𝓝 (susceptibility L b.toNNReal))) :
    susceptibility L (criticalIntensity L).toNNReal = ⊤ := by
  have heq : ((criticalIntensity L).toReal).toNNReal = (criticalIntensity L).toNNReal :=
    ENNReal.toNNReal_toReal_eq _
  rw [← heq]
  by_contra hχ
  have hrec := reciprocal_real_le_critical L hfinite f hpos hmono hlim
    ENNReal.toReal_nonneg (le_refl _) 
  have hχpos : 0 < susceptibility L ((criticalIntensity L).toReal).toNNReal :=
    zero_lt_one.trans_le (one_le_susceptibility L _)
  have hinvpos : 0 < ((susceptibility L ((criticalIntensity L).toReal).toNNReal)⁻¹).toReal :=
    ENNReal.toReal_pos ((ENNReal.inv_ne_zero).mpr hχ)
      ((ENNReal.inv_ne_top).mpr hχpos.ne')
  linarith

end Auxiliary39

/-- Divergence of susceptibility at the critical intensity, conditional on the finite-volume
first-derivative tree bound. -/
theorem chi_divergence_of_inputs
    (h_finite_volume_tree_bound : ∀ (L : ℕ),
      let box : ℕ → Finset (Fin 6 → ℤ) := fun n =>
        Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      let τn : ℕ → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ := fun n x y b =>
        (percolationMeasure L b.toNNReal {ω | y ∈ cluster (cfg n ω) x}).toReal
      let χn : ℕ → (Fin 6 → ℤ) → ℝ → ℝ := fun n x b => ∑ y ∈ box n, τn n x y b
      let fn : ℕ → ℝ → ℝ := fun n b => ⨆ x : box n, χn n x b
      (∀ n, ∀ x ∈ box n, ∀ y ∈ box n, ∃ d : ℝ → ℝ, ContinuousOn d (Set.Ici 0) ∧
        ∀ b, 0 ≤ b → HasDerivWithinAt (τn n x y) (d b) (Set.Ici 0) b ∧
          d b ≤ ∑ u ∈ box n, ∑ v ∈ box n,
            τn n x u b * interaction L (v - u) * τn n v y b) ∧
      (∀ n, ∀ x ∈ box n, ∀ b, 0 ≤ b →
        derivWithin (χn n x) (Set.Ici 0) b ≤ fn n b * χn n x b ∧
          fn n b * χn n x b ≤ fn n b ^ 2) ∧
      (∀ n, ∀ b, 0 ≤ b → 1 ≤ fn n b) ∧
      (∀ n, MonotoneOn (fun b => 1 / fn n b + b) (Set.Ici 0)) ∧
      (∀ b, 0 ≤ b → Monotone (fun n => fn n b) ∧
        Tendsto (fun n => ENNReal.ofReal (fn n b)) atTop (𝓝 (susceptibility L b.toNNReal))))
    {L : ℕ} (hL : 1 ≤ L) :
    (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      (criticalIntensity L - β)⁻¹ ≤ susceptibility L β) ∧
    susceptibility L (criticalIntensity L).toNNReal = ⊤ ∧
    Tendsto (chiReal L) (𝓝[<] (criticalIntensity L).toReal) atTop := by
  let box : ℕ → Finset (Fin 6 → ℤ) := fun n =>
    Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
  let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
    open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
  let τn : ℕ → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ := fun n x y b =>
    (percolationMeasure L b.toNNReal {ω | y ∈ cluster (cfg n ω) x}).toReal
  let χn : ℕ → (Fin 6 → ℤ) → ℝ → ℝ := fun n x b => ∑ y ∈ box n, τn n x y b
  let fn : ℕ → ℝ → ℝ := fun n b => ⨆ x : box n, χn n x b
  obtain ⟨_, _, hpos, hmono, hlim₀⟩ := h_finite_volume_tree_bound L
  have hlim : ∀ b, 0 ≤ b → Tendsto (fun n => ENNReal.ofReal (fn n b)) atTop
      (𝓝 (susceptibility L b.toNNReal)) := fun b hb => (hlim₀ b hb).2
  have hfinite := criticalIntensity_lt_top L hL
  have hbound : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      (criticalIntensity L - β)⁻¹ ≤ susceptibility L β := by
    intro β hβ
    have hb : (β : ℝ) ≤ (criticalIntensity L).toReal := by
      simpa using ENNReal.toReal_mono hfinite.ne hβ.le
    have hrec := Auxiliary39.reciprocal_real_le_critical L hfinite fn hpos hmono hlim β.2 hb
    have hrecβ : ((susceptibility L β)⁻¹).toReal ≤
        (criticalIntensity L).toReal - (β : ℝ) := by
      convert hrec using 1
      · exact congrArg (fun x : ℝ≥0∞ => x⁻¹.toReal)
          (congrArg (susceptibility L) (Real.toNNReal_coe (r := β)).symm)
      · rfl
    have hχpos : 0 < susceptibility L β :=
      zero_lt_one.trans_le (one_le_susceptibility L β)
    have hinvfinite : (susceptibility L β)⁻¹ ≠ ⊤ :=
      (ENNReal.inv_ne_top).mpr hχpos.ne'
    have hrec' : (susceptibility L β)⁻¹ ≤
        ENNReal.ofReal ((criticalIntensity L).toReal - (β : ℝ)) := by
      calc
        (susceptibility L β)⁻¹ = ENNReal.ofReal ((susceptibility L β)⁻¹).toReal :=
          (ENNReal.ofReal_toReal hinvfinite).symm
        _ ≤ ENNReal.ofReal ((criticalIntensity L).toReal - (β : ℝ)) :=
          ENNReal.ofReal_le_ofReal hrecβ
    have hgap : ENNReal.ofReal ((criticalIntensity L).toReal - (β : ℝ)) =
        criticalIntensity L - β := by
      calc
        ENNReal.ofReal ((criticalIntensity L).toReal - (β : ℝ)) =
            ENNReal.ofReal (criticalIntensity L).toReal - ENNReal.ofReal (β : ℝ) :=
          ENNReal.ofReal_sub _ β.property
        _ = criticalIntensity L - β := by
          rw [ENNReal.ofReal_toReal hfinite.ne]
          simp
    rw [hgap] at hrec'
    simpa only [inv_inv] using (ENNReal.inv_le_inv).mpr hrec'
  refine ⟨hbound, Auxiliary39.susceptibility_critical_eq_top L hfinite fn hpos hmono hlim, ?_⟩
  have hdiff : Tendsto (fun b : ℝ => (criticalIntensity L).toReal - b)
      (𝓝[<] (criticalIntensity L).toReal) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun b : ℝ => (criticalIntensity L).toReal - b)
          (𝓝[<] (criticalIntensity L).toReal)
          (𝓝 ((criticalIntensity L).toReal - (criticalIntensity L).toReal)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left inf_le_left
      simpa using ht
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact sub_pos.mpr hb
  have hinv : Tendsto (fun b : ℝ => ((criticalIntensity L).toReal - b)⁻¹)
      (𝓝[<] (criticalIntensity L).toReal) atTop :=
    tendsto_inv_nhdsGT_zero.comp hdiff
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [Ioo_mem_nhdsLT (Auxiliary39.critical_pos L hL)] with b hb
  have hβ : (b.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    change ENNReal.ofReal b < criticalIntensity L
    calc
      ENNReal.ofReal b < ENNReal.ofReal (criticalIntensity L).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.1.le).mpr hb.2
      _ = criticalIntensity L := ENNReal.ofReal_toReal hfinite.ne
  have hχfinite := susceptibility_lt_top hβ
  have hr := ENNReal.toReal_mono hχfinite.ne (hbound b.toNNReal hβ)
  have hgap : criticalIntensity L - (b.toNNReal : ℝ≥0∞) =
      ENNReal.ofReal ((criticalIntensity L).toReal - b) := by
    rw [ENNReal.ofReal_sub _ hb.1.le, ENNReal.ofReal_toReal hfinite.ne]
    rfl
  rw [hgap, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hb.2)] at hr
  simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hb.2.le)),
    chiReal, Real.toNNReal_of_nonneg hb.1.le] using hr

end Z6

end
