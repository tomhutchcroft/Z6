module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClosingCycleWithShapeWeightBoundOnHistoryAux
import all Z6.Proofs.ClosingCycleWithShapeWeightBoundOnHistoryAux2
import all Z6.Proofs.ClosingCycleWithShapeWeightBoundOnHistoryAux3
import Z6.Proofs.ClosingCycleWithShapeWeightBoundOnHistoryAux4
import all Z6.Proofs.ClosingCycleWithShapeWeightBoundOnHistoryAux8
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Foundations.Brackets
import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.CycleLongStretchSmallPieceMassAux
import Z6.Proofs.ClusterGraphTruncationBoundsAux2
import all Z6.Proofs.CappedClosingCycleTraceBound

/-!
# Closing-cycle estimate on a coarse history

The trace estimate uses the dominated even mark at the root. The two boundary contacts are treated
together at an unmarked position.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory

open Auxiliary2986.CappedClosingCycleTraceBound
private theorem small_parameters {C c γ : ℝ} (hc : 0 < c) (hC : 0 < C) (hγ : 0 < γ) :
    ∃ j₀ > (0 : ℝ), ∀ j : ℝ, 0 < j → j < j₀ → ∀ l : ℝ, 0 < l → l ≤ C*j →
    j ≤ (16:ℝ)⁻¹ ∧ j ≤ (C^2)⁻¹ ∧ l ≤ 1 ∧ c⁻¹ ≤ (l ^ (-(2*γ)))^3 := by
  let a := max c⁻¹ 1
  have ha : 1 ≤ a := le_max_right _ _
  have ha' := zero_lt_one.trans_le ha
  let b := a ^ (-(1/(2*γ)))
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by simp; positivity)
  refine ⟨min (min (16:ℝ)⁻¹ (C^2)⁻¹) (b/C), by positivity, ?_⟩
  intro j _ hj l hl hu
  obtain ⟨hj₁,hj₂⟩ := le_min_iff.mp hj.le
  have hle : l ≤ b := hu.trans (by rw [mul_comm]; exact (le_div_iff₀ hC).mp hj₂)
  have hp : a ≤ l ^ (-(2*γ)) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos hl hle (by linarith : -(2*γ) ≤ 0))
    unfold b
    rw [← Real.rpow_mul ha'.le, show -(1/(2*γ)) * -(2*γ) = 1 by field_simp, Real.rpow_one]
  exact ⟨(le_min_iff.mp hj₁).1,(le_min_iff.mp hj₁).2,hle.trans hb1,
    ((le_max_left _ _).trans hp).trans (le_self_pow₀ (ha.trans hp) (by decide))⟩

theorem from_history
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    ∃ d : ℕ → ℝ, (∀ (R' : ℕ), 2700 ≤ R' → Even R' → 0 < d R') ∧
    ∀ M : ℝ, ∃ Clead > (0 : ℝ), ∀ (R : ℕ) [NeZero R], 2700 ≤ R → Even R →
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
            ENNReal.ofReal (Cmom k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
        (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                  ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
            ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
            (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
          let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
          let S := closingCycleFunctional L β R (fun A => ENNReal.ofReal (Φ A))
          E ≤ ENNReal.ofReal Clead ∧ S < ⊤ ∧
          S.toReal / cycleUnitU L β R ≤
            2 * E.toReal * cycleConst (R - 3) + C * j ^ d R := by
  let γ := fun m : ℕ => (1:ℝ) / (120000 * ((2*m+1:ℕ):ℝ))
  have hγ (m : ℕ) : 0 < γ m := by unfold γ; positivity
  have hγ' (m : ℕ) : γ m ≤ 1/1000 := by
    unfold γ
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let c := fun m => γ m / 128
  have hc (m : ℕ) (_ : 2700 ≤ 2*m) : 0 < c m := div_pos (hγ m) (by norm_num)
  let d := fun R : ℕ => min (0.000002 : ℝ) (c (R / 2)) / 4
  have hd (R : ℕ) (hR : 2700 ≤ R) (he : Even R) : 0 < d R := by
    have hm : 2700 ≤ 2 * (R / 2) := by rwa [Nat.mul_div_cancel' (even_iff_two_dvd.mp he)]
    exact div_pos (lt_min (by norm_num) (hc _ hm)) (by norm_num)
  let Clead := 1 + ∑ k ∈ Finset.range 6, |Cmom k|
  have hlead : 0 < Clead := by unfold Clead; positivity
  have hdom (k : ℕ) (hk : k ≤ 5) : Cmom k ≤ Clead :=
    (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun i => |Cmom i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨d, hd, fun M => ⟨Clead, hlead, ?_⟩⟩
  intro R _ hR he
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
  have : NeZero m := ⟨by omega⟩
  have hd' := hd _ hR he
  have hdt : 4 * d (2 * m) ≤ 0.000002 := by
    simp only [d, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    linarith only [min_le_left (0.000002 : ℝ) (c m)]
  have hdc : 4 * d (2 * m) ≤ c m := by
    simp only [d, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    linarith only [min_le_right (0.000002 : ℝ) (c m)]
  obtain ⟨J₁, hJ₁, K₁, hK₁, C₁, hC₁, j₁, hj₁, trace⟩ :=
    Trace.aux35_history m K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom
  obtain ⟨Js, _, Cs, hCs, sm⟩ := small_error_of_seed @seeded m (by omega) (γ m) (hγ m) (hγ' m)
    K₀ c₀ C₀ M hK₀ hc₀ hC₀ Cmom Cpiv
  have hbudget : 30 * ((2*m+1:ℕ):ℝ) * (2*γ m) ≤ 1/2000 := by
    unfold γ
    have hp : 0 < ((2*m+1:ℕ):ℝ) := by positivity
    exact le_of_eq (by field_simp; ring)
  obtain ⟨Jb,Cb,hCb,bd⟩ := boundary_history m (by omega) (2*γ m) c₀ C₀
    (by have := hγ m; positivity) hc₀ hC₀ hbudget Cmom
  let J₂ := max Js Jb
  let C₂ := Cs + Cb * C₀ ^ (1/1000:ℝ)
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  obtain ⟨j₂, hj₂, hsmall⟩ := small_parameters hc₀ hC₀ (hγ m)
  obtain ⟨Jt, hJt, Ct, hCt, bound⟩ := tail (2 * m) (by omega) (d (2 * m)) hd'
    K₀ c₀ C₀ M hK₀ hc₀ hC₀ Cmom Cpiv
  let J := max J₁ (max J₂ Jt)
  refine ⟨J, hJ₁.trans (le_max_left _ _), K₁, hK₁,
    C₁ + Ct + 2 * C₂, by positivity,
    min j₁ j₂, ⟨lt_min hj₁.1 hj₂, (min_le_left _ _).trans_lt hj₁.2⟩, ?_⟩
  intro L hL a b j hab hj hj' ht Site S hist _seed βa hβa ha β hβ hs Z Φ hΦ V X
  have hj1 := ((lt_min_iff.mp hj').1.trans hj₁.2).le
  have J1 : J₁ ≤ J := le_max_left _ _
  have J2 : J₂ ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have J3 : Jt ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have ht' := trace L hL a b j hab hj (lt_min_iff.mp hj').1 ht
    (by
      intro y hy
      obtain ⟨l, l', g, g', v, v', _, r, η, _, _, y₁, y₂, ran, _, mom, sc, op, hs', _, bd, _⟩ :=
        hist y hy
      refine ⟨l, l', g, g', v, v', r, η, y₁, y₂, ran, ?_, sc, op, hs', bd⟩
      intro k hk hk'
      obtain ⟨f, u, w, _⟩ := mom k hk (hk'.trans J1)
      exact ⟨f, u, w⟩)
    βa hβa ha β hβ hs
  obtain ⟨hl, hl', hg, _, v, v', hM, _, _, p, pq, hb', hb2, _, clk, mom, _, _, _, _, _,
    tr, piv, cut, exp⟩ := hist β hβ
  have hsJ : Js ≤ J := (le_max_left _ _).trans J2
  have hbJ : Jb ≤ J := (le_max_right _ _).trans J2
  have hpos := (mul_pos hc₀ hj).trans_le hl
  obtain ⟨hj16,hjC,hl1,hcb⟩ := hsmall j hj (lt_min_iff.mp hj').2 _ hpos hl'
  have htβ := (add_le_add_right hβ.2.2 1).trans ht
  have hclk : (clockScale L β)⁻¹ ≤ j ^ 20 := by
    have hχ := chiReal_pos (L := L) (β := β) (by simpa using hβ.1)
    have hG := hc₀.trans_le hg
    exact (le_add_of_nonneg_right (by unfold entryJ; positivity)).trans clk
  have hsm := sm L hL β hβ.1 j hj hj16 hjC htβ hl hl' hg hM p pq hb'
    (fun k hk hk' => by
      obtain ⟨f, u, _, w⟩ := mom k hk (hk'.trans hsJ)
      exact ⟨f, u, w⟩) tr (fun q hq hq' => piv q hq (hq'.trans hsJ)) exp hclk cut
  have hbd := bd hL hβ.1 hb' hb2 j hj hl hl1 hg (Auxiliary1033.scales hL hβ.1).2 v v' hcb p pq tr
    (fun k hk hk' => (mom k hk (hk'.trans hbJ)).2.1)
  have htail := bound L hL β hβ.1 j hj hj1 ((add_le_add_right hβ.2.2 _).trans ht)
    hl hg hM p pq hb' (fun k hk hk' => by
      obtain ⟨f, u, _, w⟩ := mom k hk (hk'.trans J3)
      exact ⟨f, u, w⟩) tr (fun q hq hq' => piv q hq (hq'.trans J3)) exp
  have hv : V ≤ ENNReal.ofReal Clead := moments hβ.1
    (fun k hk hk' => (mom k hk (hk'.trans (hJt.trans J3))).2.1.trans (hdom _ hk'))
    ((mom 2 (by decide) ((by decide : 2 ≤ 5).trans (hJt.trans J3))).2.2.2.trans
      (ENNReal.ofReal_le_ofReal (hdom 2 (by decide)))) Φ hΦ
  let g := ContactGraph.cycle m
  let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
  let marks := markVector [root, root]
  have hs' := hsm.trans (mul_le_mul_of_nonneg_right (show Cs ≤ C₂ from
    le_add_of_nonneg_right (by positivity)) (by positivity))
  have hb'' : boundaryError L β g root marks (2*γ m) ≤ C₂ * j ^ c m := by
    refine (hbd root).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hpos.le hl' (by norm_num : (0:ℝ) ≤ 1/1000)) hCb.le).trans ?_)
    rw [Real.mul_rpow hC₀.le hj.le, ← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left hCs.le)
      (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by unfold c; linarith [hγ' m]))
      (by positivity) hC₂.le
  refine ⟨hv, combine (m := m) hβ.1 hj hj1 (hc₀.trans_le hg)
    ((mul_pos hc₀ hj).trans_le hl) hd' hdt hdc hC₁ hC₂ hCt _ hs' hb''
    (fun x hx => htail _ ((admissible hβ.1).2.1 x hx)) Φ hΦ ?_⟩
  intro Λ hΛ F
  have hb := hβ.1
  have hE := hv.trans_lt ENNReal.ofReal_lt_top
  have hΛ' := zero_lt_one.trans_le hΛ
  let cap := fun A => min (Φ A) (Λ * Z A ^ 2)
  let f := fun A => ENNReal.ofReal (cap A / Λ)
  have hf (A) : f A ≤ ENNReal.ofReal (Z A ^ 2) := by
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hΛ', mul_comm]
    exact min_le_right _ _
  have hshift (A) (t : Fin 6 → ℤ) : f (t +ᵥ A) = f A := by
    obtain ⟨hz, hs⟩ := shift L β A t
    have hz' : Z (t +ᵥ A) = Z A := hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hΦ
    rcases hΦ with rfl | rfl | rfl <;> simp only [f, cap, hz', hs]
  let a := fun j : Fin m => if j = 0 then 2 else (0 : ℕ)
  have hn : (∑ j, (a j + 0)) = 2 := by simp [a]
  have htr := ht' a (fun _ => 0) ∅ (fun _ _ => 1)
    (by intro j; by_cases h : j = 0 <;> simp [a, h]) (by rw [hn]; decide) (by rw [hn]; omega)
    (by simp) (by simp) (by simp) (by simp) 0 (fun _ _ => 1) le_rfl (by simp) (by simp)
  obtain ⟨hi, _, herr, hpf⟩ := htr 0 f (by simp [a]) (by simpa [a] using hf) hshift
  have hv (x : ℝ) : (∏ j ∈ Finset.univ.erase (0 : Fin m),
      if a j = 0 then (1 : ℝ) else if a j = 1 then x else x + 2 * x ^ 2) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp [a, (Finset.mem_erase.mp hj).1]
  simp only [hv, ite_true, Finset.prod_const_one, mul_one, zero_add] at hi herr
  have hq := cap_mean hb hΛ' Φ cap (fun _ => min_le_left _ _)
  have hmain := profile_integral hR hΛ' hE hq _ _ hi hpf
  have hprod (A : Fin (2 * m) → Finset (Fin 6 → ℤ)) :
      (∏ i : Fin (2 * m), if g.odd i then (1 : ℝ≥0∞)
        else (if Auxiliary170.half i = 0 then f else
          fun B => ENNReal.ofReal (Z B ^ a (Auxiliary170.half i))) (A i)) = f (A root) := by
    refine Eq.trans ?_ (root_prod f A)
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hj : Auxiliary170.half i = 0 <;> simp [hj, a, g]
  simp only [pow_zero, ENNReal.ofReal_one, ENNReal.coe_one, mul_one] at herr
  refine (exposure_scale hb g root hΛ' cap).trans_le ?_
  have hupper := sub_le_iff_le_add'.mp (le_trans (le_abs_self _) herr)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hupper hΛ'.le).trans ?_)
  · congr 5
    funext _ A _ _
    exact (hprod A).symm
  rw [mul_add, mul_left_comm Λ C₁, ← mul_assoc C₁ Λ]
  exact add_le_add_left hmain _
end Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory
end Z6
