module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
public import Z6.Proofs.CycleGeneratorChordBoundAux
public import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
public import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux
public import Z6.Proofs.NormalizedCycleHierarchyAndCrudeBoundsOnHistoryOfInputsAux
public import Z6.Proofs.NormalizedCycleHierarchyAndCrudeBoundsOnHistoryOfInputsAux2
import Z6.Proofs.FixedRankSpatialCycleLawsOnHistoryV2OfInputsAux4
import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux2
import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux3
import Z6.Proofs.ScalarThreeMarkCycleDescentAux
import all Z6.Proofs.ScalarCycleHierarchyOnEntryHistory

/-!
# The normalized cycle hierarchy at one rank and one point of a coarse history

The coefficient perturbations are moved to the error with the crude bounds of Aux and Aux2.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2751
noncomputable section
open Auxiliary2654 Auxiliary2713.FixedRankSpatialCycleLawsOnHistory

/-- The error exponent of the hierarchy. -/
abbrev cexp : ℝ := min (min (Auxiliary2972.κ / 32) (Auxiliary367.kappa / 16)) (1 / 2)

theorem cexp_pos : 0 < cexp :=
  lt_min (lt_min (by norm_num [Auxiliary2972.κ]) (by norm_num [Auxiliary367.kappa])) (by norm_num)

theorem comb {G Q s y w x b S Y W X : ℝ} (hG : G = Q - s * y + w * x) (hQ : |Q| ≤ b)
    (hs : |s| ≤ S) (hy : |y| ≤ Y) (hw : |w| ≤ W) (hx : |x| ≤ X) :
    |G| ≤ b + S * Y + W * X := by
  subst hG
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  · exact (abs_nonneg _).trans hs
  · exact (abs_nonneg _).trans hw

theorem mixed {j a b K D : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hb : b ≤ 1 - a) : K * j * (D * j ^ (-a)) ≤ K * D * j ^ b := by
  have he : j * j ^ (-a) = j ^ (1 - a) := by
    rw [Real.rpow_sub hj, Real.rpow_one, Real.rpow_neg hj.le, div_eq_mul_inv]
  calc K * j * (D * j ^ (-a)) = K * D * (j * j ^ (-a)) := by ring
    _ = K * D * j ^ (1 - a) := by rw [he]
    _ ≤ K * D * j ^ b :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 hb) (mul_nonneg hK hD)

theorem rates {r g v u d C j : ℝ} (hr : 1 ≤ r) (h : |g| + |v| + |u| + |d| ≤ C * j) :
    |r * g + d| + |v| + |u| ≤ r * C * j ∧ |r * g + d| ≤ r * C * j ∧
      |r * g + d + v| ≤ r * C * j ∧ |u| ≤ C * j ∧ |v| ≤ C * j ∧ |2 * u| ≤ 2 * C * j := by
  have h1 : |r * g + d| ≤ r * |g| + |d| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ r)]
  have h2 : |r * g + d + v| ≤ r * |g| + |d| + |v| :=
    (abs_add_le _ _).trans (add_le_add h1 le_rfl)
  have hg := abs_nonneg g
  have hv := abs_nonneg v
  have hu := abs_nonneg u
  have hd := abs_nonneg d
  have hm : r * (|g| + |v| + |u| + |d|) ≤ r * (C * j) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have hx : 0 ≤ (r - 1) * (|v| + |u| + |d|) := mul_nonneg (by linarith) (by positivity)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by linarith, by linarith, ?_⟩
  rw [abs_mul, abs_two]
  linarith

/-- The hierarchy and the crude bounds at one rank `r` and one point of the history. -/
theorem rank_bounds (r : ℕ) [NeZero r] (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
    (M c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) (Cpair : ℝ → ℝ) :
    ∃ J : ℕ, ∃ Csrc > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ} (E : ℝ), Csrc ≤ E →
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      0 < j → j ≤ 1 → C₀ * j ≤ 1 →
      c₀ * j ≤ flowLambda L β → flowLambda L β ≤ C₀ * j → c₀ ≤ flowG L β → flowB L β ≤ M →
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / flowLambda L β| ≤ C₀ * j →
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) →
      lossP L β < ⊤ →
      ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j →
      (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k ∧
        twoPointMoment L β (2*k) + sigmaMoment L β (2*k) ≤ Cmom k * corrLength L β ^ (2*k)) →
      rootBracket L β (fun ω A =>
          ∑' D : {D : Set (Fin 6 → ℤ) // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val *
              (mergeRate L A D.val / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
        ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ)) →
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
          finLift f ((fun a => x + a) '' A) = finLift f A) →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → f A ≤ ENNReal.ofReal (C_f / flowG L β)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set (Fin 6 → ℤ) // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val *
              (mergeRate L A D.val / ENNReal.ofReal (flowG L β * chiReal L β) *
                (finLift f A + finLift (fun A' => finLift (fun D' =>
                  ENNReal.ofReal (contactLoss L β 1 A' D')) D.val) A))) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + Auxiliary2972.κ / 4))) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      let c₂ (x : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
        normalizedCycleSum L x.toNNReal r (markVector [0, i])
      let c₃ (x : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) :=
        normalizedCycleSum L x.toNNReal r (markVector (List.ofFn m))
      let cξ (x : ℝ) (r : ℕ) [NeZero r] := spatialCycleCoeff L x.toNNReal r
      let lam := flowLambda L β
      let θ (r : ℕ) := (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
      |θ r| + |vRate L β| + |uRate L β| ≤ E * j ∧
      (∀ i : Fin r, i ≠ 0 →
        let split (f g : ℝ) := ((i.val : ℝ) + 1) * f + ((r : ℝ) - i.val + 1) * g
        let e := timeDeriv L (fun x => c₂ x r i) β + ((r : ℝ) - 1) * c₂ β r i -
          split (c₂ β (r + 1) i.succ) (c₂ β (r + 1) i.castSucc)
        let eξ := timeDeriv L (fun x => cξ x r i) β + (r : ℝ) * cξ β r i -
          (split (cξ β (r + 1) i.succ) (cξ β (r + 1) i.castSucc) + 2 * c₂ β r i)
        DifferentiableAt ℝ (fun x => c₂ x r i) (β : ℝ) ∧
        DifferentiableAt ℝ (fun x => cξ x r i) (β : ℝ) ∧
        |c₂ β r i| + |cξ β r i| ≤ E * j ^ (-ν) ∧ |e| + |eξ| ≤ E * j ^ cexp) ∧
      ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        let marks := markVector (List.ofFn m)
        let split := ∑ l : Fin r, ∑ V ∈ (Finset.univ.filter (fun z => m z = l)).powerset,
          c₃ β (r + 1) (fun z => if m z < l then (m z).castSucc
            else if l < m z then (m z).succ else if z ∈ V then l.succ else l.castSucc)
        let lower := if Function.Injective m then 0 else
          normalizedCycleSum L β r (fun i => if 0 < marks i then 1 else 0)
        let e := timeDeriv L (fun x => c₃ x r m) β + r * c₃ β r m - (split + lower)
        DifferentiableAt ℝ (fun x => c₃ x r m) (β : ℝ) ∧
        |c₃ β r m| ≤ E * j ^ (-ν) ∧ |e| ≤ E * j ^ cexp := by
  obtain ⟨a, ha, haν, ha4⟩ : ∃ a : ℝ, 0 < a ∧ 2 * a ≤ ν ∧ 2 * a ≤ 1 / 4 :=
    ⟨min ν (1/4) / 2, div_pos (lt_min hν (by norm_num)) two_pos,
      by linarith [min_le_left ν (1/4 : ℝ)], by linarith [min_le_right ν (1/4 : ℝ)]⟩
  obtain ⟨N1, D1, hD1, HC⟩ := crude_nu r hr a ha M c₀ C₀ hc₀ hC₀ Cmom Cpiv
  obtain ⟨J2, C2, hC2, HSp⟩ := spatial_crude r hr ha M c₀ D1 hc₀ hD1 Cmom Cpiv
  obtain ⟨J3, -, C3, hC3, HL⟩ := aux16_local_cycles r hr M c₀ C₀ hc₀ hC₀ Cmom Cpiv Cpair
  obtain ⟨J4, D4, hD4, HS⟩ := seeds r M c₀ C₀ hc₀ hC₀ Cmom Cpiv
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hcost : 0 ≤ cost r * D4 := by unfold cost; positivity
  have hrC : 0 ≤ (r : ℝ) * C₀ := by positivity
  have hrD : 0 ≤ (r : ℝ) * C₀ * (D1 + C2) := by positivity
  have h2C : 0 ≤ 2 * C₀ * D1 := by positivity
  let Csrc : ℝ := D1 + C2 + 2 * C3 + cost r * D4 + (r : ℝ) * C₀ * (D1 + C2) + 2 * C₀ * D1 +
    (r : ℝ) * C₀ + C₀ * C2 + 1
  have hCs : Csrc = D1 + C2 + 2 * C3 + cost r * D4 + (r : ℝ) * C₀ * (D1 + C2) +
    2 * C₀ * D1 + (r : ℝ) * C₀ + C₀ * C2 + 1 := rfl
  have hCC : 0 ≤ C₀ * C2 := by positivity
  have hrC2 : 0 ≤ (r : ℝ) * C₀ * C2 := by positivity
  have hCD : 0 ≤ C₀ * D1 := by positivity
  refine ⟨max N1 (max J2 (max J3 J4)), Csrc, by positivity, ?_⟩
  intro L β j E hE hL hb hβ hj hj1 hcj hl hl' hG hBM hrate hvar hP hloss hsupp hmom hsq
    hforce hpiv
  have hJ1 : N1 ≤ max N1 (max J2 (max J3 J4)) := by omega
  have hJ2 : J2 ≤ max N1 (max J2 (max J3 J4)) := by omega
  have hJ3 : J3 ≤ max N1 (max J2 (max J3 J4)) := by omega
  have hJ4 : J4 ≤ max N1 (max J2 (max J3 J4)) := by omega
  have hb0 : 0 < (β : ℝ) := by linarith
  have hlam : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hl
  have hl1 : flowLambda L β ≤ 1 := hl'.trans hcj
  have he : eta1 L β + eta2 L β ≤ ENNReal.ofReal (C₀ * j) := (le_add_right le_rfl).trans hvar
  have he1 : eta1 L β ≤ ENNReal.ofReal (C₀ * j) := (le_add_right le_rfl).trans he
  have hη1 : eta1 L β ≤ 1 := he1.trans (ENNReal.ofReal_le_one.mpr hcj)
  have hv (θ : UnitAddTorus (Fin 6)) : markVariance L β θ ≤ ENNReal.ofReal (C₀ * j) :=
    (le_iSup (fun θ => markVariance L β θ) θ).trans ((le_add_left le_rfl).trans hvar)
  have H : Moments L β M Cmom Cpiv (max N1 (max J2 (max J3 J4))) :=
    ⟨hL, hb, hβ, hBM, hη1, fun k hk hk' => (hmom k hk hk').2.1, fun k hk hk' => hpiv k hk hk'⟩
  obtain ⟨h2c, h3c⟩ := HC H hJ1 hj hG hl hl1 hP hloss
  obtain ⟨hθv, hθ, htilt, hu, hvr, hu2⟩ := rates (r := (r : ℝ)) hr1 hrate
  have hpow (p q : ℝ) (h : q ≤ p) : j ^ p ≤ j ^ q := Real.rpow_le_rpow_of_exponent_ge hj hj1 h
  have hcκ : cexp ≤ Auxiliary2972.κ / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have hcK : cexp ≤ Auxiliary367.kappa / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hch : cexp ≤ 1 / 2 := min_le_right _ _
  have hjc : 0 ≤ j ^ cexp := Real.rpow_nonneg hj.le _
  have hj2 (i : Fin r) (hi : i ≠ 0) :
      |normalizedCycleSum L (β : ℝ).toNNReal r (markVector [0, i])| ≤ D1 * j ^ (-a) := by
    rw [Real.toNNReal_coe]; exact h2c i hi
  have hsp (i : Fin r) (hi : i ≠ 0) :
      |spatialCycleCoeff L (β : ℝ).toNNReal r i| ≤ C2 * j ^ (-(2 * a)) := by
    rw [Real.toNNReal_coe]
    exact HSp hL hb hβ hG hBM hj hj1 hl hl1 hsupp
      (fun k hk hk' => (hmom k hk (hk'.trans hJ2)).2)
      (fun q hq hq' => hpiv q hq (hq'.trans hJ2)) i hi (h2c i hi)
  refine ⟨?_, ?_, ?_⟩
  · exact hθv.trans (mul_le_mul_of_nonneg_right (by linarith) hj.le)
  · intro i hi
    have hloc := HL hL hb hβ hj hj1 hl hl' hl1 hG hBM he1 hη1
      (by rw [Auxiliary367.pairSq_eq]; exact hsq) hsupp
      (fun k hk hk' => (hmom k hk (hk'.trans hJ3)).2)
      (fun k hk hk' => hpiv k hk (hk'.trans hJ3)) hv hforce i hi
    obtain ⟨⟨hdX, hX⟩, ⟨hdY, hY⟩⟩ := hloc
    refine ⟨hdX, hdY, ?_, ?_⟩
    · have h1 := hj2 i hi
      have h2 := hsp i hi
      have h3 := mul_le_mul_of_nonneg_left (hpow (-a) (-ν) (by linarith)) hD1.le
      have h4 := mul_le_mul_of_nonneg_left (hpow (-(2 * a)) (-ν) (by linarith)) hC2.le
      have h5 := mul_le_mul_of_nonneg_right
        (show D1 + C2 ≤ E by linarith) (Real.rpow_nonneg hj.le (-ν))
      dsimp only
      linarith
    · have hE1 := comb (G := timeDeriv L (fun x => normalizedCycleSum L x.toNNReal r
          (markVector [0, i])) β + ((r : ℝ) - 1) * normalizedCycleSum L (β : ℝ).toNNReal r
          (markVector [0, i]) - (((i.val : ℝ) + 1) * normalizedCycleSum L (β : ℝ).toNNReal (r+1)
          (markVector [0, i.succ]) + ((r : ℝ) - i.val + 1) *
          normalizedCycleSum L (β : ℝ).toNNReal (r+1) (markVector [0, i.castSucc])))
        (w := 0) (x := 0) (W := 0) (X := 0) (by ring) hX hθ (hj2 i hi) (by simp) (by simp)
      have hE2 := comb (G := timeDeriv L (fun x => spatialCycleCoeff L x.toNNReal r i) β +
          (r : ℝ) * spatialCycleCoeff L (β : ℝ).toNNReal r i -
          ((((i.val : ℝ) + 1) * spatialCycleCoeff L (β : ℝ).toNNReal (r+1) i.succ +
          ((r : ℝ) - i.val + 1) * spatialCycleCoeff L (β : ℝ).toNNReal (r+1) i.castSucc) +
          2 * normalizedCycleSum L (β : ℝ).toNNReal r (markVector [0, i])))
        (by ring) hY (abs_add_le _ _ |>.trans (add_le_add hθ hu)) (hsp i hi) hu2 (hj2 i hi)
      have k1 := mul_le_mul_of_nonneg_left (hpow (Auxiliary2972.κ / 32) cexp hcκ) hC3.le
      have k2 := mixed (b := cexp) (a := a) hj hj1 hrC hD1.le (by linarith)
      have k3 : ((r : ℝ) * C₀ * j + C₀ * j) * (C2 * j ^ (-(2 * a))) ≤
          ((r : ℝ) * C₀ + C₀) * C2 * j ^ cexp := by
        have := mixed (b := cexp) (a := 2 * a) hj hj1 (by positivity : 0 ≤ (r : ℝ) * C₀ + C₀)
          hC2.le (by linarith)
        calc _ = ((r : ℝ) * C₀ + C₀) * j * (C2 * j ^ (-(2 * a))) := by ring
          _ ≤ _ := this
      have k4 := mixed (b := cexp) (a := a) hj hj1 (by positivity : (0:ℝ) ≤ 2 * C₀) hD1.le
        (by linarith)
      have k5 := mul_le_mul_of_nonneg_right
        (show 2 * C3 + (r : ℝ) * C₀ * D1 + ((r : ℝ) * C₀ + C₀) * C2 + 2 * C₀ * D1 ≤ E by
          linarith) hjc
      dsimp only
      linarith
  · intro m hm
    have hs := HS H hJ4 hj hj1 hG hl he hloss hsq r hr le_rfl _ le_rfl
    obtain ⟨hd3, hb3⟩ := (equations (R := r) hL hr le_rfl hb hb0 hlam (by positivity) hs).2 m hm
    have h3 : |normalizedCycleSum L (β : ℝ).toNNReal r (markVector (List.ofFn m))| ≤
        D1 * j ^ (-a) := by
      rw [Real.toNNReal_coe]; exact h3c m hm
    have hlow : |Auxiliary411.lower L m (β : ℝ)| ≤ D1 * j ^ (-a) := by
      unfold Auxiliary411.lower
      split
      · rw [abs_zero]; positivity
      next hn =>
        obtain ⟨i, hi, heq⟩ := Auxiliary409.lower_source (β := (β : ℝ).toNNReal)
          (by rw [Real.toNNReal_coe]; exact hb) m hm hn
        unfold Auxiliary411.support₂
        rw [heq]
        exact hj2 i hi
    have hlow' : Auxiliary411.lower L m (β : ℝ) = if Function.Injective m then 0 else
        normalizedCycleSum L β r (fun i => if 0 < markVector (List.ofFn m) i then 1 else 0) := by
      unfold Auxiliary411.lower Auxiliary411.support₂
      rw [Real.toNNReal_coe]
    refine ⟨hd3, ?_, ?_⟩
    · have h5 := mul_le_mul_of_nonneg_left (hpow (-a) (-ν) (by linarith)) hD1.le
      have h6 := mul_le_mul_of_nonneg_right
        (show D1 ≤ E by linarith) (Real.rpow_nonneg hj.le (-ν))
      dsimp only
      linarith
    · have htilt' : |Auxiliary411.tilt L r (β : ℝ)| ≤ (r : ℝ) * C₀ * j := htilt
      have h3' : |Auxiliary411.val₃ L m (β : ℝ)| ≤ D1 * j ^ (-a) := h3
      have hE3 := comb (G := Auxiliary411.err L m (β : ℝ)) (by ring) hb3 htilt' h3'
        (show |vRate L β / 3| ≤ C₀ * j by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith [abs_nonneg (vRate L β)])
        hlow
      have k1 := mul_le_mul_of_nonneg_left (hpow (Auxiliary367.kappa / 16) cexp hcK) hD4.le
      have k1' := mul_le_mul_of_nonneg_left k1 (show (0:ℝ) ≤ cost r by unfold cost; positivity)
      have k2 := mixed (b := cexp) (a := a) hj hj1 hrC hD1.le (by linarith)
      have k4 := mixed (b := cexp) (a := a) hj hj1 hC₀.le hD1.le (by linarith)
      have k5 := mul_le_mul_of_nonneg_right
        (show cost r * D4 + (r : ℝ) * C₀ * D1 + C₀ * D1 ≤ E by linarith) hjc
      have heq : timeDeriv L (fun x => normalizedCycleSum L x.toNNReal r
          (markVector (List.ofFn m))) β + r * normalizedCycleSum L (β : ℝ).toNNReal r
          (markVector (List.ofFn m)) -
          ((∑ l : Fin r, ∑ V ∈ (Finset.univ.filter (fun z => m z = l)).powerset,
            normalizedCycleSum L (β : ℝ).toNNReal (r + 1) (markVector (List.ofFn
              (fun z => if m z < l then (m z).castSucc
              else if l < m z then (m z).succ else if z ∈ V then l.succ else l.castSucc)))) +
          (if Function.Injective m then 0 else normalizedCycleSum L β r
            (fun i => if 0 < markVector (List.ofFn m) i then 1 else 0))) =
          Auxiliary411.err L m (β : ℝ) := by
        rw [Auxiliary411.err, hlow']
      rw [← heq] at hE3
      dsimp only
      linarith

end

end Z6.Auxiliary2751
