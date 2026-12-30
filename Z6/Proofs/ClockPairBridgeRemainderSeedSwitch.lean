module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Proofs.PathSwitchingCollapseIdentityAux
public import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import Z6.Proofs.ClockTerminalCoefficientCycleTransferAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux
import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux2
import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux3
import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux4
import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux5
import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux8

/-! # Seed-at-index-0 identity of the clock-tested remainder -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2986
namespace ClockPairBridgeRemainderDecoratedUpperBound
noncomputable section

theorem aux30_remainder_cycle_identity_seed0_of_count
    (h_labelled_count : ∀ {d : ℕ}, 1 ≤ d → ∀ (cfg : Bond → Bool) (x u y v : Site),
      (cluster cfg x).Finite → ∀ (W : Finset Bond → ℝ≥0∞),
      (∑' A : Auxiliary556.Tuple (d + 1), ∑' p : Fin d → Bond,
        {η : Bond → Bool | (∀ e ∈ Finset.univ.image p, η e = true) ∧
          (∀ i : Fin d, ∃ a ∈ A i.castSucc, ∃ b ∈ A i.succ, (p i).val = s(a, b)) ∧
          Auxiliary107.setBonds (Finset.univ.image p) false η ∈ Auxiliary556.before (pathUnion A) x y A}.indicator
        (fun _ =>
          if u ∈ A 0 ∧ v ∈ A (Fin.last d) then W (Finset.univ.image p) else 0) cfg) =
      ∑' E : Finset Bond,
        if E.card = d ∧ (E : Set Bond) ⊆
            {e ∈ pivotalBonds cfg x y | u ∈ cluster (Function.update cfg e false) x ∧
              v ∈ cluster (Function.update cfg e false) y} then W E else 0)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (q : ℕ) (hq : IsClockCutOrder q) (z : ℝ)
    (hn : 0 < clockScale L β) (hz : 0 ≤ z) (hzn : z ≤ clockScale L β)
    (hu : 0 < cycleUnitU L β 2) :
    let n := clockScale L β
    let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
      {e ∈ pivotalBonds (closeAt U cfg) x y |
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y}
    let O (f : ℕ → ℝ≥0∞) :=
      clusterAverage L β (finLift fun U : Finset Site =>
        ∑ b ∈ U, ∑ c ∈ U,
          ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
    let R (z : ℝ) (N : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun e =>
          e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)
    let r := 2 * (q / 2 + 1)
    let g := ContactGraph.cycle (q / 2 + 1)
    let index (i : ℕ) (hi : i < r) : Fin g.n := ⟨i, hi⟩
    let low := hq.2.2
    let root₀ := index 0 (by dsimp [r]; omega)
    let j₀ := index 4 (by dsimp [r]; omega)
    let a₀ := markVector [index 1 (by dsimp [r]; omega),
      index (q + 1) (by have := Nat.even_iff.mp hq.1; dsimp [r]; omega)]
    let test₀ : LabelledTest g a₀ := fun η _ ℓ _ => ENNReal.ofReal (clockTest n z
      (pivotalDist (η j₀) (ℓ ((finRotate r).symm j₀)).2 (ℓ j₀).1))
    let mass := O (fun N => ENNReal.ofReal (R z N))
    mass < ⊤ ∧ mass.toReal = exposureG L β g root₀ a₀ test₀ := by
  intro n bridges O R r g index low root₀ j₀ a₀ test₀ mass
  have hq2 : 2 * (q / 2 + 1) = q + 2 := by have := Nat.even_iff.mp hq.1; omega
  have hq16 : 16 ≤ q := hq.2.2
  have hsw := Z6.Auxiliary722.switch (L := L) (β := β) (k := q / 2 + 1) hL hβ root₀ a₀ test₀
  have hs : 0 < switchingFactor L β :=
    div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (NNReal.coe_pos.mpr hβ) (entryJ_pos hL))))
  have hU : cycleUnitU L β (q + 2) = n ^ q * switchingFactor L β ^ q * cycleUnitU L β 2 := by
    rw [← mul_pow, show n * switchingFactor L β = flowG L β * chiReal L β from
      div_mul_cancel₀ _ hs.ne']
    simp only [cycleUnitU, pow_add]
    ring
  have hle : ∀ η A ℓ v, test₀ η A ℓ v ≤ 1 := by
    intro η A ℓ v
    show ENNReal.ofReal _ ≤ 1
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
    exact pow_le_one₀ (sub_nonneg.mpr ((div_le_one hn).mpr hzn))
      (sub_le_self _ (div_nonneg hz hn.le))
  have hF : ∀ A ℓ v, Measurable fun ω => test₀ (fun _ => ω) A ℓ v := by
    intro A ℓ v
    exact Measurable.ennreal_ofReal ((measurable_of_countable (clockTest n z)).comp
      (Auxiliary107.pivotalDist_measurable _ _))
  have hmass1 : exposureSum L β g root₀
      (fun cfg A => (∀ l, (A l : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
      (fun cfg _ _ => cfg none) a₀ (fun _ _ _ _ => 1) < ⊤ :=
    Z6.Auxiliary164.raw_finite hb g root₀ a₀ (Z6.Auxiliary164.conn_of_hg g (Or.inl ⟨q / 2 + 1, rfl⟩)) _ _
      Finset.univ (fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => absurd (Finset.mem_univ i) hi⟩)
  have hsw' := hsw hF hle hmass1
  obtain ⟨hmF, hop, hX⟩ := hsw'
  dsimp only at hmF hop hX
  have hexp : 2 * (q / 2 + 1) - 2 = q := by omega
  rw [hexp] at hX
  let fS : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (SeedSwitch.sx n z q N)
  let X : ℝ≥0∞ := clusterAverage L β (finLift (SeedSwitch.rowH L β fS))
  have hkey : (∫⁻ cfg, SeedSwitch.Tint L (q / 2 + 1) root₀ a₀ test₀ cfg
      ∂percolationMeasure L β) = X := by
    have hB2 : ∀ ω : Bond → Bool, (∀ x, (cluster ω x).Finite) →
        (∀ e, ω e = true → bondRate L e = entryJ L) →
        SeedSwitch.Tint L (q / 2 + 1) root₀ a₀ test₀ ω =
          finLift (SeedSwitch.psiTerm L fS ω) (cluster ω 0) := by
      intro ω h1' h2'
      have hlt1 : 1 < 2 * (q / 2 + 1) := by omega
      have hltq : q + 1 < 2 * (q / 2 + 1) := by omega
      have hm : SeedSwitch.Marks (q / 2 + 1) q hq2 a₀ := by
        have hne : (⟨1, hlt1⟩ : Fin g.n) ≠ ⟨q + 1, hltq⟩ := by
          intro h; have := congrArg Fin.val h; simp only at this; omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [a₀, markVector, index, List.count_cons, List.count_nil]
          simp [Ne.symm hne]
        · simp only [a₀, markVector, index, List.count_cons, List.count_nil]
          simp [hne]
        · intro i h1 h2
          simp only [a₀, markVector, index, List.count_cons, List.count_nil]
          have e1 : (⟨1, hlt1⟩ : Fin g.n) ≠ i := fun h => h1 (congrArg Fin.val h).symm
          have e2 : (⟨q + 1, hltq⟩ : Fin g.n) ≠ i := fun h => h2 (congrArg Fin.val h).symm
          simp [e1, e2]
      exact SeedSwitch.hB2_core (k := q / 2 + 1) (q := q) hq2 hq16 hm rfl hn
        hzn (F := test₀) (j₀ := j₀) rfl (fun _ _ _ _ => rfl)
        (fun cfg x u y v hfin W => h_labelled_count (d := q) (by omega) cfg x u y v hfin W)
        ω h1' h2'
    have hrate : ∀ᵐ ω ∂percolationMeasure L β, ∀ e, ω e = true → bondRate L e = entryJ L := by
      rw [ae_all_iff]
      intro e
      by_cases he : bondRate L e = entryJ L
      · exact Filter.Eventually.of_forall fun _ _ => he
      · filter_upwards [Auxiliary631.ae_closed_of_rate_ne (β := β) e he] with ω h hw
        exact absurd hw (by simp [h])
    show _ = clusterAverage L β (finLift (SeedSwitch.rowH L β fS))
    rw [SeedSwitch.cond_avg hb]
    refine lintegral_congr_ae ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb, hrate] with ω h1 h2
    exact hB2 ω h1 h2
  have hbr : ∀ (U : Finset Site) (cfg : Bond → Bool) (x y : {x : Site // x ∉ U}) (x' y' : Site),
      bridges U cfg x.val x' y.val y' =
        SeedSwitch.pairsW (closeAt U cfg) x.val x' y.val y' := by
    intro U cfg x y x' y'
    ext e
    simp only [bridges, clusterOff, SeedSwitch.pairsW, Set.mem_ofPred_eq, x.2, y.2,
      not_false_eq_true, true_and, Auxiliary530.update_closeAt]
  have hR : ∀ N, ENNReal.ofReal (R z N) = ENNReal.ofReal (n ^ q)⁻¹ * fS N := by
    intro N
    exact ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hn.le q))
  have hmass : mass = ENNReal.ofReal (n ^ q)⁻¹ * X / ENNReal.ofReal (cycleUnitU L β 2) := by
    have h1 : mass = clusterAverage L β (finLift (SeedSwitch.rowH L β
        fun N => ENNReal.ofReal (n ^ q)⁻¹ * fS N)) / ENNReal.ofReal (cycleUnitU L β 2) := by
      simp only [mass, O]
      congr 2
      congr 1
      funext U
      unfold SeedSwitch.rowH
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
        tsum_congr fun x => tsum_congr fun y => ?_
      congr 1
      refine lintegral_congr fun cfg => ?_
      simp only [hbr, hR, SeedSwitch.hint]
    rw [h1, SeedSwitch.cluster_avg_const L β ENNReal.ofReal_ne_top, mul_div_assoc]
  have hop' : (∫⁻ cfg, SeedSwitch.Tint L (q / 2 + 1) root₀ a₀ test₀ cfg
      ∂percolationMeasure L β) < ⊤ := by
    convert hop using 3
    unfold SeedSwitch.Tint
    congr!
  have hX' : exposureSum L β g root₀
      (fun cfg A => (∀ l, (A l : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
      (fun cfg _ _ => cfg none) a₀ test₀ = ENNReal.ofReal (switchingFactor L β ^ q) * X := by
    rw [hX, ← hkey]
    congr 2
    funext cfg
    convert rfl
    unfold SeedSwitch.Tint
    congr!
  have hunit : exposureUnit L β g a₀ = n ^ q * switchingFactor L β ^ q * cycleUnitU L β 2 := by
    have hsum : ∑ i, a₀ i = 2 := by
      simp only [a₀]
      rw [sum_markVector]
      rfl
    unfold exposureUnit
    have hm : g.m = q + 2 := hq2
    have hc : g.cyclic = true := rfl
    simp only [hc, ite_true, hm, hsum, ← hU]
    simp
  have hXfin : X < ⊤ := hkey ▸ hop'
  refine ⟨?_, ?_⟩
  · rw [hmass]
    exact ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin.ne)
      (ENNReal.ofReal_pos.mpr hu).ne'
  · rw [hmass]
    unfold exposureG
    rw [hX', hunit, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hn.le q)), ENNReal.toReal_ofReal hu.le,
      ENNReal.toReal_ofReal (pow_nonneg hs.le q)]
    have hnq : 0 < n ^ q := pow_pos hn q
    have hsq : 0 < switchingFactor L β ^ q := pow_pos hs q
    field_simp
    rw [mul_comm]

end
end ClockPairBridgeRemainderDecoratedUpperBound
end Auxiliary2986
end Z6
