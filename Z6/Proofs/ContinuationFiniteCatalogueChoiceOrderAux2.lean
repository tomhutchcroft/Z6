module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.EntryStanding
import Z6.Proofs.ClockStoppedBridgeDiscrepancyLowerBoundAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.ClockTransportIntegralsContDiffNearZero
import Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux
import Z6.Proofs.ClockFilteredExteriorVolumeAndDisplacement
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings
import Z6.Proofs.ClockStoppedCouplingPowerIntegral
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficients
import Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockVertexDeficitDominatesPairSeparatingBridges
import Z6.Proofs.ClockExteriorDeficitsNonnegative
import Z6.Proofs.ClockGeometricFiniteCut
import Z6.Assembly.DeficitPositivity

/-! # Clock comparison and finite choices -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace BigOperators ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary1098

/-- The shape of a finite error list fixes one power uniformly in the later coefficients. In the
regime where the exponential majorant is small, one can absorb all polynomial powers and
exponential bases. -/
theorem capPower (ps : List (ℝ≥0 × Ici (1 : ℝ) × Ioi (0 : ℝ))) : ∃ d > (0 : ℝ), ∀ E : List ClockErrorTerm, E.map (fun e => (e.power, e.base, e.exponent)) = ps →
      (∀ e ∈ E, 0 ≤ e.coefficient) → ∀ (x : ℝ), 0 < x → x ≤ 1 → ∀ m : ℕ, 1 ≤ m → 8 ^ m * x ^ (d / 4) ≤ 1 →
      clockAdmissibleError E m x ≤ (E.map ClockErrorTerm.coefficient).sum * (8 ^ m * x ^ (d / 4)) := by
  have ex (p : ℝ≥0 × Ici (1 : ℝ) × Ioi (0 : ℝ)) : ∃ n : ℕ, 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (p.1 : ℝ) * (p.2.1 : ℝ) ^ m ≤ ((8 : ℝ) ^ m) ^ n := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (p.2.1 : ℝ) (show (1 : ℝ) < 8 by norm_num); obtain ⟨j, hj⟩ := exists_nat_gt (p.1 : ℝ)
    refine ⟨j + k + 1, by omega, ?_⟩; intro m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm8 : (m : ℝ) ≤ 8 ^ m := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 7 by norm_num) m
      norm_num at h; linarith
    calc
      _ ≤ (m : ℝ) ^ (j : ℝ) * ((8 : ℝ) ^ k) ^ m := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hm' hj.le) (pow_le_pow_left₀ (zero_le_one.trans p.2.1.property) hk.le _)
          (pow_nonneg (zero_le_one.trans p.2.1.property) _) (by positivity)
      _ ≤ _ := by
        rw [Real.rpow_natCast, ← pow_mul, mul_comm k, pow_mul, pow_succ, pow_add]; have hu : (1 : ℝ) ≤ 8 ^ m := one_le_pow₀ (by norm_num)
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm8 j) (by positivity)).trans (le_mul_of_one_le_right (by positivity) hu)
  choose n hn hpow using ex
  have hd : ∃ d > (0 : ℝ), ∀ p ∈ ps, d / 4 * (n p : ℝ) ≤ (p.2.2 : ℝ) := by
    induction ps with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons p ps ih =>
      obtain ⟨d, hd, hd'⟩ := ih; have hp := p.2.2.property
      have hn' : (0 : ℝ) < n p := by exact_mod_cast hn p
      refine ⟨min d (p.2.2 / (n p : ℝ)), lt_min hd (div_pos hp hn'), ?_⟩; intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · apply (le_div_iff₀ hn').mp; linarith only [min_le_right d ((q.2.2 : ℝ) / n q), div_pos hp hn']
      · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (Nat.cast_nonneg _)).trans (hd' q hq)
  obtain ⟨d, hd, hd'⟩ := hd
  refine ⟨d, hd, ?_⟩; intro E hE hc x hx hx1 m hm hsmall
  subst ps
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons e E ih =>
    simp only [List.map_cons, clockAdmissibleError, List.sum_cons, add_mul] at ih ⊢
    refine add_le_add ?_ (ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)) (fun p hp => hd' p (List.mem_cons_of_mem _ hp)))
    rw [mul_assoc, mul_assoc]; apply mul_le_mul_of_nonneg_left _ (hc _ (by simp))
    let p := (e.power, e.base, e.exponent); have hx' := Real.rpow_le_rpow_of_exponent_ge hx hx1 (hd' p (by simp [p]))
    rw [Real.rpow_mul_natCast hx.le] at hx'; rw [← mul_assoc]
    refine (mul_le_mul (hpow p m hm) hx' (by positivity) (by positivity)).trans ?_; rw [← mul_pow]
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity) hsmall (hn p)
/-- Combine the two regimes of the exterior comparison, with one coefficient
chosen before the interval and the order of the filter. -/
theorem cap {x C B d X : ℝ} (hx : 0 < x) (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m) {E : List ClockErrorTerm} (he : 8 ^ m * x ^ (d / 4) ≤ 1 →
      clockAdmissibleError E m x ≤ (E.map ClockErrorTerm.coefficient).sum * (8 ^ m * x ^ (d / 4)))
    (hX : X ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m x) (hb : X ≤ B) :
    let A := max (max B C) (E.map ClockErrorTerm.coefficient).sum
    X ≤ A * clockFilterKernel m 1 * (m : ℝ) ^ (-3 : ℝ) + A * (8 : ℝ) ^ m * x ^ (d / 4) + A * x := by
  intro A; have hBA : B ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hCA : C ≤ A := (le_max_right _ _).trans (le_max_left _ _); have hA := hB.trans_le hBA
  have hk : 0 ≤ clockFilterKernel m 1 := by rw [clockFilterKernel_one]; positivity
  apply le_add_of_le_of_nonneg _ (mul_nonneg hA.le hx.le); rw [mul_assoc A ((8 : ℝ) ^ m)]
  rcases le_total (8 ^ m * x ^ (d / 4)) 1 with hs | hs
  · refine hX.trans (add_le_add ?_ ((he hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
    rw [Real.rpow_neg (Nat.cast_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hk) (by positivity)
  · exact hb.trans (hBA.trans (le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right hA.le hs)))
theorem disp {L : ℕ} {β : ℝ≥0} (hξ : 0 < xiSqReal L β) (u v : Site) : ‖clockDisplacement L β u v‖ ^ 2 = ‖latticeEuclid (v - u)‖ ^ 2 / xiSqReal L β := by
  rw [clockDisplacement, norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, corrLength, Real.sq_sqrt hξ.le, div_eq_inv_mul]
theorem interval {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s) :
    IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b)) volume (s : ℝ) (t : ℝ) ∧
    IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal * (flowG L b * chiReal L b)) volume (s : ℝ) (t : ℝ) ∧
    IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal * (flowG L b * chiReal L b)) volume (s : ℝ) (t : ℝ) := by
  obtain ⟨hs0, -, hw⟩ := Auxiliary706.weight_int hL hst ht hs; obtain ⟨ε, hε, -, -, -, h, -⟩ := clock_transport_integrals_contDiff_near_zero L hL s t hs0 hst ht
  obtain ⟨hH, hM⟩ := h 0 ⟨neg_lt_zero.mpr hε, hε⟩; simp only [clockHProfile_zero, clockMCircProfile_zero] at hH hM
  refine ⟨hw, ?_, ?_⟩
  · simpa only [clockDiscrepancyH, mul_right_comm (flowLambda L _) (flowG L _ * _)] using hH
  · simpa only [clockDiscrepancyD, clockDiscrepancyH, Pi.sub_apply, ← sub_mul, ← mul_sub, mul_right_comm (flowLambda L _) (flowG L _ * _)] using hM.sub hH
/-- Choose the base order after the clock constant. The summability input is needed only at the first
of its two negative powers. -/
theorem baseOrder {a C D ℓ : ℝ} (ha : 0 < a) (hC : 0 < C) (m₀ : ℕ) (h : ∀ b : ℕ, 1 ≤ b →
      let m (j : ℕ) := ⌈(b : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧ (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ D * (b : ℝ) ^ (-3 / 2 : ℝ)) :
    ∃ b : ℕ, m₀ ≤ b ∧
      let m (j : ℕ) := ⌈(b : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      (⨆ j, C / (m j : ℝ)) ≤ 1 / 6 ∧
      Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
      C * (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C * D * (b : ℝ) ^ (-3 / 2 : ℝ) ∧
      6 * (C * D) * ℓ * (b : ℝ) ^ (-3 / 2 : ℝ) ≤ Real.log (3 / 2) / 2 := by
  have ht : Tendsto (fun b : ℕ => 6 * (C * D) * ℓ * (b : ℝ) ^ (-3 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul (6 * (C * D) * ℓ)
  have hlog : 0 < Real.log (3 / 2) / 2 := half_pos (Real.log_pos (by norm_num))
  obtain ⟨b, hb, hb₁, hb₂, hb₃⟩ := ((eventually_ge_atTop m₀).and ((eventually_ge_atTop 1).and ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6 * C))).and
      (ht.eventually (ge_mem_nhds hlog))))).exists
  refine ⟨b, hb, ?_⟩; intro m
  refine ⟨ciSup_le fun j => ?_, (h b hb₁).1, ?_, hb₃⟩
  · have hge : 6 * C ≤ (m j : ℝ) := hb₂.trans ((le_mul_of_one_le_right (Nat.cast_nonneg b)
        (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg j)) ha.le)).trans (Nat.le_ceil _))
    exact (div_le_iff₀ ((by positivity : 0 < 6 * C).trans_le hge)).mpr (by linarith)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h b hb₁).2 hC.le
private theorem weaker {x C B c d : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hC : 0 < C) (hB : C ≤ B) (hd : d ≤ c) : C * x ^ c ≤ B * x ^ d :=
  mul_le_mul hB (Real.rpow_le_rpow_of_exponent_ge hx hx' hd) (Real.rpow_pos_of_pos hx c).le (hC.le.trans hB)
/-- A common exponent for a finite collection of prescribed spatial ranks. -/
theorem cycles {δ M : ℝ} (spatial : Finset ℕ) (single : ∀ (k : ℕ) [NeZero k], 2 ≤ k → k ∈ spatial → ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      ClockStoppedBounds L δ M (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ i : Fin k, i ≠ 0 →
          |spatialCycleCoeff L β k i - spatialCycleConst k i.val| ≤ B * flowLambda L β ^ c) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, ClockStoppedBounds L δ M (entryS0 L) T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T → 0 < flowLambda L β → flowLambda L β ≤ 1 →
        ∀ (k : ℕ) [NeZero k], 2 ≤ k → k ∈ spatial → ∀ i : Fin k, i ≠ 0 →
          |spatialCycleCoeff L β k i - spatialCycleConst k i.val| ≤ B * flowLambda L β ^ c := by
  induction spatial using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 1, one_pos, 0, by simp⟩
  | @insert k S _ ih =>
    obtain ⟨c, hc, B, hB, L₀, old⟩ := ih (fun r _ hr hrS => single r hr (Finset.mem_insert_of_mem hrS))
    by_cases hk : 2 ≤ k
    · let _ : NeZero k := ⟨by omega⟩
      obtain ⟨d, hd, C, hC, L₁, new⟩ := single k hk (Finset.mem_insert_self _ _); refine ⟨min d c, lt_min hd hc, max C B, hC.trans_le (le_max_left _ _), max L₀ L₁, ?_⟩
      intro L hL T stop b hb hs ht hl hu r _ hr hmem i hi; rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact (new L (by omega) T stop b hb hs ht i hi).trans (weaker hl hu hC (le_max_left _ _) (min_le_left _ _))
      · exact (old L (by omega) T stop b hb hs ht hl hu r hr hmem i hi).trans (weaker hl hu hB (le_max_right _ _) (min_le_right _ _))
    · refine ⟨c, hc, B, hB, L₀, ?_⟩
      intro L hL T stop b hb hs ht hl hu r _ hr hmem; exact old L hL T stop b hb hs ht hl hu r hr ((Finset.mem_insert.mp hmem).resolve_left (by omega))
end Auxiliary1098
end Z6
