module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure

/-! # Polynomial coefficients of the pair bridge clock -/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
open Z6.TreeWitnesses (Site)

namespace Z6
namespace Auxiliary2319
noncomputable section

private theorem polynomial (n : ℝ) (hn : 0 < n) (N q : ℕ) (hq : IsClockCutOrder q) :
    let R (z : ℝ) := (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
      clockTest n z (((Finset.range N).filter fun e =>
        e ∉ E ∧ (E.filter fun e' => e' < e).card = 3).card)
    (∀ z ∈ Set.Icc 0 n, clockTest n z N =
      (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
        (-z) ^ q * R z) →
    ∀ z : ℝ, 1 - clockTest n z N =
      -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) - z ^ q * R z := by
  intro R h z
  let f (z : ℝ) := clockTest n z N
  let g (z : ℝ) := (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
    (-z) ^ q * R z
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    simp only [f, clockTest, div_eq_mul_inv]
    fun_prop
  have hg : AnalyticOnNhd ℝ g Set.univ := by
    intro x _
    simp only [g, R, clockTest, div_eq_mul_inv]
    fun_prop
  have he : f =ᶠ[nhds (n / 2)] g := by
    filter_upwards [Icc_mem_nhds (by linarith : 0 < n / 2) (by linarith : n / 2 < n)] with w hw
    exact h w hw
  have hh : clockTest n z N = g z := congrFun (hf.eq_of_eventuallyEq hg he) z
  have hq1 : 1 ≤ q := le_trans (by decide) hq.2.2
  have hsum := Finset.sum_range_add_sum_Ico
    (fun i => (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) hq1
  rw [hh]
  unfold g
  rw [← hsum, hq.1.neg_pow]
  simp only [Finset.sum_range_one, pow_zero, inv_one, Nat.choose_zero_right,
    Nat.cast_one, mul_one]
  ring

private theorem radial (i : ℕ) : Integrable (fun r : ℝ => r ^ i) clockRadialMeasure ∧
    (∫ r, r ^ i ∂clockRadialMeasure) = cycleConst (i+2) := by
  constructor
  · unfold clockRadialMeasure
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp (disch := positivity) only [ENNReal.toReal_ofReal, smul_eq_mul]
    exact (show Continuous (fun r : ℝ => 3 * (1-r)^2 * r^i) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  · unfold clockRadialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
    calc
      _ = ∫ r in (0 : ℝ)..1, 3 * r ^ i - 6 * r ^ (i+1) + 3 * r ^ (i+2) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * (1-r)^2)]
        ring
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable; fun_prop)
          [intervalIntegral.integral_add, intervalIntegral.integral_sub,
            intervalIntegral.integral_const_mul, integral_pow, cycleConst]
        ring_nf
        field_simp
        ring

-- H5 includes two simultaneous bounds that cannot both have zero right side.
private theorem early_positive {R L : ℕ} {β : ℝ≥0} {c C : ℝ} (hR : 2 ≤ R)
    (h : F20b.EarlyCycleSystem R (1/2) c 1 C L β) : 0 < C := by
  have m := (h.2 2 le_rfl hR).2.2.1 1 (by decide)
  have hm := m.2.2.2.2.1
  have he := m.2.2.2.2.2.1
  by_contra! hC
  have hj : 0 ≤ entryJ L := by unfold entryJ; positivity
  have hz (s : ℝ) : C * entryJ L ^ s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hj _)
  have hh := (le_add_of_nonneg_right (abs_nonneg _)).trans (hm.trans (hz _))
  have he' := (le_add_of_nonneg_right (abs_nonneg _)).trans (he.trans (hz _))
  rw [abs_nonpos_iff] at hh he'
  rw [hh, zero_sub, neg_eq_zero] at he'
  norm_num [cycleConst] at he'

private theorem norm_rotate {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : ℕ) :
    normalizedCycleSum L β (i+2) (markVector [Fin.succ 0, Fin.last (i+1)]) =
      normalizedCycleSum L β (i+2) (markVector [0, (Fin.last i).castSucc]) := by
  have h := Auxiliary711.rotate hb (0 : Fin (i+2)) (Fin.last i).castSucc
  have h₀ : finRotate (i+2) 0 = Fin.succ 0 := finRotate_of_lt (Nat.succ_pos i)
  have h₁ : finRotate (i+2) (Fin.last i).castSucc = Fin.last (i+1) :=
    finRotate_of_lt (Nat.lt_succ_self i)
  rw [h₀,h₁] at h
  simp only [normalizedCycleSum, sum_markVector, h, List.length_cons, List.length_nil]

end
end Auxiliary2319

-- The seed closure gives positivity, and the finite cut gives the polynomial on the clock

-- rate identity directly, and for the radial moment we integrate the density directly.

set_option linter.unusedVariables false in
theorem clock_pair_bridge_polynomial_cycle_coefficients_of_inputs_v3
    (h_clock_H_mass_dominates_pair_bridge_closure :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (z : ℝ) (hz : z ∈ Set.Icc 0 (clockScale L β)),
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
    0 < clockScale L β ∧ 0 < cycleUnitU L β 2 ∧ clockH L β Set.univ < ⊤ ∧
    O (fun N => ENNReal.ofReal (1 - clockTest (clockScale L β) z N)) ≤ clockH L β Set.univ)
    (h_clock_geometric_finite_cut :
      ∀ (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
    (N q h : ℕ) (hq : 1 ≤ q) (hh : h ≤ q),
    let R (q h : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun i =>
          i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
    clockTest n z N =
      (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
        (-z) ^ q * R q h ∧
    ∀ g ≤ q, R q h = R q g)
    (h_clock_switching_and_geometric_cuts :
    (∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β))) ∧
    (∀ (n z : ℝ), 0 < n → z ∈ Set.Icc 0 n → ∀ (N q h : ℕ), 1 ≤ q → h ≤ q →
      let R (q h : ℕ) :=
        (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
          clockTest n z (((Finset.range N).filter fun i =>
            i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
      clockTest n z N =
        (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
          (-z) ^ q * R q h ∧
      (∀ g ≤ q, R q h = R q g) ∧
      ∀ h' ≤ q + 1, R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h'))
    (h_fixed_rank_scalar_cycle_laws :
      ∀ (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r) (R : ℕ) (hR : max r 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
        (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)))
    (h_clock_radial_profile_pushforward_integral :
      ∀ (𝕜 : Type*) (inst : RCLike 𝕜) (Φ : ℝ → 𝕜)
    (hΦ : Measurable Φ) (hInt : Integrable Φ clockRadialMeasure),
    Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
    (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
      ∫ r, Φ r ∂clockRadialMeasure)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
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
        0 < n ∧ 0 < cycleUnitU L β 2 ∧
        (∀ (N : ℕ) (z : ℝ),
          1 - clockTest n z N =
            -(∑ i ∈ Finset.Ico 1 q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) - z ^ q * R z N) ∧
        ∀ (i : ℕ), 1 ≤ i → i < q →
          letI : NeZero (i + 2) := ⟨by omega⟩
          let a := markVector [⟨1, by omega⟩, Fin.last (i + 1)]
          let mass := O (fun N => ENNReal.ofReal ((n ^ i)⁻¹) * (N.choose i : ℝ≥0∞))
          mass < ⊤ ∧ cycleSum L β (i + 2) a < ⊤ ∧
          mass.toReal = normalizedCycleSum L β (i + 2) a ∧
          Integrable (fun r : ℝ => r ^ i) clockRadialMeasure ∧
          |mass.toReal - (∫ r, r ^ i ∂clockRadialMeasure)| ≤ C * flowLambda L β ^ c := by
  let I := ↥(Finset.Ico 1 q)
  have hbig := hq.2.1
  let : Nonempty I := ⟨⟨1,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩⟩
  have hr (i : I) : max (i.val+2) 2700 ≤ clockMaxRank q := by
    have := (Finset.mem_Ico.mp i.property).2
    unfold clockMaxRank
    omega
  have heven : Even (clockMaxRank q) := by
    obtain ⟨k,hk⟩ := hq.1
    exact ⟨3*k + 4, by unfold clockMaxRank; omega⟩
  choose c hc laws using fun i : I =>
    h_fixed_rank_scalar_cycle_laws (i.val+2) inferInstance (by omega) (clockMaxRank q)
      (hr i) heven Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  choose τ hτ law using fun i : I => laws i (max 2 M_B)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  refine ⟨τ j,hτ j,?_⟩
  intro τe hτe hτej earlyCut earlyErr Cfixed
  -- These defaults are only used when the corresponding entry bounds are impossible.
  let ce := if 0 < earlyErr then earlyErr else 1
  let Ce := if 0 < Cfixed then Cfixed else 1
  have hce : 0 < ce := by unfold ce; split <;> first | assumption | exact zero_lt_one
  have hCe : 0 < Ce := by unfold Ce; split <;> first | assumption | exact zero_lt_one
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun i => c i ce) Finset.univ_nonempty
  refine ⟨c k ce,hc k ce hce,?_⟩
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprof
  choose B hB N hN using fun i : I =>
    law i τe hτe (hτej.trans (hj i (Finset.mem_univ i)))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst hprof ce Ce hce hCe
  obtain ⟨C,hC⟩ := Finite.exists_le B
  obtain ⟨L₀,hL₀⟩ := Finite.exists_le N
  refine ⟨C,(hB j).trans_le (hC j),max L₀ (max 1 ⌈c₀⁻¹⌉₊),?_⟩
  intro L hL T hStanding hStop hFixed β hb hstart hend n bridges O R
  obtain ⟨hle,h1,hlc⟩ := (max_le_iff.mp hL).imp_right max_le_iff.mp
  have hlam := Auxiliary242.lambda_le_one h1 hlc hStanding.1 hb hstart hend
  have hb0 : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num)
    (Auxiliary269.lambda_le_of_stopped h1 hStanding.1 hb hstart hend).1)
  have hn₀ := Auxiliary710.clockScale_pos h1 hb0 hb
  obtain ⟨hn,hu,_⟩ := h_clock_H_mass_dominates_pair_bridge_closure L h1 β hb0 hb 0
    ⟨le_rfl, hn₀.le⟩
  refine ⟨hn,hu,?_,?_⟩
  · intro m
    exact Auxiliary2319.polynomial n hn m q hq fun z hz =>
      (h_clock_geometric_finite_cut n z hn hz m q 3 (by omega) (by omega)).1
  intro i hi hiq
  let idx : I := ⟨i,Finset.mem_Ico.mpr ⟨hi,hiq⟩⟩
  have hearly : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L b → flowTime L b ≤ entryS0 L →
      F20b.EarlyCycleSystem (clockMaxRank q) (1/2) ce 1 Ce L b := by
    intro b hb' hs ht
    have he := (hFixed.2.2.2.2 b hb' hs ht).2.1
    have hp := Auxiliary2319.early_positive (by unfold clockMaxRank; omega) he
    rwa [show ce = earlyErr from ite_eq_left hFixed.2.1, show Ce = Cfixed from ite_eq_left hp]
  let l := (Fin.last i).castSucc
  have hl : l ≠ 0 := by
    intro he
    have he' := congrArg Fin.val he
    simp [l] at he'
    omega
  let m : Fin 3 → Fin (i+2) := ![0,l,0]
  have hm : 2 ≤ (Finset.univ.image m).card :=
    Finset.one_lt_card.mpr ⟨l,Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩,
      0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩,hl⟩
  have bound := (hN idx L ((hL₀ idx).trans hle) T hStanding hearly β hb hstart hend).1 l hl m hm
  have h₂ : |normalizedCycleSum L β (i+2) (markVector [0,l]) - cycleConst (i+2)| ≤
      B idx * flowLambda L β ^ (c idx ce) := by
    simpa only [Real.toNNReal_coe] using
      (le_add_of_nonneg_right (abs_nonneg _)).trans bound
  obtain ⟨hfin,hcyc,hid⟩ := Auxiliary711.identify h1 hb0 hb hn hu hi
  obtain ⟨hint,hrad⟩ := Auxiliary2319.radial i
  refine ⟨hfin,hcyc,hid,hint,?_⟩
  rw [hrad]
  have hmain := hid.trans (Auxiliary2319.norm_rotate hb i)
  exact (congrArg (fun x => |x - cycleConst (i+2)|) hmain).le.trans
    (h₂.trans (mul_le_mul (hC idx)
      (Real.rpow_le_rpow_of_exponent_ge hlam.1 hlam.2 (hk idx (Finset.mem_univ idx)))
      (Real.rpow_nonneg hlam.1.le _) ((hB idx).le.trans (hC idx))))

end Z6
