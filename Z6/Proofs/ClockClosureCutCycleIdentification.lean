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
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Proofs.ClockClosureCutCycleSeedExposure
import Z6.Proofs.ClockClosureCutCyclePointwiseCount
import Z6.Proofs.ClockClosureCutCycleSwitch
import Z6.Proofs.ClockPairBridgeRemainderGLawReroot
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.TwoPoint.Translation

/-!
# Closure of the cut clock functional is the decorated cycle

The seed exposure form, the pointwise cut count and the switching are combined with the mass
transport that moves the root from the seed to the closing cluster, and with the constants `U_(2k)
= n^(2k-2) a^(2k-2) U_2`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
open Z6.TreeWitnesses (Site)

namespace Z6
namespace B1d

open Auxiliary2976.AlternatingCycleLocalPathTestBound

private noncomputable def chainPos (E : Finset Bond) (b c u : Site) : ℕ :=
  (pivotalBonds (fun e => decide (e ∈ E)) b c ∩
    pivotalBonds (fun e => decide (e ∈ E)) b u).ncard

private def seedGaps (k N : ℕ) (S : Finset ℕ) (p : Fin (2 * k)) : ℕ :=
  if p.val = 0 then 0 else
    ((Finset.range N).filter fun e =>
      e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card

private def seedPos (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ) (t : ℕ) : Fin (2 * k) :=
  ⟨((S.filter fun e => e < t).card + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩

private noncomputable def Gf (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞)
    (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) : ℝ≥0∞ :=
  ∑ S ∈ (Finset.range N).powersetCard (2 * k - 2), ∑ v : Fin i → F,
    Φ (seedGaps k N S) (fun s => seedPos k hk S (chainPos E b c (v s : Site)))

private noncomputable def Tt (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) :
    LabelledTest (ContactGraph.cycle 1) (fun l => if l.val = 0 then 2 else 0) :=
  fun η A ℓ _ =>
    Gf k hk i Φ (A ⟨1, show 1 < 2 * 1 by norm_num⟩)
      ((TreeWitnesses.toBonds (A ⟨1, show 1 < 2 * 1 by norm_num⟩).sym2).filter fun e =>
        η ⟨1, show 1 < 2 * 1 by norm_num⟩ e = true)
      (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1
      (pivotalDist (η ⟨1, show 1 < 2 * 1 by norm_num⟩) (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2
        (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1)

private theorem pivBonds_shift (z x y : Site) (cfg : Bond → Bool) :
    pivotalBonds (shiftConfig z cfg) (x + z) (y + z) =
      (bondTranslate z) '' pivotalBonds cfg x y := by
  classical
  have hup (e : Bond) :
      Function.update (shiftConfig z cfg) (bondTranslate z e) false =
        shiftConfig z (Function.update cfg e false) := by
    funext e'
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e'
    by_cases h : a = e <;> simp [h, shiftConfig_apply_bondTranslate]
  ext e
  obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e
  simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, pivotalBonds, Set.mem_ofPred_eq,
    shiftConfig_apply_bondTranslate, hup, add_mem_cluster_shiftConfig_iff]

private theorem mem_map_bt (z : Site) (E : Finset Bond) (a : Bond) :
    bondTranslate z a ∈ E.map (bondTranslate z).toEmbedding ↔ a ∈ E := by
  simp

private theorem chainPos_shift (z : Site) (E : Finset Bond) (b c u : Site) :
    chainPos (E.map (bondTranslate z).toEmbedding) (b + z) (c + z) (u + z) =
      chainPos E b c u := by
  classical
  have hω : (fun e => decide (e ∈ E.map (bondTranslate z).toEmbedding)) =
      shiftConfig z (fun e => decide (e ∈ E)) := by
    funext e
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e
    rw [shiftConfig_apply_bondTranslate]
    simp only [mem_map_bt]
  unfold chainPos
  rw [hω, pivBonds_shift, pivBonds_shift, ← Set.image_inter (bondTranslate z).injective,
    Set.ncard_image_of_injective _ (bondTranslate z).injective]

private theorem Gf_shift (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞)
    (z : Site) (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    Gf k hk i Φ (F.image (· + z)) (E.map (bondTranslate z).toEmbedding) (b + z) (c + z) N =
      Gf k hk i Φ F E b c N := by
  classical
  unfold Gf
  refine Finset.sum_congr rfl fun S _ => ?_
  let e : F ≃ (F.image (· + z) : Finset Site) :=
    (Equiv.addRight z).subtypeEquiv (fun x => by simp)
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ (fun v => ?_)).symm
  show _ = Φ _ (fun s => seedPos k hk S (chainPos _ _ _ ((v s : Site) + z)))
  simp only [chainPos_shift]

private theorem filter_shift (z : Site) (F : Finset Site) (η : Bond → Bool) :
    (TreeWitnesses.toBonds (F.image (· + z)).sym2).filter (fun e => shiftConfig z η e = true) =
      ((TreeWitnesses.toBonds F.sym2).filter fun e => η e = true).map
        (bondTranslate z).toEmbedding := by
  classical
  have hm : ∀ a : Bond, (bondTranslate z a).1 ∈ (F.image (· + z)).sym2 ↔ a.1 ∈ F.sym2 := by
    intro a
    simp only [Finset.mem_sym2_iff]
    constructor
    · intro h x hx
      have := h (x + z) (Sym2.mem_map.2 ⟨x, hx, rfl⟩)
      simpa [Finset.mem_image] using this
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hy
      exact Finset.mem_image.2 ⟨x, h x hx, rfl⟩
  ext e
  obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e
  rw [mem_map_bt]
  simp only [Finset.mem_filter, TreeWitnesses.mem_toBonds, hm, shiftConfig_apply_bondTranslate]

private theorem Tt_shift (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (z : Site)
    (η : Fin (ContactGraph.cycle 1).n → Bond → Bool)
    (A : Fin (ContactGraph.cycle 1).n → Finset Site)
    (ℓ : Fin (ContactGraph.cycle 1).m → Site × Site)
    (v : (j : Fin (ContactGraph.cycle 1).n) →
      Fin ((fun l : Fin (ContactGraph.cycle 1).n => if l.val = 0 then 2 else 0) j) → Site) :
    Tt k hk i Φ (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
        (fun j s => v j s + z) = Tt k hk i Φ η A ℓ v := by
  have hf := filter_shift z (A ⟨1, show 1 < 2 * 1 by norm_num⟩)
    (η ⟨1, show 1 < 2 * 1 by norm_num⟩)
  have hp := Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound.aux30_pivotalDist_shift z
    (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1
    (η ⟨1, show 1 < 2 * 1 by norm_num⟩)
  unfold Tt
  refine Eq.trans ?_ (Gf_shift k hk i Φ z _ _ _ _ _)
  congr 1

private theorem Tt_meas (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞)
    (A : Fin (ContactGraph.cycle 1).n → Finset Site)
    (ℓ : Fin (ContactGraph.cycle 1).m → Site × Site)
    (v : (j : Fin (ContactGraph.cycle 1).n) →
      Fin ((fun l : Fin (ContactGraph.cycle 1).n => if l.val = 0 then 2 else 0) j) → Site) :
    Measurable fun cfg : Bond → Bool => Tt k hk i Φ (fun _ => cfg) A ℓ v := by
  classical
  unfold Tt
  set F := A ⟨1, show 1 < 2 * 1 by norm_num⟩
  set S0 := TreeWitnesses.toBonds F.sym2
  set b := (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2
  set c := (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1
  let H : (S0 → Bool) × ℕ → ℝ≥0∞ := fun p =>
    Gf k hk i Φ F (S0.filter fun e => ∃ h : e ∈ S0, p.1 ⟨e, h⟩ = true) b c p.2
  have hm : Measurable fun cfg : Bond → Bool => ((fun e : S0 => cfg e.1), pivotalDist cfg b c) :=
    (Measurable.of_eval fun e => measurable_pi_apply _).prodMk
      (Auxiliary107.pivotalDist_measurable _ _)
  have hH : Measurable H := measurable_of_countable H
  convert hH.comp hm using 1
  funext cfg
  show Gf k hk i Φ F _ b c _ = Gf k hk i Φ F _ b c _
  congr 1
  apply Finset.filter_congr
  intro e he
  simp [he]

private theorem reroot_gen {k : ℕ} [NeZero k] (L : ℕ) (β : ℝ≥0)
    (i₀ i₁ : Fin (ContactGraph.cycle k).n) (a : Fin (ContactGraph.cycle k).n → ℕ)
    (F : LabelledTest (ContactGraph.cycle k) a)
    (hF : ∀ z η A ℓ v, F (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = F η A ℓ v)
    (hFm : ∀ A ℓ v, Measurable fun cfg : Bond → Bool => F (fun _ => cfg) A ℓ v) :
    exposureSum L β (ContactGraph.cycle k) i₀
        (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
        (fun ω _ _ => ω none) a F =
      exposureSum L β (ContactGraph.cycle k) i₁
        (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
        (fun ω _ _ => ω none) a F := by
  classical
  have hinc : ∀ i, ∃ e, ((ContactGraph.cycle k).ends e).1 = i ∨
      ((ContactGraph.cycle k).ends e).2 = i := fun i => ⟨i, Or.inl rfl⟩
  have hlaw : ∀ (z : Fin 6 → ℤ) (ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool)
      (A : Fin (ContactGraph.cycle k).n → Finset (Fin 6 → ℤ)),
      ((∀ i, ((shA z A i : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) ∈ clusters (shW z ω none)) ∧
        Function.Injective (shA z A)) ↔
      ((∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A) := by
    intro z ω A
    refine and_congr (forall_congr' fun i => mem_clusters_shift (A i) z (ω none)) ?_
    constructor
    · intro h i i' hii
      apply h
      show (A i).image (· + z) = (A i').image (· + z)
      rw [hii]
    · intro h i i' hii
      exact h (Finset.image_injective (add_left_injective z) hii)
  have hlawm : ∀ A : Fin (ContactGraph.cycle k).n → Finset (Fin 6 → ℤ),
      MeasurableSet {ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool |
        (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A} := by
    intro A
    have h1 : MeasurableSet {ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool |
        ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)} := by
      have : {ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool |
          ∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)} =
          ⋂ i, (fun ω : Option (Fin (ContactGraph.cycle k).n) → Bond → Bool => ω none) ⁻¹'
            {c : Bond → Bool | (A i : Set (Fin 6 → ℤ)) ∈ clusters c} := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (Auxiliary2986.ClockPairBridgeRemainderDecoratedUpperBound.aux32_measurableSet_mem_clusters
          (A i)).preimage (measurable_pi_apply none)
    exact h1.inter (MeasurableSet.const _)
  exact exposureSum_reroot L β (ContactGraph.cycle k) i₀ i₁
    (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) a F hlaw (fun z ω A => rfl) hF hlawm
    (fun A => by
      unfold labelledWeight
      refine Measurable.tsum fun ℓ => Measurable.tsum fun v => ?_
      exact measurable_const.mul ((hFm A ℓ v).comp (measurable_pi_apply none)))
    (fun i η' A hA => labelledWeight_eq_zero L (ContactGraph.cycle k) a F hinc i η' A hA)

private theorem unit_eq {L : ℕ} {β : ℝ≥0} (hs : 0 < switchingFactor L β) (q : ℕ) :
    cycleUnitU L β (q + 2) =
      clockScale L β ^ q * switchingFactor L β ^ q * cycleUnitU L β 2 := by
  rw [← mul_pow, show clockScale L β * switchingFactor L β = flowG L β * chiReal L β from
    div_mul_cancel₀ _ hs.ne']
  simp only [cycleUnitU, pow_add]
  ring

private theorem const_eq {L : ℕ} {β : ℝ≥0} (hs : 0 < switchingFactor L β) (k : ℕ) (hk : 1 ≤ k) :
    ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) * ENNReal.ofReal ((clockScale L β ^ (2 * k - 2))⁻¹) =
      ENNReal.ofReal ((cycleUnitU L β (2 * k))⁻¹) *
        ENNReal.ofReal (switchingFactor L β ^ (2 * k - 2)) := by
  have hU : cycleUnitU L β (2 * k) =
      clockScale L β ^ (2 * k - 2) * switchingFactor L β ^ (2 * k - 2) * cycleUnitU L β 2 := by
    have := unit_eq hs (2 * k - 2)
    rwa [show 2 * k - 2 + 2 = 2 * k by omega] at this
  have heven : Even (2 * k - 2) := ⟨k - 1, by omega⟩
  have hx : 0 ≤ (clockScale L β ^ (2 * k - 2))⁻¹ := inv_nonneg.2 (heven.pow_nonneg _)
  have ha : 0 < switchingFactor L β ^ (2 * k - 2) := pow_pos hs _
  have hy : ENNReal.ofReal ((switchingFactor L β ^ (2 * k - 2))⁻¹) *
      ENNReal.ofReal (switchingFactor L β ^ (2 * k - 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one]
  rw [hU, mul_inv, mul_inv, ENNReal.ofReal_mul (mul_nonneg hx (inv_nonneg.2 ha.le)),
    ENNReal.ofReal_mul hx]
  generalize ENNReal.ofReal ((clockScale L β ^ (2 * k - 2))⁻¹) = x at *
  generalize ENNReal.ofReal ((switchingFactor L β ^ (2 * k - 2))⁻¹) = y at *
  generalize ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) = z at *
  generalize ENNReal.ofReal (switchingFactor L β ^ (2 * k - 2)) = w at *
  calc z * x = x * z * (y * w) := by rw [hy]; ring
    _ = _ := by ring

end B1d

open Z6.B1d in
theorem clock_closure_cut_cycle_identification {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) :
    let n := clockScale L β
    let weight (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
            ∂percolationMeasure L β
    let chainPos (E : Finset Bond) (b c u : Site) : ℕ :=
      (pivotalBonds (fun e => decide (e ∈ E)) b c ∩
        pivotalBonds (fun e => decide (e ∈ E)) b u).ncard
    let seedGaps (N : ℕ) (S : Finset ℕ) (p : Fin (2 * k)) : ℕ :=
      if p.val = 0 then 0 else
        ((Finset.range N).filter fun e =>
          e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card
    let seedPos (S : Finset ℕ) (t : ℕ) : Fin (2 * k) :=
      ⟨((S.filter fun e => e < t).card + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let closure : ℝ≥0∞ :=
      ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N : ℕ, F18.seedClockMass L β F E b c N *
          (weight F b c * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) *
          (ENNReal.ofReal ((n ^ (2 * k - 2))⁻¹) *
            ∑ S ∈ (Finset.range N).powersetCard (2 * k - 2), ∑ v : Fin i → F,
              Φ (seedGaps N S) (fun s => seedPos S (chainPos E b c (v s : Site))))
    let g := ContactGraph.cycle k
    let law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset Site) → Prop :=
      fun ω A => (∀ l, (A l : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A
    let marks (π : Fin i → Fin (2 * k)) : Fin g.n → ℕ := fun l =>
      (if l.val = 0 then 2 else 0) + (Finset.univ.filter fun s => (π s).val = l.val).card
    let cycleGaps (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (p : Fin (2 * k)) :
        ℕ :=
      if p.val = 0 then 0 else
        pivotalDist (η p) (ℓ ((finRotate (2 * k)).symm p)).2 (ℓ p).1
    closure = ENNReal.ofReal ((cycleUnitU L β (2 * k))⁻¹) *
      ∑ π : Fin i → Fin (2 * k),
        if ∀ s, (π s).val ≠ 0 then
          exposureSum L β g ⟨0, show 0 < 2 * k by omega⟩ law (fun ω _ _ => ω none) (marks π)
            (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π)
        else 0 := by
  intro n weight chainPos' seedGaps' seedPos' closure g law marks cycleGaps
  have hs : 0 < switchingFactor L β :=
    div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (NNReal.coe_pos.mpr hβ0) (entryJ_pos hL))))
  have h4 := ClockClosureCutCycleIdentification.closure_cut_switch_of_pointwise
    ClockClosureCutCycleIdentification.closure_cut_pointwise hL hβ0 hβ k hk i Φ
  have h2 : (∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N : ℕ, F18.seedClockMass L β F E b c N * weight F b c * Gf k hk i Φ F E b c N) =
      exposureSum L β (ContactGraph.cycle 1) ⟨1, show 1 < 2 * 1 by norm_num⟩
        (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
        (fun ω _ _ => ω none) (fun l => if l.val = 0 then 2 else 0) (Tt k hk i Φ) :=
    ClockClosureCutCycleIdentification.closure_seed_exposure hβ (Gf k hk i Φ)
  have h3 := reroot_gen (k := 1) L β ⟨1, show 1 < 2 * 1 by norm_num⟩
    ⟨0, show 0 < 2 * 1 by norm_num⟩ _ (Tt k hk i Φ) (Tt_shift k hk i Φ) (Tt_meas k hk i Φ)
  have h1 : closure = ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) *
      ENNReal.ofReal ((n ^ (2 * k - 2))⁻¹) *
      ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N : ℕ, F18.seedClockMass L β F E b c N * weight F b c * Gf k hk i Φ F E b c N := by
    have key : ∀ a b d K1 K2 : ℝ≥0∞, a * (b * K1) * (K2 * d) = K1 * K2 * (a * b * d) := by
      intros; ring
    have : closure = ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
        ∑ b ∈ F, ∑ c ∈ F, ∑' N : ℕ,
          (ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) * ENNReal.ofReal ((n ^ (2 * k - 2))⁻¹)) *
            (F18.seedClockMass L β F E b c N * weight F b c * Gf k hk i Φ F E b c N) :=
      tsum_congr fun F => Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => tsum_congr fun N => key _ _ _ _ _
    rw [this]
    simp only [ENNReal.tsum_mul_left, ← Finset.mul_sum]
  rw [h1, h2, h3, h4, ← mul_assoc, const_eq hs k hk]
  rfl

end Z6
