module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.ConditionalAlternatingExposureChainAux2
import Z6.Proofs.ConditionalAlternatingExposureChainAux5
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.ConditionalAlternatingExposureChainAux
import Z6.Proofs.ConditionalAlternatingExposureChainAux9
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

/-! # The alternating exposure chain: sequential exposure and enlarging the odd domains -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-! ### The identification bound `I^all ≤ I + E_id` -/

namespace Aux8X

open Auxiliary2976.AlternatingCycleLocalPathTestBound

variable {g : ContactGraph} {a : Fin g.n → ℕ}

/-! ### Covariance under translations -/

private theorem evenUnion_shA (z : Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    g.evenUnion (shA z A) = (g.evenUnion A).image (· + z) := by
  unfold ContactGraph.evenUnion
  ext x
  simp only [shA, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, y, hy, rfl⟩
    exact ⟨y, ⟨j, hj, hy⟩, rfl⟩
  · rintro ⟨y, ⟨j, hj, hy⟩, rfl⟩
    exact ⟨j, hj, y, hy, rfl⟩

private theorem shA_inj (z : Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ)) (i j : Fin g.n) :
    shA z A i = shA z A j ↔ A i = A j := by
  show (A i).image (· + z) = (A j).image (· + z) ↔ _
  exact (Finset.image_injective (add_left_injective z)).eq_iff

private theorem etaI_shift (z : Fin 6 → ℤ) (ω : Option (Fin g.n) → Bond → Bool)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    Auxiliary2410.Chain.etaI g (shW z ω) (shA z A) = shW z (Auxiliary2410.Chain.etaI g ω A) := by
  funext i
  simp only [Auxiliary2410.Chain.etaI, shW]
  by_cases h : g.odd i = true
  · simp only [h, ite_true]
    rw [evenUnion_shA, closeAt_shift]
  · have h' : g.odd i = false := by simpa using h
    simp only [h', Bool.false_eq_true, ite_false]

private theorem measurable_etaI (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    Measurable fun ω => Auxiliary2410.Chain.etaI g ω A := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Auxiliary2410.Chain.etaI]
  by_cases h : g.odd i = true
  · simp only [h, ite_true]
    exact (measurable_closeAt _).comp (measurable_pi_apply none)
  · have h' : g.odd i = false := by simpa using h
    simp only [h', Bool.false_eq_true, ite_false]
    exact measurable_pi_apply (some i)

private theorem meas_off (o : Option (Fin g.n)) (U : Finset (Fin 6 → ℤ)) (S : Set (Fin 6 → ℤ)) :
    MeasurableSet {ω : Option (Fin g.n) → Bond → Bool | S ∈ clustersOff U (ω o)} :=
  (Auxiliary45.measurableSet_mem_clustersOff U S).preimage (measurable_pi_apply o)

private theorem meas_cl (o : Option (Fin g.n)) (S : Set (Fin 6 → ℤ)) :
    MeasurableSet {ω : Option (Fin g.n) → Bond → Bool | S ∈ clusters (ω o)} := by
  have := meas_off (g := g) o ∅ S
  simpa only [clustersOff_empty'] using this

private theorem meas_imp (p : Prop) {s : Set (Option (Fin g.n) → Bond → Bool)} (hs : MeasurableSet s) :
    MeasurableSet {ω | p → ω ∈ s} := by
  by_cases hp : p
  · simpa [hp] using hs
  · simp [hp]

private theorem lawI_shift (z : Fin 6 → ℤ) (ω : Option (Fin g.n) → Bond → Bool)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    Auxiliary2410.Chain.lawI g (shW z ω) (shA z A) ↔ Auxiliary2410.Chain.lawI g ω A := by
  simp only [Auxiliary2410.Chain.lawI]
  refine and_congr (forall_congr' fun i => imp_congr_right fun _ => ?_)
    (and_congr (forall_congr' fun i => imp_congr_right fun _ => ?_) ?_)
  · exact mem_clusters_shift (A i) z (ω (some i))
  · rw [evenUnion_shA]
    exact mem_clustersOff_shift _ (A i) z (ω none)
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    rw [shA_inj]

private theorem premL_shift (z : Fin 6 → ℤ) (ω : Option (Fin g.n) → Bond → Bool)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    premL g (shW z ω) (shA z A) ↔ premL g ω A := by
  simp only [premL]
  refine and_congr (forall_congr' fun i => imp_congr_right fun _ => ?_)
    (forall_congr' fun i => imp_congr_right fun _ => ?_)
  · exact mem_clusters_shift (A i) z (ω (some i))
  · rw [evenUnion_shA]
    exact mem_clustersOff_shift _ (A i) z (ω none)

private theorem idL_shift (π : Finpartition (g.parityClass false) × Finpartition (g.parityClass true))
    (z : Fin 6 → ℤ) (ω : Option (Fin g.n) → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    idL g π (shW z ω) (shA z A) ↔ idL g π ω A := by
  simp only [idL]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => forall_congr' fun j => ?_)
  · exact mem_clusters_shift (A i) z (ω none)
  · rw [shA_inj]

private theorem meas_lawI (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    MeasurableSet {ω | Auxiliary2410.Chain.lawI g ω A} := by
  have : {ω | Auxiliary2410.Chain.lawI g ω A} =
      (⋂ i, {ω : Option (Fin g.n) → Bond → Bool | g.odd i = false →
        ω ∈ {ω : Option (Fin g.n) → Bond → Bool |
          (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))}}) ∩
      ((⋂ i, {ω : Option (Fin g.n) → Bond → Bool | g.odd i = true →
        ω ∈ {ω : Option (Fin g.n) → Bond → Bool |
          (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)}}) ∩
      {_ω | ∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j}) := by
    ext ω
    simp [Auxiliary2410.Chain.lawI]
  rw [this]
  exact (MeasurableSet.iInter fun i => meas_imp _ (meas_cl _ _)).inter
    ((MeasurableSet.iInter fun i => meas_imp _ (meas_off _ _ _)).inter (MeasurableSet.const _))

private theorem meas_premL (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    MeasurableSet {ω | premL g ω A} := by
  have : {ω | premL g ω A} =
      (⋂ i, {ω : Option (Fin g.n) → Bond → Bool | i ∈ g.parityClass false →
        ω ∈ {ω : Option (Fin g.n) → Bond → Bool |
          (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))}}) ∩
      (⋂ i, {ω : Option (Fin g.n) → Bond → Bool | i ∈ g.parityClass true →
        ω ∈ {ω : Option (Fin g.n) → Bond → Bool |
          (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)}}) := by
    ext ω
    simp only [premL, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [this]
  exact (MeasurableSet.iInter fun i => meas_imp _ (meas_cl _ _)).inter
    (MeasurableSet.iInter fun i => meas_imp _ (meas_off _ _ _))

private theorem meas_idL (π : Finpartition (g.parityClass false) × Finpartition (g.parityClass true))
    (A : Fin g.n → Finset (Fin 6 → ℤ)) : MeasurableSet {ω | idL g π ω A} := by
  have : {ω | idL g π ω A} =
      (⋂ i, {ω : Option (Fin g.n) → Bond → Bool |
          (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)}) ∩
      {_ω | ∀ i j, A i = A j ↔
        (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)} := by
    ext ω
    simp only [idL, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [this]
  exact (MeasurableSet.iInter fun i => meas_cl _ _).inter (MeasurableSet.const _)

/-- Re-rooting by mass transport, for a test measurable in the configurations. -/
private theorem reroot (L : ℕ) (β : ℝ≥0) (hinc : ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i)
    (i₀ i₁ : Fin g.n)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (H : LabelledTest g a)
    (hlaw : ∀ z ω A, law (shW z ω) (shA z A) ↔ law ω A)
    (hη : ∀ z ω A, η (shW z ω) (shA z A) = shW z (η ω A))
    (hH : ∀ z η A ℓ v, H (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = H η A ℓ v)
    (hlawm : ∀ A, MeasurableSet {ω | law ω A}) (hηm : ∀ A, Measurable fun ω => η ω A)
    (hHm : ∀ A ℓ v, Measurable fun η' => H η' A ℓ v) :
    exposureSum L β g i₀ law η a H = exposureSum L β g i₁ law η a H :=
  exposureSum_reroot L β g i₀ i₁ law η a H hlaw hη hH hlawm
    (fun A => by
      unfold labelledWeight
      exact Measurable.tsum fun ℓ => Measurable.tsum fun v =>
        measurable_const.mul ((hHm A ℓ v).comp (hηm A)))
    (fun i η' A hA => labelledWeight_eq_zero L g a H hinc i η' A hA)

private theorem nonInj_shA (z : Fin 6 → ℤ) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    nonInj g (shA z A) = nonInj g A := by
  have : Set.InjOn (shA z A) (g.parityClass true : Set (Fin g.n)) ↔
      Set.InjOn A (g.parityClass true : Set (Fin g.n)) := by
    rw [Auxiliary164.Ex.inj, Auxiliary164.Ex.inj]
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    rw [shA_inj]
  unfold nonInj
  exact if_congr this rfl rfl

private theorem no_even (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (h : ∀ i, g.odd i = true) : g.n = 1 := by
  rcases hg with ⟨k, rfl⟩ | ⟨r, c, rfl⟩
  · exfalso
    have hr := root.isLt
    have h0 := h ⟨0, by change 0 < 2 * k; change root.val < 2 * k at hr; omega⟩
    simp [ContactGraph.cycle] at h0
  · show r + 1 = 1
    by_contra hr
    have h0 := h ⟨0, by change 0 < r + 1; omega⟩
    have h1 := h ⟨1, by change 1 < r + 1; omega⟩
    cases c <;> simp [ContactGraph.path] at h0 h1

/-! ### The identification bound -/

/-- `I^all ≤ I + E_id` as exposure sums, under the parity exchange and translation invariance. -/
private theorem iall_le_i_ident (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n)
    (hprem : ∀ (r : Fin g.n) (F : LabelledTest g a), Auxiliary164.Ex.Internal F →
      exposureSum L β g r (premL g) (premη g) a F =
        exposureSum L β g r (qL g) (qη g) a (fun η A ℓ v => F η A ℓ v *
          ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))))
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (hb : ∀ l, b l ≤ 1)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l)) (hf1 : ∀ i l S, f i l S ≤ 1)
    (hinv : ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      (fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (Auxiliary2410.stt η A i) : LabelledTest g a) η A ℓ v =
        (fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (Auxiliary2410.stt η A i) : LabelledTest g a)
          (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)) :
    exposureSum L β g root (Auxiliary2410.lawD g (Auxiliary2410.DIall g)) (Auxiliary2410.etaD g (Auxiliary2410.DIall g)) a
        (cutT L β g a γ b f) ≤
      exposureSum L β g root (Auxiliary2410.Chain.lawI g) (Auxiliary2410.Chain.etaI g) a (cutT L β g a γ b f) +
        ∑ π ∈ (Finset.univ.filter fun π :
            Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
              partitionIdentifies π.2),
          exposureSum L β g root (idL g π) (fun ω _ _ => ω none) a
            (withCutoff L β g a γ fun _ _ _ _ => 1) := by
  set H := cutT L β g a γ b f with hHdef
  have hHi : Auxiliary164.Ex.Internal H := Auxiliary2410.Chain.cutProd_internal b f
  have hH1 : ∀ η A ℓ v, H η A ℓ v ≤ withCutoff L β g a γ (fun _ _ _ _ => 1) η A ℓ v :=
    fun η A ℓ v => mul_le_mul_right
      (mul_le_one' (hb _) (Finset.prod_le_one fun i _ => hf1 i _ _)) _
  have hcov : ∀ z η A ℓ v, H (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = H η A ℓ v := Auxiliary2410.cutProd_shift hinv
  have hHm : ∀ A ℓ v, Measurable fun η => H η A ℓ v := Auxiliary2410.cutProd_measurable
  let H'' : LabelledTest g a := fun η A ℓ v => H η A ℓ v * nonInj g A
  have hH''i : Auxiliary164.Ex.Internal H'' := by
    intro η η' A ℓ v h
    show H η A ℓ v * nonInj g A = H η' A ℓ v * nonInj g A
    rw [hHi η η' A ℓ v h]
  have hcov'' : ∀ z η A ℓ v, H'' (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))
      (fun i s => v i s + z) = H'' η A ℓ v := fun z η A ℓ v => by
    show H _ _ _ _ * nonInj g (shA z A) = H η A ℓ v * nonInj g A
    rw [hcov, nonInj_shA]
  have hHm'' : ∀ A ℓ v, Measurable fun η => H'' η A ℓ v := fun A ℓ v => (hHm A ℓ v).mul_const _
  have hcov1 : ∀ z η A ℓ v, (withCutoff L β g a γ fun _ _ _ _ => 1 : LabelledTest g a)
      (shW z η) (shA z A) (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun i s => v i s + z) =
      (withCutoff L β g a γ fun _ _ _ _ => 1 : LabelledTest g a) η A ℓ v := by
    intro z η A ℓ v
    unfold withCutoff
    rw [Auxiliary2410.cutoffWeight_shift]
  have hm1 : ∀ A ℓ v, Measurable fun η =>
      (withCutoff L β g a γ fun _ _ _ _ => 1 : LabelledTest g a) η A ℓ v := by
    intro A ℓ v
    unfold withCutoff
    exact measurable_const
  -- the zero case
  have hzero : ∀ r, (∀ i j, g.odd i = true → g.odd j = true → i = j) →
      exposureSum L β g r (premL g) (premη g) a H'' = 0 := by
    intro r h
    have : H'' = fun _ _ _ _ => 0 := by
      funext η A ℓ v
      show H η A ℓ v * nonInj g A = 0
      rw [nonInj_zero h, mul_zero]
    rw [this, exposureSum_zero]
  have hsplit := fun r => prem_split L β r H hHi
  by_cases hodd : ∃ o, g.odd o = true
  · by_cases hev : ∃ e, g.odd e = false
    · obtain ⟨o, ho⟩ := hodd
      obtain ⟨e, he⟩ := hev
      have hinc := Auxiliary2410.hinc_all g hg (Auxiliary2410.two_le_of_parities g ho he)
      have step3 : exposureSum L β g e (premL g) (premη g) a H'' ≤
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
                partitionIdentifies π.2),
            exposureSum L β g root (idL g π) (fun ω _ _ => ω none) a
              (withCutoff L β g a γ fun _ _ _ _ => 1) := by
        rw [reroot L β hinc e o (premL g) (premη g) H'' premL_shift etaI_shift hcov'' meas_premL
          measurable_etaI hHm'', hprem o H'' hH''i]
        refine (Auxiliary164.exposure_mono L β g o _ _ a _ H'' fun η A ℓ v =>
          mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (Auxiliary164.tilt_le_one L β g A))).trans ?_
        refine (q_le_ident L β hβ γ hg o ho b f hf hHi hH1).trans_eq ?_
        refine Finset.sum_congr rfl fun π _ => ?_
        exact reroot L β hinc o root (idL g π) (fun ω _ _ => ω none) _ (idL_shift π)
          (fun _ _ _ => rfl) hcov1 (meas_idL π) (fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply none) hm1
      calc exposureSum L β g root (Auxiliary2410.lawD g (Auxiliary2410.DIall g)) (Auxiliary2410.etaD g (Auxiliary2410.DIall g))
            a H
          = exposureSum L β g e (Auxiliary2410.lawD g (Auxiliary2410.DIall g)) (Auxiliary2410.etaD g (Auxiliary2410.DIall g))
            a H := Auxiliary2410.exposureSum_lawD_reroot L β g hinc root e a (Auxiliary2410.DIall g)
              (Auxiliary2410.DIall_shA g) H hcov hHm
        _ ≤ exposureSum L β g e (premL g) (premη g) a H :=
            iall_le_prem L β hβ γ hg e (Or.inl he) b f hf hHi
        _ = exposureSum L β g e (Auxiliary2410.Chain.lawI g) (Auxiliary2410.Chain.etaI g) a H +
            exposureSum L β g e (premL g) (premη g) a H'' := hsplit e
        _ ≤ _ := by
            rw [reroot L β hinc e root (Auxiliary2410.Chain.lawI g) (Auxiliary2410.Chain.etaI g) H lawI_shift
              etaI_shift hcov meas_lawI measurable_etaI hHm]
            exact add_le_add (le_refl _) step3
    · push Not at hev
      have hall : ∀ i, g.odd i = true := fun i => by simpa using hev i
      have hn := no_even hg root hall
      have h1 : ∀ i j : Fin g.n, i = j := fun i j => Fin.ext (by
        have := i.isLt
        have := j.isLt
        omega)
      calc _ ≤ exposureSum L β g root (premL g) (premη g) a H :=
            iall_le_prem L β hβ γ hg root (Or.inr hn) b f hf hHi
        _ = _ := hsplit root
        _ ≤ _ := by
            rw [hzero root fun i j _ _ => h1 i j, add_zero]
            exact le_self_add
  · push Not at hodd
    have hr : g.odd root = false := by simpa using hodd root
    calc _ ≤ exposureSum L β g root (premL g) (premη g) a H :=
          iall_le_prem L β hβ γ hg root (Or.inl hr) b f hf hHi
      _ = _ := hsplit root
      _ ≤ _ := by
          rw [hzero root fun i j hi _ => absurd hi (by simp [hodd i]), add_zero]
          exact le_self_add

end Aux8X

/-- cyc:comparison -/
theorem Auxiliary2410.alternating_chain_iall_le_ie (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      (g.odd root = false ∨ Inv F) →
        exposureIall L β g root a (cut F) ≤ exposureIe L β g root a (cut F) := by
  intro Shape Labels state cut Inv b hb f hfm hf1 F hguard
  exact Auxiliary2410.iall_le_ie_cutProd hβ γ g hg root a b hb f hfm hf1 hguard

/-- cyc:comparison -/
theorem Auxiliary2410.alternating_chain_i_le_iall (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      exposureI L β g root a (cut F) ≤ exposureIall L β g root a (cut F) := by
  intro Shape Labels state cut b hb f hfm hf1 F
  exact Auxiliary2410.Chain.i_le_iall hβ hg root a (Auxiliary2410.cutProd L β g a γ b f)
    (Auxiliary2410.Chain.cutProd_internal b f) (Auxiliary2410.cutProd_le_one hb hf1) (Auxiliary2410.cutProd_mono hβ hfm)

/-- cyc:comparison -/
theorem Auxiliary2410.alternating_chain_joint (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureI L β g root a (cut joint) ≤ exposureIe L β g root a (cut joint) := by
  intro Shape Labels state cut Inv b hb f hfm hf1 h hhm hh1 joint hguard
  have h1 := Auxiliary2410.Chain.i_le_iall hβ hg root a (Auxiliary2410.cutJoint L β g a γ b f h)
    (Auxiliary2410.Chain.cutJoint_internal b f h) (Auxiliary2410.cutJoint_le_one hb hf1 hh1)
    (Auxiliary2410.cutJoint_mono hβ hfm hhm)
  refine h1.trans (Auxiliary2410.iall_le_ie_cutJoint hβ hg root hb hfm hf1 hhm hh1 ?_)
  refine hguard.imp id fun hinv z η A ℓ v => ?_
  change withCutoff L β g a γ joint η A ℓ v = withCutoff L β g a γ joint _ _ _ _
  unfold withCutoff
  rw [hinv z η A ℓ v]
  congr 1
  exact (Auxiliary2410.cutoffWeight_shift L β g γ z A).symm

set_option linter.unusedVariables false in
/-- cyc:comparison#alternating-chain, conditional on the labelled parity exchange for any odd pattern.
The identification bound: re-rooted at an even position, Harris on the odd class bounds `I^all` by
`I` plus the part of the exchanged sum where two odd shapes coincide; re-rooted at an odd
position, the parity exchange, the tilt bound and Harris on the even class bound that part by the
identified graphs whose odd partition identifies. -/
theorem conditional_alternating_exposure_chain_of_inputs
    (h_labelled_parity_exchange_any_odd_pattern : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
      (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a)
      (hF : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
        F η A ℓ v = F η' A ℓ v),
      let tilted : LabelledTest g a := fun η A ℓ v => F η A ℓ v *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
      exposureSum L β g root
          (fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
            (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)))
          (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F =
        exposureSum L β g root
          (fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
          (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a tilted)
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      let I := exposureI L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      I ≤ Iall ∧
      ((g.odd root = false ∨ Inv F) → Iall ≤ exposureIe L β g root a (cut F)) ∧
      (Inv F → Iall ≤ I +
        ∑ π ∈ (Finset.univ.filter fun π :
            Finpartition (g.parityClass false) ×
            Finpartition (g.parityClass true) => partitionIdentifies π.2),
          identifiedG L β g root a γ π.1 π.2) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureI L β g root a (cut joint) ≤ exposureIe L β g root a (cut joint) := by
  intro Shape Labels state cut Inv b hb f hfm hf1 F I Iall
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Auxiliary2410.alternating_chain_i_le_iall L β hβ γ g hg root a
    exact h b hb f hfm hf1
  · have h := Auxiliary2410.alternating_chain_iall_le_ie L β hβ γ g hg root a
    exact h b hb f hfm hf1
  · intro hinv
    have key := Aux8X.iall_le_i_ident L β hβ γ hg root
      (fun r F' hF' => h_labelled_parity_exchange_any_odd_pattern L β hβ g hg r a F' hF')
      b hb f hfm hf1 hinv
    have hIfin : exposureSum L β g root (Auxiliary2410.Chain.lawI g) (Auxiliary2410.Chain.etaI g) a
        (Aux8X.cutT L β g a γ b f) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (Auxiliary2410.Chain.i_le_iall_sum hβ hg root _
        (Auxiliary2410.Chain.cutProd_internal b f) (Auxiliary2410.cutProd_mono hβ hfm))
      exact (lt_of_le_of_lt (Auxiliary164.exposure_mono L β g root _ _ a _ (fun _ _ _ _ => 1)
        (Auxiliary2410.cutProd_le_one hb hf1)) (Auxiliary2410.Chain.iall_one_finite hβ hg root a)).ne
    have hG : ∀ π : Finpartition (g.parityClass false) × Finpartition (g.parityClass true),
        exposureSum L β g root (Aux8X.idL g π) (fun ω _ _ => ω none) a
          (withCutoff L β g a γ fun _ _ _ _ => 1) ≠ ⊤ := by
      intro π
      refine (lt_of_le_of_lt (Auxiliary164.exposure_mono L β g root _ _ a _ (fun _ _ _ _ => 1)
        (Auxiliary164.withCutoff_le_one L β g a γ _ fun _ _ _ _ => le_rfl)) ?_).ne
      exact Auxiliary164.raw_finite hβ g root a (Auxiliary164.conn_of_hg g hg) _ _ Finset.univ
        fun ω A hA => ⟨fun i _ => hA.1 i, fun i hi => absurd (Finset.mem_univ i) hi⟩
    have hu := Auxiliary164.exposureUnit_nonneg hβ g a
    simp only [I, Iall]
    unfold exposureIall exposureI identifiedG
    rw [← Finset.sum_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hu
    rw [← ENNReal.toReal_sum fun π _ => hG π,
      ← ENNReal.toReal_add hIfin (ENNReal.sum_ne_top.2 fun π _ => hG π)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hIfin, ENNReal.sum_ne_top.2 fun π _ => hG π⟩)
      key
  · have h := Auxiliary2410.alternating_chain_joint L β hβ γ g hg root a
    exact h b hb f hfm hf1

end Z6
