module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux3
import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux

/-!
# Cutting an alternating exposure into two runs
After conditioning on the even endpoints, all configurations in the complementary run have their
original independent laws.
-/

public section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
open Classical

namespace Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
noncomputable section

private abbrev X := Fin 6 → ℤ
private abbrev Conf := Bond → Bool
private abbrev Tuple (g : ContactGraph) := Fin g.n → Finset X
private abbrev Labels (g : ContactGraph) := Fin g.m → X × X
private abbrev Eff (g : ContactGraph) := Fin g.n → Conf
private abbrev Env (g : ContactGraph) := Option (Fin g.n) → Conf
private abbrev Test (g : ContactGraph) := Eff g → Tuple g → Labels g → ℝ≥0∞
private abbrev vol (g : ContactGraph) (a : Fin g.n → ℕ) (A : Tuple g) :=
  ∏ i, ((A i).card : ℝ≥0∞) ^ a i

private noncomputable def clusterIndicator (g : ContactGraph) (A : Tuple g) (i : Fin g.n)
    (ω : Conf) : ℝ≥0∞ :=
  if (if g.odd i then (A i : Set X) ∈ clustersOff (g.evenNeighbourUnion A i) ω
      else (A i : Set X) ∈ clusters ω) then 1 else 0

private theorem measurable_clusterIndicator (g : ContactGraph) (A : Tuple g) (i : Fin g.n) :
    Measurable (clusterIndicator g A i) := by
  unfold clusterIndicator
  apply Measurable.ite _ measurable_const measurable_const
  split
  · exact Auxiliary45.measurableSet_mem_clustersOff _ _
  · change MeasurableSet {ω : Conf | ∃ x, cluster ω x = (A i : Set X)}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _

private theorem prod_clusterIndicator (g : ContactGraph) (A : Tuple g) (ω : Env g) :
    (∏ i, clusterIndicator g A i (ω (some i))) =
      if lawIe g ω A then 1 else 0 := by
  by_cases h : lawIe g ω A
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i _
    cases e : g.odd i
    · simp [clusterIndicator, e, h.1 i e]
    · simp [clusterIndicator, e, h.2 i e]
  · rw [ite_eq_right h]
    have he : ∃ i, ¬ (if g.odd i then (A i : Set X) ∈
        clustersOff (g.evenNeighbourUnion A i) (ω (some i)) else (A i : Set X) ∈ clusters (ω (some i))) := by
      by_contra! he
      apply h
      exact ⟨fun i hi => by simpa only [hi, Bool.false_eq_true, ite_false] using he i,
        fun i hi => by simpa only [hi, ite_true] using he i⟩
    obtain ⟨i, hi⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private abbrev contactFactors (L : ℕ) (g : ContactGraph) (A : Tuple g) (ℓ : Labels g) :=
  ∏ e, Auxiliary170.edgeWeight L (A (g.ends e).1) (A (g.ends e).2) (ℓ e)

private noncomputable def testedLaw (L : ℕ) (β : ℝ≥0) (g : ContactGraph)
    (F : Test g) (A : Tuple g) (ℓ : Labels g) :=
  ∫⁻ ω : Env g, (∏ i, clusterIndicator g A i (ω (some i))) * F (etaIe g ω A) A ℓ
    ∂Measure.pi fun _ => percolationMeasure L β

private theorem raw_atom (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (a : Fin g.n → ℕ) (F : Test g) (hF : ∀ A ℓ, Measurable fun η => F η A ℓ) :
    exposureSum L β g r (lawIe g) (etaIe g) a (fun η A ℓ _ => F η A ℓ) =
      ∑' A : Tuple g, if (0 : X) ∈ A r then
        ((∑' ℓ, contactFactors L g A ℓ * testedLaw L β g F A ℓ) * vol g a A) /
          ((A r).card : ℝ≥0∞) else 0 := by
  unfold exposureSum
  let μ := Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β
  have hm (A : Tuple g) : Measurable (fun ω : Env g =>
      if lawIe g ω A ∧ (0 : X) ∈ A r then
        labelledWeight L g a (fun η A ℓ _ => F η A ℓ) (etaIe g ω A) A /
          ((A r).card : ℝ≥0∞) else 0) := by
    refine Measurable.ite ((measurableSet_lawIe g A).inter (MeasurableSet.const _)) ?_ measurable_const
    exact (measurable_labelledWeight L g a _ (fun A ℓ _ => hF A ℓ) A).div_const _
  rw [lintegral_tsum (fun A => (hm A).aemeasurable)]
  refine tsum_congr fun A => ?_
  by_cases hA : (0 : X) ∈ A r
  · simp only [hA, and_true, ite_true]
    have e (ω : Env g) :
        (if lawIe g ω A then labelledWeight L g a (fun η A ℓ _ => F η A ℓ)
          (etaIe g ω A) A / ((A r).card : ℝ≥0∞) else 0) =
        ∑' ℓ, (contactFactors L g A ℓ * vol g a A / ((A r).card : ℝ≥0∞)) *
          ((∏ i, clusterIndicator g A i (ω (some i))) * F (etaIe g ω A) A ℓ) := by
      rw [prod_clusterIndicator]
      by_cases hh : lawIe g ω A
      · simp only [ite_eq_left hh, one_mul]
        have he : labelledWeight L g a (fun η A ℓ _ => F η A ℓ) (etaIe g ω A) A =
            ∑' ℓ, contactFactors L g A ℓ * vol g a A * F (etaIe g ω A) A ℓ :=
          Auxiliary170.label_integrand L g a A (fun ℓ => F (etaIe g ω A) A ℓ) (etaIe g ω A)
        rw [he, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun _ => by simp only [div_eq_mul_inv]; ac_rfl
      · simp [hh]
    simp_rw [e]
    have hmeas (ℓ : Labels g) : Measurable fun ω : Env g =>
        (∏ i, clusterIndicator g A i (ω (some i))) * F (etaIe g ω A) A ℓ :=
      (Finset.measurable_prod _ fun i _ => (measurable_clusterIndicator g A i).comp
        (measurable_pi_apply (some i))).mul ((hF A ℓ).comp (measurable_etaIe g A))
    have hmeas' (ℓ : Labels g) : AEMeasurable (fun ω : Env g =>
        (contactFactors L g A ℓ * vol g a A / ((A r).card : ℝ≥0∞)) *
        ((∏ i, clusterIndicator g A i (ω (some i))) * F (etaIe g ω A) A ℓ)) μ :=
      (measurable_const.mul (hmeas ℓ)).aemeasurable
    rw [lintegral_tsum hmeas']
    simp_rw [lintegral_const_mul _ (hmeas _)]
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun _ => by unfold testedLaw; simp only [div_eq_mul_inv]; ac_rfl
  · simp [hA]

private def splitOption {ι κ σ : Type*} (e : ι ⊕ κ ≃ σ) : (Option ι ⊕ κ) ≃ Option σ where
  toFun := Sum.elim (Option.map fun i => e (.inl i)) (fun j => some (e (.inr j)))
  invFun := fun o => o.elim (.inl none) (fun i => (e.symm i).elim (fun j => .inl (some j)) .inr)
  left_inv := by
    rintro (i | j)
    · cases i <;> simp
    · simp
  right_inv := by
    rintro (⟨⟩ | i)
    · rfl
    · cases h : e.symm i with
      | inl j => simp [h, ← e.symm_apply_eq.mp h]
      | inr j => simp [h, ← e.symm_apply_eq.mp h]

private theorem prod_integral {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : κ → Ω → ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) :
    (∫⁻ η : κ → Ω, ∏ i, w i (η i) ∂Measure.pi fun _ => μ) =
      ∏ i, ∫⁻ ω, w i ω ∂μ := by
  have h := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (ω : κ → Ω) => w i (ω i))
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ => μ) (fun i => (hw i).aemeasurable))
    (fun i => (hw i).comp (measurable_pi_apply i))
  simpa only [(measurePreserving_eval (fun _ => μ) _).lintegral_comp (hw _)] using h

private theorem lintegral_split {ι κ σ Ω : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    [MeasurableSpace Ω] (e : ι ⊕ κ ≃ σ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : (Option ι → Ω) → ℝ≥0∞) (hf : Measurable f) (w : κ → Ω → ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) :
    (∫⁻ η : Option σ → Ω, f (fun i => η (Option.map (fun j => e (.inl j)) i)) *
      (∏ j, w j (η (some (e (.inr j))))) ∂Measure.pi fun _ => μ) =
      (∫⁻ η, f η ∂Measure.pi fun _ => μ) * ∏ j, ∫⁻ ω, w j ω ∂μ := by
  let es := MeasurableEquiv.piCongrLeft (fun _ : Option ι ⊕ κ => Ω) (splitOption e).symm
  let ep := MeasurableEquiv.sumPiEquivProdPi (fun _ : Option ι ⊕ κ => Ω)
  let g (p : (Option ι → Ω) × (κ → Ω)) := f p.1 * ∏ j, w j (p.2 j)
  have heg : Measurable g := (hf.comp measurable_fst).mul ((Finset.measurable_prod _ fun i _ =>
    (hw i).comp (measurable_pi_apply i)).comp measurable_snd)
  have hm : MeasurePreserving (es.trans ep) (Measure.pi fun _ => μ)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ => μ)).comp
      (measurePreserving_piCongrLeft (fun _ => μ) (splitOption e).symm)
  rw [← prod_integral μ w hw]
  have hw' : Measurable fun η : κ → Ω => ∏ j, w j (η j) :=
    Finset.measurable_prod _ fun i _ => (hw i).comp (measurable_pi_apply i)
  refine (lintegral_congr fun η => ?_).trans
    ((hm.lintegral_comp heg).trans (lintegral_prod_mul hf.aemeasurable hw'.aemeasurable))
  have hes (i) : es η i = η (splitOption e i) := by
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Ω)
      (splitOption e).symm η (splitOption e i)
    simpa only [Equiv.symm_apply_apply] using he
  change _ = f (fun i => es η (.inl i)) * (∏ j, w j (es η (.inr j)))
  simp only [hes]
  rfl

private def joinPi {ι κ σ α : Type*} (e : ι ⊕ κ ≃ σ) (x : ι → α) (y : κ → α) :
    σ → α := fun i => (e.symm i).elim x y

private theorem joinPi_left {ι κ σ α : Type*} (e : ι ⊕ κ ≃ σ) (x : ι → α) (y : κ → α)
    (i : ι) : joinPi e x y (e (.inl i)) = x i := by simp [joinPi]

private theorem joinPi_right {ι κ σ α : Type*} (e : ι ⊕ κ ≃ σ) (x : ι → α) (y : κ → α)
    (i : κ) : joinPi e x y (e (.inr i)) = y i := by simp [joinPi]

private theorem tsum_joinPi {ι κ σ α : Type*} (e : ι ⊕ κ ≃ σ) (f : (σ → α) → ℝ≥0∞) :
    (∑' z, f z) = ∑' x, ∑' y, f (joinPi e x y) := by
  let j : ((ι → α) × (κ → α)) ≃ (σ → α) :=
    (Equiv.sumArrowEquivProdArrow ι κ α).symm.trans (e.arrowCongr (Equiv.refl α))
  rw [← j.tsum_eq f, tsum_prod']
  rfl

private theorem clusterIndicator_split {g p : ContactGraph} {ι : Type*}
    (e : Fin p.n ⊕ ι ≃ Fin g.n) (U : Tuple g)
    (hodd : ∀ i, g.odd (e (.inl i)) = p.odd i)
    (hdel : ∀ i, p.odd i = true → g.evenNeighbourUnion U (e (.inl i)) =
      p.evenNeighbourUnion (fun j => U (e (.inl j))) i) (i : Fin p.n) (ω : Conf) :
    clusterIndicator g U (e (.inl i)) ω =
      clusterIndicator p (fun j => U (e (.inl j))) i ω := by
  unfold clusterIndicator
  rw [hodd]
  cases hi : p.odd i
  · rfl
  · rw [hdel i hi]

private theorem eff_split {g p : ContactGraph} {ι : Type*}
    (e : Fin p.n ⊕ ι ≃ Fin g.n) (U : Tuple g)
    (hodd : ∀ i, g.odd (e (.inl i)) = p.odd i)
    (hdel : ∀ i, p.odd i = true → g.evenNeighbourUnion U (e (.inl i)) =
      p.evenNeighbourUnion (fun j => U (e (.inl j))) i) (ω : Env g) (i : Fin p.n) :
    etaIe g ω U (e (.inl i)) =
      etaIe p (fun i => ω (Option.map (fun j => e (.inl j)) i)) (fun j => U (e (.inl j))) i := by
  unfold etaIe
  rw [hodd]
  cases hi : p.odd i
  · rfl
  · rw [hdel i hi]; rfl

private theorem testedLaw_split {g p : ContactGraph} {ι : Type*} [Fintype ι]
    (e : Fin p.n ⊕ ι ≃ Fin g.n) (v : Fin p.m → Fin g.m)
    (hodd : ∀ i, g.odd (e (.inl i)) = p.odd i)
    (L : ℕ) (β : ℝ≥0) (F : Test p) (hF : ∀ A ℓ, Measurable fun η => F η A ℓ)
    (U : Tuple g) (ℓ : Labels g)
    (hdel : ∀ i, p.odd i = true → g.evenNeighbourUnion U (e (.inl i)) =
      p.evenNeighbourUnion (fun j => U (e (.inl j))) i) :
    testedLaw L β g (fun η A ℓ => F (fun j => η (e (.inl j))) (fun j => A (e (.inl j))) (ℓ ∘ v))
      U ℓ =
    testedLaw L β p F (fun j => U (e (.inl j))) (ℓ ∘ v) *
      ∏ j, ∫⁻ ω, clusterIndicator g U (e (.inr j)) ω ∂percolationMeasure L β := by
  unfold testedLaw
  let A : Tuple p := fun j => U (e (.inl j))
  let f (η : Env p) := (∏ i, clusterIndicator p A i (η (some i))) * F (etaIe p η A) A (ℓ ∘ v)
  have hf : Measurable f :=
    (Finset.measurable_prod _ fun i _ => (measurable_clusterIndicator p A i).comp
        (measurable_pi_apply (some i))).mul ((hF A (ℓ ∘ v)).comp (measurable_etaIe p A))
  rw [← lintegral_split e (percolationMeasure L β) f hf _ (fun j =>
    measurable_clusterIndicator g U (e (.inr j)))]
  apply lintegral_congr
  intro ω
  rw [← e.prod_comp (fun i => clusterIndicator g U i (ω (some i))), Fintype.prod_sum_type]
  simp only [clusterIndicator_split e U hodd hdel, eff_split e U hodd hdel, f, A]
  ac_rfl

private noncomputable def gapWeight {g p : ContactGraph} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ℕ) (β : ℝ≥0) (e : Fin p.n ⊕ ι ≃ Fin g.n) (v : Fin p.m ⊕ κ ≃ Fin g.m)
    (A : Tuple p) :=
  ∑' y : ι → Finset X, ∑' l : κ → X × X,
    let U := joinPi e A y
    (∏ j, Auxiliary170.edgeWeight L (U (g.ends (v (.inr j))).1) (U (g.ends (v (.inr j))).2) (l j)) *
      ∏ j, ∫⁻ ω, clusterIndicator g U (e (.inr j)) ω ∂percolationMeasure L β

private theorem raw_glue {g p : ContactGraph} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ℕ) (β : ℝ≥0) (e : Fin p.n ⊕ ι ≃ Fin g.n) (v : Fin p.m ⊕ κ ≃ Fin g.m)
    (hodd : ∀ i, g.odd (e (.inl i)) = p.odd i)
    (hdel : ∀ U i, p.odd i = true → g.evenNeighbourUnion U (e (.inl i)) =
      p.evenNeighbourUnion (fun j => U (e (.inl j))) i)
    (hends : ∀ i, g.ends (v (.inl i)) = (e (.inl (p.ends i).1), e (.inl (p.ends i).2)))
    (r : Fin p.n) (F : Test p) (hF : ∀ A ℓ, Measurable fun η => F η A ℓ) :
    exposureSum L β g (e (.inl r)) (lawIe g) (etaIe g) (fun _ => 0)
      (fun η A ℓ _ => F (fun j => η (e (.inl j))) (fun j => A (e (.inl j)))
        (ℓ ∘ fun j => v (.inl j))) =
    ∑' A : Tuple p, if (0 : X) ∈ A r then
      ((∑' ℓ, contactFactors L p A ℓ * testedLaw L β p F A ℓ) *
        gapWeight L β e v A) / ((A r).card : ℝ≥0∞) else 0 := by
  let F' : Test g := fun η A ℓ => F (fun j => η (e (.inl j))) (fun j => A (e (.inl j)))
    (ℓ ∘ fun j => v (.inl j))
  have hF' A ℓ : Measurable (fun η => F' η A ℓ) :=
    (hF _ _).comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  rw [raw_atom L β g _ _ F' hF', tsum_joinPi e]
  simp only [F']
  simp only [vol, pow_zero, Finset.prod_const_one, mul_one, joinPi_left]
  refine tsum_congr fun A => ?_
  split_ifs with hA
  · simp_rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    unfold gapWeight
    have hterm (y : ι → Finset X) (l : Labels p) (t : κ → X × X) :
        contactFactors L g (joinPi e A y) (joinPi v l t) *
          testedLaw L β g (fun η A ℓ => F (fun j => η (e (.inl j))) (fun j => A (e (.inl j)))
            (ℓ ∘ fun j => v (.inl j))) (joinPi e A y) (joinPi v l t) =
        (contactFactors L p A l * testedLaw L β p F A l) *
          ((∏ j, Auxiliary170.edgeWeight L ((joinPi e A y) (g.ends (v (.inr j))).1)
          ((joinPi e A y) (g.ends (v (.inr j))).2) (t j)) *
          ∏ j, ∫⁻ ω, clusterIndicator g (joinPi e A y) (e (.inr j)) ω ∂percolationMeasure L β) := by
      rw [testedLaw_split e (fun j => v (.inl j)) hodd L β F hF _ _ (hdel _)]
      unfold contactFactors
      rw [← v.prod_comp (fun j => Auxiliary170.edgeWeight L ((joinPi e A y) (g.ends j).1)
        ((joinPi e A y) (g.ends j).2) (joinPi v l t j)), Fintype.prod_sum_type]
      simp only [hends, joinPi_left, joinPi_right, show joinPi v l t ∘ (fun j => v (.inl j)) = l by
        funext j; exact joinPi_left v l t j]
      ac_rfl
    conv_lhs =>
      enter [1, y]
      rw [tsum_joinPi v]
    simp_rw [hterm]
    rw [tsum_comm]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  · exact tsum_zero

end
end Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
