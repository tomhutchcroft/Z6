module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.AdmissibleKernelSchurBoundsAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

variable {L : ℕ} {β : ℝ≥0}

/-- The input exchange with one odd index gives the two-cluster swap off U. -/
theorem exchange
    (h_odd_tuple_single_cluster_exposure_exchange : ∀ (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (_hr : ∀ i, r i ∈ O i) (_hv : v ∈ E) (_hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
    (_hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (_hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (_hOE : ∀ i, Disjoint (O i) E),
    let U := Finset.univ.biUnion O
    let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.1, x ∈ S then ω e else false
    let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
    let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
    let μ := percolationMeasure L β
    μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
      μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)))
    (L : ℕ) (β : ℝ≥0) (U B D : Finset Site)
    (hUB : Disjoint U B) (hUD : Disjoint U D) (hBD : Disjoint B D) :
    Auxiliary93.shapeProb L β U D * Auxiliary93.shapeProb L β (U ∪ D) B =
      Auxiliary93.shapeProb L β U B * Auxiliary93.shapeProb L β (U ∪ B) D := by
  obtain rfl | ⟨v, hv⟩ := B.eq_empty_or_nonempty
  · simp
  obtain rfl | ⟨r, hr⟩ := D.eq_empty_or_nonempty
  · simp
  let S : Set Site := Set.univ \ (U : Set Site)
  let cut (T : Set Site) (ω : Config) (e : Bond) :=
    if ∀ x ∈ e.1, x ∈ T then ω e else false
  have cut_off (A : Finset Site) (ω : Config) :
      cut (Set.univ \ (A : Set Site)) ω = closeAt A ω := by
    funext e
    have hi : (∀ x ∈ e.1, x ∈ Set.univ \ (A : Set Site)) ↔ ¬ ∃ x ∈ A, x ∈ e.1 := by
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe]
      exact ⟨fun h ⟨x, hx, he⟩ => h x he hx, fun h x he hx => h ⟨x, hx, he⟩⟩
    simp only [cut, hi, closeAt, ite_not]
  have he := h_odd_tuple_single_cluster_exposure_exchange L β S 1
    (fun _ => D) (fun _ => r) B v (fun _ => hr) hv
    (fun _ _ hx => ⟨Set.mem_univ _, Finset.disjoint_left.mp hUD.symm hx⟩)
    (fun _ hx => ⟨Set.mem_univ _, Finset.disjoint_left.mp hUB.symm hx⟩)
    (fun _ _ hne => False.elim (hne (Subsingleton.elim _ _))) (fun _ => hBD.symm)
  have hs (A : Finset Site) : S \ (A : Set Site) =
      Set.univ \ ((U ∪ A : Finset Site) : Set Site) := by
    ext x
    simp [S, not_or]
  have hk (A C : Finset Site) (x : Site) (hx : x ∈ C) (ha : x ∉ A) :
      {ω | cluster (cut (Set.univ \ (A : Set Site)) ω) x = (C : Set Site)} =
        {ω | (C : Set Site) ∈ clustersOff A ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Auxiliary93.mem_shape_event hx, clusterOff_of_notMem ha, cut_off]
  have hr' := Finset.disjoint_left.mp hUD.symm hr
  have hv' := Finset.disjoint_left.mp hUB.symm hv
  have hd : r ∉ U ∪ B := by simp [hr', Finset.disjoint_left.mp hBD.symm hr]
  have hb : v ∉ U ∪ D := by simp [hv', Finset.disjoint_left.mp hBD hv]
  have ee := he.1.trans he.2
  change percolationMeasure L β {ω | ∀ _ : Fin 1, cluster (cut S ω) r = (D : Set Site)} *
      percolationMeasure L β {ω | cluster (cut (S \ (↑(Finset.univ.biUnion
        (fun _ : Fin 1 => D)) : Set Site)) ω) v = (B : Set Site)} =
      percolationMeasure L β {ω | cluster (cut S ω) v = (B : Set Site)} *
      percolationMeasure L β {ω | ∀ _ : Fin 1, cluster (cut (S \ (B : Set Site)) ω) r =
        (D : Set Site)} at ee
  have hbi : Finset.univ.biUnion (fun _ : Fin 1 => D) = D := by
    ext x
    simp
  simp only [hbi, forall_const, hs] at ee
  unfold S at ee
  rw [hk U D r hr hr', hk U B v hv hv', hk _ _ _ hr hd, hk _ _ _ hv hb] at ee
  exact ee

/-- Markov's inequality at a site, summed over all contact labels. -/
theorem leaf_mass (B S : Finset Site) (hBS : B ⊆ S) (c : ℝ) (hc : 0 < c) :
    (∑ x ∈ B, ∑' y : Site, if y ∉ S then ENNReal.ofReal (interaction L (x - y)) *
        percolationMeasure L β {ω | ENNReal.ofReal c ≤
          ((clusterOff S ω y).encard : ℝ≥0∞)} else 0) ≤
      attachMoment L β B 1 / ENNReal.ofReal c := by
  have hsym (x y : Site) : interaction L (x - y) = interaction L (y - x) := by
    rw [← neg_sub y x, Bridge.interaction_neg]
  let f (y : Site) := percolationMeasure L β
    {ω | ENNReal.ofReal c ≤ ((clusterOff S ω y).encard : ℝ≥0∞)}
  have htail (y : Site) (hy : y ∉ S) :
      f y ≤ offMoment L β B 1 y / ENNReal.ofReal c := by
    have hm : Measurable (fun ω => ((clusterOff S ω y).encard : ℝ≥0∞)) := by
      simp_rw [clusterOff_of_notMem hy]
      exact Bridge.measurable_coe_encard.comp
        ((Bridge.measurable_cluster y).comp (measurable_closeAt S))
    refine (meas_ge_le_lintegral_div hm.aemeasurable
      (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).trans ?_
    have h := Auxiliary558.offMoment_union_le L β B S 1 y
    rw [Finset.union_eq_right.mpr hBS] at h
    exact ENNReal.div_le_div_right (by simpa only [offMoment, pow_one] using h) _
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  unfold attachMoment
  erw [tsum_subtype {y : Site | y ∉ B}
    (fun y => ENNReal.ofReal (attachWeight L B y) * offMoment L β B 1 y)]
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro y
  beta_reduce
  by_cases hy : y ∉ S
  · have hyB : y ∉ B := fun h => hy (hBS h)
    rw [Set.indicator_of_mem (show y ∈ {z : Site | z ∉ B} from hyB), mul_assoc]
    simp only [hy, not_false_eq_true, ↓reduceIte, ← Finset.sum_mul]
    have hw : ∑ x ∈ B, ENNReal.ofReal (interaction L (x - y)) =
        ENNReal.ofReal (attachWeight L B y) := by
      rw [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
      exact Finset.sum_congr rfl fun x _ => congrArg ENNReal.ofReal (hsym x y)
    rw [hw]
    exact mul_le_mul_right (htail y hy) _
  · simp [hy]

/-- The same cost as a sum over possible omitted clusters, without resolving labels. -/
theorem leaf_shape_mass (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (B S : Finset Site) (hBS : B ⊆ S) (a : ℝ) (ha : 0 < a) :
    (∑' D : Finset Site, Auxiliary93.shapeProb L β S D *
      (if a ≤ normalizedVolume L β D then mergeRate L B D else 0)) ≤
      attachMoment L β B 1 / ENNReal.ofReal (a * zetaReal L β) := by
  have hz : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  obtain rfl | hb := B.eq_empty_or_nonempty
  · simp [mergeRate]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (mul_pos ha hz)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.tsum_mul_right]
  have hu := Auxiliary153.attach_bound hβ ⟨B, hb⟩ hBS
  let f (D : Finset Site) := Auxiliary93.shapeProb L β S D * (D.card * mergeRate L B D)
  have hf : (∑' D : ↥{D : Finset Site | D.Nonempty}, f D.1) ≤ attachMoment L β B 1 := hu
  rw [tsum_subtype {D : Finset Site | D.Nonempty} f] at hf
  refine (tsum_le_tsum fun D => ?_).trans hf
  obtain rfl | hd := D.eq_empty_or_nonempty
  · simp
  rw [Set.indicator_of_mem (show D ∈ {D : Finset Site | D.Nonempty} from hd)]
  split_ifs with h
  · have hn : normalizedVolume L β D = D.card / zetaReal L β := by simp [normalizedVolume]
    rw [hn, le_div_iff₀ hz] at h
    have hle : ENNReal.ofReal (a * zetaReal L β) ≤ D.card := by
      simpa using ENNReal.ofReal_le_ofReal h
    rw [mul_assoc, mul_comm (mergeRate L B D)]
    exact mul_le_mul_right (mul_le_mul_left hle _) _
  · simp

/-- Cancellation of the three normalization factors in the contact cost. -/
theorem leaf_ratio (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (Γ : ℝ) (B : Finset Site) :
    let lam := flowLambda L β
    let G := flowG L β
    let χ := chiReal L β
    attachMoment L β B 1 / ENNReal.ofReal (lam ^ Γ * zetaReal L β) =
      ENNReal.ofReal (G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B) := by
  intro lam G χ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hla : 0 < lam := hl
  have hg : 0 < G := hG
  have hv' : normalizedVolume L β B = B.card / zetaReal L β := by
    simp [normalizedVolume]
  have hd' : attachRate L β 1 B =
      (attachMoment L β B 1).toReal / (G * B.card * χ) := by
    simp only [attachRate, volumeMoment_one, ← chiReal_coe, G, χ]
  obtain h | h := B.eq_empty_or_nonempty
  · simp [h, attachMoment, attachWeight, normalizedVolume]
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast h.card_pos
  have hc : 0 < lam ^ Γ * zetaReal L β := by positivity
  have ht := (Auxiliary49.attachMoment_one_le hL β B).trans_lt
    (ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ))
  have hp : 0 < lam ^ Γ := Real.rpow_pos_of_pos hla Γ
  rw [hv', hd', Real.rpow_neg hla.le,
    show G * χ * (lam ^ Γ)⁻¹ * ((B.card : ℝ) / zetaReal L β) *
        ((attachMoment L β B 1).toReal / (G * B.card * χ)) =
      (attachMoment L β B 1).toReal / (lam ^ Γ * zetaReal L β) by field_simp,
    ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_toReal ht.ne]

theorem leaf_cost (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (Γ : ℝ)
    (B S : Finset Site) (hBS : B ⊆ S)
    (hv : normalizedVolume L β B ≤ flowLambda L β ^ (-Γ))
    (hd : attachRate L β 1 B ≤ flowLambda L β ^ (-3 * Γ)) :
    let lam := flowLambda L β
    let G := flowG L β
    let χ := chiReal L β
    (∑ x ∈ B, ∑' y : Site,
      if y ∉ S then ENNReal.ofReal (interaction L (x - y)) *
        percolationMeasure L β {ω | ENNReal.ofReal (lam ^ Γ * zetaReal L β) ≤
          ((clusterOff S ω y).encard : ℝ≥0∞)} else 0) ≤ ENNReal.ofReal
        (G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B) ∧
    G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B ≤
      G * χ * lam ^ (-5 * Γ) := by
  intro lam G χ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hla : 0 < lam := hl
  have hg : 0 < G := hG
  have hv' : normalizedVolume L β B = B.card / zetaReal L β := by
    simp [normalizedVolume]
  have hd' : attachRate L β 1 B =
      (attachMoment L β B 1).toReal / (G * B.card * χ) := by
    simp only [attachRate, volumeMoment_one, ← chiReal_coe, G, χ]
  constructor
  · have hc : 0 < lam ^ Γ * zetaReal L β := by positivity
    exact (leaf_mass B S hBS _ hc).trans_eq (leaf_ratio hL hβ hG hl Γ B)
  · have hv0 : 0 ≤ normalizedVolume L β B := by rw [hv']; positivity
    have hd0 : 0 ≤ attachRate L β 1 B := by rw [hd']; positivity
    calc
      _ ≤ G * χ * lam ^ (-Γ) * lam ^ (-Γ) * lam ^ (-3 * Γ) := by gcongr
      _ = _ := by
        rw [mul_assoc (G * χ * lam ^ (-Γ)), mul_assoc (G * χ), ← Real.rpow_add hla,
          ← Real.rpow_add hla, show -Γ + (-Γ + -3 * Γ) = -5 * Γ by ring]

/-- The omitted cluster can be summed out after the swap. -/
theorem exchanged_cost (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (Γ : ℝ)
    (U B : Finset Site)
    (hv : normalizedVolume L β B ≤ flowLambda L β ^ (-Γ))
    (hd : attachRate L β 1 B ≤ flowLambda L β ^ (-3 * Γ))
    (swap : ∀ D : Finset Site, Disjoint U B → Disjoint U D → Disjoint B D →
      Auxiliary93.shapeProb L β U D * Auxiliary93.shapeProb L β (U ∪ D) B =
        Auxiliary93.shapeProb L β U B * Auxiliary93.shapeProb L β (U ∪ B) D) :
    (∑' D : Finset Site, Auxiliary93.shapeProb L β U D * Auxiliary93.shapeProb L β (U ∪ D) B *
      (if flowLambda L β ^ Γ ≤ normalizedVolume L β D then mergeRate L B D else 0)) ≤
      Auxiliary93.shapeProb L β U B *
        ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) := by
  have hsub : B ⊆ U ∪ B := Finset.subset_union_right
  have hcost := (leaf_shape_mass hβ B _ hsub _ (Real.rpow_pos_of_pos hl Γ)).trans_eq
    (leaf_ratio hL hβ hG hl Γ B)
  have hstep := hcost.trans (ENNReal.ofReal_le_ofReal (leaf_cost hL hβ hG hl Γ B _ hsub hv hd).2)
  refine le_trans ?_ (mul_le_mul_right hstep (Auxiliary93.shapeProb L β U B))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun D => ?_
  by_cases hDU : Disjoint D U
  · by_cases hBU : Disjoint B (U ∪ D)
    · obtain ⟨h₁, h₂⟩ := Finset.disjoint_union_right.mp hBU
      rw [swap D h₁.symm hDU.symm h₂, mul_assoc]
    · simp [Auxiliary93.shapeProb_eq_zero hBU]
  · simp [Auxiliary93.shapeProb_eq_zero hDU]

/-- At an even position, a fixed contact label selects at most one cluster.
The test includes the constraint that this label belongs to the cluster. -/
theorem restore_even (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U D : Finset Site) (x : Site) (F : Finset Site → ℝ≥0∞)
    (hx : ∀ A, x ∉ A → F A = 0) (hm : Monotone F) :
    (∑' A, Auxiliary93.shapeProb L β (U ∪ D) A * F A) ≤ ∑' A, Auxiliary93.shapeProb L β U A * F A := by
  rw [← Auxiliary93.shape_lintegral, ← Auxiliary93.shape_lintegral]
  apply lintegral_mono_ae
  filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ U] with ω hfin
  by_cases h : ∃ A : Finset Site, x ∈ A ∧ (A : Set Site) ∈ clustersOff (U ∪ D) ω
  · obtain ⟨A, hxA, hA⟩ := h
    have he := (Auxiliary93.mem_shape_event hxA).mp hA
    rw [tsum_eq_single A]
    · simp only [hA, ↓reduceIte]
      have hxU : x ∉ U := by
        intro hu
        rw [clusterOff_of_mem (Finset.mem_union_left D hu)] at he
        exact Set.notMem_empty x (he.symm ▸ Finset.mem_coe.mpr hxA)
      have hC : clusterOff U ω x ∈ clustersOff U ω :=
        ⟨x, hxU, clusterOff_of_notMem hxU ω⟩
      have hf : (clusterOff U ω x).Finite := hfin ⟨_, hC⟩
      let C := hf.toFinset
      have hcoe : (C : Set Site) = clusterOff U ω x := hf.coe_toFinset
      refine le_trans ?_ (le_tsum _ C)
      simp only [show (C : Set Site) ∈ clustersOff U ω by rw [hcoe]; exact hC, ↓reduceIte]
      apply hm
      rw [← Finset.coe_subset, hcoe, ← he]
      exact Auxiliary558.clusterOff_union_subset U D ω x
    · intro B hBA
      split_ifs with hB
      · refine hx B fun hxb => hBA (Finset.coe_inj.mp ?_)
        exact ((Auxiliary93.mem_shape_event hxb).mp hB).symm.trans he
      · rfl
  · have hz (A : Finset Site) :
        (if (A : Set Site) ∈ clustersOff (U ∪ D) ω then F A else 0) = 0 := by
      split_ifs with hA
      · exact hx A fun hxA => h ⟨A, hxA, hA⟩
      · rfl
    simp [hz]

/-- Separate the removed coordinate in a countable sum. -/
theorem split_coord {m n : ℕ} (f : Fin m → Fin n) (e : Fin n)
    (cover : ∀ i, i ≠ e → i ∈ Set.range f)
    {X : Type} (G : X → (Fin m → X) → ℝ≥0∞) :
    (∑' x : Fin n → X, G (x e) (x ∘ f)) ≤ ∑' y, ∑' z, G y z := by
  let p (x : Fin n → X) := (x e, x ∘ f)
  have hi : Function.Injective p := by
    intro x y h
    funext i
    by_cases he : i = e
    · subst i
      exact congrArg Prod.fst h
    · obtain ⟨j, rfl⟩ := cover i he
      exact congrFun (congrArg Prod.snd h) j
  exact (tsum_comp_le_tsum_of_injective hi (fun z => G z.1 z.2)).trans_eq
    (tsum_prod (f := G))

theorem split_prod {m n : ℕ} (f : Fin m → Fin n) (e : Fin n) (hi : Function.Injective f)
    (hne : e ∉ Set.range f) (cover : ∀ i, i ≠ e → i ∈ Set.range f) (w : Fin n → ℝ≥0∞) :
    ∏ i, w i = w e * ∏ j, w (f j) := by
  have hs : Finset.univ.erase e = Finset.univ.image f := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨cover i, fun ⟨j, hj⟩ he => hne ⟨j, hj.trans he⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ e), hs, Finset.prod_image hi.injOn]

/-- An omitted position has no marks, so restriction loses no volume labels. -/
theorem restrict_marks {m n : ℕ} (f : Fin m → Fin n) (hi : Function.Injective f)
    (a : Fin n → ℕ) (b : Fin m → ℕ)
    (hz : ∀ i, i ∉ Set.range f → a i = 0) (ha : ∀ j, a (f j) = b j)
    (A : Fin n → Finset Site) (F : ((j : Fin m) → Fin (b j) → Site) → ℝ≥0∞) :
    (∑' v : (i : Fin n) → Fin (a i) → Site,
      (∏ i, ∏ t, if v i t ∈ A i then (1 : ℝ≥0∞) else 0) *
        F (fun j t => v (f j) (Fin.cast (ha j).symm t))) ≤
      ∑' v : (j : Fin m) → Fin (b j) → Site,
        (∏ j, ∏ t, if v j t ∈ A (f j) then (1 : ℝ≥0∞) else 0) * F v := by
  let r (v : (i : Fin n) → Fin (a i) → Site) (j : Fin m) (t : Fin (b j)) :=
    v (f j) (Fin.cast (ha j).symm t)
  have hr : Function.Injective r := by
    intro v v' h
    funext i t
    by_cases hmem : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hmem
      obtain ⟨s, rfl⟩ := (finCongr (ha j).symm).surjective t
      exact congrFun (congrFun h j) s
    · have h0 := hz i hmem
      have ht := t.isLt
      omega
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective hr
    (fun v => (∏ j, ∏ t, if v j t ∈ A (f j) then (1 : ℝ≥0∞) else 0) * F v))
  apply le_of_eq
  refine tsum_congr fun v => congrArg (· * F (r v)) ?_
  let w (i : Fin n) := ∏ t, if v i t ∈ A i then (1 : ℝ≥0∞) else 0
  have hw : ∏ i, w i = ∏ j, w (f j) := by
    rw [← Finset.prod_image hi.injOn]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hn => ?_
    have h0 := hz i (fun ⟨j,hj⟩ => hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
    unfold w
    apply Finset.prod_eq_one
    intro t _
    have ht := t.isLt
    omega
  refine hw.trans (Finset.prod_congr rfl fun j _ => ?_)
  exact ((finCongr (ha j).symm).prod_comp
    (fun t => if v (f j) t ∈ A (f j) then (1 : ℝ≥0∞) else 0)).symm

/-- Sum the weighted endpoint pairs on an edge in their original order. -/
theorem endpoint_sum (L : ℕ) (B D : Finset Site) :
    (∑' p : Site × Site, if p.1 ∈ B ∧ p.2 ∈ D then
        ENNReal.ofReal (interaction L (p.2 - p.1)) else 0) = mergeRate L B D := by
  rw [tsum_eq_sum (s := B ×ˢ D) (fun p hp =>
    ite_eq_right (show ¬ (p.1 ∈ B ∧ p.2 ∈ D) by simpa using hp)),
    Finset.sum_product, mergeRate, Finset.tsum_subtype' B (fun x =>
      ∑' y : (D : Set Site), ENNReal.ofReal (interaction L (y - x)))]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.tsum_subtype' D (fun y => ENNReal.ofReal (interaction L (y - x)))]
  exact Finset.sum_congr rfl fun y hy => by simp only [hx, hy, and_self, ↓reduceIte]

/-- Resolve the single unused edge. The scalar c may include the leaf cutoff and
the cap at its neighbour. No condition on translation of the test is used here. -/
theorem labelled_remove (L : ℕ) (g q : ContactGraph) (embed : Fin q.n → Fin g.n)
    (edge : Fin q.m → Fin g.m) (e : Fin g.m) (hembed : Function.Injective embed)
    (hedge : Function.Injective edge) (hne : e ∉ Set.range edge)
    (cover : ∀ i, i ≠ e → i ∈ Set.range edge)
    (ends : ∀ j, g.ends (edge j) = (embed (q.ends j).1, embed (q.ends j).2))
    (a : Fin g.n → ℕ) (b : Fin q.n → ℕ)
    (hz : ∀ i, i ∉ Set.range embed → a i = 0) (ha : ∀ j, a (embed j) = b j)
    (A : Fin g.n → Finset Site) (η : Fin g.n → Config)
    (F : LabelledTest g a) (H : LabelledTest q b) (c : ℝ≥0∞)
    (hF : ∀ ℓ v, F η A ℓ v = c * H (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
      (fun j t => v (embed j) (Fin.cast (ha j).symm t))) :
    labelledWeight L g a F η A ≤ mergeRate L (A (g.ends e).1) (A (g.ends e).2) *
      (c * labelledWeight L q b H (η ∘ embed) (A ∘ embed)) := by
  let W (i : Fin g.m) (p : Site × Site) :=
    if p.1 ∈ A (g.ends i).1 ∧ p.2 ∈ A (g.ends i).2 then
      ENNReal.ofReal (interaction L (p.2 - p.1)) else 0
  let R (ℓ : Fin q.m → Site × Site) :=
    (∏ j, W (edge j) (ℓ j)) *
      ∑' v : (j : Fin q.n) → Fin (b j) → Site,
        (∏ j, ∏ t, if v j t ∈ A (embed j) then (1 : ℝ≥0∞) else 0) *
          H (η ∘ embed) (A ∘ embed) ℓ v
  have hR : (∑' ℓ, R ℓ) = labelledWeight L q b H (η ∘ embed) (A ∘ embed) := by
    simp only [R, W, ends, labelledWeight, Function.comp_apply, mul_assoc, ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' ℓ : Fin g.m → Site × Site, W e (ℓ e) * (c * R (ℓ ∘ edge)) := by
      unfold labelledWeight
      refine tsum_le_tsum fun ℓ => ?_
      let V (v : (i : Fin g.n) → Fin (a i) → Site) :=
        ∏ i, ∏ t, if v i t ∈ A i then (1 : ℝ≥0∞) else 0
      let h := H (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
      let r (v : (i : Fin g.n) → Fin (a i) → Site) (j : Fin q.n) (t : Fin (b j)) :=
        v (embed j) (Fin.cast (ha j).symm t)
      calc
        _ = W e (ℓ e) * (c * ((∏ j, W (edge j) (ℓ (edge j))) *
              ∑' v, V v * h (r v))) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun v => ?_
          change (∏ i, W i (ℓ i)) * V v * F η A ℓ v = _
          rw [split_prod edge e hedge hne cover (fun i => W i (ℓ i)), hF]
          change _ * _ * (c * h (r v)) = _
          ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
          (restrict_marks embed hembed a b hz ha A h) _) _) _
    _ ≤ ∑' p, ∑' ℓ, W e p * (c * R ℓ) :=
      split_coord edge e cover (fun p ℓ => W e p * (c * R ℓ))
    _ = _ := by
      have hW : (∑' p, W e p) = mergeRate L (A (g.ends e).1) (A (g.ends e).2) :=
        endpoint_sum L _ _
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hR, hW]

/-- Retaining all the marks preserves the exponent of the zeta factor. -/
theorem path_unit {g q : ContactGraph} (hg : g.cyclic = false) (hq : q.cyclic = false)
    (hn : g.m = q.m + 1) (embed : Fin q.n → Fin g.n) (hi : Function.Injective embed)
    (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ)
    (hz : ∀ i, i ∉ Set.range embed → a i = 0) (ha : ∀ j, a (embed j) = aQ j) :
    exposureUnit L β g a = flowG L β * chiReal L β * exposureUnit L β q aQ := by
  have hsum : ∑ i, a i = ∑ i, aQ i := by
    calc
      _ = ∑ i ∈ Finset.univ.image embed, a i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ h => hz i ?_
        rintro ⟨j, rfl⟩
        exact h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      _ = _ := by rw [Finset.sum_image hi.injOn]; simp_rw [ha]
  simp only [exposureUnit, hg, hq, Bool.false_eq_true, ↓reduceIte, cycleUnitT, hn,
    hsum, pow_succ]
  ring

/-- Pass from the unnormalized estimate to the estimate on exposureJo.
Finiteness on the retained path is needed for monotonicity of the real conversion. -/
theorem normalize_path (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β)
    (g q : ContactGraph) (hq : ∃ s b, q = ContactGraph.path s b)
    (r : Fin g.n) (p : Fin q.n) (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ)
    (Γ : ℝ) (F : LabelledTest g a) (H : LabelledTest q aQ)
    (hH : ∀ η A ℓ v, H η A ℓ v ≤ 1)
    (hu : exposureUnit L β g a = flowG L β * chiReal L β * exposureUnit L β q aQ)
    (hraw : exposureSum L β g r (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a F ≤
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) *
        exposureSum L β q p (Auxiliary164.joLaw q) (Auxiliary164.joEta q) aQ (withCutoff L β q aQ Γ H)) :
    exposureJo L β g r a F ≤
      flowLambda L β ^ (-5 * Γ) * exposureJo L β q p aQ (withCutoff L β q aQ Γ H) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hfin := Auxiliary164.jo_finite hβ q (.inr hq) p aQ _
    (Auxiliary164.withCutoff_le_one L β q aQ Γ H hH)
  have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hraw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hc
  unfold exposureJo
  refine (div_le_div_of_nonneg_right hc (Auxiliary164.exposureUnit_nonneg hβ g a)).trans_eq ?_
  rw [hu, mul_assoc (flowG L β * chiReal L β), mul_div_mul_left _ _ (mul_pos hG hχ).ne',
    mul_div_assoc]

/-- The two auxiliary conclusions at every point of the stopped interval. -/
theorem stopped_cost_and_exchange
    (h_odd_tuple_single_cluster_exposure_exchange : ∀ (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (_hr : ∀ i, r i ∈ O i) (_hv : v ∈ E) (_hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
    (_hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (_hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (_hOE : ∀ i, Disjoint (O i) E),
    let U := Finset.univ.biUnion O
    let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.1, x ∈ S then ω e else false
    let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
    let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
    let μ := percolationMeasure L β
    μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
      μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)))
    (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (H : EntryHistory L δ M c₀ K K' T) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T) (Γ : ℝ) :
    let lam := flowLambda L β
    let G := flowG L β
    let χ := chiReal L β
    (∀ (B S : Finset (Fin 6 → ℤ)), B ⊆ S →
          normalizedVolume L β B ≤ lam ^ (-Γ) → attachRate L β 1 B ≤ lam ^ (-3 * Γ) →
          (∑ x ∈ B, ∑' y : Fin 6 → ℤ,
            if y ∉ S then ENNReal.ofReal (interaction L (x - y)) *
              percolationMeasure L β
                {ω | ENNReal.ofReal (lam ^ Γ * zetaReal L β) ≤
                  ((clusterOff S ω y).encard : ℝ≥0∞)}
            else 0) ≤ ENNReal.ofReal
              (G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B) ∧
          G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B ≤
            G * χ * lam ^ (-5 * Γ)) ∧
    (∀ (U B D : Finset (Fin 6 → ℤ)), Disjoint U B → Disjoint U D → Disjoint B D →
          let π := fun (S H : Finset (Fin 6 → ℤ)) =>
            percolationMeasure L β {ω | (H : Set (Fin 6 → ℤ)) ∈ clustersOff S ω}
          π U D * π (U ∪ D) B = π U B * π (U ∪ B) D) := by
  intro lam G χ
  have hG := Auxiliary282.flowG_pos_stopped hL H hβ hs hT
  have hb := (Auxiliary269.lambda_le_of_stopped hL H hβ hs hT).1
  have hl : 0 < flowLambda L β :=
    flowLambda_pos hL (by linarith only [hb] : (0 : ℝ) < β) (by simpa using hβ)
  exact ⟨leaf_cost hL hβ hG hl Γ, exchange h_odd_tuple_single_cluster_exposure_exchange L β⟩

end OddFirstPathSingleLeafBound
end V2
end Z6
