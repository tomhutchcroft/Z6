module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.CovarianceSign

/-!
# Seed merger terms for the clock generator

Only the ordered switching premise is needed to evaluate the resulting terms.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary629
open Classical Auxiliary631 TreeWitnesses
noncomputable section

variable {L : ℕ} {β : ℝ≥0}

theorem off_rates (L : ℕ) (F : Finset Site) (ω : Config) :
    (∑' C : clustersOff F ω, mergeRate L F C) ≤ F.card := by
  simp_rw [Auxiliary49.mergeRate_finite_left]
  rw [Auxiliary49.tsum_clustersOff_vertices F ω (fun _ x => ENNReal.ofReal (attachWeight L F x))]
  refine (tsum_comp_le_tsum_of_injective (f := fun x : {x : Site // x ∉ F} => x.val)
    Subtype.val_injective (fun x => ENNReal.ofReal (attachWeight L F x))).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (attachWeight_nonneg L F) (summable_attachWeight' L F)]
  exact (ENNReal.ofReal_le_ofReal (tsum_attachWeight_le' L F)).trans_eq (ENNReal.ofReal_natCast _)

def offSum (L : ℕ) (F : Finset Site) (f : Finset Site → ℝ) (ω : Config) :=
  ∑' C : clustersOff F ω, (mergeRate L F C).toReal * finLift f C

theorem off_meas (L : ℕ) (F : Finset Site) (f : Finset Site → ℝ) (hf : ∀ C, 0 ≤ f C) :
    Measurable (offSum L F f) := by
  let H (B : Set Site) := ENNReal.ofReal ((mergeRate L F B).toReal * finLift f B)
  have hm := (Auxiliary45.measurable_tsum_clustersOff F H (fun B hB => by
    simp [H, finLift, hB])).ennreal_toReal
  convert hm using 1
  symm
  funext ω
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  refine tsum_congr fun C => ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg ?_)
  unfold finLift
  split
  · exact hf _
  · exact le_rfl

theorem off_bound (L : ℕ) (F : Finset Site) (f : Finset Site → ℝ)
    {D : ℝ} (hf : ∀ C, |f C| ≤ D) (ω : Config) :
    ‖offSum L F f ω‖ ≤ offSum L F (fun C => |f C|) ω ∧
    offSum L F (fun C => |f C|) ω ≤ F.card * D := by
  let r (C : clustersOff F ω) := mergeRate L F C
  let v (C : clustersOff F ω) := (r C).toReal * finLift f C
  have hr : ∑' C, r C ≤ F.card := off_rates L F ω
  have ht := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hr
  have hs := (ENNReal.summable_toReal ht).mul_right D
  have hb (C : clustersOff F ω) : ‖v C‖ ≤ (r C).toReal * D := by
    unfold v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hC : C.val.Finite
    · simpa [finLift, hC] using hf hC.toFinset
    · simpa [finLift, hC] using (abs_nonneg (f F)).trans (hf F)
  have hv := Summable.of_nonneg_of_le (fun C => norm_nonneg (v C)) hb hs
  have he : offSum L F (fun C => |f C|) ω = ∑' C, ‖v C‖ := by
    refine tsum_congr fun C => ?_
    unfold v r
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hC : C.val.Finite <;> simp [finLift, hC]
  rw [he]
  refine ⟨norm_tsum_le_tsum_norm hv, (hv.tsum_le_tsum hb hs).trans ?_⟩
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun C => ne_top_of_le_ne_top ht (le_tsum _ C))]
  refine mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (hf F))
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hr

theorem merger_bound (L : ℕ) (β : ℝ≥0) (F : Finset Site) (f : Finset Site → ℝ)
    {D : ℝ} (hf : ∀ C, |f C| ≤ D) :
    |F18.mergerError L β F f| ≤ F18.mergerError L β F (fun C => |f C|) ∧
    F18.mergerError L β F (fun C => |f C|) ≤ F.card * D := by
  have hi : Integrable (offSum L F (fun C => |f C|)) (percolationMeasure L β) := by
    refine (integrable_const (F.card * D)).mono'
      (off_meas L F _ (fun _ => abs_nonneg _)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ω => ?_
    have h := off_bound L F f hf ω
    rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans h.1)]
    exact h.2
  constructor
  · rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hi (Eventually.of_forall fun ω => (off_bound L F f hf ω).1)
  · have h := integral_mono hi (integrable_const (F.card * D)) (fun ω => (off_bound L F f hf ω).2)
    simpa [integral_const, offSum, F18.mergerError] using h

def signed (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) : ℝ :=
  F18.mergerError L β F (fun C => clockDeficit L β F 1 1 b c -
    clockDeficit L β (F ∪ C) 1 1 b c)

def total (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) : ℝ :=
  F18.mergerError L β F (fun C => F18.deficitChange L β F C 1 b c)

theorem term_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (b c : Site) :
    |signed L β F b c| ≤ total L β F b c ∧ total L β F b c ≤ F.card * cap L β := by
  have hd (K : Finset Site) : clockDeficit L β K 1 1 b c ≤ cap L β := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (deficit_bound hβ K b c)
    rwa [ENNReal.toReal_ofReal (clockDeficit_nonneg hβ _ _ _),
      ENNReal.toReal_ofReal (cap_nonneg L β)] at h
  refine merger_bound L β F (fun C => clockDeficit L β F 1 1 b c -
    clockDeficit L β (F ∪ C) 1 1 b c) (D := cap L β) ?_
  intro C
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (clockDeficit_nonneg hβ _ _ _)).trans (hd _),
      (sub_le_self _ (clockDeficit_nonneg hβ _ _ _)).trans (hd _)⟩

def seedTotal (L : ℕ) (β : ℝ≥0) (F : Finset Site) := ∑ b ∈ F, ∑ c ∈ F, total L β F b c

def seedSame (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (F : Finset Site) (ω : Config) :=
  ∑ b ∈ F, ∑ c ∈ F, φ (pivotalDist ω b c) * signed L β F b c

theorem total_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) :
    0 ≤ seedTotal L β F ∧ seedTotal L β F ≤ (F.card : ℝ) ^ 3 * cap L β := by
  constructor
  · exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      (abs_nonneg _).trans (term_bound hβ F b c).1
  · calc
      _ ≤ ∑ _b ∈ F, ∑ _c ∈ F, (F.card : ℝ) * cap L β :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => (term_bound hβ F b c).2
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem same_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hφ : BddAbove (Set.range fun N => |φ N|)) (F : Finset Site) (ω : Config) :
    |seedSame L β φ F ω| ≤ (⨆ N, |φ N|) * seedTotal L β F := by
  unfold seedSame seedTotal
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul]
  have hp : |φ (pivotalDist ω b c)| ≤ ⨆ N, |φ N| := le_ciSup hφ _
  exact mul_le_mul hp (term_bound hβ F b c).1 (abs_nonneg _) ((abs_nonneg _).trans hp)

theorem weighted_meas (T : Finset Site → Config → ℝ) (hT : ∀ F, Measurable (T F)) :
    Measurable (weighted (fun ω => finLift (fun F => T F ω))) := by
  have hp := measurable_finLift_cluster (fun F ω => ENNReal.ofReal (T F ω))
    (fun F => (hT F).ennreal_ofReal)
  have hn := measurable_finLift_cluster (fun F ω => ENNReal.ofReal (-T F ω))
    (fun F => (hT F).neg.ennreal_ofReal)
  unfold weighted
  refine Measurable.div ?_ measurable_encard_cluster.ennreal_toReal
  convert hp.ennreal_toReal.sub hn.ennreal_toReal using 1
  funext ω
  by_cases h : (cluster ω 0).Finite
  · simp only [finLift, h, dite_true, Pi.sub_apply]
    exact (pos_sub (fun _ => T h.toFinset ω) 0).symm
  · simp [finLift, h]

theorem total_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (weighted (fun _ => finLift (seedTotal L β))) (percolationMeasure L β) := by
  have hm := weighted_meas (fun F _ => seedTotal L β F) (fun _ => measurable_const)
  have hi := integrable_toReal_of_lintegral_ne_top
    (measurable_encard_cluster.pow_const 2).aemeasurable (volumeMoment_lt_top hβ 2).ne
  refine (hi.mul_const (cap L β)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
  let F := (hf 0).toFinset
  have he : cluster ω 0 = (F : Set Site) := (hf 0).coe_toFinset.symm
  have hp : 0 < F.card := Finset.card_pos.mpr ⟨0, by
    simpa [F] using mem_cluster_self ω 0⟩
  have hp' : 0 < (F.card : ℝ) := by exact_mod_cast hp
  rw [weighted, he, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (total_bound hβ F).1 hp'.le), div_le_iff₀ hp']
  exact (total_bound hβ F).2.trans_eq (by ring)

def rawSame (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) :=
  finLift (fun F => seedSame L β φ F ω)

theorem same_result (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (weighted (rawSame L β φ)) (percolationMeasure L β) ∧
    |-rootBracketReal L β (rawSame L β φ)| ≤ (⨆ N, |φ N|) *
      clusterAverageReal L β (finLift (seedTotal L β)) := by
  have hm : Measurable (weighted (rawSame L β φ)) :=
    weighted_meas (seedSame L β φ) fun F => Finset.measurable_fun_sum _ fun b _ =>
      Finset.measurable_fun_sum _ fun c _ => (measurable_phi_pivotalDist φ b c).mul_const _
  have hi := (total_integrable hβ).const_mul (⨆ N, |φ N|)
  have hb : ∀ᵐ ω ∂percolationMeasure L β, ‖weighted (rawSame L β φ) ω‖ ≤
      (⨆ N, |φ N|) * weighted (fun _ => finLift (seedTotal L β)) ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    have he := (hf 0).coe_toFinset.symm
    rw [weighted, weighted, rawSame, he, finLift_coe, finLift_coe, Real.norm_eq_abs, abs_div,
      abs_of_nonneg ENNReal.toReal_nonneg, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (same_bound hβ φ hφ _ ω) ENNReal.toReal_nonneg
  refine ⟨hi.mono' hm.aestronglyMeasurable hb, ?_⟩
  have h := norm_integral_le_of_norm_le hi hb
  rw [Real.norm_eq_abs, integral_const_mul] at h
  rw [abs_neg]
  exact h

end
end Auxiliary629

/-- Orient the predecessor pair from the cluster of the first contact to the cluster of the second.
This counts each ordered opposite-side contact pair once. The same-side term uses the old seed and
sums its mergers with exterior clusters. -/
theorem clock_generator_seed_merger_terms_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (_instF : Fintype Λ) (_instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_clock_ordered_contact_switching : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (allowed : Set Bond) (_hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (_hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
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
          (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    open Classical in
    let opposite (ω : Bond → Bool) (A : Set Site) :=
      finLift (fun F =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, finLift (fun C =>
          ∑ b ∈ F, ∑ c ∈ C, ∑ e ∈ (TreeWitnesses.toBonds (F ∪ C).sym2).filter (fun e =>
            ω e = false ∧ ∃ u ∈ F, ∃ v ∈ C, e.val = s(u, v)),
            bondRate L e * clockDeficit L β (F ∪ C) 1 1 b c *
              φ (pivotalDist (Function.update ω e true) b c)) B.val) A
    let same (ω : Bond → Bool) (A : Set Site) :=
      finLift (fun F =>
        ∑ b ∈ F, ∑ c ∈ F, φ (pivotalDist ω b c) *
          (∫ η, ∑' C : clustersOff F η, (mergeRate L F C).toReal *
            finLift (fun C' => clockDeficit L β F 1 1 b c -
              clockDeficit L β (F ∪ C') 1 1 b c) C ∂percolationMeasure L β)) A
    let sameBound := clusterAverageReal L β (finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, F18.mergerError L β F
        (fun C => F18.deficitChange L β F C 1 b c))
    let w (f : (Bond → Bool) → Set Site → ℝ) (ω : Bond → Bool) :=
      f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
    Integrable (w opposite) (percolationMeasure L β) ∧
    Integrable (w same) (percolationMeasure L β) ∧
    Integrable (fun N : ℕ => (N : ℝ) * φ N) (clockMuH L β) ∧
    rootBracketReal L β opposite =
      switchingFactor L β * (∫ N, (N : ℝ) * φ N ∂clockMuH L β) ∧
    |-rootBracketReal L β same| ≤ (⨆ N, |φ N|) * sameBound := by
  -- The generator rates and the conditional exterior average are explicit in the target.
  have _ := h_merger_generator_deriv
  have _ := h_cluster_conditioning_indep
  have hS : Auxiliary631.SwitchInput := fun {l} hl {t} => h_clock_ordered_contact_switching l hl t
  obtain ⟨ho, hi, he⟩ := Auxiliary629.opposite_result hS hL hβ0 hβ φ hφ
  obtain ⟨hs, hb⟩ := Auxiliary629.same_result hβ φ hφ
  exact ⟨ho, hs, hi, he, hb⟩

end Z6
