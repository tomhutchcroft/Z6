module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.Rerooting
import Z6.Combinatorics.PivotalOrder
import Z6.Foundations.FourierMarkNorm

/-!
# Integrability and disintegration of labelled lattice clocks

Condition on the root configuration, retaining its pivotal distances. Finite interaction support
allows the contact sums to pass through the absolutely summable series over exterior labels. For
the source law, the merger rate and the two marks cost at most the sum of the cubes of the two
exterior cluster sizes.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace
open Z6.TreeWitnesses (Site)

namespace Z6
namespace Auxiliary883
open ProbabilityTheory Classical
noncomputable section

variable {L : ℕ} {β : ℝ≥0}
private abbrev Ω := Bond → Bool
private abbrev Labels := (Finset Site × Finset Bond) × ℕ × Site × Site

section Seeds
variable {α : Type} [MeasurableSpace α]
  (K : Finset Site → Finset Bond → Site → Site → ℕ → Measure α)

private def seedKernel : Kernel Ω α where
  toFun η := Measure.sum fun F : Finset Site =>
    ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
      Measure.sum fun N => Auxiliary629.atom F E b c N η • K F E b c N
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.sum_apply _ hs, _root_.sum_apply, smul_apply, smul_eq_mul]
    exact Measurable.tsum fun F => Finset.measurable_fun_sum _ fun E _ =>
      Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
        Measurable.tsum fun N => (Auxiliary629.atom_meas F E b c N).mul_const _

private theorem seed_eq_comp (L : ℕ) (β : ℝ≥0) :
    F18.seedClockSum L β K = seedKernel K ∘ₘ percolationMeasure L β := by
  ext s hs
  rw [Measure.bind_apply hs (seedKernel K).aemeasurable]
  change _ = ∫⁻ η, (Measure.sum fun F : Finset Site =>
    ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
      Measure.sum fun N => Auxiliary629.atom F E b c N η • K F E b c N) s ∂percolationMeasure L β
  simp only [F18.seedClockSum, Measure.sum_apply _ hs, _root_.sum_apply,
    smul_apply, smul_eq_mul]
  have hm F E b c N := (Auxiliary629.atom_meas F E b c N).mul_const (K F E b c N s)
  have hn F E b c : Measurable (fun η => ∑' N, Auxiliary629.atom F E b c N η * K F E b c N s) :=
    Measurable.tsum (hm F E b c)
  have hc F E b := Finset.measurable_fun_sum F fun c _ => hn F E b c
  have hb F E := Finset.measurable_fun_sum F fun b _ => hc F E b
  rw [lintegral_tsum fun F => (Finset.measurable_fun_sum _ fun E _ => hb F E).aemeasurable]
  refine tsum_congr fun F => ?_
  rw [lintegral_finsetSum _ fun E _ => hb F E]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [lintegral_finsetSum _ fun b _ => hc F E b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_finsetSum _ fun c _ => hn F E b c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_tsum fun N => (hm F E b c N).aemeasurable]
  refine tsum_congr fun N => ?_
  rw [Auxiliary629.mass_atom, lintegral_mul_const _ (Auxiliary629.atom_meas F E b c N)]

private theorem seed_apply {η : Ω} {F : Finset Site} (h : cluster η 0 = (F : Set Site)) :
    seedKernel K η = (F.card : ℝ≥0∞)⁻¹ •
      ∑ b ∈ F, ∑ c ∈ F, K F ((TreeWitnesses.toBonds F.sym2).filter
        (fun e => η e = true)) b c (pivotalDist η b c) := by
  ext s hs
  change (Measure.sum fun G : Finset Site =>
    ∑ E ∈ (TreeWitnesses.toBonds G.sym2).powerset, ∑ b ∈ G, ∑ c ∈ G,
      Measure.sum fun N => Auxiliary629.atom G E b c N η • K G E b c N) s = _
  simp only [Measure.sum_apply _ hs, _root_.sum_apply, smul_apply, smul_eq_mul]
  rw [tsum_eq_single F]
  · rw [Finset.sum_eq_single_of_mem ((TreeWitnesses.toBonds F.sym2).filter
        (fun e => η e = true)) (Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [tsum_eq_single (pivotalDist η b c)]
      · simp [Auxiliary629.atom, h]
      · intro n hn
        simp [Auxiliary629.atom, Ne.symm hn]
    · intro E _ hE
      simp [Auxiliary629.atom, Ne.symm hE]
  · intro G hG
    simp [Auxiliary629.atom, h, Ne.symm hG]

private theorem pivotal_le {η : Ω} {F : Finset Site} {b c : Site}
    (hF : cluster η 0 = (F : Set Site)) (hb : b ∈ F) (hc : c ∈ F) :
    pivotalDist η b c ≤ F.card := by
  have he : cluster η b = (F : Set Site) :=
    (cluster_eq_of_mem (show b ∈ cluster η 0 by simpa [hF])).trans hF
  obtain ⟨p, hp⟩ := ((SimpleGraph.reachable_iff_reflTransGen
    (G := TreeWitnesses.openGraph η) b c).2 (show c ∈ cluster η b by simpa [he])).exists_isPath
  have hed := Set.ncard_le_ncard_of_injOn (s := pivotalBonds η b c)
    (t := (p.edges.toFinset : Set (Sym2 Site))) Subtype.val
    (fun e he => List.mem_toFinset.mpr (Auxiliary21.mem_edges p he)) Subtype.val_injective.injOn
    p.edges.toFinset.finite_toSet
  have hsub : (p.support.toFinset : Set Site) ⊆ cluster η b := by
    intro z hz
    exact (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph η) b z).1
      ⟨p.takeUntil z (List.mem_toFinset.mp hz)⟩
  rw [he] at hsub
  have hlen := Set.ncard_le_ncard hsub F.finite_toSet
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, p.length_support,
    Set.ncard_coe_finset] at hlen
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    p.length_edges] at hed
  exact hed.trans ((Nat.le_succ _).trans hlen)

-- The root normalization cancels one power of the seed size. Two contacts
-- and a test growing at most linearly in the clock then cost a second moment.
private theorem seed_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f : α → ℂ} (hf : Measurable f) {D : ℝ≥0∞} (hD : D < ⊤)
    (h : ∀ F E b c N, 1 ≤ F.card → N ≤ F.card →
      (∫⁻ a, ‖f a‖ₑ ∂K F E b c N) ≤ F.card * D) :
    Integrable f (F18.seedClockSum L β K) := by
  rw [seed_eq_comp]
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, Measure.lintegral_bind (seedKernel K).aemeasurable
    hf.eNorm.aemeasurable]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (volumeMoment_lt_top hβ 2) hD)
  rw [volumeMoment, ← lintegral_mul_const' _ _ hD.ne]
  apply lintegral_mono_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with η hη
  obtain ⟨F, hF⟩ := (hη 0).exists_finset_coe
  have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨0, by
    rw [← Finset.mem_coe, hF]; exact Relation.ReflTransGen.refl⟩
  rw [seed_apply K hF.symm, ← hF, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  simp only [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  refine (mul_le_mul_right (Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc =>
    h F _ b c _ hpos (pivotal_le hF.symm hb hc)) _).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, sq]
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast Nat.ne_of_gt hpos) (by finiteness), one_mul]

end Seeds

private theorem norm_le_generatorTest {φ : ℕ → ℂ} {M : ℝ}
    (hφ : ∀ n, ‖φ n‖ ≤ M) (N : ℕ) :
    ‖clockGeneratorTest φ N‖ ≤ 3 * N * M := by
  have hs : ‖∑ j ∈ Finset.range N, φ j‖ ≤ (N : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range N, ‖φ j‖ ≤ ∑ _j ∈ Finset.range N, M :=
        Finset.sum_le_sum fun j _ => hφ j
      _ = _ := by simp
  unfold clockGeneratorTest
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
  calc
    (N : ℝ) * ‖φ N‖ + 2 * ‖∑ j ∈ Finset.range N, φ j‖
        ≤ N * M + 2 * (N * M) :=
      add_le_add (mul_le_mul_of_nonneg_left (hφ N) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ = _ := by ring

private theorem exteriorLabels_mass {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (b c : Site) :
    F18.exteriorLabels L β F b c Set.univ = ENNReal.ofReal (clockDeficit L β F 1 1 b c) := by
  unfold F18.exteriorLabels
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [Auxiliary631.ofReal_clockDeficit_eq hβ F b c, Auxiliary631.psiE]
  have hcontact (p : Site × Site) :
      ENNReal.ofReal (F18.contactSum L F b c (fun x y => vertexDeficit L β F x p.1 y p.2)) =
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ENNReal.ofReal (vertexDeficit L β F x.val p.1 y.val p.2) := by
    let f (x y : {x : Site // x ∉ F}) :=
      interaction L (x.val - b) * interaction L (y.val - c) *
        vertexDeficit L β F x.val p.1 y.val p.2
    have hJ (x y : {x : Site // x ∉ F}) :
        0 ≤ interaction L (x.val - b) * interaction L (y.val - c) :=
      mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
    have hn (x y) : 0 ≤ f x y := mul_nonneg (hJ x y) (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)
    have hx : Summable fun x => ∑' y, f x y :=
      Auxiliary635.summable_of_finite_site (Auxiliary635.interaction_support_finite L b) _ fun x hx => by
        by_contra h
        exact hx (by simp [f, show interaction L (x.val - b) = 0 from not_ne_iff.mp h])
    have hy (x) : Summable (f x) :=
      Auxiliary635.summable_of_finite_site (Auxiliary635.interaction_support_finite L c) _ fun y hy => by
        by_contra h
        exact hy (by simp [f, show interaction L (y.val - c) = 0 from not_ne_iff.mp h])
    change ENNReal.ofReal (∑' x, ∑' y, f x y) = _
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hn x)) hx]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (hn x) (hy x)]
    exact tsum_congr fun y => ENNReal.ofReal_mul (hJ x y)
  simp_rw [hcontact]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  obtain ⟨hs, he⟩ := Auxiliary47.offDeficit_one_eq_tsum_vertex hβ F x.val y.val
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ =>
    Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _) hs]
  rw [← he, ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg L _)
    (Bridge.interaction_nonneg L _))]

private noncomputable def contactSites (L : ℕ) (F : Finset Site) (b : Site) :
    Finset {x : Site // x ∉ F} :=
  ((Auxiliary635.interaction_support_finite L b).preimage Subtype.val_injective.injOn).toFinset

private theorem interaction_eq_zero_off_contactSites (L : ℕ) (F : Finset Site) (b : Site)
    (x : {x : Site // x ∉ F}) (hx : x ∉ contactSites L F b) :
    interaction L (x.val - b) = 0 := by
  simpa [contactSites] using hx

private theorem exteriorLabels_phase {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (F : Finset Site) (b c : Site) :
    clockLabelledG L β F b c (fun z => mFourier z θ) =
      ∑' x : {v : Site // v ∉ F}, ∑' y : {v : Site // v ∉ F},
        (interaction L (x.val - b) : ℂ) * (interaction L (y.val - c) : ℂ) *
          ∑' x' : Site, ∑' y' : Site,
            mFourier (y' - x') θ * (vertexDeficit L β F x.val x' y.val y' : ℂ) := by
  let w (p : Site × Site) := mFourier (p.2 - p.1) θ
  let J (a : Site) (x : {v : Site // v ∉ F}) := interaction L (x.val - a)
  let V (x y : {v : Site // v ∉ F}) (p : Site × Site) :=
    vertexDeficit L β F x.val p.1 y.val p.2
  let f (x y : {v : Site // v ∉ F}) (p : Site × Site) := w p * (V x y p : ℂ)
  let t (x y : {v : Site // v ∉ F}) (p : Site × Site) := (J b x : ℂ) * (J c y : ℂ) * f x y p
  have hs (x y) : Summable (f x y) :=
    (Auxiliary47.offDeficit_one_eq_tsum_vertex hβ F x.val y.val).1.of_norm_bounded fun p => by
      rw [show ‖f x y p‖ = ‖w p‖ * (V x y p) by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)]]
      exact mul_le_of_le_one_left (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _) (Auxiliary23.norm_mFourier_apply_le _ _)
  have hmass (p : Site × Site) : 0 ≤
      F18.contactSum L F b c (fun x y => vertexDeficit L β F x p.1 y p.2) :=
    tsum_nonneg fun x => tsum_nonneg fun y =>
      mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
        (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)
  unfold clockLabelledG F18.exteriorLabels
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hmass _)]
  change (∑' p, (F18.contactSum L F b c (fun x y => vertexDeficit L β F x p.1 y p.2) : ℂ) * w p) = _
  have hterm (p : Site × Site) :
      (F18.contactSum L F b c (fun x y => vertexDeficit L β F x p.1 y p.2) : ℂ) * w p =
        ∑ x ∈ contactSites L F b, ∑ y ∈ contactSites L F c, t x y p := by
    unfold F18.contactSum
    rw [tsum_eq_sum (s := contactSites L F b) (fun x hx => by
      simp [interaction_eq_zero_off_contactSites L F b x hx])]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tsum_eq_sum (s := contactSites L F c) (fun y hy => by
      simp [interaction_eq_zero_off_contactSites L F c y hy])]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by unfold t f J V; ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => (hs x y).mul_left _)]
  rw [tsum_eq_sum (s := contactSites L F b) (fun x hx => by
      simp [interaction_eq_zero_off_contactSites L F b x hx])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Summable.tsum_finsetSum (fun y _ => (hs x y).mul_left _),
    tsum_eq_sum (s := contactSites L F c) (fun y hy => by
      simp [interaction_eq_zero_off_contactSites L F c y hy])]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑' p, t x y p) = _
  rw [tsum_mul_left, (hs x y).tsum_prod]

private theorem label_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {φ ψ : ℕ → ℂ}
    (hφ : BddAbove (Set.range fun N => ‖φ N‖)) (hψ : ψ ∈ [φ, clockGeneratorTest φ]) :
    Integrable (fun p : Labels => mFourier (p.2.2.2 - p.2.2.1) θ * ψ p.2.1)
      (clockLabelledMeasure L β) := by
  obtain ⟨M, hM⟩ := hφ
  have hm (n : ℕ) : ‖φ n‖ ≤ M := hM (Set.mem_range_self n)
  have hm0 := (norm_nonneg _).trans (hm 0)
  unfold clockLabelledMeasure
  refine seed_integrable _ hβ (measurable_of_countable _)
    (D := ENNReal.ofReal (3 * M) * ENNReal.ofReal (Auxiliary629.cap L β)) (by finiteness) ?_
  intro F E b c N hF hN
  have ht : ‖ψ N‖ ≤ F.card * (3 * M) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl
    · have hc : 1 ≤ (F.card : ℝ) := by exact_mod_cast hF
      exact (hm N).trans ((show M ≤ 3 * M by linarith).trans
        (le_mul_of_one_le_left (by positivity) hc))
    · refine (norm_le_generatorTest hm N).trans ?_
      rw [mul_comm 3, mul_assoc]
      gcongr
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  calc
    _ ≤ ∫⁻ _ : Site × Site, ENNReal.ofReal (F.card * (3 * M)) ∂F18.exteriorLabels L β F b c := by
      refine lintegral_mono fun p => ?_
      rw [← ofReal_norm, norm_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (norm_nonneg _)
        (Auxiliary23.norm_mFourier_apply_le _ _)).trans ht)
    _ ≤ _ := by
      rw [lintegral_const, exteriorLabels_mass hβ, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (Auxiliary629.deficit_bound hβ F b c) _) _

private theorem label_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (ψ : ℕ → ℂ)
    (hi : Integrable (fun p : Labels => mFourier (p.2.2.2 - p.2.2.1) θ * ψ p.2.1)
      (clockLabelledMeasure L β)) :
    labelledPhasedClockH L β θ ψ = clockLabelledH L β (fun d => mFourier d θ) ψ := by
  let f (p : Labels) := mFourier (p.2.2.2 - p.2.2.1) θ * ψ p.2.1
  change Integrable f (clockLabelledMeasure L β) at hi
  unfold clockLabelledH labelledPhasedClockH rootBracketComplex
  change _ = ∫ p, f p ∂clockLabelledMeasure L β
  rw [clockLabelledMeasure, seed_eq_comp, Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi, Kernel.const_apply]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with η hη
  obtain ⟨F, hF⟩ := (hη 0).exists_finset_coe
  let E := (TreeWitnesses.toBonds F.sym2).filter fun e => η e = true
  let ν (b c : Site) := (F18.exteriorLabels L β F b c).map
    (fun p => ((F, E), pivotalDist η b c, p))
  have hv (b c : Site) : Integrable f (ν b c) := by
    have hfin : IsFiniteMeasure (F18.exteriorLabels L β F b c) :=
      ⟨by rw [exteriorLabels_mass hβ]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mpr ?_
    refine (integrable_const ‖ψ (pivotalDist η b c)‖).mono'
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply, f, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le _ _)
  have he (b c : Site) : (∫ p, f p ∂ν b c) =
      clockLabelledG L β F b c (fun d => mFourier d θ) * ψ (pivotalDist η b c) := by
    unfold ν
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
    exact integral_mul_const (ψ (pivotalDist η b c)) (fun p : Site × Site => mFourier (p.2 - p.1) θ)
  rw [seed_apply _ hF.symm, ← hF, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, integral_smul_measure,
    integral_finsetSum_measure (μ := fun b => ∑ c ∈ F, ν b c)
      (fun b _ => integrable_finsetSum_measure.mpr (fun c _ => hv b c))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum_measure (fun c _ => hv b c), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [he, exteriorLabels_phase hβ]
  ring

/- Each exterior point is charged for at most one cluster. -/
private def row (L : ℕ) (F : Finset Site) (b : Site) (A : Finset Site) (η : Ω) : ℝ≥0∞ :=
  if (A : Set Site) ∈ clustersOff F η then ENNReal.ofReal (attachWeight L A b) else 0

private theorem row_meas (L : ℕ) (F : Finset Site) (b : Site) (A : Finset Site) :
    Measurable (row L F b A) :=
  Measurable.ite (Auxiliary45.measurableSet_mem_clustersOff F A) measurable_const measurable_const

private theorem row_J (L : ℕ) (b : Site) :
    ∑' x, ENNReal.ofReal (interaction L (b - x)) ≤ 1 := by
  refine (tsum_comp_le_tsum_of_injective (f := fun x : Site => b - x)
    (by intro x y h; exact sub_right_injective h)
    (fun z => ENNReal.ofReal (interaction L z))).trans (Auxiliary631.tsum_ofReal_interaction_le_one L)

private theorem row_bound (L : ℕ) (F : Finset Site) (b : Site) (η : Ω) (k : ℕ) :
    ∑' A : Finset Site, row L F b A η * A.card ^ k ≤
      ∑' x, ENNReal.ofReal (interaction L (b - x)) * ((clusterOff F η x).encard : ℝ≥0∞) ^ k := by
  let t (A : Finset Site) (x : Site) : ℝ≥0∞ :=
    if x ∈ A ∧ (A : Set Site) ∈ clustersOff F η then
      ENNReal.ofReal (interaction L (b - x)) * (A.card : ℝ≥0∞) ^ k else 0
  have hA (A : Finset Site) : row L F b A η * A.card ^ k = ∑' x, t A x := by
    rw [tsum_eq_sum (s := A) (fun x hx => by simp [t, hx])]
    by_cases ha : (A : Set Site) ∈ clustersOff F η
    · rw [row, ite_eq_left ha, attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun x _ => Bridge.interaction_nonneg L _), Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx => by simp [t, hx, ha]
    · simp [row, ha, t]
  simp_rw [hA]
  rw [tsum_comm]
  refine tsum_le_tsum fun x => ?_
  by_cases h : ∃ A : Finset Site, x ∈ A ∧ (A : Set Site) ∈ clustersOff F η
  · obtain ⟨A, hx, ha⟩ := h
    have he := (Auxiliary93.mem_shape_event hx).mp ha
    rw [tsum_eq_single A]
    · simp [t, hx, ha, he]
    · intro B hB
      exact ite_eq_right fun h => hB (Finset.coe_injective
        (((Auxiliary93.mem_shape_event h.1).mp h.2).symm.trans he))
  · simp [t, not_exists.mp h]

private theorem row_one (L : ℕ) (F : Finset Site) (b : Site) (η : Ω) :
    ∑' A, row L F b A η ≤ 1 := by
  simpa using (row_bound L F b η 0).trans (by simpa using row_J L b :
    ∑' x, ENNReal.ofReal (interaction L (b - x)) * ((clusterOff F η x).encard : ℝ≥0∞) ^ 0 ≤ 1)

private theorem row_cube (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b : Site) :
    (∫⁻ η, ∑' A : Finset Site, row L F b A η * A.card ^ 3 ∂percolationMeasure L β) ≤
      volumeMoment L β 3 := by
  refine (lintegral_mono fun η => row_bound L F b η 3).trans ?_
  have hm (x : Site) : Measurable fun η => ((clusterOff F η x).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' F x)
  rw [lintegral_tsum fun x => (((hm x).pow_const 3).const_mul _).aemeasurable]
  calc
    _ ≤ ∑' x, ENNReal.ofReal (interaction L (b - x)) * volumeMoment L β 3 := by
      refine tsum_le_tsum fun x => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul_right
      by_cases hx : x ∈ F
      · simp [clusterOff_of_mem hx]
      exact Auxiliary49.offMoment_le_volumeMoment L β F 3 x hx
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul_left (row_J L b) _).trans_eq (one_mul _)

private theorem pair_charge (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site)
    (A B : Finset Site) :
    percolationMeasure L β {η | (A : Set Site) ∈ clustersOff F η ∧
        (B : Set Site) ∈ clustersOff F η} *
        ENNReal.ofReal (attachWeight L A b * attachWeight L B c) *
        mergeRate L A B * (A.card * (B.card : ℝ≥0∞)) ≤
      ∫⁻ η, row L F b A η * A.card ^ 3 * row L F c B η +
        row L F b A η * (row L F c B η * B.card ^ 3) ∂percolationMeasure L β := by
  have hr : mergeRate L A B ≤ A.card := by
    simpa using Auxiliary631.mergeRate_le_encard L A B
  have hc : mergeRate L A B * (A.card * (B.card : ℝ≥0∞)) ≤
      (A.card : ℝ≥0∞) ^ 3 + (B.card : ℝ≥0∞) ^ 3 := by
    rcases le_total (A.card : ℝ≥0∞) (B.card : ℝ≥0∞) with hab | hab
    · refine le_add_left (b := (A.card : ℝ≥0∞) ^ 3) ?_
      rw [pow_succ', sq]
      exact mul_le_mul' (hr.trans hab) (mul_le_mul_left hab _)
    · refine le_add_right ?_
      rw [pow_succ', sq]
      exact mul_le_mul' hr (mul_le_mul_right hab _)
  have hm : MeasurableSet {η | (A : Set Site) ∈ clustersOff F η ∧
      (B : Set Site) ∈ clustersOff F η} :=
    (Auxiliary45.measurableSet_mem_clustersOff F A).inter (Auxiliary45.measurableSet_mem_clustersOff F B)
  rw [ENNReal.ofReal_mul (show 0 ≤ attachWeight L A b from
    Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _), mul_assoc, mul_assoc,
    mul_comm (percolationMeasure L β _), ← lintegral_indicator_const hm]
  apply lintegral_mono
  intro η
  by_cases h : (A : Set Site) ∈ clustersOff F η ∧ (B : Set Site) ∈ clustersOff F η
  · rw [Set.indicator_of_mem h]
    simp only [row, h.1, h.2, ↓reduceIte]
    refine (mul_le_mul_right hc _).trans_eq ?_
    ring
  · rw [Set.indicator_of_notMem h]
    exact bot_le

private theorem pair_bound (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) :
    ∑' A : Finset Site, ∑' B : {B : Finset Site // B ≠ A},
      percolationMeasure L β {η | (A : Set Site) ∈ clustersOff F η ∧
          (B.val : Set Site) ∈ clustersOff F η} *
        ENNReal.ofReal (attachWeight L A b * attachWeight L B.val c) *
        mergeRate L A B.val * (A.card * (B.val.card : ℝ≥0∞)) ≤
      volumeMoment L β 3 + volumeMoment L β 3 := by
  let t (A B : Finset Site) (η : Ω) :=
    row L F b A η * A.card ^ 3 * row L F c B η + row L F b A η * (row L F c B η * B.card ^ 3)
  have ht A B : Measurable (t A B) :=
    (((row_meas L F b A).mul_const _).mul (row_meas L F c B)).add
      ((row_meas L F b A).mul ((row_meas L F c B).mul_const _))
  have hs : (∑' A, ∑' B, ∫⁻ η, t A B η ∂percolationMeasure L β) ≤
      volumeMoment L β 3 + volumeMoment L β 3 := by
    simp_rw [← lintegral_tsum (fun B => (ht _ B).aemeasurable)]
    rw [← lintegral_tsum (fun A => (Measurable.tsum (ht A)).aemeasurable)]
    refine le_trans ?_ (add_le_add (row_cube L β F b) (row_cube L β F c))
    rw [← lintegral_add_left (Measurable.tsum fun A => (row_meas L F b A).mul_const _)]
    refine lintegral_mono fun η => ?_
    simp only [t, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact add_le_add ((mul_le_mul_right (row_one L F c η) _).trans_eq (mul_one _))
      ((mul_le_mul_left (row_one L F b η) _).trans_eq (one_mul _))
  refine le_trans ?_ hs
  refine tsum_le_tsum fun A => le_trans ?_ (tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun B : Finset Site => B ≠ A))
    (fun B => ∫⁻ η, t A B η ∂percolationMeasure L β))
  exact tsum_le_tsum fun B => pair_charge L β F b c A B.val

private theorem source_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : ℕ × ℕ × Site → ℂ) {M : ℝ} (hf : ∀ p, ‖f p‖ ≤ M) :
    Integrable f (F18.sourceLaw L β) := by
  let U := ENNReal.ofReal ((cycleUnitU L β 3)⁻¹)
  have hu : U < ⊤ := ENNReal.ofReal_lt_top
  have hm := volumeMoment_lt_top hβ 3
  unfold F18.sourceLaw
  refine seed_integrable _ hβ (measurable_of_countable _)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hm, hm⟩) hu) (a := ENNReal.ofReal M)) ?_
  intro F E b c N hF _
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal M)
    (fun p => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf p))) ?_
  rw [lintegral_const]
  refine le_trans ?_ (le_mul_of_one_le_left' (by exact_mod_cast hF : 1 ≤ (F.card : ℝ≥0∞)))
  refine mul_le_mul_right (le_trans ?_ (mul_le_mul_left (pair_bound L β F b c) U)) _
  simp only [Measure.sum_apply _ MeasurableSet.univ, _root_.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
  exact (mul_right_comm _ _ _).le

end
end Auxiliary883

set_option linter.unusedVariables false in
theorem labelled_clock_lattice_integral_and_derivative_c1_3
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let Λ (b : ℝ) := derivWithin logTau (Set.Ici 0) b
    let R (b : ℝ) :=
      let β := b.toNNReal
      labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
        (2 * Λ b : ℝ) * clockLabelledH L β phase φ -
        labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ
    let rhs (b : ℝ) :=
      let β := b.toNNReal
      (2 * Λ b : ℝ) * μ b + (switchingFactor L β : ℂ) *
        labelledPhasedClockH L β θ (clockGeneratorTest φ) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k + R b
    (∀ β ∈ Set.Icc β₁ β₂,
      (∀ ψ ∈ [φ, clockGeneratorTest φ],
        Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
          phase (p.2.2.2 - p.2.2.1) * ψ p.2.1) (clockLabelledMeasure L β) ∧
        labelledPhasedClockH L β θ ψ = clockLabelledH L β phase ψ)) := by
  intro θ phase μ logTau Λ R rhs β hβ ψ hψ
  have hb : (β : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hβ.2) hβ₂
  have hi := Auxiliary883.label_integrable hb θ hφ hψ
  exact ⟨hi, Auxiliary883.label_eq hb θ ψ hi⟩

set_option linter.unusedVariables false in
theorem labelled_clock_lattice_integral_and_derivative_c1_4
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let Λ (b : ℝ) := derivWithin logTau (Set.Ici 0) b
    let R (b : ℝ) :=
      let β := b.toNNReal
      labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
        (2 * Λ b : ℝ) * clockLabelledH L β phase φ -
        labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ
    let rhs (b : ℝ) :=
      let β := b.toNNReal
      (2 * Λ b : ℝ) * μ b + (switchingFactor L β : ℂ) *
        labelledPhasedClockH L β θ (clockGeneratorTest φ) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k + R b
    (∀ β ∈ Set.Icc β₁ β₂,
      Integrable (fun p : ℕ × ℕ × Site =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
        (F18.sourceLaw L β)) := by
  intro θ phase μ logTau Λ R rhs β hβ
  have hb : (β : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hβ.2) hβ₂
  obtain ⟨M, hM⟩ := hφ
  refine Auxiliary883.source_integrable hb _ (M := M) fun p => ?_
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hM (Set.mem_range_self p.1)

end Z6
