module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Uniform contact tests for marked short stretches

The estimate is uniform in the number of contacts.
-/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary88

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem square_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem lintegral_cs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ≤
      (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  simpa only [Pi.mul_apply, ENNReal.rpow_two, one_div] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg

private theorem tsum_cs {X : Type*} (p a b : X → ℝ≥0∞) :
    (∑' x, p x * (a x ^ (1 / 2 : ℝ) * b x ^ (1 / 2 : ℝ))) ≤
      (∑' x, p x * a x) ^ (1 / 2 : ℝ) * (∑' x, p x * b x) ^ (1 / 2 : ℝ) := by
  let : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  have h := lintegral_cs (Measure.count : Measure X)
    (f := fun x => (p x * a x) ^ (1 / 2 : ℝ))
    (g := fun x => (p x * b x) ^ (1 / 2 : ℝ))
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [lintegral_count, lintegral_count, lintegral_count] at h
  simp only [half_sq] at h
  refine le_trans (le_of_eq (tsum_congr fun x => ?_)) h
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [show p x ^ (1 / 2 : ℝ) * a x ^ (1 / 2 : ℝ) *
      (p x ^ (1 / 2 : ℝ) * b x ^ (1 / 2 : ℝ)) =
      (p x ^ (1 / 2 : ℝ)) ^ 2 * (a x ^ (1 / 2 : ℝ) * b x ^ (1 / 2 : ℝ)) by ring,
    half_sq]

private theorem tsum_prod_weights {X : Type*} (weight : X → ℝ≥0∞) (n : ℕ) :
    (∑' u : Fin n → X, ∏ i, weight (u i)) = (∑' x, weight x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, pow_succ']

private theorem tsum_distinguished {X : Type*} (weight test : X → ℝ≥0∞)
    {j : ℕ} (i : Fin (j + 1)) :
    (∑' u : Fin (j + 1) → X, (∏ k, weight (u k)) * test (u i)) =
      (∑' x, weight x) ^ j * ∑' x, weight x * test x := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (j + 1) => X) i).tsum_eq, tsum_prod']
  simp_rw [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ i,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_right_comm (weight _),
    ENNReal.tsum_mul_left, tsum_prod_weights, mul_comm (weight _ * test _)]
  exact ENNReal.tsum_mul_left

-- Integrate over the exposed root cluster, an exterior endpoint and the exterior configuration.
private noncomputable def exteriorIntegral (L : ℕ) (β : ℝ≥0)
    (F : Finset Site → Site → Config → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' C : Finset Site,
    percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} *
      ∑' u : {u : Site // u ∉ C}, ENNReal.ofReal (attachWeight L C u) *
        ∫⁻ ω, F C u ω ∂percolationMeasure L β

private theorem exteriorIntegral_eq {L : ℕ} {β : ℝ≥0}
    (F : Finset Site → Site → Config → ℝ≥0∞)
    (hF : ∀ C u, Measurable (F C u)) :
    exteriorIntegral L β F =
      ∑' C : Finset Site,
        percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} *
          ∫⁻ ω, ∑' u : {u : Site // u ∉ C},
            ENNReal.ofReal (attachWeight L C u) * F C u ω ∂percolationMeasure L β := by
  unfold exteriorIntegral
  apply tsum_congr
  intro C
  congr 1
  have hm (u : {u : Site // u ∉ C}) :
      Measurable (fun ω => ENNReal.ofReal (attachWeight L C u) * F C u ω) :=
    measurable_const.mul (hF C u)
  rw [lintegral_tsum fun u => (hm u).aemeasurable]
  exact tsum_congr fun u => (lintegral_const_mul _ (hF C u)).symm

private theorem measurable_exterior_test (C : Finset Site) (u : Site)
    (F : Config → Site → Site → ℝ≥0∞)
    (hF : ∀ u w, Measurable fun ω => F ω u w) :
    Measurable fun ω => ∑' w : clusterOff C ω u, F (closeAt C ω) u w := by
  have heq (ω : Config) :
      (∑' w : clusterOff C ω u, F (closeAt C ω) u w) =
        ∑' w : Site, if w ∈ clusterOff C ω u then F (closeAt C ω) u w else 0 := by
    rw [tsum_subtype (clusterOff C ω u) (fun w => F (closeAt C ω) u w)]
    rfl
  simp_rw [heq]
  exact Measurable.tsum fun w =>
    Measurable.ite (Auxiliary47.measurable_clusterOff' C u (measurableSet_mem w))
      ((hF u w).comp (measurable_closeAt C)) measurable_const

private theorem rootBracket_card_finLift {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (H : Finset Site → ℝ≥0∞) :
    rootBracket L β (fun _ C => finLift (fun C => (C.card : ℝ≥0∞) * H C) C) =
      ∑' C : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} * H C := by
  trans (∫⁻ ω, finLift H (cluster ω 0) ∂percolationMeasure L β)
  swap
  · rw [lintegral_comp_cluster_eq_tsum hβ]
    exact tsum_congr fun C => by rw [finLift_coe]
  rw [rootBracket]
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
  have hzero : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have hfinite : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro ht
    exact hfin (by rw [ht]; rfl)
  have hc := congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) hfinite.encard_eq_coe_toFinset_card
  simp only [ENat.toENNReal_coe] at hc
  simp only [finLift, dite_eq_left hfinite]
  rw [← hc, mul_comm, ENNReal.mul_div_cancel_right hzero hfin]

private theorem measurable_exterior_rate (L : ℕ) (C : Finset Site) (u : Site) :
    Measurable fun ω => mergeRate L C (clusterOff C ω u) :=
  (Auxiliary282.measurable_mergeRate L).comp
    (measurable_const.prodMk (Auxiliary47.measurable_clusterOff' C u))

private theorem marked_exposed {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (i : Fin (j + 1))
    (F : Config → Site → Site → ℝ≥0∞)
    (hF : ∀ u w, Measurable fun ω => F ω u w) :
    rootBracket L β (fun _ C => finLift (fun C : Finset Site =>
      (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
        ∑' u : Fin (j + 1) → (A : Set Site),
          (∏ k, ENNReal.ofReal (attachWeight L C (u k))) *
            ∑' w : (A : Set Site), F (closeAt C ω) (u i) w ∂percolationMeasure L β) C) =
      exteriorIntegral L β (fun C u ω => mergeRate L C (clusterOff C ω u) ^ j *
        ∑' w : clusterOff C ω u, F (closeAt C ω) u w) := by
  have hm (C : Finset Site) (u : Site) :
      Measurable (fun ω => mergeRate L C (clusterOff C ω u) ^ j *
        ∑' w : clusterOff C ω u, F (closeAt C ω) u w) :=
    ((measurable_exterior_rate L C u).pow_const j).mul (measurable_exterior_test C u F hF)
  rw [rootBracket_card_finLift hβ, exteriorIntegral_eq _ hm]
  apply tsum_congr
  intro C
  congr 1
  apply lintegral_congr
  intro ω
  calc
    _ = ∑' A : clustersOff C ω, ∑' u : A.1,
          ENNReal.ofReal (attachWeight L C u) * (mergeRate L C A.1 ^ j *
            ∑' w : A.1, F (closeAt C ω) u w) := by
      apply tsum_congr
      intro A
      rw [tsum_distinguished (fun u : A.1 => ENNReal.ofReal (attachWeight L C u))
        (fun u : A.1 => ∑' w : A.1, F (closeAt C ω) u w) i, ← Auxiliary49.mergeRate_finite_left,
        ← ENNReal.tsum_mul_left]
      exact tsum_congr fun u => by ac_rfl
    _ = _ := by
      rw [Auxiliary49.tsum_clustersOff_vertices C ω (fun A u =>
        ENNReal.ofReal (attachWeight L C u) * (mergeRate L C A ^ j *
          ∑' w : A, F (closeAt C ω) u w))]
      exact tsum_congr fun u => by rw [clusterOff_of_notMem u.2]

private theorem pair_exposed {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℝ≥0∞) (n : ℕ) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.1.encard : ℝ≥0∞) * mergeRate L A C.1 *
          (mergeRate L A C.1 / d) ^ n) =
      exteriorIntegral L β (fun C u ω =>
        ((clusterOff C ω u).encard : ℝ≥0∞) * (mergeRate L C (clusterOff C ω u) / d) ^ n) := by
  let H (C B : Set Site) : ℝ≥0∞ := (B.encard : ℝ≥0∞) * (mergeRate L C B / d) ^ n
  let Φ (B C : Set Site) : ℝ≥0∞ := if B.Finite then mergeRate L C B * H C B else 0
  have hΦ : ∀ B C, ¬B.Finite → Φ B C = 0 := fun B C hB => ite_eq_right hB
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun C B => (mergeRate L C B / d) ^ n)]
  calc
    _ = ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        Φ B.1 (cluster ω 0) ∂percolationMeasure L β := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      apply tsum_congr
      rintro ⟨B, ⟨x, rfl⟩, _⟩
      simp only [Φ, H, ite_eq_left (hω x)]
      ac_rfl
    _ = _ := by
      have hm (C : Finset Site) (u : Site) :
          Measurable (fun ω => ((clusterOff C ω u).encard : ℝ≥0∞) *
            (mergeRate L C (clusterOff C ω u) / d) ^ n) :=
        (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' C u)).mul
          (((measurable_exterior_rate L C u).div_const d).pow_const n)
      rw [Auxiliary227.lintegral_pairs_eq_tsum hβ Φ hΦ, exteriorIntegral_eq _ hm]
      apply tsum_congr
      intro C
      congr 1
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      have hfin (B : clustersOff C ω) : B.1.Finite := by
        obtain ⟨u, hu, hB⟩ := B.2
        simpa only [hB, clusterOff_of_notMem hu] using
          (hω u).subset (Auxiliary47.clusterOff_subset_cluster C ω u)
      calc
        _ = ∑' B : clustersOff C ω, ∑' u : B.1,
            ENNReal.ofReal (attachWeight L C u) * H C B.1 := by
          apply tsum_congr
          intro B
          simp only [Φ, ite_eq_left (hfin B), ENNReal.tsum_mul_right, Auxiliary49.mergeRate_finite_left]
        _ = _ := by
          rw [Auxiliary49.tsum_clustersOff_vertices C ω (fun B u =>
            ENNReal.ofReal (attachWeight L C u) * H C B)]
          exact tsum_congr fun u => by rw [clusterOff_of_notMem u.2]

private theorem exterior_row_cs {L : ℕ} {β : ℝ≥0} (d : ℝ≥0∞) (j : ℕ)
    (C : Finset Site) (u : Site) (F : Config → Site → Site → ℝ≥0∞)
    (hF : ∀ u w, Measurable fun ω => F ω u w) :
    let W (ω : Config) := mergeRate L C (clusterOff C ω u) / d
    (∫⁻ ω, W ω ^ j * ∑' w : clusterOff C ω u, F (closeAt C ω) u w
        ∂percolationMeasure L β) ≤
      (∫⁻ ω, ((clusterOff C ω u).encard : ℝ≥0∞) * W ω ^ (2 * j)
        ∂percolationMeasure L β) ^ (1 / 2 : ℝ) *
      (∫⁻ ω, ∑' w : clusterOff C ω u, F (closeAt C ω) u w ^ 2
        ∂percolationMeasure L β) ^ (1 / 2 : ℝ) := by
  dsimp only
  let a (ω : Config) := ((clusterOff C ω u).encard : ℝ≥0∞) *
    (mergeRate L C (clusterOff C ω u) / d) ^ (2 * j)
  let b (ω : Config) := ∑' w : clusterOff C ω u, F (closeAt C ω) u w ^ 2
  have ha : Measurable a := (Bridge.measurable_coe_encard.comp
    (Auxiliary47.measurable_clusterOff' C u)).mul
      (((measurable_exterior_rate L C u).div_const d).pow_const (2 * j))
  have hb : Measurable b := measurable_exterior_test C u _ (fun u w => (hF u w).pow_const 2)
  have h := lintegral_cs (percolationMeasure L β)
    (f := fun ω => a ω ^ (1 / 2 : ℝ)) (g := fun ω => b ω ^ (1 / 2 : ℝ))
    (ha.pow_const _).aemeasurable (hb.pow_const _).aemeasurable
  simp only [half_sq] at h
  refine le_trans (lintegral_mono fun ω => ?_) h
  have hsum := tsum_cs (X := clusterOff C ω u) (fun _ => 1)
    (fun _ => (mergeRate L C (clusterOff C ω u) / d) ^ (2 * j))
    (fun w => F (closeAt C ω) u w ^ 2)
  simp only [one_mul, pow_mul', square_half] at hsum
  have hconst (v : ℝ≥0∞) :
      (∑' _ : clusterOff C ω u, v) = ((clusterOff C ω u).encard : ℝ≥0∞) * v := by
    rw [← ENNReal.tsum_set_one (clusterOff C ω u), ← ENNReal.tsum_mul_right]
    simp only [one_mul]
  rw [ENNReal.tsum_mul_left, hconst] at hsum
  simpa only [a, b, pow_mul'] using hsum

private theorem exteriorIntegral_cs {L : ℕ} {β : ℝ≥0} (d : ℝ≥0∞) (j : ℕ)
    (F : Config → Site → Site → ℝ≥0∞)
    (hF : ∀ u w, Measurable fun ω => F ω u w) :
    exteriorIntegral L β (fun C u ω =>
      (mergeRate L C (clusterOff C ω u) / d) ^ j *
        ∑' w : clusterOff C ω u, F (closeAt C ω) u w) ≤
      (exteriorIntegral L β (fun C u ω =>
        ((clusterOff C ω u).encard : ℝ≥0∞) *
          (mergeRate L C (clusterOff C ω u) / d) ^ (2 * j))) ^ (1 / 2 : ℝ) *
      (exteriorIntegral L β (fun C u ω =>
        ∑' w : clusterOff C ω u, F (closeAt C ω) u w ^ 2)) ^ (1 / 2 : ℝ) := by
  classical
  let I := Σ C : Finset Site, {u : Site // u ∉ C}
  let p (x : I) := percolationMeasure L β {ω | cluster ω 0 = (x.1 : Set Site)} *
    ENNReal.ofReal (attachWeight L x.1 x.2)
  let μ := percolationMeasure L β
  have hex (H : Finset Site → Site → Config → ℝ≥0∞) :
      exteriorIntegral L β H = ∑' x : I, p x * ∫⁻ ω, H x.1 x.2 ω ∂μ := by
    rw [tsum_sigma']
    simp only [exteriorIntegral, p, μ, mul_assoc, ENNReal.tsum_mul_left]
  simp_rw [hex]
  refine le_trans (tsum_le_tsum fun x => mul_le_mul_right ?_ (p x)) (tsum_cs _ _ _)
  exact exterior_row_cs d j x.1 x.2 F hF

private theorem exteriorIntegral_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site → Site → Config → ℝ≥0∞) (D : ℝ≥0∞)
    (hF : ∀ C u, (∫⁻ ω, F C u ω ∂percolationMeasure L β) ≤ D) :
    exteriorIntegral L β F ≤ susceptibility L β * D := by
  have hmass (C : Finset Site) :
      (∑' u : {u : Site // u ∉ C}, ENNReal.ofReal (attachWeight L C u)) ≤ C.card := by
    simpa only [attachMoment, offMoment, volumeMoment, pow_zero, lintegral_one, measure_univ,
      mul_one] using Auxiliary49.attachMoment_le hL β C 0
  have hχ :
      (∑' C : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} *
        (C.card : ℝ≥0∞)) = susceptibility L β := by
    simpa only [susceptibility, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
      (lintegral_comp_cluster_eq_tsum hβ (fun C => (C.encard : ℝ≥0∞))).symm
  rw [← hχ, ← ENNReal.tsum_mul_right]
  unfold exteriorIntegral
  refine tsum_le_tsum fun C => ?_
  rw [mul_assoc]
  refine mul_le_mul_right ((tsum_le_tsum fun u : {u : Site // u ∉ C} =>
    mul_le_mul_right (hF C u) (ENNReal.ofReal (attachWeight L C u))).trans ?_) _
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact hmass C

private theorem exteriorIntegral_scale {L : ℕ} {β : ℝ≥0} (d : ℝ≥0∞)
    (hd₀ : d ≠ 0) (hd : d ≠ ⊤) (j : ℕ) (F : Config → Site → Site → ℝ≥0∞) :
    exteriorIntegral L β (fun C u ω =>
      mergeRate L C (clusterOff C ω u) ^ j *
        ∑' w : clusterOff C ω u, F (closeAt C ω) u w) =
      d ^ j * exteriorIntegral L β (fun C u ω =>
        (mergeRate L C (clusterOff C ω u) / d) ^ j *
          ∑' w : clusterOff C ω u, F (closeAt C ω) u w) := by
  have hrate (C : Finset Site) (u : Site) (ω : Config) :
      mergeRate L C (clusterOff C ω u) ^ j =
        d ^ j * (mergeRate L C (clusterOff C ω u) / d) ^ j := by
    rw [← mul_pow, mul_comm, ENNReal.div_mul_cancel hd₀ hd]
  unfold exteriorIntegral
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro C
  rw [mul_left_comm (d ^ j)]
  apply congrArg (fun x => percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} * x)
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  rw [mul_left_comm (d ^ j), ← lintegral_const_mul' (d ^ j) _ (ENNReal.pow_ne_top hd)]
  congr 1
  apply lintegral_congr
  intro ω
  dsimp only
  rw [hrate, mul_assoc]

private theorem contact_factors (g q P E : ℝ≥0∞) (j : ℕ)
    (hg : g ≠ 0) (hgt : g ≠ ⊤) (hq : q ≠ 0) (hqt : q ≠ ⊤) :
    ((g * q) ^ j * (P ^ (1 / 2 : ℝ) * (q * (q * E)) ^ (1 / 2 : ℝ))) /
        (g ^ (j + 1) * q ^ (j + 2)) =
      (g ^ (1 / 2 : ℝ))⁻¹ * (P / (g * q ^ 2)) ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hf₀ : (g * q) ^ j * q ≠ 0 := mul_ne_zero (pow_ne_zero _ (mul_ne_zero hg hq)) hq
  have hft : (g * q) ^ j * q ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top hgt hqt)) hqt
  have hden : g ^ (j + 1) * q ^ (j + 2) = (g * q) * ((g * q) ^ j * q) := by
    rw [pow_add g, pow_add q, mul_pow, pow_one, pow_two]
    ac_rfl
  have hgh₀ : g ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hg) hhalf).ne'
  have hght : g ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hhalf hgt
  rw [hden, ← mul_assoc q q E, ← pow_two, ENNReal.mul_rpow_of_nonneg _ _ hhalf, square_half]
  calc
    _ = (P ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) * ((g * q) ^ j * q) /
        ((g * q) * ((g * q) ^ j * q)) := by ac_rfl
    _ = (P ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) / (g * q) :=
      ENNReal.mul_div_mul_right _ _ hf₀ hft
    _ = _ := by
      rw [ENNReal.div_rpow_of_nonneg _ _ hhalf, ENNReal.mul_rpow_of_nonneg g _ hhalf,
        square_half]
      rw [div_eq_mul_inv (P ^ (1 / 2 : ℝ)), div_eq_mul_inv (P ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)),
        ENNReal.mul_inv (a := g) (b := q) (Or.inl hg) (Or.inl hgt),
        ENNReal.mul_inv (a := g ^ (1 / 2 : ℝ)) (b := q) (Or.inl hgh₀) (Or.inl hght)]
      calc
        _ = (P ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) *
            (((g ^ (1 / 2 : ℝ))⁻¹) ^ 2 * q⁻¹) := by rw [← ENNReal.inv_pow, half_sq]
        _ = _ := by rw [pow_two]; ac_rfl

theorem marked_contact_cs {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (i : Fin (j + 1))
    (F : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ u w, Measurable fun ω => F ω u w) (E : ℝ≥0∞)
    (hE : ∀ C u, (∫⁻ ω, ∑' w : clusterOff C ω u, F (closeAt C ω) u w ^ 2
      ∂percolationMeasure L β) ≤ susceptibility L β * E) :
    let G := flowG L β
    let χ := chiReal L β
    let P := rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.1.encard : ℝ≥0∞) * mergeRate L A C.1 *
          (mergeRate L A C.1 / ENNReal.ofReal (G * χ)) ^ (2 * j))
    rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
      (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
        ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
          (∏ k, ENNReal.ofReal (attachWeight L C (u k))) *
            ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) (u i) w ∂percolationMeasure L β) C) /
        ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2)) ≤
      ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) *
        (P / ENNReal.ofReal (G * χ ^ 2)) ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
  intro G χ P
  have hG : 0 < G := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  let g := ENNReal.ofReal G
  let q := ENNReal.ofReal χ
  have hq : q = susceptibility L β := by
    dsimp [q, χ]
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hd : ENNReal.ofReal (G * χ) = g * q := ENNReal.ofReal_mul hG.le
  have ha : ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2)) =
      g ^ (j + 1) * q ^ (j + 2) := by
    rw [ENNReal.ofReal_mul (pow_nonneg hG.le _),
      ENNReal.ofReal_pow hG.le, ENNReal.ofReal_pow hχ.le]
  have hb : ENNReal.ofReal (G * χ ^ 2) = g * q ^ 2 := by
    rw [ENNReal.ofReal_mul hG.le, ENNReal.ofReal_pow hχ.le]
  have hc : ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) = (g ^ (1 / 2 : ℝ))⁻¹ := by
    exact (ENNReal.ofReal_rpow_of_pos (p := -(1 / 2)) hG).symm.trans (ENNReal.rpow_neg g _)
  have hp : P = exteriorIntegral L β (fun C u ω =>
      ((clusterOff C ω u).encard : ℝ≥0∞) *
        (mergeRate L C (clusterOff C ω u) / (g * q)) ^ (2 * j)) := by
    dsimp [P]
    rw [hd]
    exact pair_exposed hβ _ _
  have hg₀ : g ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hG
  have hq₀ : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hχ
  rw [marked_exposed hβ j i F hF,
    exteriorIntegral_scale (g * q) (mul_ne_zero hg₀ hq₀)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) j F,
    ha, hb, hc, ← contact_factors g q P E j hg₀ ENNReal.ofReal_ne_top hq₀ ENNReal.ofReal_ne_top]
  apply ENNReal.div_le_div_right
  apply mul_le_mul_right
  refine (exteriorIntegral_cs (g * q) j F hF).trans ?_
  rw [← hp]
  gcongr
  rw [hq]
  exact exteriorIntegral_le hL hβ _ _ hE

end Auxiliary88

end Z6
