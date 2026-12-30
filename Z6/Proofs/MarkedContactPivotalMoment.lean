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

/-! # Marked contact pivotal moments -/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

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

private theorem marked_contact_cs {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (i : Fin (j + 1))
    (F : Config → Site → Site → ℝ≥0∞)
    (hF : ∀ u w, Measurable fun ω => F ω u w) (E : ℝ≥0∞)
    (hE : ∀ C u, (∫⁻ ω, ∑' w : clusterOff C ω u, F (closeAt C ω) u w ^ 2
      ∂percolationMeasure L β) ≤ susceptibility L β * E) :
    let G := flowG L β
    let χ := chiReal L β
    let P := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.1.encard : ℝ≥0∞) * mergeRate L A C.1 *
          (mergeRate L A C.1 / ENNReal.ofReal (G * χ)) ^ (2 * j))
    rootBracket L β (fun _ C => finLift (fun C : Finset Site =>
      (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
        ∑' u : Fin (j + 1) → (A : Set Site),
          (∏ k, ENNReal.ofReal (attachWeight L C (u k))) *
            ∑' w : (A : Set Site), F (closeAt C ω) (u i) w ∂percolationMeasure L β) C) /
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

set_option linter.unusedVariables false in
/-- The marked measure is evaluated by exposing `C` first, summing out its volume vertex and its
endpoints of the ordered contact bonds via `attachWeight`, and keeping the exterior configuration,
the contact ends in `A`, and its volume vertex `w`. -/
theorem marked_contact_pivotal_moment_of_inputs
    (h_marked_contact_test_bound : ∀ (j : ℕ) (hj : 1 ≤ j)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ν (j : ℕ)
              (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
                (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
              (C.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' A : clustersOff C ω,
                  ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                    (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                      ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
                ∂percolationMeasure L β) C) /
              ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
          ν j (fun _ _ _ _ => 1) = pair (fun A C => Y A C ^ j) ∧
            ∀ (i : Fin (j + 1))
              (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ)
              (hF : ∀ A u w, Measurable fun ω => F ω A u w),
              let Φ₂ := ⨆ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
                (∫⁻ ω, ∑' w : clusterOff U ω u,
                  ENNReal.ofReal (F (closeAt U ω) (clusterOff U ω u) u w ^ 2)
                    ∂percolationMeasure L β) /
                  susceptibility L β
              let bound := ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) *
                (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) * Φ₂ ^ (1 / 2 : ℝ)
              (Φ₂ < ⊤ → ν j (fun ω A u w => ENNReal.ofReal |F ω A (u i) w|) < ⊤) ∧
                ν j (fun ω A u w => ENNReal.ofReal (F ω A (u i) w)) ≤
                  ν j (fun ω A u w => ENNReal.ofReal (-F ω A (u i) w)) + bound)
    (h_pivotal_volume_moment_bound : ∀ (j : ℕ) (hj : 1 ≤ j),
      ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let z := volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
        (∫⁻ ω, ∑' v : clusterOff U ω u,
            ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
              ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
            (1 + z) ^ (1 / 2 : ℝ))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          (let Δ := flowTime L βt - entryS0 L
          let lambda₀ := flowLambda L β₀
          let lambdaT := flowLambda L βt
          lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
          (let θ₀ := (3 + δ) / (21 / 2 - δ)
          θ₀ < 0.287 ∧
          flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
          c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
        |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
        (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
          flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
          flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
        (∀ βs : ℝ≥0, βs ≤ βt →
          flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
          let d := flowLambda L βt
          let ε := Cw * d * Real.log (1 / d)
          let h := flowTime L βt - flowTime L βs
          flowLambda L βs ≤ 2 * d ∧
          |flowG L βs / flowG L βt - 1| ≤ ε ∧
          |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
          |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
        (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
        c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
        (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
        (let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
        let E := rootBracket L β (fun ω A =>
          ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
              (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
        lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
        p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
        (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * chiReal L β / aβ
        nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        ∀ (j : ℕ), 1 ≤ j → ∀ i : Fin (j + 1),
          ν j (fun ω _ u w =>
              ENNReal.ofReal (((pivotalDist ω (u i) w : ℝ) / nχ) ^ r)) ≤
            ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
              (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ) := by
  -- The direct contact estimate makes the order-dependent input threshold unnecessary.
  clear h_marked_contact_test_bound hδ
  obtain ⟨C, hC⟩ := h_pivotal_volume_moment_bound (2 * r) (by omega)
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, hwindow⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let D : ℝ := Real.sqrt (max C 0) * 2 ^ r
  refine ⟨D, max 1 L₀, ?_⟩
  intro L hL T history β hβ hentry hT G χ pair Y Z z ν a nχ j hj i
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    have hs : 0 ≤ entryS0 L := by rw [entryS0]; positivity
    exact (by linarith : entryS0 L / 2 ≤ entryS0 L).trans hentry
  have hβhalf := (hwindow L ((le_max_right _ _).trans hL) T history).2.2 β hβ hhalf hT |>.1
  have hβr : 0 < (β : ℝ) := by linarith
  have hβnn : 0 < β := NNReal.coe_pos.mp hβr
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < G := Auxiliary243.flowG_pos hL₁ hβ
  have hχ : 0 < χ := chiReal_pos hsub
  have ha : 0 < a :=
    div_pos (entryJ_pos hL₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβr (entryJ_pos hL₁))))
  have hnχ : 0 < nχ := div_pos (mul_pos hG hχ) ha
  have hζ : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal hsub)
  let B := flowB L β
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) hG.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let scale := ((β : ℝ) * (G * χ))⁻¹
  have hscale : 0 ≤ scale := inv_nonneg.mpr (mul_nonneg hβr.le (mul_nonneg hG.le hχ.le))
  have hscale_eq : scale * Real.sqrt (zetaReal L β) = B / (β : ℝ) := by
    dsimp only [scale, B]
    rw [flowB, flowV, Real.sqrt_div hζ, Real.sqrt_sq hχ.le]
    change ((β : ℝ) * (G * χ))⁻¹ * Real.sqrt (zetaReal L β) =
      Real.sqrt (zetaReal L β) / χ / G / (β : ℝ)
    rw [div_div, div_div, ← div_eq_inv_mul]
    congr 1
    ring
  have hscale_le : scale * Real.sqrt (zetaReal L β) ≤ 2 * B := by
    rw [hscale_eq, div_le_iff₀ hβr]
    nlinarith only [mul_nonneg hB (sub_nonneg.mpr hβhalf)]
  have hζpow : zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2) =
      Real.sqrt (zetaReal L β) ^ (2 * r) := by
    rw [pow_mul _ 2 r, Real.sq_sqrt hζ, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hDpow : (D * B ^ r) ^ 2 = max C 0 * (2 * B) ^ (2 * r) := by
    rw [show D * B ^ r = Real.sqrt (max C 0) * (2 * B) ^ r by
      simp only [D, mul_pow, mul_assoc]]
    rw [mul_pow, Real.sq_sqrt (le_max_right C 0), pow_mul']
  have hcoeff : scale ^ (2 * r) * (C * zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2)) ≤
      (D * B ^ r) ^ 2 := by
    calc
      _ ≤ scale ^ (2 * r) * (max C 0 * zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hζ _)) (by positivity)
      _ = max C 0 * (scale * Real.sqrt (zetaReal L β)) ^ (2 * r) := by
        rw [hζpow, mul_pow]
        ring
      _ ≤ max C 0 * (2 * B) ^ (2 * r) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hscale (Real.sqrt_nonneg _)) hscale_le _) (le_max_right C 0)
      _ = _ := hDpow.symm
  let F (ω : Config) (u w : Site) := ENNReal.ofReal (((pivotalDist ω u w : ℝ) / nχ) ^ r)
  have hF (u w : Site) : Measurable (fun ω => F ω u w) :=
    (measurable_from_nat (f := fun k => ENNReal.ofReal (((k : ℝ) / nχ) ^ r))).comp
      (Auxiliary107.pivotalDist_measurable u w)
  let E := ENNReal.ofReal ((D * B ^ r) ^ 2) * (1 + z (2 * r + 2)) ^ (1 / 2 : ℝ)
  have hE (U : Finset Site) (u : Site) :
      (∫⁻ ω, ∑' w : clusterOff U ω u, F (closeAt U ω) u w ^ 2
        ∂percolationMeasure L β) ≤ susceptibility L β * E := by
    have hsplit (ω : Config) (w : Site) :
        F ω u w ^ 2 = ENNReal.ofReal (scale ^ (2 * r)) *
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist ω u w) ^ (2 * r)) := by
      have hnonneg : 0 ≤ ((pivotalDist ω u w : ℝ) / nχ) ^ r := by positivity
      dsimp only [F]
      rw [← ENNReal.ofReal_pow hnonneg 2, ← pow_mul', ← ENNReal.ofReal_mul (pow_nonneg hscale _),
        ← mul_pow]
      have hx : (pivotalDist ω u w : ℝ) / nχ = scale * ((β : ℝ) * a * pivotalDist ω u w) := by
        dsimp only [nχ, scale]
        field_simp [hG.ne', hχ.ne', ha.ne', hβr.ne']
      rw [hx]
    have hzindex : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    have hvol :
        (∫⁻ ω, ∑' w : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u w) ^ (2 * r))
          ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2)) * susceptibility L β *
            (1 + z (2 * r + 2)) ^ (1 / 2 : ℝ) := by
      simpa only [z, Z, hzindex] using hC L hL₁ β hβnn U u hβ
    simp_rw [hsplit, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hvol _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hscale _)]
    exact (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) _) _).trans
      (le_of_eq (by dsimp only [E]; ac_rfl))
  have hmarked := marked_contact_cs hL₁ hβ j i F hF E hE
  change ν j (fun ω _ u w => F ω (u i) w) ≤ _
  refine hmarked.trans_eq ?_
  change ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) * (pair (fun A C => Y A C ^ (2 * j))) ^
    (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) = _
  dsimp only [E]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    ENNReal.ofReal_pow (mul_nonneg hD (pow_nonneg hB _)), square_half]
  rw [ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hG.le _))]
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hD]
  ac_rfl

end Z6
