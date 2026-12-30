module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.TreeWitnesses
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.CovarianceSign
import Z6.Combinatorics.PivotalOrder

public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Entry
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.MarkedContactShortStretchMomentAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.RefinedBranchDiagramThreePointFactors
public import Z6.Proofs.TwoContactEndsPivotalBoundsAux

/-!
# Marked integrals for the two-contact pivotal bounds

Integration over the volume root permits the exchange of root sums supplied by the geometric
lemma. Cauchy–Schwarz bounds the product of a full-length event on one path and the pivotal weight
on the other.
-/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary89

open SimpleGraph TreeWitnesses

/-- Volume roots inside the witnessing interval can be replaced by at least as many
roots for which the reduced short-stretch event occurs on a long leg. -/
theorem stretch_root_transfer (horder : PathOrder) {ω : Config} {u v : Site}
    {m k : ℕ} (hm : 8 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ (m + 1) / 2) {R : ℝ}
    (h : stretch ω u v m R) :
    ∃ M ⊆ cluster ω u, ∃ D ⊆ cluster ω u, M.encard ≤ D.encard ∧
      (∀ w ∈ cluster ω u \ M, stretch ω u w m R ∨ stretch ω v w m R) ∧
      ∀ w ∈ D,
        (stretch ω u w k R ∧ pivotalDist ω u v ≤ 8 * pivotalDist ω u w) ∨
        (stretch ω v w k R ∧ pivotalDist ω u v ≤ 8 * pivotalDist ω v w) := by
  obtain ⟨p, hp, e, f, he, hf, hef, hcard, x, hx, hxu, hsize⟩ := h
  let N := pivotalDist ω u v
  let I := interval p e f
  let K := I.ncard
  have hmK : m ≤ K := hcard
  obtain rfl := end_vertex_of_witness hp he hx hxu
  have hP : (pivotalBonds ω u v).Finite := pivotalBonds_finite he.2.1
  have hfin : I.Finite := hP.subset fun _ hg => hg.1
  have hKN : K ≤ N := Set.ncard_le_ncard (fun (g : Bond) (hg : g ∈ I) => hg.1) hP
  by_cases hsmall : N ≤ 4 * K
  · refine ⟨cluster ω u, subset_rfl, cluster ω u, subset_rfl, le_rfl, ?_, ?_⟩
    · exact fun w hw => (hw.2 hw.1).elim
    · intro w hw
      have hevt : stretch ω u v K R := ⟨p, hp, e, f, he, hf, hef, le_rfl, _, hx, hxu, hsize⟩
      have hkK : k ≤ (K + 1) / 2 := by omega
      rcases split_stretch horder hw (hm.trans hmK) hevt with h | h
      · exact Or.inl ⟨stretch_mono hkK h, by have := stretch_dist h; omega⟩
      · exact Or.inr ⟨stretch_mono hkK h, by have := stretch_dist h; omega⟩
  · let left := {g ∈ pivotalBonds ω u v | p.edges.idxOf g.1 < p.edges.idxOf e.1}
    let right := {g ∈ pivotalBonds ω u v | p.edges.idxOf f.1 < p.edges.idxOf g.1}
    have hsub : pivotalBonds ω u v ⊆ I ∪ (left ∪ right) := by
      intro g hg
      by_cases hl : p.edges.idxOf g.1 < p.edges.idxOf e.1
      · exact Or.inr (Or.inl ⟨hg, hl⟩)
      by_cases hr : p.edges.idxOf f.1 < p.edges.idxOf g.1
      · exact Or.inr (Or.inr ⟨hg, hr⟩)
      exact Or.inl ⟨hg, le_of_not_gt hl, le_of_not_gt hr⟩
    have hleftfin : left.Finite := hP.subset fun _ hg => hg.1
    have hrightfin : right.Finite := hP.subset fun _ hg => hg.1
    have hsum : N ≤ K + (left.ncard + right.ncard) :=
      (Set.ncard_le_ncard hsub (hfin.union (hleftfin.union hrightfin))).trans
        ((Set.ncard_union_le I _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
    have hkN : k ≤ N := by omega
    have hkm' : k ≤ m := by omega
    have hN₈ : N ≤ 8 * (N - k) := by omega
    by_cases hr : left.ncard ≤ right.ncard
    · obtain ⟨D, hD, hMD, hlong⟩ := tail_mass_right horder hp he hf hef hk hkm' hcard hkN
        (by change k < right.ncard; omega) (by change N ≤ 8 * right.ncard; omega) hN₈ hsize
      refine ⟨_, middle_subset_cluster, D, hD, hMD, ?_, hlong⟩
      intro w hw
      exact (outside_middle horder hp he hf hef hw.1 (by omega) hcard hsize).resolve_left hw.2
    · have he' : e ∈ pivotalBonds ω v u := pivotal_symm.mp he
      have hf' : f ∈ pivotalBonds ω v u := pivotal_symm.mp hf
      have hef' := reverse_lt hp he hf hef
      have hs : pivotalBonds ω v u = pivotalBonds ω u v := Set.ext fun _ => pivotal_symm
      have hcl : cluster ω v = cluster ω u := Set.ext fun w =>
        ⟨fun hw => reach_iff.mp ((reach_iff.mpr he.2.1).trans (reach_iff.mpr hw)),
          fun hw => reach_iff.mp ((reach_iff.mpr he.2.1).symm.trans (reach_iff.mpr hw))⟩
      have hN' : pivotalDist ω v u = N := by
        change (pivotalBonds ω v u).ncard = (pivotalBonds ω u v).ncard
        rw [hs]
      have hleft : {g ∈ pivotalBonds ω v u |
          p.reverse.edges.idxOf e.1 < p.reverse.edges.idxOf g.1} = left := by
        ext g
        change (_ ∧ _) ↔ (_ ∧ _)
        rw [hs]
        by_cases hg : g ∈ pivotalBonds ω u v
        · have hh₁ := List.idxOf_lt_length_of_mem (Auxiliary21.mem_edges p he)
          have hh₂ := List.idxOf_lt_length_of_mem (Auxiliary21.mem_edges p hg)
          simp only [hg, true_and, reverse_index hp (Auxiliary21.mem_edges p he),
            reverse_index hp (Auxiliary21.mem_edges p hg)]
          omega
        · simp [hg]
      obtain ⟨y, hy, hyv, heq⟩ := reverse_middle horder hp he hf hef hx hxu
      have hsize' : ((cluster (Function.update (Function.update ω f false) e false)
          (p.reverse.getVert (p.reverse.edges.idxOf f.1 + 1))).encard : ℝ≥0∞) ≤
          ENNReal.ofReal R := by
        rw [← end_vertex_of_witness hp.reverse hf' hy hyv, heq]
        exact hsize
      have hcard' : m ≤ (interval p.reverse f e).ncard := by
        rwa [interval_reverse horder hp he hf]
      obtain ⟨D, hD, hMD, hlong⟩ := tail_mass_right horder hp.reverse hf' he' hef' hk hkm' hcard'
        (by rw [hN']; exact hkN) (by rw [hleft]; omega) (by rw [hleft, hN']; omega)
        (by rw [hN']; exact hN₈) hsize'
      rw [hcl] at hD
      refine ⟨_, hcl ▸ middle_subset_cluster, D, hD, hMD, ?_, ?_⟩
      · intro w hw
        have h := (outside_middle horder hp.reverse hf' he' hef'
          (hcl.symm ▸ hw.1) (by omega) hcard' hsize').resolve_left hw.2
        exact h.symm
      · intro w hw
        have h := hlong w hw
        rw [hN'] at h
        exact h.symm

abbrev MarkTest (j : ℕ) := Config → Set Site → (Fin (j + 1) → Site) → Site → ℝ≥0∞

@[expose] noncomputable def markSum (L : ℕ) (C : Finset Site) {j : ℕ}
    (F : MarkTest j) (ω : Config) : ℝ≥0∞ :=
  ∑' A : clustersOff C ω,
    ∑' u : Fin (j + 1) → (A : Set Site),
      (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
        ∑' w : (A : Set Site), F (closeAt C ω) A (fun i => (u i).1) w

@[expose] noncomputable def marked (L : ℕ) (β : ℝ≥0) (j : ℕ) (F : MarkTest j) : ℝ≥0∞ :=
  rootBracket L β (fun _ C => finLift (fun C : Finset Site =>
    (C.card : ℝ≥0∞) * ∫⁻ ω, markSum L C F ω ∂percolationMeasure L β) C) /
    ENNReal.ofReal (flowG L β ^ (j + 1) * chiReal L β ^ (j + 2))

private theorem markSum_reindex (L : ℕ) (C : Finset Site) {j : ℕ}
    (F : MarkTest j) (ω : Config) :
    markSum L C F ω =
      ∑' w : {w : Site // w ∉ C}, ∑' u : Fin (j + 1) → Site,
        if ∀ i, u i ∈ cluster (closeAt C ω) w then
          (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
            F (closeAt C ω) (cluster (closeAt C ω) w) u w
        else 0 := by
  classical
  unfold markSum
  simp_rw [← ENNReal.tsum_mul_left]
  have hsum (A : Set Site) (w : Site) :
      (∑' u : Fin (j + 1) → A, (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
        F (closeAt C ω) A (fun i => (u i).1) w) =
      ∑' u : Fin (j + 1) → Site, if ∀ i, u i ∈ A then
        (∏ i, ENNReal.ofReal (attachWeight L C (u i))) * F (closeAt C ω) A u w else 0 := by
    let e : (Fin (j + 1) → A) ≃ {u : Fin (j + 1) → Site // ∀ i, u i ∈ A} :=
      ⟨fun u => ⟨fun i => (u i).1, fun i => (u i).2⟩,
        fun u i => ⟨u.1 i, u.2 i⟩, fun _ => rfl, fun _ => rfl⟩
    let f : (Fin (j + 1) → Site) → ℝ≥0∞ := fun u =>
      (∏ i, ENNReal.ofReal (attachWeight L C (u i))) * F (closeAt C ω) A u w
    refine (e.tsum_eq (fun u => f u.1)).trans ?_
    refine (tsum_subtype {u : Fin (j + 1) → Site | ∀ i, u i ∈ A} f).trans ?_
    exact tsum_congr fun u => by classical simp [Set.indicator, f]
  conv_lhs =>
    congr
    ext A
    rw [tsum_comm]
    simp only [hsum A.1]
  exact Auxiliary49.tsum_clustersOff_vertices C ω (fun A w =>
    ∑' u : Fin (j + 1) → Site, if ∀ i, u i ∈ A then
      (∏ i, ENNReal.ofReal (attachWeight L C (u i))) * F (closeAt C ω) A u w else 0)

private theorem measurable_markSum (L : ℕ) (C : Finset Site) {j : ℕ}
    (F : MarkTest j) (hF : ∀ u w, Measurable (fun ω => F ω (cluster ω w) u w)) :
    Measurable (markSum L C F) := by
  classical
  show Measurable (fun ω => markSum L C F ω)
  simp_rw [markSum_reindex]
  refine Measurable.tsum fun w => Measurable.tsum fun u => Measurable.ite ?_ ?_ measurable_const
  · have heq : {ω : Config | ∀ i, u i ∈ cluster (closeAt C ω) w} =
        ⋂ i, {ω : Config | u i ∈ cluster (closeAt C ω) w} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      ((Bridge.measurable_cluster (w : Site)) (measurableSet_mem (u i))).preimage
        (measurable_closeAt C)
  · exact ((hF u (w : Site)).comp (measurable_closeAt C)).const_mul _

private theorem marked_mono_sum {L : ℕ} {β : ℝ≥0} {j : ℕ} {F H : MarkTest j}
    (h : ∀ C ω (A : clustersOff C ω) (u : Fin (j + 1) → A.1),
      (∑' w : A.1, F (closeAt C ω) A.1 (fun i => (u i).1) w) ≤
        ∑' w : A.1, H (closeAt C ω) A.1 (fun i => (u i).1) w) :
    marked L β j F ≤ marked L β j H := by
  unfold marked rootBracket
  apply ENNReal.div_le_div_right
  refine lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _
  dsimp only [finLift]
  split_ifs
  · apply mul_le_mul_right
    exact lintegral_mono fun σ => tsum_le_tsum fun A => tsum_le_tsum fun u =>
      mul_le_mul_right (h _ σ A u) _
  · exact le_rfl

theorem marked_mono {L : ℕ} {β : ℝ≥0} {j : ℕ} {F H : MarkTest j}
    (h : ∀ C ω (A : clustersOff C ω) (u : Fin (j + 1) → A.1) (w : A.1),
      F (closeAt C ω) A.1 (fun i => (u i).1) w ≤
        H (closeAt C ω) A.1 (fun i => (u i).1) w) :
    marked L β j F ≤ marked L β j H :=
  marked_mono_sum fun C ω A u => tsum_le_tsum fun w => h C ω A u w

private theorem finLift_add {F H : Finset Site → ℝ≥0∞} (A : Set Site) :
    finLift (fun C => F C + H C) A = finLift F A + finLift H A := by
  classical
  simp only [finLift]
  split_ifs <;> simp

private theorem finLift_mul_const (F : Finset Site → ℝ≥0∞) (c : ℝ≥0∞) (A : Set Site) :
    finLift (fun C => c * F C) A = c * finLift F A := by
  classical
  simp only [finLift]
  split_ifs <;> simp

private theorem measurable_root_test {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ≥0∞) :
    AEMeasurable (fun ω => finLift F (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞))
      (percolationMeasure L β) :=
  (aemeasurable_comp_cluster' hβ _).div
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).aemeasurable

theorem marked_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {j : ℕ} {F H : MarkTest j}
    (hF : ∀ u w, Measurable (fun ω => F ω (cluster ω w) u w)) :
    marked L β j (fun ω A u w => F ω A u w + H ω A u w) =
      marked L β j F + marked L β j H := by
  have hsum (C : Finset Site) (ω : Config) :
      markSum L C (fun ω A u w => F ω A u w + H ω A u w) ω =
        markSum L C F ω + markSum L C H ω := by
    simp only [markSum, tsum_add, mul_add]
  have hint (C : Finset Site) :
      (C.card : ℝ≥0∞) *
          (∫⁻ ω, markSum L C (fun ω A u w => F ω A u w + H ω A u w) ω
            ∂percolationMeasure L β) =
        (C.card : ℝ≥0∞) * (∫⁻ ω, markSum L C F ω ∂percolationMeasure L β) +
          (C.card : ℝ≥0∞) * (∫⁻ ω, markSum L C H ω ∂percolationMeasure L β) := by
    simp_rw [hsum, lintegral_add_left (measurable_markSum L C F hF), mul_add]
  simp only [marked, rootBracket, hint, finLift_add, ENNReal.add_div]
  rw [lintegral_add_left' (measurable_root_test hβ _), ENNReal.add_div]

theorem marked_scale {L : ℕ} {β : ℝ≥0} {j : ℕ} (F : MarkTest j)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    marked L β j (fun ω A u w => c * F ω A u w) = c * marked L β j F := by
  have hsum (C : Finset Site) (ω : Config) :
      markSum L C (fun ω A u w => c * F ω A u w) ω = c * markSum L C F ω := by
    simp only [markSum, ENNReal.tsum_mul_left, mul_left_comm _ c]
  have hint (C : Finset Site) :
      (C.card : ℝ≥0∞) *
          (∫⁻ ω, markSum L C (fun ω A u w => c * F ω A u w) ω
            ∂percolationMeasure L β) =
        c * ((C.card : ℝ≥0∞) * ∫⁻ ω, markSum L C F ω ∂percolationMeasure L β) := by
    simp_rw [hsum, lintegral_const_mul' c _ hc, mul_left_comm _ c]
  simp only [marked, rootBracket, hint, finLift_mul_const, mul_div_assoc,
    lintegral_const_mul' c _ hc]

theorem sum_power_le (r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  calc
    _ ≤ (2 * max x y) ^ r :=
      pow_le_pow_left₀ (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y]) _
    _ = 2 ^ r * (max x y) ^ r := mul_pow _ _ _
    _ ≤ _ := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        gcongr
        exact le_add_of_nonneg_left (pow_nonneg hx _)
      · rw [max_eq_left h]
        gcongr
        exact le_add_of_nonneg_right (pow_nonneg hy _)

theorem clusterOff_connected {C : Finset Site} {ω : Config} {A : Set Site}
    (hA : A ∈ clustersOff C ω) {x y : Site} (hx : x ∈ A) (hy : y ∈ A) :
    y ∈ cluster (closeAt C ω) x := by
  obtain ⟨a, _, rfl⟩ := hA
  exact reach_iff.mp ((reach_iff.mpr hx).symm.trans (reach_iff.mpr hy))

@[expose] noncomputable def markPower {j : ℕ} (n : ℝ) (r : ℕ) (i : Fin (j + 1)) :
    MarkTest j := fun ω _ u w => ENNReal.ofReal (((pivotalDist ω (u i) w : ℝ) / n) ^ r)

theorem measurable_markPower {j : ℕ} (n : ℝ) (r : ℕ) (i : Fin (j + 1)) (u w) :
    Measurable (fun ω => markPower n r i ω (cluster ω w) u w) :=
  (measurable_from_nat (f := fun k => ENNReal.ofReal (((k : ℝ) / n) ^ r))).comp
    (Auxiliary107.pivotalDist_measurable (u i) w)

theorem marked_two_end_power {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℝ} (hn : 0 ≤ n) (r : ℕ) {j : ℕ} (i₁ i₂ : Fin (j + 1)) :
    marked L β j (fun ω _ u _ => ENNReal.ofReal (((pivotalDist ω (u i₁) (u i₂) : ℝ) / n) ^ r)) ≤
      ENNReal.ofReal (2 ^ r) * (marked L β j (markPower n r i₁) +
        marked L β j (markPower n r i₂)) := by
  rw [← marked_add hβ (measurable_markPower n r i₁), ← marked_scale _ ENNReal.ofReal_ne_top]
  apply marked_mono
  intro C ω A u w
  dsimp [markPower]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have htri := pivotal_triangle (clusterOff_connected A.2 (u i₁).2 (u i₂).2)
    (clusterOff_connected A.2 (u i₁).2 w.2)
  have hcast := Nat.cast_le (α := ℝ).mpr htri
  push_cast at hcast
  refine (pow_le_pow_left₀ (by positivity) ?_ r).trans
    (sum_power_le r (by positivity) (by positivity))
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcast hn

@[expose] noncomputable def eSqrt (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (1 / 2 : ℝ)

theorem eSqrt_mul (a b : ℝ≥0∞) : eSqrt (a * b) = eSqrt a * eSqrt b :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

private theorem eSqrt_div (a b : ℝ≥0∞) : eSqrt (a / b) = eSqrt a / eSqrt b :=
  ENNReal.div_rpow_of_nonneg _ _ (by norm_num)

theorem eSqrt_mono : Monotone eSqrt :=
  fun _ _ hab => ENNReal.rpow_le_rpow hab (by norm_num)

theorem eSqrt_sq (a : ℝ≥0∞) : eSqrt a ^ 2 = a := by
  simp only [eSqrt, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, one_div]
  norm_num

theorem eSqrt_pow_two (a : ℝ≥0∞) : eSqrt (a ^ 2) = a := by
  simp only [eSqrt, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, one_div]
  norm_num

private theorem lintegral_sqrt_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, eSqrt (f x) * eSqrt (g x) ∂μ) ≤ eSqrt (∫⁻ x, f x ∂μ) * eSqrt (∫⁻ x, g x ∂μ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf.pow_const (1 / 2 : ℝ)) (hg.pow_const (1 / 2 : ℝ))
  change (∫⁻ x, eSqrt (f x) * eSqrt (g x) ∂μ) ≤
    eSqrt (∫⁻ x, eSqrt (f x) ^ (2 : ℝ) ∂μ) * eSqrt (∫⁻ x, eSqrt (g x) ^ (2 : ℝ) ∂μ) at h
  simpa only [ENNReal.rpow_two, eSqrt_sq] using h

private theorem tsum_sqrt_mul {X : Type*} (f g : X → ℝ≥0∞) :
    (∑' x, eSqrt (f x) * eSqrt (g x)) ≤ eSqrt (∑' x, f x) * eSqrt (∑' x, g x) := by
  let : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  simpa only [lintegral_count] using lintegral_sqrt_mul (Measure.count : Measure X)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

private theorem markSum_sqrt_mul (L : ℕ) (C : Finset Site) {j : ℕ}
    (F H : MarkTest j) (ω : Config) :
    markSum L C (fun σ A u w => eSqrt (F σ A u w) * eSqrt (H σ A u w)) ω ≤
      eSqrt (markSum L C F ω) * eSqrt (markSum L C H ω) := by
  let t (A : clustersOff C ω) (u : Fin (j + 1) → A.1) :=
    ∏ i, ENNReal.ofReal (attachWeight L C (u i))
  let f (A : clustersOff C ω) (u : Fin (j + 1) → A.1) (w : A.1) :=
    F (closeAt C ω) A.1 (fun i => (u i).1) w
  let g (A : clustersOff C ω) (u : Fin (j + 1) → A.1) (w : A.1) :=
    H (closeAt C ω) A.1 (fun i => (u i).1) w
  change (∑' A, ∑' u, t A u * ∑' w, eSqrt (f A u w) * eSqrt (g A u w)) ≤
    eSqrt (∑' A, ∑' u, t A u * ∑' w, f A u w) * eSqrt (∑' A, ∑' u, t A u * ∑' w, g A u w)
  refine (tsum_le_tsum fun A => tsum_le_tsum fun u =>
    mul_le_mul_right (tsum_sqrt_mul (f A u) (g A u)) (t A u)).trans ?_
  have ht (a b c : ℝ≥0∞) : a * (eSqrt b * eSqrt c) = eSqrt (a * b) * eSqrt (a * c) := by
    simp only [eSqrt_mul]
    rw [show eSqrt a * eSqrt b * (eSqrt a * eSqrt c) =
        eSqrt a ^ 2 * (eSqrt b * eSqrt c) by ring, eSqrt_sq]
  simp_rw [ht]
  refine (tsum_le_tsum fun A => tsum_sqrt_mul _ _).trans ?_
  exact tsum_sqrt_mul _ _

private theorem eSqrt_div_pair (a b c : ℝ≥0∞) :
    eSqrt (a / c) * eSqrt (b / c) = eSqrt a * eSqrt b / c := by
  rw [eSqrt_div, eSqrt_div]
  simp only [div_eq_mul_inv]
  calc
    _ = eSqrt a * eSqrt b * (eSqrt c)⁻¹ ^ 2 := by ring
    _ = _ := by rw [← ENNReal.inv_pow, eSqrt_sq]

private theorem finLift_sqrt_mul (F H : Finset Site → ℝ≥0∞) (A : Set Site) :
    finLift (fun C => eSqrt (F C) * eSqrt (H C)) A =
      eSqrt (finLift F A) * eSqrt (finLift H A) := by
  classical
  simp only [finLift]
  split_ifs <;> simp [eSqrt]

private theorem finLift_mono (F H : Finset Site → ℝ≥0∞) (h : F ≤ H) (A : Set Site) :
    finLift F A ≤ finLift H A := by
  classical
  simp only [finLift]
  split_ifs
  · exact h _
  · exact le_rfl

theorem marked_sqrt_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {j : ℕ} (F H : MarkTest j)
    (hF : ∀ u w, Measurable (fun ω => F ω (cluster ω w) u w))
    (hH : ∀ u w, Measurable (fun ω => H ω (cluster ω w) u w)) :
    marked L β j (fun ω A u w => eSqrt (F ω A u w) * eSqrt (H ω A u w)) ≤
      eSqrt (marked L β j F) * eSqrt (marked L β j H) := by
  let den := ENNReal.ofReal (flowG L β ^ (j + 1) * chiReal L β ^ (j + 2))
  let G (K : MarkTest j) (C : Finset Site) :=
    (C.card : ℝ≥0∞) * ∫⁻ ω, markSum L C K ω ∂percolationMeasure L β
  let root (K : MarkTest j) (ω : Config) :=
    finLift (G K) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞)
  let W : MarkTest j := fun ω A u w => eSqrt (F ω A u w) * eSqrt (H ω A u w)
  have hG : G W ≤ fun C => eSqrt (G F C) * eSqrt (G H C) := by
    intro C
    have h := (lintegral_mono (markSum_sqrt_mul L C F H)).trans
      (lintegral_sqrt_mul (percolationMeasure L β)
        (measurable_markSum L C F hF).aemeasurable (measurable_markSum L C H hH).aemeasurable)
    dsimp only [G]
    refine (mul_le_mul_right h (C.card : ℝ≥0∞)).trans (le_of_eq ?_)
    simp only [eSqrt_mul]
    rw [show ∀ a b c : ℝ≥0∞, a * b * (a * c) = a ^ 2 * (b * c) by intros; ring,
      eSqrt_sq]
  have hroot (ω : Config) : root W ω ≤ eSqrt (root F ω) * eSqrt (root H ω) := by
    unfold root
    refine (ENNReal.div_le_div_right (finLift_mono _ _ hG _) _).trans (le_of_eq ?_)
    rw [finLift_sqrt_mul, eSqrt_div_pair]
  have h := lintegral_sqrt_mul (percolationMeasure L β)
    (measurable_root_test hβ (G F)) (measurable_root_test hβ (G H))
  change (∫⁻ ω, root W ω ∂percolationMeasure L β) / den ≤
    eSqrt ((∫⁻ ω, root F ω ∂percolationMeasure L β) / den) *
    eSqrt ((∫⁻ ω, root H ω ∂percolationMeasure L β) / den)
  rw [eSqrt_div_pair]
  exact ENNReal.div_le_div_right ((lintegral_mono hroot).trans h) _

private theorem measurableSet_pivotal (u v : Site) (e : Bond) :
    MeasurableSet {ω : Config | e ∈ pivotalBonds ω u v} := by
  have hv : MeasurableSet {ω : Config | v ∈ cluster ω u} :=
    Bridge.measurable_cluster u (measurableSet_mem v)
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    (hv.inter (hv.preimage
      (show Measurable fun ω : Config => Function.update ω e false by fun_prop)).compl)

-- Fix a walk in the complete graph to express the event with countable unions.
private theorem measurableSet_stretch (u v : Site) (m : ℕ) (R : ℝ) :
    MeasurableSet {ω : Config | stretch ω u v m R} := by
  classical
  let G : SimpleGraph Site := ⊤
  have : Countable (G.Walk u v) := SimpleGraph.Walk.support_injective.countable
  let event (p : G.Walk u v) (e₁ e₂ : Bond) (w : Site) : Set Config :=
    {ω | p.IsPath ∧ (∀ e ∈ p.edges, e ∈ (TreeWitnesses.openGraph ω).edgeSet) ∧
      e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
      p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
      m ≤ ({e ∈ pivotalBonds ω u v |
        p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
          p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
      w ∈ e₁.1 ∧ w ∉ cluster (Function.update ω e₁ false) u ∧
      ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
        ℝ≥0∞) ≤ ENNReal.ofReal R}
  have heq : {ω : Config | stretch ω u v m R} =
      ⋃ p : G.Walk u v, ⋃ e₁ : Bond, ⋃ e₂ : Bond, ⋃ w : Site, event p e₁ e₂ w := by
    ext ω
    simp only [mem_iUnion, Set.mem_ofPred_eq, event, stretch, interval]
    constructor
    · rintro ⟨p, hp, e₁, e₂, h₁, h₂, horder, hcard, w, hw, hcut, hsize⟩
      let q := p.transfer G (fun _ he => SimpleGraph.edgeSet_mono
        (show TreeWitnesses.openGraph ω ≤ G from le_top) (p.edges_subset_edgeSet he))
      have hq : q.edges = p.edges := SimpleGraph.Walk.edges_transfer _ _
      refine ⟨q, e₁, e₂, w, hp.transfer _, ?_, h₁, h₂, ?_, ?_, hw, hcut, hsize⟩
      · simpa only [hq] using (fun _ he => p.edges_subset_edgeSet he)
      · simpa only [hq] using horder
      · simpa only [hq] using hcard
    · rintro ⟨p, e₁, e₂, w, hp, hopen, h₁, h₂, horder, hcard, hw, hcut, hsize⟩
      let q := p.transfer (TreeWitnesses.openGraph ω) hopen
      have hq : q.edges = p.edges := SimpleGraph.Walk.edges_transfer _ _
      refine ⟨q, hp.transfer _, e₁, e₂, h₁, h₂, ?_, ?_, w, hw, hcut, hsize⟩
      · simpa only [hq] using horder
      · simpa only [hq] using hcard
  rw [heq]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun e₁ =>
    MeasurableSet.iUnion fun e₂ => MeasurableSet.iUnion fun w => ?_
  have hopen (e : Sym2 Site) : MeasurableSet {ω : Config | e ∈ (TreeWitnesses.openGraph ω).edgeSet} := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet]
      change MeasurableSet {ω : Config | TreeWitnesses.adj ω a b}
      have h (hab : a ≠ b) : MeasurableSet {ω : Config |
          ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ = true} := by
        let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
        change MeasurableSet ((fun ω : Config => ω e) ⁻¹' ({true} : Set Bool))
        exact (measurable_pi_apply e) (measurableSet_singleton true)
      convert MeasurableSet.iUnion h using 1
      ext ω
      simp [TreeWitnesses.adj]
  have hwalk : MeasurableSet {ω : Config | ∀ e ∈ p.edges,
      e ∈ (TreeWitnesses.openGraph ω).edgeSet} := by
    convert MeasurableSet.iInter (fun e : {e // e ∈ p.edges} => hopen e) using 1
    ext ω
    simp
  have hpivs : Measurable fun ω : Config =>
      ({e ∈ pivotalBonds ω u v |
        p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
          p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond) := by
    apply Measurable.of_mem
    intro e
    apply measurableSet_setOfPred.mp
    exact (measurableSet_pivotal u v e).inter (MeasurableSet.const _)
  have hcard : MeasurableSet {ω : Config | m ≤ ({e ∈ pivotalBonds ω u v |
      p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
        p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard} :=
    (measurable_ncard.comp hpivs) (measurableSet_Ici (a := m))
  have hcut : MeasurableSet {ω : Config | w ∉ cluster (Function.update ω e₁ false) u} :=
    ((Bridge.measurable_cluster u (measurableSet_mem w)).preimage
      (show Measurable fun ω : Config => Function.update ω e₁ false by fun_prop)).compl
  have hsize : MeasurableSet {ω : Config |
      ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
        ℝ≥0∞) ≤ ENNReal.ofReal R} :=
    (Bridge.measurable_coe_encard.comp ((Bridge.measurable_cluster w).comp
      (show Measurable fun ω : Config => Function.update (Function.update ω e₁ false) e₂ false
        by fun_prop))) measurableSet_Iic
  exact (MeasurableSet.const _).inter (hwalk.inter ((measurableSet_pivotal u v e₁).inter
    ((measurableSet_pivotal u v e₂).inter ((MeasurableSet.const _).inter
      (hcard.inter ((MeasurableSet.const _).inter (hcut.inter hsize)))))))

@[expose] noncomputable def shiftedMark {j : ℕ} (n : ℝ) (r : ℕ) (i : Fin (j + 1)) :
    MarkTest j := fun ω _ u w => ENNReal.ofReal ((1 + (pivotalDist ω (u i) w : ℝ) / n) ^ r)

theorem measurable_shiftedMark {j : ℕ} (n : ℝ) (r : ℕ) (i : Fin (j + 1)) (u w) :
    Measurable (fun ω => shiftedMark n r i ω (cluster ω w) u w) :=
  (measurable_from_nat (f := fun k => ENNReal.ofReal ((1 + (k : ℝ) / n) ^ r))).comp
    (Auxiliary107.pivotalDist_measurable (u i) w)

@[expose] noncomputable def stretchMark {j : ℕ} (m : ℕ) (R : ℝ) (i : Fin (j + 1)) :
    MarkTest j := fun ω _ u w => if stretch ω (u i) w m R then 1 else 0

theorem measurable_stretchMark {j : ℕ} (m : ℕ) (R : ℝ) (i : Fin (j + 1)) (u w) :
    Measurable (fun ω => stretchMark m R i ω (cluster ω w) u w) :=
  Measurable.ite (measurableSet_stretch (u i) w m R) measurable_const measurable_const

theorem marked_indicator_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {m : ℕ} {R : ℝ} {j : ℕ} (i : Fin (j + 1)) (F : MarkTest j)
    (hF : ∀ u w, Measurable (fun ω => F ω (cluster ω w) u w)) :
    marked L β j (fun ω A u w => stretchMark m R i ω A u w * F ω A u w) ≤
      eSqrt (marked L β j (stretchMark m R i)) *
        eSqrt (marked L β j (fun ω A u w => F ω A u w ^ 2)) := by
  have heq (ω : Config) (A : Set Site) (u : Fin (j + 1) → Site) (w : Site) :
      stretchMark m R i ω A u w * F ω A u w =
        eSqrt (stretchMark m R i ω A u w) * eSqrt (F ω A u w ^ 2) := by
    rw [eSqrt_pow_two]
    classical
    by_cases h : stretch ω (u i) w m R <;> simp [stretchMark, eSqrt, h]
  have htest : (fun ω A u w => stretchMark m R i ω A u w * F ω A u w) =
      (fun ω A u w => eSqrt (stretchMark m R i ω A u w) * eSqrt (F ω A u w ^ 2)) := by
    funext ω A u w
    exact heq ω A u w
  rw [htest]
  exact marked_sqrt_mul hβ _ _ (measurable_stretchMark m R i) (fun u w => (hF u w).pow_const 2)
@[expose] noncomputable def pairRoot (L : ℕ) (β : ℝ≥0) (j : ℕ) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * (C.1.encard : ℝ≥0∞) * mergeRate L A C.1 *
        (mergeRate L A C.1 / ENNReal.ofReal (flowG L β * chiReal L β)) ^ (2 * j)) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

@[expose] noncomputable def shiftedPair {j : ℕ} (n : ℝ) (r : ℕ)
    (i₁ i₂ : Fin (j + 1)) : MarkTest j := fun ω _ u _ =>
  ENNReal.ofReal ((1 + (pivotalDist ω (u i₁) (u i₂) : ℝ) / n) ^ r)

theorem shiftedPair_le {j : ℕ} {n : ℝ} (hn : 0 ≤ n) (r : ℕ) (i₁ i₂ : Fin (j + 1))
    {ω : Config} {A : Set Site} {u : Fin (j + 1) → Site} {w : Site}
    (h₁₂ : u i₂ ∈ cluster ω (u i₁)) (h₁w : w ∈ cluster ω (u i₁)) :
    shiftedPair n r i₁ i₂ ω A u w ≤
      ENNReal.ofReal (2 ^ r) * (shiftedMark n r i₁ ω A u w + shiftedMark n r i₂ ω A u w) := by
  dsimp [shiftedPair, shiftedMark]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcast := Nat.cast_le (α := ℝ).mpr (pivotal_triangle h₁₂ h₁w)
  push_cast at hcast
  have hd := div_le_div_of_nonneg_right hcast hn
  rw [add_div] at hd
  refine (pow_le_pow_left₀ (by positivity) ?_ r).trans
    (sum_power_le r (by positivity) (by positivity))
  linarith

private theorem tsum_on_cluster {A M : Set Site} (hM : M ⊆ A) (F : Site → ℝ≥0∞) :
    (∑' w : A, if (w : Site) ∈ M then F w else 0) = ∑' w : M, F w := by
  classical
  let S : Set A := {w | (w : Site) ∈ M}
  let e : M ≃ S :=
    ⟨fun x => ⟨⟨x.1, hM x.2⟩, x.2⟩, fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑' w : S, F w.1.1 := (tsum_subtype S (fun w => F w.1)).symm
    _ = _ := (e.tsum_eq (fun x => F x.1.1)).symm

private theorem tsum_constant_cluster (M : Set Site) (c : ℝ≥0∞) :
    (∑' _ : M, c) = (M.encard : ℝ≥0∞) * c := by
  rw [← ENNReal.tsum_set_one, ← ENNReal.tsum_mul_right]
  simp

private theorem shifted_path_comparison {ω : Config} {u v a w : Site} {n : ℝ}
    (hn : 0 ≤ n) (r : ℕ) (h : pivotalDist ω u v ≤ 8 * pivotalDist ω a w) :
    ENNReal.ofReal ((1 + (pivotalDist ω u v : ℝ) / n) ^ r) ≤
      ENNReal.ofReal (8 ^ r) * ENNReal.ofReal ((1 + (pivotalDist ω a w : ℝ) / n) ^ r) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  have hc := Nat.cast_le (α := ℝ).mpr h
  push_cast at hc
  have hd := div_le_div_of_nonneg_right hc hn
  rw [mul_div_assoc] at hd
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

-- The geometry supplies a set of replacement roots large enough to bound the inside sum.
theorem marked_end_stretch_split (horder : PathOrder) (L : ℕ) (β : ℝ≥0)
    {j : ℕ} (i₁ i₂ : Fin (j + 1)) {n : ℝ} (hn : 0 ≤ n) (r : ℕ)
    {m k : ℕ} (hm : 8 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ (m + 1) / 2) (R : ℝ) :
    let diag : MarkTest j := fun ω A u w =>
      stretchMark k R i₁ ω A u w * shiftedMark n r i₁ ω A u w +
        stretchMark k R i₂ ω A u w * shiftedMark n r i₂ ω A u w
    let cross : MarkTest j := fun ω A u w =>
      stretchMark m R i₁ ω A u w * shiftedMark n r i₂ ω A u w +
        stretchMark m R i₂ ω A u w * shiftedMark n r i₁ ω A u w
    marked L β j (fun ω A u w => if stretch ω (u i₁) (u i₂) m R then
        shiftedPair n r i₁ i₂ ω A u w else 0) ≤
      marked L β j (fun ω A u w =>
        ENNReal.ofReal (8 ^ r) * diag ω A u w +
          ENNReal.ofReal (2 ^ r) * (diag ω A u w + cross ω A u w)) := by
  classical
  intro diag cross
  apply marked_mono_sum
  intro C ω A u
  let σ := closeAt C ω
  let x := (u i₁).1
  let y := (u i₂).1
  let configMarks := fun i => (u i).1
  have hA : A.1 = cluster σ x := by
    obtain ⟨v, _, hv⟩ := A.2
    exact hv.trans (cluster_eq_of_mem (hv ▸ (u i₁).2)).symm
  by_cases hE : stretch σ x y m R
  · obtain ⟨M, hM, D, hD, hMD, hout, hin⟩ := stretch_root_transfer horder hm hk hkm hE
    have hMA := hA.symm ▸ hM
    have hDA := hA.symm ▸ hD
    let g := shiftedPair n r i₁ i₂ σ A.1 configMarks x
    have hd (w : D) : g ≤ ENNReal.ofReal (8 ^ r) * diag σ A.1 configMarks w := by
      rcases hin w w.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (shifted_path_comparison hn r h₂).trans
          (mul_le_mul_right (by simp [diag, stretchMark, shiftedMark, configMarks, x, h₁]) _)
      · exact (shifted_path_comparison hn r h₂).trans
          (mul_le_mul_right (by simp [diag, stretchMark, shiftedMark, configMarks, y, h₁]) _)
    have ho (w : A.1) (hwM : (w : Site) ∉ M) :
        g ≤ ENNReal.ofReal (2 ^ r) * (diag σ A.1 configMarks w + cross σ A.1 configMarks w) := by
      have h₁₂ : y ∈ cluster σ x := hA ▸ (u i₂).2
      have h₁w : (w : Site) ∈ cluster σ x := hA ▸ w.2
      refine (shiftedPair_le hn r i₁ i₂ (w := (w : Site)) (A := A.1) h₁₂ h₁w).trans (mul_le_mul_right ?_ _)
      rcases hout w ⟨h₁w, hwM⟩ with h | h
      · have hs := stretch_mono (show k ≤ m by omega) h
        simp only [diag, cross, stretchMark, configMarks, x, h, hs, ↓reduceIte, one_mul, add_assoc]
        gcongr
        exact le_add_self.trans' le_self_add
      · have hs := stretch_mono (show k ≤ m by omega) h
        simp [diag, cross, stretchMark, configMarks, y, h, hs, add_comm, add_left_comm]
        gcongr
        exact le_add_self.trans' le_self_add
    have hinner : (∑' w : A.1, if (w : Site) ∈ M then g else 0) ≤
        ∑' w : A.1, ENNReal.ofReal (8 ^ r) * diag σ A.1 configMarks w := by
      rw [tsum_on_cluster hMA (fun _ => g), tsum_constant_cluster]
      refine (mul_le_mul_left (ENat.toENNReal_mono hMD) g).trans ?_
      rw [← tsum_constant_cluster D, ← tsum_on_cluster hDA (fun _ => g)]
      refine tsum_le_tsum fun w => ?_
      split_ifs with hw
      · exact hd ⟨w, hw⟩
      · exact zero_le
    simp only [show ∀ w : A.1, (if stretch (closeAt C ω) (↑(u i₁)) (↑(u i₂)) m R then
      shiftedPair n r i₁ i₂ (closeAt C ω) A.1 (fun i => (u i).1) w else 0) = g
        from fun _ => by simp [hE, σ, x, y, configMarks, g, shiftedPair]]
    rw [show (fun _ : A.1 => g) =
        (fun w : A.1 => (if (w : Site) ∈ M then g else 0) + (if (w : Site) ∈ M then 0 else g))
        by funext w; split_ifs <;> simp, tsum_add, tsum_add]
    exact add_le_add hinner (tsum_le_tsum fun w => by
      by_cases hw : (w : Site) ∈ M
      · simp [hw]
      · simpa only [hw, ite_false] using ho w hw)
  · exact tsum_le_tsum fun w => by
      simp [show ¬ stretch (closeAt C ω) (u i₁) (u i₂) m R from hE]

theorem marked_shifted_power {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℝ} (hn : 0 ≤ n) (r : ℕ) {j : ℕ} (i : Fin (j + 1)) :
    marked L β j (shiftedMark n r i) ≤
      ENNReal.ofReal (2 ^ r) * (marked L β j (fun _ _ _ _ => 1) + marked L β j (markPower n r i)) := by
  rw [← marked_add hβ (fun _ _ => measurable_const), ← marked_scale _ ENNReal.ofReal_ne_top]
  apply marked_mono
  intro C ω A u w
  dsimp [shiftedMark, markPower]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_pow] using
    (sum_power_le r (x := 1) (y := (pivotalDist (closeAt C ω) (u i) w : ℝ) / n)
      (by positivity) (by positivity))

theorem marked_mass_le {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    marked L β j (fun _ _ _ _ => 1) ≤
      ENNReal.ofReal (flowG L β ^ (-(1 / 2) : ℝ)) * eSqrt (pairRoot L β j) := by
  have h := Auxiliary88.marked_contact_cs hL hβ j (0 : Fin (j + 1))
    (fun _ _ _ => 1) (fun _ _ => measurable_const) 1
  dsimp only at h
  simp only [ENNReal.one_rpow, mul_one, one_pow] at h
  apply h
  intro C u
  simp_rw [ENNReal.tsum_set_one]
  by_cases hu : u ∈ C
  · simp [clusterOff, hu]
  · simpa only [offMoment, pow_one] using Auxiliary49.offMoment_one_le_susceptibility L β C u hu

theorem nχ_pos {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L β) :
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    0 < flowG L β * chiReal L β / a := by
  obtain ⟨b₀, hb₀, hle, _⟩ := Auxiliary269.exists_entry_time hL hβ hs
  have hb : 0 < (β : ℝ) := by linarith
  have ha : 0 < entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) := by
    exact div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb (entryJ_pos hL))))
  exact div_pos (mul_pos (Auxiliary243.flowG_pos hL hβ) (chiReal_pos (by simpa using hβ))) ha

theorem cross_ratio {n k m c : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hkm : 2 * k ≤ m) (hc : 0 ≤ c) :
    (n / m) ^ (1 / 2 : ℝ) / (1 + m / n) * Real.exp (-(c * m)) ≤
      n / k * Real.exp (-(c * k)) ^ 2 := by
  have hm : 0 < m := by linarith
  have ht : 0 < n / m := div_pos hn hm
  have hs := Real.sq_sqrt ht.le
  have hratio : (n / m) ^ (1 / 2 : ℝ) / (1 + m / n) ≤ n / m := by
    rw [← Real.sqrt_eq_rpow]
    apply (div_le_iff₀ (by positivity)).mpr
    have hprod : n / m * (m / n) = 1 := by field_simp
    rw [mul_add, mul_one, hprod]
    nlinarith [hs, sq_nonneg (Real.sqrt (n / m) - 1 / 2)]
  apply mul_le_mul (hratio.trans (div_le_div_of_nonneg_left hn.le hk (by linarith)))
    _ (Real.exp_pos _).le (by positivity)
  rw [pow_two, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hkm hc])

theorem cross_powers (r : ℕ) (hr : 1 ≤ r) {G B : ℝ} (hG : 0 < G) (hB : 0 ≤ B) :
    G⁻¹ * (G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)) ≤
      G⁻¹ ^ 2 * (1 + B) ^ (2 * r) * (G ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
  have hBp : B ^ (2 * r) ≤ (1 + B) ^ (2 * r) * B ^ (1 / 2 : ℝ) := by
    rcases hB.eq_or_lt with hzero | hB
    · subst B
      simp [zero_pow (by omega : 2 * r ≠ 0)]
    by_cases h : B ≤ 1
    · have hr' : (1 / 2 : ℝ) ≤ (2 * r : ℕ) := by
        have h' : (1 : ℝ) ≤ r := by exact_mod_cast hr
        push_cast
        linarith
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_ge hB h hr').trans (by
        conv_lhs => rw [← one_mul (B ^ (1 / 2 : ℝ))]
        apply mul_le_mul_of_nonneg_right
        exact one_le_pow₀ (show 1 ≤ 1 + B by linarith)
        positivity)
    · have hpow := pow_le_pow_left₀ hB.le (show B ≤ 1 + B by linarith) (2 * r)
      exact hpow.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (le_of_not_ge h) (by positivity)))
  have hg : G⁻¹ * G ^ (-(1 / 2) : ℝ) = G⁻¹ ^ 2 * G ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hG.le,
      ← Real.rpow_add hG, ← Real.rpow_add hG]
    norm_num
  calc
    _ = (G⁻¹ * G ^ (-(1 / 2) : ℝ)) * B ^ (2 * r) := by ring
    _ ≤ (G⁻¹ * G ^ (-(1 / 2) : ℝ)) * ((1 + B) ^ (2 * r) * B ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hBp (by positivity)
    _ = _ := by rw [hg]; ring

end Auxiliary89
end Z6

end
