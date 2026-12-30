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
public import Z6.Proofs.TwoContactEndsPivotalBoundsAux2

/-!
# Mixed term and sixth volume moment for the two-contact pivotal bounds

The mixed term uses the sixth volume moment to control the contribution from the full-length
event.
-/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary89

open SimpleGraph TreeWitnesses

theorem cross_factor (r : ℕ) (hr : 1 ≤ r) {G B n k m c a b C : ℝ}
    (hG : 0 < G) (hB : 0 ≤ B) (hn : 0 < n) (hk : 0 < k) (hkm : 2 * k ≤ m) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (P V W : ℝ≥0∞)
    (hW : ENNReal.ofReal (G ^ 4 * B ^ 4) * W ≤ ENNReal.ofReal C) :
    eSqrt (ENNReal.ofReal (a * G⁻¹ * (n / m) ^ (1 / 2 : ℝ) *
      Real.exp (-(c * m)) / (1 + m / n)) * eSqrt P * W ^ (1 / 8 : ℝ)) *
    eSqrt (ENNReal.ofReal (b * G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)) * eSqrt P *
      V ^ (1 / 4 : ℝ)) ≤
    ENNReal.ofReal (Real.sqrt (a * b * C ^ (1 / 8 : ℝ)) * G⁻¹ *
      (1 + B) ^ r * (n / k) ^ (1 / 2 : ℝ) * Real.exp (-(c * k))) *
      eSqrt P * V ^ (1 / 8 : ℝ) := by
  have hm : 0 < m := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) :
      (x ^ 4) ^ (1 / 8 : ℝ) = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hκ : ENNReal.ofReal (G ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) * W ^ (1 / 8 : ℝ) ≤
      ENNReal.ofReal (C ^ (1 / 8 : ℝ)) := by
    have e : (0 : ℝ) ≤ 1 / 8 := by norm_num
    have h := ENNReal.rpow_le_rpow hW e
    rw [ENNReal.mul_rpow_of_nonneg _ _ e,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) e, ENNReal.ofReal_rpow_of_nonneg hC e,
      Real.mul_rpow (by positivity) (by positivity), hpow G hG.le, hpow B hB] at h
    exact h
  let Q := G⁻¹ * (1 + B) ^ r * (n / k) ^ (1 / 2 : ℝ) * Real.exp (-(c * k))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hQN : Q ^ 2 = G⁻¹ ^ 2 * (1 + B) ^ (2 * r) * (n / k) * Real.exp (-(c * k)) ^ 2 := by
    dsimp [Q]
    rw [← Real.sqrt_eq_rpow]
    simp only [mul_pow, ← pow_mul, Nat.mul_comm r 2, Real.sq_sqrt (by positivity : 0 ≤ n / k)]
  have hcoef :
      (a * G⁻¹ * (n / m) ^ (1 / 2 : ℝ) * Real.exp (-(c * m)) / (1 + m / n)) *
        (b * G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)) ≤
      (a * b * Q ^ 2) * (G ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    rw [hQN]
    calc
      _ = (a * b) * (G⁻¹ * (G ^ (-(1 / 2) : ℝ) * B ^ (2 * r))) *
          (((n / m) ^ (1 / 2 : ℝ) / (1 + m / n)) * Real.exp (-(c * m))) := by ring
      _ ≤ (a * b) * (G⁻¹ ^ 2 * (1 + B) ^ (2 * r) * (G ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ))) *
          (n / k * Real.exp (-(c * k)) ^ 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (cross_powers r hr hG hB)
          (mul_nonneg ha hb)) (cross_ratio hn hk hkm hc) (by positivity) (by positivity)
      _ = _ := by ring
  rw [← eSqrt_mul]
  refine (eSqrt_mono ?_).trans (le_of_eq (eSqrt_pow_two _))
  let u := a * G⁻¹ * (n / m) ^ (1 / 2 : ℝ) * Real.exp (-(c * m)) / (1 + m / n)
  let w := b * G ^ (-(1 / 2) : ℝ) * B ^ (2 * r)
  have hgroup : Real.sqrt (a * b * C ^ (1 / 8 : ℝ)) * G⁻¹ * (1 + B) ^ r *
      (n / k) ^ (1 / 2 : ℝ) * Real.exp (-(c * k)) =
      Real.sqrt (a * b * C ^ (1 / 8 : ℝ)) * Q := by dsimp [Q]; ring
  rw [hgroup]
  change (ENNReal.ofReal u * eSqrt P * W ^ (1 / 8 : ℝ)) *
      (ENNReal.ofReal w * eSqrt P * V ^ (1 / 4 : ℝ)) ≤
    (ENNReal.ofReal (Real.sqrt (a * b * C ^ (1 / 8 : ℝ)) * Q) *
        eSqrt P * V ^ (1 / 8 : ℝ)) ^ 2
  have hpair : eSqrt P * eSqrt P = P := by rw [← pow_two, eSqrt_sq]
  have hV : (V ^ (1 / 8 : ℝ)) ^ 2 = V ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hnorm : (Real.sqrt (a * b * C ^ (1 / 8 : ℝ)) * Q) ^ 2 =
      (a * b * Q ^ 2) * C ^ (1 / 8 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hcoe : ENNReal.ofReal u * ENNReal.ofReal w = ENNReal.ofReal (u * w) :=
    (ENNReal.ofReal_mul hu).symm
  have ht : (ENNReal.ofReal (Real.sqrt (a * b * C ^ (1 / 8 : ℝ)) * Q) *
      eSqrt P * V ^ (1 / 8 : ℝ)) ^ 2 =
      (ENNReal.ofReal (a * b * Q ^ 2) * ENNReal.ofReal (C ^ (1 / 8 : ℝ))) *
        P * V ^ (1 / 4 : ℝ) := by
    rw [mul_pow, mul_pow, eSqrt_sq, hV, ← ENNReal.ofReal_pow (by positivity), hnorm,
      ENNReal.ofReal_mul (by positivity : 0 ≤ a * b * Q ^ 2)]
  rw [ht]
  calc
    _ = (ENNReal.ofReal (u * w) * W ^ (1 / 8 : ℝ)) * P * V ^ (1 / 4 : ℝ) := by
      calc
        _ = (ENNReal.ofReal u * ENNReal.ofReal w * W ^ (1 / 8 : ℝ)) *
            (eSqrt P * eSqrt P) * V ^ (1 / 4 : ℝ) := by ac_rfl
        _ = _ := by rw [hcoe, hpair]
    _ ≤ (ENNReal.ofReal (a * b * Q ^ 2) *
          (ENNReal.ofReal (G ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) * W ^ (1 / 8 : ℝ))) *
        P * V ^ (1 / 4 : ℝ) := by
      rw [← mul_assoc (ENNReal.ofReal (a * b * Q ^ 2)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ a * b * Q ^ 2)]
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal hcoef) _) _) _
    _ ≤ _ := mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hκ _) _) _

/-! # Sixth volume moment for the two-contact pivotal bounds

The tree-graph estimate groups the three incident edges at each of three
nonadjacent branch vertices. The three resulting connection kernels have
row sum equal to the second cluster volume moment. The two remaining edges
contribute susceptibility factors.
-/

@[expose] noncomputable def normVolumeFactor (L : ℕ) (β : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  1 + volumeBiased L β (fun A =>
    ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (k - 1))

/-! ## The sixth volume moment -/

private theorem restrict_binary {α : Type*} [DecidableEq α] {A S : Finset α}
    {H : Finset (Finset α)} (hH : H ∈ ShapeCount.hierSet S) (hA : A ∈ H) :
    H.filter (· ⊆ A) ∈ ShapeCount.hierSet A := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S H with
  | ind n ih =>
    obtain ⟨lam, hcard⟩ := ShapeCount.mem_hierSet.mp hH
    by_cases e : A = S
    · subst A
      rwa [Finset.filter_true_of_mem fun a ha => lam.sub a ha]
    have hS : 2 ≤ S.card := by
      have h₁ := Finset.card_pos.mpr (lam.ne A hA)
      have h₂ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨lam.sub A hA, e⟩)
      omega
    obtain ⟨m, hm⟩ := lam.ne A hA
    obtain ⟨P, hmP, hPS, hne, h₁, h₂, hsplit⟩ := lam.split_hier hS hcard (lam.sub A hA hm)
    have hmem : A ∈ H.filter (· ⊆ P) ∨ A ∈ H.filter (· ⊆ S \ P) := by
      rw [hsplit] at hA
      simp only [ShapeCount.compose_eq, Finset.mem_insert, Finset.mem_union] at hA
      exact hA.resolve_left e
    have hrec (B : Finset α) (hB : B.card < S.card)
        (hF : H.filter (· ⊆ B) ∈ ShapeCount.hierSet B)
        (hA' : A ∈ H.filter (· ⊆ B)) :
        H.filter (· ⊆ A) ∈ ShapeCount.hierSet A := by
      have h := ih B.card (hn ▸ hB) hF hA' rfl
      rwa [Finset.filter_filter, Finset.filter_congr (by
        intro D _
        exact and_iff_right_of_imp fun h => h.trans (Finset.mem_filter.mp hA').2)] at h
    rcases hmem with hA' | hA'
    · exact hrec P (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hPS, hne⟩)) h₁ hA'
    · apply hrec (S \ P) _ h₂ hA'
      rw [Finset.card_sdiff_of_subset hPS]
      have := Finset.card_pos.2 ⟨m, hmP⟩
      omega

private theorem two_children {H : ↥(binaryHierarchies 6)} (A : ↥H.1) (hA : 1 < A.1.card) :
    ∃ b c : ↥H.1, b ≠ c ∧ ∀ d, TreeGraph.parOf H.1 d = some A ↔ d = b ∨ d = c := by
  classical
  have hH : H.1 ∈ ShapeCount.hierSet (Finset.univ : Finset (Fin 6)) := by
    rw [← binaryHierarchies_eq_hierSet]
    exact H.2
  obtain ⟨lam, hc⟩ := ShapeCount.mem_hierSet.mp (restrict_binary hH A.2)
  obtain ⟨m, hm⟩ := lam.ne A.1 lam.top
  obtain ⟨B, hmB, hBA, hBA', hB, hC, hcover⟩ := lam.split_binary hA hc hm
  let b : ↥H.1 := ⟨B, (Finset.mem_filter.mp hB).1⟩
  let c : ↥H.1 := ⟨A.1 \ B, (Finset.mem_filter.mp hC).1⟩
  have hbc : b ≠ c := fun he => (Finset.mem_sdiff.mp (show m ∈ c.1 from he ▸ hmB)).2 hmB
  have hbA : b.1 ⊂ A.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hBA'⟩
  have hcA : c.1 ⊂ A.1 := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he =>
    (Finset.mem_sdiff.mp (show m ∈ c.1 from he.symm ▸ hm)).2 hmB⟩
  have hlocal (d : ↥H.1) (hd : d.1 ⊂ A.1) : d.1 ⊆ b.1 ∨ d.1 ⊆ c.1 :=
    hcover d.1 (Finset.mem_filter.mpr ⟨d.2, hd.le⟩) hd.ne
  have hdb : Disjoint b.1 c.1 := Finset.disjoint_sdiff
  have hp (d : ↥H.1) (hd : d = b ∨ d = c) : TreeGraph.parOf H.1 d = some A := by
    have hdA : d.1 ⊂ A.1 := hd.elim (fun e => e.symm ▸ hbA) (fun e => e.symm ▸ hcA)
    cases hPar : TreeGraph.parOf H.1 d with
    | none => exact (TreeGraph.parOf_none hPar A hdA).elim
    | some p =>
      obtain ⟨hDp, hmin⟩ := TreeGraph.parOf_some hPar
      have hl := ((Finset.mem_filter.mp H.2).2.2.2.2.1) p.1 p.2 A.1 A.2
      rcases hl with hl | hl | hl
      · have he : p = A := by
          by_contra hne
          have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨hl, fun h => hne (Subtype.ext h)⟩
          rcases hlocal p hlt with hh | hh <;> rcases hd with rfl | rfl
          · exact hDp.not_ge hh
          · obtain ⟨x, hx⟩ := lam.ne c.1 hC
            exact (Finset.disjoint_left.mp hdb (hh (hDp.le hx)) hx)
          · exact (Finset.disjoint_left.mp hdb hmB (hh (hDp.le hmB)))
          · exact hDp.not_ge hh
        exact congrArg some he
      · exact congrArg some (Subtype.ext (Finset.eq_of_subset_of_card_le hl (hmin A hdA)).symm)
      · obtain ⟨x, hx⟩ := ((Finset.mem_filter.mp H.2).2.2.2.1) d.1 d.2
        exact (Finset.disjoint_left.mp hl (hDp.le hx) (hdA.le hx)).elim
  refine ⟨b, c, hbc, fun d => ⟨?_, hp d⟩⟩
  intro hd
  obtain ⟨hdA, hmin⟩ := TreeGraph.parOf_some hd
  rcases hlocal d hdA with hh | hh
  · exact Or.inl (Subtype.ext (by
      by_contra hne
      have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨hh, hne⟩
      exact (Nat.not_lt_of_ge (hmin b hlt)) (Finset.card_lt_card hbA)))
  · exact Or.inr (Subtype.ext (by
      by_contra hne
      have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨hh, hne⟩
      exact (Nat.not_lt_of_ge (hmin c hlt)) (Finset.card_lt_card hcA)))

private def tripleConn (x y z : Site) : Set Config :=
  {ω | y ∈ cluster ω x ∧ z ∈ cluster ω x}

private theorem tripleConn_row (L : ℕ) (β : ℝ≥0) (x : Site) :
    (∑' p : Site × Site, percolationMeasure L β (tripleConn x p.1 p.2)) =
      volumeMoment L β 2 := by
  classical
  have htrans (y z : Site) :
      percolationMeasure L β (tripleConn x (y + x) (z + x)) =
        percolationMeasure L β (tripleConn 0 y z) := by
    have hmeas : MeasurableSet (tripleConn x (y+x) (z+x)) :=
      (Bridge.measurable_cluster x (measurableSet_mem _)).inter
        (Bridge.measurable_cluster x (measurableSet_mem _))
    calc
      _ = Measure.map (shiftConfig x) (percolationMeasure L β) (tripleConn x (y + x) (z + x)) := by
        rw [(measurePreserving_shiftConfig L β x).map_eq]
      _ = _ := by
        rw [Measure.map_apply (measurePreserving_shiftConfig L β x).measurable hmeas]
        congr 1
        ext ω
        change (y + x ∈ cluster (shiftConfig x ω) x ∧ z + x ∈ cluster (shiftConfig x ω) x) ↔
          y ∈ cluster ω 0 ∧ z ∈ cluster ω 0
        simpa only [zero_add] using ((add_mem_cluster_shiftConfig_iff x ω 0 y).and
          (add_mem_cluster_shiftConfig_iff x ω 0 z))
  let et : Site × Site ≃ Site × Site := (Equiv.addRight x).prodCongr (Equiv.addRight x)
  rw [← et.tsum_eq, TreeGraph.volumeMoment_eq_tsum L β 2]
  simp_rw [show ∀ z : Site × Site, et z = (z.1 + x, z.2 + x) from fun _ => rfl, htrans]
  refine (Equiv.tsum_eq (finTwoArrowEquiv Site) _).symm.trans (tsum_congr fun z => ?_)
  congr 1
  ext ω
  change (_ ∧ _) ↔ ∀ (i : Fin 2), z i ∈ cluster ω 0
  rw [Fin.forall_fin_two]
  rfl

private noncomputable def groupHead {ι : Type*} (par : ι → Option ι) (S : Finset ι)
    (a : ι) : ι := open Classical in
  match par a with
  | none => a
  | some b => if b ∈ S then b else a

private theorem groupHead_nonselected {ι : Type*} [DecidableEq ι] {par : ι → Option ι}
    {S : Finset ι} {a b : ι} (hb : b ∉ S) : groupHead par S a = b ↔ a = b ∧
    (∀ c ∈ S, par a ≠ some c) := by
  cases ha : par a with
  | none => simp [groupHead, ha]
  | some c =>
    by_cases hc : c ∈ S
    · have hcb : c ≠ b := fun h => hb (h ▸ hc)
      simp [groupHead, ha, hc, hcb]
    · simp [groupHead, ha, hc]

private theorem groupHead_selected {ι : Type*} [DecidableEq ι] {par : ι → Option ι}
    {S : Finset ι} (hS : ∀ a ∈ S, ∀ b ∈ S, par a ≠ some b)
    {a b : ι} (hb : b ∈ S) : groupHead par S a = b ↔ a = b ∨ par a = some b := by
  cases ha : par a with
  | none => simp [groupHead, ha]
  | some c =>
    by_cases hc : c ∈ S
    · have hab : a ≠ b := fun h => hS a (h.symm ▸ hb) c hc ha
      simp [groupHead, ha, hc, hab]
    · have hcb : c ≠ b := fun h => hc (h.symm ▸ hb)
      simp [groupHead, ha, hc, hcb]

private theorem groupHead_idem {ι : Type*} [DecidableEq ι] {par : ι → Option ι}
    {S : Finset ι} (hS : ∀ a ∈ S, ∀ b ∈ S, par a ≠ some b) (a : ι) :
    groupHead par S (groupHead par S a) = groupHead par S a := by
  let b := groupHead par S a
  by_cases hb : b ∈ S
  · exact (groupHead_selected hS hb).mpr (Or.inl rfl)
  · obtain ⟨ha, h⟩ := (groupHead_nonselected hb).mp (show groupHead par S a = b from rfl)
    exact (groupHead_nonselected hb).mpr ⟨rfl, fun c hc hcB =>
      h c hc ((congrArg par ha).trans hcB)⟩

private theorem group_count {ι : Type*} [Fintype ι] [DecidableEq ι] {par : ι → Option ι}
    {S : Finset ι} (hS : ∀ a ∈ S, ∀ b ∈ S, par a ≠ some b)
    {children : ι → ι × ι}
    (hc : ∀ a ∈ S, (children a).1 ≠ (children a).2 ∧ ∀ b,
      par b = some a ↔ b = (children a).1 ∨ b = (children a).2)
    (hpar : ∀ a b, par a = some b → a ≠ b) :
    let Q := (Finset.univ : Finset ι).image (groupHead par S)
    S ⊆ Q ∧ Q.card + 2 * S.card = Fintype.card ι := by
  classical
  intro Q
  have hsQ : S ⊆ Q := fun a ha => Finset.mem_image.mpr
    ⟨a, Finset.mem_univ _, (groupHead_selected hS ha).mpr (Or.inl rfl)⟩
  let fiber (b : ι) := (Finset.univ : Finset ι).filter (fun a => groupHead par S a = b)
  have hfix (b : ι) (hb : b ∈ Q) : groupHead par S b = b := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact groupHead_idem hS a
  have hcard (b : ι) (hb : b ∈ Q) : (fiber b).card = 1 + if b ∈ S then 2 else 0 := by
    by_cases hbS : b ∈ S
    · obtain ⟨hne, hh⟩ := hc b hbS
      have h₁ := hpar _ _ ((hh _).mpr (Or.inl rfl))
      have h₂ := hpar _ _ ((hh _).mpr (Or.inr rfl))
      have heq : fiber b = {b, (children b).1, (children b).2} := by
        ext a
        simp [fiber, groupHead_selected hS hbS, hh]
      rw [heq]
      simp [h₁.symm, h₂.symm, hne, hbS]
    · have heq : fiber b = {b} := by
        ext a
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => ((groupHead_nonselected hbS).mp h).1, fun h => h.symm ▸ hfix b hb⟩
      simp [heq, hbS]
  refine ⟨hsQ, ?_⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := groupHead par S) (s := Finset.univ)
    (t := Q) (fun a _ => Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  change Fintype.card ι = ∑ b ∈ Q, (fiber b).card at hsum
  rw [Finset.sum_congr rfl hcard, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite] at hsum
  have hfilter : Q.filter (· ∈ S) = S := by
    ext b
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hsQ h, h⟩⟩
  simp [hfilter] at hsum
  omega

private structure SixGrouping (H : ↥(binaryHierarchies 6)) where
  selected : Finset ↥H.1
  card_selected : selected.card = 3
  internal : ∀ a ∈ selected, 1 < a.1.card
  independent : ∀ a ∈ selected, ∀ b ∈ selected, TreeGraph.parOf H.1 a ≠ some b

private noncomputable def SixGrouping.children {H : ↥(binaryHierarchies 6)}
    (D : SixGrouping H) (a : ↥H.1) : ↥H.1 × ↥H.1 := by
  classical
  exact if ha : a ∈ D.selected then
    let h := two_children a (D.internal a ha)
    (h.choose, h.choose_spec.choose)
  else (a, a)

private theorem SixGrouping.children_spec {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    {a : ↥H.1} (ha : a ∈ D.selected) :
    (D.children a).1 ≠ (D.children a).2 ∧
      ∀ b, TreeGraph.parOf H.1 b = some a ↔ b = (D.children a).1 ∨ b = (D.children a).2 := by
  classical
  simpa [SixGrouping.children, ha] using (two_children a (D.internal a ha)).choose_spec.choose_spec

private noncomputable abbrev SixGrouping.heads {H : ↥(binaryHierarchies 6)} (D : SixGrouping H) :
    Finset ↥H.1 :=
  open Classical in Finset.univ.image (groupHead (TreeGraph.parOf H.1) D.selected)

private theorem SixGrouping.heads_spec {H : ↥(binaryHierarchies 6)} (D : SixGrouping H) :
    D.selected ⊆ D.heads ∧ D.heads.card = 5 := by
  classical
  obtain ⟨hS, hc⟩ := group_count D.independent
    (fun _ ha => D.children_spec ha)
    (fun a b hab he => (TreeGraph.parOf_some hab).1.ne (congrArg Subtype.val he))
  have hH : Fintype.card ↥H.1 = 11 := (Fintype.card_coe _).trans (TreeGraph.card_hier H)
  change D.heads.card + 2 * D.selected.card = Fintype.card ↥H.1 at hc
  rw [hH, D.card_selected] at hc
  exact ⟨hS, by omega⟩

private abbrev SixGrouping.Kept {H : ↥(binaryHierarchies 6)} (D : SixGrouping H) :=
  {a : ↥H.1 // a ∉ D.selected}

private noncomputable def SixGrouping.head {H : ↥(binaryHierarchies 6)}
    (D : SixGrouping H) (a : ↥H.1) : ↥D.heads :=
  open Classical in ⟨groupHead (TreeGraph.parOf H.1) D.selected a,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private theorem SixGrouping.head_fixed {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    (a : ↥D.heads) : D.head a.1 = a := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp a.2
  exact Subtype.ext (by
    unfold SixGrouping.head
    change groupHead _ _ a.1 = a.1
    rw [← hb, groupHead_idem D.independent])

private theorem SixGrouping.parent_kept {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    (a : ↥D.heads) {b : ↥H.1} (h : TreeGraph.parOf H.1 a.1 = some b) : b ∉ D.selected := by
  classical
  intro hb
  have hg := (groupHead_selected D.independent hb).mpr (Or.inr h)
  have he : b = a.1 := hg.symm.trans (congrArg Subtype.val (D.head_fixed a))
  exact (TreeGraph.parOf_some h).1.ne (congrArg Subtype.val he.symm)

private theorem SixGrouping.child_kept {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    {a : ↥H.1} (ha : a ∈ D.selected) (s : Bool) :
    (if s then (D.children a).2 else (D.children a).1) ∉ D.selected := by
  classical
  intro hb
  have h := (D.children_spec ha).2 (if s then (D.children a).2 else (D.children a).1)
  exact D.independent _ hb a ha (h.mpr (by cases s <;> simp))

private noncomputable def SixGrouping.endpoint {H : ↥(binaryHierarchies 6)}
    (D : SixGrouping H) (a : ↥D.heads) (s : Bool) : D.Kept := by
  classical
  exact if ha : a.1 ∈ D.selected then
    ⟨if s then (D.children a.1).2 else (D.children a.1).1, D.child_kept ha s⟩
  else ⟨a.1, ha⟩

private theorem SixGrouping.place {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    (a : D.Kept) : ∃ s : Bool, D.endpoint (D.head a.1) s = a := by
  classical
  by_cases hh : (D.head a.1).1 ∈ D.selected
  · rcases (groupHead_selected D.independent hh).mp rfl with h | h
    · exact False.elim (a.2 (h.symm ▸ hh))
    · rcases (D.children_spec hh).2 a.1 |>.mp h with h₁ | h₂
      · exact ⟨false, Subtype.ext (by simpa [SixGrouping.endpoint, hh] using h₁.symm)⟩
      · exact ⟨true, Subtype.ext (by simpa [SixGrouping.endpoint, hh] using h₂.symm)⟩
  · have h : a.1 = (D.head a.1).1 := ((groupHead_nonselected hh).mp rfl).1
    exact ⟨false, Subtype.ext (by simpa [SixGrouping.endpoint, hh] using h.symm)⟩

private noncomputable def SixGrouping.parent {H : ↥(binaryHierarchies 6)}
    (D : SixGrouping H) (a : ↥D.heads) : Option D.Kept :=
  (TreeGraph.parOf H.1 a.1).pmap
    (fun b hb => ⟨b, D.parent_kept a hb⟩) (fun _ hb => hb)

private theorem SixGrouping.parent_rank {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    {a : ↥D.heads} {b : D.Kept} (h : D.parent a = some b) :
    a.1.1.card < (D.head b.1).1.1.card := by
  classical
  obtain ⟨c, hc, -, rfl⟩ := Option.pmap_eq_some_iff.mp h
  have hlt := Finset.card_lt_card (TreeGraph.parOf_some hc).1
  change a.1.1.card < (groupHead (TreeGraph.parOf H.1) D.selected c).1.card
  cases hc' : TreeGraph.parOf H.1 c with
  | none => simpa [groupHead, hc'] using hlt
  | some e =>
    by_cases he : e ∈ D.selected
    · simpa [groupHead, hc', he] using hlt.trans (Finset.card_lt_card (TreeGraph.parOf_some hc').1)
    · simpa [groupHead, hc', he] using hlt

private noncomputable def SixGrouping.of (H : ↥(binaryHierarchies 6)) : SixGrouping H :=
  let h := Auxiliary216.exists_independent 6 (by decide) H
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

private noncomputable def SixGrouping.label {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    (i : Fin 6) : D.Kept :=
  ⟨⟨{i}, TreeGraph.sing_mem H i⟩, fun h => by
    have := D.internal _ h
    simp at this⟩

private noncomputable def SixGrouping.pair {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    (z : D.Kept → Site) (a : ↥D.heads) : Site × Site :=
  (z (D.endpoint a false), z (D.endpoint a true))

private noncomputable def SixGrouping.event {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    (r : Site) (z : D.Kept → Site) (a : ↥D.heads) : Set Config :=
  tripleConn ((D.parent a).elim r z) (D.pair z a).1 (D.pair z a).2

private theorem SixGrouping.event_upper {H : ↥(binaryHierarchies 6)} (D : SixGrouping H)
    (r : Site) (z : D.Kept → Site) (a : ↥D.heads) :
    IsUpperSet (D.event r z a) :=
  fun _ _ h hω => ⟨cluster_mono h _ hω.1, cluster_mono h _ hω.2⟩

private theorem SixGrouping.regroup {H : ↥(binaryHierarchies 6)}
    (D : SixGrouping H) (r : Site) (z : ↥H.1 → Site) {ω : Config}
    (F : ↥H.1 → Finset Bond) (hdis : ∀ a b, a ≠ b → Disjoint (F a) (F b))
    (hF : ∀ a, (∀ e ∈ F a, ω e = true) ∧ ∀ η, (∀ e ∈ F a, η e = true) →
      z a ∈ cluster η ((TreeGraph.parOf H.1 a).elim r z)) :
    ω ∈ DisjointFamily (D.event r (fun a => z a.1)) Finset.univ := by
  classical
  let family (a : D.heads) := (Finset.univ : Finset ↥H.1).filter (fun b => D.head b = a)
  let F' (a : D.heads) := (family a).biUnion F
  have hinc (a : D.heads) (b : ↥H.1) (hb : D.head b = a) : F b ⊆ F' a :=
    Finset.subset_biUnion_of_mem F (by simp [family, hb])
  refine ⟨F', ?_, fun A _ => ⟨?_, ?_⟩⟩
  · intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [F', family, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    obtain ⟨p, hp, hpe⟩ := he₁
    obtain ⟨q, hq, hqe⟩ := he₂
    exact Finset.disjoint_left.mp (hdis p q
      (fun he => hab (hp.symm.trans (he ▸ hq)))) hpe hqe
  · intro e he
    obtain ⟨b, _, hbe⟩ := Finset.mem_biUnion.mp he
    exact (hF b).1 e hbe
  · intro η hη
    have edge (b : ↥H.1) (hb : D.head b = A) : z b ∈
        cluster η ((TreeGraph.parOf H.1 b).elim r z) :=
      (hF b).2 η fun e he => hη e (hinc A b hb he)
    have hA := edge A.1 (D.head_fixed A)
    have htop : (D.parent A).elim r (fun a => z a.1) =
        (TreeGraph.parOf H.1 A.1).elim r z := by
      cases h : TreeGraph.parOf H.1 A.1 <;> simp [SixGrouping.parent, h]
    by_cases hsel : A.1 ∈ D.selected
    · have hL := (D.children_spec hsel).2 (D.children A.1).1 |>.mpr (Or.inl rfl)
      have hR := (D.children_spec hsel).2 (D.children A.1).2 |>.mpr (Or.inr rfl)
      have eL : D.head (D.children A.1).1 = A :=
        Subtype.ext ((groupHead_selected D.independent hsel).mpr (Or.inr hL))
      have eR : D.head (D.children A.1).2 = A :=
        Subtype.ext ((groupHead_selected D.independent hsel).mpr (Or.inr hR))
      have hl := edge (D.children A.1).1 eL
      have hr := edge (D.children A.1).2 eR
      rw [hL] at hl
      rw [hR] at hr
      simpa [SixGrouping.event, tripleConn, htop, SixGrouping.pair, SixGrouping.endpoint, hsel]
        using ⟨reach_iff.mp ((reach_iff.mpr hA).trans (reach_iff.mpr hl)),
          reach_iff.mp ((reach_iff.mpr hA).trans (reach_iff.mpr hr))⟩
    · simpa [SixGrouping.event, tripleConn, htop, SixGrouping.pair, SixGrouping.endpoint, hsel]
        using hA

private theorem volume_group_bound (L : ℕ) (β : ℝ≥0) :
    volumeMoment L β 6 ≤
      ∑' H : ↥(binaryHierarchies 6),
        let D := SixGrouping.of H
        ∑' z : D.Kept → Site, ∏ a, percolationMeasure L β (D.event 0 z a) := by
  classical
  let D (H : ↥(binaryHierarchies 6)) := SixGrouping.of H
  let E (H : ↥(binaryHierarchies 6)) (z : (D H).Kept → Site) :=
    fun a => (D H).event 0 z a
  let marks (H : ↥(binaryHierarchies 6)) (z : (D H).Kept → Site) := fun i => z ((D H).label i)
  let diagrams (H : ↥(binaryHierarchies 6)) (z : (D H).Kept → Site) :=
    ∏ a, percolationMeasure L β (E H z a)
  rw [TreeGraph.volumeMoment_eq_tsum]
  calc
    _ ≤ ∑' y : Fin 6 → Site, ∑' H : ↥(binaryHierarchies 6),
        ∑' z : {z // marks H z = y}, diagrams H z.1 := by
      apply tsum_le_tsum
      intro y
      have hsub : {ω | ∀ i, y i ∈ cluster ω (0 : Site)} ⊆
          ⋃ H : ↥(binaryHierarchies 6), ⋃ z : {z // marks H z = y},
            DisjointFamily (E H z.1) Finset.univ := by
        intro ω hw
        obtain ⟨H, hH, z, t, F, hz, ht, hpar, hF, hdis⟩ := tree_witnesses (by decide : 1 ≤ 6) hw
        have htop (a : ↥H) : t a.1 = (TreeGraph.parOf H a).elim 0 (fun b : ↥H => z b.1) := by
          cases hp : TreeGraph.parOf H a with
          | none =>
            have ha : a.1 = Finset.univ := by
              by_contra hne
              exact TreeGraph.parOf_none hp ⟨Finset.univ, TreeGraph.univ_mem ⟨H, hH⟩⟩
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
            simpa [ha] using ht
          | some b =>
            obtain ⟨hab, hmin⟩ := TreeGraph.parOf_some hp
            refine hpar a.1 a.2 b.1 b.2 hab fun c hc ⟨hac, hcb⟩ => ?_
            exact (Nat.not_lt_of_ge (hmin ⟨c, hc⟩ hac)) (Finset.card_lt_card hcb)
        simp only [Set.mem_iUnion]
        refine ⟨⟨H, hH⟩, ⟨fun a => z a.1.1, funext hz⟩,
          (D ⟨H, hH⟩).regroup 0 (fun a => z a.1) (fun a => F a.1)
            (fun a b h => hdis a.1 a.2 b.1 b.2 fun h' => h (Subtype.ext h')) ?_⟩
        intro a
        rw [← htop a]
        exact hF a.1 a.2
      exact (measure_mono hsub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun H =>
        (measure_iUnion_le _).trans (tsum_le_tsum fun z =>
          percolationMeasure_disjointFamily_le L β
            (fun a => (D H).event_upper 0 z.1 a) Finset.univ)))
    _ = _ := by
      rw [tsum_comm]
      exact tsum_congr fun H => tsum_fiberwise (diagrams H) (marks H)

private theorem grouped_kernel_row (L : ℕ) (β : ℝ≥0) (x : Site) (sel : Prop)
    [Decidable sel] :
    (∑' p : Site × Site, if sel then percolationMeasure L β (tripleConn x p.1 p.2)
      else if p.1 = p.2 then percolationMeasure L β {ω | p.1 ∈ cluster ω x} else 0) =
      if sel then volumeMoment L β 2 else susceptibility L β := by
  classical
  by_cases h : sel
  · simpa only [h, ↓reduceIte] using tripleConn_row L β x
  · simp only [h, ↓reduceIte, tsum_prod']
    have hsum (y : Site) : (∑' z : Site, if y = z then
        percolationMeasure L β {ω | y ∈ cluster ω x} else 0) =
        percolationMeasure L β {ω | y ∈ cluster ω x} := by
      rw [tsum_eq_single y (fun _ hz => by simp [Ne.symm hz])]
      simp
    simp_rw [hsum]
    exact TreeGraph.tsum_percolationMeasure_connect L β x

private theorem grouped_sum_le (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {H : ↥(binaryHierarchies 6)} (D : SixGrouping H) :
    (∑' z : D.Kept → Site, ∏ a, percolationMeasure L β (D.event 0 z a)) ≤
      5 ^ 5 * (volumeMoment L β 2) ^ 3 * susceptibility L β ^ 2 := by
  classical
  let Q := ↥D.heads
  let V := Q × (Site × Site)
  let norm (a : Q) := if a.1 ∈ D.selected then volumeMoment L β 2 else susceptibility L β
  have hcard : Fintype.card Q = 5 := (Fintype.card_coe _).trans D.heads_spec.2
  have hχ := one_le_susceptibility L β
  have hζ := one_le_zetaReal (show ENNReal.ofReal (β : ℝ) < criticalIntensity L by simpa using hβ)
  have hm₂ : (volumeMoment L β 2) ≠ 0 := by
    intro h
    have hh := volumeSecondMoment_toReal_eq hβ
    rw [← volumeMoment_two, h, ENNReal.toReal_zero] at hh
    exact (mul_pos (chiReal_pos (by simpa using hβ)) (zero_lt_one.trans_le hζ)).ne' hh.symm
  have hnorm₀ (a : Q) : norm a ≠ 0 := by
    dsimp only [norm]
    split_ifs
    · exact hm₂
    · exact (zero_lt_one.trans_le hχ).ne'
  have hnormT (a : Q) : norm a ≠ ⊤ := by
    dsimp only [norm]
    split_ifs
    · exact (volumeMoment_lt_top hβ _).ne
    · exact (susceptibility_lt_top hβ).ne
  let select (a : D.Kept) := (D.place a).choose
  let loc (v : Site × Site) (a : D.Kept) := if select a then v.2 else v.1
  let start (a : Q) (v : Site × Site) := (D.parent a).elim 0 (loc v)
  let par (a : Q) := (D.parent a).map fun b => D.head b.1
  let enc (z : D.Kept → Site) (a : Q) : V := ⟨a, D.pair z a⟩
  have hloc (z : D.Kept → Site) (a : D.Kept) : loc (D.pair z (D.head a.1)) a = z a := by
    have h := congrArg z ((D.place a).choose_spec)
    change z (D.endpoint (D.head a.1) (select a)) = z a at h
    cases hsel : select a <;> simpa [loc, SixGrouping.pair, hsel] using h
  have henc : Function.Injective enc := fun z w h => funext fun a => by
    rw [← hloc z a, ← hloc w a]
    exact congrArg (fun u : Q → V => loc (u (D.head a.1)).2 a) h
  let ker (s t : V) :=
    (if t.1.1 ∈ D.selected then
      percolationMeasure L β (tripleConn (start t.1 s.2) t.2.1 t.2.2)
    else if t.2.1 = t.2.2 then
      percolationMeasure L β {ω | t.2.1 ∈ cluster ω (start t.1 s.2)} else 0) / norm t.1
  have hker (s : V) : ∑' t, ker s t = 5 := by
    rw [tsum_prod', tsum_fintype]
    calc
      _ = ∑ _ : Q, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun a _ => by
        simp only [ker, div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right,
          grouped_kernel_row L β _ (a.1 ∈ D.selected), ← div_eq_mul_inv]
        exact ENNReal.div_self (hnorm₀ a) (hnormT a)
      _ = 5 := by simp [hcard]
  let : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  let root : V := ⟨Classical.arbitrary Q, (0, 0)⟩
  have hparent (a b : Q) (h : par a = some b) : a.1.1.card < b.1.1.card := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact D.parent_rank hc
  have htree := TreeGraph.tsum_pi_tree_prod ker 5 hker root 5 hcard
    (fun a : Q => a.1.1.card) par hparent
  have hfac (z : D.Kept → Site) (a : Q) :
      percolationMeasure L β (D.event 0 z a) =
        ker ((par a).elim root (enc z)) (enc z a) * norm a := by
    have hx : start a (((par a).elim root (enc z)).2) = (D.parent a).elim 0 z := by
      cases ha : D.parent a with
      | none => simp [start, ha]
      | some b => simp [start, par, ha, enc, hloc]
    rw [show ker ((par a).elim root (enc z)) (enc z a) =
      (if a.1 ∈ D.selected then percolationMeasure L β (D.event 0 z a)
      else if (D.pair z a).1 = (D.pair z a).2 then
        percolationMeasure L β {ω | (D.pair z a).1 ∈ cluster ω ((D.parent a).elim 0 z)}
      else 0) / norm a by simp only [ker, enc, hx, SixGrouping.event]]
    rw [ENNReal.div_mul_cancel (hnorm₀ a) (hnormT a)]
    by_cases ha : a.1 ∈ D.selected
    · simp [ha]
    · simp [ha, SixGrouping.event, SixGrouping.pair, SixGrouping.endpoint, tripleConn]
  have hnormprod : (∏ a : Q, norm a) =
      (volumeMoment L β 2) ^ 3 * susceptibility L β ^ 2 := by
    have hs : (Finset.univ.filter fun a : Q => a.1 ∈ D.selected).card = 3 := by
      rw [← D.card_selected]
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
      · intro a _ b _ h
        exact Subtype.ext h
      · intro b hb
        exact ⟨⟨b, D.heads_spec.1 hb⟩, by simp [hb], rfl⟩
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q))
      (fun a => a.1 ∈ D.selected)
    rw [hs, Finset.card_univ, hcard] at hc
    simp only [norm, Finset.prod_ite, Finset.prod_const, hs,
      show (Finset.univ.filter fun a : Q => a.1 ∉ D.selected).card = 2 by omega]
  simp_rw [hfac, Finset.prod_mul_distrib, ENNReal.tsum_mul_right]
  rw [← htree, mul_assoc, ← hnormprod]
  exact mul_le_mul_left (tsum_comp_le_tsum_of_injective henc
    (fun z : Q → V => ∏ i, ker ((par i).elim root z) (z i))) _

private theorem volumeMoment_six_grouped (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeMoment L β 6 ≤
      ((Nat.doubleFactorial 9 : ℕ) : ℝ≥0∞) * (5 ^ 5 * (volumeMoment L β 2) ^ 3 *
        susceptibility L β ^ 2) := by
  classical
  refine (volume_group_bound L β).trans ((tsum_le_tsum fun H =>
    grouped_sum_le L β hβ (SixGrouping.of H)).trans (le_of_eq ?_))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_binaryHierarchies (by decide : 1 ≤ 6), nsmul_eq_mul]

theorem sixth_volume_factor {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) :
    ENNReal.ofReal (flowG L β ^ 4 * flowB L β ^ 4) * normVolumeFactor L β 6 ≤
      1 + ((Nat.doubleFactorial 9 : ℕ) : ℝ≥0∞) * 5 ^ 5 := by
  let χ := chiReal L β
  let q := susceptibility L β
  let ζ := zetaReal L β
  let z := ENNReal.ofReal ζ
  let V := flowV L β
  let C : ℝ≥0∞ := ((Nat.doubleFactorial 9 : ℕ) : ℝ≥0∞) * 5 ^ 5
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal
    (show ENNReal.ofReal (β : ℝ) < criticalIntensity L by simpa using hβ))
  have hV : 0 ≤ V := div_nonneg hζ.le (sq_nonneg _)
  have hz₀ : z ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  have hzT : z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hqT : q ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hq : ENNReal.ofReal χ = q := by dsimp [χ, q]; rw [chiReal_coe, ENNReal.ofReal_toReal hqT]
  have hreal : flowG L β ^ 4 * flowB L β ^ 4 = V ^ 2 := by
    rw [flowB, div_pow]
    change flowG L β ^ 4 * (Real.sqrt V ^ 4 / flowG L β ^ 4) = V ^ 2
    rw [mul_div_left_comm, div_self (pow_ne_zero _ hG.ne'), mul_one,
      show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hV]
  have hVle : V ≤ 1 := by
    have h := volumeMoment_le_tree L β (k := 2) (by decide)
    change volumeMoment L β 2 ≤ (1 : ℕ) * q ^ 3 at h
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hqT)) h
    rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, Nat.cast_one, one_mul, ← chiReal_coe] at hh
    apply (div_le_one (sq_pos_of_pos hχ)).mpr
    have hχζ : χ * ζ ≤ χ * χ ^ 2 := by
      convert hh using 1
      ring
    exact le_of_mul_le_mul_left hχζ hχ

  have hvol : normVolumeFactor L β 6 = 1 + volumeMoment L β 6 / (q * z ^ 5) := by
    have heq (ω : Config) :
        ((cluster ω 0).encard : ℝ≥0∞) *
          (((cluster ω 0).encard : ℝ≥0∞) / z) ^ (6 - 1 : ℕ) =
        ((cluster ω 0).encard : ℝ≥0∞) ^ 6 * (z ^ 5)⁻¹ := by
      rw [show (6 - 1 : ℕ) = 5 by decide, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
      ring
    change 1 + (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        (((cluster ω 0).encard : ℝ≥0∞) / z) ^ (6 - 1 : ℕ) ∂percolationMeasure L β) / q = _
    simp_rw [heq, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hz₀))]
    change 1 + volumeMoment L β 6 * (z ^ 5)⁻¹ / q = _
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hq₀) (Or.inl hqT)]
    ring
  have hVeq : ENNReal.ofReal V = z / q ^ 2 := by
    dsimp [V, flowV, z]
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hχ), ENNReal.ofReal_pow hχ.le, hq]
  have hmoment := volumeMoment_six_grouped L β hβ
  rw [volumeMoment_two_eq_mul hβ] at hmoment
  have hz : z = volumeSecondMoment L β / q := by
    change ENNReal.ofReal ((volumeSecondMoment L (β : ℝ).toNNReal).toReal / χ) = _
    rw [ENNReal.ofReal_div_of_pos hχ, hq, Real.toNNReal_coe, ENNReal.ofReal_toReal]
    exact (volumeMoment_lt_top hβ 2).ne
  have hm : volumeMoment L β 6 ≤ C * q ^ 5 * z ^ 3 := by
    rw [← hz] at hmoment
    exact hmoment.trans_eq (by dsimp [C, q]; ring)
  have hterm : (z / q ^ 2) ^ 2 * ((C * q ^ 5 * z ^ 3) / (q * z ^ 5)) = C := by
    rw [show (z / q ^ 2) ^ 2 = z ^ 2 / q ^ 4 by
        simp only [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul],
      ← ENNReal.mul_div_mul_comm (Or.inl (pow_ne_zero _ hq₀)) (Or.inl (ENNReal.pow_ne_top hqT))]
    have heq : z ^ 2 * (C * q ^ 5 * z ^ 3) = C * (q ^ 4 * (q * z ^ 5)) := by ring
    rw [heq, ENNReal.mul_div_cancel_right
      (mul_ne_zero (pow_ne_zero _ hq₀) (mul_ne_zero hq₀ (pow_ne_zero _ hz₀)))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hqT) (ENNReal.mul_ne_top hqT (ENNReal.pow_ne_top hzT)))]
  rw [hreal, ENNReal.ofReal_pow hV, hVeq, hvol, mul_add, mul_one]
  apply add_le_add
  · rw [← hVeq]
    exact pow_le_one₀ bot_le (ENNReal.ofReal_le_one.mpr hVle)
  · exact (mul_le_mul_right (ENNReal.div_le_div_right hm _) _).trans_eq hterm

end Auxiliary89

end Z6

end
