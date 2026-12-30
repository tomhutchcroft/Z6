module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds

/-! # Attachment deletion covariance identity -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Z6.Auxiliary270

private theorem exists_min_weight (L : ℕ) (A : Finset Site) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 0 < attachWeight L A x → c ≤ attachWeight L A x := by
  set c : ℝ := (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ)⁻¹ with hc
  have hval : ∀ z, interaction L z = 0 ∨ interaction L z = c := by
    intro z
    unfold interaction
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  by_cases hcpos : 0 < c
  · refine ⟨c, hcpos, fun x hx => ?_⟩
    obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, 0 < interaction L (x - a) := by
      by_contra h
      push Not at h
      exact absurd (Finset.sum_nonpos h) (not_le.mpr hx)
    rcases hval (x - a) with h | h
    · rw [h] at ha
      exact absurd ha (lt_irrefl _)
    · calc c = interaction L (x - a) := h.symm
        _ ≤ _ := Finset.single_le_sum (f := fun a => interaction L (x - a))
          (fun a _ => Bridge.interaction_nonneg L _) haA
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    exfalso
    have h0 : attachWeight L A x = 0 := Finset.sum_eq_zero fun a _ => by
      rcases hval (x - a) with h | h
      · exact h
      · have := Bridge.interaction_nonneg L (x - a)
        rw [h] at this ⊢
        exact le_antisymm (not_lt.mp hcpos) this
    exact absurd hx (by rw [h0]; exact lt_irrefl _)

private theorem one_le_card_pow {C : Set Site} {u : Site} (hu : u ∈ C) (m : ℕ) :
    (1 : ℝ≥0∞) ≤ (C.encard : ℝ≥0∞) ^ m := by
  have h1 : (1 : ℝ≥0∞) ≤ (C.encard : ℝ≥0∞) := by
    have : (1 : ℕ∞) ≤ C.encard := Set.one_le_encard_iff_nonempty.mpr ⟨u, hu⟩
    exact_mod_cast ENat.toENNReal_le.2 this
  exact one_le_pow₀ h1

private theorem prb_zero (L : ℕ) (β : ℝ≥0) (A : Finset Site) (u : Site) (C : ExteriorSet A)
    (hu : u ∉ C.val) : prb L β A u C = 0 := by
  have : clusterEvent A u C.val = ∅ := by
    ext ω
    simp only [clusterEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact hu (by
      have := mem_cluster_self (closeAt A ω) u
      rw [h] at this
      exact this)
  simp [prb, this]

private theorem Rr_lt_top (L : ℕ) (β : ℝ≥0) (A : Finset Site) (m : ℕ) (f : Set Site → ℝ≥0∞)
    (hD : (∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
        (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y)) ≠ ⊤)
    (u v : Site) (hu : u ∉ A) (hju : 0 < attachWeight L A u) (hjv : 0 < attachWeight L A v) :
    Rr L β A m f u v < ⊤ := by
  have hle : ENNReal.ofReal (attachWeight L A u) *
      (ENNReal.ofReal (attachWeight L A v) * Rr L β A m f u v) ≤
      ∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
        (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y) :=
    calc _ ≤ ∑' y : Site, ENNReal.ofReal (attachWeight L A u) *
          (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f u y) := le_tsum _ v
      _ ≤ _ := le_tsum (fun x : {x : Site // x ∉ A} => ∑' y : Site,
        ENNReal.ofReal (attachWeight L A x) *
        (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y)) ⟨u, hu⟩
  rw [lt_top_iff_ne_top]
  intro h
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hjv).ne', ENNReal.mul_top
    (ENNReal.ofReal_pos.2 hju).ne'] at hle
  exact hD (top_le_iff.mp hle)

private theorem Fm_le_Rr (L : ℕ) (β : ℝ≥0) (A : Finset Site) (m : ℕ) (f : Set Site → ℝ≥0∞)
    (u : Site) : Fm L β A f u ≤ Rr L β A m f u u := by
  refine tsum_le_tsum fun C => ?_
  by_cases hu : u ∈ C.val
  · refine mul_le_mul_right ?_ _
    have := one_le_card_pow (C := ((C.val : Finset Site) : Set Site)) (u := u) hu m
    have hr : restoredVolume m C.val u = (((C.val : Finset Site) : Set Site).encard : ℝ≥0∞) ^ m := by
      simp [restoredVolume, hu]
    rw [hr]
    calc _ = f ((C.val : Finset Site) : Set Site) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right this _
  · rw [prb_zero L β A u C hu]
    simp

private theorem Phi_ne_top (L : ℕ) (β : ℝ≥0) (A : Finset Site) (m : ℕ) (f : Set Site → ℝ≥0∞)
    (hD : (∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
        (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y)) ≠ ⊤) :
    (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) * Fm L β A f x) ≠ ⊤ := by
  obtain ⟨c, hc, hmin⟩ := exists_min_weight L A
  have hterm : ∀ x : {x : Site // x ∉ A}, ENNReal.ofReal c *
      (ENNReal.ofReal (attachWeight L A x) * Fm L β A f x) ≤
      ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
        (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y) := by
    intro x
    by_cases hx : 0 < attachWeight L A x
    · calc _ ≤ ENNReal.ofReal (attachWeight L A x) *
            (ENNReal.ofReal (attachWeight L A x) * Fm L β A f x) := by
            gcongr
            exact hmin x hx
        _ ≤ ENNReal.ofReal (attachWeight L A x) *
            (ENNReal.ofReal (attachWeight L A x) * Rr L β A m f x x) := by
            gcongr
            exact Fm_le_Rr L β A m f x
        _ ≤ _ := le_tsum (fun y : Site => ENNReal.ofReal (attachWeight L A x) *
            (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y)) (x : Site)
    · have h0 : attachWeight L A x = 0 :=
        le_antisymm (not_lt.mp hx) (attachWeight_nonneg L A x)
      simp [h0]
  intro hΦ
  have hle : ENNReal.ofReal c * (∑' x : {x : Site // x ∉ A},
      ENNReal.ofReal (attachWeight L A x) * Fm L β A f x) ≤
      ∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
        (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hterm
  rw [hΦ, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hle
  exact hD (top_le_iff.mp hle)

private theorem attach_sum_ne_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (m : ℕ) (hm : m ≠ 0) :
    (∑' y : Site, ENNReal.ofReal (attachWeight L A y) * offMoment L β A m y) ≠ ⊤ := by
  have h : (∑' y : Site, ENNReal.ofReal (attachWeight L A y) * offMoment L β A m y) =
      attachMoment L β A m := by
    unfold attachMoment
    refine (tsum_subtype_eq_of_support_subset (s := {y : Site | y ∉ A}) ?_).symm
    intro y hy
    by_contra hyA
    have hyA' : y ∈ A := not_not.mp hyA
    exact hy (by simp [offMoment_of_mem L β hyA' hm])
  rw [h]
  exact ((Auxiliary49.attachMoment_le hL β A m).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (volumeMoment_lt_top hβ m))).ne

private theorem Dd_le (L : ℕ) (β : ℝ≥0) (A : Finset Site) (m : ℕ) (f : Set Site → ℝ≥0∞)
    (u y : Site)
    (hmono : ∀ C : ExteriorSet A, offMoment L β (A ∪ C.val) m y ≤ offMoment L β A m y) :
    Dd L β A m f u y ≤ Fm L β A f u * offMoment L β A m y :=
  (Dd_add_Ss L β A m f u y hmono) ▸ le_self_add

private theorem Ss_le (L : ℕ) (β : ℝ≥0) (A : Finset Site) (m : ℕ) (f : Set Site → ℝ≥0∞)
    (u y : Site)
    (hmono : ∀ C : ExteriorSet A, offMoment L β (A ∪ C.val) m y ≤ offMoment L β A m y) :
    Ss L β A m f u y ≤ Fm L β A f u * offMoment L β A m y :=
  (Dd_add_Ss L β A m f u y hmono) ▸ le_add_self

private theorem lhs_sum_ne_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (m : ℕ) (hm : m ≠ 0)
    (f : Set Site → ℝ≥0∞)
    (hmono : ∀ (C : ExteriorSet A) (y : Site),
      offMoment L β (A ∪ C.val) m y ≤ offMoment L β A m y)
    (hΦ : (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
      Fm L β A f x) ≠ ⊤) :
    (∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
        (ENNReal.ofReal (attachWeight L A y) * Dd L β A m f x y)) ≠ ⊤ := by
  have hle : (∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
        (ENNReal.ofReal (attachWeight L A y) * Dd L β A m f x y)) ≤
      (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) * Fm L β A f x) *
        ∑' y : Site, ENNReal.ofReal (attachWeight L A y) * offMoment L β A m y := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    calc _ ≤ ENNReal.ofReal (attachWeight L A x) *
          (ENNReal.ofReal (attachWeight L A y) * (Fm L β A f x * offMoment L β A m y)) := by
          gcongr
          exact Dd_le L β A m f x y (fun C => hmono C y)
      _ = _ := by ring
  exact (hle.trans_lt (ENNReal.mul_lt_top hΦ.lt_top
    (attach_sum_ne_top hL hβ A m hm).lt_top)).ne

private theorem aemeasurable_f_cluster {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (f : Set Site → ℝ≥0∞)
    (u : Site) (hu : u ∉ A) :
    AEMeasurable (fun ω => f (cluster (closeAt A ω) u)) (percolationMeasure L β) := by
  have hm := measurable_finLift_exterior A u (fun B : Finset Site => f (B : Set Site))
  refine hm.aemeasurable.congr ?_
  filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
  have hf : (cluster (closeAt A ω) u).Finite := hω ⟨_, ⟨u, hu, rfl⟩⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset Site, (B : Set Site) = cluster (closeAt A ω) u :=
    ⟨hf.toFinset, hf.coe_toFinset⟩
  rw [← hB, finLift_coe]

private theorem integral_toReal_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : Ω → ℝ≥0∞) (hg : AEMeasurable g μ) (h : ∫⁻ ω, g ω ∂μ ≠ ⊤) :
    (∫ ω, (g ω).toReal ∂μ) = (∫⁻ ω, g ω ∂μ).toReal ∧ Integrable (fun ω => (g ω).toReal) μ :=
  ⟨integral_toReal hg (ae_lt_top' hg h), integrable_toReal_of_lintegral_ne_top hg h⟩

private theorem covOff_facts {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (m : ℕ) (hm : m ≠ 0) (f : Set Site → ℝ≥0∞) (hci : CondInd L β)
    (u v : Site) (hu : u ∉ A) (hv : v ∉ A)
    (hmono : ∀ C : ExteriorSet A, offMoment L β (A ∪ C.val) m v ≤ offMoment L β A m v)
    (hF : Fm L β A f u ≠ ⊤) (hR : Rr L β A m f u v ≠ ⊤) :
    (Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m)
        (percolationMeasure L β) ∧
      Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal *
        (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m) (percolationMeasure L β)) ∧
    covOff L β A f m u v = (Rr L β A m f u v).toReal - (Dd L β A m f u v).toReal := by
  have hcl : ∀ ω, cluster (closeAt A ω) v = clusterOff A ω v :=
    fun ω => (clusterOff_of_notMem hv ω).symm
  have hM : offMoment L β A m v ≠ ⊤ := (Auxiliary47.offMoment_lt_top hβ A m v).ne
  have hSle := Ss_le L β A m f u v hmono
  have hDle := Dd_le L β A m f u v hmono
  have hFM : Fm L β A f u * offMoment L β A m v ≠ ⊤ := ENNReal.mul_ne_top hF hM
  have hS : Ss L β A m f u v ≠ ⊤ := ne_top_of_le_ne_top hFM hSle
  have hDne : Dd L β A m f u v ≠ ⊤ := ne_top_of_le_ne_top hFM hDle
  have hgm : Measurable fun ω : Config => ((clusterOff A ω v).encard : ℝ≥0∞) ^ m :=
    (measurable_off_site A v).pow_const m
  have hgF := aemeasurable_f_cluster (L := L) (β := β) hβ A f u hu
  have E1 : ∫⁻ ω, f (cluster (closeAt A ω) u) ∂percolationMeasure L β = Fm L β A f u :=
    lintegral_f_cluster hβ A ⟨u, hu⟩ f
  have E2 : ∫⁻ ω, ((clusterOff A ω v).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β =
      offMoment L β A m v := rfl
  have E3 : ∫⁻ ω, f (cluster (closeAt A ω) u) * ((clusterOff A ω v).encard : ℝ≥0∞) ^ m
      ∂percolationMeasure L β = Rr L β A m f u v + Ss L β A m f u v :=
    lintegral_f_mul_off hβ A ⟨u, hu⟩ f m hm v hci
  obtain ⟨i1, j1⟩ := integral_toReal_pair (μ := percolationMeasure L β)
    (fun ω => f (cluster (closeAt A ω) u)) hgF (by rw [E1]; exact hF)
  obtain ⟨i2, j2⟩ := integral_toReal_pair (μ := percolationMeasure L β)
    (fun ω => ((clusterOff A ω v).encard : ℝ≥0∞) ^ m) hgm.aemeasurable
    (by rw [E2]; exact hM)
  obtain ⟨i3, j3⟩ := integral_toReal_pair (μ := percolationMeasure L β)
    (fun ω => f (cluster (closeAt A ω) u) * ((clusterOff A ω v).encard : ℝ≥0∞) ^ m)
    (hgF.mul hgm.aemeasurable) (by rw [E3]; exact ENNReal.add_ne_top.2 ⟨hR, hS⟩)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at i3 j3
  simp only [ENNReal.toReal_pow] at i2 j2
  simp only [hcl]
  refine ⟨⟨j1, j2, j3⟩, ?_⟩
  unfold covOff
  simp only [hcl]
  rw [i1, i2, i3, E1, E2, E3, ENNReal.toReal_add hR hS]
  have h := congrArg ENNReal.toReal (Dd_add_Ss L β A m f u v hmono)
  rw [ENNReal.toReal_add hDne hS, ENNReal.toReal_mul] at h
  linarith

private theorem tsum_roots_prod (L : ℕ) (A : Finset Site) (T : Site → Site → ℝ≥0∞)
    (hx : ∀ x y, ¬ 0 < attachWeight L A x → T x y = 0)
    (hy : ∀ x y, (y ∈ A ∨ ¬ 0 < attachWeight L A y) → T x y = 0) :
    (∑' x : {x : Site // x ∉ A}, ∑' y : Site, T x y) =
      ∑' p : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} ×
        {x : Site // x ∉ A ∧ 0 < attachWeight L A x}, T p.1 p.2 := by
  classical
  let G : Site → ℝ≥0∞ := fun x => ∑' y : Site, T x y
  have hG : ∀ x, ¬ 0 < attachWeight L A x → G x = 0 := fun x h => by
    simp [G, hx x _ h]
  have e1 := tsum_subtype ({x : Site | x ∉ A}) G
  have e2 := tsum_subtype ({x : Site | x ∉ A ∧ 0 < attachWeight L A x}) G
  have e3 : (∑' x : {x : Site // x ∉ A}, G x) =
      ∑' x : {x : Site // x ∉ A ∧ 0 < attachWeight L A x}, G x := by
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine tsum_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h0 : 0 < attachWeight L A x
    · by_cases hxA : x ∈ A <;> simp [h0, hxA]
    · simp [hG x h0]
  have e4 : ∀ x : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
      (∑' y : Site, T x y) = ∑' y : {x : Site // x ∉ A ∧ 0 < attachWeight L A x}, T x y := by
    intro x
    refine (tsum_subtype_eq_of_support_subset
      (s := {y : Site | y ∉ A ∧ 0 < attachWeight L A y}) ?_).symm
    intro y hy'
    by_contra hc
    apply hy'
    apply hy
    by_cases hyA : y ∈ A
    · exact Or.inl hyA
    · exact Or.inr fun h => hc ⟨hyA, h⟩
  change (∑' x : {x : Site // x ∉ A}, G x) = _
  rw [e3, tsum_prod (f := fun a b : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} => T a b)]
  exact tsum_congr fun x => e4 x

private theorem toReal_weight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (X : ℝ≥0∞) :
    (ENNReal.ofReal a * (ENNReal.ofReal b * X)).toReal = a * (b * X.toReal) := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private theorem core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (m : ℕ) (hm : 1 ≤ m) (f : Set Site → ℝ≥0∞) (hci : CondInd L β)
    (hmono : ∀ (C : ExteriorSet A) (y : Site),
      offMoment L β (A ∪ C.val) m y ≤ offMoment L β A m y)
    (lhs diag : ℝ≥0∞)
    (hl : lhs = ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * f C *
      finLift (fun C : Finset Site => ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)) C ∂percolationMeasure L β)
    (hd : diag = ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 * f C *
      ((C : Set Site).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β)
    (hdiag : diag < ⊤) :
    (∀ u v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
      Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m)
        (percolationMeasure L β) ∧
      Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal *
        (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m) (percolationMeasure L β)) ∧
    (∀ u : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
      Summable (fun v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} =>
        attachWeight L A u * attachWeight L A v * covOff L β A f m u v)) ∧
    Summable (fun u : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} =>
      ∑' v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
        attachWeight L A u * attachWeight L A v * covOff L β A f m u v) ∧
    lhs < ⊤ ∧ lhs.toReal = diag.toReal - ∑' u : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
      ∑' v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
        attachWeight L A u * attachWeight L A v * covOff L β A f m u v := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hdE := hd.trans (diag_eq hβ A m f)
  have hlE := hl.trans (lhs_eq hβ A m f)
  have hD : (∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal (attachWeight L A x) *
      (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y)) ≠ ⊤ := hdE ▸ hdiag.ne
  have hΦ := Phi_ne_top L β A m f hD
  have hLsum := lhs_sum_ne_top hL hβ A m hm0 f hmono hΦ
  let T1 : Site → Site → ℝ≥0∞ := fun x y => ENNReal.ofReal (attachWeight L A x) *
    (ENNReal.ofReal (attachWeight L A y) * Rr L β A m f x y)
  let T2 : Site → Site → ℝ≥0∞ := fun x y => ENNReal.ofReal (attachWeight L A x) *
    (ENNReal.ofReal (attachWeight L A y) * Dd L β A m f x y)
  have hzero : ∀ x, ¬ 0 < attachWeight L A x → ENNReal.ofReal (attachWeight L A x) = 0 :=
    fun x h => ENNReal.ofReal_eq_zero.2 (not_lt.mp h)
  have hRA : ∀ x y, y ∈ A → Rr L β A m f x y = 0 := by
    intro x y hy
    unfold Rr
    refine tsum_eq_zero_iff.2 fun C => ?_
    have hyC : y ∉ C.val := Finset.disjoint_left.mp C.property hy
    simp [restoredVolume, hyC]
  have hDA : ∀ x y, y ∈ A → Dd L β A m f x y = 0 := by
    intro x y hy
    simp [Dd, offMoment_of_mem L β hy hm0]
  have hs1 := tsum_roots_prod L A T1 (fun x y h => by simp [T1, hzero x h])
    (fun x y h => by
      rcases h with h | h
      · simp [T1, hRA x y h]
      · simp [T1, hzero y h])
  have hs2 := tsum_roots_prod L A T2 (fun x y h => by simp [T2, hzero x h])
    (fun x y h => by
      rcases h with h | h
      · simp [T2, hDA x y h]
      · simp [T2, hzero y h])
  have hdR := hdE.trans hs1
  have hlR := hlE.trans hs2
  have hFfin : ∀ u : {x : Site // x ∉ A ∧ 0 < attachWeight L A x}, Fm L β A f u ≠ ⊤ := fun u =>
    ((Fm_le_Rr L β A m f u).trans_lt
      (Rr_lt_top L β A m f hD u u u.2.1 u.2.2 u.2.2)).ne
  have hRfin : ∀ u v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
      Rr L β A m f u v ≠ ⊤ := fun u v =>
    (Rr_lt_top L β A m f hD u v u.2.1 u.2.2 v.2.2).ne
  have hDfin : ∀ u v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
      Dd L β A m f u v ≠ ⊤ := fun u v =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (hFfin u)
      (Auxiliary47.offMoment_lt_top hβ A m v).ne) (Dd_le L β A m f u v (fun C => hmono C v))
  have hfacts := fun u v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} =>
    covOff_facts hβ A m hm0 f hci u v u.2.1 v.2.1 (fun C => hmono C v) (hFfin u) (hRfin u v)
  let t1 : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} ×
      {x : Site // x ∉ A ∧ 0 < attachWeight L A x} → ℝ := fun p => (T1 p.1 p.2).toReal
  let t2 : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} ×
      {x : Site // x ∉ A ∧ 0 < attachWeight L A x} → ℝ := fun p => (T2 p.1 p.2).toReal
  have hT1fin : ∀ p : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} ×
      {x : Site // x ∉ A ∧ 0 < attachWeight L A x}, T1 p.1 p.2 ≠ ⊤ := fun p =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hRfin p.1 p.2))
  have hT2fin : ∀ p : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} ×
      {x : Site // x ∉ A ∧ 0 < attachWeight L A x}, T2 p.1 p.2 ≠ ⊤ := fun p =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDfin p.1 p.2))
  have hdne : diag ≠ ⊤ := hdiag.ne
  have hlne : lhs ≠ ⊤ := hlE ▸ hLsum
  have hsum1 : Summable t1 := by
    have := ENNReal.summable_toReal (f := fun p : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} ×
      {x : Site // x ∉ A ∧ 0 < attachWeight L A x} => T1 p.1 p.2) (hdR ▸ hdne)
    exact this
  have hsum2 : Summable t2 := by
    have := ENNReal.summable_toReal (f := fun p : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} ×
      {x : Site // x ∉ A ∧ 0 < attachWeight L A x} => T2 p.1 p.2) (hlR ▸ hlne)
    exact this
  have hcov : ∀ u v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
      attachWeight L A u * attachWeight L A v * covOff L β A f m u v =
        t1 (u, v) - t2 (u, v) := by
    intro u v
    rw [(hfacts u v).2]
    simp only [t1, t2, T1, T2, toReal_weight _ _ (attachWeight_nonneg L A u)
      (attachWeight_nonneg L A v)]
    ring
  have hsumc : Summable fun p : {x : Site // x ∉ A ∧ 0 < attachWeight L A x} ×
      {x : Site // x ∉ A ∧ 0 < attachWeight L A x} =>
      attachWeight L A p.1 * attachWeight L A p.2 * covOff L β A f m p.1 p.2 := by
    refine (hsum1.sub hsum2).congr fun p => ?_
    exact (hcov p.1 p.2).symm
  refine ⟨fun u v => (hfacts u v).1, fun u => hsumc.prod_factor u, hsumc.prod,
    hlE ▸ hLsum |>.lt_top, ?_⟩
  have e1 : diag.toReal = ∑' p, t1 p := by
    rw [hdR]
    exact ENNReal.tsum_toReal_eq hT1fin
  have e2 : lhs.toReal = ∑' p, t2 p := by
    rw [hlR]
    exact ENNReal.tsum_toReal_eq hT2fin
  have e3 : (∑' u : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
      ∑' v : {x : Site // x ∉ A ∧ 0 < attachWeight L A x},
        attachWeight L A u * attachWeight L A v * covOff L β A f m u v) =
      ∑' p, t1 p - ∑' p, t2 p := by
    rw [← hsumc.tsum_prod, ← hsum1.tsum_sub hsum2]
    exact tsum_congr fun p => hcov p.1 p.2
  rw [e1, e2, e3]
  ring

set_option linter.unusedVariables false in
/-- The nonnegative shape test is on the finite-diagonal-integral carrier, where the covariance and
subtraction are defined. Both exterior roots are outside A. -/
theorem attachment_deletion_covariance_identity_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m) (f : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    let Site := Fin 6 → ℤ
    let j := attachWeight L A
    let ell (C : Finset Site) :=
      ∑' x : Site, ENNReal.ofReal (j x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let lhs := ∫⁻ ω, ∑' C : clustersOff A ω,
      mergeRate L A C * f C * finLift ell C ∂percolationMeasure L β
    let diag := ∫⁻ ω, ∑' C : clustersOff A ω,
      mergeRate L A C ^ 2 * f C * ((C : Set Site).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β
    let roots := {x : Site // x ∉ A ∧ 0 < j x}
    let cov (u v : roots) := j u * j v * covOff L β A f m u v
    diag < ⊤ →
      (∀ u v : roots,
        Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal) (percolationMeasure L β) ∧
        Integrable (fun ω => (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m)
          (percolationMeasure L β) ∧
        Integrable (fun ω => (f (cluster (closeAt A ω) u)).toReal *
          (((cluster (closeAt A ω) v).encard : ℝ≥0∞).toReal) ^ m) (percolationMeasure L β)) ∧
      (∀ u : roots, Summable (cov u)) ∧ Summable (fun u : roots => ∑' v : roots, cov u v) ∧
      lhs < ⊤ ∧ lhs.toReal = diag.toReal - ∑' u : roots, ∑' v : roots, cov u v := by
  intro Site j ell lhs diag roots cov hdiag
  exact core hL hβ A m hm f
    (fun C x E hE => h_cluster_conditioning_indep L β C x E hE)
    (fun C y => ((h_exterior_deletion_loss_nonneg L hL β hβ A C.val C.property m hm).1 y).1)
    lhs diag rfl rfl hdiag

end Z6

end
