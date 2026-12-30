module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Bridge.Law
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import all Z6.Evolution.ContactoperatorSelfAdjointAux
import all Z6.Evolution.FourierAttachmentFixedSetDerivativeAux

/-!
# Finiteness and the pair displacement loss

This module proves finiteness and the repeated-contact bound, and gives the tree bound on the
two-root exterior deficit.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary1101

open PercLib.Percolation.Bond PercLib.Probability

/-- Thinning a product Bernoulli law by a deterministic set of pairs. -/
theorem law_map_inter {V : Type*} (q : Sym2 V → unitInterval) (N : Set (Sym2 V))
    [DecidablePred (· ∈ N)] :
    (law q).map (fun ω : Config V => ω ∩ N) =
      law (fun e => if e ∈ N then q e else 0) := by
  classical
  have hm : Measurable (fun ω : Config V => ω ∩ N) := by
    refine Measurable.of_mem fun e => ?_
    simp only [Set.mem_inter_iff]
    exact (measurable_set_mem e).and measurable_const
  rw [law, law, prodBernoulli_eq_map, prodBernoulli_eq_map,
    Measure.map_map hm measurable_setOfPred]
  have hF : Measurable fun (P : Sym2 V → Prop) (e : Sym2 V) => P e ∧ e ∈ N :=
    measurable_pi_iff.mpr fun e => (measurable_pi_apply e).and measurable_const
  have hcomp : (fun ω : Config V => ω ∩ N) ∘ (fun P : Sym2 V → Prop => {i | P i}) =
      (fun P : Sym2 V → Prop => {i | P i}) ∘ (fun P e => P e ∧ e ∈ N) := by
    funext P
    ext e
    simp
  rw [hcomp, ← Measure.map_map measurable_setOfPred hF]
  congr 1
  rw [Measure.infinitePi_map_pi (fun i => ProbabilityTheory.bernoulliMeasure True False (q i))
    (f := fun e (P : Prop) => P ∧ e ∈ N) (fun e => measurable_from_top)]
  congr 1
  funext e
  rw [ProbabilityTheory.map_bernoulliMeasure' _ _ (measurable_from_top (f := fun P : Prop => P ∧ e ∈ N))]
  by_cases he : e ∈ N
  · simp [he]
  · simp only [he, ite_false, and_false]
    rw [ProbabilityTheory.bernoulliMeasure_zero]
    simp only [ProbabilityTheory.bernoulliMeasure_def, ← add_smul,
      unitInterval.toNNReal_add_toNNReal_symm, one_smul]

abbrev Site := Fin 6 → ℤ

/-- The pairs avoiding a finite set of sites. -/
def avoid (U : Finset Site) : Set (Sym2 Site) := {e | ¬ ∃ a ∈ U, a ∈ e}

/-- Percolation off `U` as a PercLib profile. -/
noncomputable def offProfile (L : ℕ) (β : ℝ≥0) (U : Finset Site) : Sym2 Site → unitInterval :=
  open Classical in
  fun e => if e ∈ avoid U then intensityProfile (Bridge.boxKernel L) β e else 0

theorem closeAt_toBondConfig (U : Finset Site) (η : Config Site) :
    closeAt U (Bridge.toBondConfig η) = Bridge.toBondConfig (η ∩ avoid U) := by
  classical
  funext e
  by_cases h : ∃ a ∈ U, a ∈ e.1
  · have : e.1 ∉ avoid U := fun h' => h' h
    simp [closeAt, h, Bridge.toBondConfig, this]
  · have : e.1 ∈ avoid U := h
    simp [closeAt, h, Bridge.toBondConfig, this]

theorem percolationMeasure_closeAt (L : ℕ) (β : ℝ≥0) (U : Finset Site)
    (P : (Bond → Bool) → Prop) (S : Set (Config Site)) (hS : MeasurableSet S)
    (hPS : ∀ η : Config Site, P (Bridge.toBondConfig η) ↔ η ∈ S) :
    percolationMeasure L β {ω | P (closeAt U ω)} = law (offProfile L β U) S := by
  classical
  have hP : {η : Bond → Bool | P η} = Bridge.ofBondConfig ⁻¹' S := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← hPS, Bridge.toBondConfig_ofBondConfig]
  have hE : MeasurableSet {ω : Bond → Bool | P (closeAt U ω)} := by
    have : {ω : Bond → Bool | P (closeAt U ω)} = closeAt U ⁻¹' {η | P η} := rfl
    rw [this, hP]
    exact (measurable_closeAt U) (Bridge.measurable_ofBondConfig hS)
  have hm : Measurable (fun ω : Config Site => ω ∩ avoid U) := by
    refine Measurable.of_mem fun e => ?_
    simp only [Set.mem_inter_iff]
    exact (measurable_set_mem e).and measurable_const
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig hE]
  have : Bridge.toBondConfig ⁻¹' {ω : Bond → Bool | P (closeAt U ω)} =
      (fun ω : Config Site => ω ∩ avoid U) ⁻¹' S := by
    ext η
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, closeAt_toBondConfig]
    exact hPS _
  rw [this, ← Measure.map_apply hm hS]
  unfold offProfile
  rw [← law_map_inter]

theorem tau_off_eq (L : ℕ) (β : ℝ≥0) (U : Finset Site) (a b : Site) (ha : a ∉ U) :
    tau (offProfile L β U) a b = twoPointOff L β U a b := by
  unfold tau twoPointOff
  simp_rw [clusterOff_of_notMem ha]
  symm
  refine percolationMeasure_closeAt L β U (fun η => b ∈ cluster η a) (conn a b)
    (measurableSet_conn a b) fun η => ?_
  rw [Bridge.cluster_toBondConfig]
  rfl

theorem tau_off_le (L : ℕ) (β : ℝ≥0) (U : Finset Site) (a b : Site) :
    tau (offProfile L β U) a b ≤ twoPoint L β (b - a) := by
  unfold tau
  rw [← percolationMeasure_closeAt L β U (fun η => b ∈ cluster η a) (conn a b)
    (measurableSet_conn a b) (fun η => by rw [Bridge.cluster_toBondConfig]; rfl),
    ← Auxiliary13.percolationMeasure_mem_cluster]
  exact measure_mono fun ω hω => Auxiliary13.mem_cluster_of_closeAt hω

/-- The deficit bound off a finite set (two-cluster gap, applied to percolation off `U`). -/
theorem deficit_le_tree (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x u y v : Site) :
    ENNReal.ofReal (vertexDeficit L β U x u y v) ≤
      ∑' a, ∑' b, twoPoint L β (a - x) * twoPoint L β (u - a) * twoPoint L β (b - a) *
        twoPoint L β (b - y) * twoPoint L β (v - b) := by
  by_cases hx : x ∈ U
  · have h1 : twoPointOff L β U x u = 0 := by
      simp [twoPointOff, clusterOff_of_mem hx]
    have h2 : {ω : Bond → Bool | u ∈ clusterOff U ω x ∧ v ∈ clusterOff U ω y ∧
        y ∉ clusterOff U ω x} = ∅ := by
      ext ω; simp [clusterOff_of_mem hx]
    simp [vertexDeficit, h1, h2]
  by_cases hy : y ∈ U
  · have h1 : twoPointOff L β U y v = 0 := by
      simp [twoPointOff, clusterOff_of_mem hy]
    have h2 : {ω : Bond → Bool | u ∈ clusterOff U ω x ∧ v ∈ clusterOff U ω y ∧
        y ∉ clusterOff U ω x} = ∅ := by
      ext ω; simp [clusterOff_of_mem hy]
    simp [vertexDeficit, h1, h2]
  have hgap := twoClusterGap (V := Site) (offProfile L β U) x u y v
  have hM : percolationMeasure L β {ω | u ∈ clusterOff U ω x ∧ v ∈ clusterOff U ω y ∧
      y ∉ clusterOff U ω x} = law (offProfile L β U) (conn x u ∩ conn y v ∩ (conn x y)ᶜ) := by
    simp_rw [clusterOff_of_notMem hx, clusterOff_of_notMem hy]
    refine percolationMeasure_closeAt L β U
      (fun η => u ∈ cluster η x ∧ v ∈ cluster η y ∧ y ∉ cluster η x)
      (conn x u ∩ conn y v ∩ (conn x y)ᶜ)
      (((measurableSet_conn x u).inter (measurableSet_conn y v)).inter
        (measurableSet_conn x y).compl) fun η => ?_
    simp only [Bridge.cluster_toBondConfig]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  set M := percolationMeasure L β {ω | u ∈ clusterOff U ω x ∧ v ∈ clusterOff U ω y ∧
      y ∉ clusterOff U ω x} with hMdef
  set A := twoPointOff L β U x u * twoPointOff L β U y v with hA
  rw [tau_off_eq L β U x u hx, tau_off_eq L β U y v hy, ← hM] at hgap
  have hAfin : A ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_ <;> exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (by
        unfold twoPointOff
        exact prob_le_one)
  have hMfin : M ≠ ⊤ := measure_ne_top _ _
  have hdef : vertexDeficit L β U x u y v = A.toReal - M.toReal := by
    simp [vertexDeficit, hA, hMdef]
  rw [hdef, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAfin,
    ENNReal.ofReal_toReal hMfin]
  have hR : ∑' a, ∑' b, tau (offProfile L β U) x a * tau (offProfile L β U) a u *
      tau (offProfile L β U) a b * tau (offProfile L β U) y b * tau (offProfile L β U) b v ≤
      ∑' a, ∑' b, twoPoint L β (a - x) * twoPoint L β (u - a) * twoPoint L β (b - a) *
        twoPoint L β (b - y) * twoPoint L β (v - b) :=
    tsum_le_tsum fun a => tsum_le_tsum fun b => by
      gcongr <;> exact tau_off_le _ _ _ _ _
  exact tsub_le_iff_left.2 (hgap.trans (add_le_add_right hR M))

/-! ### Convolution toolkit -/

/-- Additive convolution in `ℝ≥0∞` as an unrestricted sum. -/
theorem conv_eq (f g : Site → ℝ≥0∞) (z : Site) :
    (f ⋆ᵣ₊ g) z = ∑' y, f y * g (z - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : Site ≃ DiscreteConvolution.addFiber z :=
    { toFun := fun y => ⟨(y, z - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, h⟩ := ab
        have h' : a + b = z := DiscreteConvolution.mem_addFiber.mp h
        apply Subtype.ext
        simp only
        rw [← h']
        simp }
  rw [← e.tsum_eq]
  rfl

theorem conv_comm (f g : Site → ℝ≥0∞) : f ⋆ᵣ₊ g = g ⋆ᵣ₊ f := by
  funext z
  rw [conv_eq, conv_eq, ← (Equiv.subLeft z).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [mul_comm]

theorem conv_assoc (f g h : Site → ℝ≥0∞) : (f ⋆ᵣ₊ g) ⋆ᵣ₊ h = f ⋆ᵣ₊ (g ⋆ᵣ₊ h) := by
  funext z
  simp_rw [conv_eq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun s => ?_
  rw [← (Equiv.addLeft s).tsum_eq]
  refine tsum_congr fun t => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [show z - (s + t) = z - s - t by abel, mul_assoc]

/-! ### Finiteness -/

theorem tsum_conv (f g : Site → ℝ≥0∞) : ∑' z, (f ⋆ᵣ₊ g) z = (∑' y, f y) * ∑' y, g y := by
  simp_rw [conv_eq]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, ← (Equiv.subRight y).tsum_eq g]
  rfl

theorem conv_le_mul {f g : Site → ℝ≥0∞} {C : ℝ≥0∞} (hg : ∀ y, g y ≤ C) (z : Site) :
    (f ⋆ᵣ₊ g) z ≤ (∑' y, f y) * C := by
  rw [conv_eq, ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun y => by gcongr; exact hg _

-- `Z6.Proofs.RankOnePathDeficitLossIdentities`.
theorem tsum_J_le_one (L : ℕ) :
    ∑' b : Site, ENNReal.ofReal (interaction L b) ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [interaction]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
      PercLib.Analysis.tsum_boxStep (by decide) hL]
    simp

/-- All the kernels in the statement are finite, so the upper bound is finite. -/
theorem upper_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let τ3 := τ ⋆ᵣ₊ τ2
    let K2 := J ⋆ᵣ₊ τ2
    (τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)) z < ⊤ := by
  intro J τ τ2 τ3 K2
  have hχ : susceptibility L β < ⊤ := susceptibility_lt_top hβ
  have hτ : ∑' y, τ y = susceptibility L β := tsum_twoPoint L β
  have hτ2 : ∀ y, τ2 y ≤ susceptibility L β := fun y => by
    refine (conv_le_mul (fun y => twoPoint_le_one L β y) y).trans ?_
    rw [hτ, mul_one]
  have hτ3 : ∀ y, τ3 y ≤ susceptibility L β * susceptibility L β := fun y =>
    (conv_le_mul hτ2 y).trans (by rw [hτ])
  have hJ : ∑' y, J y ≤ 1 := tsum_J_le_one L
  have hK2 : ∀ y, K2 y ≤ susceptibility L β := fun y =>
    (conv_le_mul hτ2 y).trans (mul_le_of_le_one_left zero_le hJ)
  have hJ2 : ∑' y, (J ⋆ᵣ₊ J) y ≤ 1 := by
    rw [tsum_conv]; exact mul_le_one' hJ hJ
  have hJ2τ : ∀ y, ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) y ≤ susceptibility L β * susceptibility L β := fun y =>
    (conv_le_mul hτ3 y).trans (mul_le_of_le_one_left zero_le hJ2)
  set χ := susceptibility L β
  have hint : ∀ y, K2 y ^ 2 + 2 * τ y * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) y ≤ χ ^ 2 + 2 * (χ * χ) := fun y => by
    gcongr
    · exact hK2 y
    · exact mul_le_of_le_one_right zero_le (twoPoint_le_one L β y)
    · exact hJ2τ y
  have hτ2sum : ∑' y, τ2 y = χ * χ := by rw [tsum_conv, hτ]
  refine lt_of_le_of_lt (conv_le_mul hint z) ?_
  rw [hτ2sum]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hχ hχ)
    (ENNReal.add_lt_top.2 ⟨ENNReal.pow_lt_top hχ, ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hχ hχ)⟩)

/-! ### The displacement loss `𝒫` as a two-cluster expectation -/

theorem mem_clusters_eq {ω : Bond → Bool} {B : Set Site} (hB : B ∈ clusters ω) {w : Site}
    (hw : w ∈ B) : B = cluster ω w := by
  obtain ⟨c, rfl⟩ := hB
  exact (cluster_eq_of_mem hw).symm

theorem tsum_clusters_ite (ω : Bond → Bool) (A : Set Site) (w : Site) (G : Set Site → ℝ≥0∞) :
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, G B.1 * (if w ∈ B.1 then 1 else 0) =
      if cluster ω w = A then 0 else G (cluster ω w) := by
  classical
  by_cases h : cluster ω w = A
  · simp only [h, ↓reduceIte]
    refine tsum_eq_zero_iff.2 fun B => ?_
    by_cases hw : w ∈ B.1
    · exact absurd ((mem_clusters_eq B.2.1 hw).trans h) B.2.2
    · simp [hw]
  · simp only [h, ↓reduceIte]
    have hmem : cluster ω w ∈ clusters ω := ⟨w, rfl⟩
    rw [tsum_eq_single ⟨cluster ω w, hmem, h⟩]
    · simp [mem_cluster_self]
    · rintro ⟨B, hB, hBA⟩ hne
      have : w ∉ B := fun hw => hne (Subtype.ext (mem_clusters_eq hB hw))
      simp [this]

theorem tsum_ite_displacement (B : Set Site) (u z : Site) :
    ∑' v : B, (if (v : Site) - u = z then (1 : ℝ≥0∞) else 0) = if u + z ∈ B then 1 else 0 := by
  classical
  rw [tsum_subtype B (fun v => if v - u = z then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_single (u + z)]
  · simp [Set.indicator_apply]
  · intro v hv
    simp only [Set.indicator_apply]
    split_ifs with h1 h2
    · exact absurd (by rw [← h2]; abel) hv
    · rfl
    · rfl

/-- The pairwise merging rate squared, summed over the other clusters. -/
theorem pDisp_inner (L : ℕ) (ω : Bond → Bool) (A : Set Site) (z : Site) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      mergeRate L A B.1 ^ 2 * ∑' u : A, ∑' v : B.1, if (v : Site) - u = z then (1 : ℝ≥0∞) else 0) =
    ∑' u : A, (if cluster ω (u + z) = A then 0 else mergeRate L A (cluster ω (u + z)) ^ 2) := by
  simp_rw [tsum_ite_displacement, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  exact tsum_clusters_ite ω A (u + z) (fun B => mergeRate L A B ^ 2)

theorem measurable_triple {R : Type*} [MeasurableSpace R] [Zero R]
    (H : Set Site → Set Site → Set Site → R)
    (hA : ∀ A B C, ¬A.Finite → H A B C = 0) (hB : ∀ A B C, ¬B.Finite → H A B C = 0)
    (hC : ∀ A B C, ¬C.Finite → H A B C = 0) (x y w : Site) :
    Measurable fun ω : Bond → Bool => H (cluster ω x) (cluster ω y) (cluster ω w) := by
  let F : Option (Finset Site) → Option (Finset Site) → Option (Finset Site) → R :=
    fun a b c => match a, b, c with
      | some A, some B, some C => H (A : Set Site) (B : Set Site) (C : Set Site)
      | _, _, _ => 0
  have heq : (fun ω : Bond → Bool => H (cluster ω x) (cluster ω y) (cluster ω w)) =
      fun ω => F (Auxiliary45.finiteCluster x ω) (Auxiliary45.finiteCluster y ω) (Auxiliary45.finiteCluster w ω) := by
    funext ω
    by_cases hx : (cluster ω x).Finite
    · by_cases hy : (cluster ω y).Finite
      · by_cases hw : (cluster ω w).Finite
        · simp [F, Auxiliary45.finiteCluster, hx, hy, hw]
        · simp [F, Auxiliary45.finiteCluster, hx, hy, hw, hC _ _ _ hw]
      · simp [F, Auxiliary45.finiteCluster, hx, hy, hB _ _ _ hy]
    · simp [F, Auxiliary45.finiteCluster, hx, hA _ _ _ hx]
  rw [heq]
  exact (measurable_of_countable (fun p : Option (Finset Site) × Option (Finset Site) ×
    Option (Finset Site) => F p.1 p.2.1 p.2.2)).comp
      ((Auxiliary45.measurable_finiteCluster x).prodMk
        ((Auxiliary45.measurable_finiteCluster y).prodMk (Auxiliary45.measurable_finiteCluster w)))

/-- The transported summand of the displacement loss. -/
noncomputable def gt (L : ℕ) (A B C : Set Site) : ℝ≥0∞ :=
  if A.Finite ∧ B.Finite ∧ C.Finite then
    (if B = A then (A.encard : ℝ≥0∞)⁻¹ * (if C = A then 0 else mergeRate L A C ^ 2) else 0)
  else 0

theorem gt_shift (L : ℕ) (A B C : Set Site) (a : Site) :
    gt L ((· + a) '' A) ((· + a) '' B) ((· + a) '' C) = gt L A B C := by
  have hi : Function.Injective (fun x : Site => x + a) := add_left_injective a
  unfold gt
  simp only [Set.finite_image_iff hi.injOn, hi.image_injective.eq_iff, hi.encard_image,
    Auxiliary45.mergeRate_shift]

/-- The transport kernel. -/
noncomputable def tt (L : ℕ) (z : Site) (ω : Bond → Bool) (x y : Site) : ℝ≥0∞ :=
  gt L (cluster ω x) (cluster ω y) (cluster ω (y + z))

theorem tt_measurable (L : ℕ) (z x y : Site) : Measurable fun ω => tt L z ω x y :=
  measurable_triple (gt L) (fun A B C h => by simp [gt, h]) (fun A B C h => by simp [gt, h])
    (fun A B C h => by simp [gt, h]) x y (y + z)

theorem tt_shift (L : ℕ) (z : Site) (ω : Bond → Bool) (a x y : Site) :
    tt L z (shiftConfig a ω) (a + x) (a + y) = tt L z ω x y := by
  unfold tt
  rw [add_comm a x, add_comm a y, show y + a + z = (y + z) + a by abel,
    cluster_shiftConfig, cluster_shiftConfig, cluster_shiftConfig, gt_shift]

theorem tt_transport (L : ℕ) (β : ℝ≥0) (z : Site) :
    ∫⁻ ω, ∑' y, tt L z ω 0 y ∂percolationMeasure L β =
      ∫⁻ ω, ∑' x, tt L z ω x 0 ∂percolationMeasure L β :=
  lintegral_mass_transport_add (fun a ω => shiftConfig a ω)
    (fun a => measurePreserving_shiftConfig L β a) (tt L z) (tt_measurable L z) (tt_shift L z)

theorem tt_sum_target {L : ℕ} {ω : Bond → Bool} (hfin : ∀ x, (cluster ω x).Finite) (z : Site) :
    ∑' x, tt L z ω x 0 =
      if cluster ω z = cluster ω 0 then 0 else mergeRate L (cluster ω 0) (cluster ω z) ^ 2 := by
  have hK : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ := by
    rw [Ne, ENat.toENNReal_eq_top]
    exact (hfin 0).encard_lt_top.ne
  have h1 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have : ∀ x, tt L z ω x 0 = if x ∈ cluster ω 0 then
      ((cluster ω 0).encard : ℝ≥0∞)⁻¹ *
        (if cluster ω z = cluster ω 0 then 0 else mergeRate L (cluster ω 0) (cluster ω z) ^ 2)
      else 0 := by
    intro x
    unfold tt gt
    have hx : cluster ω 0 = cluster ω x ↔ x ∈ cluster ω 0 := by
      constructor
      · intro h; rw [h]; exact mem_cluster_self ω x
      · intro h; exact (cluster_eq_of_mem h).symm
    by_cases hxm : x ∈ cluster ω 0
    · have hcx : cluster ω x = cluster ω 0 := cluster_eq_of_mem hxm
      simp [hfin, hxm, hcx]
    · have : ¬ cluster ω 0 = cluster ω x := fun h => hxm (hx.1 h)
      simp [hfin, hxm, this]
  simp_rw [this]
  set c := (if cluster ω z = cluster ω 0 then 0 else mergeRate L (cluster ω 0) (cluster ω z) ^ 2)
    with hc
  have hind : (fun x => if x ∈ cluster ω 0 then ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * c else 0) =
      (cluster ω 0).indicator (fun _ => ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * c) := by
    funext x; simp [Set.indicator_apply]
  rw [hind, ← tsum_subtype (cluster ω 0) (fun _ => ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * c),
    ENNReal.tsum_set_const, ← mul_assoc, ENNReal.mul_inv_cancel h1 hK, one_mul]

theorem lossPDisp_eq_tt {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    lossPDisp L β z = ∫⁻ ω, ∑' y, tt L z ω 0 y ∂percolationMeasure L β := by
  unfold lossPDisp rootBracket
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  rw [pDisp_inner]
  set g : Site → ℝ≥0∞ := fun u => if cluster ω (u + z) = cluster ω 0 then 0
    else mergeRate L (cluster ω 0) (cluster ω (u + z)) ^ 2 with hg
  have key : ∀ y, tt L z ω 0 y = if y ∈ cluster ω 0 then ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * g y
      else 0 := by
    intro y
    unfold tt gt
    by_cases hy : y ∈ cluster ω 0
    · have hcy : cluster ω y = cluster ω 0 := cluster_eq_of_mem hy
      simp [hfin, hy, hcy, hg]
    · have : ¬ cluster ω y = cluster ω 0 := fun h => hy (by
        rw [← h]; exact mem_cluster_self ω y)
      simp [hfin, hy, this]
  simp_rw [key]
  have hind : (fun y => if y ∈ cluster ω 0 then ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * g y else 0) =
      (cluster ω 0).indicator (fun y => ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * g y) := by
    funext y; simp [Set.indicator_apply]
  rw [hind, ← tsum_subtype (cluster ω 0) (fun y => ((cluster ω 0).encard : ℝ≥0∞)⁻¹ * g y),
    ENNReal.tsum_mul_left, div_eq_mul_inv, mul_comm]

theorem lossPDisp_eq_pair {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    lossPDisp L β z = ∫⁻ ω, (if cluster ω z = cluster ω 0 then 0
      else mergeRate L (cluster ω 0) (cluster ω z) ^ 2) ∂percolationMeasure L β := by
  rw [lossPDisp_eq_tt hβ, tt_transport]
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  exact tt_sum_target hfin z

/-! ### Two disjoint three-point trees -/

theorem closeAt_empty (ω : Bond → Bool) : closeAt ∅ ω = ω := by
  funext e; simp [closeAt]

theorem clusterOff_empty (ω : Bond → Bool) (r : Site) : clusterOff ∅ ω r = cluster ω r := by
  rw [clusterOff_of_notMem (Finset.notMem_empty r), closeAt_empty]

/-- The three-point tree sum rooted at `r`. -/
noncomputable def tri (L : ℕ) (β : ℝ≥0) (r a b : Site) : ℝ≥0∞ :=
  ∑' w, twoPoint L β (w - r) * twoPoint L β (w - a) * twoPoint L β (w - b)

theorem prob_pair_le (L : ℕ) (β : ℝ≥0) (x y x' y' z : Site) :
    percolationMeasure L β {ω | x ∈ cluster ω 0 ∧ y ∈ cluster ω z ∧ x' ∈ cluster ω 0 ∧
      y' ∈ cluster ω z ∧ cluster ω z ≠ cluster ω 0} ≤ tri L β 0 x x' * tri L β z y y' := by
  have hsub : {ω : Bond → Bool | x ∈ cluster ω 0 ∧ y ∈ cluster ω z ∧ x' ∈ cluster ω 0 ∧
      y' ∈ cluster ω z ∧ cluster ω z ≠ cluster ω 0} ⊆
      {ω | (∀ i, (![x, x'] : Fin 2 → Site) i ∈ clusterOff ∅ ω 0) ∧
        (∀ j, (![y, y'] : Fin 2 → Site) j ∈ clusterOff ∅ ω z) ∧
        clusterOff ∅ ω 0 ≠ clusterOff ∅ ω z} := by
    rintro ω ⟨hx, hy, hx', hy', hne⟩
    simp only [clusterOff_empty, Set.mem_ofPred_eq, Fin.forall_fin_two]
    exact ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, fun h => hne h.symm⟩
  refine (measure_mono hsub).trans ((Auxiliary47.marked_tuples_le_product L β ∅ (k := 2) (l := 2)
    (by norm_num) (by norm_num) 0 z ![x, x'] ![y, y']).trans ?_)
  have h3 : ∀ (r a b : Site), percolationMeasure L β
      {ω | ∀ i, (![a, b] : Fin 2 → Site) i ∈ clusterOff ∅ ω r} ≤ tri L β r a b := by
    intro r a b
    have := Auxiliary13.three_point L β ∅ r a b
    simp only [clusterOff_empty, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      closeAt_empty] at this ⊢
    exact this
  exact mul_le_mul' (h3 0 x x') (h3 z y y')

theorem mergeRate_eq_tsum (L : ℕ) (A B : Set Site) :
    mergeRate L A B = ∑' x, ∑' y, if x ∈ A ∧ y ∈ B then ENNReal.ofReal (interaction L (y - x))
      else 0 := by
  have h1 : mergeRate L A B = ∑' a : A, ∑' b, B.indicator
      (fun b => ENNReal.ofReal (interaction L (b - (a : Site)))) b := by
    unfold mergeRate
    exact tsum_congr fun a => tsum_subtype B (fun b => ENNReal.ofReal (interaction L (b - a)))
  rw [h1, tsum_subtype A (fun a => ∑' b, B.indicator
    (fun b => ENNReal.ofReal (interaction L (b - a))) b)]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ A
  · simp [Set.indicator_apply, hx]
  · simp [Set.indicator_apply, hx]

theorem mergeRate_sq (L : ℕ) (A B : Set Site) :
    mergeRate L A B ^ 2 = ∑' x, ∑' y, ∑' x', ∑' y',
      (if x ∈ A ∧ y ∈ B ∧ x' ∈ A ∧ y' ∈ B then
        ENNReal.ofReal (interaction L (y - x)) * ENNReal.ofReal (interaction L (y' - x')) else 0) := by
  rw [pow_two, mergeRate_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x' => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y' => ?_
  by_cases a1 : x ∈ A <;> by_cases a2 : y ∈ B <;> by_cases a3 : x' ∈ A <;>
    by_cases a4 : y' ∈ B <;> simp [a1, a2, a3, a4]

theorem measurableSet_pair_event (x y x' y' z : Site) :
    MeasurableSet {ω : Bond → Bool | x ∈ cluster ω 0 ∧ y ∈ cluster ω z ∧ x' ∈ cluster ω 0 ∧
      y' ∈ cluster ω z ∧ cluster ω z ≠ cluster ω 0} := by
  have hm : ∀ (r v : Site), MeasurableSet {ω : Bond → Bool | v ∈ cluster ω r} := fun r v =>
    (Bridge.measurable_cluster r) (measurableSet_mem v)
  have hne : MeasurableSet {ω : Bond → Bool | cluster ω z ≠ cluster ω 0} := by
    have := Auxiliary47.measurable_off_distinct ∅ z 0
    simpa only [clusterOff_empty] using this
  exact (hm 0 x).inter ((hm z y).inter ((hm 0 x').inter ((hm z y').inter hne)))

theorem pair_integral_le (L : ℕ) (β : ℝ≥0) (z : Site) :
    ∫⁻ ω, (if cluster ω z = cluster ω 0 then 0
      else mergeRate L (cluster ω 0) (cluster ω z) ^ 2) ∂percolationMeasure L β ≤
    ∑' x, ∑' y, ∑' x', ∑' y', ENNReal.ofReal (interaction L (y - x)) *
      ENNReal.ofReal (interaction L (y' - x')) * (tri L β 0 x x' * tri L β z y y') := by
  set Ev : Site → Site → Site → Site → Set (Bond → Bool) := fun x y x' y' =>
    {ω | x ∈ cluster ω 0 ∧ y ∈ cluster ω z ∧ x' ∈ cluster ω 0 ∧ y' ∈ cluster ω z ∧
      cluster ω z ≠ cluster ω 0} with hEv
  have hpt : ∀ ω : Bond → Bool, (if cluster ω z = cluster ω 0 then 0
      else mergeRate L (cluster ω 0) (cluster ω z) ^ 2) =
      ∑' x, ∑' y, ∑' x', ∑' y', (Ev x y x' y').indicator (fun _ =>
        ENNReal.ofReal (interaction L (y - x)) * ENNReal.ofReal (interaction L (y' - x'))) ω := by
    intro ω
    by_cases h : cluster ω z = cluster ω 0
    · simp [h, hEv]
    · simp only [h, ↓reduceIte, mergeRate_sq]
      refine tsum_congr fun x => tsum_congr fun y => tsum_congr fun x' => tsum_congr fun y' => ?_
      simp [Set.indicator_apply, h, hEv]
  simp_rw [hpt]
  have hmeas : ∀ x y x' y', Measurable fun ω => (Ev x y x' y').indicator (fun _ =>
      ENNReal.ofReal (interaction L (y - x)) * ENNReal.ofReal (interaction L (y' - x'))) ω :=
    fun x y x' y' => measurable_const.indicator (measurableSet_pair_event x y x' y' z)
  rw [lintegral_tsum fun x => (Measurable.tsum fun y => Measurable.tsum fun x' =>
    Measurable.tsum fun y' => hmeas x y x' y').aemeasurable]
  refine tsum_le_tsum fun x => ?_
  rw [lintegral_tsum fun y => (Measurable.tsum fun x' =>
    Measurable.tsum fun y' => hmeas x y x' y').aemeasurable]
  refine tsum_le_tsum fun y => ?_
  rw [lintegral_tsum fun x' => (Measurable.tsum fun y' => hmeas x y x' y').aemeasurable]
  refine tsum_le_tsum fun x' => ?_
  rw [lintegral_tsum fun y' => (hmeas x y x' y').aemeasurable]
  refine tsum_le_tsum fun y' => ?_
  rw [lintegral_indicator_const (measurableSet_pair_event x y x' y' z)]
  gcongr
  exact prob_pair_le L β x y x' y' z

/-! ### Summation identities -/

theorem sep1 (d : Site → ℝ≥0∞) (f g : Site → Site → ℝ≥0∞) (κ κ' : Site → ℝ≥0∞) :
    ∑' y, ∑' y', κ y * κ' y' * ∑' w, d w * f w y * g w y' =
      ∑' w, d w * ((∑' y, κ y * f w y) * ∑' y', κ' y' * g w y') := by
  have hL : ∑' y, ∑' y', κ y * κ' y' * ∑' w, d w * f w y * g w y' =
      ∑' y, ∑' y', ∑' w, κ y * κ' y' * (d w * f w y * g w y') := by
    simp_rw [← ENNReal.tsum_mul_left]
  rw [hL]
  calc ∑' y, ∑' y', ∑' w, κ y * κ' y' * (d w * f w y * g w y')
      = ∑' y, ∑' w, ∑' y', κ y * κ' y' * (d w * f w y * g w y') :=
        tsum_congr fun y => tsum_comm
    _ = ∑' w, ∑' y, ∑' y', κ y * κ' y' * (d w * f w y * g w y') := tsum_comm
    _ = _ := by
      refine tsum_congr fun w => ?_
      rw [← ENNReal.tsum_mul_right]
      simp_rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => tsum_congr fun y' => ?_
      ring

theorem sep2 (c d : Site → ℝ≥0∞) (a b : Site → Site → ℝ≥0∞) :
    ∑' x, ∑' x', (∑' w, c w * a w x * a w x') * (∑' w', d w' * b w' x * b w' x') =
      ∑' w, ∑' w', c w * d w' * (∑' x, a w x * b w' x) ^ 2 := by
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  calc ∑' x, ∑' x', ∑' w, ∑' w', c w * a w x * a w x' * (d w' * b w' x * b w' x')
      = ∑' x, ∑' w, ∑' x', ∑' w', c w * a w x * a w x' * (d w' * b w' x * b w' x') :=
        tsum_congr fun x => tsum_comm
    _ = ∑' w, ∑' x, ∑' x', ∑' w', c w * a w x * a w x' * (d w' * b w' x * b w' x') := tsum_comm
    _ = ∑' w, ∑' x, ∑' w', ∑' x', c w * a w x * a w x' * (d w' * b w' x * b w' x') :=
        tsum_congr fun w => tsum_congr fun x => tsum_comm
    _ = ∑' w, ∑' w', ∑' x, ∑' x', c w * a w x * a w x' * (d w' * b w' x * b w' x') :=
        tsum_congr fun w => tsum_comm
    _ = _ := by
      refine tsum_congr fun w => tsum_congr fun w' => ?_
      rw [pow_two, ← ENNReal.tsum_mul_right]
      simp_rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => tsum_congr fun x' => ?_
      ring

theorem two_neg (L : ℕ) (β : ℝ≥0) (a : Site) :
    twoPoint L β (-a) = twoPoint L β a := twoPoint_neg L β a

/-- The loop kernel: `∑ₓ τ(w - x) ∑ᵧ J(y - x) τ(w' - y) = (J ⋆ τ ⋆ τ)(w' - w)`. -/
theorem loop_eq (L : ℕ) (β : ℝ≥0) (w w' : Site) :
    ∑' x, twoPoint L β (w - x) * ∑' y, ENNReal.ofReal (interaction L (y - x)) *
      twoPoint L β (w' - y) =
    ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)) (w' - w) := by
  rw [conv_eq]
  simp_rw [conv_eq (twoPoint L β) (twoPoint L β)]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← (Equiv.addLeft w).tsum_eq]
  simp only [Equiv.coe_addLeft]
  have h1 : ∀ a : Site, ∑' y, twoPoint L β (w - (w + a)) * (ENNReal.ofReal (interaction L (y - (w + a))) *
      twoPoint L β (w' - y)) = ∑' s, twoPoint L β a * (ENNReal.ofReal (interaction L s) *
      twoPoint L β (w' - w - s - a)) := by
    intro a
    rw [← (Equiv.addLeft (w + a)).tsum_eq]
    refine tsum_congr fun s => ?_
    simp only [Equiv.coe_addLeft]
    have e1 : w - (w + a) = -a := by abel
    have e2 : w + a + s - (w + a) = s := by abel
    have e3 : w' - (w + a + s) = w' - w - s - a := by abel
    rw [e1, e2, e3, two_neg]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun s => tsum_congr fun a => ?_
  ring

theorem final_P (L : ℕ) (β : ℝ≥0) (z : Site) :
    ∑' w, ∑' w', twoPoint L β (w - 0) * twoPoint L β (w' - z) *
      (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)) (w' - w)) ^ 2 =
    ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (fun e => (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
      (twoPoint L β ⋆ᵣ₊ twoPoint L β)) e) ^ 2)) z := by
  set K2 := (fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)
    with hK2
  rw [conv_comm, conv_eq]
  have h1 : ∀ w : Site, ∑' w', twoPoint L β (w - 0) * twoPoint L β (w' - z) * K2 (w' - w) ^ 2 =
      ∑' d, twoPoint L β w * twoPoint L β (w + d - z) * K2 d ^ 2 := by
    intro w
    rw [← (Equiv.addLeft w).tsum_eq]
    refine tsum_congr fun d => ?_
    simp only [Equiv.coe_addLeft, sub_zero, add_sub_cancel_left]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun d => ?_
  have h2 : ∑' w, twoPoint L β w * twoPoint L β (w + d - z) * K2 d ^ 2 =
      (∑' w, twoPoint L β w * twoPoint L β (z - d - w)) * K2 d ^ 2 := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun w => ?_
    rw [Auxiliary13.twoPoint_sub_comm L β (w + d) z, show z - (w + d) = z - d - w by abel]
  rw [h2, ← conv_eq, mul_comm]

theorem P_alg (L : ℕ) (β : ℝ≥0) (z : Site) :
    ∑' x, ∑' y, ∑' x', ∑' y', ENNReal.ofReal (interaction L (y - x)) *
      ENNReal.ofReal (interaction L (y' - x')) * (tri L β 0 x x' * tri L β z y y') =
    ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (fun e => (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
      (twoPoint L β ⋆ᵣ₊ twoPoint L β)) e) ^ 2)) z := by
  rw [← final_P]
  set τ := twoPoint L β with hτ
  set Jf : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z) with hJ
  set m : Site → Site → ℝ≥0∞ := fun w' x => ∑' y, Jf (y - x) * τ (w' - y) with hm
  have h1 : ∀ x : Site, ∑' y, ∑' x', ∑' y', Jf (y - x) * Jf (y' - x') *
      (tri L β 0 x x' * tri L β z y y') =
      ∑' x', tri L β 0 x x' * ∑' w', τ (w' - z) * m w' x * m w' x' := by
    intro x
    calc ∑' y, ∑' x', ∑' y', Jf (y - x) * Jf (y' - x') * (tri L β 0 x x' * tri L β z y y')
        = ∑' x', ∑' y, ∑' y', Jf (y - x) * Jf (y' - x') * (tri L β 0 x x' * tri L β z y y') :=
          tsum_comm
      _ = ∑' x', ∑' y, ∑' y', tri L β 0 x x' *
            (Jf (y - x) * Jf (y' - x') * tri L β z y y') :=
          tsum_congr fun x' => tsum_congr fun y => tsum_congr fun y' => by ring
      _ = ∑' x', tri L β 0 x x' * ∑' y, ∑' y', Jf (y - x) * Jf (y' - x') * tri L β z y y' := by
          refine tsum_congr fun x' => ?_
          simp_rw [ENNReal.tsum_mul_left]
      _ = _ := by
          refine tsum_congr fun x' => ?_
          congr 1
          have := sep1 (fun w' => τ (w' - z)) (fun w' y => τ (w' - y)) (fun w' y => τ (w' - y))
            (fun y => Jf (y - x)) (fun y' => Jf (y' - x'))
          simp only [tri] at this ⊢
          rw [this]
          exact tsum_congr fun w' => by simp only [hm]; ring
  show ∑' x, ∑' y, ∑' x', ∑' y', Jf (y - x) * Jf (y' - x') * (tri L β 0 x x' * tri L β z y y') = _
  simp_rw [h1]
  have := sep2 (fun w => τ (w - 0)) (fun w' => τ (w' - z)) (fun w x => τ (w - x)) m
  simp only [tri, ← hτ] at this ⊢
  rw [this]
  refine tsum_congr fun w => tsum_congr fun w' => ?_
  have h2 : ∑' x, τ (w - x) * m w' x = ((Jf ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) (w' - w)) := by
    rw [← loop_eq L β w w']
  rw [h2]

theorem lossPDisp_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    lossPDisp L β z ≤ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊ (fun e =>
      (((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊
        (twoPoint L β ⋆ᵣ₊ twoPoint L β)) e) ^ 2)) z := by
  rw [lossPDisp_eq_pair hβ]
  exact (pair_integral_le L β z).trans (P_alg L β z).le

end Auxiliary1101

end Z6
