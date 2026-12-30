module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.FourierAttachmentSecondEvolutionAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.AttachmentNormalization
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Spatial.AttachmentSquareCurvatureAux
import Z6.Evolution.GeneratorAux
import Z6.Evolution.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Second evolution of the Fourier attachment

Cluster transport and contact diagrams.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1217

open PercLib.Probability PercLib.Probability.FiniteProfile

theorem root_label_eq (ω : Bond → Bool) (x y : Site) :
    cluster ω x = cluster ω y ↔ y ∈ cluster ω x :=
  ⟨fun h => h.symm ▸ mem_cluster_self ω y, fun h => (cluster_eq_of_mem h).symm⟩

private theorem measurable_cluster_rate (L : ℕ) (x y : Site) :
    Measurable (fun ω : Bond → Bool => mergeRate L (cluster ω x) (cluster ω y)) := by
  let R (a b : Site) (ω : Bond → Bool) :=
    {ω | a ∈ cluster ω x ∧ b ∈ cluster ω y}.indicator (fun _ => ENNReal.ofReal (interaction L (b - a))) ω
  have hr (a b : Site) : Measurable (R a b) :=
    measurable_const.indicator ((Bridge.measurable_cluster x (measurableSet_mem a)).inter
      (Bridge.measurable_cluster y (measurableSet_mem b)))
  have he (ω : Bond → Bool) : mergeRate L (cluster ω x) (cluster ω y) = ∑' a, ∑' b, R a b ω := by
    rw [mergeRate, tsum_subtype (cluster ω x)
      (fun a => ∑' b : cluster ω y, ENNReal.ofReal (interaction L (b - a)))]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ cluster ω x
    · rw [Set.indicator_of_mem ha, tsum_subtype (cluster ω y)
        (fun b => ENNReal.ofReal (interaction L (b - a)))]
      exact tsum_congr fun b => by
        by_cases hb : b ∈ cluster ω y
        · have h : ω ∈ {η : Bond → Bool | a ∈ cluster η x ∧ b ∈ cluster η y} := ⟨ha,hb⟩
          simp only [R, indicator_of_mem hb, indicator_of_mem h]
        · have h : ω ∉ {η : Bond → Bool | a ∈ cluster η x ∧ b ∈ cluster η y} := fun h => hb h.2
          simp only [R, indicator_of_notMem hb, indicator_of_notMem h]
    · simp [R, ha]
  simp_rw [he]
  exact Measurable.tsum fun a => Measurable.tsum (hr a)

noncomputable def contactAt (L : ℕ) (ω : Bond → Bool) (x y : Site) : ℝ≥0∞ :=
  open Classical in
  if cluster ω x = cluster ω y then 0 else mergeRate L (cluster ω x) (cluster ω y)

private theorem measurable_contactAt (L : ℕ) (x y : Site) :
    Measurable (fun ω => contactAt L ω x y) := by
  classical
  have he : (fun ω => contactAt L ω x y) =
      (fun ω => if y ∈ cluster ω x then 0 else mergeRate L (cluster ω x) (cluster ω y)) := by
    funext ω
    exact if_congr (root_label_eq ω x y) rfl rfl
  rw [he]
  exact Measurable.ite (Bridge.measurable_cluster x (measurableSet_mem y))
    measurable_const (measurable_cluster_rate L x y)

private theorem contactAt_shift (L : ℕ) (ω : Bond → Bool) (x y h : Site) :
    contactAt L (shiftConfig h ω) (x+h) (y+h) = contactAt L ω x y := by
  have hi : Function.Injective (fun z : Site => z + h) := add_left_injective h
  simp only [contactAt, cluster_shiftConfig, hi.image_injective.eq_iff, Auxiliary45.mergeRate_shift]

private theorem cluster_size_shift (ω : Bond → Bool) (x h : Site) :
    (cluster (shiftConfig h ω) (x+h)).encard = (cluster ω x).encard := by
  rw [cluster_shiftConfig, (add_left_injective h).encard_image]

private theorem cluster_mem_shift (ω : Bond → Bool) (x y h : Site) :
    y+h ∈ cluster (shiftConfig h ω) (x+h) ↔ y ∈ cluster ω x := by
  rw [cluster_shiftConfig, (add_left_injective h).mem_set_image]

private noncomputable def repeatedContactTransport (L : ℕ) (z : Site)
    (ω : Bond → Bool) (x y : Site) : ℝ≥0∞ :=
  open Classical in
  if y ∈ cluster ω x then contactAt L ω x (y+z) ^ 2 / (cluster ω x).encard else 0

private theorem repeatedContact_reroot (L : ℕ) (β : ℝ≥0) (z : Site) :
    (∫⁻ ω, ∑' y, repeatedContactTransport L z ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, repeatedContactTransport L z ω x 0 ∂percolationMeasure L β := by
  apply rooted_transport
  · intro x y
    exact Measurable.ite (Bridge.measurable_cluster x (measurableSet_mem y))
      (((measurable_contactAt L x (y+z)).pow_const 2).div
        (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x))) measurable_const
  · intro ω x y h
    rw [repeatedContactTransport, repeatedContactTransport, cluster_mem_shift, cluster_size_shift,
      show y + h + z = (y+z)+h by abel, contactAt_shift]

private theorem repeatedContact_incoming {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (∫⁻ ω, ∑' x, repeatedContactTransport L z ω x 0 ∂percolationMeasure L β) =
      ∫⁻ ω, contactAt L ω 0 z ^ 2 ∂percolationMeasure L β := by
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have he (x : Site) : repeatedContactTransport L z ω x 0 =
      (cluster ω 0).indicator (fun _ => contactAt L ω 0 z ^ 2 / (cluster ω 0).encard) x := by
    by_cases hx : x ∈ cluster ω 0
    · have h := cluster_eq_of_mem hx
      simp [repeatedContactTransport, hx, h, contactAt, mem_cluster_self]
    · have hz := mt (mem_cluster_comm ω x 0).mp hx
      simp [repeatedContactTransport, hx, hz]
  simp_rw [he, ← tsum_subtype]
  rw [ENNReal.tsum_set_const, div_eq_mul_inv, ← mul_left_comm,
    ENNReal.mul_inv_cancel ((zero_lt_one.trans_le (one_le_encard_cluster ω)).ne') hω, mul_one]

open Classical in
private theorem displacement_tsum (u z : Site) (B : Set Site) :
    (∑' v : B, if (v : Site) - u = z then (1 : ℝ≥0∞) else 0) =
      if u+z ∈ B then 1 else 0 := by
  classical
  by_cases h : u+z ∈ B
  · let v₀ : B := ⟨u+z, h⟩
    rw [tsum_eq_single v₀]
    · rw [ite_eq_left h, ite_eq_left]
      simp [v₀]
    · intro v hv
      have hne : (v : Site) - u ≠ z := by
        intro he
        apply hv
        exact Subtype.ext ((sub_eq_iff_eq_add.mp he).trans (add_comm z u))
      simp [hne]
  · rw [ite_eq_right h]
    have he (v : B) : (v : Site) - u ≠ z :=
      fun hv => h (((sub_eq_iff_eq_add.mp hv).trans (add_comm z u)) ▸ v.2)
    simp [he]

private theorem repeated_contact_sum (L : ℕ) (ω : Bond → Bool) (u z : Site) :
    contactAt L ω 0 (u+z) ^ 2 =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        mergeRate L (cluster ω 0) B.1 ^ 2 *
          ∑' v : B.1, if (v : Site) - u = z then (1 : ℝ≥0∞) else 0 := by
  classical
  simp_rw [displacement_tsum]
  have hmem (B : Set Site) (hB : B ∈ clusters ω) :
      u+z ∈ B ↔ cluster ω (u+z) = B := by
    obtain ⟨x, rfl⟩ := hB
    exact ⟨cluster_eq_of_mem, fun h => h ▸ mem_cluster_self ω _⟩
  by_cases h : cluster ω 0 = cluster ω (u+z)
  · rw [contactAt, ite_eq_left h, zero_pow (by decide)]
    symm
    have hnot (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}) : u+z ∉ B.1 :=
      fun hz => B.2.2 (((hmem B.1 B.2.1).mp hz).symm.trans h.symm)
    simp [hnot]
  · let B₀ : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0} :=
      ⟨cluster ω (u+z), ⟨⟨_, rfl⟩, Ne.symm h⟩⟩
    rw [contactAt, ite_eq_right h, tsum_eq_single B₀]
    · simp [B₀, mem_cluster_self]
    · intro B hB
      have hnot : u+z ∉ B.1 := fun hz => hB (Subtype.ext ((hmem B.1 B.2.1).mp hz).symm)
      simp [hnot]

private theorem repeatedContact_outgoing (L : ℕ) (β : ℝ≥0) (z : Site) :
    (∫⁻ ω, ∑' y, repeatedContactTransport L z ω 0 y ∂percolationMeasure L β) =
      lossPDisp L β z := by
  unfold lossPDisp rootBracket
  apply lintegral_congr
  intro ω
  have he (y : Site) : repeatedContactTransport L z ω 0 y =
      (cluster ω 0).indicator
        (fun u => contactAt L ω 0 (u+z) ^ 2 / (cluster ω 0).encard) y := by
    by_cases hy : y ∈ cluster ω 0 <;> simp [repeatedContactTransport, hy]
  simp_rw [he]
  rw [← tsum_subtype]
  simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
  congr 1
  simp_rw [repeated_contact_sum]
  rw [tsum_comm]
  refine tsum_congr fun B => ?_
  rw [ENNReal.tsum_mul_left]

theorem lossPDisp_rooted {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (z : Site) :
    lossPDisp L β z = ∫⁻ ω, contactAt L ω 0 z ^ 2 ∂percolationMeasure L β :=
  (repeatedContact_outgoing L β z).symm.trans
    ((repeatedContact_reroot L β z).trans (repeatedContact_incoming hβ z))

noncomputable def distinctPathTransport (L : ℕ) (z : Site)
    (ω : Bond → Bool) (x y : Site) : ℝ≥0∞ :=
  open Classical in
  if cluster ω x = cluster ω (x+z) then 0 else
    contactAt L ω x y * contactAt L ω y (x+z) / (cluster ω y).encard

theorem distinctPath_reroot (L : ℕ) (β : ℝ≥0) (z : Site) :
    (∫⁻ ω, ∑' y, distinctPathTransport L z ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, distinctPathTransport L z ω x 0 ∂percolationMeasure L β := by
  classical
  apply rooted_transport
  · intro x y
    have heq : (fun ω => distinctPathTransport L z ω x y) =
        fun ω => if x+z ∈ cluster ω x then 0 else
          contactAt L ω x y * contactAt L ω y (x+z) / (cluster ω y).encard := by
      funext ω
      exact if_congr (root_label_eq ω x (x+z)) rfl rfl
    rw [heq]
    exact Measurable.ite (Bridge.measurable_cluster x (measurableSet_mem _)) measurable_const
      (((measurable_contactAt L x y).mul (measurable_contactAt L y (x+z))).div
        (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster y)))
  · intro ω x y h
    have hi : Function.Injective (fun z : Site => z + h) := add_left_injective h
    rw [distinctPathTransport, distinctPathTransport, show x+h+z = (x+z)+h by abel]
    apply if_congr
    · simp only [cluster_shiftConfig, hi.image_injective.eq_iff]
    · rfl
    · rw [contactAt_shift, contactAt_shift, cluster_size_shift]

theorem distinctPath_outgoing {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (∫⁻ ω, ∑' y, distinctPathTransport L z ω 0 y ∂percolationMeasure L β) =
    ∫⁻ ω, if cluster ω 0 = cluster ω z then 0 else
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0 ∧ B ≠ cluster ω z},
        mergeRate L (cluster ω 0) B.1 * mergeRate L B.1 (cluster ω z) ∂percolationMeasure L β := by
  classical
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hfin
  by_cases h : cluster ω 0 = cluster ω z
  · simp [distinctPathTransport, h]
  let f (B : Set Site) : ℝ≥0∞ :=
    if B ≠ cluster ω 0 ∧ B ≠ cluster ω z then
      mergeRate L (cluster ω 0) B * mergeRate L B (cluster ω z) / B.encard else 0
  have he (y : Site) : distinctPathTransport L z ω 0 y = f (cluster ω y) := by
    by_cases h₁ : cluster ω y = cluster ω 0 <;> by_cases h₂ : cluster ω y = cluster ω z <;>
      simp [f, contactAt, distinctPathTransport, h, h₁, h₂, Ne.symm]
  simp only [ite_eq_right h]
  simp_rw [he, Auxiliary45.tsum_cluster_partition]
  let U := {B : {B : Set Site // B ∈ clusters ω} | B.1 ≠ cluster ω 0 ∧ B.1 ≠ cluster ω z}
  let ein : U ≃ {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0 ∧ B ≠ cluster ω z} :=
    { toFun := fun B => ⟨B.1.1, B.1.2, B.2⟩
      invFun := fun B => ⟨⟨B.1,B.2.1⟩,B.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← ein.tsum_eq]
  change _ = ∑' B : U, mergeRate L (cluster ω 0) B.1.1 * mergeRate L B.1.1 (cluster ω z)
  rw [tsum_subtype U (fun B => mergeRate L (cluster ω 0) B.1 * mergeRate L B.1 (cluster ω z))]
  refine tsum_congr fun B => ?_
  by_cases hB : B ∈ U
  · obtain ⟨x,hx⟩ := B.2
    have h0 : (B.1.encard : ℝ≥0∞) ≠ 0 := by
      rw [← hx]
      have hp : (1 : ℕ∞) ≤ (cluster ω x).encard :=
        Set.one_le_encard_iff_nonempty.mpr ⟨x, mem_cluster_self ω x⟩
      have hp' : (1 : ℝ≥0∞) ≤ (cluster ω x).encard := by exact_mod_cast hp
      exact (zero_lt_one.trans_le hp').ne' 
    have htop : (B.1.encard : ℝ≥0∞) ≠ ⊤ := by
      rw [← hx]
      exact ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr (hfin x))
    have hc : B.1 ≠ cluster ω 0 ∧ B.1 ≠ cluster ω z := hB
    rw [indicator_of_mem hB]
    simp only [f, ite_eq_left hc, div_eq_mul_inv]
    calc
      _ = (B.1.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞)⁻¹ *
          (mergeRate L (cluster ω 0) B.1 * mergeRate L B.1 (cluster ω z)) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel h0 htop, one_mul]
  · have hc : ¬ (B.1 ≠ cluster ω 0 ∧ B.1 ≠ cluster ω z) := hB
    simp only [f, ite_eq_right hc, mul_zero, indicator_of_notMem hB]

noncomputable def exteriorDistinctPair (L : ℕ) (A : Finset Site) (u v : Site)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  open Classical in
  if u ∈ A ∨ v ∈ A ∨ cluster ω u = cluster ω v then 0
  else mergeRate L A (cluster ω u) * mergeRate L A (cluster ω v)

private theorem measurable_exteriorDistinctPair (L : ℕ) (A : Finset Site) (u v : Site) :
    Measurable (exteriorDistinctPair L A u v) := by
  classical
  exact Measurable.ite (by
      rw [show {ω : Bond → Bool | u ∈ A ∨ v ∈ A ∨ cluster ω u = cluster ω v} =
          {ω | (u ∈ A ∨ v ∈ A)} ∪ {ω | v ∈ cluster ω u} by ext ω; simp [root_label_eq, or_assoc]]
      exact (MeasurableSet.const _).union (Bridge.measurable_cluster u (measurableSet_mem v)))
    measurable_const (((Auxiliary2966.mergeRate_measurable L A).comp (Bridge.measurable_cluster u)).mul
      ((Auxiliary2966.mergeRate_measurable L A).comp (Bridge.measurable_cluster v)))

theorem distinctPath_incoming_conditional {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (∫⁻ ω, ∑' x, distinctPathTransport L z ω x 0 ∂percolationMeasure L β) =
      ∑' A : Finset Site, (percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)}) *
        ((∫⁻ ω, ∑' x, exteriorDistinctPair L A x (x+z) (closeAt A ω) ∂percolationMeasure L β) /
          (A.card : ℝ≥0∞)) := by
  classical
  let f (A : Finset Site) (ω : Bond → Bool) :=
    (∑' x, exteriorDistinctPair L A x (x+z) ω) / (A.card : ℝ≥0∞)
  have hm (A : Finset Site) : Measurable (f A) :=
    (Measurable.tsum fun x => measurable_exteriorDistinctPair L A x (x+z)).div measurable_const
  let F (ω : Bond → Bool) (B : Set Site) := finLift (fun A => f A (closeAt A ω)) B
  have hpoint (ω : Bond → Bool) (A : Finset Site) (hA : cluster ω 0 = (A : Set Site)) :
      (∑' x, distinctPathTransport L z ω x 0) = F ω (cluster ω 0) := by
    rw [hA]
    simp only [F, finLift_coe, f, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    have hcard : ((cluster ω 0).encard : ℝ≥0∞) = A.card := by
      rw [hA, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    by_cases hx : x ∈ A
    · have hcx : cluster ω x = cluster ω 0 := cluster_eq_of_mem (hA.symm ▸ hx)
      simp [distinctPathTransport, contactAt, exteriorDistinctPair, hcx, hcard, hx]
    · by_cases hv : x+z ∈ A
      · have hcv : cluster ω (x+z) = cluster ω 0 := cluster_eq_of_mem (hA.symm ▸ hv)
        simp [distinctPathTransport, contactAt, exteriorDistinctPair, hcv, hcard, hv]
      · have hx' : cluster ω x ≠ cluster ω 0 := fun h => hx (Finset.mem_coe.mp (by simpa only [h,hA] using mem_cluster_self ω x))
        have hv' : cluster ω 0 ≠ cluster ω (x+z) :=
          fun h => hv (Finset.mem_coe.mp (by simpa only [← h,hA] using mem_cluster_self ω (x+z)))
        rw [distinctPathTransport, exteriorDistinctPair,
          Auxiliary45.cluster_closeAt_eq_of_root_cluster_eq ω A hA hx,
          Auxiliary45.cluster_closeAt_eq_of_root_cluster_eq ω A hA hv]
        simp only [contactAt, hx', hv', hx, hv, false_or, ite_false, hcard]
        by_cases he : cluster ω x = cluster ω (x+z)
        · simp [he]
        · simp [he, hA, Auxiliary45.mergeRate_symm L (cluster ω x) (A : Set Site), div_eq_mul_inv]
  have he : (fun ω => ∑' x, distinctPathTransport L z ω x 0) =ᵐ[percolationMeasure L β]
      fun ω => F ω (cluster ω 0) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    exact hpoint ω (hω 0).toFinset (hω 0).coe_toFinset.symm
  rw [lintegral_congr_ae he, lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ F)]
  have hF (A : Finset Site) : Measurable fun ω => F ω (A : Set Site) := by
    simp only [F, finLift_coe]
    exact (hm A).comp (measurable_closeAt A)
  rw [lintegral_tsum fun A => ((hF A).indicator (measurableSet_cluster_eq 0 _)).aemeasurable]
  refine tsum_congr fun A => ?_
  simp only [F, finLift_coe]
  have hprod (ω : Bond → Bool) :
      {ω' | cluster ω' 0 = (A : Set Site)}.indicator (fun ω' => f A (closeAt A ω')) ω =
        f A (closeAt A ω) * {ω' | cluster ω' 0 = (A : Set Site)}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases h : cluster ω 0 = (A : Set Site) <;> simp [h]
  simp_rw [hprod]
  rw [Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0
    (fun _ hE => cluster_conditioning_indep L β A 0 hE) (f A) (hm A), mul_comm]
  simp only [f, div_eq_mul_inv]
  congr 1
  exact lintegral_mul_const _ (Measurable.tsum fun x =>
    (measurable_exteriorDistinctPair L A x (x+z)).comp (measurable_closeAt A))

def edgeBetween (A B : Set Site) (e : Edge) : Prop :=
  ∃ a : A, ∃ b : B, e = s((a : Site),(b : Site))

private theorem edgeBetween_pair (A B : Set Site) (a b : Site) :
    edgeBetween A B s(a,b) ↔ (a ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ a ∈ B) := by
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨⟨a,ha⟩,⟨b,hb⟩,rfl⟩
    · exact ⟨⟨b,hb⟩,⟨a,ha⟩,Sym2.eq_swap⟩

private theorem disjoint_of_labels_ne (ω : Bond → Bool) {x y : Site}
    (h : cluster ω x ≠ cluster ω y) : Disjoint (cluster ω x) (cluster ω y) := by
  rw [Set.disjoint_left]
  intro v hx hy
  exact h ((cluster_eq_of_mem hx).symm.trans (cluster_eq_of_mem hy))

private theorem sum_edgeBetween (L : ℕ) {A B : Set Site} (hAB : Disjoint A B) :
    (∑' e : {e : Edge // edgeBetween A B e}, (Bridge.boxKernel L e.1 : ℝ≥0∞)) =
      mergeRate L A B := by
  let f (p : A × B) : {e : Edge // edgeBetween A B e} :=
    ⟨s((p.1 : Site),(p.2 : Site)), ⟨p.1,p.2,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ he
      have h : s((a : Site),(b : Site)) = s((c : Site),(d : Site)) := congrArg Subtype.val he
      rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
      · exact (Set.disjoint_left.mp hAB a.2 (h₁.symm ▸ d.2)).elim
    · rintro ⟨e,⟨a,b,rfl⟩⟩
      exact ⟨(a,b),rfl⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq]
  change (∑' p : A × B, (Bridge.boxKernel L s((p.1 : Site),(p.2 : Site)) : ℝ≥0∞)) = _
  rw [tsum_prod (f := fun (a : A) (b : B) => (Bridge.boxKernel L s((a : Site),(b : Site)) : ℝ≥0∞))]
  simp only [mergeRate, ← ENNReal.ofReal_coe_nnreal, Bridge.coe_boxKernel_mk]

theorem edgeBetween_label (ω : Bond → Bool) (x y a b : Site) :
    edgeBetween (cluster ω x) (cluster ω y) s(a,b) ↔
      (((cluster ω x) = (cluster ω a) ∧ (cluster ω y) = (cluster ω b)) ∨ ((cluster ω x) = (cluster ω b) ∧ (cluster ω y) = (cluster ω a))) := by
  simp only [edgeBetween_pair, ← root_label_eq]

open Classical in
private theorem edgeBetween_weighted_pair (L : ℕ) (ω : Bond → Bool) (x y : Site) :
    (∑' e : Edge, if cluster ω x ≠ cluster ω y ∧ edgeBetween (cluster ω x) (cluster ω y) e
        then (Bridge.boxKernel L e : ℝ≥0∞) else 0) = contactAt L ω x y := by
  classical
  by_cases h : cluster ω x = cluster ω y
  · simp [contactAt, h]
  · simp only [contactAt, h, ite_false]
    rw [← sum_edgeBetween L (disjoint_of_labels_ne ω h)]
    change _ = ∑' e : ↥{e | edgeBetween (cluster ω x) (cluster ω y) e}, (Bridge.boxKernel L e : ℝ≥0∞)
    rw [tsum_subtype {e | edgeBetween (cluster ω x) (cluster ω y) e}
      (fun e => (Bridge.boxKernel L e : ℝ≥0∞))]
    exact tsum_congr fun e => by by_cases he : edgeBetween (cluster ω x) (cluster ω y) e <;>
      simp [he, h]

private theorem label_eq_of_mem_cluster (ω : Bond → Bool) {B : Set Site}
    (hB : B ∈ clusters ω) (x : Site) : x ∈ B ↔ cluster ω x = B := by
  obtain ⟨y,rfl⟩ := hB
  exact (root_label_eq ω y x).symm.trans eq_comm

abbrev MiddleCluster (ω : Bond → Bool) (z : Site) :=
  {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0 ∧ B ≠ cluster ω z}

private theorem chain_iff_middle (ω : Bond → Bool) (z a b c d : Site) :
    (((cluster ω a) = (cluster ω 0) ∧ (cluster ω b) = (cluster ω c) ∧ (cluster ω d) = (cluster ω z) ∧ (cluster ω b) ≠ (cluster ω 0) ∧ (cluster ω b) ≠ (cluster ω z)) ∨ ((cluster ω a) = (cluster ω 0) ∧ (cluster ω b) = (cluster ω d) ∧ (cluster ω c) = (cluster ω z) ∧ (cluster ω b) ≠ (cluster ω 0) ∧ (cluster ω b) ≠ (cluster ω z)) ∨ ((cluster ω b) = (cluster ω 0) ∧ (cluster ω a) = (cluster ω c) ∧ (cluster ω d) = (cluster ω z) ∧ (cluster ω a) ≠ (cluster ω 0) ∧ (cluster ω a) ≠ (cluster ω z)) ∨ ((cluster ω b) = (cluster ω 0) ∧ (cluster ω a) = (cluster ω d) ∧ (cluster ω c) = (cluster ω z) ∧ (cluster ω a) ≠ (cluster ω 0) ∧ (cluster ω a) ≠ (cluster ω z))) ↔
      ∃ M : MiddleCluster ω z,
        edgeBetween (cluster ω 0) M.1 s(a,b) ∧ edgeBetween M.1 (cluster ω z) s(c,d) := by
  simp only [edgeBetween_pair, ← root_label_eq ω 0, ← root_label_eq ω z]
  have hM (M : MiddleCluster ω z) (u : Site) : u ∈ M.1 ↔ cluster ω u = M.1 :=
    label_eq_of_mem_cluster ω M.2.1 u
  simp_rw [hM]
  constructor
  · rintro (⟨ha,hbc,hd,hb0,hbz⟩ | ⟨ha,hbd,hc,hb0,hbz⟩ |
      ⟨hb,hac,hd,ha0,haz⟩ | ⟨hb,had,hc,ha0,haz⟩)
    · refine ⟨⟨cluster ω b, ⟨b,rfl⟩, hb0, hbz⟩, Or.inl ⟨ha.symm,rfl⟩, Or.inl ⟨hbc.symm,hd.symm⟩⟩
    · refine ⟨⟨cluster ω b, ⟨b,rfl⟩, hb0, hbz⟩, Or.inl ⟨ha.symm,rfl⟩, Or.inr ⟨hbd.symm,hc.symm⟩⟩
    · refine ⟨⟨cluster ω a, ⟨a,rfl⟩, ha0, haz⟩, Or.inr ⟨hb.symm,rfl⟩, Or.inl ⟨hac.symm,hd.symm⟩⟩
    · refine ⟨⟨cluster ω a, ⟨a,rfl⟩, ha0, haz⟩, Or.inr ⟨hb.symm,rfl⟩, Or.inr ⟨had.symm,hc.symm⟩⟩
  · rintro ⟨M,h₁,h₂⟩
    have hn₀ := M.2.2.1
    have hnz := M.2.2.2
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> grind

private theorem middle_unique (ω : Bond → Bool) (z a b : Site) {X Y : MiddleCluster ω z}
    (hX : edgeBetween (cluster ω 0) X.1 s(a,b)) (hY : edgeBetween (cluster ω 0) Y.1 s(a,b)) :
    X = Y := by
  apply Subtype.ext
  have hX' := X.2.2.1
  have hY' := Y.2.2.1
  simp only [edgeBetween_pair, ← root_label_eq, label_eq_of_mem_cluster ω X.2.1,
    label_eq_of_mem_cluster ω Y.2.1] at hX hY
  rcases hX with hX | hX <;> rcases hY with hY | hY <;> grind

open Classical in
theorem middle_count (ω : Bond → Bool) (z a b c d : Site) :
    (∑' M : MiddleCluster ω z, if edgeBetween (cluster ω 0) M.1 s(a,b) ∧
        edgeBetween M.1 (cluster ω z) s(c,d) then (1 : ℝ≥0∞) else 0) =
      if (((cluster ω a) = (cluster ω 0) ∧ (cluster ω b) = (cluster ω c) ∧ (cluster ω d) = (cluster ω z) ∧ (cluster ω b) ≠ (cluster ω 0) ∧ (cluster ω b) ≠ (cluster ω z)) ∨ ((cluster ω a) = (cluster ω 0) ∧ (cluster ω b) = (cluster ω d) ∧ (cluster ω c) = (cluster ω z) ∧ (cluster ω b) ≠ (cluster ω 0) ∧ (cluster ω b) ≠ (cluster ω z)) ∨ ((cluster ω b) = (cluster ω 0) ∧ (cluster ω a) = (cluster ω c) ∧ (cluster ω d) = (cluster ω z) ∧ (cluster ω a) ≠ (cluster ω 0) ∧ (cluster ω a) ≠ (cluster ω z)) ∨ ((cluster ω b) = (cluster ω 0) ∧ (cluster ω a) = (cluster ω d) ∧ (cluster ω c) = (cluster ω z) ∧ (cluster ω a) ≠ (cluster ω 0) ∧ (cluster ω a) ≠ (cluster ω z)))
      then 1 else 0 := by
  by_cases h : (((cluster ω a) = (cluster ω 0) ∧ (cluster ω b) = (cluster ω c) ∧ (cluster ω d) = (cluster ω z) ∧ (cluster ω b) ≠ (cluster ω 0) ∧ (cluster ω b) ≠ (cluster ω z)) ∨ ((cluster ω a) = (cluster ω 0) ∧ (cluster ω b) = (cluster ω d) ∧ (cluster ω c) = (cluster ω z) ∧ (cluster ω b) ≠ (cluster ω 0) ∧ (cluster ω b) ≠ (cluster ω z)) ∨ ((cluster ω b) = (cluster ω 0) ∧ (cluster ω a) = (cluster ω c) ∧ (cluster ω d) = (cluster ω z) ∧ (cluster ω a) ≠ (cluster ω 0) ∧ (cluster ω a) ≠ (cluster ω z)) ∨ ((cluster ω b) = (cluster ω 0) ∧ (cluster ω a) = (cluster ω d) ∧ (cluster ω c) = (cluster ω z) ∧ (cluster ω a) ≠ (cluster ω 0) ∧ (cluster ω a) ≠ (cluster ω z)))
  · obtain ⟨M,hM⟩ := (chain_iff_middle ω z a b c d).mp h
    rw [ite_eq_left h, tsum_eq_single M]
    · exact ite_eq_left hM
    · intro N hN
      exact ite_eq_right fun h' => hN (middle_unique ω z a b h'.1 hM.1)
  · have hn (M : MiddleCluster ω z) : ¬ (edgeBetween (cluster ω 0) M.1 s(a,b) ∧
        edgeBetween M.1 (cluster ω z) s(c,d)) := fun hM =>
      h ((chain_iff_middle ω z a b c d).mpr ⟨M,hM⟩)
    simp [h, hn]

@[expose] noncomputable def chainEdges (L : ℕ) (ω : Bond → Bool) (z : Site) (e f : Edge) : ℝ≥0∞ :=
  open Classical in
  if cluster ω 0 = cluster ω z then 0 else
    (Bridge.boxKernel L e : ℝ≥0∞) * (Bridge.boxKernel L f : ℝ≥0∞) *
      ∑' M : MiddleCluster ω z, if edgeBetween (cluster ω 0) M.1 e ∧
        edgeBetween M.1 (cluster ω z) f then (1 : ℝ≥0∞) else 0

@[expose] noncomputable def repeatEdges (L : ℕ) (ω : Bond → Bool) (z : Site) (e f : Edge) : ℝ≥0∞ :=
  open Classical in
  if cluster ω 0 ≠ cluster ω z ∧ edgeBetween (cluster ω 0) (cluster ω z) e ∧
    edgeBetween (cluster ω 0) (cluster ω z) f
  then (Bridge.boxKernel L e : ℝ≥0∞) * (Bridge.boxKernel L f : ℝ≥0∞) else 0

theorem sum_repeatEdges (L : ℕ) (ω : Bond → Bool) (z : Site) :
    (∑' e : Edge, ∑' f : Edge, repeatEdges L ω z e f) = contactAt L ω 0 z ^ 2 := by
  unfold repeatEdges
  by_cases h : cluster ω 0 = cluster ω z
  · simp [h, contactAt]
  · rw [pow_two, ← edgeBetween_weighted_pair L ω 0 z, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun e => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    by_cases he : edgeBetween (cluster ω 0) (cluster ω z) e <;>
      by_cases hf : edgeBetween (cluster ω 0) (cluster ω z) f <;>
      simp [he, hf, h]

theorem sum_chainEdges (L : ℕ) (ω : Bond → Bool) (z : Site) :
    (∑' e : Edge, ∑' f : Edge, chainEdges L ω z e f) =
      if cluster ω 0 = cluster ω z then 0 else
        ∑' B : MiddleCluster ω z, mergeRate L (cluster ω 0) B.1 *
          mergeRate L B.1 (cluster ω z) := by
  classical
  by_cases h : cluster ω 0 = cluster ω z
  · simp [chainEdges, h]
  · simp only [chainEdges, h, ite_false]
    simp_rw [← ENNReal.tsum_mul_left]
    conv_lhs => arg 1; intro e; rw [tsum_comm]
    rw [tsum_comm]
    refine tsum_congr fun B => ?_
    have h₁ : Disjoint (cluster ω 0) B.1 := by
      obtain ⟨y, hy⟩ := B.2.1
      rw [← hy]
      exact disjoint_of_labels_ne ω fun h' => B.2.2.1 (hy.symm.trans h'.symm)
    have h₂ : Disjoint B.1 (cluster ω z) := by
      obtain ⟨y,hy⟩ := B.2.1
      rw [← hy]
      exact disjoint_of_labels_ne ω fun h' => B.2.2.2 (hy.symm.trans h')
    rw [← sum_edgeBetween L h₁, ← sum_edgeBetween L h₂]
    change _ = (∑' e : ↥{e | edgeBetween (cluster ω 0) B.1 e}, (Bridge.boxKernel L e : ℝ≥0∞)) *
      (∑' e : ↥{e | edgeBetween B.1 (cluster ω z) e}, (Bridge.boxKernel L e : ℝ≥0∞))
    rw [tsum_subtype {e | edgeBetween (cluster ω 0) B.1 e}
      (fun e => (Bridge.boxKernel L e : ℝ≥0∞)),
      tsum_subtype {e | edgeBetween B.1 (cluster ω z) e}
        (fun e => (Bridge.boxKernel L e : ℝ≥0∞)), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun e => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    by_cases he : edgeBetween (cluster ω 0) B.1 e <;>
      by_cases hf : edgeBetween B.1 (cluster ω z) f <;> simp [he, hf]

private theorem offCluster_label_eq (A : Finset Site) (ω : Bond → Bool) {x y : Site}
    (h : y ∈ clusterOff A ω x) : clusterOff A ω y = clusterOff A ω x := by
  have hx : x ∉ A := fun hx => by simp [clusterOff_of_mem hx] at h
  have hy : y ∉ A := Auxiliary49.not_mem_of_mem_cluster_closeAt hx (by simpa only [clusterOff_of_notMem hx] using h)
  simp only [clusterOff_of_notMem hx, clusterOff_of_notMem hy] at h ⊢
  exact cluster_eq_of_mem h

private theorem exterior_rate_resolve (L : ℕ) (A : Finset Site) (ω : Bond → Bool) (u : Site) :
    mergeRate L A (clusterOff A ω u) =
      ∑' x : {x : Site // x ∉ A}, {y | u ∈ clusterOff A ω y}.indicator
        (fun y => ENNReal.ofReal (attachWeight L A y)) x.1 := by
  classical
  rw [Auxiliary49.mergeRate_finite_left,
    tsum_subtype (clusterOff A ω u) (fun x : Site => ENNReal.ofReal (attachWeight L A x))]
  change _ = ∑' x : ↥((A : Set Site)ᶜ), _
  rw [tsum_subtype ((A : Set Site)ᶜ)
    (fun x => {y | u ∈ clusterOff A ω y}.indicator
      (fun y => ENNReal.ofReal (attachWeight L A y)) x)]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ A
  · have hn : x ∉ clusterOff A ω u := by
      by_cases hu : u ∈ A
      · simp [clusterOff_of_mem hu]
      · rw [clusterOff_of_notMem hu]
        exact fun h => Auxiliary49.not_mem_of_mem_cluster_closeAt hu h hx
    simp [hx, hn, Set.indicator_apply]
  · have he : x ∈ clusterOff A ω u ↔ u ∈ clusterOff A ω x := by
      by_cases hu : u ∈ A
      · rw [clusterOff_of_mem hu, clusterOff_of_notMem hx]
        simp only [Set.mem_empty_iff_false, false_iff]
        exact fun h => Auxiliary49.not_mem_of_mem_cluster_closeAt hx h hu
      · rw [clusterOff_of_notMem hu, clusterOff_of_notMem hx]
        exact mem_cluster_comm _ _ _
    by_cases h : u ∈ clusterOff A ω x
    · have h' := he.mpr h
      simp [Set.indicator_apply, hx, h, h']
    · have h' := mt he.mp h
      simp [Set.indicator_apply, hx, h, h']

private theorem exteriorDistinctPair_eq (L : ℕ) (A : Finset Site) (u v : Site) (ω : Bond → Bool) :
    exteriorDistinctPair L A u v (closeAt A ω) =
      if clusterOff A ω u = clusterOff A ω v then 0
      else mergeRate L A (clusterOff A ω u) * mergeRate L A (clusterOff A ω v) := by
  classical
  by_cases hu : u ∈ A
  · simp [exteriorDistinctPair, hu, clusterOff_of_mem hu, mergeRate]
  · by_cases hv : v ∈ A
    · simp [exteriorDistinctPair, hv, clusterOff_of_mem hv, mergeRate]
    · simp [exteriorDistinctPair, hu, hv, clusterOff_of_notMem hu, clusterOff_of_notMem hv]

private def distinctExteriorEvent (A : Finset Site) (x y u v : Site) : Set (Bond → Bool) :=
  {ω | u ∈ clusterOff A ω x ∧ v ∈ clusterOff A ω y ∧ clusterOff A ω x ≠ clusterOff A ω y}

private theorem measurable_distinctExteriorEvent (A : Finset Site) (x y u v : Site) :
    MeasurableSet (distinctExteriorEvent A x y u v) :=
  by
    convert Auxiliary47.measurable_joint_tuples (k := 1) (l := 1) A x y (fun _ => u) (fun _ => v) using 1
    ext ω
    simp [distinctExteriorEvent]

private theorem exteriorDistinctPair_expand (L : ℕ) (A : Finset Site) (u v : Site)
    (ω : Bond → Bool) :
    exteriorDistinctPair L A u v (closeAt A ω) =
      ∑' x : {x : Site // x ∉ A}, ∑' y : {y : Site // y ∉ A},
        (distinctExteriorEvent A x y u v).indicator
          (fun _ => ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y)) ω := by
  classical
  simp only [exteriorDistinctPair_eq, exterior_rate_resolve]
  by_cases h : clusterOff A ω u = clusterOff A ω v
  · rw [ite_eq_left h]
    symm
    refine (tsum_congr fun x => (tsum_congr fun y => ?_).trans tsum_zero).trans tsum_zero
    apply indicator_of_notMem
    rintro ⟨hx,hy,hxy⟩
    exact hxy ((offCluster_label_eq A ω hx).symm.trans (h.trans (offCluster_label_eq A ω hy)))
  · rw [ite_eq_right h]
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => tsum_congr fun y => ?_
    by_cases hx : u ∈ clusterOff A ω x
    · by_cases hy : v ∈ clusterOff A ω y
      · have hxy : clusterOff A ω x ≠ clusterOff A ω y := fun he =>
          h ((offCluster_label_eq A ω hx).trans (he.trans (offCluster_label_eq A ω hy).symm))
        have hp : ω ∈ distinctExteriorEvent A x y u v := ⟨hx,hy,hxy⟩
        simp [Set.indicator_of_mem, hx, hy, hp]
      · have hp : ω ∉ distinctExteriorEvent A x y u v := fun hp => hy hp.2.1
        simp [Set.indicator_of_notMem, hy, hp]
    · have hp : ω ∉ distinctExteriorEvent A x y u v := fun hp => hx hp.1
      simp [Set.indicator_of_notMem, hx, hp]

private theorem exteriorDistinctPair_expectation (L : ℕ) (β : ℝ≥0) (A : Finset Site) (z : Site) :
    (∫⁻ ω, ∑' u, exteriorDistinctPair L A u (u+z) (closeAt A ω) ∂percolationMeasure L β) =
      ∑' x : {x : Site // x ∉ A}, ∑' y : {y : Site // y ∉ A},
        ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y) *
          ∑' u, percolationMeasure L β (distinctExteriorEvent A x y u (u+z)) := by
  simp_rw [exteriorDistinctPair_expand]
  have hm (u : Site) (x y : {x : Site // x ∉ A}) :
      AEMeasurable ((distinctExteriorEvent A x y u (u+z)).indicator
        (fun _ => ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L A y)))
        (percolationMeasure L β) :=
    (measurable_const.indicator (measurable_distinctExteriorEvent A x y u (u+z))).aemeasurable
  rw [lintegral_tsum fun _ => AEMeasurable.tsum fun _ => AEMeasurable.tsum fun _ => hm _ _ _]
  simp_rw [lintegral_tsum (fun x => AEMeasurable.tsum fun y => hm _ x y),
    lintegral_tsum (fun y => hm _ _ y), lintegral_indicator_const (measurable_distinctExteriorEvent ..)]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left]

theorem exteriorDistinctPair_add_deficit {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (z : Site) :
    (∫⁻ ω, ∑' u, exteriorDistinctPair L A u (u+z) (closeAt A ω) ∂percolationMeasure L β) +
      ENNReal.ofReal (∑' x : {x : Site // x ∉ A}, ∑' y : {y : Site // y ∉ A},
        attachWeight L A x * attachWeight L A y *
          ∑' u, vertexDeficit L β A x u y (u+z)) =
      ∑' u, attachMeasure L β A u * attachMeasure L β A (u+z) := by
  classical
  let X := {x : Site // x ∉ A}
  let w (x : X) := ENNReal.ofReal (attachWeight L A x)
  let τ (x : X) (u : Site) := twoPointOff L β A x u
  let j (x y : X) (u : Site) := percolationMeasure L β (distinctExteriorEvent A x y u (u+z))
  let D (x y : X) (u : Site) := vertexDeficit L β A x u y (u+z)
  have hD (x y : X) (u : Site) : j x y u + ENNReal.ofReal (D x y u) = τ x u * τ y (u+z) := by
    have hj : j x y u ≠ ⊤ := measure_ne_top _ _
    have hp : τ x u * τ y (u+z) ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hj, ENNReal.ofReal_ne_top⟩),
      ← ENNReal.ofReal_toReal hp]
    congr 1
    rw [ENNReal.toReal_add hj ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Auxiliary47.vertexDeficit_nonneg L β A x u y (u+z))]
    have h := Auxiliary47.displacement_term_eq_vertexDeficit L β A x y u z
    change (τ x u * τ y (u+z)).toReal - (j x y u).toReal = D x y u at h
    linarith
  have hDs (x y : X) : Summable (D x y) := by
    have h := ((Auxiliary47.displacement_deficit_mass hβ A x y).1.prod_factor z)
    simpa only [D, Auxiliary47.displacement_term_eq_vertexDeficit] using h
  have hn (x y : X) : 0 ≤ attachWeight L A x * attachWeight L A y * ∑' u, D x y u :=
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y))
      (tsum_nonneg fun _ => Auxiliary47.vertexDeficit_nonneg L β A _ _ _ _)
  let S := Auxiliary47.attachCandidatesOff L A
  have hq : ENNReal.ofReal (∑' x : X, ∑' y : X,
      attachWeight L A x * attachWeight L A y * ∑' u, D x y u) =
      ∑' x : X, ∑' y : X, w x * w y * ∑' u, ENNReal.ofReal (D x y u) := by
    rw [Auxiliary47.double_tsum_eq_finite S _ (fun x hx _ => by simp [Auxiliary47.attachWeight_zero_of_notMem_off L A x hx])
      (fun y hy _ => by simp [Auxiliary47.attachWeight_zero_of_notMem_off L A y hy]), ENNReal.ofReal_sum_of_nonneg]
    · rw [tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => hn x y), tsum_eq_sum (s := S)]
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y)),
            ENNReal.ofReal_mul (attachWeight_nonneg L A x), ENNReal.ofReal_tsum_of_nonneg
              (fun u => Auxiliary47.vertexDeficit_nonneg L β A x u y (u+z)) (hDs x y)]
        · intro y hy
          simp [w, Auxiliary47.attachWeight_zero_of_notMem_off L A y hy]
      · intro x hx
        simp [w, Auxiliary47.attachWeight_zero_of_notMem_off L A x hx]
    · exact fun x _ => Finset.sum_nonneg fun y _ => hn x y
  rw [exteriorDistinctPair_expectation, hq]
  change (∑' x : X, ∑' y : X, w x * w y * ∑' u, j x y u) +
    (∑' x : X, ∑' y : X, w x * w y * ∑' u, ENNReal.ofReal (D x y u)) = _
  unfold attachMeasure
  conv_rhs =>
    arg 1
    intro u
    rw [← ENNReal.tsum_mul_right]
    arg 1
    intro x
    rw [← ENNReal.tsum_mul_left]
  conv_rhs => rw [tsum_comm]
  change (∑' x : X, ∑' y : X, w x * w y * ∑' u, j x y u) +
    (∑' x : X, ∑' y : X, w x * w y * ∑' u, ENNReal.ofReal (D x y u)) =
      ∑' x : X, ∑' u, ∑' y : X, (w x * τ x u) * (w y * τ y (u+z))
  rw [← tsum_add]
  refine tsum_congr fun x => ?_
  rw [tsum_comm (f := fun (u : Site) (y : X) => (w x * τ x u) * (w y * τ y (u+z))), ← tsum_add]
  refine tsum_congr fun y => ?_
  rw [← mul_add, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [hD]
  ac_rfl

end Z6.Auxiliary1217
