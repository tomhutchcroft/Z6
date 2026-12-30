module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.EntryStanding
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux3
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux9

/-!
# The labelled clock identity in the free box

`Aux3` reduces the statement to the identity `dmu = rawDrift` at each positive intensity. The
first summand of `dmu` (the opening sum of the outer average) is `Aux6`: internal openings, `a_β
μ(Nψ)` and the domain loss. The second summand (the average of the deficit derivative) is the
identity (P3) below: by `Aux7` to `Aux9` the deficit derivative splits into the merger of the two
root clusters, the attachment terms at both roots and the appended-cluster terms, and switching
the appended bond turns each appended-cluster term into `a_β μ(∑_(j<N) ψ(j))`.
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Z6.TreeWitnesses (Site)

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open PercLib.Probability.FiniteProfile

theorem p3_cl_not_mem {box F : Finset Site} {ω : Bond → Bool} {z w : Site}
    (hw : w ∈ p3_cl box F ω z) : w ∉ F := by
  have h := (p3_mem_cl.1 hw).2
  exact p3_not_mem_of_cluster h.1 h.2

open Classical in
/-- Sums over the sites off `F ∪ A` grouped by their clusters off `F`. -/
theorem p3_fiber (box F : Finset Site) (η : boxBonds box → Bool) (A : Finset Site)
    (hA : ∀ z ∈ box \ F, z ∈ A ↔ p3_cl box F (ext box η) z = A) (h : Site → ℂ)
    (g : Finset Site → ℂ) :
    ∑ z ∈ (box \ F) \ A, h z * g (p3_cl box F (ext box η) z) =
      ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
          (C : Set Site) ∈ clustersOff F (ext box η) ∧ (C : Set Site) ≠ (A : Set Site)),
        (∑ z ∈ C, h z) * g C := by
  set cl := p3_cl box F (ext box η) with hcl
  have hcoe : ∀ z ∈ box, z ∉ F → (cl z : Set Site) = cluster (closeAt F (ext box η)) z :=
    fun z hz hzF => by rw [hcl, p3_coe_cl η hz, p3_clusterOff_of_not_mem hzF]
  have himg : ((box \ F) \ A).image cl = box.powerset.filter (fun C : Finset Site =>
      (C : Set Site) ∈ clustersOff F (ext box η) ∧ (C : Set Site) ≠ (A : Set Site)) := by
    ext C
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz1, hzA⟩ := Finset.mem_sdiff.1 hz
      obtain ⟨hzb, hzF⟩ := Finset.mem_sdiff.1 hz1
      exact ⟨p3_cl_subset _ _ _ _, ⟨z, hzF, hcoe z hzb hzF⟩,
        fun h' => hzA ((hA z hz1).2 (Finset.coe_injective h'))⟩
    · rintro ⟨hCb, ⟨z, hzF, hCz⟩, hCA⟩
      have hzC : z ∈ C := by
        rw [← Finset.mem_coe, hCz]
        exact mem_cluster_self _ z
      have hzb : z ∈ box := hCb hzC
      have hcz : cl z = C := Finset.coe_injective (by rw [hcoe z hzb hzF, hCz])
      refine ⟨z, Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hzb, hzF⟩, fun hzA => hCA ?_⟩, hcz⟩
      rw [← hcz, (hA z (Finset.mem_sdiff.2 ⟨hzb, hzF⟩)).1 hzA]
  have hfib : ∀ z ∈ (box \ F) \ A, ((box \ F) \ A).filter (fun z' => cl z' = cl z) = cl z := by
    intro z hz
    obtain ⟨hz1, hzA⟩ := Finset.mem_sdiff.1 hz
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hwb, hwF⟩, -⟩, h'⟩
      rw [← h']
      exact p3_mem_cl_self _ hwb hwF
    · intro hw
      have hw' : cl w = cl z := p3_cl_eq_of_mem hw
      have hwb : w ∈ box := p3_cl_subset _ _ _ _ hw
      have hwF : w ∉ F := p3_cl_not_mem hw
      refine ⟨⟨⟨hwb, hwF⟩, fun hwA => hzA ((hA z hz1).2 ?_)⟩, hw'⟩
      rw [← hw']
      exact (hA w (Finset.mem_sdiff.2 ⟨hwb, hwF⟩)).1 hwA
  rw [← himg, ← Finset.sum_fiberwise_of_maps_to (g := cl) (t := ((box \ F) \ A).image cl)
    (fun z hz => Finset.mem_image_of_mem _ hz)]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hC
  rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.1 hw).2]), hfib z hz,
    Finset.sum_mul]

theorem p3_hA {box F : Finset Site} (η : boxBonds box → Bool) {x : Site} :
    ∀ z ∈ box \ F, z ∈ p3_cl box F (ext box η) x ↔
      p3_cl box F (ext box η) z = p3_cl box F (ext box η) x := fun _ hz =>
  ⟨p3_cl_eq_of_mem, fun h => h ▸ p3_mem_cl_self _ (Finset.mem_sdiff.1 hz).1
    (Finset.mem_sdiff.1 hz).2⟩

theorem p3_sum_att (L : ℕ) (A C : Finset Site) :
    ∑ z ∈ C, (attachWeight L A z : ℂ) = ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) := by
  rw [mergeRate_toReal, Finset.sum_comm]
  unfold attachWeight
  push_cast
  rfl

open Classical in

theorem p3_AX_conv (L : ℕ) (box : Finset Site) (t : ℝ) (F : Finset Site) (f : Site → ℂ)
    {x : Site} (hx : x ∈ box) (y : Site) :
    p3_AXi L box t f F x y = Ex L box t fun ω' => finLift (fun A =>
      ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
          (C : Set Site) ∈ clustersOff F ω' ∧ (C : Set Site) ≠ (A : Set Site)),
        ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) *
          ∑ w ∈ C, ∑ y' ∈ box,
            f (y' - w) * ((tauF (PR L box t) F y y' - tauF (PR L box t) (F ∪ A) y y' : ℝ) : ℂ))
      (clusterOff F ω' x) := by
  unfold p3_AXi
  refine p3_Ex_congr L box t fun η => ?_
  rw [← p3_coe_cl η hx, finLift_coe, p3_fiber box F η _ (p3_hA η)
    (fun z => (attachWeight L (p3_cl box F (ext box η) x) z : ℂ))
    (fun C => p3_T box (PR L box t) f y C F (F ∪ p3_cl box F (ext box η) x))]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [p3_sum_att]
  rfl

theorem p3_interaction_neg (L : ℕ) (x : Site) : interaction L (-x) = interaction L x := by
  simp only [interaction, ne_eq, neg_eq_zero, Pi.neg_apply, abs_neg]

theorem p3_att_neg (L : ℕ) (A : Finset Site) (b : Site) :
    ∑ x ∈ A, (interaction L (x - b) : ℂ) = (attachWeight L A b : ℂ) := by
  unfold attachWeight
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← p3_interaction_neg, neg_sub]

open Classical in
/-- The second-root sum of the merger indicator: `K_y^(F ∪ K_x)` contains `z` and `y'` exactly
when `y` and `y'` lie in `K_z^F`. -/
theorem p3_ysum (L : ℕ) (box F : Finset Site) (η : boxBonds box → Bool) {x z : Site}
    (hx : x ∈ box) (hz : z ∈ (box \ F) \ p3_cl box F (ext box η) x) (c y' : Site) :
    ∑ y ∈ box \ F, (interaction L (y - c) : ℂ) *
        (if z ∈ p3_cl box (F ∪ p3_cl box F (ext box η) x) (ext box η) y ∧
            y' ∈ p3_cl box (F ∪ p3_cl box F (ext box η) x) (ext box η) y then 1 else 0) =
      (if y' ∈ p3_cl box F (ext box η) z then 1 else 0) *
        (attachWeight L (p3_cl box F (ext box η) z) c : ℂ) := by
  set ω := ext box η
  set A := p3_cl box F ω x with hAdef
  have hA : clusterOff F ω x = (A : Set Site) := (p3_coe_cl η hx).symm
  obtain ⟨hz1, hzA⟩ := Finset.mem_sdiff.1 hz
  obtain ⟨hzb, hzF⟩ := Finset.mem_sdiff.1 hz1
  have hterm : ∀ y ∈ box \ F,
      (if z ∈ p3_cl box (F ∪ A) ω y ∧ y' ∈ p3_cl box (F ∪ A) ω y then (1 : ℂ) else 0) =
        if y ∈ p3_cl box F ω z ∧ y' ∈ p3_cl box F ω z then 1 else 0 := by
    intro y hy
    obtain ⟨hyb, -⟩ := Finset.mem_sdiff.1 hy
    by_cases hyA : y ∈ A
    · rw [p3_cl_union_mem box hyA]
      have hn : y ∉ p3_cl box F ω z := fun h => hzA (by
        have h1 : p3_cl box F ω y = p3_cl box F ω z := p3_cl_eq_of_mem h
        have h2 : p3_cl box F ω y = A := p3_cl_eq_of_mem hyA
        rw [← h2, h1]
        exact p3_mem_cl_self ω hzb hzF)
      simp [hn]
    · rw [p3_cl_union box hA hyA]
      by_cases hyz : y ∈ p3_cl box F ω z
      · rw [p3_cl_eq_of_mem hyz]
        simp [hyz, p3_mem_cl_self ω hzb hzF]
      · have hn : z ∉ p3_cl box F ω y := fun h => hyz ((p3_mem_cl_comm hyb hzb).1 h)
        simp [hn, hyz]
  rw [Finset.sum_congr rfl fun y hy => by rw [hterm y hy]]
  have hsub : p3_cl box F ω z ⊆ box \ F := fun w hw =>
    Finset.mem_sdiff.2 ⟨p3_cl_subset _ _ _ _ hw, p3_cl_not_mem hw⟩
  by_cases hy' : y' ∈ p3_cl box F ω z
  · simp only [hy', and_true, ite_true, one_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, p3_att_neg]
  · simp [hy']

theorem p3_swap4 {α β γ δ : Type*} (Y : Finset α) (Z : Finset β) (X : Finset γ)
    (W : Finset δ) (J : α → ℂ) (a : β → ℂ) (g : γ → δ → ℂ) (I : β → δ → α → ℂ) :
    ∑ y ∈ Y, J y * ∑ z ∈ Z, a z * ∑ x' ∈ X, ∑ y' ∈ W, g x' y' * I z y' y =
      ∑ z ∈ Z, a z * ∑ x' ∈ X, ∑ y' ∈ W, g x' y' * ∑ y ∈ Y, J y * I z y' y := by
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x' _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y' _ => ?_)
  exact Finset.sum_congr rfl fun y _ => by ring

theorem p3_sum_ind_mul {C B : Finset Site} (hC : C ⊆ B) (g : Site → ℂ) (a : ℂ) :
    open Classical in
    ∑ y' ∈ B, g y' * ((if y' ∈ C then 1 else 0) * a) = a * ∑ y' ∈ C, g y' := by
  classical
  calc _ = ∑ y' ∈ B, if y' ∈ C then a * g y' else 0 :=
        Finset.sum_congr rfl fun y' _ => by split_ifs <;> ring
    _ = _ := by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hC, Finset.mul_sum]

theorem p3_Ex_sum2 (L : ℕ) (box : Finset Site) (t : ℝ) {ι κ : Type*} (S : Finset ι)
    (T : Finset κ) (Φ : ι → κ → (Bond → Bool) → ℂ) :
    Ex L box t (fun ω => ∑ i ∈ S, ∑ j ∈ T, Φ i j ω) = ∑ i ∈ S, ∑ j ∈ T, Ex L box t (Φ i j) := by
  rw [p3_Ex_sum]
  exact Finset.sum_congr rfl fun i _ => p3_Ex_sum L box t T (Φ i)

theorem p3_clustersOff_ne {F A : Finset Site} {ω : Bond → Bool}
    (h : (A : Set Site) ∈ clustersOff F ω) : (A : Set Site) ≠ ((∅ : Finset Site) : Set Site) := by
  obtain ⟨z, -, hz⟩ := h
  intro h'
  have hzA : z ∈ (A : Set Site) := by
    rw [hz]
    exact mem_cluster_self _ z
  rw [h'] at hzA
  exact Finset.notMem_empty z hzA

open Classical in
theorem p3_SR_conv (L : ℕ) (box : Finset Site) (t : ℝ) (F : Finset Site) (f : Site → ℂ)
    (b c : Site) :
    p3_d L box F (p3_SRi L box t f F) b c =
      ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
        (PR L box t {ω' | (A : Set Site) ∈ clustersOff F ω' ∧
            (A' : Set Site) ∈ clustersOff F ω'} *
          attachWeight L A b * attachWeight L A' c *
            (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
          ∑ x' ∈ A, ∑ y' ∈ A', f (y' - x') := by
  have hR : ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
      (PR L box t {ω' | (A : Set Site) ∈ clustersOff F ω' ∧
          (A' : Set Site) ∈ clustersOff F ω'} *
        attachWeight L A b * attachWeight L A' c *
          (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
        ∑ x' ∈ A, ∑ y' ∈ A', f (y' - x') =
      Ex L box t (fun ω => ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
        ((attachWeight L A b * attachWeight L A' c *
          (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
            ∑ x' ∈ A, ∑ y' ∈ A', f (y' - x')) *
          (if (A : Set Site) ∈ clustersOff F ω ∧
            (A' : Set Site) ∈ clustersOff F ω then 1 else 0)) := by
    have hPR : ∀ A A' : Finset Site, Ex L box t (fun ω =>
        if (A : Set Site) ∈ clustersOff F ω ∧ (A' : Set Site) ∈ clustersOff F ω then (1 : ℂ)
        else 0) = (PR L box t {ω' | (A : Set Site) ∈ clustersOff F ω' ∧
          (A' : Set Site) ∈ clustersOff F ω'} : ℂ) := by
      intro A A'
      unfold PR Ex
      push_cast
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases h : (A : Set Site) ∈ clustersOff F (ext box η) ∧
        (A' : Set Site) ∈ clustersOff F (ext box η)
      · simp [h]
      · simp only [h, ite_false, mul_zero]
        rw [itF (show ext box η ∉ {ω' | (A : Set Site) ∈ clustersOff F ω' ∧
          (A' : Set Site) ∈ clustersOff F ω'} from h)]
        simp
    symm
    rw [p3_Ex_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [p3_Ex_sum]
    refine Finset.sum_congr rfl fun A' _ => ?_
    rw [p3_Ex_mul, hPR]
    push_cast
    ring
  rw [hR]
  unfold p3_d p3_SRi
  simp only [← p3_Ex_mul]
  rw [← p3_Ex_sum2]
  refine p3_Ex_congr L box t fun η => ?_
  have hx : ∀ x ∈ box \ F, ∑ y ∈ box \ F,
      (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
        ∑ z ∈ (box \ F) \ p3_cl box F (ext box η) x, (attachWeight L (p3_cl box F (ext box η) x) z : ℂ) *
          ∑ x' ∈ p3_cl box F (ext box η) x, ∑ y' ∈ box, f (y' - x') *
            (if z ∈ p3_cl box (F ∪ p3_cl box F (ext box η) x) (ext box η) y ∧
              y' ∈ p3_cl box (F ∪ p3_cl box F (ext box η) x) (ext box η) y then 1 else 0) =
      (interaction L (x - b) : ℂ) * ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
          (C : Set Site) ∈ clustersOff F (ext box η) ∧
            (C : Set Site) ≠ (p3_cl box F (ext box η) x : Set Site)),
        ((mergeRate L (p3_cl box F (ext box η) x : Set Site) (C : Set Site)).toReal : ℂ) *
          ((attachWeight L C c : ℂ) * ∑ x' ∈ p3_cl box F (ext box η) x, ∑ y' ∈ C, f (y' - x')) := by
    intro x hxF
    have hxb := (Finset.mem_sdiff.1 hxF).1
    calc _ = (interaction L (x - b) : ℂ) * ∑ y ∈ box \ F, (interaction L (y - c) : ℂ) *
          ∑ z ∈ (box \ F) \ p3_cl box F (ext box η) x, (attachWeight L (p3_cl box F (ext box η) x) z : ℂ) *
            ∑ x' ∈ p3_cl box F (ext box η) x, ∑ y' ∈ box, f (y' - x') *
              (if z ∈ p3_cl box (F ∪ p3_cl box F (ext box η) x) (ext box η) y ∧
                y' ∈ p3_cl box (F ∪ p3_cl box F (ext box η) x) (ext box η) y then 1 else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = (interaction L (x - b) : ℂ) * ∑ z ∈ (box \ F) \ p3_cl box F (ext box η) x,
          (attachWeight L (p3_cl box F (ext box η) x) z : ℂ) *
            ((attachWeight L (p3_cl box F (ext box η) z) c : ℂ) *
              ∑ x' ∈ p3_cl box F (ext box η) x, ∑ y' ∈ p3_cl box F (ext box η) z, f (y' - x')) := by
          rw [p3_swap4]
          congr 1
          refine Finset.sum_congr rfl fun z hz => ?_
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_congr rfl fun y' _ => by rw [p3_ysum L box F η hxb hz c y'],
            p3_sum_ind_mul (p3_cl_subset _ _ _ _)]
      _ = _ := by
          rw [p3_fiber box F η _ (p3_hA η) (fun z => (attachWeight L (p3_cl box F (ext box η) x) z : ℂ))
            (fun C => (attachWeight L C c : ℂ) *
              ∑ x' ∈ p3_cl box F (ext box η) x, ∑ y' ∈ C, f (y' - x'))]
          simp only [p3_sum_att]
  rw [Finset.sum_congr rfl hx]
  have h0 : ∀ z ∈ box \ F, z ∈ (∅ : Finset Site) ↔ p3_cl box F (ext box η) z = ∅ := fun z hz =>
    ⟨fun h => absurd h (Finset.notMem_empty z), fun h => by
      have h1 := p3_mem_cl_self (ext box η) (Finset.mem_sdiff.1 hz).1 (Finset.mem_sdiff.1 hz).2
      rw [h] at h1
      exact h1⟩
  rw [← Finset.sdiff_empty (s := box \ F), p3_fiber box F η ∅ h0
    (fun x => (interaction L (x - b) : ℂ))
    (fun A => ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
          (C : Set Site) ∈ clustersOff F (ext box η) ∧ (C : Set Site) ≠ (A : Set Site)),
        ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) *
          ((attachWeight L C c : ℂ) * ∑ x' ∈ A, ∑ y' ∈ C, f (y' - x'))), Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [p3_att_neg]
  by_cases hA : (A : Set Site) ∈ clustersOff F (ext box η)
  · rw [itT ⟨hA, p3_clustersOff_ne hA⟩, Finset.sum_filter, Finset.mul_sum,
      ← Finset.filter_ne' box.powerset A, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A' _ => ?_
    by_cases hA' : (A' : Set Site) ∈ clustersOff F (ext box η)
    · by_cases hAA : A' ≠ A
      · rw [itT ⟨hA', fun h => hAA (Finset.coe_injective h)⟩, itT hAA,
          itT (show (A : Set Site) ∈ clustersOff F (ext box η) ∧
            (A' : Set Site) ∈ clustersOff F (ext box η) from ⟨hA, hA'⟩)]
        push_cast
        ring
      · rw [itF (fun h => hAA fun h' => h.2 (congrArg _ h')), itF hAA, mul_zero]
    · rw [itF (fun h => hA' h.1), mul_zero]
      by_cases hAA : A' ≠ A
      · rw [itT hAA, itF (fun h : _ ∧ _ => hA' h.2), mul_zero]
      · rw [itF hAA]
  · rw [itF (fun h => hA h.1)]
    refine (Finset.sum_eq_zero fun A' _ => ?_).symm
    rw [itF (fun h : _ ∧ _ => hA h.1), mul_zero]

/-! ### Symmetry and the bracket algebra -/

theorem p3_DF_symm (Pf : Set (Bond → Bool) → ℝ) (U : Finset Site) {x y : Site} (hx : x ∉ U)
    (hy : y ∉ U) (x' y' : Site) : DF Pf U y y' x x' = DF Pf U x x' y y' := by
  unfold DF disjEv
  have hs : {ω | y' ∈ clusterOff U ω y ∧ x' ∈ clusterOff U ω x ∧ x ∉ clusterOff U ω y} =
      {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, p3_clusterOff_of_not_mem hx, p3_clusterOff_of_not_mem hy]
    rw [mem_cluster_comm (closeAt U ω) y x]
    tauto
  rw [hs]
  ring

theorem p3_gF_symm (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (U : Finset Site)
    (f : Site → ℂ) (b c : Site) :
    gF L box Pf U (fun d => f (-d)) b c = gF L box Pf U f c b := by
  unfold gF
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx => ?_
  rw [mul_comm (interaction L (x - b) : ℂ)]
  congr 1
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  show f (-(y' - x')) * _ = _
  rw [neg_sub, p3_DF_symm Pf U (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hy).2]

theorem p3_swapObs (ω : Bond → Bool) (F : Finset Site) (ψ : ℕ → ℂ) (X : Site → Site → ℂ) :
    ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * X c b =
      ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * X b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
    rw [p3_pivDist_comm]

theorem p3_labObs_symm (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ)
    (f : Site → ℂ) (ψ : ℕ → ℂ) :
    labObs L box Pf (fun d => f (-d)) ψ = labObs L box Pf f ψ := by
  funext ω F
  unfold labObs
  simp only [p3_gF_symm]
  exact p3_swapObs ω F ψ (fun b c => gF L box Pf F f b c)

theorem p3_bracket_add (L : ℕ) (box : Finset Site) (t : ℝ)
    (Ψ₁ Ψ₂ : (Bond → Bool) → Finset Site → ℂ) :
    bracketF box (Ex L box t) (fun ω F => Ψ₁ ω F + Ψ₂ ω F) =
      bracketF box (Ex L box t) Ψ₁ + bracketF box (Ex L box t) Ψ₂ := by
  unfold bracketF rootObs
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← p3_Ex_add]
  refine congrArg (Ex L box t) (funext fun ω => ?_)
  unfold finLift
  split_ifs <;> simp [add_div]

theorem p3_bracket_mul (L : ℕ) (box : Finset Site) (t : ℝ) (a : ℂ)
    (Ψ : (Bond → Bool) → Finset Site → ℂ) :
    bracketF box (Ex L box t) (fun ω F => a * Ψ ω F) = a * bracketF box (Ex L box t) Ψ := by
  unfold bracketF rootObs Ex finLift
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun η _ => ?_
  split_ifs <;> ring

theorem p3_bracket_congr {box : Finset Site} {Ef : ((Bond → Bool) → ℂ) → ℂ}
    {Ψ₁ Ψ₂ : (Bond → Bool) → Finset Site → ℂ} (h : ∀ ω F, Ψ₁ ω F = Ψ₂ ω F) :
    bracketF box Ef Ψ₁ = bracketF box Ef Ψ₂ := by
  rw [show Ψ₁ = Ψ₂ from funext fun ω => funext fun F => h ω F]

/-! ### The identity (P3) -/

open Classical in

def p3_srcObs (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (ω : Bond → Bool) (F : Finset Site) : ℂ :=
  ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
    ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
      (Pf {ω' | (A : Set Site) ∈ clustersOff F ω' ∧ (A' : Set Site) ∈ clustersOff F ω'} *
        attachWeight L A b * attachWeight L A' c *
          (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
        ∑ x' ∈ A, ∑ y' ∈ A', f (y' - x')

open Classical in

def p3_attObs (L : ℕ) (box : Finset Site) (Ef : ((Bond → Bool) → ℂ) → ℂ)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) (ω : Bond → Bool)
    (F : Finset Site) : ℂ :=
  ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
    ∑ x ∈ box \ F, ∑ y ∈ box \ F,
      (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
        Ef fun ω' => finLift (fun A =>
          ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
              (C : Set Site) ∈ clustersOff F ω' ∧ (C : Set Site) ≠ (A : Set Site)),
            ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) *
              ∑ w ∈ C, ∑ y' ∈ box,
                f (y' - w) * ((tauF Pf F y y' - tauF Pf (F ∪ A) y y' : ℝ) : ℂ))
          (clusterOff F ω' x)

/-- (P3): the average of the deficit derivative is the merger source, the two attachment terms and the
clock term `2 a_β μ(∑_(j<N) ψ(j))`. -/
theorem p3_identity (L : ℕ) (box : Finset Site) {β : ℝ≥0} (hβ : 0 < β) (f : Site → ℂ)
    (ψ : ℕ → ℂ) :
    (box.card : ℂ)⁻¹ * ∑ r ∈ box, ∑ η, (weight (prof L box β) η : ℂ) *
        rootObs (labObs' L box (PR L box β) (PR' L box β) f ψ) r (ext box η) =
      bracketF box (Ex L box β) (p3_srcObs L box (PR L box β) f ψ) +
        bracketF box (Ex L box β) (p3_attObs L box (Ex L box β) (PR L box β) f ψ) +
        bracketF box (Ex L box β)
          (p3_attObs L box (Ex L box β) (PR L box β) (fun d => f (-d)) ψ) +
        2 * ((switchingFactor L β : ℂ) * bracketF box (Ex L box β)
          (labObs L box (PR L box β) f (fun N => ∑ j ∈ Finset.range N, ψ j))) := by
  set t : ℝ := (β : ℝ) with ht
  have hL : (box.card : ℂ)⁻¹ * ∑ r ∈ box, ∑ η, (weight (prof L box β) η : ℂ) *
      rootObs (labObs' L box (PR L box β) (PR' L box β) f ψ) r (ext box η) =
      bracketF box (Ex L box t) (labObs' L box (PR L box t) (PR' L box t) f ψ) := rfl
  have hsplit : ∀ ω F, labObs' L box (PR L box t) (PR' L box t) f ψ ω F =
      (∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * p3_d L box F (p3_SRi L box t f F) b c) +
      (∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * p3_d L box F (p3_AXi L box t f F) b c) +
      (∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        p3_d L box F (p3_AXi L box t (fun d => f (-d)) F) b c) +
      ((∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * p3_RG L box t (PR L box t) f F b c) +
      (∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        p3_RG L box t (PR L box t) (fun d => f (-d)) F b c)) := by
    intro ω F
    rw [← p3_swapObs ω F ψ (fun b c => p3_d L box F (p3_AXi L box t (fun d => f (-d)) F) b c),
      ← p3_swapObs ω F ψ (fun b c => p3_RG L box t (PR L box t) (fun d => f (-d)) F b c)]
    unfold labObs'
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [p3_gF'_split, ← p3_RX, ← p3_RX]
    unfold p3_d
    ring
  rw [hL, p3_bracket_congr hsplit, p3_bracket_add, p3_bracket_add, p3_bracket_add,
    p3_bracket_add, p3_RG_bracket L box hβ, p3_RG_bracket L box hβ, p3_labObs_symm]
  have hS : bracketF box (Ex L box t) (fun ω F => ∑ b ∈ F, ∑ c ∈ F,
      ψ (pivotalDist ω b c) * p3_d L box F (p3_SRi L box t f F) b c) =
      bracketF box (Ex L box t) (p3_srcObs L box (PR L box t) f ψ) :=
    p3_bracket_congr fun ω F => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
      fun c _ => by rw [p3_SR_conv]
  have hA : ∀ g : Site → ℂ, bracketF box (Ex L box t) (fun ω F => ∑ b ∈ F, ∑ c ∈ F,
      ψ (pivotalDist ω b c) * p3_d L box F (p3_AXi L box t g F) b c) =
      bracketF box (Ex L box t) (p3_attObs L box (Ex L box t) (PR L box t) g ψ) := fun g =>
    p3_bracket_congr fun ω F => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
      fun c _ => by
        unfold p3_d
        congr 1
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
        rw [p3_AX_conv L box t F g (Finset.mem_sdiff.1 hx).1 y]
  rw [hS, hA, hA]
  ring

end Auxiliary2576

open Auxiliary2576 in
/-- The finite-volume labelled clock identity, with the clock generator input as its leading premise
(not needed: the identity is an exact finite computation in the free box). -/
theorem labelled_clock_finite_volume_generator_identity_of_inputs
    (h_clock_scalar_and_volume_merger_generator :
      let equations (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (RH RM : ℝ) : Prop :=
        let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
        let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
        let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
        let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
        let Hrhs (b : ℝ≥0) :=
          2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
            cycleUnitU L b 3 * clockCycleSource L b φ
        let Mrhs (b : ℝ≥0) :=
          3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
            flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
            cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
        let Md (j : ℕ+) (A B : Set Site) :=
          ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let pairH := pair (fun A B => Y A B * Md 1 A B)
        let pairM := pair (fun A B => Y A B * ((Z A + Z B) * Md 1 A B + Md 2 A B))
        Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
        Integrable φ (clockMuZH L β + clockMuK L β) ∧
        Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
          (F18.sourceLaw L β) ∧
        DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
        clockDiscreteLip φ < ⊤ ∧ pairH < ⊤ ∧ pairM < ⊤ ∧
        HasDerivWithinAt H (Hrhs β + RH) (Set.Ici 0) (β : ℝ) ∧
        HasDerivWithinAt M (Mrhs β + RM) (Set.Ici 0) (β : ℝ) ∧
        |RH| ≤ (⨆ N, |φ N|) * clockRhoH L β +
          clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * pairH.toReal ∧
        |RM| ≤ (⨆ N, |φ N|) * clockRhoM L β +
          clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal
      (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
        ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
          ∃ RH RM : ℝ, equations L β φ RH RM) ∧
      (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ (max 2 M_B) c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
              let G := flowG L β
              let χ := chiReal L β
              let ζ := zetaReal L β
              let U₂ := cycleUnitU L β 2
              0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧
              ∃ RH RM : ℝ, equations L β φ RH RM ∧
                |RH| / (G * χ * U₂) + |RM| / (G * χ * U₂ * ζ) ≤
                  C * flowLambda L β ^ c * ((⨆ N, |φ N|) + clockScale L β * (clockDiscreteLip φ).toReal)))
    {L : ℕ} (hL : 1 ≤ L) (k : EuclideanSpace ℝ (Fin 6))
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) (n : ℕ) :
    open Classical in
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let box : Finset Site := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)
    let cfg : (Bond → Bool) → Bond → Bool := fun ω e =>
      if ∀ u ∈ (e : Bond).1, u ∈ box then ω e else false
    let P (t : ℝ≥0) (S : Set (Bond → Bool)) : ℝ :=
      (percolationMeasure L t {ω | cfg ω ∈ S}).toReal
    let E (t : ℝ≥0) (Φ : (Bond → Bool) → ℂ) : ℂ :=
      ∫ ω : Bond → Bool, Φ (cfg ω) ∂percolationMeasure L t
    let τ (t : ℝ≥0) (U : Finset Site) (x y : Site) : ℝ := P t {ω | y ∈ clusterOff U ω x}
    let D (t : ℝ≥0) (U : Finset Site) (x x' y y' : Site) : ℝ :=
      τ t U x x' * τ t U y y' -
        P t {ω | x' ∈ clusterOff U ω x ∧ y' ∈ clusterOff U ω y ∧ y ∉ clusterOff U ω x}
    let g (t : ℝ≥0) (U : Finset Site) (f : Site → ℂ) (b c : Site) : ℂ :=
      ∑ x ∈ box \ U, ∑ y ∈ box \ U,
        (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
          ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (D t U x x' y y' : ℂ)
    let bracket (t : ℝ≥0) (Ψ : (Bond → Bool) → Finset Site → ℂ) : ℂ :=
      (box.card : ℂ)⁻¹ * ∑ r ∈ box, E t fun ω =>
        finLift (Ψ ω) (cluster ω r) / (((cluster ω r).encard : ℝ≥0∞).toReal : ℂ)
    let μ (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * g t F phase b c
    let source (t : ℝ≥0) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        ∑ A ∈ box.powerset, ∑ A' ∈ box.powerset.erase A,
          (P t {ω' | (A : Set Site) ∈ clustersOff F ω' ∧ (A' : Set Site) ∈ clustersOff F ω'} *
            attachWeight L A b * attachWeight L A' c *
              (mergeRate L (A : Set Site) (A' : Set Site)).toReal : ℝ) *
            ∑ x' ∈ A, ∑ y' ∈ A', phase (y' - x')
    let attachX (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        ∑ x ∈ box \ F, ∑ y ∈ box \ F,
          (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
            E t fun ω' => finLift (fun A =>
              ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
                  (C : Set Site) ∈ clustersOff F ω' ∧ (C : Set Site) ≠ (A : Set Site)),
                ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) *
                  ∑ w ∈ C, ∑ y' ∈ box,
                    f (y' - w) * ((τ t F y y' - τ t (F ∪ A) y y' : ℝ) : ℂ))
              (clusterOff F ω' x)
    let domainLoss (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) *
        E t fun ω' =>
          ∑ C ∈ box.powerset.filter (fun C : Finset Site =>
              (C : Set Site) ∈ clustersOff F ω'),
            ((mergeRate L (F : Set Site) (C : Set Site)).toReal : ℂ) *
              (g t F f b c - g t (F ∪ C) f b c)
    let internal (t : ℝ≥0) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
      bracket t fun ω F => ∑ b ∈ F, ∑ c ∈ F,
        (∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
          (bondRate L e : ℂ) *
            (ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c))) *
          g t F f b c
    let rawDrift (t : ℝ≥0) : ℂ :=
      (switchingFactor L t : ℂ) * μ t (clockGeneratorTest φ) + source t φ +
        attachX t phase φ + attachX t (fun z => phase (-z)) φ -
        domainLoss t phase φ + internal t phase φ
    ∀ β : ℝ≥0, 0 < β → HasDerivAt (fun b : ℝ => μ b.toNNReal φ) (rawDrift β) (β : ℝ) := by
  have _ := h_clock_scalar_and_volume_merger_generator
  intro θ phase box cfg P E τ D g bracket μ source attachX domainLoss internal rawDrift
  refine hasDerivAt_of_identity hL k φ hφ n ?_
  intro β hβ
  have hcfg : ∀ ω, cfg ω = ext box (res box ω) := fun ω => funext fun e => by
    classical
    exact ite_box_eq box ω e
  have hE : ∀ t : ℝ≥0, E t = Ex L box t := by
    intro t
    funext Φ
    show ∫ ω, Φ (cfg ω) ∂percolationMeasure L t = _
    simp_rw [hcfg]
    exact integral_eq_Ex L box t Φ
  have hP : ∀ t : ℝ≥0, P t = PR L box t := by
    intro t
    funext S
    show (percolationMeasure L t {ω | cfg ω ∈ S}).toReal = _
    simp_rw [hcfg]
    exact real_eq_sum L box t S
  have hμS : μ β (clockGeneratorTest φ) =
      bracketF box (Ex L box β) (labObs L box (PR L box β) phase (clockGeneratorTest φ)) := by
    rw [← hE β, ← hP β]
    rfl
  have hsrc : source β φ =
      bracketF box (Ex L box β) (p3_srcObs L box (PR L box β) phase φ) := by
    rw [← hE β, ← hP β]
    rfl
  have hatt : ∀ f : Site → ℂ, attachX β f φ =
      bracketF box (Ex L box β) (p3_attObs L box (Ex L box β) (PR L box β) f φ) := by
    intro f
    rw [← hE β, ← hP β]
    rfl
  have hdl : domainLoss β phase φ = domainLossF L box (Ex L box β) (PR L box β) phase φ := by
    rw [← hE β, ← hP β]
    rfl
  have hint : internal β phase φ = internalF L box (Ex L box β) (PR L box β) phase φ := by
    rw [← hE β, ← hP β]
    rfl
  have hS : bracketF box (Ex L box β) (labObs L box (PR L box β) phase (clockGeneratorTest φ)) =
      bracketF box (Ex L box β) (labObs L box (PR L box β) phase (fun N => (N : ℂ) * φ N)) +
        2 * bracketF box (Ex L box β)
          (labObs L box (PR L box β) phase (fun N => ∑ j ∈ Finset.range N, φ j)) := by
    rw [← p3_bracket_mul, ← p3_bracket_add]
    refine p3_bracket_congr fun ω F => ?_
    unfold labObs clockGeneratorTest
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  show dmu L box β phase φ = (switchingFactor L β : ℂ) * μ β (clockGeneratorTest φ) +
    source β φ + attachX β phase φ + attachX β (fun z => phase (-z)) φ -
    domainLoss β phase φ + internal β phase φ
  rw [hμS, hsrc, hatt phase, hatt (fun z => phase (-z)), hdl, hint, hS, dmu_eq, open_sum_identity L box hβ phase φ,
    p3_identity L box hβ phase φ]
  ring

end Z6
