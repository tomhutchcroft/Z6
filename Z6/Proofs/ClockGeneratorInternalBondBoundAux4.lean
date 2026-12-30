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
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux

/-!
# Internal-bond opening bound: auxiliary lemmas 4

Translation covariance and measurability of the per-root weight `Zf`.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary631
open TreeWitnesses

theorem update_shift (a : Site) (ω : Bond → Bool) (d : Bond) (v : Bool) :
    Function.update (shiftConfig a ω) (bondTranslate a d) v =
      shiftConfig a (Function.update ω d v) := by
  funext e'
  obtain ⟨e, rfl⟩ := (bondTranslate a).surjective e'
  rw [shiftConfig_apply_bondTranslate]
  by_cases h : e = d
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne ((bondTranslate a).injective.ne h),
      shiftConfig_apply_bondTranslate]

theorem mem_cluster_update_shift (a : Site) (ω : Bond → Bool) (d : Bond) (v : Bool) (u x : Site) :
    u + a ∈ cluster (Function.update (shiftConfig a ω) (bondTranslate a d) v) (x + a) ↔
      u ∈ cluster (Function.update ω d v) x := by
  rw [update_shift]
  exact add_mem_cluster_shiftConfig_iff a _ x u

theorem mem_bondTranslate_val (a : Site) (e : Bond) (u : Site) :
    u + a ∈ (bondTranslate a e).val ↔ u ∈ e.val := by
  show u + a ∈ e.val.map (· + a) ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, hwu⟩
    exact add_right_cancel hwu ▸ hw
  · intro h; exact ⟨u, h, rfl⟩

theorem pivotalBonds_shift (a : Site) (ω : Bond → Bool) (b c : Site) (d : Bond) :
    bondTranslate a d ∈ pivotalBonds (shiftConfig a ω) (b + a) (c + a) ↔
      d ∈ pivotalBonds ω b c := by
  unfold pivotalBonds
  simp only [Set.mem_ofPred_eq, shiftConfig_apply_bondTranslate, add_mem_cluster_shiftConfig_iff,
    mem_cluster_update_shift]

theorem jset_shift (a : Site) (ω : Bond → Bool) (b c : Site) (d e : Bond) :
    bondTranslate a d ∈ jset (shiftConfig a ω) (b + a) (c + a) (bondTranslate a e) ↔
      d ∈ jset ω b c e := by
  unfold jset
  simp only [Set.mem_ofPred_eq, pivotalBonds_shift]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u', hu', v', hv', h1, h2⟩
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hu'
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.1 hv'
    exact ⟨u, hu, v, hv, (mem_cluster_update_shift a ω d false u b).1 h1,
      fun h => h2 ((mem_cluster_update_shift a ω d false v b).2 h)⟩
  · rintro ⟨u, hu, v, hv, h1, h2⟩
    exact ⟨u + a, (mem_bondTranslate_val a e u).2 hu, v + a, (mem_bondTranslate_val a e v).2 hv,
      (mem_cluster_update_shift a ω d false u b).2 h1,
      fun h => h2 ((mem_cluster_update_shift a ω d false v b).1 h)⟩

theorem bondRate_bondTranslate (L : ℕ) (a : Site) (e : Bond) :
    bondRate L (bondTranslate a e) = bondRate L e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y => simp only [bondTranslate_mk, bondRate, Sym2.lift_mk, add_sub_add_right_eq_sub]

theorem finLift_image {R : Type*} [Zero R] (a : Site) (G H : Finset Site → R)
    (h : ∀ F : Finset Site, G (F.image (· + a)) = H F) (K : Set Site) :
    finLift G ((· + a) '' K) = finLift H K := by
  have hinj : Function.Injective (fun x : Site => x + a) := add_left_injective a
  by_cases hK : K.Finite
  · have hK' : ((· + a) '' K).Finite := hK.image _
    have : hK'.toFinset = hK.toFinset.image (· + a) := by
      ext x; simp
    simp only [finLift, hK, hK', dite_true, this, h]
  · have hK' : ¬ ((· + a) '' K).Finite := fun h' => hK ((Set.finite_image_iff hinj.injOn).1 h')
    simp only [finLift, hK, hK', ↓reduceDIte]

theorem offDeficit_translate (L : ℕ) (β : ℝ≥0) (A : Finset Site) (i j z : Site) :
    offDeficit L β (A.image (· + z)) 1 1 (i + z) (j + z) = offDeficit L β A 1 1 i j := by
  classical
  unfold offDeficit
  rw [Auxiliary227.offMoment_image, Auxiliary227.offMoment_image]
  congr 2
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
      (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Auxiliary227.clusterOff_shiftConfig,
    (add_left_injective z).encard_image]
  have hf : Function.Injective (fun x : Site => x + z) := add_left_injective z
  exact if_congr (not_congr hf.image_injective.eq_iff) rfl rfl

theorem clockDeficit_translate (L : ℕ) (β : ℝ≥0) (A : Finset Site) (b c z : Site) :
    clockDeficit L β (A.image (· + z)) 1 1 (b + z) (c + z) = clockDeficit L β A 1 1 b c := by
  unfold clockDeficit F18.contactSum
  let e : {x : Site // x ∉ A} ≃ {x : Site // x ∉ A.image (· + z)} :=
    { toFun := fun x => ⟨x.1 + z, fun h => x.2 (by
        obtain ⟨w, hw, hwx⟩ := Finset.mem_image.1 h
        exact add_right_cancel hwx ▸ hw)⟩
      invFun := fun x => ⟨x.1 - z, fun h => x.2 (Finset.mem_image.2 ⟨_, h, sub_add_cancel _ _⟩)⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun y => ?_
  show interaction L (x.1 + z - (b + z)) * interaction L (y.1 + z - (c + z)) *
    offDeficit L β (A.image (· + z)) 1 1 (x.1 + z) (y.1 + z) = _
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, offDeficit_translate]
  rfl

theorem tm_shift (L : ℕ) (β : ℝ≥0) (a : Site) (ω : Bond → Bool) (b c : Site) (d e : Bond) :
    tm L β (shiftConfig a ω) (b + a) (c + a) (bondTranslate a d) (bondTranslate a e) =
      tm L β ω b c d e := by
  classical
  unfold tm
  have hc := add_mem_cluster_shiftConfig_iff a ω b c
  have hj := jset_shift a ω b c d e
  have hall : (∀ u ∈ (bondTranslate a e).val, u ∈ cluster (shiftConfig a ω) (b + a)) ↔
      ∀ u ∈ e.val, u ∈ cluster ω b := by
    constructor
    · intro h u hu
      exact (add_mem_cluster_shiftConfig_iff a ω b u).1 (h _ ((mem_bondTranslate_val a e u).2 hu))
    · intro h u' hu'
      obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hu'
      exact (add_mem_cluster_shiftConfig_iff a ω b u).2 (h u hu)
  have hfl : finLift (fun F => clockDeficit L β F 1 1 (b + a) (c + a))
      (cluster (shiftConfig a ω) (b + a)) =
      finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b) := by
    rw [cluster_shiftConfig]
    exact finLift_image a _ _ (fun F => clockDeficit_translate L β F b c a) _
  rw [shiftConfig_apply_bondTranslate, hfl, bondRate_bondTranslate]
  exact if_congr (and_congr hc (and_congr hj (and_congr Iff.rfl hall))) rfl rfl

theorem Zf_shift (L : ℕ) (β : ℝ≥0) (a : Site) (ω : Bond → Bool) (b : Site) :
    Zf L β (shiftConfig a ω) (b + a) = Zf L β ω b := by
  unfold Zf
  have h1 := (Equiv.addRight a).tsum_eq
    (fun c' => ∑' d', ∑' e', tm L β (shiftConfig a ω) (b + a) c' d' e')
  rw [← h1]
  refine tsum_congr fun c => ?_
  have h2 := (bondTranslate a).tsum_eq
    (fun d' => ∑' e', tm L β (shiftConfig a ω) (b + a) (Equiv.addRight a c) d' e')
  rw [← h2]
  refine tsum_congr fun d => ?_
  have h3 := (bondTranslate a).tsum_eq
    (fun e' => tm L β (shiftConfig a ω) (b + a) (Equiv.addRight a c) (bondTranslate a d) e')
  rw [← h3]
  exact tsum_congr fun e => tm_shift L β a ω b c d e

theorem measurable_update_const (d : Bond) (v : Bool) :
    Measurable fun ω : Bond → Bool => Function.update ω d v := measurable_update_left

theorem ms_mem_cluster_update (u x : Site) (d : Bond) (t : Bool) :
    MeasurableSet {ω : Bond → Bool | u ∈ cluster (Function.update ω d t) x} :=
  (measurableSet_mem_cluster_at u x).preimage (measurable_update_const d t)

theorem ms_open (d : Bond) : MeasurableSet {ω : Bond → Bool | ω d = true} :=
  measurableSet_eq_fun (measurable_pi_apply d) measurable_const

theorem ms_const_and {Ω : Type*} [MeasurableSpace Ω] (Q : Prop) {R : Ω → Prop}
    (h : MeasurableSet {ω | R ω}) : MeasurableSet {ω | Q ∧ R ω} := by
  by_cases hQ : Q
  · simpa [hQ] using h
  · simp [hQ]

theorem ms_const_imp {Ω : Type*} [MeasurableSpace Ω] (Q : Prop) {R : Ω → Prop}
    (h : MeasurableSet {ω | R ω}) : MeasurableSet {ω | Q → R ω} := by
  by_cases hQ : Q
  · simpa [hQ] using h
  · simp [hQ]

theorem ms_pivotal (b c : Site) (d : Bond) :
    MeasurableSet {ω : Bond → Bool | d ∈ pivotalBonds ω b c} := by
  have : {ω : Bond → Bool | d ∈ pivotalBonds ω b c} =
      {ω | ω d = true} ∩ ({ω | c ∈ cluster ω b} ∩
        {ω | c ∈ cluster (Function.update ω d false) b}ᶜ) := by
    ext ω; simp [pivotalBonds]
  rw [this]
  exact (ms_open d).inter ((measurableSet_mem_cluster_at c b).inter
    (ms_mem_cluster_update c b d false).compl)

theorem ms_jset (b c : Site) (d e : Bond) :
    MeasurableSet {ω : Bond → Bool | d ∈ jset ω b c e} := by
  have : {ω : Bond → Bool | d ∈ jset ω b c e} =
      {ω | d ∈ pivotalBonds ω b c} ∩ ⋃ u, ⋃ v, {ω : Bond → Bool |
        (u ∈ e.val ∧ v ∈ e.val) ∧ (u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b)} := by
    ext ω
    simp only [jset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨u, hu, v, hv, h⟩; exact ⟨u, v, ⟨hu, hv⟩, h⟩
    · rintro ⟨u, v, ⟨hu, hv⟩, h⟩; exact ⟨u, hu, v, hv, h⟩
  rw [this]
  refine (ms_pivotal b c d).inter (MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_)
  have h := (ms_mem_cluster_update u b d false).inter (ms_mem_cluster_update v b d false).compl
  simp only [Set.inter_def, Set.mem_compl_iff, Set.mem_ofPred_eq] at h
  have h' := ms_const_and (u ∈ e.val ∧ v ∈ e.val) h
  simpa using h'

theorem measurable_tm (L : ℕ) (β : ℝ≥0) (b c : Site) (d e : Bond) :
    Measurable fun ω => tm L β ω b c d e := by
  classical
  unfold tm
  refine Measurable.ite ?_ ?_ measurable_const
  · have h1 := measurableSet_mem_cluster_at c b
    have h2 := ms_jset b c d e
    have h3 : MeasurableSet {ω : Bond → Bool | ω e = false} := by
      exact measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    have h4 : MeasurableSet {ω : Bond → Bool | ∀ u ∈ e.val, u ∈ cluster ω b} := by
      have : {ω : Bond → Bool | ∀ u ∈ e.val, u ∈ cluster ω b} =
          ⋂ u, {ω | u ∈ e.val → u ∈ cluster ω b} := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun u => ms_const_imp _ (measurableSet_mem_cluster_at u b)
    exact h1.inter (h2.inter (h3.inter h4))
  · have hf : Measurable fun ω : Bond → Bool =>
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b)) := by
      have : ∀ K : Set Site, ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) K) =
          finLift (fun F => ENNReal.ofReal (clockDeficit L β F 1 1 b c)) K := by
        intro K
        by_cases hK : K.Finite <;> simp [finLift, hK]
      simp_rw [this]
      exact (measurable_finLift _).comp (Bridge.measurable_cluster b)
    exact hf.const_mul _

theorem measurable_Zf (L : ℕ) (β : ℝ≥0) (b : Site) : Measurable fun ω => Zf L β ω b := by
  unfold Zf
  exact Measurable.tsum fun c => Measurable.tsum fun d => Measurable.tsum fun e =>
    measurable_tm L β b c d e

end Auxiliary631
end Z6
