module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.TwoSeededCycleSwitching
import Z6.Proofs.TwoSeededCycleSwitchingAux
import Z6.Proofs.ClockCutTestsPassToLatticeAux2
import Z6.Foundations.FlowVariables
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.CycleGeneratorRootResidualBoundAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import Z6.Bridge.Law
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Two marked positions and a small cluster

Keep the cut pieces in the two-seed switching sum until the short and long contributions have been
separated. The finite tuple resolution follows CycleGeneratorRootResidualBoundAux. The fibre sum
adapts TwoSeededCycleSwitchingAux, retaining the test on the cut pieces.
-/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary1028
open Auxiliary1017 Auxiliary107 TreeWitnesses
noncomputable section

variable {r d L : ℕ} {β : ℝ≥0} {ω : Config}

def len (ω : Config) (u v : Site) (S : Set Site) :=
  {e ∈ pivotalBonds ω u v | ∀ x ∈ e.val, x ∈ S}.ncard

def cutSet (L : ℕ) (β : ℝ≥0) (d : ℕ) (b : ℝ) (R : ℕ → Prop)
    (ω : Config) (u v : Site) : Set (Finset Bond) :=
  {B | (B.card = d ∧ (B : Set Bond) ⊆ pivotalBonds ω u v) ∧
    ∃ x ∈ cluster ω u, normalizedVolume L β (cluster (setBonds B false ω) x) < b ∧
      R (len ω u v (cluster (setBonds B false ω) x))}

def select (L : ℕ) (β : ℝ≥0) (b : ℝ) (R : ℕ → Prop)
    (s : Lab) (q : Arc d) (ω : Config) :=
  ∃ j, normalizedVolume L β (q.1 j) < b ∧ R (len ω (s.2.2.2 0) (s.2.2.2 1) (q.1 j))

variable {b : ℝ} {R : ℕ → Prop} {t : Fin (d+1)} {g : Test}

theorem ms_select (s : Lab) (q : Arc d) :
    MeasurableSet {ω | select L β b R s q ω} := by
  simp only [select, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have hp : Measurable fun ω : Config =>
      {e ∈ pivotalBonds ω (s.2.2.2 0) (s.2.2.2 1) | ∀ x ∈ e.val, x ∈ (q.1 i : Set Site)} :=
    Measurable.of_mem fun e => measurableSet_setOfPred.mp
      ((Auxiliary1016.measurableSet_mem_pivotalBonds_at _ _ e).inter (MeasurableSet.const _))
  exact (MeasurableSet.const (normalizedVolume L β (q.1 i) < b)).inter
    ((measurable_ncard.comp hp) (Set.to_countable {n | R n}).measurableSet)

def chosen (L : ℕ) (β : ℝ≥0) (b : ℝ) (R : ℕ → Prop) (g : Test)
    (t : Fin (d+1)) (D : Data 0 d) (ω : Config) :=
  if select L β b R D.1 D.2.2 ω then openTerm L g 0 t D ω else 0

theorem no_cuts (p : Arc 0) : cuts p = ∅ := by
  ext e
  simp [cut_iff]

theorem cut_mem {s : Lab} {p : Arc 0} {q : Arc d}
    (ha : active ω 0 t s p q) (hs : select L β b R s q ω) :
    cuts q ∈ cutSet L β d b R ω (s.2.2.2 0) (s.2.2.2 1) := by
  have hq := ha.2.2.2.1
  have hc := (active_iff.mp ha).2.card
  rw [no_cuts, Finset.empty_union, zero_add] at hc
  obtain ⟨i,hi,hR⟩ := hs
  refine ⟨⟨hc,hq.piv.2⟩,chainRoot (s.2.2.2 0) q.2.2 i,?_,?_⟩
  · rw [← hq.join]; exact whole_iff.mpr ⟨i,hq.2.root i⟩
  · rw [hq.2.cl]; exact ⟨hi,hR⟩

-- The left arc has no cuts. On the right, the ordered pieces are fixed by the cut set.
theorem count_fiber (u : Contact ω) :
    (∑' a : Arc 0 × Arc d, chosen L β b R g t (labels u,a) ω) ≤
      ((cutSet L β d b R ω ((labels u).2.2.2 0) ((labels u).2.2.2 1)).ncard : ℝ≥0∞) *
      weight L g ω (cluster ω 0) u.1.val (labels u) := by
  let s := labels u
  let S := {a : Arc 0 × Arc d | active ω 0 t s a.1 a.2 ∧ select L β b R s a.2 ω}
  let T := cutSet L β d b R ω (s.2.2.2 0) (s.2.2.2 1)
  have hq : cluster ω (s.2.2.2 0) = u.1.val := cl_at u.1.property.1 (u.2.2.2.2 0).property
  have hv : s.2.2.2 1 ∈ cluster ω (s.2.2.2 0) := hq.symm ▸ (u.2.2.2.2 1).property
  have hf := pivotalBonds_finite hv
  have ht : T.Finite := hf.toFinset.powerset.finite_toSet.subset fun B hB =>
    Finset.mem_powerset.mpr fun _ he => hf.mem_toFinset.mpr (hB.1.2 he)
  have hcard : S.encard ≤ T.encard := by
    refine Set.encard_le_encard_of_injOn (f := fun a => cuts a.2)
      (fun _ h => cut_mem h.1 h.2) ?_
    intro a ha a' ha' he
    exact Prod.ext (live_unique ha.1.2.2.1.1 ha'.1.2.2.1.1
      ((no_cuts _).trans (no_cuts _).symm)) (live_unique ha.1.2.2.2.1 ha'.1.2.2.2.1 he)
  let w := weight L g ω (cluster ω 0) u.1.val s
  trans ∑' _ : S, w
  · rw [tsum_subtype S (fun _ => w)]
    refine tsum_le_tsum fun a => ?_
    change chosen L β b R g t (s,a) ω ≤ _
    by_cases h : a ∈ S
    · rw [Set.indicator_of_mem h]
      simp only [chosen, h.2, ite_true,openTerm,h.1,first_whole h.1,h.1.2.2.2.1.join,hq]
      exact le_rfl
    · have hh : select L β b R s a.2 ω → ¬active ω 0 t s a.1 a.2 := fun h₁ h₂ => h ⟨h₂,h₁⟩
      simp only [chosen, openTerm]
      split_ifs with h₁ h₂
      · exact (hh h₁ h₂).elim
      all_goals exact bot_le
  · rw [ENNReal.tsum_set_const]
    rw [← ht.cast_ncard_eq] at hcard
    exact mul_le_mul_left (by simpa using ENat.toENNReal_le.mpr hcard) _

def counted (L : ℕ) (β : ℝ≥0) (d : ℕ) (b : ℝ) (R : ℕ → Prop) (g : Test) : Test :=
  fun ω A H v w x y => ((cutSet L β d b R ω (y 0) (y 1)).ncard : ℝ≥0∞) * g ω A H v w x y

theorem chosen_le :
    (∑' D, chosen L β b R g t D ω) ≤
    contactSum L (counted L β d b R g) ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) := by
  have hsub : Function.support (fun s : Lab =>
      ∑' a : Arc 0 × Arc d, chosen L β b R g t (s,a) ω) ⊆ Set.range (labels (ω := ω)) := by
    intro s h
    by_contra hn
    apply h
    refine tsum_eq_zero_iff.mpr fun a => ?_
    simp only [chosen, openTerm, ite_eq_right (show ¬active ω 0 t s a.1 a.2 from
      fun ha => hn (active.range ha)), ite_self]
  rw [tsum_prod', ← labels_inj.tsum_eq hsub]
  refine (tsum_le_tsum fun u => count_fiber (L := L) (β := β) (b := b)
    (R := R) (g := g) (t := t) u).trans_eq ?_
  rw [tsum_sigma']
  simp_rw [tsum_prod']
  unfold contactSum
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun H => tsum_congr fun v => tsum_congr fun w =>
    tsum_congr fun x => tsum_congr fun y => ?_
  dsimp only [counted,labels,weight]
  rw [div_eq_mul_inv]
  ac_rfl

def keep (L : ℕ) (β : ℝ≥0) (b : ℝ) (D : Data 0 d) :=
  ∃ j, normalizedVolume L β (D.2.2.1 j) < b

def restricted (L : ℕ) (β : ℝ≥0) (b : ℝ) (g : Test) (t : Fin (d+1))
    (D : Data 0 d) (ω : Config) :=
  if keep L β b D then closedTerm L g 0 t D ω else 0

theorem switch_keep (hL : 1 ≤ L) (hβ : 0 < β) (hg : meas g) :
    (∫⁻ ω, ∑' D, restricted L β b g t D ω ∂percolationMeasure L β) =
      factor L β d * ∫⁻ ω, ∑' D : Data 0 d,
        (if keep L β b D then openTerm L g 0 t D ω else 0) ∂percolationMeasure L β := by
  have hs : Switch L β := Auxiliary652.switching_rate_identity hL hβ
  unfold restricted
  rw [lintegral_tsum fun D => (Measurable.ite (MeasurableSet.const _) (mc hg D)
      measurable_const).aemeasurable,
    lintegral_tsum fun D => (Measurable.ite (MeasurableSet.const _) (mo hg D)
      measurable_const).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun D => ?_
  by_cases h : keep L β b D
  · simpa only [h,ite_true,zero_add] using
      (switch_one (l := 0) (t := t) hL hs hg D)
  · simp [h]

-- Split while the row indexed by D is still measurable.
theorem split_keep (hL : 1 ≤ L) (hβ : 0 < β) (hg : meas g) (m : ℕ) :
    (∫⁻ ω, ∑' D, restricted L β b g t D ω ∂percolationMeasure L β) ≤
      factor L β d * (rootBracket L β (contactSum L (counted L β d b (· < m) g)) +
        rootBracket L β (contactSum L (counted L β d b (m ≤ ·) g))) := by
  let F := fun (R : ℕ → Prop) (ω : Config) => ∑' D, chosen L β b R g t D ω
  have hm : Measurable (F (· < m)) :=
    Measurable.tsum fun D => Measurable.ite (ms_select _ _) (mo hg D) measurable_const
  rw [switch_keep hL hβ hg]
  apply mul_le_mul_right
  trans ∫⁻ ω, F (· < m) ω + F (m ≤ ·) ω ∂percolationMeasure L β
  · refine lintegral_mono fun ω => ?_
    dsimp only [F]
    rw [← tsum_add]
    refine tsum_le_tsum fun D => ?_
    by_cases h : keep L β b D
    · rw [ite_eq_left h]
      obtain ⟨j,hj⟩ := h
      rcases lt_or_ge (len ω (D.1.2.2.2 0) (D.1.2.2.2 1) (D.2.2.1 j)) m with h|h
      · have hs : select L β b (· < m) D.1 D.2.2 ω := ⟨j,hj,h⟩
        exact le_add_right (le_of_eq (ite_eq_left hs).symm)
      · have hs : select L β b (m ≤ ·) D.1 D.2.2 ω := ⟨j,hj,h⟩
        exact le_add_left (le_of_eq (ite_eq_left hs).symm)
    · rw [ite_eq_right h]; exact bot_le
  · rw [lintegral_add_left hm]
    exact add_le_add (lintegral_mono fun _ => chosen_le) (lintegral_mono fun _ => chosen_le)

def away (L : ℕ) (β : ℝ≥0) (b : ℝ) (i : Fin r) (Q : Fin r → Set Site) :=
  ∃ j, j ≠ i ∧ normalizedVolume L β (Q j) < b

section
variable [NeZero r] (h : 0+1+(d+1) = r)

theorem keep_iff (D : Data 0 d) :
    away L β b 0 (unpack h D).Q ↔ keep L β b D := by
  have hl (i : Fin (0+1)) : fstI h i = 0 := Fin.ext (by simp)
  have hr (j) : sndI h j ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp at this
  obtain ⟨s,p,q⟩ := D
  constructor
  · rintro ⟨i,hi,hb⟩
    rcases casesI h i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact (hi (hl j)).elim
    · exact ⟨j,by simpa [unpack] using hb⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,hr j,by simpa [unpack] using hj⟩

-- Before opening, the test depends on the full tuple. It becomes a test on D alone.
def masked (L : ℕ) (β : ℝ≥0) (b : ℝ) (g : Test) (ω : Config) (i : Fin r) (U : Raw r) :=
  if away L β b 0 U.Q then term L g ω 0 0 i U else 0

theorem masked_eq (hf : ∀ x, (cluster ω x).Finite) :
    (∑' U, masked L β b g ω (sndI h t) U) = ∑' D, restricted L β b g t D ω := by
  have hs : Function.support (masked L β b g ω (sndI h t)) ⊆ Set.range (unpack h) := by
    intro U hU
    have ho : ok ω 0 (sndI h t) U := by
      by_contra hn
      exact hU (by simp [masked,term,hn])
    apply unpack_range h
    intro j
    obtain ⟨x,hx⟩ := ho.1 j
    exact hx ▸ hf x
  rw [← (unpack_inj h).tsum_eq hs]
  refine tsum_congr fun D => ?_
  have e := term_unpack (L := L) (g := g) (ω := ω) (l := 0) (t := t) h D
  have h0 (i : Fin (0+1)) : fstI h i = 0 := Fin.ext (by simp)
  rw [h0,h0] at e
  simp only [masked,keep_iff,e,restricted]

def resolved (L : ℕ) (β : ℝ≥0) (b : ℝ) (g : Test) (ω : Config) (i : Fin r)
    (q : Family ω r) :=
  ∑' (v : q.val 0) (w : q.val i) (u : (j : Fin r) → q.val j)
      (z : (j : Fin r) → q.val (finRotate r j)),
    masked L β b g ω i ⟨q.val,v,w,fun j => u j,fun j => z j⟩

theorem resolved_le (hf : ∀ x, (cluster ω x).Finite) :
    (∑' q, resolved L β b g ω (sndI h t) q) ≤ ∑' D, restricted L β b g t D ω := by
  rw [← masked_eq h hf]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (raw_inj (ω := ω) 0 (sndI h t)) _)
  rw [tsum_sigma']
  simp_rw [tsum_prod']
  exact le_rfl

end

def vol (L : ℕ) (β : ℝ≥0) (k : ℕ) : Test :=
  fun _ A H _ _ _ _ => ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)

@[expose] public def seeds (i j l : Fin r) (k : ℕ) (u : Fin r) :=
  (if u = i then 1 else 0) + (if u = j then 1 else 0) + (if u = l then k else 0)

theorem prod_seeds (i j l : Fin r) (k : ℕ) (c : Fin r → ℝ≥0∞) :
    (∏ u, c u ^ seeds i j l k u) = c i * c j * c l ^ k := by
  simp only [seeds,pow_add,Finset.prod_mul_distrib]
  simp

def Qset (A : Auxiliary155.Tuple r) := fun j => (A j : Set Site)

section
variable [NeZero r] {i l : Fin r} {k : ℕ}

abbrev AtRoot (ω : Config) (r : ℕ) [NeZero r] :=
  {A : Auxiliary155.Tuple r // Qset A ∈ cycleTuples r ω (cluster ω 0)}

def fam (A : AtRoot ω r) : Family ω r := ⟨Qset A.val,A.property.1,A.property.2.1⟩

theorem fam_inj : Function.Injective (fam (r := r) (ω := ω)) := by
  intro A B h
  exact Subtype.ext (funext fun j => Finset.coe_injective (congrFun (congrArg Subtype.val h) j))

-- The singleton left arc is the retained cluster.
theorem resolve_at (A : AtRoot ω r) (ha : away L β b 0 (Qset A.val)) :
    resolved L β b (vol L β k) ω i (fam A) =
      ((A.val 0).card : ℝ≥0∞) * ((A.val i).card *
        (cycleWeight L (Qset A.val) *
          ENNReal.ofReal ((normalizedVolume L β (A.val 0) +
            normalizedVolume L β (otherClustersUnion A.val 0)) ^ k) /
          ((A.val 0).card : ℝ≥0∞))) := by
  have hA₀ : (A.val 0 : Set Site) = cluster ω 0 := A.prop.2.2
  have hU : (⋃ j : {j : Fin r // j ≤ 0}, (A.val j.val : Set Site)) = A.val 0 := by
    ext v
    simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨j, hj, hv⟩ => (le_antisymm hj (Fin.zero_le j)) ▸ hv,
      fun hv => ⟨0, le_rfl, hv⟩⟩
  have hH : (⋃ j : {j : Fin r // 0 < j}, (A.val j.val : Set Site)) = otherClustersUnion A.val 0 := by
    ext v
    simp only [Set.mem_iUnion, Subtype.exists, Finset.mem_coe, otherClustersUnion,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [exists_prop, Fin.pos_iff_ne_zero]
  have hok (v : Qset A.val 0) (w : Qset A.val i) (u : (j : Fin r) → Qset A.val j)
      (z : (j : Fin r) → Qset A.val (finRotate r j)) :
      ok ω 0 i ⟨Qset A.val,v,w,fun j => u j,fun j => z j⟩ :=
    ⟨A.prop.1,A.prop.2.1,v.prop,w.prop,fun j => (u j).prop,fun j => (z j).prop⟩
  simp only [resolved,fam,masked,ha,ite_true,term,hok,valRaw,leftSet,rightSet,vol]
  have h0 : (0 : Site) ∈ (A.val 0 : Set Site) := hA₀.symm ▸ mem_cluster_self ω 0
  simp only [Qset,hU,hH,h0,ite_true,div_eq_mul_inv,ENNReal.tsum_mul_right,
    Auxiliary366.sum_cycle_contacts, ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe,mul_assoc]
  rfl

def W (L : ℕ) (β : ℝ≥0) (b : ℝ) (a : Fin r → ℕ) (i : Fin r) (A : Auxiliary155.Tuple r) :=
  if away L β b i (Qset A) then Auxiliary155.markedWeight L a A else 0

theorem weight_le (hζ : 0 < zetaReal L β) (A : AtRoot ω r) :
    W L β b (seeds 0 i l k) 0 A.val * ((cluster ω 0).encard : ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal (zetaReal L β ^ k))⁻¹ ≤ resolved L β b (vol L β k) ω i (fam A) := by
  by_cases ha : away L β b 0 (Qset A.val)
  · have hA : (A.val 0 : Set Site) = cluster ω 0 := A.prop.2.2
    have hn (S : Set Site) : 0 ≤ normalizedVolume L β S :=
      div_nonneg ENNReal.toReal_nonneg hζ.le
    have hpow := pow_le_pow_left' (Auxiliary366.volume_mark_le hζ A.val l) k
    rw [resolve_at A ha,W,ite_eq_left ha,Auxiliary155.markedWeight,prod_seeds,← congrArg Set.encard hA,
      Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe, ENNReal.ofReal_pow hζ.le,
      ENNReal.ofReal_pow (add_nonneg (hn _) (hn _))]
    rw [div_eq_mul_inv,mul_pow,← ENNReal.ofReal_inv_of_pos hζ,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hζ.le),inv_pow,
      ENNReal.ofReal_inv_of_pos (pow_pos hζ k),ENNReal.ofReal_pow hζ.le] at hpow
    rw [div_eq_mul_inv]
    convert mul_le_mul_left hpow (cycleWeight L (Qset A.val) *
      (A.val 0).card * (A.val i).card * ((A.val 0).card : ℝ≥0∞)⁻¹) using 1 <;>
      ac_rfl
  · rw [W,ite_eq_right ha,zero_mul,zero_mul]; exact bot_le

end

section
variable [NeZero r] {i l : Fin r} {k : ℕ}

theorem seed_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (h : 0+1+(d+1) = r) :
    Auxiliary155.mass L β 0 (W L β b (seeds 0 (sndI h t) l k) 0) /
        ENNReal.ofReal (zetaReal L β ^ k) ≤
      ∫⁻ ω, ∑' D, restricted L β b (vol L β k) t D ω ∂percolationMeasure L β := by
  have hn : ENNReal.ofReal (zetaReal L β ^ k) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hζ _)).ne'
  rw [Auxiliary155.mass_eq_rootBracket,rootBracket,div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hn)]
  refine lintegral_mono_ae ?_
  filter_upwards [finite_ae hb] with ω hf
  refine le_trans ?_ (resolved_le (g := vol L β k) h hf)
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact (tsum_le_tsum fun A => weight_le (b := b) (i := sndI h t) (l := l) (k := k) hζ A).trans
    (tsum_comp_le_tsum_of_injective fam_inj _)

theorem rotate_W (i j l : Fin r) (k : ℕ) :
    Auxiliary155.mass L β 0 (W L β b (seeds i j l k) i) =
      Auxiliary155.mass L β 0 (W L β b (seeds 0 ((Auxiliary155.rotate i).symm j)
        ((Auxiliary155.rotate i).symm l) k) 0) := by
  apply Auxiliary155.mass_rotate L β i
  · intro z A
    simp only [W,Auxiliary155.markedWeight_shift,away,Qset,normalizedVolume,Auxiliary155.shiftTuple_apply,
      Set.encard_coe_eq_coe_finsetCard,Finset.card_image_of_injective _ (add_left_injective z)]
  · intro A
    have hi : Auxiliary155.rotate i 0 = i := by simp [Auxiliary155.rotate]
    have hs : seeds 0 ((Auxiliary155.rotate i).symm j) ((Auxiliary155.rotate i).symm l) k =
        seeds i j l k ∘ Auxiliary155.rotate i := by
      funext u
      simp only [Function.comp_apply,seeds,Equiv.eq_symm_apply]
      simp only [show Auxiliary155.rotate i u = i ↔ u = 0 from
        ⟨fun h' => (Auxiliary155.rotate i).injective (h'.trans hi.symm),fun h' => h' ▸ hi⟩]
    have he : away L β b 0 (Qset (A ∘ Auxiliary155.rotate i)) ↔ away L β b i (Qset A) := by
      constructor
      · rintro ⟨u,hu,hv⟩
        exact ⟨_,fun e => hu ((Auxiliary155.rotate i).injective (e.trans hi.symm)),hv⟩
      · rintro ⟨u,hu,hv⟩
        obtain ⟨a,rfl⟩ := (Auxiliary155.rotate i).surjective u
        exact ⟨a,fun e => hu (e ▸ hi),hv⟩
    simp only [W,hs,Auxiliary155.markedWeight_rotate,he]

end

def nChi (L : ℕ) (β : ℝ≥0) := flowG L β * chiReal L β /
  (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))

def mass (L : ℕ) (β : ℝ≥0) (d : ℕ) (b : ℝ) (R : ℕ → Prop) (k : ℕ) :=
  rootBracket L β (contactSum L (counted L β d b R (vol L β k))) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) /
    ENNReal.ofReal (flowLambda L β * nChi L β ^ d)

theorem normalize_sum (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : 2 ≤ r) (x y : ℝ≥0∞) :
    factor L β (r-2) * (x+y) / ENNReal.ofReal (cycleUnitU L β r) =
      x / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) /
        ENNReal.ofReal (flowLambda L β * nChi L β ^ (r-2)) +
      y / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) /
        ENNReal.ofReal (flowLambda L β * nChi L β ^ (r-2)) := by
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hl := flowLambda_pos hL (show 0 < (β : ℝ) from hp) hc
  have hj := entryJ_pos hL
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hp) hj))
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos hc
  have hn : 0 < nChi L β := by unfold nChi; positivity
  have hi : (ENNReal.ofReal (flowLambda L β * nChi L β ^ (r-2)))⁻¹ =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * scale L β (r-2) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),mul_inv,
      ENNReal.ofReal_mul (inv_nonneg.mpr hl.le),ENNReal.ofReal_inv_of_pos hl]
    rfl
  rw [Auxiliary1017.normalize hL hp hb hr]
  simp only [div_eq_mul_inv,hi,mul_add,add_mul]
  congr 1 <;> ac_rfl

theorem seed_bound [NeZero r] (hL : 1 ≤ L) (hp : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hr : 2 ≤ r)
    (i j l : Fin r) (hij : i ≠ j) (k m : ℕ) :
    Auxiliary155.mass L β 0 (W L β b (seeds i j l k) i) / ENNReal.ofReal (zetaReal L β ^ k) /
      ENNReal.ofReal (cycleUnitU L β r) ≤
      mass L β (r-2) b (· < m) k + mass L β (r-2) b (m ≤ ·) k := by
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hc)
  let a := (Auxiliary155.rotate i).symm j
  have h0 : a ≠ 0 := by
    intro ha
    have h' := congrArg (Auxiliary155.rotate i) ha
    exact hij (by simpa [a,Auxiliary155.rotate] using h'.symm)
  have ha0 : 0 < a.val := Fin.pos_iff_ne_zero.mpr h0
  have h : 0+1+(r-2+1) = r := by omega
  let u : Fin (r-2+1) := ⟨a.val-1,by omega⟩
  have ha : (Auxiliary155.rotate i).symm j = sndI h u := by
    change a = _
    apply Fin.ext
    rw [valR]; dsimp only [u]; omega
  rw [rotate_W,ha]
  unfold mass
  rw [← normalize_sum hL hp hb hr]
  simp only [div_eq_mul_inv]
  apply mul_le_mul_left
  have hg : meas (vol L β k) := fun _ _ _ _ _ _ => measurable_const
  exact (seed_le (b := b) (k := k) (l := (Auxiliary155.rotate i).symm l) (t := u) hb hζ h).trans
    (split_keep hL hp hg m)

def smallSum [NeZero r] (L : ℕ) (β : ℝ≥0) (b : ℝ) (a : Fin r → ℕ) :=
  rootBracket L β (fun ω K =>
    ∑' q : cycleTuples r ω K, cycleWeight L q.val *
      (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) *
      (if ∃ j, normalizedVolume L β (q.val j) < b then 1 else 0))

theorem two_seeds [NeZero r] (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Fin r → ℕ) (i j : Fin r) (hij : i ≠ j) :
    smallSum L β b a ≤ Auxiliary155.mass L β 0 (W L β b a i) + Auxiliary155.mass L β 0 (W L β b a j) := by
  rw [← Auxiliary155.mass_add,Auxiliary155.mass_eq_rootBracket,smallSum,rootBracket,rootBracket]
  refine lintegral_mono_ae ?_
  filter_upwards [finite_ae hb] with ω hf
  apply ENNReal.div_le_div_right
  let S := cycleTuples r ω (cluster ω 0)
  have fin (q : S) (u) : (q.val u).Finite := by
    obtain ⟨x,hx⟩ := q.prop.1 u
    exact hx ▸ hf x
  let A (q : S) : Auxiliary155.Tuple r := fun u => (fin q u).toFinset
  have he (q : S) : Qset (A q) = q.val := by funext u; simp [Qset,A]
  let f : S → AtRoot ω r := fun q => ⟨A q, (he q).symm ▸ q.prop⟩
  have hi : Function.Injective f := by
    intro q p h
    exact Subtype.ext ((he q).symm.trans ((congrArg Qset (congrArg Subtype.val h)).trans (he p)))
  refine CompleteLattice.summable.tsum_le_tsum_of_inj f hi (fun _ _ => zero_le) ?_
    CompleteLattice.summable
  intro q
  by_cases hs : ∃ u, normalizedVolume L β (q.val u) < b
  · rw [ite_eq_left hs,mul_one]
    have hw : cycleWeight L q.val * (∏ u, ((q.val u).encard : ℝ≥0∞) ^ a u) =
        Auxiliary155.markedWeight L a (A q) := by
      conv_lhs => rw [← he q]
      simp only [Qset,Auxiliary155.markedWeight,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe]
      rfl
    rw [hw]
    obtain ⟨u,hu⟩ := hs
    by_cases hui : u = i
    · have h : away L β b j (Qset (A q)) := by rw [he]; exact ⟨u,hui ▸ hij,hu⟩
      exact le_add_left (le_of_eq (ite_eq_left h).symm)
    · have h : away L β b i (Qset (A q)) := by rw [he]; exact ⟨u,hui,hu⟩
      exact le_add_right (le_of_eq (ite_eq_left h).symm)
  · rw [ite_eq_right hs,mul_zero]; exact bot_le

theorem cycle_bound [NeZero r] (hL : 1 ≤ L) (hp : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hr : 2 ≤ r)
    (i j l : Fin r) (hij : i ≠ j) (k m : ℕ) (B : ℝ≥0∞)
    (hB : mass L β (r-2) b (· < m) k + mass L β (r-2) b (m ≤ ·) k ≤ B) :
    smallSum L β b (seeds i j l k) /
      ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ k) ≤ B + B := by
  have hζ := zero_lt_one.trans_le (one_le_zetaReal
    (show ENNReal.ofReal (β : ℝ) < criticalIntensity L by simpa using hb))
  have he : seeds i j l k = seeds j i l k := by
    funext u; unfold seeds; rw [add_comm (if u = i then 1 else 0)]
  rw [mul_comm (cycleUnitU L β r),ENNReal.ofReal_mul (pow_pos hζ _).le,div_eq_mul_inv,
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top),← mul_assoc]
  refine (mul_le_mul_left (mul_le_mul_left (two_seeds hb _ i j hij) _) _).trans ?_
  rw [add_mul,add_mul]
  refine add_le_add ((seed_bound hL hp hb hr i j l hij k m).trans hB) ?_
  rw [he]
  exact (seed_bound hL hp hb hr j i l hij.symm k m).trans hB

public section

theorem sum_seeds (i j l : Fin r) (k : ℕ) : ∑ u, seeds i j l k u = 2 + k := by
  simp [seeds, Finset.sum_add_distrib]

theorem classify (a : Fin r → ℕ) (i j : Fin r) (hij : i ≠ j)
    (hi : 0 < a i) (hj : 0 < a j) (ha : ∑ u, a u = 2 ∨ ∑ u, a u = 3) :
    ∃ l k, k ≤ 1 ∧ a = seeds i j l k := by
  have hbase (u) : seeds i j i 0 u ≤ a u := by
    unfold seeds
    split_ifs <;> subst_vars <;> first | contradiction | omega
  by_cases h : ∃ l, seeds i j i 0 l < a l
  · obtain ⟨l,hl⟩ := h
    have hs (u) : seeds i j l 1 u ≤ a u := by
      by_cases hu : u = l
      · subst u
        simpa only [seeds,ite_true,ite_self,add_zero, Nat.lt_iff_add_one_le] using hl
      · simpa only [seeds,hu,ite_false,ite_self] using hbase u
    refine ⟨l,1,le_rfl,funext fun u => le_antisymm ?_ (hs u)⟩
    by_contra! hlt
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun v _ => hs v)
      ⟨u,Finset.mem_univ u,hlt⟩
    rw [sum_seeds] at hh
    omega
  · push Not at h
    exact ⟨i,0,by decide,funext fun u => le_antisymm (h u) (hbase u)⟩

end

end
end Auxiliary1028
end Z6
