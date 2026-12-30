module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import all Z6.Proofs.TripleGeneratorFreeBoxLimit
import all Z6.Proofs.PivotalShortStretchBoundAux
import all Z6.Proofs.MarkedContactTestBound
import all Z6.Proofs.ClockOrderedContactSwitchingAux
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import all Z6.Proofs.MarkedContactShortStretchMoment
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.TripleGeneratorFreeBoxLimitAux

/-! # Bridge counting, switching and rerooting for the lattice volume bound. -/
public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6

namespace Auxiliary888
open Auxiliary839 (Site Config ClockPair cap late joint)
open TreeWitnesses SimpleGraph

private noncomputable abbrev capReal (M x : ℝ) := M * (1 - Real.exp (-x / M))

private theorem capReal_nonneg {M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    0 ≤ capReal M x := by
  exact mul_nonneg hM.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hM.le)))

private theorem capReal_le {M x : ℝ} (hM : 0 < M) : capReal M x ≤ x := by
  have he := Real.add_one_le_exp (-x / M)
  have h := mul_le_mul_of_nonneg_left he hM.le
  have heq : M * (-x / M + 1) = M - x := by field_simp; ring
  rw [heq] at h
  unfold capReal
  linarith

private theorem capReal_density_le {M a c : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hc : 0 < c) :
    (capReal M (a + c) - capReal M a) / c ≤ capReal M (a + c) / (a + c) := by
  let t := a / (a + c)
  have hp : 0 < a + c := by positivity
  have ht : 0 ≤ t := div_nonneg ha hp.le
  have ht₁ : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : t * (-(a+c) / M) + (1-t) * (0 : ℝ) = -a / M := by
    dsimp [t]
    field_simp
    ring
  have h := convexOn_exp.2 (mem_univ (-(a+c) / M)) (mem_univ (0 : ℝ))
    ht (sub_nonneg.mpr ht₁) (show t + (1-t) = 1 by ring)
  simp only [smul_eq_mul,he,Real.exp_zero,mul_one] at h
  have hk := mul_le_mul_of_nonneg_left h hM.le
  have htM : t * (a+c) = a := div_mul_cancel₀ a hp.ne'
  have hl : t * capReal M (a+c) ≤ capReal M a := by
    unfold capReal
    linarith
  have hmul := mul_le_mul_of_nonneg_right hl hp.le
  rw [mul_right_comm t,htM] at hmul
  exact (div_le_div_iff₀ hc hp).mpr (by linarith)

private theorem capReal_density_le_exp {M a c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    (capReal M (a+c) - capReal M a) / c ≤ Real.exp (-a / M) := by
  have he : capReal M (a+c) - capReal M a = Real.exp (-a/M) * capReal M c := by
    unfold capReal
    rw [show -(a+c)/M = -a/M + -c/M by ring, Real.exp_add]
    ring
  rw [he]
  exact (div_le_iff₀ hc).mpr (mul_le_mul_of_nonneg_left (capReal_le hM) (Real.exp_pos _).le)

private noncomputable abbrev rankSet {σ : Config} {u v : Site} (p : (openGraph σ).Walk u v)
    (e : Bond) : Set Bond :=
  {f ∈ pivotalBonds σ u v | p.edges.idxOf f.1 ≤ p.edges.idxOf e.1}

private theorem rank_small_count {σ : Config} {u v : Site} (h : v ∈ cluster σ u)
    (p : (openGraph σ).Walk u v) (k : ℕ) :
    ({e ∈ pivotalBonds σ u v | (rankSet p e).ncard ≤ k} : Set Bond).ncard ≤ k := by
  classical
  let S : Set Bond := {e ∈ pivotalBonds σ u v | (rankSet p e).ncard ≤ k}
  change S.ncard ≤ k
  have hS : S.Finite := (pivotalBonds_finite h).subset fun _ he => he.1
  by_cases hn : S.Nonempty
  · obtain ⟨e,he,hmax⟩ := hS.toFinset.exists_max_image (fun e => p.edges.idxOf e.1)
      (hS.toFinset_nonempty.mpr hn)
    have he' := hS.mem_toFinset.mp he
    have hsub : S ⊆ rankSet p e := fun f hf => ⟨hf.1,hmax f (hS.mem_toFinset.mpr hf)⟩
    exact (Set.ncard_le_ncard hsub
      ((pivotalBonds_finite h).subset (fun _ hf => hf.1))).trans he'.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    exact Nat.zero_le _

private theorem stretch_of_rank {σ : Config} {u v : Site} (p : (openGraph σ).Walk u v)
    (hp : p.IsPath) {e : Bond} (he : e ∈ pivotalBonds σ u v) {k : ℕ} (hk : 0 < k)
    (hr : k < (rankSet p e).ncard) {R : ℝ}
    (hR : ((cluster (Function.update σ e false) u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R) :
    shortStretch σ u v k R := by
  classical
  let P := pivotalBonds σ u v
  let i (f : Bond) := p.edges.idxOf f.1
  have hf := pivotalBonds_finite he.2.1
  obtain ⟨f,hfP,hmin⟩ := Set.exists_min_image P i hf ⟨e,he⟩
  have hfe : i f < i e := by
    by_contra! hle
    have ht : rankSet p e ⊆ ({e} : Set Bond) := by
      intro g hg
      have hm := hmin g hg.1
      have eq : i g = i e := le_antisymm hg.2 (hle.trans hm)
      exact Set.mem_singleton_iff.mpr (Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p hg.1)).mp eq))
    have := Set.ncard_le_ncard ht (Set.finite_singleton e)
    rw [Set.ncard_singleton] at this
    omega
  have hfp := Auxiliary21.mem_edges p hfP
  have hep := Auxiliary21.mem_edges p he
  have hs := Auxiliary108.cut_endpoints p hp hfp
  let a := p.getVert (i f + 1)
  have ha : a ∈ f.1 := by
    rw [← Auxiliary108.contact_at p hfp, Auxiliary107.contact_val (p.adj_getVert_succ
      (by simpa [i] using List.idxOf_lt_length_iff.mpr hfp : p.edges.idxOf f.1 < p.length)).1]
    exact Sym2.mem_mk_right ..
  have ha' : a ∉ cluster (Function.update σ f false) u := fun hu => hfP.2.2 (hu.trans hs.2)
  have hb : a ∈ cluster (Function.update σ e false) u := by
    have hl : i e < p.length := by simpa [i] using List.idxOf_lt_length_iff.mpr hep
    simpa only [Walk.getVert_zero] using Auxiliary108.interval_avoids p hp
      (Nat.zero_le (i f + 1)) ((Nat.succ_le_of_lt hfe).trans hl.le) {e}
      (fun g hg => Or.inr (by simpa only [Finset.mem_singleton.mp hg] using Nat.succ_le_of_lt hfe))
      (fun g hg => Function.update_of_ne (by simpa using hg) _ _)
  have hsub : cluster (Function.update (Function.update σ f false) e false) a ⊆
      cluster (Function.update σ e false) u := by
    rw [← cluster_eq_of_mem hb]
    exact cluster_mono (update_false_le_update_false (Auxiliary108.update_false_le σ f) e) a
  refine ⟨p,hp,f,e,hfP,he,hfe,hr.le.trans ?_,a,ha,ha',?_⟩
  · exact Set.ncard_le_ncard (fun g hg => ⟨hg.1,hmin g hg.1,hg.2⟩)
      (hf.subset fun _ hg => hg.1)
  · exact (ENat.toENNReal_le.mpr (Set.encard_le_encard hsub)).trans hR

open Auxiliary2965 (size)

private noncomputable abbrev capDensity (M : ℝ) (A C : Set Site) :=
  (cap M (A ∪ C) - cap M A) / size C

private theorem capDensity_bounds {M : ℝ} (hM : 0 < M) {A C : Set Site}
    (hA : A.Finite) (hC : C.Finite) (hc : C.Nonempty) (hd : Disjoint A C) :
    capDensity M A C ≤ cap M (A ∪ C) / size (A ∪ C) ∧
      capDensity M A C ≤ ENNReal.ofReal (Real.exp (-(size A).toReal / M)) := by
  let a := (size A).toReal
  let c := (size C).toReal
  have hfA : size A ≠ ⊤ := by rw [size,hA.encard_eq_coe]; simp
  have hfC : size C ≠ ⊤ := by rw [size,hC.encard_eq_coe]; simp
  have hc' : 0 < c := ENNReal.toReal_pos
    (fun h => (Set.encard_ne_zero.mpr hc) (ENat.toENNReal_eq_zero.mp h)) hfC
  have hU : size (A ∪ C) = size A + size C := by simp [size,Set.encard_union_eq hd]
  have hU' : (size (A ∪ C)).toReal = a + c := by rw [hU,ENNReal.toReal_add hfA hfC]
  have h0 : 0 ≤ a := ENNReal.toReal_nonneg
  have he : capDensity M A C = ENNReal.ofReal ((capReal M (a+c) - capReal M a) / c) := by
    unfold capDensity cap
    rw [show (A.encard : ℝ≥0∞).toReal = a from rfl, show ((A ∪ C).encard : ℝ≥0∞).toReal = a+c from hU',
      ← ENNReal.ofReal_sub _ (capReal_nonneg hM h0), ENNReal.ofReal_div_of_pos hc',
      ENNReal.ofReal_toReal hfC]
  rw [he]
  refine ⟨?_, ENNReal.ofReal_le_ofReal (capReal_density_le_exp hM hc')⟩
  have ht : 0 < a + c := by positivity
  have h := ENNReal.ofReal_le_ofReal (capReal_density_le hM h0 hc')
  rw [ENNReal.ofReal_div_of_pos ht] at h
  have hft : size (A ∪ C) ≠ ⊤ := hU.trans_ne (ENNReal.add_ne_top.mpr ⟨hfA,hfC⟩)
  rw [show ENNReal.ofReal (a + c) = size (A ∪ C) by rw [← hU', ENNReal.ofReal_toReal hft]] at h
  exact h.trans_eq (by rw [show ENNReal.ofReal (capReal M (a+c)) = cap M (A∪C) from
    congrArg (fun t => ENNReal.ofReal (capReal M t)) hU'.symm])

private theorem cut_union {σ : Config} {u v : Site} (p : (openGraph σ).Walk u v)
    (hp : p.IsPath) {e : Bond} (he : e ∈ pivotalBonds σ u v) :
    cluster (Function.update σ e false) u ∪ cluster (Function.update σ e false) v = cluster σ u := by
  have hep := Auxiliary21.mem_edges p he
  have hl : p.edges.idxOf e.1 < p.length := by simpa using List.idxOf_lt_length_iff.mpr hep
  have heq : e.1 = s(p.getVert (p.edges.idxOf e.1),p.getVert (p.edges.idxOf e.1+1)) := by
    exact (congrArg Subtype.val (Auxiliary108.contact_at p hep)).symm.trans (Auxiliary107.contact_val (p.adj_getVert_succ hl).1)
  obtain ⟨ha,hb⟩ := Auxiliary108.cut_endpoints p hp hep
  have h := Auxiliary631.cluster_update_true_merge heq ha ((mem_cluster_comm _ _ _).mp hb)
  rw [Function.update_idem, Function.update_eq_self_iff.mpr he.1.symm] at h
  exact h.symm

private theorem tsum_masked_const (P Q : Set Bond) (hQP : Q ⊆ P) (x : ℝ≥0∞) :
    (∑' e : P, if e.1 ∈ Q then x else 0) = (Q.encard : ℝ≥0∞) * x := by
  rw [← ENNReal.tsum_set_const]
  let e : {e : P // e.1 ∈ Q} ≃ Q := (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
    (Equiv.subtypeEquivProp (funext fun z => propext (and_iff_right_of_imp (fun hz => hQP hz))))
  exact (tsum_subtype {e : P | e.1 ∈ Q} (fun _ => x)).symm.trans (e.tsum_eq (fun _ => x))

private theorem pivotal_density (M : ℝ) (hM : 0 < M) (k : ℕ) (hk : 0 < k) (R : ℝ)
    (σ : Config) (u v : Site) (huv : v ∈ cluster σ u) (hfin : (cluster σ u).Finite) :
    let err := (if shortStretch σ u v k R then 1 else 0) + ENNReal.ofReal (Real.exp (-R/M))
    (∑' e : pivotalBonds σ u v,
        capDensity M (cluster (Function.update σ e false) u) (cluster (Function.update σ e false) v)) ≤
      (k : ℝ≥0∞) * (cap M (cluster σ u) / size (cluster σ u)) + (pivotalDist σ u v : ℝ≥0∞) * err := by
  classical
  intro err
  obtain ⟨q⟩ := (reachable_iff_reflTransGen (G := openGraph σ) u v).2 huv
  let p := q.toPath.val
  have hp := q.toPath.prop
  let P := pivotalBonds σ u v
  let Q : Set Bond := {e ∈ P | (rankSet p e).ncard ≤ k}
  let r := cap M (cluster σ u) / size (cluster σ u)
  have hQP : Q ⊆ P := fun _ he => he.1
  have hle (e : P) :
      capDensity M (cluster (Function.update σ e false) u) (cluster (Function.update σ e false) v) ≤
        (if e.1 ∈ Q then r else 0) + err := by
    let θ := Function.update σ e false
    let A := cluster θ u
    let C := cluster θ v
    have hu := cut_union p hp e.2
    have hfA : A.Finite := hfin.subset fun x hx => hu ▸ Or.inl hx
    have hfC : C.Finite := hfin.subset fun x hx => hu ▸ Or.inr hx
    have hd := Auxiliary108.disjoint_clusters e.2.2.2
    obtain ⟨hr,he⟩ := capDensity_bounds hM hfA hfC ⟨v,mem_cluster_self ..⟩ hd
    change capDensity M A C ≤ _
    by_cases hQ : e.1 ∈ Q
    · rw [ite_eq_left hQ]
      exact (hr.trans_eq (congrArg (fun D => cap M D / size D) hu)).trans le_self_add
    · rw [ite_eq_right hQ,zero_add]
      by_cases hR : size A ≤ ENNReal.ofReal R
      · have h := stretch_of_rank p hp e.2 hk (lt_of_not_ge (fun hh => hQ ⟨e.2,hh⟩)) hR
        have hh : capDensity M A C ≤ 1 := he.trans (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ENNReal.toReal_nonneg) hM.le)))
        exact hh.trans (by simp [err,h])
      · have hft : size A ≠ ⊤ := by rw [size,hfA.encard_eq_coe]; simp
        have hs : R ≤ (size A).toReal := le_of_not_ge fun hlt =>
          hR ((ENNReal.ofReal_toReal hft) ▸ ENNReal.ofReal_le_ofReal hlt)
        apply he.trans
        exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg hs) hM.le))).trans le_add_self
  refine (tsum_le_tsum hle).trans ?_
  rw [tsum_add]
  let F (e : P) := @ite ℝ≥0∞ (e.1 ∈ Q) (Classical.propDecidable _) r 0
  have hmask : (∑' e : P, if e.1 ∈ Q then r else 0) = ∑' e : P, F e :=
    tsum_congr fun e => by by_cases h : e.1 ∈ Q <;> simp only [F,h,ite_true,ite_false]
  have hsum : (∑' e : P, F e) + ∑' e : P, err = (Q.encard : ℝ≥0∞) * r + (P.encard : ℝ≥0∞) * err :=
    congrArg₂ (· + ·) (tsum_masked_const P Q hQP r) (ENNReal.tsum_set_const P err)
  rw [hmask,hsum]
  have he' (S : Set Bond) (hS : S.Finite) : (S.encard : ℝ≥0∞) = (S.ncard : ℝ≥0∞) := by
    rw [hS.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hS, ENat.toENNReal_coe]
  rw [he' Q ((pivotalBonds_finite huv).subset hQP),he' P (pivotalBonds_finite huv)]
  have hh : (Q.ncard : ℝ≥0∞) ≤ k := by exact_mod_cast rank_small_count huv p k
  exact add_le_add_left (mul_le_mul_of_nonneg_right hh (zero_le : 0 ≤ r)) _

private theorem integrate_coordinate (L : ℕ) (s : ℝ≥0) (e : Bond) (v : Bool)
    (F : Config → ℝ≥0∞) (hF : Measurable F)
    (he : ∀ ω, F (Function.update ω e true) = F ω) :
    (∫⁻ ω, (if ω e = v then F ω else 0) ∂percolationMeasure L s) =
      ENNReal.ofReal (if v then 1 - Real.exp (-(s * bondRate L e)) else
        Real.exp (-(s * bondRate L e))) * ∫⁻ ω, F ω ∂percolationMeasure L s := by
  have hh : ∀ ω : Config, F (fun a => if a = e then true else ω a) = F ω := by
    intro ω
    rw [← he ω]
    congr 1
    funext a
    by_cases ha : a = e
    · subst a; simp
    · simp [ha,Function.update_of_ne]
  have h := Auxiliary652.switching_pattern_lintegral (percolationProfile L s) {e} v F hF
  rw [Auxiliary652.switching_pattern_probability] at h
  simp only [Finset.prod_singleton,Finset.mem_singleton,forall_eq,hh,
    ← percolationMeasure_eq_bernoulliPi] at h
  have hp := coe_percolationProfile L s e
  cases v
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hp] at h
    simpa only [sub_sub_cancel, neg_mul] using h
  · simp only [ite_true] at h ⊢
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hp] at h
    simpa only [neg_mul] using h

private theorem switch_joint (L : ℕ) {y b : ℝ≥0} (hy : y ≤ b) (hb : 0 < b)
    (e : Bond) (he : bondRate L e = entryJ L) (hj : 0 < entryJ L)
    (F : ClockPair → ℝ≥0∞) (hF : Measurable F)
    (h₁ : ∀ ω η, F (Function.update ω e true,η) = F (ω,η))
    (h₂ : ∀ ω η, F (ω,Function.update η e true) = F (ω,η)) :
    ENNReal.ofReal (entryJ L) *
        (∫⁻ p, (if late p e = false then F p else 0) ∂joint L y b) =
      ENNReal.ofReal (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)) *
        ∫⁻ p, (if late p e = true then F p else 0) ∂joint L y b := by
  let μ := percolationMeasure L y
  let ν := percolationMeasure L (b-y)
  let q₁ := Real.exp (-((y : ℝ) * entryJ L))
  let q₂ := Real.exp (-((↑(b-y : ℝ≥0) : ℝ) * entryJ L))
  let I := ∫⁻ p, F p ∂joint L y b
  have hm₁ (v : Bool) : MeasurableSet {p : ClockPair | p.1 e = v} :=
    ((measurable_pi_apply e).comp measurable_fst) (measurableSet_singleton _)
  have hm₂ (v : Bool) : MeasurableSet {p : ClockPair | p.2 e = v} :=
    ((measurable_pi_apply e).comp measurable_snd) (measurableSet_singleton _)
  have hI : (∫⁻ ω, ∫⁻ η, F (ω,η) ∂ν ∂μ) = I := (lintegral_prod _ hF.aemeasurable).symm
  have hA (v : Bool) : (∫⁻ p, (if p.1 e = v then F p else 0) ∂joint L y b) =
      ENNReal.ofReal (if v then 1-q₁ else q₁) * I := by
    have hm : Measurable (fun p : ClockPair => if p.1 e = v then F p else 0) :=
      hF.ite (hm₁ v) measurable_const
    rw [show joint L y b = μ.prod ν from rfl, lintegral_prod _ hm.aemeasurable]
    have heq (ω : Config) :
        (∫⁻ η, (if ω e = v then F (ω,η) else 0) ∂ν) =
          if ω e = v then ∫⁻ η, F (ω,η) ∂ν else 0 := by split <;> simp
    simp_rw [heq]
    rw [integrate_coordinate L y e v _ hF.lintegral_prod_right' (fun ω =>
      lintegral_congr fun η => h₁ ω η), he,hI]
  have hAB (v : Bool) : (∫⁻ p, (if p.1 e = false ∧ p.2 e = v then F p else 0) ∂joint L y b) =
      (ENNReal.ofReal q₁ * ENNReal.ofReal (if v then 1-q₂ else q₂)) * I := by
    have hm : Measurable (fun p : ClockPair => if p.1 e = false ∧ p.2 e = v then F p else 0) :=
      hF.ite ((hm₁ false).inter (hm₂ v)) measurable_const
    rw [show joint L y b = μ.prod ν from rfl, lintegral_prod _ hm.aemeasurable]
    have heq (ω : Config) :
        (∫⁻ η, (if ω e = false ∧ η e = v then F (ω,η) else 0) ∂ν) =
          ENNReal.ofReal (if v then 1-q₂ else q₂) *
            (if ω e = false then ∫⁻ η, F (ω,η) ∂ν else 0) := by
      by_cases hw : ω e = false
      · simp only [hw,true_and,ite_true]
        have hm' : Measurable (fun η : Config => F (ω,η)) :=
          hF.comp (measurable_const.prodMk measurable_id)
        have h := integrate_coordinate L (b-y) e v (fun η => F (ω,η)) hm' (h₂ ω)
        rw [he] at h
        exact h
      · simp [hw]
    simp_rw [heq]
    have hm' : Measurable (fun ω : Config => if ω e = false then ∫⁻ η, F (ω,η) ∂ν else 0) :=
      hF.lintegral_prod_right'.ite (show MeasurableSet ((fun ω : Config => ω e) ⁻¹' {false}) from
        (measurable_pi_apply e) (measurableSet_singleton false)) measurable_const
    rw [lintegral_const_mul _ hm',
      integrate_coordinate L y e false _ hF.lintegral_prod_right' (fun ω =>
        lintegral_congr fun η => h₁ ω η),he,hI]
    simp only [Bool.false_eq_true,ite_false,q₁]
    ac_rfl
  have hfalse (p : ClockPair) : (if late p e = false then F p else 0) =
      if p.1 e = false ∧ p.2 e = false then F p else 0 := by cases h : p.1 e <;> simp [late,h]
  have htrue (p : ClockPair) : (if late p e = true then F p else 0) =
      (if p.1 e = true then F p else 0) + (if p.1 e = false ∧ p.2 e = true then F p else 0) := by
    cases h : p.1 e <;> simp [late,h]
  simp_rw [hfalse,htrue]
  rw [lintegral_add_left (hF.ite (hm₁ true) measurable_const), hAB false,hAB true,hA true]
  simp only [Bool.false_eq_true,ite_false,ite_true, ← add_mul, ← mul_assoc]
  have hq₁ : 0 ≤ q₁ := (Real.exp_pos _).le
  have hq₂ : 0 ≤ q₂ := (Real.exp_pos _).le
  have hq₁₁ : q₁ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg y.coe_nonneg hj.le))
  have hq₂₁ : q₂ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (b-y).coe_nonneg hj.le))
  have hq : q₁ * q₂ = Real.exp (-((b : ℝ) * entryJ L)) := by
    dsimp only [q₁,q₂]
    rw [← Real.exp_add, NNReal.coe_sub hy]
    congr 1
    ring
  rw [mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul hq₁, ← ENNReal.ofReal_mul hj.le,
    ← ENNReal.ofReal_mul hq₁, ← ENNReal.ofReal_add (sub_nonneg.mpr hq₁₁)
      (mul_nonneg hq₁ (sub_nonneg.mpr hq₂₁))]
  have hd : 0 < Real.exp ((b : ℝ) * entryJ L) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb hj))
  rw [← ENNReal.ofReal_mul (div_nonneg hj.le hd.le)]
  congr 2
  rw [show 1-q₁+q₁*(1-q₂) = 1-q₁*q₂ by ring, hq, Real.exp_neg]
  have hi : (1 - (Real.exp ((b : ℝ) * entryJ L))⁻¹) /
      (Real.exp ((b : ℝ) * entryJ L) - 1) = (Real.exp ((b : ℝ) * entryJ L))⁻¹ := by
    apply (div_eq_iff hd.ne').mpr
    rw [mul_sub, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]
  rw [div_mul_eq_mul_div, mul_div_assoc, hi]

private theorem ae_finite_late {L : ℕ} {y b : ℝ≥0} (hyb : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ p ∂joint L y b, ∀ x, (cluster (late p) x).Finite := by
  apply ae_of_ae_map (f := late) (p := fun σ => ∀ x, (cluster σ x).Finite) Auxiliary243.measurable_late.aemeasurable
  rw [show (joint L y b).map late = percolationMeasure L b from Auxiliary59.superposition_law L y b hyb]
  exact Auxiliary45.ae_all_clusters_finite hb

private theorem ae_cluster_elim {μ : Measure ClockPair} (x : Site)
    (hfin : ∀ᵐ p ∂μ, (cluster (late p) x).Finite)
    (f : Set Site → ClockPair → ℝ≥0∞) (hf : ∀ A : Finset Site, AEMeasurable (f A) μ) :
    AEMeasurable (fun p => f (cluster (late p) x) p) μ := by
  classical
  let U (A : Finset Site) := {p : ClockPair | cluster (late p) x = (A : Set Site)}
  have hm (A : Finset Site) : MeasurableSet (U A) :=
    (measurableSet_cluster_eq x A).preimage Auxiliary243.measurable_late
  have hU : AEMeasurable (fun p => ∑' A : Finset Site, (U A).indicator (f A) p) μ :=
    AEMeasurable.tsum fun A : Finset Site => (hf A).indicator (hm A)
  apply hU.congr
  filter_upwards [hfin] with p hp
  rw [tsum_eq_single hp.toFinset]
  · rw [Set.indicator_of_mem (show p ∈ U hp.toFinset from hp.coe_toFinset.symm), hp.coe_toFinset]
  · intro A hA
    apply Set.indicator_of_notMem
    exact fun h => hA (Finset.coe_inj.mp ((show cluster (late p) x = _ from h).symm.trans hp.coe_toFinset.symm))

private theorem mass_transport_joint (L : ℕ) (y b : ℝ≥0)
    (f : ClockPair → Site → Site → ℝ≥0∞)
    (hm : ∀ x z, AEMeasurable (fun p => f p x z) (joint L y b))
    (hs : ∀ p a x z, f (shiftConfig a p.1,shiftConfig a p.2) (a + x) (a + z) = f p x z) :
    (∫⁻ p, ∑' z : Site, f p 0 z ∂joint L y b) = ∫⁻ p, ∑' x : Site, f p x 0 ∂joint L y b := by
  rw [lintegral_tsum (hm 0),lintegral_tsum (fun x => hm x 0), ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun x => ?_
  have h : MeasurePreserving (fun p : ClockPair => (shiftConfig (-x) p.1, shiftConfig (-x) p.2))
      (joint L y b) (joint L y b) :=
    (measurePreserving_shiftConfig L y (-x)).prod (measurePreserving_shiftConfig L (b-y) (-x))
  have he : (∫⁻ p, f (shiftConfig (-x) p.1, shiftConfig (-x) p.2) 0 (-x) ∂joint L y b) =
      ∫⁻ p, f p 0 (-x) ∂joint L y b :=
    have hmeas : AEMeasurable (fun p => f p 0 (-x))
        ((joint L y b).map (fun p => (shiftConfig (-x) p.1,shiftConfig (-x) p.2))) := by
      rw [h.map_eq]; exact hm 0 (-x)
    calc _ = ∫⁻ p, f p 0 (-x) ∂(joint L y b).map
          (fun p => (shiftConfig (-x) p.1,shiftConfig (-x) p.2)) :=
        (lintegral_map' hmeas h.measurable.aemeasurable).symm
      _ = _ := by rw [h.map_eq]
  change (∫⁻ p, f p 0 (-x) ∂joint L y b) = _
  rw [← he]
  exact lintegral_congr fun p => by simpa only [neg_add_cancel,add_zero] using hs p (-x) x 0

private abbrev present (A : Set Site) :=
  ∀ n : ℕ, (none : Option ℕ) = some n →
    A ⊆ (Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ)) : Finset Site)
private abbrev others (σ : Config) (A : Set Site) :=
  {B : Set Site | B ∈ clusters σ ∧ B ≠ A ∧ present B}
private noncomputable abbrev row (p : ClockPair) (F : Set Site → Set Site → ℝ≥0∞) :=
  let A := cluster (late p) 0
  (∑' B : others (late p) A, F A B) / size A

open Classical in
private theorem reroot_pair_joint {L : ℕ} {y b : ℝ≥0} (hyb : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F : ClockPair → Set Site → Set Site → ℝ≥0∞)
    (hm : ∀ A B : Finset Site, AEMeasurable (fun p => F p A B) (joint L y b))
    (hs : ∀ p z A B, F (shiftConfig z p.1,shiftConfig z p.2) (Auxiliary839.moved z A) (Auxiliary839.moved z B) = F p A B) :
    (∫⁻ p, row p (F p) ∂joint L y b) =
      ∫⁻ p, row p (fun B A => F p A B) ∂joint L y b := by
  let G (p : ClockPair) (A B : Set Site) := F p A B / size A / size B
  let f (p : ClockPair) (x z : Site) :=
    let A := cluster (late p) x
    let B := cluster (late p) z
    if A = B then 0 else G p A B
  have hf := ae_finite_late hyb hb
  have hm' (x z : Site) : AEMeasurable (fun p => f p x z) (joint L y b) := by
    refine ae_cluster_elim x (hf.mono fun p hp => hp x)
      (fun A p => if A = cluster (late p) z then 0 else G p A (cluster (late p) z)) fun A => ?_
    refine ae_cluster_elim z (hf.mono fun p hp => hp z)
      (fun B p => if (A : Set Site) = B then 0 else G p A B) fun B => ?_
    split_ifs
    · exact aemeasurable_const
    · exact ((hm A B).div_const _).div_const _
  have hs' (p : ClockPair) (a x z : Site) :
      f (shiftConfig a p.1,shiftConfig a p.2) (a+x) (a+z) = f p x z := by
    dsimp only [f,G]
    have hj : late (shiftConfig a p.1,shiftConfig a p.2) = shiftConfig a (late p) := by
      funext e
      obtain ⟨d,rfl⟩ := (bondTranslate a).surjective e
      simp only [late,shiftConfig_apply_bondTranslate]
    rw [hj,
      add_comm a x,add_comm a z,cluster_shiftConfig,cluster_shiftConfig]
    refine if_congr (add_left_injective a).image_injective.eq_iff rfl ?_
    have he := hs p a (cluster (late p) x) (cluster (late p) z)
    rw [show (· + a) '' cluster (late p) x = Auxiliary839.moved a (cluster (late p) x) from rfl,
      show (· + a) '' cluster (late p) z = Auxiliary839.moved a (cluster (late p) z) from rfl,he]
    change _ / (((· + a) '' cluster (late p) x).encard : ℝ≥0∞) /
      (((· + a) '' cluster (late p) z).encard : ℝ≥0∞) = _
    rw [(add_left_injective a).encard_image,(add_left_injective a).encard_image]
  have hc (σ : Config) (A : Set Site) (hA : A ∈ clusters σ) (hf : ∀ x, (cluster σ x).Finite) :
      size A ≠ 0 ∧ size A ≠ ⊤ := by
    obtain ⟨x,rfl⟩ := hA
    refine ⟨fun h => Set.encard_ne_zero_of_mem (mem_cluster_self σ x) (ENat.toENNReal_eq_zero.mp h),?_⟩
    rw [size,(hf x).encard_eq_coe]
    simp
  let c (σ : Config) (A : Set Site) : {B : Set Site // B ∈ clusters σ ∧ B ≠ A} ≃ others σ A :=
    (Equiv.refl _).subtypeEquiv (fun B => by simp [others,present])
  have hout (p : ClockPair) (hp : ∀ x, (cluster (late p) x).Finite)
      (F' : Set Site → Set Site → ℝ≥0∞) :
      (∑' z, if cluster (late p) z = cluster (late p) 0 then 0 else
        F' (cluster (late p) 0) (cluster (late p) z) / size (cluster (late p) z)) =
      ∑' B : others (late p) (cluster (late p) 0),
        F' (cluster (late p) 0) B := by
    let A := cluster (late p) 0
    refine (Auxiliary45.tsum_cluster_partition_except (late p) A (fun B => F' A B / size B)).trans ?_
    refine (tsum_congr fun B => ?_).trans ((c (late p) A).tsum_eq (fun B => F' A B.1))
    obtain ⟨h₀,hfin'⟩ := hc (late p) B.1 B.2.1 hp
    exact ENNReal.mul_div_cancel h₀ hfin'
  calc
    _ = ∫⁻ p, ∑' z, f p 0 z ∂joint L y b := by
      apply lintegral_congr_ae
      filter_upwards [hf] with p hp
      refine Eq.trans ?_ ((hout p hp (fun A B => F p A B / size A)).symm.trans ?_)
      · simp only [row,div_eq_mul_inv,ENNReal.tsum_mul_right]
      · exact tsum_congr fun z => by simp only [f,G,eq_comm]
    _ = ∫⁻ p, ∑' x, f p x 0 ∂joint L y b := mass_transport_joint L y b f hm' hs'
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hf] with p hp
      refine Eq.trans ?_ ((hout p hp (fun B A => F p A B / size B)).trans ?_)
      · exact tsum_congr fun x => by simp only [f,G,div_eq_mul_inv,mul_right_comm]
      · simp only [row,div_eq_mul_inv,ENNReal.tsum_mul_right]

private theorem size_ne_zero (σ : Config) (x : Site) : size (cluster σ x) ≠ 0 :=
  fun h => Set.encard_ne_zero_of_mem (mem_cluster_self σ x) (ENat.toENNReal_eq_zero.mp h)

private theorem size_ne_top {A : Set Site} (hA : A.Finite) : size A ≠ ⊤ := by
  rw [size, hA.encard_eq_coe]
  simp

private theorem cap_le_size {M : ℝ} (hM : 0 < M) (A : Set Site) : cap M A ≤ size A := by
  by_cases hA : size A = ⊤
  · rw [hA]
    exact le_top
  · calc
      cap M A ≤ ENNReal.ofReal (size A).toReal := ENNReal.ofReal_le_ofReal (capReal_le hM)
      _ = size A := ENNReal.ofReal_toReal hA

private abbrev Tuple := Fin 3 → Site

private theorem tuple_tsum (A : Set Site) (f : Tuple → ℝ≥0∞) :
    (∑' u : Fin 3 → A, f (fun i => (u i).1)) =
      ∑' u : Tuple, if ∀ i, u i ∈ A then f u else 0 := by
  let e : (Fin 3 → A) ≃ {u : Tuple // ∀ i, u i ∈ A} :=
    ⟨fun u => ⟨fun i => (u i).1, fun i => (u i).2⟩,
      fun u i => ⟨u.1 i, u.2 i⟩, fun _ => rfl, fun _ => rfl⟩
  refine (e.tsum_eq (fun u => f u.1)).trans ?_
  refine (tsum_subtype {u : Tuple | ∀ i, u i ∈ A} f).trans ?_
  exact tsum_congr fun u => by by_cases h : ∀ i, u i ∈ A <;> simp [h]

private theorem label_component {σ : Config} {B : Set Site} {x : Site}
    (hB : B ∈ clusters σ) (hx : x ∈ B) : cluster σ x = B := by
  obtain ⟨y, rfl⟩ := hB
  exact cluster_eq_of_mem hx

private theorem tsum_choose_cluster (σ : Config) (B : Set Site) (hB : B ∈ clusters σ)
    (x : Site) (F : Set Site → ℝ≥0∞) :
    (∑' A : others σ B, if x ∈ A.1 then F A.1 else 0) =
      if x ∉ B then F (cluster σ x) else 0 := by
  by_cases hx : x ∈ B
  · rw [ite_eq_right (not_not_intro hx)]
    apply tsum_eq_zero_iff.mpr
    intro A
    exact ite_eq_right (fun h => A.2.2.1 ((label_component A.2.1 h).symm.trans
      (label_component hB hx)))
  · rw [ite_eq_left hx]
    let A : others σ B := ⟨cluster σ x, ⟨x, rfl⟩,
      fun h => hx (h ▸ mem_cluster_self σ x), fun n hn => by cases hn⟩
    rw [tsum_eq_single A]
    · exact ite_eq_left (mem_cluster_self σ x)
    · intro D hD
      exact ite_eq_right (fun h => hD (Subtype.ext (label_component D.2.1 h).symm))

private theorem tsum_choose_tuple (σ : Config) (B : Set Site) (hB : B ∈ clusters σ)
    (u : Tuple) (F : Set Site → ℝ≥0∞) :
    (∑' A : others σ B, if ∀ i, u i ∈ A.1 then F A.1 else 0) =
      if u 0 ∉ B ∧ (∀ i, u i ∈ cluster σ (u 0)) then F (cluster σ (u 0)) else 0 := by
  calc
    _ = ∑' A : others σ B, if u 0 ∈ A.1 then
        (if ∀ i, u i ∈ cluster σ (u 0) then F A.1 else 0) else 0 := by
      refine tsum_congr fun A => ?_
      by_cases h : u 0 ∈ A.1
      · rw [ite_eq_left h, label_component A.2.1 h]
      · rw [ite_eq_right h, ite_eq_right (fun hh => h (hh 0))]
    _ = _ := by
      rw [tsum_choose_cluster σ B hB (u 0) (fun A =>
        if ∀ i, u i ∈ cluster σ (u 0) then F A else 0)]
      split_ifs <;> simp_all

private theorem size_meas (x : Site) : Measurable (fun σ : Config => size (cluster σ x)) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)

private theorem cap_meas (M : ℝ) : Measurable (cap M : Set Site → ℝ≥0∞) := by
  unfold cap
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.sub
    (((Bridge.measurable_coe_encard.ennreal_toReal.neg).div_const M).exp)))

private theorem contacts_meas (L : ℕ) (u v : Tuple) :
    Measurable (fun σ : Config => Auxiliary839.contacts L σ u v) := by
  have hs (u : Tuple) : MeasurableSet {σ : Config | Auxiliary839.sep σ u} := by
    have h : {σ : Config | Auxiliary839.sep σ u} = ⋂ i : Fin 3, ⋂ j : Fin 3,
        {σ : Config | u j ∈ cluster σ (u i) → i = j} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Auxiliary839.sep, Function.Injective]
      exact forall_congr' fun i => forall_congr' fun j => imp_congr
        ⟨fun he => he ▸ mem_cluster_self σ (u j), fun hm => (cluster_eq_of_mem hm).symm⟩ Iff.rfl
    rw [h]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (Bridge.measurable_cluster (u i) (measurableSet_mem (u j))).compl
  exact measurable_const.ite ((hs u).inter (hs v)) measurable_const

private theorem cluster_update_id_of_missing {σ : Config} {e : Bond} {x : Site}
    (h : ∀ a ∈ e.1, a ∉ cluster σ x) :
    cluster (Function.update σ e true) x = cluster σ x :=
  (Auxiliary631.cluster_update_true_subset (Or.inr h)).antisymm
    (cluster_mono (Auxiliary631.le_update_true σ e) x)

open Auxiliary839 (volK contacts)

private abbrev nextClusters (σ : Config) (A B : Set Site) :=
  {C : Set Site | C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧ present C}

private noncomputable abbrev volPair (L : ℕ) (M : ℝ) (p : ClockPair) (A B : Set Site) :=
  ∑' C : nextClusters (late p) A B, volK L M p.1 A B C

private noncomputable abbrev contactRow (L : ℕ) (ω : Config) (u : Tuple) (B : Set Site) :=
  ∑' v : Fin 3 → B, contacts L ω u (fun i => (v i).1)

private abbrev linkAt (e : Bond) (A C : Set Site) :=
  ∃ a ∈ A, ∃ c ∈ C, e.1 = s(a, c)

private abbrev dropBond (e : Bond) (σ : Config) := Function.update σ e false

private noncomputable abbrev cutScore (L : ℕ) (M : ℝ) (B : Finset Site) (e : Bond)
    (u : Tuple) (w : Site) (p : ClockPair) : ℝ≥0∞ :=
  let θ := dropBond e (late p)
  let A := cluster θ (u 0)
  let C := cluster θ w
  if cluster θ 0 = (B : Set Site) ∧ u 0 ∉ B ∧ w ∉ B ∧ C ≠ A ∧
      linkAt e A C ∧ (∀ i, u i ∈ A) then
    (cap M B / size B) * capDensity M A C * contactRow L (dropBond e p.1) u B
  else 0

private theorem mem_cluster_meas (x y : Site) :
    MeasurableSet {σ : Config | y ∈ cluster σ x} :=
  Bridge.measurable_cluster x (measurableSet_mem y)

private theorem cluster_ne_meas (x y : Site) :
    MeasurableSet {σ : Config | cluster σ x ≠ cluster σ y} := by
  convert (mem_cluster_meas x y).compl using 1
  ext σ
  change (cluster σ x ≠ cluster σ y) ↔ y ∉ cluster σ x
  exact not_congr ⟨fun h => h.symm ▸ mem_cluster_self σ y, fun h => (cluster_eq_of_mem h).symm⟩

private theorem link_meas (e : Bond) (x w : Site) :
    MeasurableSet {σ : Config | linkAt e (cluster σ x) (cluster σ w)} := by
  have h : {σ : Config | linkAt e (cluster σ x) (cluster σ w)} =
      ⋃ a : Site, ⋃ c : Site, {σ : Config | a ∈ cluster σ x ∧ c ∈ cluster σ w ∧ e.1 = s(a, c)} := by
    ext σ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, linkAt]
    tauto
  rw [h]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun c => (mem_cluster_meas x a).inter
    ((mem_cluster_meas w c).inter (MeasurableSet.const _))

private theorem cutScore_meas (L : ℕ) (M : ℝ) (B : Finset Site) (e : Bond) (u : Tuple) (w : Site) :
    Measurable (cutScore L M B e u w) := by
  have hd : Measurable (dropBond e) := by fun_prop
  have hθ := hd.comp Auxiliary243.measurable_late
  have hA := (Bridge.measurable_cluster (u 0)).comp hθ
  have hC := (Bridge.measurable_cluster w).comp hθ
  have hden : Measurable (fun p => capDensity M (cluster (dropBond e (late p)) (u 0))
      (cluster (dropBond e (late p)) w)) :=
    ((cap_meas M).comp (hA.union hC) |>.sub ((cap_meas M).comp hA)).div
      ((size_meas w).comp hθ)
  have htuple : MeasurableSet {σ : Config | ∀ i, u i ∈ cluster σ (u 0)} := by
    simpa only [← Set.ofPred_forall] using
      MeasurableSet.iInter (fun i : Fin 3 => mem_cluster_meas (u 0) (u i))
  have hgate := (measurableSet_cluster_eq 0 B).inter ((MeasurableSet.const (u 0 ∉ B)).inter
      ((MeasurableSet.const (w ∉ B)).inter ((cluster_ne_meas w (u 0)).inter
        ((link_meas e (u 0) w).inter htuple))))
  exact ((measurable_const.mul hden).mul (Measurable.tsum fun v : Fin 3 → (B : Set Site) =>
    (contacts_meas L u (fun i => (v i).1)).comp (hd.comp measurable_fst))).ite
    (hgate.preimage hθ) measurable_const

private theorem drop_late_first (e : Bond) (ω η : Config) :
    dropBond e (late (Function.update ω e true, η)) = dropBond e (late (ω, η)) := by
  funext a
  by_cases h : a = e
  · subst a
    simp [dropBond]
  · simp [dropBond, late, Function.update_of_ne h]

private theorem drop_late_second (e : Bond) (ω η : Config) :
    dropBond e (late (ω, Function.update η e true)) = dropBond e (late (ω, η)) := by
  funext a
  by_cases h : a = e
  · subst a
    simp [dropBond]
  · simp [dropBond, late, Function.update_of_ne h]

private noncomputable abbrev switchFactor (L : ℕ) (b : ℝ≥0) :=
  entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)

private theorem cutScore_switch {L : ℕ} {y b : ℝ≥0} (hL : 1 ≤ L) (hy : y ≤ b) (hb : 0 < b)
    (M : ℝ) (B : Finset Site) (e : Bond) (u : Tuple) (w : Site) :
    ENNReal.ofReal (bondRate L e) *
        (∫⁻ p, (if late p e = false then cutScore L M B e u w p else 0) ∂joint L y b) ≤
      ENNReal.ofReal (switchFactor L b) *
        (∫⁻ p, (if late p e = true then cutScore L M B e u w p else 0) ∂joint L y b) := by
  rcases Auxiliary631.bondRate_eq_zero_or (L := L) e with hr | hr
  · rw [hr]
    apply le_of_eq (switch_joint L hy hb e hr (entryJ_pos hL) _ (cutScore_meas L M B e u w) ?_ ?_)
    · intro ω η
      simp only [cutScore, drop_late_first, dropBond, Function.update_idem]
    · intro ω η
      simp only [cutScore, drop_late_second]
  · rw [hr, ENNReal.ofReal_zero, zero_mul]
    exact bot_le

private theorem early_le_late (p : ClockPair) : p.1 ≤ late p := by
  intro e
  cases h : p.1 e <;> simp [late, h]

private theorem early_conn_drop {ω σ : Config} (hω : ω ≤ σ) {e : Bond} {a c x z : Site}
    (he : e.1 = s(a, c)) (hz : z ∈ cluster (dropBond e σ) x)
    (hd : ¬(a ∈ cluster (dropBond e σ) x ∧ c ∈ cluster (dropBond e σ) x)) :
    z ∈ cluster ω x ↔ z ∈ cluster (dropBond e ω) x := by
  refine ⟨fun h => ?_, fun h => cluster_mono (Auxiliary108.update_false_le ω e) x h⟩
  rcases Auxiliary631.cluster_remove_cases he x h with h' | ⟨hx, hy⟩
  · exact h'
  · have hle := update_false_le_update_false hω e
    have hcl : cluster (dropBond e σ) z = cluster (dropBond e σ) x := cluster_eq_of_mem hz
    rcases hx with ha | hc <;> rcases hy with hza | hzc
    · exact ha.trans hza
    · exact False.elim (hd ⟨cluster_mono hle x ha,
        hcl ▸ cluster_mono hle z ((mem_cluster_comm _ _ _).mp hzc)⟩)
    · exact False.elim (hd ⟨hcl ▸ cluster_mono hle z ((mem_cluster_comm _ _ _).mp hza),
        cluster_mono hle x hc⟩)
    · exact hc.trans hzc

private theorem sep_drop {ω σ : Config} (hω : ω ≤ σ) {e : Bond} {a c x : Site}
    (he : e.1 = s(a, c)) (u : Tuple) (hu : ∀ i, u i ∈ cluster (dropBond e σ) x)
    (hd : ¬(a ∈ cluster (dropBond e σ) x ∧ c ∈ cluster (dropBond e σ) x)) :
    Auxiliary839.sep (dropBond e ω) u ↔ Auxiliary839.sep ω u := by
  unfold Auxiliary839.sep Function.Injective
  refine forall_congr' fun i => forall_congr' fun j => imp_congr ?_ Iff.rfl
  have hi := cluster_eq_of_mem (hu i)
  have hconn := early_conn_drop hω he (hi.symm ▸ hu j) (hi.symm ▸ hd)
  have eq_iff (τ : Config) : cluster τ (u i) = cluster τ (u j) ↔ u j ∈ cluster τ (u i) :=
    ⟨fun h => h.symm ▸ mem_cluster_self τ (u j), fun h => (cluster_eq_of_mem h).symm⟩
  exact (eq_iff _).trans (hconn.symm.trans (eq_iff _).symm)

private theorem outside_cluster {σ : Config} {B : Finset Site}
    (hB : cluster σ 0 = (B : Set Site)) {x : Site} (hx : x ∉ B)
    {z : Site} (hz : z ∈ cluster σ x) : z ∉ B := by
  intro h
  have he := cluster_eq_of_mem (show z ∈ cluster σ 0 from hB.symm ▸ h)
  have he' := cluster_eq_of_mem hz
  exact hx (show x ∈ (B : Set Site) from (he'.symm.trans (he.trans hB)) ▸ mem_cluster_self σ x)

private theorem late_shift (z : Site) (p : ClockPair) :
    late (shiftConfig z p.1, shiftConfig z p.2) = shiftConfig z (late p) := by
  funext e
  obtain ⟨d,rfl⟩ := (bondTranslate z).surjective e
  simp only [late, shiftConfig_apply_bondTranslate]

private theorem volume_zero (L : ℕ) (M : ℝ) (y : ℝ≥0) :
    (∫⁻ p, row p (volPair L M p) ∂joint L y y) = 0 := by
  change (∫⁻ p, row p (volPair L M p) ∂(percolationMeasure L y).prod (percolationMeasure L (y - y))) = 0
  rw [tsub_self, Auxiliary243.percolationMeasure_zero]
  have hae : ∀ᵐ p ∂(percolationMeasure L y).prod (Measure.dirac (fun _ : Bond => false)),
      p.2 = fun _ => false :=
    Measure.quasiMeasurePreserving_snd.ae ((ae_dirac_iff (measurableSet_singleton _)).2 rfl)
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [hae] with p hp
  have hl : late p = p.1 := by funext e; simp [late, hp]
  have hz (B : Set Site) : Auxiliary839.marks (cluster (late p) 0) B (contacts L p.1) = 0 :=
    Auxiliary243.tri_zero L p.1 _ _ (congrArg (fun ω => cluster ω 0) hl)
  simp only [row, volPair, volK, hz, mul_zero, tsum_zero, ENNReal.zero_div]

end Auxiliary888
end Z6
