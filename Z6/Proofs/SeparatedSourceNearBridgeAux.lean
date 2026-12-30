module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import all Z6.Proofs.SeparatedTripleLatticeVolume
import all Z6.Proofs.SeparatedTripleLatticeVolumeAux
import all Z6.Proofs.TripleGeneratorFreeBoxLimit
import all Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import all Z6.Proofs.CycleLongStretchSmallPieceMassAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Pivotal geometry and scale for the separated source term

We count the pivotal cuts in each small component before transferring them to the two paths to the
volume mark.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1010

open Auxiliary839 (Site Config ClockPair cap late joint moved marks weight testedSource)
open Auxiliary2965 (size)
open Auxiliary888 (Tuple dropBond label_component mem_cluster_meas cluster_ne_meas)
open Auxiliary374 (shortStretch)

private noncomputable def rate (L : ℕ) (b : ℝ≥0) : ℝ :=
  entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)

private theorem rate_bounds {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (1 / 2 : ℝ) ≤ b) : 0 < rate L b ∧ rate L b ≤ 2 := by
  have hj := entryJ_pos hL
  have hgap : (b : ℝ) * entryJ L ≤ Real.exp ((b : ℝ) * entryJ L) - 1 := by
    linarith [Real.add_one_le_exp ((b : ℝ) * entryJ L)]
  have hb' : 0 < (b : ℝ) := by linarith
  have he := (mul_pos hb' hj).trans_le hgap
  exact ⟨div_pos hj he, (div_le_iff₀ he).mpr
    (by linarith [mul_le_mul_of_nonneg_right hb hj.le])⟩

private theorem parameters (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T →
      ∀ βy : ℝ≥0, chiReal L βy = chiReal L β * flowLambda L β ^ (2 * (11 / 5000 : ℝ)) →
      ∀ b ∈ Set.Icc βy β,
        0 < flowLambda L β ∧ (1 / 2 : ℝ) ≤ b ∧ 0 < flowG L b ∧
        64 ≤ ⌈(flowG L b * chiReal L b / rate L b) * flowLambda L β ^ (23 / 1000 : ℝ)⌉₊ := by
  obtain ⟨Lrec, hrec⟩ := stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₁
  obtain ⟨c, hc, Lg, hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  let cg : ℝ := min c (1 / 2)
  have hcg : 0 < cg := lt_min hc (by norm_num)
  let C : ℝ := max 1 (c₀⁻¹ + 22)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_log_rangeCount.eventually_ge_atTop
    (max 8 (max (2 * Real.log C) (4 * Real.log (128 / cg))))) :
    ∀ᶠ L : ℕ in atTop,
      max 8 (max (2 * Real.log C) (4 * Real.log (128 / cg))) ≤ Real.log (rangeCount L))
  refine ⟨max 1 (max N (max Lrec Lg)), by simp, ?_⟩
  intro L hL T H β hβ ht hT βy hy b hb
  simp only [max_le_iff] at hL
  obtain ⟨hL, hNL, hLr, hLg⟩ := hL
  let t := flowTime L β
  let D : ℝ := rangeCount L
  have hD : (1 : ℝ) ≤ D := by unfold D; exact_mod_cast (show 1 ≤ rangeCount L from rangeCount_pos hL)
  have hlog := hN L hNL
  simp only [max_le_iff] at hlog
  have hlogt : Real.log D ≤ t := by
    have hraw := ht
    rw [entryS0_eq] at hraw
    nlinarith [sq_nonneg (Real.log D)]
  have htlarge : 8 ≤ t := hlog.1.trans hlogt
  have hDexp : D ≤ Real.exp (t / 2) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hD)]
    apply Real.exp_le_exp.mpr
    have hraw := ht
    rw [entryS0_eq] at hraw
    nlinarith [sq_nonneg (Real.log D)]
  have htC : C ≤ Real.exp (t / 2) := by
    rw [← Real.exp_log (show 0 < C from zero_lt_one.trans_le (le_max_left 1 _))]
    apply Real.exp_le_exp.mpr
    linarith [hlog.2.1.trans hlogt]
  have hcexp : 11 * t ≤ 22 * Real.exp (t / 2) := by
    linarith [Real.add_one_le_exp (t / 2)]
  have hbound : c₀⁻¹ * D + 11 * t ≤ Real.exp t := calc
    _ ≤ C * Real.exp (t / 2) := by
      have h₁ := mul_le_mul_of_nonneg_left hDexp (inv_nonneg.mpr hc₀.le)
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right 1 (c₀⁻¹ + 22))
        (Real.exp_pos (t / 2)).le
      linarith
    _ ≤ Real.exp (t / 2) * Real.exp (t / 2) :=
      mul_le_mul_of_nonneg_right htC (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨b₀, hb₀h, hb₀β, hb₀t⟩ := Auxiliary269.exists_entry_time hL hβ ht
  let b0 : ℝ≥0 := ⟨b₀, by linarith⟩
  have h0β : b0 ≤ β := hb₀β
  have h0c : (b0 : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr h0β).trans_lt hβ
  have h0t : flowTime L b0 = entryS0 L := hb₀t
  have h0early := H.2 b0 h0c (by rw [h0t]; linarith [Auxiliary269.one_le_entryS0 hL]) h0t.le
  have hlow (a : ℝ≥0) (ha : a ≤ β) (hat : entryS0 L ≤ flowTime L a)
      (ha' : 0 < (a : ℝ)) : Real.exp (-t) ≤ flowLambda L a := by
    have hasub := (ENNReal.coe_le_coe.mpr ha).trans_lt hβ
    have ham := Auxiliary269.time_mono ha (susceptibility_lt_top hβ).ne
    have hl := flowLambda_pos hL ha' (by simpa using hasub)
    have h0 := h0early.2.1
    have h00 := mul_pos hc₀ (entryJ_pos hL)
    have h0inv : (flowLambda L b0)⁻¹ ≤ c₀⁻¹ * D := by
      simpa [D, entryJ, mul_comm] using (inv_anti₀ h00 h0)
    have hcut := (hrec L hLr T H b0 h0c h0t a hasub hat (ham.trans hT)).2
    have h11 : (21 / 2 + δ) * (flowTime L a - entryS0 L) ≤ 11 * t := by
      calc
        _ ≤ 11 * (flowTime L a - entryS0 L) := by
          gcongr
          exact (show 21 / 2 + δ ≤ 11 by linarith [H.1.2.1])
        _ ≤ _ := by linarith [Auxiliary269.one_le_entryS0 hL]
    have hi : (flowLambda L a)⁻¹ ≤ Real.exp t :=
      (hcut.trans (add_le_add h0inv h11)).trans hbound
    rw [Real.exp_neg]
    simpa using (inv_anti₀ (inv_pos.mpr hl) hi)
  have hβ0 : 0 < (β : ℝ) := by linarith [hb₀β, hb₀h]
  have hd := flowLambda_pos hL hβ0 (by simpa using hβ)
  have hdt := hlow β le_rfl ht hβ0
  have hyc : (βy : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hb.1.trans hb.2)).trans_lt hβ
  have hytime : flowTime L βy = t + (2 * (11 / 5000 : ℝ)) * Real.log (flowLambda L β) := by
    change Real.log (chiReal L βy) = _
    rw [hy, Real.log_mul (chiReal_pos (by simpa using hβ)).ne'
      (Real.rpow_pos_of_pos hd _).ne', Real.log_rpow hd]
    rfl
  have htneg : -t ≤ Real.log (flowLambda L β) := by
    simpa using Real.log_le_log (Real.exp_pos (-t)) hdt
  have hbt := Auxiliary269.time_mono hb.1 (susceptibility_lt_top
    ((ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ)).ne
  have hbt' : 3 * t / 4 ≤ flowTime L b := by
    rw [hytime] at hbt
    linarith
  have hbsub : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
  have hbT := (Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne).trans hT
  have hhalf : entryS0 L / 2 ≤ flowTime L b := by linarith
  have hbG : (1 / 2 : ℝ) ≤ b ∧ cg * Real.exp (-(0.287 : ℝ) * t) ≤ flowG L b := by
    by_cases hentry : flowTime L b ≤ entryS0 L
    · obtain ⟨hG, _, _, hb0, _⟩ := H.2 b hbsub hhalf hentry
      refine ⟨hb0, le_trans ?_ hG⟩
      have hle : Real.exp (-(0.287 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact (mul_le_of_le_one_right hcg.le hle).trans (min_le_right _ _)
    · have hpost := le_of_lt (lt_of_not_ge hentry)
      obtain ⟨_, hhalf', hbβ, _⟩ := Auxiliary269.exists_entry_time hL hbsub hpost
      have hb0 : (1 / 2 : ℝ) ≤ b := hhalf'.trans hbβ
      have hdl := hlow b hb.2 hpost (by linarith)
      have hG := (hg L hLg T H b0 h0c h0t b hbsub hpost hbT).2.2
      refine ⟨hb0, le_trans ?_ hG⟩
      calc
        _ = cg * (Real.exp (-t)) ^ (0.287 : ℝ) := by rw [← Real.exp_mul]; ring_nf
        _ ≤ _ := mul_le_mul (min_le_left _ _)
          (Real.rpow_le_rpow (Real.exp_pos _).le hdl (by norm_num))
          (Real.rpow_nonneg (Real.exp_pos _).le _) hc.le
  have hgb : 0 < flowG L b := (mul_pos hcg (Real.exp_pos _)).trans_le hbG.2
  have hr := rate_bounds hL hbG.1
  have hχ : Real.exp (3 * t / 4) ≤ chiReal L b := by
    rw [← exp_flowTime (by simpa using hbsub)]
    exact Real.exp_le_exp.mpr hbt'
  have hdp : Real.exp (-(23 / 1000 : ℝ) * t) ≤ flowLambda L β ^ (23 / 1000 : ℝ) := by
    rw [show -(23 / 1000 : ℝ) * t = -t * (23 / 1000) by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hdt (by norm_num)
  refine ⟨hd, hbG.1, hgb, (Nat.add_one_le_ceil_iff (n := 63)).2 ?_⟩
  norm_num
  have hexp : 128 / cg ≤ Real.exp (t / 4) := by
    rw [← Real.exp_log (div_pos (by norm_num) hcg)]
    exact Real.exp_le_exp.mpr (by linarith [hlog.2.2.trans hlogt])
  calc
    (63 : ℝ) < (cg / 2) * Real.exp (t / 4) := by
      have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ cg / 2 by positivity)
      have htwo : cg / 2 * (128 / cg) = 64 := by field_simp; ring
      linarith
    _ ≤ (cg / 2) * Real.exp ((3 / 4 - 0.287 - 23 / 1000) * t) := by
      gcongr
      linarith
    _ = (cg * Real.exp (-(0.287 : ℝ) * t) * Real.exp (3 * t / 4) / 2) *
        Real.exp (-(23 / 1000 : ℝ) * t) := by
      rw [show (3 / 4 - 0.287 - 23 / 1000 : ℝ) * t =
        -(0.287 : ℝ) * t + 3 * t / 4 + -(23 / 1000 : ℝ) * t by ring]
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      have hle := hbG.2
      have hle' := hr.2
      have hpos := hr.1
      have hcp := (Real.exp_pos _).trans_le hχ
      gcongr

open SimpleGraph
open TreeWitnesses (openGraph)
open Auxiliary374 (work_inside pivot_side update_le pivot_ends pivot_index reach_iff cut stretch_of_internal_pivots mem_same_cluster piv_symm)

private abbrev side (σ : Config) (u : Site) (e : Bond) := cluster (dropBond e σ) u
private abbrev lowerCuts (σ : Config) (u v : Site) (e : Bond) :=
  {f ∈ pivotalBonds σ u v | side σ u f ⊆ side σ u e}

private def far (m : ℕ) (R : ℝ) (σ : Config) (u v : Site) :=
  m ≤ pivotalDist σ u v ∧ ∃ e ∈ pivotalBonds σ u v,
    m ≤ 3 * (lowerCuts σ u v e).ncard ∧ 3 * (lowerCuts σ u v e).ncard ≤ 2 * m ∧
    size (side σ u e) ⊓ size (side σ v e) ≤ ENNReal.ofReal R

private theorem nested {σ : Config} {u v : Site} (p : (openGraph σ).Walk u v)
    (hp : p.IsPath) {e f : Bond} (he : e ∈ pivotalBonds σ u v)
    (hf : f ∈ pivotalBonds σ u v) (hlt : p.edges.idxOf f.1 < p.edges.idxOf e.1) :
    side σ u f ⊂ side σ u e := by
  have hn : f ≠ e := fun h => (lt_irrefl _) (h ▸ hlt)
  have ha := (pivot_side p hp hf (Auxiliary21.mem_edges p he) hn.symm).2 hlt
  refine ⟨?_, ?_⟩
  · apply work_inside
    intro a b h _ hab
    exact Auxiliary631.adj_update_of_ne (fun heq => ha a (heq ▸ Sym2.mem_mk_left a b) h)
      (by obtain ⟨hne, ho⟩ := hab
          exact ⟨hne, Bool.le_iff_imp.mp (update_le σ f _) ho⟩)
  · obtain ⟨_, _, w, hw, _, hwu⟩ := pivot_ends hf
    exact fun h => hwu (h ((pivot_side p hp he (Auxiliary21.mem_edges p hf) hn).1 hlt w hw))

private theorem many_inside {σ : Config} {u v : Site} {m k : ℕ} {R : ℝ}
    (h : far m R σ u v) (hk : 6*k + 3 ≤ m) :
    ∃ e ∈ pivotalBonds σ u v, ∃ x, size (side σ x e) ≤ ENNReal.ofReal R ∧
      2*k ≤ ({g ∈ pivotalBonds σ u v | ∀ a ∈ g.1, a ∈ side σ x e} : Set Bond).ncard := by
  obtain ⟨hn,e,he,hl,hr,hsize⟩ := h
  obtain ⟨p,hp⟩ := (reach_iff.mpr he.2.1).exists_isPath
  have hf := pivotalBonds_finite he.2.1
  let S := lowerCuts σ u v e
  have hS : S.Finite := hf.subset fun _ h => h.1
  have hI (x : Site) : ({g ∈ pivotalBonds σ u v | ∀ a ∈ g.1, a ∈ side σ x e} : Set Bond).Finite :=
    hf.subset fun _ h => h.1
  change m ≤ 3 * S.ncard at hl
  change 3 * S.ncard ≤ 2*m at hr
  refine ⟨e, he, ?_⟩
  rcases inf_le_iff.mp hsize with h | h
  · refine ⟨u,h,le_trans (b := (S \ {e}).ncard) ?_ (Set.ncard_le_ncard ?_ (hI _))⟩
    · have := Set.ncard_le_ncard_sdiff_add_ncard S {e}
      rw [Set.ncard_singleton] at this
      omega
    intro g hg
    have hne : g ≠ e := hg.2
    have hlt : p.edges.idxOf g.1 < p.edges.idxOf e.1 := by
      rcases lt_trichotomy (p.edges.idxOf g.1) (p.edges.idxOf e.1) with h'|h'|h'
      · exact h'
      · exact (hne (pivot_index p hg.1.1 h')).elim
      · exact ((nested p hp hg.1.1 he h').2 hg.1.2).elim
    exact ⟨hg.1.1,(pivot_side p hp he (Auxiliary21.mem_edges p hg.1.1) hne).1 hlt⟩
  · refine ⟨v,h,le_trans (b := (pivotalBonds σ u v \ S).ncard) ?_ (Set.ncard_le_ncard ?_ (hI _))⟩
    · have := Set.ncard_le_ncard_sdiff_add_ncard (pivotalBonds σ u v) S hS
      unfold pivotalDist at hn
      omega
    intro g hg
    have hne : g ≠ e := fun heq => hg.2 ⟨hg.1, heq ▸ Set.Subset.rfl⟩
    have hlt : p.edges.idxOf e.1 < p.edges.idxOf g.1 := by
      rcases lt_trichotomy (p.edges.idxOf e.1) (p.edges.idxOf g.1) with h'|h'|h'
      · exact h'
      · exact (hne (pivot_index p he h').symm).elim
      · exact (hg.2 ⟨hg.1,(nested p hp he hg.1 h').1⟩).elim
    refine ⟨hg.1, fun a ha => ?_⟩
    have hm := (Auxiliary21.mem_edges p hg.1)
    have ha' : a ∈ cluster σ u := by
      apply reach_iff.mp
      refine (p.takeUntil a ?_).reachable
      generalize g.val = d at ha hm
      induction d using Sym2.ind with
      | _ b c =>
        rcases Sym2.mem_iff.mp ha with rfl|rfl
        · exact p.fst_mem_support_of_mem_edges hm
        · exact p.snd_mem_support_of_mem_edges hm
    rw [← Auxiliary888.cut_union p hp he] at ha'
    exact ha'.resolve_left ((pivot_side p hp he hm hne).2 hlt a ha)

-- retaining the sharp factor two in its last pigeonhole step.
private theorem split_stretch {ω : Config} {u v z x : Site} {b : Finset Bond}
    (hb : (b : Set Bond) ⊆ pivotalBonds ω u v)
    (huv : v ∈ cluster ω u) (huz : z ∈ cluster ω u) {m : ℕ} (hm : 2 ≤ m) {R : ℝ}
    (hsize : ((cluster (cut ω b) x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R)
    (hn : 2 * m ≤ ({e ∈ pivotalBonds ω u v |
      ∀ a ∈ e.1, a ∈ cluster (cut ω b) x} : Set Bond).ncard) :
    shortStretch ω u z m R ∨ shortStretch ω v z m R := by
  let S : Set Bond := {e ∈ pivotalBonds ω u v | ∀ a ∈ e.1, a ∈ cluster (cut ω b) x}
  let U := {e ∈ S | e ∈ pivotalBonds ω u z}
  let V := {e ∈ S | e ∈ pivotalBonds ω v z}
  have hvz := mem_same_cluster huv huz
  have hsub : S ⊆ U ∪ V := by
    intro e he
    by_cases h : e ∈ pivotalBonds ω u z
    · exact Or.inl ⟨he, h⟩
    · refine Or.inr ⟨he, he.1.1, hvz, ?_⟩
      intro hvc
      have huc : z ∈ cluster (Function.update ω e false) u := by
        by_contra hnot
        exact h ⟨he.1.1, huz, hnot⟩
      exact he.1.2.2 (huc.trans ((mem_cluster_comm _ _ _).mp hvc))
  have hfin : S.Finite := (pivotalBonds_finite huv).subset (fun _ he => he.1)
  have hcard := (Set.ncard_le_ncard hsub
    ((show U.Finite from hfin.subset fun _ h => h.1).union
      (show V.Finite from hfin.subset fun _ h => h.1))).trans
    (Set.ncard_union_le U V)
  by_cases hu : m ≤ U.ncard
  · exact Or.inl (stretch_of_internal_pivots hb huv huz hm hsize (by
      convert hu using 2
      ext e
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩))
  · have hv : m ≤ V.ncard := by change _ ≤ S.ncard at hn; omega
    rw [piv_symm ω u v] at hb
    refine Or.inr (stretch_of_internal_pivots hb ((mem_cluster_comm ω u v).mp huv)
      hvz hm hsize ?_)
    rw [← piv_symm ω u v]
    convert hv using 2
    ext e
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

private theorem near_rank {σ : Config} {u v s : Site} {e : Bond}
    (he : e ∈ pivotalBonds σ u v) (hs : s ∈ e.1)
    (p : (openGraph σ).Walk u v) (hp : p.IsPath)
    (hc : s ∈ side σ u e) :
    (Auxiliary888.rankSet p e).ncard ≤ pivotalDist (dropBond e σ) u s + 1 := by
  have hsub : Auxiliary888.rankSet p e ⊆ insert e (pivotalBonds (dropBond e σ) u s) := by
    intro f hf
    rcases hf.2.lt_or_eq with hlt|heq
    · have hne : e ≠ f := fun h => (lt_irrefl _) (h ▸ hlt)
      have hx := (pivot_side p hp hf.1 (Auxiliary21.mem_edges p he) hne).2 hlt s hs
      refine Or.inr ⟨by rw [dropBond, Function.update_of_ne hne.symm]; exact hf.1.1, hc, ?_⟩
      exact fun h => hx (cluster_mono (update_false_le_update_false (update_le σ e) f) u h)
    · exact Or.inl (pivot_index p hf.1 heq)
  exact (Set.ncard_le_ncard hsub ((pivotalBonds_finite hc).insert e)).trans (Set.ncard_insert_le ..)

private theorem far_stretch {σ : Config} {u v t s w : Site} {e : Bond}
    (he : e ∈ pivotalBonds σ u v) (heq : e.1 = s(t,s))
    (hs : s ∈ side σ u e) (ht : t ∈ side σ v e)
    (hw : w ∈ cluster σ u) {m k : ℕ} {R : ℝ}
    (hk : 2 ≤ k) (hkm : 6*k + 3 ≤ m) (h : far m R (dropBond e σ) u s) :
    shortStretch σ u w k R ∨ shortStretch σ v w k R := by
  let θ := dropBond e σ
  have hσ : Function.update θ e true = σ := by
    rw [Function.update_idem, Function.update_eq_self_iff.mpr he.1.symm]
  have hsub : pivotalBonds θ u s ⊆ pivotalBonds σ u v := by
    intro f hf
    have hne : f ≠ e := by rintro rfl; simpa [θ,dropBond] using hf.1
    have hmiss : ∀ a ∈ e.1, a ∉ side θ u f := by
      rw [heq, Sym2.forall_mem_pair]
      refine ⟨?_, hf.2.2⟩
      exact fun h' => he.2.2 ((cluster_mono (update_le θ f) u h').trans ((mem_cluster_comm _ _ _).mp ht))
    have heq' := Auxiliary888.cluster_update_id_of_missing hmiss
    rw [Function.update_comm hne, hσ] at heq'
    refine ⟨by simpa [θ,dropBond,Function.update_of_ne hne] using hf.1, he.2.1, ?_⟩
    rw [heq']
    exact fun hv => he.2.2 (cluster_mono (update_le θ f) u hv)
  obtain ⟨f,hf,x,hx,hc⟩ := many_inside h hkm
  let b : Finset Bond := {e,f}
  have hb : (b : Set Bond) ⊆ pivotalBonds σ u v := by
    intro g hg
    simp only [b, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact he
    · exact hsub hf
  have hcut : cut σ b = dropBond f θ := by
    funext g
    by_cases h₁ : g = f <;> by_cases h₂ : g = e <;>
      simp_all only [cut,b,dropBond,θ,Function.update_apply,Finset.mem_insert, Finset.mem_singleton, ite_true, ite_false, or_true, true_or, false_or]
  apply split_stretch hb he.2.1 hw hk (x := x)
  · rwa [hcut]
  · rw [hcut]
    refine hc.trans (Set.ncard_le_ncard ?_ ((pivotalBonds_finite he.2.1).subset (fun _ h => h.1)))
    exact fun _ hg => ⟨hsub hg.1,hg.2⟩

private abbrev Test := Config → Site → Site → Prop

private structure Regular (T : Test) : Prop where
  ms : ∀ u v, MeasurableSet {σ | T σ u v}
  shift : ∀ z σ u v, T (shiftConfig z σ) (u+z) (v+z) ↔ T σ u v

private theorem piv_shift (z : Site) (σ : Config) (u v : Site) :
    pivotalDist (shiftConfig z σ) (u+z) (v+z) = pivotalDist σ u v := by
  have he : pivotalBonds (shiftConfig z σ) (u+z) (v+z) = bondTranslate z '' pivotalBonds σ u v := by
    ext e
    obtain ⟨e,rfl⟩ := (bondTranslate z).surjective e
    simp only [Auxiliary631.pivotalBonds_shift, Set.mem_image_equiv, Equiv.symm_apply_apply]
  rw [pivotalDist, he, Set.ncard_image_of_injective _ (bondTranslate z).injective, pivotalDist]

private theorem near_regular (m : ℕ) : Regular (fun σ u v => pivotalDist σ u v < m) :=
  ⟨fun u v => measurableSet_lt (Auxiliary107.pivotalDist_measurable u v) measurable_const,
    fun z σ u v => by rw [piv_shift]⟩

private theorem far_regular (m : ℕ) (R : ℝ) : Regular (far m R) := by
  constructor
  · intro u v
    unfold far
    rw [Set.ofPred_and, Set.ofPred_exists]
    refine MeasurableSet.inter (measurableSet_le measurable_const (Auxiliary107.pivotalDist_measurable u v)) ?_
    apply MeasurableSet.iUnion
    intro e
    have hm : Measurable fun σ => (lowerCuts σ u v e).ncard := by
      apply measurable_ncard.comp
      apply Measurable.of_mem
      intro g
      apply measurableSet_setOfPred.mp
      change MeasurableSet {σ | g ∈ pivotalBonds σ u v ∧ side σ u g ⊆ side σ u e}
      rw [Set.ofPred_and]
      refine MeasurableSet.inter (Auxiliary631.ms_pivotal u v g) ?_
      change MeasurableSet {σ | ∀ a, a ∈ side σ u g → a ∈ side σ u e}
      simp only [imp_iff_not_or, Set.ofPred_forall]
      exact MeasurableSet.iInter fun a => (Auxiliary631.ms_mem_cluster_update a u g false).compl.union
        (Auxiliary631.ms_mem_cluster_update a u e false)
    have hs (x : Site) : Measurable fun σ => size (side σ x e) :=
      (Auxiliary888.size_meas _).comp (Auxiliary631.measurable_update_const _ _)
    exact (Auxiliary631.ms_pivotal u v e).inter
      ((measurableSet_le measurable_const (measurable_const.mul hm)).inter
        ((measurableSet_le (measurable_const.mul hm) measurable_const).inter
          (measurableSet_le ((hs u).min (hs v)) measurable_const)))
  · intro z σ u v
    unfold far
    rw [piv_shift, ← (bondTranslate z).exists_congr_right]
    apply and_congr_right
    intro _
    apply exists_congr
    intro e
    have he : lowerCuts (shiftConfig z σ) (u+z) (v+z) (bondTranslate z e) =
        bondTranslate z '' lowerCuts σ u v e := by
      ext g
      obtain ⟨g,rfl⟩ := (bondTranslate z).surjective g
      simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, lowerCuts, Set.mem_ofPred_eq,
        Auxiliary631.pivotalBonds_shift, side, dropBond, Auxiliary631.update_shift, cluster_shiftConfig,
        Set.image_subset_image_iff (add_left_injective z)]
    simp only [he, Set.ncard_image_of_injective _ (bondTranslate z).injective, size, side,
      dropBond, Auxiliary631.update_shift, cluster_shiftConfig, (add_left_injective z).encard_image,
      Auxiliary631.pivotalBonds_shift]

private abbrev Blocks (σ : Config) (A : Set Site) :=
  {B : Set Site // B ∈ clusters σ ∧ B ≠ A}

private noncomputable abbrev row (p : ClockPair) (F : Set Site → Set Site → ℝ≥0∞) :=
  (∑' B : Blocks (late p) (cluster (late p) 0), F (cluster (late p) 0) B) /
    size (cluster (late p) 0)

private theorem row_eq (p : ClockPair) (F : Set Site → Set Site → ℝ≥0∞) :
    row p F = Auxiliary888.row p F := by
  let e : Blocks (late p) (cluster (late p) 0) ≃ Auxiliary888.others (late p) (cluster (late p) 0) :=
    (Equiv.refl _).subtypeEquiv (fun B => by simp [Auxiliary888.others, Auxiliary888.present])
  exact congrArg (· / size (cluster (late p) 0)) (e.tsum_eq (fun B => F (cluster (late p) 0) B.1))

private noncomputable abbrev raw (L : ℕ) (B : Set Site) (u : Tuple) :=
  ∑' v : Fin 3 → B, weight L u (fun i => (v i).1)

private def gate (T : Test) (B : Set Site) (u : Tuple) (e : Bond) (σ : Config) :=
  u 0 ∉ B ∧ u 2 ∉ B ∧ cluster σ (u 2) ≠ cluster σ (u 0) ∧
    u 1 ∈ cluster σ (u 0) ∧
    ∃ t ∈ cluster σ (u 0), ∃ s ∈ cluster σ (u 2), T σ (u 2) s ∧ e.1 = s(t,s)

private noncomputable def score (L : ℕ) (M : ℝ) (T : Test) (B : Set Site) (u : Tuple)
    (e : Bond) (σ : Config) :=
  if gate T B u e σ then
    cap M (cluster σ (u 0) ∪ cluster σ (u 2)) * cap M B * raw L B u else 0

private noncomputable def pre (L : ℕ) (M : ℝ) (T : Test) (p : ClockPair) (A B : Set Site) :=
  ∑' u : Tuple, if u 0 ∈ A then
    ∑' e : Bond, ENNReal.ofReal (bondRate L e) * score L M T B u e (late p) else 0

private theorem score_ms (L : ℕ) (M : ℝ) {T : Test} (h : Regular T) (B : Set Site)
    (u : Tuple) (e : Bond) : Measurable (score L M T B u e) := by
  have hg : MeasurableSet {σ | gate T B u e σ} := by
    simp only [gate,Set.ofPred_and,Set.ofPred_exists]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((cluster_ne_meas _ _).inter ((mem_cluster_meas _ _).inter
        (MeasurableSet.iUnion fun t => (mem_cluster_meas _ _).inter
          (MeasurableSet.iUnion fun s => (mem_cluster_meas _ _).inter
            ((h.ms _ _).inter (MeasurableSet.const _)))))))
  exact ((((Auxiliary888.cap_meas M).comp ((Bridge.measurable_cluster _).union
    (Bridge.measurable_cluster _))).mul_const _).mul_const _).ite hg measurable_const

private theorem pre_shift (L : ℕ) (M : ℝ) {T : Test} (h : Regular T)
    (p : ClockPair) (z : Site) (A B : Set Site) :
    pre L M T (shiftConfig z p.1,shiftConfig z p.2) (moved z A) (moved z B) =
      pre L M T p A B := by
  have hm (x : Site) (X : Set Site) : x + z ∈ moved z X ↔ x ∈ X :=
    (add_left_injective z).mem_set_image
  unfold pre
  rw [Auxiliary888.late_shift, ← ((Equiv.refl (Fin 3)).arrowCongr (Equiv.addRight z)).tsum_eq]
  refine tsum_congr fun u => if_congr (hm _ _) ?_ rfl
  rw [← (bondTranslate z).tsum_eq]
  refine tsum_congr fun e => ?_
  let uz : Tuple := fun i => u i + z
  let σ := late p
  have hg : gate T (moved z B) uz (bondTranslate z e) (shiftConfig z σ) ↔ gate T B u e σ := by
    have he (t s : Site) : (bondTranslate z e).1 = s(t+z,s+z) ↔ e.1 = s(t,s) :=
      by
        change Sym2.map (· + z) e.1 = Sym2.map (· + z) s(t,s) ↔ _
        exact (Sym2.map.injective (add_left_injective z)).eq_iff
    have hc (x : Site) : cluster (shiftConfig z σ) (x+z) = moved z (cluster σ x) :=
      cluster_shiftConfig z σ x
    simp only [gate, uz, hc, hm, ne_eq, (moved z).injective.eq_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => Iff.symm ((Equiv.addRight z).exists_congr fun t => ?_)
    refine and_congr (hm t _).symm (Iff.symm ?_)
    rw [← (Equiv.addRight z).exists_congr_right]
    exact exists_congr fun s => and_congr (hm _ _) (and_congr (h.shift ..) (he ..))
  have hr : raw L (moved z B) uz = raw L B u := by
    unfold raw
    let d : (Fin 3 → B) ≃ (Fin 3 → moved z B) :=
      (Equiv.refl (Fin 3)).arrowCongr ((Equiv.addRight z).image B)
    rw [← d.tsum_eq]
    exact tsum_congr fun v => Auxiliary839.weight_shift L z u (fun i => (v i).1)
  change ENNReal.ofReal (bondRate L (bondTranslate z e)) * score L M T _ uz _ (shiftConfig z σ) = _
  rw [Auxiliary631.bondRate_bondTranslate, score, score, hr]
  refine congrArg (_ * ·) (if_congr hg ?_ rfl)
  have hc (x : Site) : cluster (shiftConfig z σ) (x+z) = moved z (cluster σ x) :=
    cluster_shiftConfig z σ x
  rw [show uz 0 = u 0 + z from rfl, show uz 2 = u 2 + z from rfl, hc, hc,
    show moved z (cluster σ (u 0)) ∪ moved z (cluster σ (u 2)) =
      moved z (cluster σ (u 0) ∪ cluster σ (u 2)) from (Set.image_union ..).symm,
    Auxiliary839.cap_shift, Auxiliary839.cap_shift]

private noncomputable def src (L : ℕ) (M : ℝ) (T : Test) (p : ClockPair) (A B : Set Site) :=
  ∑' C : {C : Set Site // C ∈ clusters (late p) ∧ C ≠ A ∧ C ≠ B},
    testedSource (T (late p)) L M p.1 A B C

private theorem picked (L : ℕ) (A C : Set Site) (P : Site → Prop) :
    (∑' s : C, if P s then ∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1)) else 0) =
      mergeRate L A {s ∈ C | P s} := by
  rw [mergeRate,tsum_comm]
  let f (s : Site) := ∑' t : A, ENNReal.ofReal (interaction L (s - t.1))
  rw [tsum_subtype C (fun s => if P s then f s else 0), tsum_subtype {s ∈ C | P s} f]
  exact tsum_congr fun s => by by_cases h : s ∈ C <;> simp [h, Set.indicator_apply]

private theorem global_marks (A B : Set Site) (w : Tuple → Tuple → ℝ≥0∞) :
    marks A B w = ∑' u : Tuple, if ∀ i, u i ∈ A then
      ∑' v : Fin 3 → B, w u (fun i => (v i).1) else 0 :=
  Auxiliary888.tuple_tsum A (fun u => ∑' v : Fin 3 → B, w u (fun i => (v i).1))

private theorem src_le (L : ℕ) (M : ℝ) (T : Test) (p : ClockPair) {A B : Set Site}
    (ha : A ∈ clusters (late p)) (hb : B ∈ clusters (late p)) (hab : B ≠ A)
    (hf : ∀ x, (cluster (late p) x).Finite) :
    src L M T p A B ≤ pre L M T p A B := by
  let σ := late p
  let f (u : Tuple) := if u 0 ∈ A then
    ∑' e : Bond, ENNReal.ofReal (bondRate L e) * score L M T B u e σ else 0
  let S := {C : Set Site // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B}
  calc
    _ ≤ ∑' C : S, ∑' u : Tuple, if u 2 ∈ C.1 then f u else 0 := by
      refine tsum_le_tsum fun C => ?_
      unfold testedSource
      rw [global_marks, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun u => ?_
      by_cases hall : ∀ i, u i ∈ A ∪ C.1
      case neg => rw [ite_eq_right hall, mul_zero]; exact bot_le
      rw [ite_eq_left hall]
      by_cases hh : u 0 ∈ A ∧ u 1 ∈ A ∧ u 2 ∈ C.1
      case neg =>
          rw [tsum_eq_zero_iff.mpr (fun v => tsum_eq_zero_iff.mpr
            (fun s => ite_eq_right (fun h => hh ⟨h.1,h.2.1,h.2.2.1⟩))), mul_zero]
          exact bot_le
      rw [ite_eq_left hh.2.2]
      obtain ⟨h0,h1,h2⟩ := hh
      have hA : cluster σ (u 0) = A := label_component ha h0
      have hC : cluster σ (u 2) = C.1 := label_component C.2.1 h2
      have h₀ : u 0 ∉ B := fun h => hab ((label_component hb h).symm.trans hA)
      have h₂ : u 2 ∉ B := fun h => C.2.2.2 (hC.symm.trans (label_component hb h))
      let D := {s ∈ C.1 | T σ (u 2) s}
      have hd : Disjoint A D := Set.disjoint_left.mpr fun _ a c =>
        C.2.2.1 ((label_component C.2.1 c.1).symm.trans (label_component ha a))
      have hfa : A.Finite := hA ▸ hf _
      have hfd : D.Finite := (show C.1.Finite from hC ▸ hf _).subset fun _ h => h.1
      calc
        _ ≤ cap M (A ∪ C.1) * cap M B * (mergeRate L A D * raw L B u) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          rw [raw, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun v => ?_
          rw [show mergeRate L A D = _ from (picked L A C.1 (T σ (u 2))).symm,
            ← ENNReal.tsum_mul_right]
          refine tsum_le_tsum fun s => ?_
          split_ifs with h h' h'
          · exact le_rfl
          · exact (h' h.2.2.2.2.2).elim
          all_goals exact bot_le
        _ = f u := by
          rw [Auxiliary888.merge_bonds L hfa hfd hd, ← ENNReal.tsum_mul_right,
            ← ENNReal.tsum_mul_left, show f u = _ from ite_eq_left h0]
          refine tsum_congr fun e => ?_
          have hg : gate T B u e σ ↔ Auxiliary888.linkAt e A D := by
            simp only [gate, h₀,h₂,hA,hC,h1,Auxiliary888.linkAt,D,Set.mem_ofPred_eq]
            grind
          rw [score, hg, hA,hC]
          split_ifs
          · ac_rfl
          · simp
    _ ≤ _ := by
      rw [tsum_comm]
      refine tsum_le_tsum fun u => ?_
      by_cases hex : ∃ C : S, u 2 ∈ C.1
      · obtain ⟨C,hC⟩ := hex
        rw [tsum_eq_single C, ite_eq_left hC]
        · exact fun D hD => ite_eq_right fun h => hD (Subtype.ext
            ((label_component D.2.1 h).symm.trans (label_component C.2.1 hC)))
      · rw [tsum_eq_zero_iff.mpr fun C => ite_eq_right fun h => hex ⟨C,h⟩]
        exact bot_le

private noncomputable def closedScore (L : ℕ) (M : ℝ) (T : Test) (B : Finset Site) (u : Tuple)
    (e : Bond) (σ : Config) :=
  if cluster (dropBond e σ) 0 = (B : Set Site) then
    score L M T B u e (dropBond e σ) / size B else 0

private theorem gate_closed {T : Test} {B : Set Site} {u : Tuple} {e : Bond} {σ : Config}
    (h : gate T B u e σ) : σ e = false := by
  obtain ⟨_, _, hne, _, t, ht, s, hs, _, he⟩ := h
  by_contra! ho
  have h' := Auxiliary631.cluster_update_true_merge he ht hs
  rw [Function.update_eq_self_iff.mpr (Bool.eq_true_of_not_eq_false ho).symm] at h'
  exact hne (cluster_eq_of_mem (h'.symm ▸ Or.inr (mem_cluster_self σ (u 2))))

private theorem pre_expand (L : ℕ) (M : ℝ) (T : Test) (p : ClockPair) (B : Finset Site)
    (hB : cluster (late p) 0 = (B : Set Site)) :
    row p (fun B A => pre L M T p A B) =
      ∑' u : Tuple, ∑' e : Bond, ENNReal.ofReal (bondRate L e) *
        (if late p e = false then closedScore L M T B u e (late p) else 0) := by
  rw [row_eq]
  unfold Auxiliary888.row pre
  dsimp only
  rw [hB, tsum_comm, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  rw [Auxiliary888.tsum_choose_cluster (late p) B ⟨0,hB⟩ (u 0)
    (fun _ => ∑' e, ENNReal.ofReal (bondRate L e) * score L M T B u e (late p))]
  trans (∑' e, ENNReal.ofReal (bondRate L e) * score L M T B u e (late p)) * (size B)⁻¹
  · apply congrArg (· * (size B)⁻¹)
    split_ifs with h
    · symm
      exact tsum_eq_zero_iff.mpr fun e => by
        rw [score,ite_eq_right (fun hg => hg.1 h),mul_zero]
    · rfl
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun e => ?_
  by_cases he : late p e = false
  · rw [ite_eq_left he, closedScore, show dropBond e (late p) = late p from
      Function.update_eq_self_iff.mpr he.symm, ite_eq_left hB, div_eq_mul_inv, mul_assoc]
  · rw [ite_eq_right he,score,ite_eq_right (fun hg => he (gate_closed hg)), mul_zero, zero_mul]

private noncomputable def post (L : ℕ) (M : ℝ) (T : Test) (B : Finset Site) (u : Tuple)
    (σ : Config) :=
  ∑' e : Bond, if σ e = true then closedScore L M T B u e σ else 0

private theorem switch_bound {L : ℕ} {y b : ℝ≥0} (hL : 1 ≤ L) (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb0 : 0 < b) (M : ℝ) {T : Test} (h : Regular T) :
    (∫⁻ p, row p (src L M T p) ∂joint L y b) ≤ ENNReal.ofReal (rate L b) *
      ∫⁻ p, ∑' B : Finset Site, ∑' u : Tuple, post L M T B u (late p) ∂joint L y b := by
  have hm (A B : Finset Site) : Measurable fun p => pre L M T p A B :=
    Measurable.tsum fun u => (Measurable.tsum fun e => measurable_const.mul
      ((score_ms L M h B u e).comp Auxiliary243.measurable_late)).ite
        (MeasurableSet.const _) measurable_const
  refine le_trans (b := ∫⁻ p, row p (pre L M T p) ∂joint L y b) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [Auxiliary888.ae_finite_late hy hb] with p hp
    exact ENNReal.div_le_div_right (tsum_le_tsum fun B =>
      src_le L M T p ⟨0,rfl⟩ B.2.1 B.2.2 hp) _
  simp_rw [row_eq]
  rw [Auxiliary888.reroot_pair_joint hy hb _ (fun A B => (hm A B).aemeasurable) (pre_shift L M h)]
  let F (B : Finset Site) (u : Tuple) (e : Bond) (p : ClockPair) :=
    closedScore L M T B u e (late p)
  let V (B : Finset Site) (u : Tuple) (e : Bond) (p : ClockPair) :=
    ENNReal.ofReal (bondRate L e) * (if late p e = false then F B u e p else 0)
  let U (B : Finset Site) (u : Tuple) (e : Bond) (p : ClockPair) :=
    if late p e = true then F B u e p else 0
  have hf (B u e) : Measurable (F B u e) := by
    have hd := (Auxiliary631.measurable_update_const e false).comp Auxiliary243.measurable_late
    exact (((score_ms L M h B u e).comp hd).div_const _).ite
      ((measurableSet_cluster_eq 0 B).preimage hd) measurable_const
  have hite (B u e) (v : Bool) : Measurable fun p =>
      if late p e = v then F B u e p else 0 :=
    (hf B u e).ite (((measurable_pi_apply e).comp Auxiliary243.measurable_late)
      (measurableSet_singleton v)) measurable_const
  have sum_int (G : Finset Site → Tuple → Bond → ClockPair → ℝ≥0∞)
      (hG : ∀ B u e, Measurable (G B u e)) :
      (∫⁻ p, ∑' B, ∑' u, ∑' e, G B u e p ∂joint L y b) =
        ∑' B, ∑' u, ∑' e, ∫⁻ p, G B u e p ∂joint L y b := by
    rw [lintegral_tsum fun B => (Measurable.tsum fun u =>
      Measurable.tsum fun e => hG B u e).aemeasurable]
    exact tsum_congr fun B => (lintegral_tsum fun u =>
      (Measurable.tsum fun e => hG B u e).aemeasurable).trans
        (tsum_congr fun u => lintegral_tsum fun e => (hG B u e).aemeasurable)
  rw [Auxiliary888.root_expand hy hb _ (fun B p => ∑' u, ∑' e, V B u e p)
    (fun p B hB _ => (row_eq p _).symm.trans (pre_expand L M T p B hB))]
  · unfold post
    rw [sum_int V (fun B u e => measurable_const.mul (hite B u e false)),
      sum_int U (fun B u e => hite B u e true)]
    simp only [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun B => tsum_le_tsum fun u => tsum_le_tsum fun e => ?_
    unfold V
    rw [lintegral_const_mul _ (hite B u e false)]
    rcases Auxiliary631.bondRate_eq_zero_or (L := L) e with hr|hr
    · rw [hr]
      apply le_of_eq (Auxiliary888.switch_joint L hy hb0 e hr (entryJ_pos hL) _ (hf B u e) ?_ ?_)
      · intro ω η; simp only [F,closedScore,Auxiliary888.drop_late_first]
      · intro ω η; simp only [F,closedScore,Auxiliary888.drop_late_second]
    · rw [hr,ENNReal.ofReal_zero,zero_mul]; exact bot_le
  · intro p B hroot
    refine tsum_eq_zero_iff.mpr fun u => tsum_eq_zero_iff.mpr fun e => ?_
    by_cases he : late p e = false
    · have hd : dropBond e (late p) = late p := Function.update_eq_self_iff.mpr he.symm
      simp [V,F,closedScore,he,hd,hroot]
    · simp [V,he]

private abbrev valid (B : Finset Site) (u : Tuple) (σ : Config) :=
  cluster σ 0 = (B : Set Site) ∧ u 0 ∉ B ∧ (∀ i, u i ∈ cluster σ (u 0))

private def bridges (T : Test) (u : Tuple) (σ : Config) : Set Bond :=
  {e ∈ pivotalBonds σ (u 2) (u 0) |
    ∃ t ∈ side σ (u 0) e, ∃ s ∈ side σ (u 2) e, T (dropBond e σ) (u 2) s ∧ e.1 = s(t,s)}

private theorem post_le (L : ℕ) (M : ℝ) (T : Test) (B : Finset Site) (u : Tuple) (σ : Config) :
    post L M T B u σ ≤ if valid B u σ then
      ((bridges T u σ).encard : ℝ≥0∞) *
        (cap M (cluster σ (u 0)) * cap M B * raw L B u / size B) else 0 := by
  let f := cap M (cluster σ (u 0)) * cap M B * raw L B u / size B
  trans ∑' e : Bond, (bridges T u σ).indicator (fun _ => if valid B u σ then f else 0) e
  · refine tsum_le_tsum fun e => ?_
    unfold closedScore score
    by_cases he : σ e = true
    case neg => rw [ite_eq_right he]; exact bot_le
    rw [ite_eq_left he]
    by_cases hr : cluster (dropBond e σ) 0 = (B : Set Site)
    case neg => rw [ite_eq_right hr]; exact bot_le
    rw [ite_eq_left hr]
    by_cases hg : gate T B u e (dropBond e σ)
    case neg => rw [ite_eq_right hg, ENNReal.zero_div]; exact bot_le
    rw [ite_eq_left hg]
    let θ := dropBond e σ
    have hσ : Function.update θ e true = σ := by
      rw [Function.update_idem, Function.update_eq_self_iff.mpr he.symm]
    obtain ⟨h₀,h₂,hne,h₁,t,ht,s,hs,hT,heq⟩ := hg
    have hu : cluster σ (u 0) = cluster θ (u 0) ∪ cluster θ (u 2) := by
      rw [← hσ, Auxiliary631.cluster_update_true_merge heq ht hs]
    have hv : valid B u σ := by
      refine ⟨?_,h₀,fun i => ?_⟩
      · have hm : ∀ a ∈ e.1, a ∉ cluster θ 0 := by
          rw [heq,Sym2.forall_mem_pair, show cluster θ 0 = (B : Set Site) from hr]
          exact ⟨Auxiliary888.outside_cluster hr h₀ ht,Auxiliary888.outside_cluster hr h₂ hs⟩
        exact hσ ▸ (Auxiliary888.cluster_update_id_of_missing hm).trans hr
      · rw [hu]
        fin_cases i
        · exact Or.inl (mem_cluster_self ..)
        · exact Or.inl h₁
        · exact Or.inr (mem_cluster_self ..)
    have hb : e ∈ bridges T u σ :=
      ⟨⟨he, (mem_cluster_comm _ _ _).mp (hv.2.2 2), fun h => hne (cluster_eq_of_mem h).symm⟩,
        t,ht,s,hs,hT,heq⟩
    rw [Set.indicator_of_mem hb, ite_eq_left hv]
    unfold f
    rw [hu]
  · rw [← tsum_subtype, ENNReal.tsum_set_const]
    split_ifs <;> simp [f]

end Auxiliary1010
end Z6
