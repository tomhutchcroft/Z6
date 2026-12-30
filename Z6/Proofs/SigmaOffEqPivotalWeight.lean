module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TreeGraphBounds
import Z6.Combinatorics.PivotalOrder
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Proofs.GhostHittingScoreDerivativeBoundAux
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# The deleted two-point derivative as an open-pivotal expectation

On an exploration that fits inside the free box, the connection test and every single-bond
deletion test agree with their lattice counterparts. The number of pivotal bonds is bounded by the
length of a simple open path.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary838

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
open Auxiliary78.Domain (cut)

private def connected (u v : Site) : Set Config := {ω | v ∈ cluster ω u}
private noncomputable abbrev obs (k : Bool) (u v : Site) (ω : Config) : ℝ :=
  if k then pivotalDist ω u v else (connected u v).indicator 1 ω

private theorem obs_meas (k : Bool) (u v : Site) : Measurable (obs k u v) := by
  cases k
  · exact measurable_one.indicator (Bridge.measurable_cluster u (measurableSet_mem v))
  · exact (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp (Auxiliary107.pivotalDist_measurable u v)

private theorem piv_le_size {ω : Config} (u v : Site) (hfin : (cluster ω u).Finite) :
    pivotalDist ω u v ≤ (cluster ω u).ncard := by
  classical
  by_cases huv : v ∈ cluster ω u
  · obtain ⟨p, hp⟩ := ((SimpleGraph.reachable_iff_reflTransGen
      (G := TreeWitnesses.openGraph ω) u v).2 huv).exists_isPath
    have hed := Set.ncard_le_ncard_of_injOn (s := pivotalBonds ω u v)
      (t := (p.edges.toFinset : Set (Sym2 Site))) Subtype.val
      (fun e he => List.mem_toFinset.mpr (Auxiliary21.mem_edges p he)) Subtype.val_injective.injOn
      p.edges.toFinset.finite_toSet
    have hsub : (p.support.toFinset : Set Site) ⊆ cluster ω u := by
      intro z hz
      exact (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph ω) u z).1
        ⟨p.takeUntil z (List.mem_toFinset.mp hz)⟩
    have hs := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup,
      p.length_support] at hs
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
      p.length_edges] at hed
    exact hed.trans ((Nat.le_succ _).trans hs)
  · have he : pivotalBonds ω u v = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun _ he => huv he.2.1
    simp [pivotalDist, he]

private theorem obs_bounds {ω η : Config} (h : η ≤ ω) (k : Bool) (u v : Site)
    (hfin : (cluster ω u).Finite) :
    0 ≤ obs k u v η ∧ obs k u v η ≤ ((cluster ω u).encard : ℝ≥0∞).toReal := by
  classical
  have hs := cluster_mono h u
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  cases k
  · have h1 := (Set.ncard_pos hfin).mpr ⟨u, mem_cluster_self ω u⟩
    simp only [obs, Bool.false_eq_true, ite_false, indicator_apply, Pi.one_apply]
    split_ifs <;> constructor <;> first | positivity | exact_mod_cast h1
  · change 0 ≤ (pivotalDist η u v : ℝ) ∧ (pivotalDist η u v : ℝ) ≤ _
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast
        (piv_le_size u v (hfin.subset hs)).trans (Set.ncard_le_ncard hs hfin)⟩

private theorem cut_meas (S : Set Site) : Measurable (cut S) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : ∀ a ∈ e.1, a ∈ S
  · simpa only [cut, ite_eq_left h] using measurable_pi_apply (X := fun _ : Bond => Bool) e
  · simp only [cut, ite_eq_right h]
    exact measurable_const

private theorem finite_deriv (L : ℕ) (hL : 1 ≤ L) {b : ℝ≥0} (hb : 0 < b)
    (S : Set Site) (hS : S.Finite) (u v : Site) :
    HasDerivAt (fun t : ℝ => ∫ ω, obs false u v (cut S ω) ∂percolationMeasure L t.toNNReal)
      (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1) *
        ∫ ω, obs true u v (cut S ω) ∂percolationMeasure L b) b := by
  classical
  let F := (Auxiliary110.internal_bonds_finite hS).toFinset
  let A := (cut S) ⁻¹' connected u v
  have hF (e : Bond) : e ∈ F ↔ ∀ z ∈ e.1, z ∈ S := Set.Finite.mem_toFinset _
  have hupp : IsUpperSet A := by
    intro ω η h hc
    apply cluster_mono (ω := cut S ω) (ω' := cut S η) _ u hc
    intro e
    simp only [cut]
    split_ifs <;> simp [h e]
  have hdep (ω η : Config) (h : ∀ e ∈ F, ω e = η e) : ω ∈ A ↔ η ∈ A := by
    have heq : cut S ω = cut S η := by
      funext e
      simp only [cut]
      split_ifs with he
      · exact h e ((hF e).2 he)
      · rfl
    change cut S ω ∈ connected u v ↔ cut S η ∈ connected u v
    rw [heq]
  have hA := measurableSet_of_dependsOn F hdep
  have hprob (b' : ℝ≥0) :
      (∫ ω, obs false u v (cut S ω) ∂percolationMeasure L b') = (percolationMeasure L b').real A := by
    rw [← integral_indicator_one hA]
    rfl
  have hN (ω : Config) :
      obs true u v (cut S ω) =
        ∑ e ∈ F, (PivotalEvent A e ∩ Auxiliary110.coin e).indicator (1 : Config → ℝ) ω := by
    change ((pivotalBonds (cut S ω) u v).ncard : ℝ) = _
    rw [Auxiliary110.ncard_eq_sum_indicator F _ (by
      intro e he
      apply (hF e).2
      by_contra hn
      have hopen := he.1
      simp [cut, hn] at hopen)]
    apply Finset.sum_congr rfl
    intro e he
    have hallowed := (hF e).1 he
    have upd (c : Bool) : cut S (Function.update ω e c) = Function.update (cut S ω) e c := by
      funext f
      by_cases hf : f = e
      · subst f; simp only [cut, ite_eq_left hallowed, Function.update_self]
      · simp [cut, Function.update_of_ne hf]
    have iffmem : e ∈ pivotalBonds (cut S ω) u v ↔ ω ∈ PivotalEvent A e ∩ Auxiliary110.coin e := by
      change (cut S ω e = true ∧ v ∈ cluster (cut S ω) u ∧
        v ∉ cluster (Function.update (cut S ω) e false) u) ↔
        (v ∈ cluster (cut S (Function.update ω e true)) u ∧
          v ∉ cluster (cut S (Function.update ω e false)) u) ∧ ω e = true
      have hop : cut S ω e = ω e := ite_eq_left hallowed
      rw [hop, upd false]
      by_cases hx : ω e = true
      · rw [← hx, Function.update_eq_self]
        tauto
      · tauto
    simp only [Set.indicator_apply, Pi.one_apply, iffmem]
  simp_rw [hprob]
  have hd := Auxiliary110.pivotal_deriv_open hL hb F hupp hdep
  apply hd.congr_deriv
  congr 1
  simp_rw [hN]
  have hm (e) := (Auxiliary110.measurable_pivotal hA e).inter (Auxiliary110.measurable_coin e)
  have hi (e : Bond) : Integrable ((PivotalEvent A e ∩ Auxiliary110.coin e).indicator (1 : Config → ℝ))
      (percolationMeasure L b) := (integrable_const _).indicator (hm e)
  rw [integral_finsetSum _ fun e _ => hi e]
  simp_rw [integral_indicator_one (hm _)]

private def box (n : ℕ) : Set Site := {z | ∀ i, |z i| ≤ (n : ℤ)}

private def escapes (u : Site) (R : ℕ) (K : Set Site) : Prop :=
  ∃ y ∈ K, ∃ i, (R : ℤ) < |y i - u i|

private theorem meas_escapes (u : Site) (R : ℕ) :
    MeasurableSet {ω : Config | escapes u R (cluster ω u)} := by
  classical
  change MeasurableSet {ω : Config | ∃ y, y ∈ cluster ω u ∧ ∃ i, (R : ℤ) < |y i - u i|}
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro y
  exact (Bridge.measurable_cluster u (measurableSet_mem y)).inter
    (MeasurableSet.const _)

private theorem tail_translate (L : ℕ) (b : ℝ≥0) (u : Site) (R : ℕ) :
    (∫⁻ ω in {ω | escapes u R (cluster ω u)}, ((cluster ω u).encard : ℝ≥0∞)
      ∂percolationMeasure L b) =
    ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
      ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L b := by
  classical
  have he (K : Set Site) : escapes u R ((· + u) '' K) ↔ escapes 0 R K := by
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, i, hi⟩
      exact ⟨y, hy, i, by simpa using hi⟩
    · rintro ⟨y, hy, i, hi⟩
      exact ⟨y + u, ⟨y, hy, rfl⟩, i, by simpa using hi⟩
  have h := lintegral_cluster_add L b 0 u (fun K =>
    if escapes u R K then (K.encard : ℝ≥0∞) else 0)
  simp only [zero_add, he, (add_left_injective u).encard_image] at h
  have eq_tail (z : Site) : (∫⁻ ω in {ω | escapes z R (cluster ω z)},
      ((cluster ω z).encard : ℝ≥0∞) ∂percolationMeasure L b) =
      ∫⁻ ω, (if escapes z R (cluster ω z) then ((cluster ω z).encard : ℝ≥0∞) else 0)
        ∂percolationMeasure L b := by
    rw [← lintegral_indicator (meas_escapes z R)]
    apply lintegral_congr
    intro ω
    by_cases hω : ω ∈ {η : Config | escapes z R (cluster η z)}
    · rw [indicator_of_mem hω, ite_eq_left (show escapes z R (cluster ω z) from hω)]
    · rw [indicator_of_notMem hω, ite_eq_right (show ¬ escapes z R (cluster ω z) from hω)]
  have h' := (eq_tail u).trans (h.trans (eq_tail 0).symm)
  simpa only [escapes, Pi.zero_apply, sub_zero] using h'

private theorem box_off (n : ℕ) (U : Finset Site) (ω : Config) :
    cut (box n \ U) ω = cut (box n) (closeAt U ω) := by
  classical
  funext e
  simp only [cut, closeAt, Set.mem_sdiff, Finset.mem_coe]
  split_ifs <;> first | rfl | grind

private theorem close_commutes (S : Set Site) (ω : Config) (e : Bond) :
    cut S (Function.update ω e false) = Function.update (cut S ω) e false := by
  classical
  funext f
  by_cases h : f = e
  · subst f; simp [cut]
  · simp [cut, Function.update_of_ne h]

private theorem pivotal_iff_changes (ω : Config) (u v : Site) (e : Bond) :
    e ∈ pivotalBonds ω u v ↔ v ∈ cluster ω u ∧ v ∉ cluster (Function.update ω e false) u := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  cases he : ω e with
  | true => rfl
  | false =>
    rw [← he, Function.update_eq_self] at h
    exact (h.2 h.1).elim

private theorem obs_local {n : ℕ} {u v : Site} {ω : Config} (k : Bool) (U : Finset Site)
    (hloc : ∀ η ≤ ω, cluster (cut (box n) η) u = cluster η u) :
    obs k u v (cut (box n \ U) ω) = obs k u v (closeAt U ω) := by
  classical
  rw [box_off]
  let η := closeAt U ω
  have hη := Auxiliary13.closeAt_le U ω
  have hc := hloc η hη
  cases k
  · simp [obs, connected, indicator_apply, hc, η]
  · have hs : pivotalBonds (cut (box n) η) u v = pivotalBonds η u v := by
      ext e
      rw [pivotal_iff_changes, pivotal_iff_changes, hc, ← close_commutes, hloc]
      intro f
      by_cases h : f = e
      · simp [h]
      · exact (Function.update_of_ne h ..).le.trans (hη f)
    exact congrArg (fun s : Set Bond => (s.ncard : ℝ)) hs

private noncomputable abbrev mean (L : ℕ) (u v : Site) (k : Bool)
    (f : Config → Config) (t : ℝ) :=
  ∫ ω, obs k u v (f ω) ∂percolationMeasure L t.toNNReal

private theorem obs_integrable {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hχ : susceptibility L b < ⊤) (u v : Site) (k : Bool)
    {f : Config → Config} (hm : Measurable f) (hle : ∀ ω, f ω ≤ ω) :
    Integrable (fun ω => obs k u v (f ω)) (percolationMeasure L b) := by
  have hs := lintegral_cluster_add L b 0 u (fun K => (K.encard : ℝ≥0∞))
  simp only [zero_add, (add_left_injective u).encard_image] at hs
  have hi := integrable_toReal_of_lintegral_ne_top
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster u)).aemeasurable
    (hs.trans_lt hχ).ne
  apply hi.mono' ((obs_meas k u v).comp hm).aestronglyMeasurable
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  obtain ⟨h0, h1⟩ := obs_bounds (hle ω) k u v (hω u)
  change ‖obs k u v (f ω)‖ ≤ _
  rwa [Real.norm_of_nonneg h0]

private noncomputable abbrev radius (L n : ℕ) (u : Site) :=
  (∑ i, (u i).natAbs) + n + L

private theorem box_error {L n : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hχ : susceptibility L b < ⊤) (U : Finset Site) (u v : Site) (k : Bool)
    (hbox : ∀ (m R : ℕ) (η : Config), (∀ i, |u i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster η u, ∀ i, |y i - u i| ≤ (R : ℤ)) →
      cluster (cut (box m) η) u = cluster η u) :
    edist (mean L u v k (closeAt U) b)
      (mean L u v k (cut (box (radius L n u) \ U)) b) ≤
      ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (n : ℤ) < |y i|},
        ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L b := by
  classical
  let S := box (radius L n u) \ (U : Set Site)
  rw [← tail_translate L b u n, ← lintegral_indicator (meas_escapes u n)]
  simp only [mean, Real.toNNReal_coe]
  apply (edist_integral_le_lintegral_edist
    (obs_integrable hb hχ u v k (measurable_closeAt U) (Auxiliary13.closeAt_le U))
    (obs_integrable hb hχ u v k (cut_meas S) (Auxiliary78.Domain.cut_le S))).trans
  apply lintegral_mono_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hfin
  by_cases hx : escapes u n (cluster ω u)
  · rw [indicator_of_mem hx, edist_dist, Real.dist_eq]
    obtain ⟨h0, h1⟩ := obs_bounds (Auxiliary13.closeAt_le U ω) k u v (hfin u)
    obtain ⟨h2, h3⟩ := obs_bounds (Auxiliary78.Domain.cut_le S ω) k u v (hfin u)
    apply (ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
      ENNReal.ofReal_toReal_le
  · rw [indicator_of_notMem hx]
    have hm (i : Fin 6) : |u i| + (n : ℤ) + L ≤ (radius L n u : ℕ) := by
      have hi : (u i).natAbs ≤ ∑ j, (u j).natAbs :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (u j).natAbs) (Finset.mem_univ i)
      dsimp [radius]
      rw [← Int.natCast_natAbs]
      exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right hi n) L
    have he := obs_local (ω := ω) (n := radius L n u) (u := u) (v := v) k U
      (fun η hη => hbox _ n η hm fun y hy i => le_of_not_gt
        fun h => hx ⟨y, cluster_mono hη u hy, i, h⟩)
    change edist _ (obs k u v (cut (box (radius L n u) \ U) ω)) ≤ 0
    rw [he, edist_self]

private noncomputable abbrev factor (L : ℕ) (t : ℝ) :=
  entryJ L / (Real.exp (t * entryJ L) - 1)

private theorem factor_pos {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) :
    0 < factor L t :=
  div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht (entryJ_pos hL))))

/-- Transfer of the connection probability and its open-pivotal derivative
from free boxes on a positive subcritical interval. -/
private theorem box_to_lattice {L : ℕ} (hL : 1 ≤ L) {β b : ℝ≥0}
    (hβ : 0 < β) (hβb : β < b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site)
    (hbox : ∀ (m R : ℕ) (η : Config), (∀ i, |u i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster η u, ∀ i, |y i - u i| ≤ (R : ℤ)) →
      cluster (cut (box m) η) u = cluster η u)
    (htail : Tendsto (fun R : ℕ => ⨆ (t : ℝ≥0) (_ : t ≤ b),
      ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
        ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L t) atTop (𝓝 0))
    (hχ : ∀ t ≤ b, susceptibility L t < ⊤) :
    HasDerivAt (mean L u v false (closeAt U))
      (factor L β * mean L u v true (closeAt U) β) β := by
  let lo : ℝ := β / 2
  have hlo : 0 < lo := half_pos (NNReal.coe_pos.mpr hβ)
  let D := Ioo lo (b : ℝ)
  let S (n : ℕ) := box (radius L n u) \ (U : Set Site)
  have hc (k : Bool) : TendstoUniformlyOn (fun n => mean L u v k (cut (S n)))
      (mean L u v k (closeAt U)) atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with n hn
    intro t ht
    have hpos := hlo.trans ht.1
    have htb := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
    have he := box_error (n := n) ((ENNReal.coe_le_coe.mpr htb).trans_lt hb)
      (hχ _ htb) U u v k hbox
    rw [Real.coe_toNNReal t hpos.le] at he
    exact edist_lt_ofReal.mp (he.trans_lt ((le_iSup_of_le t.toNNReal
      (le_iSup (fun _ : t.toNNReal ≤ b => _) htb)).trans_lt hn))
  have hfac : ∀ t ∈ D, factor L t ≤ factor L lo := by
    intro t ht
    apply div_le_div_of_nonneg_left (entryJ_pos hL).le
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlo (entryJ_pos hL))))
    exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.1.le
      (entryJ_pos hL).le)) _
  have hn : TendstoUniformlyOn
      (fun n t => factor L t * mean L u v true (cut (S n)) t)
      (fun t => factor L t * mean L u v true (closeAt U) t) atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hC := factor_pos hL hlo
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hc true) (ε / factor L lo)
      (div_pos hε hC)] with n hn
    intro t ht
    have h := hn t ht
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (factor_pos hL (hlo.trans ht.1))]
    rw [Real.dist_eq] at h
    exact (mul_le_mul_of_nonneg_right (hfac t ht) (abs_nonneg _)).trans_lt
      (by simpa [mul_comm] using (lt_div_iff₀ hC).mp h)
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hn
  · refine Eventually.of_forall fun n t ht => ?_
    have hp := hlo.trans ht.1
    have hd := finite_deriv L hL (Real.toNNReal_pos.mpr hp) (S n)
      ((Auxiliary110.box_finite _).subset Set.sdiff_subset) u v
    simpa only [Real.coe_toNNReal t hp.le, mean, Real.toNNReal_coe, factor] using hd
  · exact fun t ht => (hc false).tendsto_at ht
  · exact ⟨half_lt_self (NNReal.coe_pos.mpr hβ), hβb⟩

private theorem mean_conn (L : ℕ) (U : Finset Site) {u : Site} (hu : u ∉ U) (v : Site) :
    mean L u v false (closeAt U) = fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal := by
  funext b
  change _ = (percolationMeasure L b.toNNReal).real {ω | v ∈ clusterOff U ω u}
  rw [← integral_indicator_one (Auxiliary107.measurable_connectionOff U u v)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  change (connected u v).indicator 1 (closeAt U ω) = _
  by_cases hv : v ∈ cluster (closeAt U ω) u
  · rw [indicator_of_mem (show closeAt U ω ∈ connected u v from hv),
      indicator_of_mem (show ω ∈ {η : Config | v ∈ clusterOff U η u} from ⟨hu, hv⟩)]
    rfl
  · rw [indicator_of_notMem (show closeAt U ω ∉ connected u v from hv),
      indicator_of_notMem (show ω ∉ {η : Config | v ∈ clusterOff U η u} from fun h => hv h.2)]

private theorem weighted_mean {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) {u : Site} (hu : u ∉ U)
    (v : Site) :
    let c := (β : ℝ) * factor L β / Real.sqrt (zetaReal L β)
    let size := fun ω => ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    (∫⁻ ω in {ω | v ∈ clusterOff U ω u}, ENNReal.ofReal
      (Real.sqrt (size ω / zetaReal L β) *
        ((β : ℝ) * factor L β * pivotalDist (closeAt U ω) u v / Real.sqrt (size ω)))
      ∂percolationMeasure L β) = ENNReal.ofReal (c * mean L u v true (closeAt U) β) := by
  classical
  intro c size
  let N := fun ω => obs true u v (closeAt U ω)
  have hN (ω : Config) : 0 ≤ N ω := Nat.cast_nonneg _
  have hc : 0 ≤ c := div_nonneg (mul_nonneg β.coe_nonneg
    (factor_pos hL (NNReal.coe_pos.mpr hβ0)).le) (Real.sqrt_nonneg _)
  have hI := obs_integrable hβ (susceptibility_lt_top hβ) u v true
    (measurable_closeAt U) (Auxiliary13.closeAt_le U)
  change _ = ENNReal.ofReal (c * ∫ ω, N ω ∂percolationMeasure L (β : ℝ).toNNReal)
  rw [Real.toNNReal_coe, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hI.const_mul c)
      (ae_of_all _ fun ω => mul_nonneg hc (hN ω)),
    ← lintegral_indicator (Auxiliary107.measurable_connectionOff U u v)]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  by_cases hv : v ∈ clusterOff U ω u
  · rw [Set.indicator_of_mem (show ω ∈ {η : Config | v ∈ clusterOff U η u} from hv)]
    have hfin := (hω u).subset (Auxiliary47.clusterOff_subset_cluster U ω u)
    have hsize : 0 < size ω := by
      change 0 < ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
      exact_mod_cast (Set.ncard_pos hfin).mpr ⟨v, hv⟩
    apply congrArg ENNReal.ofReal
    change Real.sqrt (size ω / _) * (_ * _ * _ / Real.sqrt (size ω)) =
      (_ * _ / _) * (pivotalDist (closeAt U ω) u v : ℝ)
    rw [Real.sqrt_div hsize.le]
    field_simp [(Real.sqrt_pos.mpr hsize).ne']
  · rw [Set.indicator_of_notMem (show ω ∉ {η : Config | v ∈ clusterOff U η u} from hv)]
    have hnot : v ∉ cluster (closeAt U ω) u := by
      rwa [clusterOff_of_notMem hu] at hv
    have he : pivotalBonds (closeAt U ω) u v = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ he => hnot he.2.1
    simp [obs, pivotalDist, he]

end Auxiliary838
open Auxiliary838

/-- The finite-event open form of Russo's formula incorporates the single-bond switching factor. -/
theorem sigmaOff_eq_pivotal_weight_of_inputs
    (h_pivotal_path_switching : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β),
    (∀ (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (j : ℕ),
      ∑' (x : Fin j → Fin 6 → ℤ) (y : Fin j → Fin 6 → ℤ),
          ENNReal.ofReal (∏ i, interaction L (y i - x i)) *
            percolationMeasure L β {ω |
              (∀ i : Fin (j + 1), (Fin.snoc x v : Fin (j + 1) → Fin 6 → ℤ) i ∈ clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i)) ∧
              ∀ i i' : Fin (j + 1), i ≠ i' →
                clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i) ≠ clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i')} =
        ENNReal.ofReal ((entryJ L / (Real.exp (β * entryJ L) - 1)) ^ j) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
            ((pivotalDist (closeAt U ω) u v).choose j : ℝ≥0∞) ∂percolationMeasure L β) ∧
    ((β : ℝ≥0∞) < criticalIntensity L →
      ∑' v : Fin 6 → ℤ, ∫⁻ ω in {ω | v ∈ cluster ω 0}, (pivotalDist ω 0 v : ℝ≥0∞)
          ∂percolationMeasure L β =
        ENNReal.ofReal (chiReal L β * (flowG L β * chiReal L β / (entryJ L / (Real.exp (β * entryJ L) - 1))))))
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
        (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
          susceptibility L β ≤ ENNReal.ofReal C ∧
          (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
          (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
                ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
              ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) :
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    let e := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
      ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
        zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
    e < ⊤ ∧ sigmaOff L β U u v = flowB L β / ((β : ℝ) * chiReal L β) * e.toReal := by
  classical
  -- Finite-event Russo in open-pivotal form already supplies the switching factor.
  have _ := h_pivotal_path_switching
  by_cases hu : u ∈ U
  · simp [clusterOff_of_mem hu, sigmaOff, twoPointOff]
  intro a pv e
  obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  obtain ⟨_, _, C, hC⟩ := (h_subcritical_uniform_integrability L hL b hb).1
  have hd := box_to_lattice hL hβ0 (ENNReal.coe_lt_coe.mp hβb) hb U u v
    (fun m R η hm hin => ((h_box_truncation L).1 m R u η hm).2 hin)
    (by simpa only [pow_one] using (h_box_truncation L).2.2 b hb 1)
    (fun t ht => ((hC t ht).1).trans_lt ENNReal.ofReal_lt_top)
  rw [mean_conn L U hu v] at hd
  have hZ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hβ))
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
  have hN : 0 ≤ mean L u v true (closeAt U) β := integral_nonneg fun _ => Nat.cast_nonneg _
  have ha := factor_pos hL (NNReal.coe_pos.mpr hβ0)
  have he : e = _ := weighted_mean hL hβ0 hβ U hu v
  rw [he, ENNReal.toReal_ofReal (mul_nonneg
    (div_nonneg (mul_nonneg β.coe_nonneg ha.le) (Real.sqrt_nonneg _)) hN)]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  rw [sigmaOff, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg),
    flowB, flowV, Real.sqrt_div hZ.le, Real.sqrt_sq hχ.le]
  by_cases hG : flowG L β = 0
  · simp [hG]
  · field_simp [hG, hχ.ne', (Real.sqrt_pos.mpr hZ).ne', (NNReal.coe_pos.mpr hβ0).ne']

end Z6
