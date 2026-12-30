/-
Parts of this file are adapted, with changes, from:
* PercLib/Percolation/Bond/ThresholdConvergence.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.GeneratorAux
import Z6.Evolution.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Second evolution of the Fourier attachment -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1217

open PercLib.Probability PercLib.Probability.FiniteProfile

abbrev Site := Fin 6 → ℤ

abbrev Edge := Sym2 Site
abbrev Cl := PercLib.Percolation.Bond.cluster (V := Site)
noncomputable abbrev profile (L : ℕ) (b : ℝ) :=
  PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal

@[expose] def allConnected (B : Finset Site) : Set (Set Edge) :=
  {v | ∀ x ∈ B, x ∈ Cl v 0}

theorem allConnected_isUpperSet (B : Finset Site) : IsUpperSet (allConnected B) :=
  fun _ _ h hx x hxB => PercLib.Percolation.Bond.cluster_mono h 0 (hx x hxB)

theorem allConnected_measurable (B : Finset Site) : MeasurableSet (allConnected B) := by
  have he (z : Site) : MeasurableSet {v : Set Edge | z ∈ Cl v 0} := by
    convert (measurableSet_mem_cluster z).preimage Bridge.measurable_toBondConfig using 1
    ext v
    exact (Set.ext_iff.mp (Bridge.cluster_toBondConfig v 0) z).symm
  have h : allConnected B = ⋂ z ∈ B, {v : Set Edge | z ∈ Cl v 0} := by
    ext v
    simp [allConnected]
  rw [h]
  exact MeasurableSet.biInter B.countable_toSet (fun z _ => he z)

@[expose] def exploredSites {m : ℕ} (p : Site × (Fin m → Edge)) : Finset Site :=
  open Classical in insert p.1 (Finset.univ.biUnion fun i => (p.2 i).toFinset)

theorem exploredSites_subset {m : ℕ} (p : Site × (Fin m → Edge)) (K : Set Site) :
    (↑(exploredSites p) : Set Site) ⊆ K ↔ p.1 ∈ K ∧ ∀ i, ∀ x ∈ p.2 i, x ∈ K := by
  classical
  constructor
  · intro h
    refine ⟨h (Finset.mem_insert_self _ _), fun i x hx => ?_⟩
    exact h (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Sym2.mem_toFinset.mpr hx⟩))
  · rintro ⟨hz,he⟩ x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hz
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact he i x (Sym2.mem_toFinset.mp hi)

private noncomputable def internalEdges (K : Finset Site) : Finset Edge :=
  (K.product K).image Sym2.mk.uncurry

private theorem mem_internalEdges (K : Finset Site) (e : Edge) :
    e ∈ internalEdges K ↔ ∀ x ∈ e, x ∈ K := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    rw [internalEdges, Finset.mem_image, Sym2.forall_mem_pair]
    constructor
    · rintro ⟨⟨x,y⟩, hxy, hpair⟩
      rcases Sym2.eq_iff.mp hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Finset.mem_product.mp hxy
      · exact (Finset.mem_product.mp hxy).symm
    · exact fun h => ⟨(a,b), Finset.mem_product.mpr h, rfl⟩

theorem tsum_explored_probability {L : ℕ} {c : ℝ≥0} {m : ℕ}
    (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (hM : (∫⁻ ω, (cluster ω 0).encard ^ (2 * m + 1) ∂percolationMeasure L c) < ⊤) :
    (∑' p : Site × (Fin m → Edge), prodBernoulli (profile L c) (allConnected (exploredSites p))) < ⊤ := by
  classical
  let μ := prodBernoulli (profile L c)
  let H (p : Site × (Fin m → Edge)) :=
    (allConnected (exploredSites p)).indicator (fun _ => (1 : ℝ≥0∞))
  have hm (p : Site × (Fin m → Edge)) : Measurable (H p) :=
    measurable_const.indicator (allConnected_measurable _)
  have he (p : Site × (Fin m → Edge)) :
      μ (allConnected (exploredSites p)) = ∫⁻ v, H p v ∂μ :=
    (lintegral_indicator_one (allConnected_measurable _)).symm
  change (∑' p, μ (allConnected (exploredSites p))) < ⊤
  simp_rw [he]
  rw [← lintegral_tsum (fun p => (hm p).aemeasurable)]
  have hmap : μ.map Bridge.toBondConfig = percolationMeasure L c := by
    simpa only [μ, profile, Real.toNNReal_coe, PercLib.Percolation.Bond.law] using
      (Bridge.percolationMeasure_eq_map L c).symm
  have hfin : ∀ᵐ v ∂μ, (Cl v 0).Finite := by
    have hmp : MeasurePreserving Bridge.toBondConfig μ (percolationMeasure L c) :=
      ⟨Bridge.measurable_toBondConfig, hmap⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite hc)] with v hv
    simpa only [Cl, Bridge.cluster_toBondConfig] using hv 0
  calc
    _ ≤ ∫⁻ v, (Cl v 0).encard ^ (2 * m + 1) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfin] with v hv
      let K := hv.toFinset
      let U := K.product (Fintype.piFinset (fun _ : Fin m => internalEdges K))
      have hU (p : Site × (Fin m → Edge)) : p ∈ U ↔ v ∈ allConnected (exploredSites p) := by
        show p ∈ U ↔ (↑(exploredSites p) : Set Site) ⊆ Cl v 0
        simp [U, K, exploredSites_subset, Fintype.mem_piFinset, mem_internalEdges, hv.mem_toFinset]
      change (∑' p, H p v) ≤ _
      rw [tsum_eq_sum (s := U) (fun p hp => by simp [H, (hU p).not.mp hp])]
      have he' : (∑ p ∈ U, H p v) = U.card := by
        rw [Finset.sum_congr rfl fun p hp => Set.indicator_of_mem ((hU p).mp hp) _]
        simp
      rw [he']
      dsimp only [U]
      change (((K ×ˢ Fintype.piFinset (fun _ : Fin m => internalEdges K)).card : ℕ) : ℝ≥0∞) ≤ _
      rw [Finset.card_product, Fintype.card_piFinset_const,
        hv.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, pow_add, pow_one, pow_mul]
      have hcard := (Finset.card_image_le (s := K ×ˢ K)
        (f := Sym2.mk.uncurry)).trans_eq (Finset.card_product K K)
      have hrel : ((internalEdges K).card : ℝ≥0∞) ≤ (K.card : ℝ≥0∞) ^ 2 := by
        exact_mod_cast (by simpa [internalEdges, pow_two] using hcard :
          (internalEdges K).card ≤ K.card ^ 2)
      push_cast
      simpa only [mul_comm] using mul_le_mul_left (pow_le_pow_left' hrel m) (K.card : ℝ≥0∞)
    _ < _ := by
      have hh : Measurable (fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) ^ (2 * m + 1)) :=
        measurable_encard_cluster.pow_const _
      rw [← hmap, lintegral_map hh Bridge.measurable_toBondConfig] at hM
      simpa only [Function.comp_apply, Bridge.cluster_toBondConfig] using hM

private abbrev Clock := Edge → unitInterval
private noncomputable abbrev clocks : Measure Clock := Measure.infinitePi (fun _ => volume)
private def sampled (L : ℕ) (b : ℝ) (u : Clock) : Set Edge := {e | u e ≤ profile L b e}

private theorem sampled_mp (L : ℕ) (b : ℝ) :
    MeasurePreserving (sampled L b) clocks (prodBernoulli (profile L b)) :=
  ⟨measurable_setOfPred.comp (by fun_prop), infinitePi_volume_map_setOf_le_eq_prodBernoulli _⟩

private theorem sampled_mono (L : ℕ) {b c : ℝ} (h : b ≤ c) (u : Clock) :
    sampled L b u ⊆ sampled L c u := fun e he => he.trans (PercLib.Percolation.Bond.intensityProfile_mono _ (Real.toNNReal_mono h) e)

private theorem cluster_subset_of_agree {v w p : Set Edge} (hv : v ⊆ p)
    (x : Site) (h : ∀ a ∈ Cl p x, ∀ b ∈ Cl p x, s(a,b) ∈ v → s(a,b) ∈ w) :
    Cl v x ⊆ Cl w x := by
  open PercLib.Percolation.Bond in
  intro y hy
  change (openGraph v).Reachable x y at hy
  change (openGraph w).Reachable x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at hy ⊢
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hxb hbc ih =>
    refine ih.tail ?_
    have hrb : (openGraph v).Reachable x b :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).2 hxb
    have hrc : (openGraph v).Reachable x c :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hxb.tail hbc)
    have hb : b ∈ Cl p x := hrb.mono (openGraph_mono hv)
    have hc : c ∈ Cl p x := hrc.mono (openGraph_mono hv)
    rw [openGraph_adj_iff] at hbc ⊢
    exact ⟨h b hb c hc hbc.1, hbc.2⟩

private theorem cluster_eventual {ι : Type*} {l : Filter ι} {u : ι → Set Edge}
    {v w : Set Edge} {x : Site} (hvw : v ⊆ w) (huw : ∀ᶠ i in l, u i ⊆ w)
    (hfin : (Cl w x).Finite) (he : ∀ e, ∀ᶠ i in l, e ∈ u i ↔ e ∈ v) :
    ∀ᶠ i in l, Cl (u i) x = Cl v x := by
  let K := Cl w x
  have hE := (hfin.prod hfin).image (fun z : Site × Site => s(z.1,z.2))
  filter_upwards [huw, hE.eventually_all.mpr (fun e _ => he e)] with i hi h
  have hpair (a : Site) (ha : a ∈ K) (b : Site) (hb : b ∈ K) :
      s(a,b) ∈ u i ↔ s(a,b) ∈ v := h _ ⟨(a,b), ⟨ha,hb⟩, rfl⟩
  exact (cluster_subset_of_agree hi x (fun a ha b hb => (hpair a ha b hb).mp)).antisymm
    (cluster_subset_of_agree hvw x (fun a ha b hb => (hpair a ha b hb).mpr))

private theorem sample_config_mp (L : ℕ) (b : ℝ≥0) :
    MeasurePreserving (fun u => Bridge.toBondConfig (sampled L b u)) clocks (percolationMeasure L b) := by
  have h : MeasurePreserving Bridge.toBondConfig
      (PercLib.Percolation.Bond.law (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b))
      (percolationMeasure L b) := ⟨Bridge.measurable_toBondConfig, (Bridge.percolationMeasure_eq_map L b).symm⟩
  apply h.comp
  simpa only [profile, Real.toNNReal_coe, PercLib.Percolation.Bond.law] using sampled_mp L b

private theorem sample_good {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L) (b : ℝ) :
    ∀ᵐ u ∂clocks, (∀ x, (Cl (sampled L c u) x).Finite) ∧
      ∀ e, u e ≠ profile L b e := by
  apply Filter.Eventually.and
  · simpa only [Cl, Bridge.cluster_toBondConfig] using
      (sample_config_mp L c).quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite hc)
  · rw [ae_all_iff]
    intro e
    have h : clocks {u | u e = profile L b e} = 0 := by
      change clocks ((fun u : Clock => u e) ⁻¹' {profile L b e}) = 0
      rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton _),
        Measure.infinitePi_map_eval]
      exact measure_singleton _
    exact measure_eq_zero_iff_ae_notMem.mp h

private theorem sampled_eventual_edge (L : ℕ) (b : ℝ≥0) (u : Clock) (e : Edge)
    (havoid : u e ≠ profile L b e) :
    ∀ᶠ t : ℝ in 𝓝 (b : ℝ), e ∈ sampled L t u ↔ e ∈ sampled L b u := by
  have hcont : Continuous (fun t : ℝ => (profile L t e : ℝ)) := by
    change Continuous (fun t : ℝ => 1 - Real.exp (-(t.toNNReal : ℝ) * (Bridge.boxKernel L e : ℝ)))
    fun_prop
  have hne : (u e : ℝ) ≠ (profile L b e : ℝ) := fun h => havoid (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · exact (hcont.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hh => iff_of_true hh.le h.le
  · exact (hcont.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hh =>
        iff_of_false (not_le.mpr hh) (not_le.mpr h)

@[expose] noncomputable def boxSites (n : ℕ) : Finset Site :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

theorem mem_boxSites (n : ℕ) (x : Site) :
    x ∈ boxSites n ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  simp only [boxSites, Finset.mem_Icc, Pi.le_def, abs_le]
  exact forall_and.symm

@[expose] noncomputable def boxEdges (n : ℕ) : Finset Edge :=
  ((boxSites n).product (boxSites n)).image Sym2.mk.uncurry

private theorem mem_boxEdges (n : ℕ) (e : Edge) :
    e ∈ boxEdges n ↔ ∀ x ∈ e, ∀ i, |x i| ≤ (n : ℤ) := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    rw [boxEdges, Finset.mem_image, Sym2.forall_mem_pair, ← mem_boxSites, ← mem_boxSites]
    constructor
    · rintro ⟨⟨x,y⟩, hxy, hpair⟩
      rcases Sym2.eq_iff.mp hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Finset.mem_product.mp hxy
      · exact (Finset.mem_product.mp hxy).symm
    · exact fun h => ⟨(a,b), Finset.mem_product.mpr h, rfl⟩

private theorem eventually_mem_boxEdges (e : Edge) : ∀ᶠ n in atTop, e ∈ boxEdges n := by
  induction e using Sym2.ind with
  | _ a b =>
    have ha' : BddAbove (Set.range fun i : Fin 6 => |a i|) := (Set.finite_range _).bddAbove
    have hb' : BddAbove (Set.range fun i : Fin 6 => |b i|) := (Set.finite_range _).bddAbove
    obtain ⟨A, hA⟩ := ha'
    obtain ⟨B, hB⟩ := hb'
    filter_upwards [eventually_ge_atTop (max A B).toNat] with n hn
    rw [mem_boxEdges, Sym2.forall_mem_pair]
    constructor
    · intro i
      have hi : |a i| ≤ A := hA ⟨i, rfl⟩
      have := le_max_left A B
      omega
    · intro i
      have hi : |b i| ≤ B := hB ⟨i, rfl⟩
      have := le_max_right A B
      omega

@[expose] noncomputable def boxConfig (n : ℕ) (ω : Bond → Bool) (e : Bond) : Bool :=
  open Classical in if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false

private theorem toBondConfig_box (n : ℕ) (ω : Set Edge) :
    Bridge.toBondConfig (ω ∩ boxEdges n) = boxConfig n (Bridge.toBondConfig ω) := by
  classical
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [Bridge.toBondConfig_apply, mem_inter_iff]
  simp [boxConfig, mem_boxEdges, Bridge.toBondConfig_apply, and_comm]

private theorem eventually_box_agrees {L : ℕ}
    (hbox : ∀ (n R : ℕ) (x : Site) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (boxConfig n ω) x = cluster ω x)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop)
    {v : ι → Set Edge} {w : Set Edge}
    (hw : (Cl w 0).Finite) (hv : ∀ᶠ i in l, Cl (v i) 0 = Cl w 0) :
    ∀ᶠ i in l, Cl (v i ∩ boxEdges (n i)) 0 = Cl w 0 := by
  obtain ⟨R, hR⟩ := ((hw.prod (Set.finite_univ (α := Fin 6))).image
    (fun p : Site × Fin 6 => |p.1 p.2|)).bddAbove
  filter_upwards [hv, hn.eventually (eventually_ge_atTop (R.toNat + L))] with i hi hni
  change PercLib.Percolation.Bond.cluster (v i ∩ boxEdges (n i)) 0 = _
  rw [← Bridge.cluster_toBondConfig, toBondConfig_box]
  have hω := hbox (n i) R.toNat 0 (Bridge.toBondConfig (v i))
    (fun j => by
      have hn' : ((R.toNat + L : ℕ) : ℤ) ≤ (n i : ℤ) := by exact_mod_cast hni
      simpa only [Nat.cast_add, Pi.zero_apply, abs_zero, zero_add] using hn')
  rw [hω, Bridge.cluster_toBondConfig]
  · exact hi
  · intro z hz j
    rw [Bridge.cluster_toBondConfig] at hz
    have hz' : z ∈ Cl w 0 := hi ▸ hz
    have hj : |z j| ≤ R := hR ⟨(z,j), ⟨hz', Set.mem_univ _⟩, rfl⟩
    simp only [Pi.zero_apply, sub_zero]
    omega

private theorem forced_cluster_subset (ω : Set Edge) (F : Finset Edge) (x : Site) :
    Cl (ω ∪ F) x ⊆ ⋃ y ∈ insert x (F.biUnion Sym2.toFinset), Cl ω y := by
  classical
  open PercLib.Percolation.Bond in
  intro z hz
  change (openGraph (ω ∪ F)).Reachable x z at hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hz
  induction hz with
  | refl =>
    exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_insert_self _ _, PercLib.Percolation.Bond.mem_cluster_self _ _⟩
  | @tail a b hxa hab ih =>
    obtain ⟨he, hne⟩ := (openGraph_adj_iff _ _ _).mp hab
    rcases he with he | he
    · obtain ⟨y, hy, hya⟩ := Set.mem_iUnion₂.mp ih
      exact Set.mem_iUnion₂.mpr ⟨y, hy, conn_trans hya (mem_conn_of_mem hne he)⟩
    · have hb : b ∈ F.biUnion Sym2.toFinset :=
        Finset.mem_biUnion.mpr ⟨s(a,b), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩
      exact Set.mem_iUnion₂.mpr ⟨b, Finset.mem_insert_of_mem hb, PercLib.Percolation.Bond.mem_cluster_self _ _⟩

private theorem forced_cluster_finite {ω : Set Edge} (hfin : ∀ x, (Cl ω x).Finite)
    (F : Finset Edge) (x : Site) : (Cl (ω ∪ F) x).Finite := by
  classical
  exact ((insert x (F.biUnion Sym2.toFinset)).finite_toSet.biUnion
    (fun y _ => hfin y)).subset (forced_cluster_subset ω F x)

private theorem cut_force_comm {n : ℕ} {F : Finset Edge} (hF : F ⊆ boxEdges n) (v : Set Edge) :
    (v ∩ boxEdges n) ∪ (F : Set Edge) = (v ∪ F) ∩ boxEdges n := by
  ext e
  simp only [mem_union, mem_inter_iff, Finset.mem_coe]
  constructor
  · rintro (⟨hv,hb⟩ | hf)
    · exact ⟨Or.inl hv,hb⟩
    · exact ⟨Or.inr hf, hF hf⟩
  · rintro ⟨hv | hf, hb⟩
    · exact Or.inl ⟨hv,hb⟩
    · exact Or.inr hf

private theorem forced_box_cluster_limit {L : ℕ} {b c : ℝ≥0} (hbc : b < c)
    (hbox : ∀ (n R : ℕ) (x : Site) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (boxConfig n ω) x = cluster ω x)
    {u : Clock} (hfin : ∀ x, (Cl (sampled L c u) x).Finite) (havoid : ∀ e, u e ≠ profile L b e)
    (F : Finset Edge) :
    ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 (b : ℝ),
      Cl ((sampled L p.2 u ∩ boxEdges p.1) ∪ F) 0 = Cl (sampled L b u ∪ F) 0 := by
  have htt : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 (b : ℝ), p.2 < (c : ℝ) :=
    tendsto_snd.eventually (Iio_mem_nhds (show (b : ℝ) < c from hbc))
  have hfin' := forced_cluster_finite hfin F 0
  have hlim : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 (b : ℝ),
      Cl (sampled L p.2 u ∪ F) 0 = Cl (sampled L b u ∪ F) 0 := by
    refine cluster_eventual (union_subset_union (sampled_mono L hbc.le u) Subset.rfl)
      (htt.mono fun p hp => union_subset_union (sampled_mono L hp.le u) Subset.rfl)
      hfin' fun e => ?_
    exact (tendsto_snd.eventually (sampled_eventual_edge L b u e (havoid e))).mono
      fun _ he => or_congr he Iff.rfl
  have he (e : Edge) (_ : e ∈ F) : ∀ᶠ n in atTop, e ∈ boxEdges n := eventually_mem_boxEdges e
  have hn : Tendsto (Prod.fst : ℕ × ℝ → ℕ) (atTop ×ˢ 𝓝 (b : ℝ)) atTop := tendsto_fst
  have hF := hn.eventually (F.finite_toSet.eventually_all.mpr he)
  have hb := eventually_box_agrees hbox hn
    (hfin'.subset (PercLib.Percolation.Bond.cluster_mono
      (union_subset_union (sampled_mono L hbc.le u) Subset.rfl) 0)) hlim
  filter_upwards [hb, hF] with p hp hFp
  rwa [cut_force_comm (fun e he => hFp e he)]

@[expose] noncomputable def connectionTest (z : Site) (ω : Set Edge) : ℝ :=
  open Classical in if z ∈ Cl ω 0 then 1 else 0

theorem measurable_connectionTest (z : Site) : Measurable (connectionTest z) := by
  have h : MeasurableSet {ω : Set Edge | z ∈ Cl ω 0} := by
    rw [show {ω : Set Edge | z ∈ Cl ω 0} =
        Bridge.toBondConfig ⁻¹' {ω : Bond → Bool | z ∈ cluster ω 0} by
      ext ω
      exact (Set.ext_iff.mp (Bridge.cluster_toBondConfig ω 0) z).symm]
    exact (measurableSet_mem_cluster z).preimage Bridge.measurable_toBondConfig
  exact Measurable.ite h measurable_const measurable_const

theorem box_connection_limit {L : ℕ} {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (hbox : ∀ (n R : ℕ) (x : Site) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (boxConfig n ω) x = cluster ω x)
    (F : Finset Edge) (z : Site) :
    Tendsto (fun p : ℕ × ℝ => ∫ v, connectionTest z ((v ∩ boxEdges p.1) ∪ F)
      ∂prodBernoulli (profile L p.2)) (atTop ×ˢ 𝓝 (b : ℝ))
      (𝓝 (∫ v, connectionTest z (v ∪ F) ∂prodBernoulli (profile L b))) := by
  classical
  have hmap (t : ℝ) (E : Set Edge) :
      (∫ v, connectionTest z ((v ∩ E) ∪ F) ∂prodBernoulli (profile L t)) =
        ∫ u, connectionTest z ((sampled L t u ∩ E) ∪ F) ∂clocks :=
    by
      let H : Set Edge → ℝ := fun v => connectionTest z ((v ∩ E) ∪ F)
      change (∫ v, H v ∂prodBernoulli (profile L t)) = ∫ u, H (sampled L t u) ∂clocks
      have hm : Measurable H :=
        (measurable_connectionTest z).comp
          ((measurable_id.inter measurable_const).union measurable_const)
      rw [← (sampled_mp L t).map_eq, integral_map (sampled_mp L t).measurable.aemeasurable
        hm.aestronglyMeasurable]
  have htop :
      (∫ v, connectionTest z (v ∪ F) ∂prodBernoulli (profile L b)) =
        ∫ u, connectionTest z (sampled L b u ∪ F) ∂clocks := by
    simpa using hmap b univ
  simp_rw [hmap, htop]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun p => ((measurable_connectionTest z).comp
      (show Measurable (fun u => (sampled L p.2 u ∩ boxEdges p.1) ∪ F)
        from ((sampled_mp L p.2).measurable.inter measurable_const).union measurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => by
      unfold connectionTest
      split_ifs <;> simp)
    (integrable_const _) ?_
  filter_upwards [sample_good hc (b : ℝ)] with u hu
  apply tendsto_const_nhds.congr'
  exact (forced_box_cluster_limit hbc hbox hu.1 hu.2 F).mono fun p hp => by
    unfold connectionTest
    exact if_congr (Iff.of_eq (congrArg (fun K : Set Site => z ∈ K) hp.symm)) rfl rfl

private theorem finite_opening_bound (q : Edge → unitInterval) (F : Finset Edge)
    {A : Set (Set Edge)} (hA : MeasurableSet A) :
    (∏ e ∈ F, (unitInterval.toNNReal (q e) : ℝ≥0∞)) *
      prodBernoulli q ((· ∪ (F : Set Edge)) ⁻¹' A) ≤ prodBernoulli q A := by
  classical
  let U := (· ∪ (F : Set Edge)) ⁻¹' A
  have hm : MeasurableSet U := hA.preimage (measurable_id.union measurable_const)
  calc
    _ ≤ prodBernoulli q ((fun ω => (ω \ (F : Set Edge)) ∪ (F : Set Edge)) '' U) := by
      rw [prodBernoulli_image_overwrite q F F Subset.rfl hm]
      simpa using (mul_le_mul_right (prodBernoulli_le_prodBernoulli_compl_exists_union_mem q F hm)
        (∏ e ∈ F, (unitInterval.toNNReal (q e) : ℝ≥0∞)))
    _ ≤ _ := by
      apply measure_mono
      rintro _ ⟨ω, hω, rfl⟩
      change ω ∪ (F : Set Edge) ∈ A at hω
      change (ω \ (F : Set Edge)) ∪ F ∈ A
      convert hω using 1
      ext e
      simp only [mem_union, Set.mem_sdiff]
      tauto

theorem kernel_zero_or_eq (L : ℕ) (e : Edge) :
    (Bridge.boxKernel L e : ℝ) = 0 ∨ (Bridge.boxKernel L e : ℝ) = entryJ L := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Bridge.coe_boxKernel_mk, interaction_eq_ite]
    split_ifs <;> simp

theorem forced_probability_le {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0}
    (hbc : b ≤ c) (hc : 0 < c) (F : Finset Edge) (hF : F.card ≤ 2)
    (hpos : ∀ e ∈ F, Bridge.boxKernel L e ≠ 0) (E : Set Edge)
    {A : Set (Set Edge)} (hmeas : MeasurableSet A) (hA : IsUpperSet A) :
    let q := ENNReal.ofReal (1 - Real.exp (-(c : ℝ) * entryJ L))
    prodBernoulli (profile L b) ((fun v => (v ∩ E) ∪ F) ⁻¹' A) ≤
      (q ^ 2)⁻¹ * prodBernoulli (profile L c) A := by
  classical
  intro q
  have hqpos : 0 < q := by
    apply ENNReal.ofReal_pos.mpr
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (show 0 < (c : ℝ) from hc)) (entryJ_pos hL)))
  have hq1 : q ≤ 1 := by
    change ENNReal.ofReal (1 - Real.exp (-(c : ℝ) * entryJ L)) ≤ 1
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_nonneg _))
  have hqfix (e : Edge) (he : e ∈ F) :
      (unitInterval.toNNReal (profile L c e) : ℝ≥0∞) = q := by
    have hJ := (kernel_zero_or_eq L e).resolve_left (by exact_mod_cast hpos e he)
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    change (profile L c e : ℝ) = _
    simp only [profile, Real.toNNReal_coe, PercLib.Percolation.Bond.intensityProfile, hJ, neg_mul]
  have hmono :
      prodBernoulli (profile L b) ((fun v => (v ∩ E) ∪ F) ⁻¹' A) ≤
        prodBernoulli (profile L c) ((· ∪ (F : Set Edge)) ⁻¹' A) := by
    have h₁ := (sampled_mp L b).map_eq
    have h₂ := (sampled_mp L c).map_eq
    have hm₁ : MeasurableSet ((fun v : Set Edge => (v ∩ E) ∪ F) ⁻¹' A) :=
      hmeas.preimage ((measurable_id.inter measurable_const).union measurable_const)
    have hm₂ : MeasurableSet ((· ∪ (F : Set Edge)) ⁻¹' A) :=
      hmeas.preimage (measurable_id.union measurable_const)
    rw [← h₁, ← h₂, Measure.map_apply (sampled_mp L b).measurable hm₁,
      Measure.map_apply (sampled_mp L c).measurable hm₂]
    exact measure_mono (fun u hu => hA
      (union_subset_union (inter_subset_left.trans (sampled_mono L hbc u)) Subset.rfl) hu)
  apply hmono.trans
  have hle :
      q ^ 2 * prodBernoulli (profile L c) ((· ∪ (F : Set Edge)) ⁻¹' A) ≤
        prodBernoulli (profile L c) A := by
    calc
      _ ≤ (∏ e ∈ F, (unitInterval.toNNReal (profile L c e) : ℝ≥0∞)) *
          prodBernoulli (profile L c) ((fun v : Set Edge => v ∪ F) ⁻¹' A) := by
        gcongr
        rw [Finset.prod_congr rfl hqfix, Finset.prod_const]
        exact pow_le_pow_right_of_le_one' hq1 hF
      _ ≤ _ := finite_opening_bound _ F hmeas
  have hne : q ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h0 : q ^ 2 ≠ 0 := pow_ne_zero _ hqpos.ne'
  have h := mul_le_mul_right hle ((q ^ 2)⁻¹)
  rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hne, one_mul] at h
  exact h

@[expose] noncomputable def doubleOpening (L : ℕ) (p : Site × (Fin 2 → Edge)) (v : Set Edge) : ℝ :=
  (Bridge.boxKernel L (p.2 0) : ℝ) * (Bridge.boxKernel L (p.2 1) : ℝ) *
    (connectionTest p.1 (insert (p.2 0) (insert (p.2 1) v)) -
      connectionTest p.1 (insert (p.2 0) v) - connectionTest p.1 (insert (p.2 1) v) +
      connectionTest p.1 v)

theorem open_irrelevant {v P : Set Edge} {e : Edge} (hv : v ⊆ P) (he : e ∈ P)
    (h : ¬ ∀ a ∈ e, a ∈ Cl P 0) : Cl (insert e v) 0 = Cl v 0 := by
  have hsub : insert e v ⊆ P := insert_subset he hv
  refine (cluster_subset_of_agree hsub 0 ?_).antisymm
    (PercLib.Percolation.Bond.cluster_mono (subset_insert _ _) _)
  intro a ha b hb hab
  rcases mem_insert_iff.mp hab with hab | hab
  · exact (h (by simpa only [← hab, Sym2.forall_mem_pair] using And.intro ha hb)).elim
  · exact hab

theorem doubleOpening_zero_off {L : ℕ} (p : Site × (Fin 2 → Edge)) (v : Set Edge)
    (hp : v ∪ ({p.2 0, p.2 1} : Finset Edge) ∉ allConnected (exploredSites p)) :
    doubleOpening L p v = 0 := by
  classical
  let e := p.2 0
  let f := p.2 1
  let P := insert e (insert f v)
  have hP : v ∪ (↑({e,f} : Finset Edge) : Set Edge) = P := by ext a; simp [P]
  rw [hP] at hp
  have h : ¬ (p.1 ∈ Cl P 0 ∧ (∀ a ∈ e, a ∈ Cl P 0) ∧ ∀ a ∈ f, a ∈ Cl P 0) := by
    intro ⟨hz, he, hf⟩
    apply hp
    exact (exploredSites_subset p _).2 ⟨hz, fun i => by fin_cases i <;> assumption⟩
  by_cases hz : p.1 ∈ Cl P 0
  · by_cases he : ∀ a ∈ e, a ∈ Cl P 0
    · have hf : ¬ ∀ a ∈ f, a ∈ Cl P 0 := fun hf => h ⟨hz,he,hf⟩
      have hfP : f ∈ P := by simp [P]
      have hev : insert e v ⊆ P := insert_subset (mem_insert _ _) (by
        exact (subset_insert f v).trans (subset_insert e _))
      have hefv : Cl P 0 = Cl (insert e v) 0 := by
        rw [show P = insert f (insert e v) from insert_comm ..]
        exact open_irrelevant hev hfP hf
      have hfv := open_irrelevant ((subset_insert f v).trans (subset_insert e _)) hfP hf
      simp only [doubleOpening, connectionTest]
      change _ * _ * ((if p.1 ∈ Cl P 0 then 1 else 0) - (if p.1 ∈ Cl (insert e v) 0 then 1 else 0) -
        (if p.1 ∈ Cl (insert f v) 0 then 1 else 0) + (if p.1 ∈ Cl v 0 then 1 else 0)) = _
      rw [hefv, hfv]
      ring
    · have heP : e ∈ P := mem_insert _ _
      have hefv := open_irrelevant (subset_insert e (insert f v)) heP he
      have hev := open_irrelevant ((subset_insert f v).trans (subset_insert e _)) heP he
      simp only [doubleOpening, connectionTest]
      change _ * _ * ((if p.1 ∈ Cl P 0 then 1 else 0) - (if p.1 ∈ Cl (insert e v) 0 then 1 else 0) -
        (if p.1 ∈ Cl (insert f v) 0 then 1 else 0) + (if p.1 ∈ Cl v 0 then 1 else 0)) = _
      rw [hefv, hev]
      ring
  · have hn {u : Set Edge} (hu : u ⊆ P) : p.1 ∉ Cl u 0 :=
      fun hh => hz (PercLib.Percolation.Bond.cluster_mono hu 0 hh)
    have hn₁ := hn (subset_insert e (insert f v))
    have hn₂ := hn (insert_subset (mem_insert e (insert f v)) ((subset_insert f v).trans
      (subset_insert e (insert f v))))
    have hn₃ := hn ((subset_insert f v).trans (subset_insert e (insert f v)))
    simp [doubleOpening, connectionTest, ← show e = p.2 0 from rfl, ← show f = p.2 1 from rfl,
      P, hz, hn₁, hn₂, hn₃]

theorem doubleOpening_bound {L : ℕ} (hL : 1 ≤ L) (p : Site × (Fin 2 → Edge))
    (v : Set Edge) : ‖doubleOpening L p v‖ ≤ 4 * entryJ L ^ 2 := by
  have hg (ω : Set Edge) : ‖connectionTest p.1 ω‖ ≤ 1 := by
    unfold connectionTest
    split_ifs <;> simp
  have hJ := (entryJ_pos hL).le
  have hr (e : Edge) : ‖(Bridge.boxKernel L e : ℝ)‖ ≤ entryJ L := by
    rcases kernel_zero_or_eq L e with h | h <;> simp [h, Real.norm_of_nonneg hJ, hJ]
  let a := connectionTest p.1 (insert (p.2 0) (insert (p.2 1) v))
  let b := connectionTest p.1 (insert (p.2 0) v)
  let c := connectionTest p.1 (insert (p.2 1) v)
  let d := connectionTest p.1 v
  have hd : ‖a - b - c + d‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le (a - b) c, norm_sub_le a b, hg v, hg (insert (p.2 0) v),
      hg (insert (p.2 1) v), hg (insert (p.2 0) (insert (p.2 1) v))]
  change ‖(Bridge.boxKernel L (p.2 0) : ℝ) * (Bridge.boxKernel L (p.2 1) : ℝ) *
    (a - b - c + d)‖ ≤ _
  rw [norm_mul, norm_mul, show (4 : ℝ) * entryJ L ^ 2 = entryJ L * entryJ L * 4 by ring]
  exact mul_le_mul (mul_le_mul (hr _) (hr _) (norm_nonneg _) hJ) hd (norm_nonneg _)
    (mul_nonneg hJ hJ)

abbrev MarkIndex (m : ℕ) := Site × (Fin m → Edge)

@[expose] def markEdges {m : ℕ} (p : MarkIndex m) : Finset Edge :=
  open Classical in Finset.univ.image p.2

@[expose] def inBox {m : ℕ} (n : ℕ) (p : MarkIndex m) : Prop :=
  p.1 ∈ boxSites n ∧ ∀ i, p.2 i ∈ boxEdges n

private theorem eventually_inBox {m : ℕ} (p : MarkIndex m) : ∀ᶠ n in atTop, inBox n p := by
  have hz := eventually_mem_boxEdges s(p.1,p.1)
  filter_upwards [hz, (Filter.eventually_all).2 fun i => eventually_mem_boxEdges (p.2 i)] with n hn hm
  exact ⟨(mem_boxSites n p.1).2 ((mem_boxEdges n _).mp hn _ (Sym2.mem_mk_left _ _)), hm⟩

open Classical in
theorem boxed_sum_limit {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) {m : ℕ} (hm : m ≤ 2)
    (hM : (∫⁻ ω, (cluster ω 0).encard ^ (2 * m + 1) ∂percolationMeasure L c) < ⊤)
    {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) (H : MarkIndex m → Set Edge → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p v, ‖H p v‖ ≤ C)
    (hrate : ∀ p v, (∃ e ∈ markEdges p, Bridge.boxKernel L e = 0) → H p v = 0)
    (hsupp : ∀ p v, v ∪ (markEdges p : Set Edge) ∉ allConnected (exploredSites p) → H p v = 0)
    (hlim : ∀ p, Tendsto (fun x : ℕ × ℝ => ∫ v, H p (v ∩ boxEdges x.1)
        ∂prodBernoulli (profile L x.2))
      (atTop ×ˢ 𝓝 (b : ℝ)) (𝓝 (∫ v, H p v ∂prodBernoulli (profile L b)))) :
    Summable (fun p => g p.1 * ∫ v, H p v ∂prodBernoulli (profile L b)) ∧
    Tendsto (fun x : ℕ × ℝ => ∑' p, if inBox x.1 p then g p.1 *
        (∫ v, H p (v ∩ boxEdges x.1) ∂prodBernoulli (profile L x.2)) else 0)
      (atTop ×ˢ 𝓝 (b : ℝ)) (𝓝 (∑' p, g p.1 * ∫ v, H p v ∂prodBernoulli (profile L b))) := by
  classical
  let q := ENNReal.ofReal (1 - Real.exp (-(c : ℝ) * entryJ L))
  let M (p : MarkIndex m) := prodBernoulli (profile L c) (allConnected (exploredSites p))
  have hs := ENNReal.summable_toReal (tsum_explored_probability hc hM).ne
  let F (x : ℕ × ℝ) (p : MarkIndex m) :=
    if inBox x.1 p then g p.1 * (∫ v, H p (v ∩ boxEdges x.1) ∂prodBernoulli (profile L x.2)) else 0
  let G (p : MarkIndex m) := g p.1 * ∫ v, H p v ∂prodBernoulli (profile L b)
  let D (p : MarkIndex m) := (C * ((q ^ 2)⁻¹).toReal) * (M p).toReal
  let l := (atTop (α := ℕ)) ×ˢ 𝓝 (b : ℝ)
  have ht (p : MarkIndex m) : Tendsto (F · p) l (𝓝 (G p)) := by
    apply ((hlim p).const_mul (g p.1)).congr'
    exact (tendsto_fst.eventually (eventually_inBox p)).mono (fun x hx => (ite_eq_left hx).symm)
  have hd : ∀ᶠ x in l, ∀ p, ‖F x p‖ ≤ D p := by
    filter_upwards [tendsto_snd.eventually (Iio_mem_nhds (show (b : ℝ) < c from hbc))] with x hx p
    change ‖if inBox x.1 p then g p.1 *
        (∫ v, H p (v ∩ boxEdges x.1) ∂prodBernoulli (profile L x.2)) else 0‖ ≤
      (C * ((q ^ 2)⁻¹).toReal) * (M p).toReal
    by_cases hin : inBox x.1 p
    · rw [ite_eq_left hin, norm_mul]
      have hb : x.2.toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.mpr hx.le
      by_cases hz : ∃ e ∈ markEdges p, Bridge.boxKernel L e = 0
      · simp only [fun v => hrate p v hz, integral_zero, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      have hpos : ∀ e ∈ markEdges p, Bridge.boxKernel L e ≠ 0 := fun e he hez => hz ⟨e,he,hez⟩
      let μ := prodBernoulli (profile L x.2)
      let A := (fun v : Set Edge => (v ∩ boxEdges x.1) ∪ markEdges p) ⁻¹'
        allConnected (exploredSites p)
      have hA : MeasurableSet A := (allConnected_measurable _).preimage
        ((measurable_id.inter measurable_const).union measurable_const)
      have hcard : (markEdges p).card ≤ 2 :=
        Finset.card_image_le.trans (by simpa using hm)
      have hprob : μ A ≤ (q ^ 2)⁻¹ * M p := by
        simpa only [μ, A, q, M, profile, Real.toNNReal_coe] using
          forced_probability_le hL hb (lt_of_le_of_lt bot_le hbc) (markEdges p) hcard hpos
            (boxEdges x.1) (allConnected_measurable (exploredSites p)) (allConnected_isUpperSet _)
      have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
          (neg_neg_of_pos (NNReal.coe_pos.mpr (lt_of_le_of_lt bot_le hbc))) (entryJ_pos hL))))).ne'
      have hcap : ‖∫ v, H p (v ∩ boxEdges x.1) ∂μ‖ ≤ (μ A).toReal * C := by
        apply (norm_integral_le_integral_norm _).trans
        have hI : (∫ v, A.indicator (fun _ : Set Edge => C) v ∂μ) = (μ A).toReal * C := by
          simpa only [measureReal_def, smul_eq_mul] using integral_indicator_const (μ := μ) C hA
        rw [← hI]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((integrable_const C).indicator hA) (ae_of_all _ fun v => by
            by_cases hv : v ∈ A
            · simpa only [indicator_of_mem hv] using hbound p (v ∩ boxEdges x.1)
            · simpa only [indicator_of_notMem hv, hsupp p _ hv, norm_zero] using (le_rfl : (0 : ℝ) ≤ 0))
      calc
        _ ≤ ‖∫ v, H p (v ∩ boxEdges x.1) ∂μ‖ := mul_le_of_le_one_left (norm_nonneg _) (hg _)
        _ ≤ _ := hcap.trans (by
          rw [mul_assoc, ← ENNReal.toReal_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (ENNReal.mul_ne_top
            (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hq0)) (measure_ne_top _ _)) hprob) hC)
    · rw [ite_eq_right hin, norm_zero]
      exact mul_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

  have hDs : Summable D := hs.mul_left _
  refine ⟨Summable.of_norm_bounded hDs (fun p => ?_),
    tendsto_tsum_of_dominated_convergence hDs ht hd⟩
  exact le_of_tendsto (ht p).norm (hd.mono fun _ hx => hx p)

private theorem mergeConn_twice {α : Type*} {r z a b c d : α} (hrz : r ≠ z) :
    ((r = z ∨ ((r = a ∧ z = b) ∨ (r = b ∧ z = a))) ∨
      ((r = c ∨ ((r = a ∧ c = b) ∨ (r = b ∧ c = a))) ∧ (z = d ∨ ((z = a ∧ d = b) ∨ (z = b ∧ d = a)))) ∨
      ((r = d ∨ ((r = a ∧ d = b) ∨ (r = b ∧ d = a))) ∧ (z = c ∨ ((z = a ∧ c = b) ∨ (z = b ∧ c = a))))) ↔
      ((r = a ∧ z = b) ∨ (r = b ∧ z = a)) ∨ ((r = c ∧ z = d) ∨ (r = d ∧ z = c)) ∨ ((a = r ∧ b = c ∧ d = z ∧ b ≠ r ∧ b ≠ z) ∨ (a = r ∧ b = d ∧ c = z ∧ b ≠ r ∧ b ≠ z) ∨ (b = r ∧ a = c ∧ d = z ∧ a ≠ r ∧ a ≠ z) ∨ (b = r ∧ a = d ∧ c = z ∧ a ≠ r ∧ a ≠ z)) ∨ ((c = r ∧ d = a ∧ b = z ∧ d ≠ r ∧ d ≠ z) ∨ (c = r ∧ d = b ∧ a = z ∧ d ≠ r ∧ d ≠ z) ∨ (d = r ∧ c = a ∧ b = z ∧ c ≠ r ∧ c ≠ z) ∨ (d = r ∧ c = b ∧ a = z ∧ c ≠ r ∧ c ≠ z)) := by
  constructor
  · rintro ((h | h | h) | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact (hrz h).elim
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> grind
    · rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> grind
  · rintro (h | h | h | h) <;> grind

private theorem chain_excludes {α : Type*} {r z a b c d : α} (hrz : r ≠ z)
    (h : ((a = r ∧ b = c ∧ d = z ∧ b ≠ r ∧ b ≠ z) ∨ (a = r ∧ b = d ∧ c = z ∧ b ≠ r ∧ b ≠ z) ∨ (b = r ∧ a = c ∧ d = z ∧ a ≠ r ∧ a ≠ z) ∨ (b = r ∧ a = d ∧ c = z ∧ a ≠ r ∧ a ≠ z))) :
    ¬ ((r = a ∧ z = b) ∨ (r = b ∧ z = a)) ∧ ¬ ((r = c ∧ z = d) ∨ (r = d ∧ z = c)) ∧ ¬ ((c = r ∧ d = a ∧ b = z ∧ d ≠ r ∧ d ≠ z) ∨ (c = r ∧ d = b ∧ a = z ∧ d ≠ r ∧ d ≠ z) ∨ (d = r ∧ c = a ∧ b = z ∧ c ≠ r ∧ c ≠ z) ∨ (d = r ∧ c = b ∧ a = z ∧ c ≠ r ∧ c ≠ z)) := by
  grind

open Classical in
/-- The mixed opening increment for two contacts is the sum of the two orders of a path of length two,
minus the repeated contact term. -/
theorem second_label_increment {α : Type*} {r z a b c d : α} (hrz : r ≠ z) :
    (if (r = z ∨ ((r = a ∧ z = b) ∨ (r = b ∧ z = a))) ∨
      ((r = c ∨ ((r = a ∧ c = b) ∨ (r = b ∧ c = a))) ∧ (z = d ∨ ((z = a ∧ d = b) ∨ (z = b ∧ d = a)))) ∨
      ((r = d ∨ ((r = a ∧ d = b) ∨ (r = b ∧ d = a))) ∧ (z = c ∨ ((z = a ∧ c = b) ∨ (z = b ∧ c = a)))) then (1 : ℝ) else 0) -
      (if (r = z ∨ ((r = a ∧ z = b) ∨ (r = b ∧ z = a))) then 1 else 0) -
      (if (r = z ∨ ((r = c ∧ z = d) ∨ (r = d ∧ z = c))) then 1 else 0) =
      (if ((a = r ∧ b = c ∧ d = z ∧ b ≠ r ∧ b ≠ z) ∨ (a = r ∧ b = d ∧ c = z ∧ b ≠ r ∧ b ≠ z) ∨ (b = r ∧ a = c ∧ d = z ∧ a ≠ r ∧ a ≠ z) ∨ (b = r ∧ a = d ∧ c = z ∧ a ≠ r ∧ a ≠ z)) then 1 else 0) + (if ((c = r ∧ d = a ∧ b = z ∧ d ≠ r ∧ d ≠ z) ∨ (c = r ∧ d = b ∧ a = z ∧ d ≠ r ∧ d ≠ z) ∨ (d = r ∧ c = a ∧ b = z ∧ c ≠ r ∧ c ≠ z) ∨ (d = r ∧ c = b ∧ a = z ∧ c ≠ r ∧ c ≠ z)) then 1 else 0) -
        (if ((r = a ∧ z = b) ∨ (r = b ∧ z = a)) ∧ ((r = c ∧ z = d) ∨ (r = d ∧ z = c)) then 1 else 0) := by
  have he := if_congr (mergeConn_twice (a := a) (b := b) (c := c) (d := d) hrz)
    (rfl : (1 : ℝ) = 1) (rfl : (0 : ℝ) = 0)
  rw [he]
  simp only [hrz, false_or]
  by_cases h₁ : ((a = r ∧ b = c ∧ d = z ∧ b ≠ r ∧ b ≠ z) ∨ (a = r ∧ b = d ∧ c = z ∧ b ≠ r ∧ b ≠ z) ∨ (b = r ∧ a = c ∧ d = z ∧ a ≠ r ∧ a ≠ z) ∨ (b = r ∧ a = d ∧ c = z ∧ a ≠ r ∧ a ≠ z))
  · obtain ⟨he, hf, h₂⟩ := chain_excludes hrz h₁
    simp [h₁, h₂, he, hf]
  · by_cases h₂ : ((c = r ∧ d = a ∧ b = z ∧ d ≠ r ∧ d ≠ z) ∨ (c = r ∧ d = b ∧ a = z ∧ d ≠ r ∧ d ≠ z) ∨ (d = r ∧ c = a ∧ b = z ∧ c ≠ r ∧ c ≠ z) ∨ (d = r ∧ c = b ∧ a = z ∧ c ≠ r ∧ c ≠ z))
    · obtain ⟨hf, he, _⟩ := chain_excludes hrz h₂
      simp [h₁, h₂, he, hf]
    · by_cases he : ((r = a ∧ z = b) ∨ (r = b ∧ z = a)) <;> by_cases hf : ((r = c ∧ z = d) ∨ (r = d ∧ z = c)) <;> simp [h₁, h₂, he, hf]

theorem cluster_label_iff (v : Set Edge) (x y : Site) : y ∈ Cl v x ↔ Cl v x = Cl v y := by
  let w := Bridge.toBondConfig v
  have h : y ∈ cluster w x ↔ cluster w x = cluster w y :=
    ⟨fun h => (cluster_eq_of_mem h).symm, fun h => h.symm ▸ mem_cluster_self w y⟩
  simpa only [w, Bridge.cluster_toBondConfig] using h

open PercLib.Percolation.Bond in
theorem cluster_after_open_iff (v : Set Edge) (r z a b : Site) :
    z ∈ Cl (insert s(a,b) v) r ↔ ((Cl v r) = (Cl v z) ∨ (((Cl v r) = (Cl v a) ∧ (Cl v z) = (Cl v b)) ∨ ((Cl v r) = (Cl v b) ∧ (Cl v z) = (Cl v a)))) := by
  have hCl (x y : Site) : y ∈ Cl v x ↔ Cl v x = Cl v y :=
    cluster_label_iff v x y
  constructor
  · intro hz
    change (openGraph (insert s(a,b) v)).Reachable r z at hz
    rw [SimpleGraph.reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy ih =>
      have hlabels : ((Cl v x) = (Cl v y) ∨ (((Cl v x) = (Cl v a) ∧ (Cl v y) = (Cl v b)) ∨ ((Cl v x) = (Cl v b) ∧ (Cl v y) = (Cl v a)))) := by
        rcases (openGraph_adj_iff _ _ _).mp hxy with ⟨he, hne⟩
        rcases mem_insert_iff.mp he with he | he
        · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
        · exact Or.inl ((hCl x y).mp (mem_conn_of_mem hne he))
      grind
  · have hm := PercLib.Percolation.Bond.cluster_mono (subset_insert s(a,b) v)
    have hab : (insert s(a,b) v) ∈ conn a b := by
      by_cases h : a = b
      · subst b
        exact SimpleGraph.Reachable.refl _
      · exact mem_conn_of_mem h (mem_insert _ _)
    have hba : (insert s(a,b) v) ∈ conn b a := by rwa [conn_symm]
    rintro (hrz | ⟨hra,hzb⟩ | ⟨hrb,hza⟩)
    · exact hm _ ((hCl r z).mpr hrz)
    · exact conn_trans (hm _ ((hCl r a).mpr hra))
        (conn_trans hab (hm _ ((hCl b z).mpr hzb.symm)))
    · exact conn_trans (hm _ ((hCl r b).mpr hrb))
        (conn_trans hba (hm _ ((hCl a z).mpr hza.symm)))

theorem rooted_transport (L : ℕ) (β : ℝ≥0) (t : (Bond → Bool) → Site → Site → ℝ≥0∞)
    (hm : ∀ x y, Measurable (fun ω => t ω x y))
    (he : ∀ ω x y z, t (shiftConfig z ω) (x + z) (y + z) = t ω x y) :
    (∫⁻ ω, ∑' y, t ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := by
  rw [lintegral_tsum (fun y => (hm 0 y).aemeasurable), lintegral_tsum (fun x => (hm x 0).aemeasurable)]
  rw [← (Equiv.neg Site).tsum_eq (fun y => ∫⁻ ω, t ω 0 y ∂percolationMeasure L β)]
  refine tsum_congr fun x => ?_
  change (∫⁻ ω, t ω 0 (-x) ∂percolationMeasure L β) = _
  rw [← (measurePreserving_shiftConfig L β (-x)).lintegral_comp (hm 0 (-x))]
  exact lintegral_congr fun ω => by simpa only [add_neg_cancel, zero_add] using he ω x 0 (-x)

end Z6.Auxiliary1217
