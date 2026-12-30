module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

public import Z6.Evolution.FourierResidualEstimatesAux
import Z6.Evolution.GeneratorAux
import Z6.Evolution.AttachmentNormalizationAux
import PercLib.Percolation.Bond.ThresholdConvergence
import PercLib.Percolation.Bond.MomentDerivatives

/-! # Derivative of the unnormalized Fourier residual variance -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary875

open PercLib.Probability PercLib.Probability.FiniteProfile

private theorem integral_cutoff {ι : Type*} (p : ι → unitInterval) (S : Finset ι)
    (g : Set ι → ℝ) : (∫ ω, g (ω ∩ S) ∂prodBernoulli p) =
      ∫ η : Set S, g (Subtype.val '' η) ∂prodBernoulli (fun e : S => p e) := by
  classical
  rw [← prodBernoulli_map_restrict, integral_map (measurable_preimage_set _).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
  rfl

private theorem cutoff_generator (L : ℕ) (S : Finset (Sym2 Site)) (g : Set (Sym2 Site) → ℝ)
    (β : ℝ≥0) :
    let J := Bridge.boxKernel L
    let law := fun t : ℝ => prodBernoulli (PercLib.Percolation.Bond.intensityProfile J t.toNNReal)
    HasDerivWithinAt (fun t => ∫ ω, g (ω ∩ S) ∂law t)
      (∫ ω, ∑ e ∈ S, (J e : ℝ) * (g (insert e (ω ∩ S)) - g (ω ∩ S)) ∂law β)
      (Ici 0) (β : ℝ) := by
  classical
  intro J law
  let G := fun η : Set S => g (Subtype.val '' η)
  let W := fun t : ℝ => fun e : S => 1 - Real.exp (-t * J e)
  let p := fun t : ℝ => PercLib.Percolation.Bond.intensityProfile J t.toNNReal
  have he (t : ℝ) (ht : 0 ≤ t) (e : S) : (p t e : ℝ) = W t e := by
    simp only [p, PercLib.Percolation.Bond.intensityProfile, W, Real.coe_toNNReal _ ht, neg_mul]
  have hx (t : ℝ) (ht : 0 ≤ t) (h : Set (Sym2 Site) → ℝ) :
      (∫ ω, h (ω ∩ S) ∂law t) = expectation (W t) (fun ω => h (Subtype.val '' toSet ω)) := by
    rw [integral_cutoff, integral_prodBernoulli_eq_expectation]
    exact congrArg (fun q => expectation q _) (funext (he t ht))
  have h := (Auxiliary27.expectation_opening_deriv (fun e : S => (J e : ℝ)) β (fun ω => G (toSet ω)))
    |>.hasDerivWithinAt (s := Ici 0)
  apply (h.congr (fun t ht => hx t ht g) (hx β β.coe_nonneg g)).congr_deriv
  rw [hx β β.coe_nonneg (fun η => ∑ e ∈ S, (J e : ℝ) * (g (insert e η) - g η))]
  apply congrArg (expectation _)
  funext ω
  simp only [G, toSet_force_true, Set.image_insert_eq]
  exact Finset.sum_attach S (fun e => (J e : ℝ) * (g (insert e (Subtype.val '' toSet ω)) - g (Subtype.val '' toSet ω)))

/-- A cofinal family of finite-volume derivatives tending jointly to the target slope
gives the derivative of the pointwise limit, also at the left endpoint. -/
theorem derivative_limit {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.NeBot] (S : Set ℝ) (hS : Convex ℝ S) (b : ℝ) (hb : b ∈ S)
    (f df : ι → ℝ → E) (F : ℝ → E) (d : E)
    (hf : ∀ i t, t ∈ S → HasDerivWithinAt (f i) (df i t) S t)
    (hlim : ∀ t ∈ S, Tendsto (fun i => f i t) l (𝓝 (F t)))
    (hdf : Tendsto (fun p : ι × ℝ => df p.1 p.2) (l ×ˢ 𝓝[S] b) (𝓝 d)) :
    HasDerivWithinAt F d S b := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he := Metric.tendsto_nhds.mp hdf ε hε
  obtain ⟨I, hI, U, hU, hIU⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let V := Metric.ball b δ ∩ S
  have hbV : b ∈ V := ⟨Metric.mem_ball_self hδ,hb⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ))
    self_mem_nhdsWithin] with t ht
  have hl := (((hlim t ht.2).sub (hlim b hb)).sub_const ((t - b) • d)).norm
  apply le_of_tendsto hl
  filter_upwards [hI] with i hi
  have hder (x) (hx : x ∈ V) :
      HasDerivWithinAt (fun y => f i y - y • d) (df i x - d) V x := by
    exact (hf i x hx.2 |>.mono inter_subset_right).sub
      (by simpa using (hasDerivWithinAt_id x V).smul_const d)
  have hbound (x) (hx : x ∈ V) : ‖df i x - d‖ ≤ ε := by
    have := hIU (show (i,x) ∈ I ×ˢ U from ⟨hi,hsub hx⟩)
    simpa only [dist_eq_norm] using (show dist (df i x) d < ε from this).le
  have hh := ((convex_ball b δ).inter hS).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound hbV ht
  simpa only [sub_smul, sub_sub_sub_comm] using hh

private abbrev Edge := Sym2 Site
private abbrev Cl := PercLib.Percolation.Bond.cluster (V := Site)
private abbrev Clock := Edge → unitInterval
private noncomputable abbrev clocks : Measure Clock := Measure.infinitePi (fun _ => volume)
private noncomputable abbrev profile (L : ℕ) (b : ℝ) :=
  PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal
private def sampled (L : ℕ) (b : ℝ) (u : Clock) : Set Edge := {e | u e ≤ profile L b e}

private theorem sampled_mp (L : ℕ) (b : ℝ) :
    MeasurePreserving (sampled L b) clocks (prodBernoulli (profile L b)) :=
  ⟨PercLib.Percolation.Bond.measurable_setOf_le_apply _, infinitePi_volume_map_setOf_le_eq_prodBernoulli _⟩

private theorem sampled_mono (L : ℕ) {b c : ℝ} (h : b ≤ c) (u : Clock) :
    sampled L b u ⊆ sampled L c u := fun e he => he.trans (PercLib.Percolation.Bond.intensityProfile_mono _ (Real.toNNReal_mono h) e)

private theorem cluster_eventual {ι : Type*} {l : Filter ι} {u : ι → Set Edge}
    {v w : Set Edge} {x : Site} (hvw : v ⊆ w) (huw : ∀ᶠ i in l, u i ⊆ w)
    (hfin : (Cl w x).Finite) (he : ∀ e, ∀ᶠ i in l, e ∈ u i ↔ e ∈ v) :
    ∀ᶠ i in l, Cl (u i) x = Cl v x := by
  let K := Cl w x
  have hE := (hfin.prod hfin).image (fun z : Site × Site => s(z.1,z.2))
  filter_upwards [huw, hE.eventually_all.mpr (fun e _ => he e)] with i hi h
  exact PercLib.Percolation.Bond.cluster_eq_of_forall_mem_iff hi hvw (C := K) Subset.rfl
    (fun a ha b hb => h _ ⟨(a,b), ⟨ha,hb⟩, rfl⟩)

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
      (sample_config_mp L c).quasiMeasurePreserving.ae (Auxiliary2965.ae_finite_clusters hc)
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

private theorem sample_cluster_limit {L : ℕ} {b c : ℝ≥0} (hbc : b < c)
    {u : Clock} (hfin : ∀ x, (Cl (sampled L c u) x).Finite) (havoid : ∀ e, u e ≠ profile L b e)
    (x : Site) :
    ∀ᶠ p : Finset Edge × ℝ in atTop ×ˢ 𝓝 (b : ℝ),
      Cl (sampled L p.2 u ∩ p.1) x = Cl (sampled L b u) x := by
  refine cluster_eventual (sampled_mono L hbc.le u) ?_ (hfin x) ?_
  · filter_upwards [tendsto_snd.eventually (Iio_mem_nhds (show (b:ℝ) < c from hbc))] with p hp
    exact inter_subset_left.trans (sampled_mono L hp.le u)
  intro e
  have ha := sampled_eventual_edge L b u e (havoid e)
  filter_upwards [tendsto_snd.eventually ha, tendsto_fst.eventually (eventually_ge_atTop {e})]
    with p ht he
  simpa [Finset.singleton_subset_iff.mp he] using ht

private noncomputable abbrev sz (A : Set Site) : ℝ≥0∞ := A.encard
private noncomputable abbrev rate (L : ℕ) (e : Edge) : ℝ≥0∞ := (Bridge.boxKernel L e : ℝ≥0∞)

open Classical in
private noncomputable def boundRow (L : ℕ) (ω : Bond → Bool) (a b : Site) : ℝ≥0∞ :=
  if a ∈ cluster ω 0 then rate L s(a,b) * (sz (cluster ω 0) + sz (cluster ω b)) else 0

private theorem rate_pair (L : ℕ) (a b : Site) :
    rate L s(a,b) = ENNReal.ofReal (interaction L (b-a)) := by
  rw [← Bridge.coe_boxKernel_mk, ENNReal.ofReal_coe_nnreal]

private theorem boundRow_measurable (L : ℕ) (a b : Site) :
    Measurable (fun ω => boundRow L ω a b) := by
  exact (measurable_const.mul ((Auxiliary2965.measurable_size 0).add (Auxiliary2965.measurable_size b))).ite
    (Auxiliary2965.measurable_mem 0 a) measurable_const

private theorem boundRow_int {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' p : Site × Site, boundRow L ω p.1 p.2 ∂percolationMeasure L β) < ⊤ := by
  classical
  let S := fun ω => sz (cluster ω 0)
  let H := fun (ω : Bond → Bool) (a b : Site) =>
    (cluster ω 0).indicator (fun a => rate L s(a,b) * (2*S ω)) a
  have hpt ω a b : boundRow L ω a b ≤ H ω a b + Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 a b := by
    by_cases ha : a ∈ cluster ω 0 <;> by_cases hb : b ∈ cluster ω 0
    · simp only [boundRow, ha, ite_true, H, Set.indicator_of_mem, Auxiliary2965.pairRow, hb,
        not_true_eq_false, and_false, ite_false, add_zero, cluster_eq_of_mem hb, S, two_mul]
      rfl
    · simp only [boundRow, ha, ite_true, H, Set.indicator_of_mem, Auxiliary2965.pairRow, hb,
        not_false_eq_true, and_self, mul_one, rate_pair, S, mul_add, two_mul]
      gcongr
      exact le_add_self
    all_goals simp [boundRow, H, Auxiliary2965.pairRow, ha]
  have hH (ω) : (∑' p : Site × Site, H ω p.1 p.2) = 2 * S ω ^ 2 := by
    rw [tsum_prod']
    have hrow (a : Site) : (∑' b, H ω a b) = (cluster ω 0).indicator (fun _ => 2*S ω) a := by
      by_cases ha : a ∈ cluster ω 0
      · simp only [H, Set.indicator_of_mem ha, ENNReal.tsum_mul_right, rate_pair, Auxiliary2965.rate_row L a hL, one_mul]
      · simp [H, ha]
    simp_rw [hrow]
    rw [← tsum_subtype, ENNReal.tsum_set_const]
    dsimp only [S, sz]
    ring
  calc
    _ ≤ ∫⁻ ω, (2*S ω^2 + ∑' a : Site, ∑' b : Site, Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 a b)
      ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← hH, ← tsum_prod' (f := fun p : Site × Site => Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 p.1 p.2), ← tsum_add]
      exact tsum_le_tsum (fun p => hpt ω p.1 p.2)
    _ = 2*volumeMoment L β 2 + Auxiliary2965.mergerRows L β := by
      have hm : Measurable (fun ω => S ω ^ 2) := measurable_encard_cluster.pow_const 2
      have hm2 : Measurable (fun ω => 2 * S ω ^ 2) := measurable_const.mul hm
      rw [lintegral_add_left hm2, lintegral_const_mul _ hm]
      rfl
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ 2),
      Auxiliary2965.mergerRows_lt_top hL hβ⟩

open PercLib.Percolation.Bond in
private theorem increment_bound {L : ℕ} (g : Set Site → ℝ) (C : ℝ≥0∞)
    (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * sz A) {v w : Set Edge} (hvw : v ⊆ w)
    (hw : ∀ x, (Cl w x).Finite) (a b : Site) :
    ‖(Bridge.boxKernel L s(a,b) : ℝ) * (g (Cl (insert s(a,b) v) 0) - g (Cl v 0))‖ₑ ≤
      (2*C) * (boundRow L (Bridge.toBondConfig w) a b + boundRow L (Bridge.toBondConfig w) b a) := by
  classical
  have hs (x) : sz (Cl v x) ≤ sz (Cl w x) := by
    exact_mod_cast encard_le_encard (PercLib.Percolation.Bond.cluster_mono hvw x)
  have hf (x) := (hw x).subset (PercLib.Percolation.Bond.cluster_mono hvw x)
  have hside (x y : Site) (hx : (0 : Site) ∈ Cl v x) :
      ‖(Bridge.boxKernel L s(x,y) : ℝ) * (g (Cl (insert s(x,y) v) 0) - g (Cl v 0))‖ₑ ≤
        (2*C) * boundRow L (Bridge.toBondConfig w) x y := by
    have heq : Cl v 0 = Cl v x := (cluster_eq_iff_conn v x 0).2 hx |>.symm
    have hxw : x ∈ Cl w 0 := PercLib.Percolation.Bond.cluster_mono hvw 0 ((PercLib.Percolation.Bond.mem_cluster_comm v _ _).1 hx)
    simp only [boundRow, Bridge.cluster_toBondConfig, Cl] at hxw ⊢
    rw [ite_eq_left hxw, eNorm_mul, Real.eNorm_eq_ofReal (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, cluster_insert_of_mem v x y 0 (Or.inl hx)]
    have hu : sz (Cl v x ∪ Cl v y) ≤ sz (Cl v 0) + sz (Cl v y) := by
      rw [heq]
      exact_mod_cast encard_union_le (Cl v x) (Cl v y)
    calc
      _ ≤ rate L s(x,y) * (C * (sz (Cl w 0) + sz (Cl w y)) + C * (sz (Cl w 0) + sz (Cl w y))) := by
        refine mul_le_mul_right (eNorm_sub_le.trans (add_le_add ?_ ?_)) _
        · exact (hg _ ((hf x).union (hf y))).trans (mul_le_mul_right (hu.trans (add_le_add (hs 0) (hs y))) C)
        · exact (hg _ (hf 0)).trans (mul_le_mul_right ((hs 0).trans le_self_add) C)
      _ = _ := by dsimp only [Cl, rate]; ring
  by_cases ha : (0 : Site) ∈ Cl v a
  · exact (hside a b ha).trans (mul_le_mul_right le_self_add _)
  by_cases hb : (0 : Site) ∈ Cl v b
  · rw [Sym2.eq_swap]
    exact (hside b a hb).trans (mul_le_mul_right le_add_self _)
  dsimp only [Cl]
  rw [cluster_insert_of_not_mem v a b 0 (fun h => h.elim ha hb), sub_self, mul_zero, eNorm_zero]
  exact bot_le

private noncomputable def edgeBound (L : ℕ) (C : ℝ≥0∞) (ω : Bond → Bool) (e : Edge) :=
  (2*C) * (boundRow L ω e.out.1 e.out.2 + boundRow L ω e.out.2 e.out.1)

private theorem edgeBound_measurable (L : ℕ) (C : ℝ≥0∞) :
    Measurable (fun ω => ∑' e, edgeBound L C ω e) :=
  Measurable.tsum (fun e => measurable_const.mul
    ((boundRow_measurable L e.out.1 e.out.2).add (boundRow_measurable L e.out.2 e.out.1)))

private theorem edgeBound_int {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    (∫⁻ ω, ∑' e, edgeBound L C ω e ∂percolationMeasure L b) < ⊤ := by
  let B := fun ω (p : Site × Site) => boundRow L ω p.1 p.2
  have hinj : Function.Injective (fun e : Edge => e.out) := fun e f h => by
    simpa only [Sym2.mk_fst_out_snd_out] using congrArg (fun p : Site × Site => s(p.1,p.2)) h
  have hsum (ω) : (∑' e, edgeBound L C ω e) ≤ (2*C*2) * ∑' p, B ω p := by
    simp only [edgeBound, ENNReal.tsum_mul_left, tsum_add]
    rw [mul_assoc (2*C) 2, two_mul (∑' p, B ω p)]
    apply mul_le_mul_right
    apply add_le_add (tsum_comp_le_tsum_of_injective hinj (B ω))
    exact tsum_comp_le_tsum_of_injective ((Equiv.prodComm Site Site).injective.comp hinj) (B ω)
  apply (lintegral_mono hsum).trans_lt
  have hm : Measurable (fun ω => ∑' p, B ω p) := Measurable.tsum fun p => boundRow_measurable L p.1 p.2
  rw [lintegral_const_mul _ hm]
  exact ENNReal.mul_lt_top (by finiteness) (boundRow_int hL hb)

private noncomputable def openDelta (L : ℕ) (g : Set Site → ℝ) (v : Set Edge) (e : Edge) : ℝ :=
  (Bridge.boxKernel L e : ℝ) * (g (Cl (insert e v) 0) - g (Cl v 0))

private theorem openDelta_bound {L : ℕ} (g : Set Site → ℝ) (C : ℝ≥0∞)
    (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * sz A) {v w : Set Edge} (h : v ⊆ w)
    (hw : ∀ x, (Cl w x).Finite) (e : Edge) :
    ‖openDelta L g v e‖ₑ ≤ edgeBound L C (Bridge.toBondConfig w) e := by
  simpa only [openDelta, edgeBound, Sym2.mk_fst_out_snd_out] using
    increment_bound (L := L) g C hg h hw e.out.1 e.out.2

private theorem openDelta_eventual {ι : Type*} {l : Filter ι} {v : ι → Set Edge} {w : Set Edge}
    (h : ∀ x, ∀ᶠ i in l, Cl (v i) x = Cl w x) (L : ℕ) (g : Set Site → ℝ) (e : Edge) :
    ∀ᶠ i in l, openDelta L g (v i) e = openDelta L g w e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    filter_upwards [h 0, h a, h b] with i h0 ha hb
    dsimp only [openDelta, Cl] at *
    by_cases hm : (0 : Site) ∈ Cl w a ∪ Cl w b
    · have hm' : (0 : Site) ∈ Cl (v i) a ∪ Cl (v i) b := by simpa only [Cl, ha, hb] using hm
      simp only [PercLib.Percolation.Bond.cluster_insert_of_mem _ _ _ _ hm',
        PercLib.Percolation.Bond.cluster_insert_of_mem _ _ _ _ hm, ha, hb, h0]
    · have hm' : (0 : Site) ∉ Cl (v i) a ∪ Cl (v i) b := by simpa only [Cl, ha, hb] using hm
      simp only [PercLib.Percolation.Bond.cluster_insert_of_not_mem _ _ _ _ hm',
        PercLib.Percolation.Bond.cluster_insert_of_not_mem _ _ _ _ hm, h0]

private theorem measurable_Cl (x : Site) : Measurable (fun v => Cl v x) :=
  measurable_set_iff.mpr fun y => measurableSet_setOfPred.mp (PercLib.Percolation.Bond.measurableSet_conn x y)

private theorem openDelta_meas {L : ℕ} {g : Set Site → ℝ} (hm : Measurable g) (e : Edge) :
    Measurable (fun v => openDelta L g v e) := by
  have he : Measurable (fun v : Set Edge => insert e v) := by
    simpa only [singleton_union, id_eq] using (measurable_const (a := ({e} : Set Edge))).union measurable_id
  exact measurable_const.mul (((hm.comp (measurable_Cl 0)).comp he).sub (hm.comp (measurable_Cl 0)))

private theorem generator_limit {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) {g : Set Site → ℝ} (hm : Measurable g)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * sz A) :
    Tendsto (fun p : Finset Edge × ℝ => ∫ u, ∑ e ∈ p.1,
      openDelta L g (sampled L p.2 u ∩ p.1) e ∂clocks)
      (atTop ×ˢ 𝓝 (b : ℝ)) (𝓝 (∫ u, ∑' e, openDelta L g (sampled L b u) e ∂clocks)) := by
  classical
  let B := fun u => edgeBound L C (Bridge.toBondConfig (sampled L c u))
  let M := fun u => ∑' e, B u e
  have hmM : Measurable M := (edgeBound_measurable L C).comp (sample_config_mp L c).measurable
  have hi : (∫⁻ u, M u ∂clocks) < ⊤ := by
    dsimp only [M, B]
    rw [(sample_config_mp L c).lintegral_comp (edgeBound_measurable L C)]
    exact edgeBound_int hL hc hC
  have hM := ae_lt_top' hmM.aemeasurable hi.ne
  have hgood := sample_good hc b
  let V := fun (p : Finset Edge × ℝ) u => sampled L p.2 u ∩ (p.1 : Set Edge)
  let D := fun p u e => openDelta L g (V p u) e
  let E := fun (p : Finset Edge × ℝ) u e => if e ∈ p.1 then D p u e else 0
  let l : Filter (Finset Edge × ℝ) := atTop ×ˢ 𝓝 (b : ℝ)
  have hsub : ∀ᶠ p in l, ∀ u, V p u ⊆ sampled L c u := by
    filter_upwards [tendsto_snd.eventually (Iio_mem_nhds (show (b : ℝ) < c from hbc))] with p hp u
    exact inter_subset_left.trans (sampled_mono L hp.le u)
  have hbd (p) (u) (h : V p u ⊆ sampled L c u) (hf : ∀ x, (Cl (sampled L c u) x).Finite)
      (e : Edge) : ‖E p u e‖ₑ ≤ B u e := by
    dsimp only [E]
    split_ifs
    · exact openDelta_bound g C hg h hf e
    · simp
  have hEq (p) (u) : (∑' e, E p u e) = ∑ e ∈ p.1, D p u e := by
    rw [tsum_eq_sum (s := p.1) (fun e he => by simp [E, he])]
    exact Finset.sum_congr rfl fun e he => by simp [E, he]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => (M u).toReal)
  · exact Eventually.of_forall fun p => (Finset.measurable_fun_sum p.1 fun e _ =>
      (openDelta_meas hm e).comp ((sampled_mp L p.2).measurable.inter measurable_const)).aestronglyMeasurable
  · filter_upwards [hsub] with p hp
    filter_upwards [hgood, hM] with u hu huM
    change ‖∑ e ∈ p.1, D p u e‖ ≤ _
    rw [← hEq]
    have h := (eNorm_tsum_le_tsum_eNorm (f := E p u)).trans (tsum_le_tsum (hbd p u (hp u) hu.1))
    simpa only [toReal_eNorm] using ENNReal.toReal_mono huM.ne h
  · exact integrable_toReal_of_lintegral_ne_top hmM.aemeasurable hi.ne
  · filter_upwards [hgood, hM] with u hu huM
    change Tendsto (fun p => ∑ e ∈ p.1, D p u e) l _
    simp_rw [← hEq]
    apply tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal huM.ne)
    · intro e
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [tendsto_fst.eventually (eventually_ge_atTop {e}),
        openDelta_eventual (fun x => sample_cluster_limit hbc hu.1 hu.2 x) L g e] with p hp he
      simpa only [E, Finset.singleton_subset_iff.mp hp, ite_true] using he
    · filter_upwards [hsub] with p hp e
      have hBe : B u e ≠ ⊤ := ne_top_of_le_ne_top huM.ne (le_tsum (B u) e)
      simpa only [toReal_eNorm] using ENNReal.toReal_mono hBe (hbd p u (hp u) hu.1 e)

private theorem clock_moment {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    let M := fun u => C * sz (Cl (sampled L c u) 0)^k
    Measurable M ∧ (∫⁻ u, M u ∂clocks) < ⊤ := by
  let B := fun (ω : Bond → Bool) => C * sz (cluster ω 0)^k
  have hm : Measurable B := measurable_const.mul (measurable_encard_cluster.pow_const k)
  have hi : (∫⁻ ω, B ω ∂percolationMeasure L c) < ⊤ := by
    rw [show (∫⁻ ω, B ω ∂percolationMeasure L c) = C * volumeMoment L c k from lintegral_const_mul _ (measurable_encard_cluster.pow_const k)]
    exact ENNReal.mul_lt_top hC.lt_top (volumeMoment_lt_top hc k)
  simpa only [B, Function.comp_def, Bridge.cluster_toBondConfig, Cl] using
    And.intro (hm.comp (sample_config_mp L c).measurable) (((sample_config_mp L c).lintegral_comp hm).trans_lt hi)

private theorem value_limit {L : ℕ} {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) {g : Set Site → ℝ} (hm : Measurable g)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * sz A) :
    Tendsto (fun S : Finset Edge => ∫ u, g (Cl (sampled L b u ∩ S) 0) ∂clocks)
      atTop (𝓝 (∫ u, g (Cl (sampled L b u) 0) ∂clocks)) := by
  let M := fun u => C * sz (Cl (sampled L c u) 0)
  obtain ⟨hmM,hi⟩ : Measurable M ∧ (∫⁻ u, M u ∂clocks) < ⊤ := by simpa only [pow_one] using clock_moment hc 1 C hC
  apply tendsto_integral_filter_of_dominated_convergence (fun u => (M u).toReal)
  · exact Eventually.of_forall fun S => ((hm.comp (measurable_Cl 0)).comp
      ((sampled_mp L b).measurable.inter measurable_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun S => by
      filter_upwards [sample_good hc b, ae_lt_top' hmM.aemeasurable hi.ne] with u hu huM
      have h := PercLib.Percolation.Bond.cluster_mono
        (show sampled L b u ∩ (S : Set Edge) ⊆ sampled L c u from inter_subset_left.trans (sampled_mono L hbc.le u)) 0
      have hsz : sz (Cl (sampled L b u ∩ S) 0) ≤ sz (Cl (sampled L c u) 0) := by exact_mod_cast encard_le_encard h
      have hle : ‖g (Cl (sampled L b u ∩ S) 0)‖ₑ ≤ M u := by
        exact
          (hg _ ((hu.1 0).subset h)).trans (mul_le_mul_right hsz C)
      simpa only [toReal_eNorm] using ENNReal.toReal_mono huM.ne hle
  · exact integrable_toReal_of_lintegral_ne_top hmM.aemeasurable hi.ne
  · filter_upwards [sample_good hc b] with u hu
    apply tendsto_nhds_of_eventually_eq
    have ht : Tendsto (fun S : Finset Edge => (S, (b : ℝ))) atTop (atTop ×ˢ 𝓝 (b : ℝ)) :=
      tendsto_id.prodMk tendsto_const_nhds
    filter_upwards [ht.eventually (sample_cluster_limit hbc hu.1 hu.2 0)] with S h
    exact congrArg g h

private theorem sample_integral (L : ℕ) (t : ℝ) {g : Set Edge → ℝ} (hm : Measurable g) :
    (∫ v, g v ∂prodBernoulli (profile L t)) = ∫ u, g (sampled L t u) ∂clocks := by
  have h := sampled_mp L t
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]

private theorem root_integral_clock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ) (t : ℝ) {g : Set Site → E} (hm : StronglyMeasurable g) :
    (∫ ω, g (cluster ω 0) ∂percolationMeasure L t.toNNReal) = ∫ u, g (Cl (sampled L t u) 0) ∂clocks := by
  have H := sample_config_mp L t.toNNReal
  have h : StronglyMeasurable (fun ω => g (cluster ω 0)) := hm.comp_measurable (Bridge.measurable_cluster 0)
  rw [← H.map_eq, integral_map H.measurable.aemeasurable h.aestronglyMeasurable]
  have he : sampled L (t.toNNReal : ℝ) = sampled L t := by
    funext u
    ext e
    simp only [sampled, profile, Set.mem_ofPred_eq, Real.toNNReal_coe]
  simp only [he, Bridge.cluster_toBondConfig, Cl]

theorem opening_integral_rows {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (g : Set Site → ℝ) :
    openingIntegral L b g = ∫ v, finLift (fun A => ∑' B : clustersOff A (Bridge.toBondConfig v),
      (mergeRate L A B).toReal * (g ((A : Set Site) ∪ B) - g A)) (PercLib.Percolation.Bond.cluster v 0)
      ∂prodBernoulli (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b) := by
  apply integral_congr_ae
  have hm : MeasurePreserving Bridge.toBondConfig _ (percolationMeasure L b) :=
    ⟨Bridge.measurable_toBondConfig, (Bridge.percolationMeasure_eq_map L b).symm⟩
  filter_upwards [hm.quasiMeasurePreserving.ae (Auxiliary2965.ae_finite_clusters hb)] with v hv
  obtain ⟨A,hA⟩ := (hv 0).exists_finset_coe
  have hK := (Bridge.cluster_toBondConfig v 0).symm.trans hA.symm
  rw [boundary_delta v L g A hK, hK, finLift_coe]
  simpa only [Bridge.cluster_toBondConfig] using boundary_to_off L A (Bridge.toBondConfig v) hA.symm
    (fun B => g ((A : Set Site) ∪ B) - g A)

/-- Infinite-volume opening formula for a measurable observable with linear growth
on finite rooted clusters, including the right derivative at intensity zero. -/
theorem rooted_opening_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {g : Set Site → ℝ} (hm : Measurable g)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hg : ∀ A, A.Finite → ‖g A‖ₑ ≤ C * (A.encard : ℝ≥0∞)) :
    HasDerivWithinAt (fun t : ℝ => ∫ ω, g (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (openingIntegral L b g) (Ici 0) (b : ℝ) := by
  classical
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbc' : b < c := by exact_mod_cast hbc
  let S := Ici 0 ∩ Iio (c : ℝ)
  have htS : S ∈ 𝓝[Ici 0] (b : ℝ) := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (b : ℝ) < c from hbc')))
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin (t := S) _ htS
  let f := fun (I : Finset Edge) t => ∫ v, g (Cl (v ∩ I) 0) ∂prodBernoulli (profile L t)
  let df := fun (I : Finset Edge) t => ∫ v, ∑ e ∈ I, openDelta L g (v ∩ I) e ∂prodBernoulli (profile L t)
  apply derivative_limit (l := atTop) S ((convex_Ici 0).inter (convex_Iio _)) _ ⟨b.coe_nonneg,hbc'⟩ f df
  · intro I t ht
    have h := cutoff_generator L I (fun v => g (Cl v 0)) t.toNNReal
    dsimp only at h
    rw [Real.coe_toNNReal _ ht.1] at h
    exact h.mono inter_subset_left
  · intro t ht
    have ht0 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
    have htc : t.toNNReal < c := by change (t.toNNReal : ℝ) < c; rw [ht0]; exact ht.2
    have hp := value_limit htc hc hm hC hg
    have hlaw := root_integral_clock L t hm.stronglyMeasurable
    rw [ht0, ← hlaw] at hp
    convert hp using 1
    funext I
    exact sample_integral L t ((hm.comp (measurable_Cl 0)).comp (measurable_id.inter measurable_const))
  · have hh := (generator_limit hL hbc' hc hm hC hg).mono_left
        (Filter.prod_mono le_rfl (show 𝓝[S] (b : ℝ) ≤ 𝓝 (b : ℝ) from nhdsWithin_le_nhds))
    convert hh using 2
    · rename_i p
      exact sample_integral L p.2 (Finset.measurable_fun_sum p.1 (fun e _ =>
        (openDelta_meas hm e).comp (measurable_id.inter measurable_const)))
    · simpa only [profile, Real.toNNReal_coe, openDelta, Cl] using
        sample_integral L b (Measurable.tsum (fun e => openDelta_meas hm e))

private theorem full_cluster_limit {L : ℕ} {b c : ℝ≥0} (hbc : b < c) {u : Clock}
    (hfin : ∀ x, (Cl (sampled L c u) x).Finite) (havoid : ∀ e, u e ≠ profile L b e) (x : Site) :
    ∀ᶠ t : ℝ in 𝓝 (b : ℝ), Cl (sampled L t u) x = Cl (sampled L b u) x :=
  cluster_eventual (sampled_mono L hbc.le u)
    (Filter.Eventually.mono (p := fun t : ℝ => t < c) (Iio_mem_nhds (show (b : ℝ) < c from hbc)) fun _ ht => sampled_mono L ht.le u)
    (hfin x) (fun e => sampled_eventual_edge L b u e (havoid e))

/-- Derivative from the changing observable alone. The measure in the increment is
evaluated at the moving intensity. The bound on its slopes can have polynomial growth. -/
theorem moving_root_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] {L : ℕ} {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (g : ℝ → Set Site → E) (dg : Set Site → E)
    (hm : ∀ t, StronglyMeasurable (g t)) (hdm : StronglyMeasurable dg)
    (hder : ∀ A, A.Finite → HasDerivWithinAt (fun t => g t A) (dg A) (Ici 0) (b : ℝ))
    (k : ℕ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hs : ∀ t ∈ Ico 0 (c : ℝ), ∀ A, A.Finite →
      ‖slope (fun t => g t A) (b : ℝ) t‖ₑ ≤ C * (A.encard : ℝ≥0∞)^k) :
    HasDerivWithinAt (fun t : ℝ => ∫ ω, g t (cluster ω 0) - g b (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (∫ ω, dg (cluster ω 0) ∂percolationMeasure L b) (Ici 0) (b : ℝ) := by
  let K := fun t u => Cl (sampled L t u) 0
  let M := fun u => C * sz (K c u)^k
  obtain ⟨hmM,hi⟩ : Measurable M ∧ (∫⁻ u, M u ∂clocks) < ⊤ := clock_moment hc k C hC
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hD : Tendsto (fun t => ∫ u, slope (fun v => g v (K t u)) (b : ℝ) t ∂clocks)
      (𝓝[Ici 0 \ {(b : ℝ)}] (b : ℝ)) (𝓝 (∫ u, dg (K b u) ∂clocks)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => (M u).toReal)
    · exact Eventually.of_forall fun t => by
        have hK : Measurable (K t) := (measurable_Cl 0).comp (sampled_mp L t).measurable
        exact (((hm t).comp_measurable hK).sub ((hm b).comp_measurable hK)).const_smul _ |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (show (b : ℝ) < c from hbc))] with t ht htc
      filter_upwards [sample_good hc b, ae_lt_top' hmM.aemeasurable hi.ne] with u hu huM
      have h := PercLib.Percolation.Bond.cluster_mono (sampled_mono L htc.le u) 0
      have hsz : sz (K t u) ≤ sz (K c u) := by exact_mod_cast encard_le_encard h
      have hbnd : ‖slope (fun v => g v (K t u)) (b : ℝ) t‖ₑ ≤ M u := by
        exact
          (hs t ⟨ht.1,htc⟩ _ ((hu.1 0).subset h)).trans (mul_le_mul_right (pow_le_pow_left' hsz k) C)
      simpa only [toReal_eNorm] using ENNReal.toReal_mono huM.ne hbnd
    · exact integrable_toReal_of_lintegral_ne_top hmM.aemeasurable hi.ne
    · filter_upwards [sample_good hc b] with u hu
      have hf := (hu.1 0).subset (PercLib.Percolation.Bond.cluster_mono (sampled_mono L hbc.le u) 0)
      apply (hasDerivWithinAt_iff_tendsto_slope.mp (hder _ hf)).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (full_cluster_limit hbc hu.1 hu.2 0)] with t ht
      simp only [K, ht, Cl]
      rfl
  have hval (t : ℝ) := root_integral_clock L t ((hm t).sub (hm b))
  have hdv := root_integral_clock L (b : ℝ) hdm
  rw [Real.toNNReal_coe] at hdv
  rw [hdv]
  apply hD.congr'
  filter_upwards with t
  rw [slope_def_module]
  simp only [sub_self, integral_zero, sub_zero]
  rw [show (∫ ω, g t (cluster ω 0) - g b (cluster ω 0) ∂percolationMeasure L t.toNNReal) =
    ∫ u, g t (K t u) - g b (K t u) ∂clocks from hval t, ← integral_smul]
  rfl

/-- Product rule for the lattice law and a finite-cluster observable, with an
explicit edge integral for the law derivative. -/
theorem moving_root_derivative {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (f df : ℝ → Finset Site → ℝ)
    (C D : ℝ≥0) (k : ℕ)
    (hf : ∀ t ∈ Ico 0 (c : ℝ), ∀ A : Finset Site, ‖f t A‖ ≤ (C : ℝ) * A.card)
    (hd : ∀ t ∈ Ico 0 (c : ℝ), ∀ A : Finset Site,
      HasDerivWithinAt (fun y => f y A) (df t A) (Ici 0) t ∧ ‖df t A‖ ≤ (D : ℝ) * (A.card : ℝ)^k) :
    let g := fun t => finLift (f t)
    HasDerivWithinAt (fun t : ℝ => ∫ ω, g t (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      ((openingIntegral L b (g b)) +
        ∫ ω, finLift (df b) (cluster ω 0) ∂percolationMeasure L b) (Ici 0) (b : ℝ) := by
  intro g
  let I := Ico 0 (c : ℝ)
  have hbI : (b : ℝ) ∈ I := ⟨b.coe_nonneg,hbc⟩
  have hb := (ENNReal.coe_lt_coe.mpr hbc).trans hc
  have hnorm (t) (ht : t ∈ I) (A : Set Site) (hA : A.Finite) :
      ‖g t A‖ₑ ≤ C * (A.encard : ℝ≥0∞) := by
    obtain ⟨B,rfl⟩ := hA.exists_finset_coe
    simpa only [g, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast,
      ofReal_norm] using ENNReal.ofReal_le_ofReal (hf t ht B)
  have hfix := rooted_opening_derivative hL hb (measurable_lift_set (f b)) ENNReal.coe_ne_top (hnorm b hbI)
  have hmov := moving_root_increment hbc hc g (finLift (df b))
    (fun t => (measurable_lift_set (f t)).stronglyMeasurable) (measurable_lift_set _).stronglyMeasurable
  have hdg (A : Set Site) (hA : A.Finite) : HasDerivWithinAt (fun t => g t A) (finLift (df b) A) (Ici 0) (b : ℝ) := by
    obtain ⟨B,rfl⟩ := hA.exists_finset_coe
    simpa only [g, finLift_coe] using (hd b hbI B).1
  have hs (t) (ht : t ∈ I) (A : Set Site) (hA : A.Finite) :
      ‖slope (fun t => g t A) (b : ℝ) t‖ₑ ≤ D * (A.encard : ℝ≥0∞)^k := by
    obtain ⟨B,rfl⟩ := hA.exists_finset_coe
    have H := (convex_Ico (0 : ℝ) (c : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => ((hd y hy B).1).mono Ico_subset_Ici_self) (fun y hy => (hd y hy B).2) hbI ht
    rw [show (fun v => g v (B : Set Site)) = fun v => f v B from funext fun v => finLift_coe _ _,
      slope_def_field]
    have hbnd : ‖(f t B - f b B) / (t-b)‖ ≤ (D : ℝ) * (B.card : ℝ)^k := by
      rw [norm_div]
      exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) H
    simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.ofReal_mul (NNReal.coe_nonneg D), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, ofReal_norm] using ENNReal.ofReal_le_ofReal hbnd
  apply (hfix.add (hmov hdg k D ENNReal.coe_ne_top hs)).congr_of_eventuallyEq_of_mem _ b.coe_nonneg
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (b : ℝ) < c from hbc))] with t ht htc
    have ht' : t.toNNReal < c := by change (t.toNNReal : ℝ) < c; rwa [Real.coe_toNNReal _ ht]
    have hi (y) (hy : y ∈ I) : Integrable (fun ω => g y (cluster ω 0)) (percolationMeasure L t.toNNReal) := by
      refine ⟨((measurable_lift_set (f y)).comp (Bridge.measurable_cluster 0)).aestronglyMeasurable, ?_⟩
      have h' := (ENNReal.coe_lt_coe.mpr ht').trans hc
      refine (lintegral_mono_ae ((ae_encard_cluster_ne_top h').mono fun ω hω =>
        hnorm y hy _ (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)))).trans_lt ?_
      rw [lintegral_const_mul _ measurable_encard_cluster]
      exact ENNReal.mul_lt_top (by finiteness) (susceptibility_lt_top h')
    dsimp only [Pi.add_apply]
    rw [integral_sub (hi t ⟨ht,htc⟩) (hi b hbI)]
    abel

private theorem lift_div_card (g : Finset Site → ℝ) (A : Set Site) :
    finLift (fun B => g B / B.card) A = finLift g A / (A.encard : ℝ≥0∞).toReal := by
  by_cases h : A.Finite
  · obtain ⟨B,rfl⟩ := h.exists_finset_coe
    simp [finLift_coe]
  · simp [finLift, h]

/-- The quadratic observable with any fixed projection coefficient has an explicit
derivative consisting of the bond opening integral and the derivative of the mark. -/
theorem quadratic_root_derivative {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (r dr : ℝ → Finset Site → ℂ)
    (C D : ℝ≥0) (hr : ∀ t ∈ Ico 0 (c : ℝ), ∀ A : Finset Site, ‖r t A‖ ≤ (C : ℝ) * A.card)
    (hd : ∀ t ∈ Ico 0 (c : ℝ), ∀ A : Finset Site,
      HasDerivWithinAt (fun y => r y A) (dr t A) (Ici 0) t ∧ ‖dr t A‖ ≤ (D : ℝ) * A.card) :
    let g := finLift (fun A : Finset Site => ‖r b A‖ ^ 2 / A.card)
    HasDerivWithinAt (fun t : ℝ => clusterAverageReal L t.toNNReal (finLift fun A => ‖r t A‖ ^ 2))
      ((openingIntegral L b g) +
        clusterAverageReal L b (finLift fun A => 2 * (conj (r b A) * dr b A).re)) (Ici 0) (b : ℝ) := by
  intro g
  let q := fun t (A : Finset Site) => ‖r t A‖ ^ 2 / A.card
  let dq := fun t (A : Finset Site) => 2 * (conj (r t A) * dr t A).re / A.card
  have hn (t : ℝ) (ht : t ∈ Ico 0 (c : ℝ)) (A : Finset Site) : ‖q t A‖ ≤ ((C^2 : ℝ≥0) : ℝ) * A.card := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ q t A by dsimp [q]; positivity)]
    apply div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity)
    calc
      _ ≤ ((C : ℝ) * A.card)^2 := pow_le_pow_left₀ (norm_nonneg _) (hr t ht A) 2
      _ = _ := by push_cast; ring
  have hdiff (t : ℝ) (ht : t ∈ Ico 0 (c : ℝ)) (A : Finset Site) : HasDerivWithinAt (fun y => q y A) (dq t A) (Ici 0) t := by
    simpa only [dq, q, Complex.inner, mul_comm (dr t A)] using ((hd t ht A).1.norm_sq.div_const (A.card : ℝ))
  have hdn (t : ℝ) (ht : t ∈ Ico 0 (c : ℝ)) (A : Finset Site) : ‖dq t A‖ ≤ ((2*C*D : ℝ≥0) : ℝ) * (A.card : ℝ)^1 := by
    dsimp only [dq]
    rw [norm_div, norm_mul, Real.norm_ofNat, Real.norm_natCast, pow_one]
    apply div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity)
    calc
      _ ≤ 2 * (‖r t A‖ * ‖dr t A‖) := by
        gcongr
        simpa only [norm_mul, RCLike.norm_conj, Real.norm_eq_abs] using Complex.abs_re_le_norm (conj (r t A) * dr t A)
      _ ≤ 2 * (((C : ℝ) * A.card) * ((D : ℝ) * A.card)) := by gcongr <;> first | exact hr t ht A | exact (hd t ht A).2
      _ = _ := by push_cast; ring
  have H := moving_root_derivative hL hbc hc q dq (C^2) (2*C*D) 1 hn (fun t ht A => ⟨hdiff t ht A,hdn t ht A⟩)
  dsimp only at H
  convert H using 1
  · funext t
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => (lift_div_card _ _).symm
  · congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => (lift_div_card _ _).symm

/-- Specialization to the attachment mark with the projection coefficient held
fixed. Both terms are root expectations with their source normalizations. -/
theorem frozen_fourier_energy_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (z : ℂ)
    (hs : ∀ q : ℝ≥0, (q : ℝ≥0∞) < criticalIntensity L → ∀ A,
      HasDerivWithinAt (fun t : ℝ => attachment L θ t.toNNReal A A) (attachmentSlope L θ q A) (Ici 0) (q : ℝ)) :
    let r := fun (q : ℝ≥0) (A : Finset Site) => attachment L θ q A A - z * ∑ x ∈ A, mFourier x θ
    let g := finLift (fun A : Finset Site => ‖r b A‖ ^ 2 / A.card)
    HasDerivWithinAt (fun t : ℝ => clusterAverageReal L t.toNNReal (finLift fun A => ‖r t.toNNReal A‖^2))
      ((openingIntegral L b g) +
        clusterAverageReal L b (finLift fun A => 2 * (conj (r b A) * attachmentSlope L θ b A).re))
        (Ici 0) (b : ℝ) := by
  intro r g
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  let χ := susceptibility L c
  have hχ : χ ≠ ⊤ := (susceptibility_lt_top hc).ne
  let K := χ + ‖z‖ₑ
  let D := 3 * χ^4
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hχ,eNorm_ne_top⟩
  have hD : D ≠ ⊤ := by dsimp only [D]; finiteness
  have hq (t : ℝ) (ht : t ∈ Ico 0 (c : ℝ)) : t.toNNReal ≤ c := by
    change (t.toNNReal : ℝ) ≤ c
    simpa only [Real.coe_toNNReal _ ht.1] using ht.2.le
  have hn (t : ℝ) (ht : t ∈ Ico 0 (c : ℝ)) (A : Finset Site) : ‖r t.toNNReal A‖ ≤ (K.toNNReal : ℝ) * A.card := by
    have h : ‖r t.toNNReal A‖ₑ ≤ K * A.card := by
      refine (enorm_sub_le _ _).trans ?_
      rw [eNorm_mul, show K = χ + ‖z‖ₑ from rfl, add_mul]
      exact add_le_add ((attachment_bound hL _ θ A A).trans ((mul_comm _ _).le.trans
        (mul_le_mul_left (susceptibility_mono L (hq t ht)) _))) (mul_le_mul_right (sum_mark_bound θ A) _)
    change _ ≤ K.toReal * A.card
    simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hK (by simp)) h
  have hd (t : ℝ) (ht : t ∈ Ico 0 (c : ℝ)) (A : Finset Site) :
      HasDerivWithinAt (fun y : ℝ => r y.toNNReal A) (attachmentSlope L θ t.toNNReal A) (Ici 0) t ∧
      ‖attachmentSlope L θ t.toNNReal A‖ ≤ (D.toNNReal : ℝ) * A.card := by
    have h := (hs t.toNNReal ((ENNReal.coe_le_coe.mpr (hq t ht)).trans_lt hc) A).sub_const
      (z * ∑ x ∈ A, mFourier x θ)
    rw [Real.coe_toNNReal _ ht.1] at h
    refine ⟨h, ?_⟩
    change _ ≤ D.toReal * A.card
    simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hD (by simp : (A.card : ℝ≥0∞) ≠ ⊤))
        (attachmentSlope_bound hL (hq t ht) hc θ A)
  simpa only [Real.toNNReal_coe] using quadratic_root_derivative hL (ENNReal.coe_lt_coe.mp hbc) hc
    (fun t => r t.toNNReal) (fun t => attachmentSlope L θ t.toNNReal) K.toNNReal D.toNNReal hn hd

/-- Differentiating the minimum of a family of squared residual energies gives the
derivative at the fixed minimizing coefficient. Polarization recovers the coefficient. -/
theorem projection_derivative {S : Set ℝ} {b d : ℝ} (hb : b ∈ S)
    (E : ℂ → ℝ → ℝ) (V B : ℝ → ℝ) (α : ℝ → ℂ) (hB : B b ≠ 0)
    (hp : ∀ᶠ t in 𝓝[S] b, ∀ z, E z t = V t + B t * ‖z - α t‖^2)
    (hE : ∀ z, DifferentiableWithinAt ℝ (E z) S b)
    (hfixed : HasDerivWithinAt (E (α b)) d S b) : HasDerivWithinAt V d S b := by
  let R := fun t => (E (-1) t - E 1 t) / 4
  let I := fun t => (E (-Complex.I) t - E Complex.I t) / 4
  let Q := fun t => (E 1 t + E (-1) t - 2 * E 0 t) / 2
  have ha : ∀ᶠ t in 𝓝[S] b, Q t = B t ∧ R t = B t * (α t).re ∧ I t = B t * (α t).im := by
    filter_upwards [hp] with t h
    simp only [Q, R, I, h, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    refine ⟨?_,?_,?_⟩ <;> ring
  have hQ : DifferentiableWithinAt ℝ Q S b := by dsimp [Q]; fun_prop
  have hD : DifferentiableWithinAt ℝ B S b :=
    hQ.congr_of_eventuallyEq_of_mem (ha.mono fun _ h => h.1.symm) hb
  have hR : DifferentiableWithinAt ℝ R S b := by dsimp [R]; fun_prop
  have hI : DifferentiableWithinAt ℝ I S b := by dsimp [I]; fun_prop
  have hα : DifferentiableWithinAt ℝ α S b := by
    have hre := (hR.div hD hB).hasDerivWithinAt.ofReal_comp.differentiableWithinAt
    have him := (hI.div hD hB).hasDerivWithinAt.ofReal_comp.differentiableWithinAt
    apply (hre.add (him.mul_const Complex.I)).congr_of_eventuallyEq_of_mem _ hb
    filter_upwards [ha, hD.continuousWithinAt.eventually_ne hB] with t ht htB
    simp only [Pi.add_apply, Pi.div_apply, ht.2.1, ht.2.2, mul_div_cancel_left₀ _ htB, Complex.re_add_im]
  have hz : HasDerivWithinAt (fun t => ‖α b - α t‖^2) 0 S b := by
    simpa using (hα.hasDerivWithinAt.const_sub (α b)).norm_sq
  have hh : HasDerivWithinAt (fun t => E (α b) t - B t * ‖α b - α t‖^2) d S b := by
    simpa using! hfixed.fun_sub (hD.hasDerivWithinAt.fun_mul hz)
  apply hh.congr_of_eventuallyEq_of_mem _ hb
  filter_upwards [hp] with t ht
  simp [ht]

theorem projected_square_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n F : Ω → ℂ) (a : Ω → ℝ) (z : ℂ) (hn : Integrable (fun x => ‖n x‖^2 / a x) μ)
    (hF : Integrable (fun x => ‖F x‖^2 / a x) μ)
    (hi : Integrable (fun x => conj (n x) * F x / (a x : ℂ)) μ)
    (ho : (∫ x, conj (n x) * F x / (a x : ℂ) ∂μ) = 0) :
    (∫ x, ‖n x + z * F x‖^2 / a x ∂μ) =
      (∫ x, ‖n x‖^2 / a x ∂μ) + ‖z‖^2 * ∫ x, ‖F x‖^2 / a x ∂μ := by
  let h := fun x => conj (n x) * F x / (a x : ℂ)
  have he (x) : ‖n x + z * F x‖^2 / a x =
      ‖n x‖^2 / a x + ‖z‖^2 * (‖F x‖^2 / a x) + 2 * (z * h x).re := by
    rw [show z * h x = (z * (conj (n x) * F x)) / (a x : ℂ) by dsimp [h]; ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofReal_re]
    ring
  have hz : Integrable (fun x => z * h x) μ := hi.const_mul z
  have hre : Integrable (fun x => (z * h x).re) μ := hz.re
  simp_rw [he]
  rw [integral_add (hn.fun_add (hF.const_mul (‖z‖^2))) (hre.const_mul 2), integral_add hn (hF.const_mul _),
    integral_const_mul, integral_const_mul]
  have hrr := integral_re hz
  change (∫ x, (z * h x).re ∂μ) = (∫ x, z * h x ∂μ).re at hrr
  rw [hrr, integral_const_mul, show (∫ x, h x ∂μ) = 0 from ho]
  simp

/-- Projected Fourier variance differentiated under the full lattice law. -/
theorem residual_opening_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hs : ∀ q : ℝ≥0, (q : ℝ≥0∞) < criticalIntensity L → ∀ A,
      HasDerivWithinAt (fun t : ℝ => attachment L θ t.toNNReal A A) (attachmentSlope L θ q A) (Ici 0) (q : ℝ)) :
    let F := fun A : Finset Site => ∑ x ∈ A, mFourier x θ
    let s := fun q A => attachment L θ q A A
    let D := fun q => clusterAverageReal L q (finLift fun A => ‖F A‖^2)
    let α := fun q => rootBracketComplex L q (fun _ A => conj (finLift F A) * finLift (s q) A) / (D q : ℂ)
    let r := fun z q A => s q A - z * F A
    let E := fun z q => clusterAverageReal L q (finLift fun A => ‖r z q A‖^2)
    HasDerivWithinAt (fun t : ℝ => E (α t.toNNReal) t.toNNReal)
      (openingIntegral L b (finLift fun A => ‖r (α b) b A‖^2 / A.card) +
        clusterAverageReal L b (finLift fun A => 2 * (conj (r (α b) b A) * attachmentSlope L θ b A).re))
      (Ici 0) (b : ℝ) := by
  intro F s D α r E
  have hf := frozen_fourier_energy_derivative hL hb θ
  apply projection_derivative b.coe_nonneg (fun z (t : ℝ) => E z t.toNNReal) _
    (fun t => D t.toNNReal) (fun t => α t.toNNReal) (by simpa using mark_denominator_ne hL hb θ) _
    (fun z => (hf z hs).differentiableWithinAt) (by simpa only [Real.toNNReal_coe] using hf (α b) hs)
  obtain ⟨c,hbc,hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (show (b : ℝ) < c from ENNReal.coe_lt_coe.mp hbc))] with t ht htc z
  let q := t.toNNReal
  have hq : (q : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_lt_coe.mpr
    (show q < c by change (t.toNNReal : ℝ) < c; rwa [Real.coe_toNNReal _ ht])).trans hc
  obtain ⟨_,hn,hF,_,hi,_,ho,_⟩ := residual_estimates hL hq θ
  change Integrable (fun ω => finLift (fun A => ‖r (α q) q A‖^2) (cluster ω 0) / _) _ at hn
  simp_rw [lift_square] at hn hF
  have H := projected_square_integral (fun ω => finLift (r (α q) q) (cluster ω 0))
    (fun ω => finLift F (cluster ω 0)) _ (α q - z) hn hF hi ho
  have he A : finLift (r (α q) q) A + (α q - z) * finLift F A = finLift (r z q) A := by
    simp only [r, lift_affine]; ring
  simp_rw [he] at H
  simpa only [E, D, clusterAverageReal, lift_square, norm_sub_rev (α q) z, mul_comm (‖z - α q‖^2)] using H

end Z6.Auxiliary875
