module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
import Z6.Common.SeededScoreAux
import Z6.Proofs.MarkedTransformMergerEquationAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Terminal-intensity derivative for a wired seed -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary924

open Auxiliary2965 (Site Config size rate measurable_size measurable_mem)
open Auxiliary818 (window window_measurable window_le boxSites)
open Auxiliary852.MarkedTransform (gain sum_bound)

private theorem size_mono {K H : Set Site} (h : K ⊆ H) : size K ≤ size H :=
  ENat.toENNReal_le.2 (Set.encard_le_encard h)

private theorem size_union (K H : Set Site) : size (K ∪ H) ≤ size K + size H := by
  rw [← ENat.toENNReal_add]
  exact ENat.toENNReal_le.2 (Set.encard_union_le K H)

private theorem ae_short (L : ℕ) (c : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L c, ∀ a b : Site, ∀ h : a ≠ b,
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b - a ∈ boxSites L := by
  apply ae_all_iff.2
  intro a
  apply ae_all_iff.2
  intro b
  by_cases hin : b - a ∈ boxSites L
  · exact Filter.Eventually.of_forall fun _ _ _ => hin
  by_cases hab : a = b
  · exact Filter.Eventually.of_forall fun _ h => (h hab).elim
  let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
  have hm : (percolationMeasure L c).map (fun ω => ω e) = Measure.dirac false := by
    unfold percolationMeasure
    rw [Measure.infinitePi_map_eval]
    convert ProbabilityTheory.bernoulliMeasure_zero true false using 2
    apply Subtype.ext
    simp [e, Bridge.interaction_eq_zero_of_notMem L _ hin]
  have hf : ∀ᵐ ω ∂percolationMeasure L c, ω e = false := by
    apply (ae_map_iff (f := fun ω : Bond → Bool => ω e) (μ := percolationMeasure L c)
      (measurable_pi_apply e).aemeasurable (p := fun b : Bool => b = false) (Set.toFinite _).measurableSet).mp
    rw [hm]
    simp
  filter_upwards [hf] with ω hω
  intro _ ho
  exact (Bool.false_ne_true (hω.symm.trans ho)).elim

private def neighbourhood (L : ℕ) (A : Finset Site) : Finset Site :=
  A ∪ A.biUnion (fun a => (boxSites L).image (a + ·))

private def cover (L : ℕ) (A : Finset Site) (ω : Config) : Set Site :=
  ⋃ z ∈ neighbourhood L A, cluster ω z

private theorem cover_measurable (L : ℕ) (A : Finset Site) : Measurable (cover L A) := by
  apply Measurable.of_mem
  intro y
  have he : {ω | y ∈ cover L A ω} =
      ⋃ z : Site, {ω | z ∈ neighbourhood L A} ∩ {ω | y ∈ cluster ω z} := by
    ext ω
    simp only [cover, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  apply (measurableSet_setOfPred.mp _)
  rw [he]
  exact MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter (measurable_mem z y)

private theorem cluster_seed_subset (L : ℕ) (A : Finset Site) (q : Sample) (x : Site)
    (hq : ∀ a b : Site, ∀ h : a ≠ b,
      q.2 ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b - a ∈ boxSites L) :
    cluster (seed A q) x ⊆ cover L A q.1 ∪ cluster q.1 x := by
  intro y hy
  change Relation.ReflTransGen _ x y at hy
  induction hy with
  | refl => exact Or.inr (mem_cluster_self _ _)
  | @tail b c _ hbc ih =>
    obtain ⟨hne, he⟩ := hbc
    by_cases hc : c ∈ A
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨c, Finset.mem_union_left _ hc, mem_cluster_self _ _⟩)
    by_cases hb : b ∈ A
    · have ht : ∃ z ∈ A, z ∈ (s(b,c) : Sym2 Site) := ⟨b, hb, Sym2.mem_mk_left ..⟩
      have hn : ¬ ∀ z ∈ (s(b,c) : Sym2 Site), z ∈ A :=
        fun h => hc (h c (Sym2.mem_mk_right ..))
      simp only [seed, seedConfig, ite_eq_left ht, ite_eq_right hn] at he
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨c, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b, hb, Finset.mem_image.mpr ⟨c - b, hq b c hne he, by simp⟩⟩), mem_cluster_self _ _⟩)
    · have ht : ¬ ∃ z ∈ A, z ∈ (s(b,c) : Sym2 Site) := by
        rintro ⟨z, hz, hm⟩
        rcases Sym2.mem_iff.mp hm with rfl | rfl
        · exact hb hz
        · exact hc hz
      simp only [seed, seedConfig, ite_eq_right ht] at he
      rcases ih with hcov | hx
      · obtain ⟨z, hz, hzb⟩ := Set.mem_iUnion₂.mp hcov
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨z, hz, Relation.ReflTransGen.tail hzb ⟨hne, he⟩⟩)
      · exact Or.inr (Relation.ReflTransGen.tail hx ⟨hne, he⟩)

private theorem cluster_seed_root_subset (L : ℕ) (A : Finset Site) (q : Sample)
    {x : Site} (hx : x ∈ A)
    (hq : ∀ a b : Site, ∀ h : a ≠ b,
      q.2 ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b - a ∈ boxSites L) :
    cluster (seed A q) x ⊆ cover L A q.1 :=
  (cluster_seed_subset L A q x hq).trans (union_subset Subset.rfl
    (subset_iUnion₂ (s := fun z (_ : z ∈ neighbourhood L A) => cluster q.1 z)
      x (Finset.mem_union_left _ hx)))

private theorem ae_seed_finite {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (βs : ℝ≥0) (A : Finset Site) :
    ∀ᵐ q ∂law L βs c, ∀ z, (cluster (seed A q) z).Finite := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := percolationMeasure L (c - βs))).ae
    (Auxiliary2965.ae_finite_clusters hc),
    (Measure.quasiMeasurePreserving_snd (μ := percolationMeasure L c)).ae (ae_short L (c - βs))]
    with q hfin hshort
  have hcov : (cover L A q.1).Finite := (neighbourhood L A).finite_toSet.biUnion
    (fun z _ => hfin z)
  exact fun z => (hcov.union (hfin z)).subset (cluster_seed_subset L A q z hshort)

private theorem cover_power_lt_top {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (k : ℕ) :
    (∫⁻ ω, size (cover L A ω) ^ k ∂percolationMeasure L c) < ⊤ := by
  cases k with
  | zero => simp
  | succ k =>
    let N := neighbourhood L A
    let m := fun (ω : Config) (z : Site) => size (cluster ω z)
    refine (lintegral_mono (g := fun ω => (N.card : ℝ≥0∞) ^ k *
      ∑ z ∈ N, m ω z ^ (k + 1)) ?_).trans_lt ?_
    · intro ω
      have hs := ENat.toENNReal_mono (N.set_encard_biUnion_le (cluster ω))
      change _ ≤ ENat.toENNRealRingHom _ at hs
      rw [map_sum] at hs
      change size (cover L A ω) ≤ ∑ z ∈ N, m ω z at hs
      refine (pow_le_pow_left' hs (k + 1)).trans ?_
      have hb := ENNReal.rpow_sum_le_const_mul_sum_rpow N (m ω)
        (p := ((k : ℝ) + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ (k : ℝ) + 1)
      rw [add_sub_cancel_right] at hb
      simpa only [← Nat.cast_succ, ENNReal.rpow_natCast] using hb
    · rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
        lintegral_finsetSum _ (fun z _ => (measurable_size z).pow_const _)]
      apply ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_ne_top _).lt_top)
      apply ENNReal.sum_lt_top.mpr
      intro z _
      rw [Auxiliary818.lintegral_size_pow]
      exact volumeMoment_lt_top hc _

open Classical in
private noncomputable def env (L p : ℕ) (x : Site) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  if a ∈ cluster ω x then rate L a b * (size (cluster ω x) + size (cluster ω b)) ^ p else 0

private theorem measurable_env (L p : ℕ) (x a b : Site) : Measurable fun ω => env L p x ω a b := by
  classical
  exact (measurable_const.mul (((measurable_size x).add (measurable_size b)).pow_const p)).ite
    (measurable_mem x a) measurable_const

private theorem env_mono (L p : ℕ) (x a b : Site) : Monotone fun ω => env L p x ω a b := by
  classical
  intro ω η h
  dsimp only [env]
  split_ifs with ha hb
  · gcongr <;> exact size_mono (cluster_mono h _)
  · exact (hb (cluster_mono h x ha)).elim
  · exact bot_le
  · exact le_rfl

private theorem lintegral_env_root {L : ℕ} (hL : 1 ≤ L) (p : ℕ) {c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    (∫⁻ ω, ∑' a : Site, ∑' b : Site, env L p x ω a b ∂percolationMeasure L c) < ⊤ := by
  rw [← (measurePreserving_shiftConfig L c x).lintegral_comp
    (Measurable.tsum fun a => Measurable.tsum fun b => measurable_env L p x a b)]
  refine (lintegral_congr (g := fun ω => ∑' a, ∑' b, Auxiliary818.env L p ω a b) ?_).trans_lt
    (Auxiliary818.lintegral_env_lt_top hL p hc)
  intro ω
  change (∑' a, ∑' b, env L p x (shiftConfig x ω) a b) = _
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun b => ?_
  have hm : a + x ∈ cluster (shiftConfig x ω) x ↔ a ∈ cluster ω 0 := by
    simpa only [zero_add] using add_mem_cluster_shiftConfig_iff x ω 0 a
  have hs : size (cluster (shiftConfig x ω) x) = size (cluster ω 0) := by
    simpa only [zero_add] using Auxiliary2965.size_shift ω 0 x
  change env L p x (shiftConfig x ω) (a + x) (b + x) = _
  by_cases ha : a ∈ cluster ω 0
  · simp [env, Auxiliary818.env, hm.mpr ha, ha, hs, Auxiliary2965.size_shift, rate, add_sub_add_right_eq_sub]
  · have hnot : a + x ∉ cluster (shiftConfig x ω) x := fun h => ha (hm.mp h)
    simp [env, Auxiliary818.env, hnot, ha]

open Classical in
private noncomputable def coverRow (L p : ℕ) (K : Set Site) (a b : Site) : ℝ≥0∞ :=
  if a ∈ K then rate L a b * size K ^ p else 0

private theorem sum_coverRow {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (K : Set Site) :
    (∑' a : Site, ∑' b : Site, coverRow L p K a b) = size K ^ (p + 1) := by
  classical
  have hs (a : Site) : (∑' b, coverRow L p K a b) = K.indicator (fun _ => size K ^ p) a := by
    by_cases ha : a ∈ K
    · simp [coverRow, ha, ENNReal.tsum_mul_right, Auxiliary2965.rate_row L a hL]
    · simp [coverRow, ha]
  simp_rw [hs]
  rw [← tsum_subtype, ENNReal.tsum_const, mul_comm, pow_succ]
  rfl

private theorem env_seed_bound (L p : ℕ) (A : Finset Site) (q : Sample)
    {x : Site} (hx : x ∈ A) (a b : Site)
    (hq : ∀ a b : Site, ∀ h : a ≠ b,
      q.2 ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b - a ∈ boxSites L) :
    env L p x (seed A q) a b ≤ 2 ^ p * 2 ^ p *
      (coverRow L p (cover L A q.1) a b + ∑ z ∈ neighbourhood L A, env L p z q.1 a b) := by
  classical
  let K := cover L A q.1
  unfold env
  split_ifs with ha
  · have hK : a ∈ K := cluster_seed_root_subset L A q hx hq ha
    obtain ⟨z, hz, haz⟩ := Set.mem_iUnion₂.mp hK
    have hsx := size_mono (cluster_seed_root_subset L A q hx hq)
    have hsb := (size_mono (cluster_seed_subset L A q b hq)).trans (size_union K (cluster q.1 b))
    have hsum : size (cluster (seed A q) x) + size (cluster (seed A q) b) ≤
        2 * (size K + size (cluster q.1 b)) := by
      calc
        _ ≤ size K + (size K + size (cluster q.1 b)) := add_le_add hsx hsb
        _ = (size K + size (cluster q.1 b)) + size K := by ac_rfl
        _ ≤ _ := by rw [two_mul]; gcongr; exact le_self_add
    have hzbound : rate L a b * size (cluster q.1 b) ^ p ≤
        ∑ v ∈ neighbourhood L A, env L p v q.1 a b := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hz)
      simp only [env, haz, ite_true]
      exact mul_le_mul_right (pow_le_pow_left' (le_add_left (le_rfl : size (cluster q.1 b) ≤ _)) _) _
    calc
      _ ≤ rate L a b * (2 * (size K + size (cluster q.1 b))) ^ p :=
        mul_le_mul_right (pow_le_pow_left' hsum _) _
      _ ≤ rate L a b * (2 ^ p * (2 ^ p * (size K ^ p + size (cluster q.1 b) ^ p))) := by
        rw [mul_pow]
        gcongr
        exact Auxiliary818.pow_add_le _ _ _
      _ = 2 ^ p * 2 ^ p * (coverRow L p K a b + rate L a b * size (cluster q.1 b) ^ p) := by
        simp only [coverRow, hK, ite_true, mul_add]
        ac_rfl
      _ ≤ _ := mul_le_mul_right (add_le_add_right hzbound _) _
  · exact bot_le

private theorem lintegral_env_seed {L : ℕ} (hL : 1 ≤ L) (p : ℕ) {c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (βs : ℝ≥0) (A : Finset Site)
    {x : Site} (hx : x ∈ A) :
    (∫⁻ q, ∑' a : Site, ∑' b : Site, env L p x (seed A q) a b ∂law L βs c) < ⊤ := by
  classical
  let N := neighbourhood L A
  let M (ω : Config) (z : Site) := ∑' a : Site, ∑' b : Site, env L p z ω a b
  have hm (z : Site) : Measurable (fun ω => M ω z) :=
    Measurable.tsum fun a => Measurable.tsum fun b => measurable_env L p z a b
  let H (ω : Config) := size (cover L A ω) ^ (p + 1) + ∑ z ∈ N, M ω z
  have hmH : Measurable H := ((Bridge.measurable_coe_encard.comp (cover_measurable L A)).pow_const _).add
    (Finset.measurable_sum _ fun z _ => hm z)
  have hH : (∫⁻ ω, H ω ∂percolationMeasure L c) < ⊤ := by
    have hmC : Measurable (fun ω : Config => size (cover L A ω) ^ (p + 1)) :=
      (Bridge.measurable_coe_encard.comp (cover_measurable L A)).pow_const _
    change (∫⁻ ω, size (cover L A ω) ^ (p + 1) + ∑ z ∈ N, M ω z ∂percolationMeasure L c) < ⊤
    rw [lintegral_add_left hmC, lintegral_finsetSum _ (fun z _ => hm z)]
    exact ENNReal.add_lt_top.mpr ⟨cover_power_lt_top hc A _,
      ENNReal.sum_lt_top.mpr fun z _ => lintegral_env_root hL p hc z⟩
  refine (lintegral_mono_ae (g := fun q : Sample => (2 ^ p * 2 ^ p) * H q.1) ?_).trans_lt ?_
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := percolationMeasure L c)).ae
      (ae_short L (c - βs))] with q hq
    calc
      _ ≤ ∑' a : Site, ∑' b : Site, (2 ^ p * 2 ^ p) *
          (coverRow L p (cover L A q.1) a b + ∑ z ∈ N, env L p z q.1 a b) :=
        tsum_le_tsum fun a => tsum_le_tsum fun b => env_seed_bound L p A q hx a b hq
      _ = _ := by
        simp only [H, M, ENNReal.tsum_mul_left, tsum_add, sum_coverRow hL]
        simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  · have hmF : Measurable (fun q : Sample => H q.1) := hmH.comp measurable_fst
    rw [lintegral_const_mul _ hmF,
      (measurePreserving_fst (μ := percolationMeasure L c)
        (ν := percolationMeasure L (c - βs))).lintegral_comp hmH]
    exact ENNReal.mul_lt_top (by finiteness) hH

private theorem measurable_row (L : ℕ) (F : Set Site → ℝ) (x a b : Site) :
    Measurable fun ω => row L F x ω a b := by
  classical
  exact (measurable_const.mul (Auxiliary45.measurable_pair_of_zero_infinite (gain F)
    (fun A B h => by simp [gain, h]) (fun A B h => by simp [gain, h]) x b)).ite
      ((measurable_mem x a).inter (measurable_mem x b).compl) measurable_const

private theorem measurable_finiteRow (L : ℕ) (S : Finset Site) (F : Set Site → ℝ) (x a b : Site) :
    Measurable fun ω => finiteRow L S F x ω a b := by
  classical
  by_cases h : a ∈ S ∧ b ∈ S
  · simpa only [finiteRow, ite_eq_left h, Function.comp_def] using
      (measurable_row L F x a b).comp (window_measurable S)
  · simpa only [finiteRow, ite_eq_right h] using
      (measurable_const : Measurable fun _ : Config => (0 : ℝ))

private theorem row_bound (L p : ℕ) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (x : Site) (ω : Config) (a b : Site) :
    ‖row L F x ω a b‖ₑ ≤ 2 * env L p x ω a b := by
  classical
  unfold row env
  split_ifs with h h'
  · let A := cluster ω x
    let B := cluster ω b
    have hnorm : ‖gain F A B‖ₑ ≤ 2 * (size A + size B) ^ p := by
      by_cases hfin : A.Finite ∧ B.Finite
      · rw [gain, ite_eq_left hfin]
        have hle : size (A ∪ B) ≤ size A + size B := by
          rw [← ENat.toENNReal_add]
          exact ENat.toENNReal_le.2 (Set.encard_union_le A B)
        have hterm (C : Set Site) : ‖F C‖ₑ ≤ size C ^ p := by
          rw [← ofReal_norm]
          refine (ENNReal.ofReal_le_ofReal (hF C)).trans ?_
          rw [← ENNReal.toReal_pow]
          exact ENNReal.ofReal_toReal_le
        calc
          _ ≤ ‖F (A ∪ B)‖ₑ + ‖F A‖ₑ := eNorm_sub_le
          _ ≤ (size A + size B) ^ p + (size A + size B) ^ p :=
            add_le_add ((hterm _).trans (pow_le_pow_left' hle _))
              ((hterm _).trans (pow_le_pow_left' (le_add_right le_rfl) _))
          _ = _ := (two_mul _).symm
      · simp [gain, hfin]
    rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg (Bridge.interaction_nonneg L _),
      ENNReal.ofReal_mul (Bridge.interaction_nonneg L _), ofReal_norm]
    simpa only [rate, mul_left_comm] using mul_le_mul_right hnorm (rate L a b)
  · exact (h' h.1).elim
  · simp
  · simp

private theorem finiteRow_bound (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (x : Site) (ω : Config) (a b : Site) :
    ‖finiteRow L S F x ω a b‖ₑ ≤ 2 * env L p x ω a b := by
  classical
  unfold finiteRow
  split_ifs
  · exact (row_bound L p hF x _ a b).trans (mul_le_mul_right (env_mono L p x a b (window_le S ω)) 2)
  · simp

private theorem sum_sub_of_bound {X Y : Site → Site → ℝ} {E : Site → Site → ℝ≥0∞}
    (hX : ∀ a b, ‖X a b‖ₑ ≤ E a b) (hY : ∀ a b, ‖Y a b‖ₑ ≤ E a b)
    (hE : (∑' a, ∑' b, E a b) < ⊤) :
    (∑' a, ∑' b, X a b) - (∑' a, ∑' b, Y a b) = ∑' a, ∑' b, (X a b - Y a b) := by
  have hinner (a : Site) : (∑' b, E a b) < ⊤ := (le_tsum _ a).trans_lt hE
  have hs (Z : Site → Site → ℝ) (hZ : ∀ a b, ‖Z a b‖ₑ ≤ E a b) :
      (Summable fun a => ∑' b, Z a b) ∧ ∀ a, Summable (Z a) :=
    ⟨Summable.of_eNorm ((tsum_le_tsum fun a => eNorm_tsum_le_tsum_eNorm.trans
      (tsum_le_tsum (hZ a))).trans_lt hE).ne,
      fun a => Summable.of_eNorm ((tsum_le_tsum (hZ a)).trans_lt (hinner a)).ne⟩
  obtain ⟨hx, hxi⟩ := hs X hX
  obtain ⟨hy, hyi⟩ := hs Y hY
  rw [← hx.tsum_sub hy]
  exact tsum_congr fun a => (hxi a).tsum_sub (hyi a) |>.symm

open Classical in
private noncomputable def tailRow (L k : ℕ) (S : Finset Site) (x : Site) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  if cluster ω x ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site) then 0 else env L k x ω a b
private theorem measurable_inside (S : Finset Site) (x : Site) :
    MeasurableSet {ω : Config | cluster ω x ⊆ (S : Set Site)} := by
  classical
  apply measurableSet_setOfPred.2
  apply Measurable.forall
  intro y
  by_cases hy : y ∈ S
  · simpa only [Set.subset_def, Finset.mem_coe, hy, implies_true] using
      (measurable_const : Measurable fun _ : Config => True)
  · have hm : Measurable (fun ω : Config => y ∈ cluster ω x) :=
      (measurable_mem x y).mem
    simpa only [Finset.mem_coe, hy, imp_false] using hm.not
private theorem measurable_tailRow (L k : ℕ) (S : Finset Site) (x a b : Site) :
    Measurable fun ω => tailRow L k S x ω a b := by
  classical
  exact measurable_const.ite ((measurable_inside S x).inter (measurable_inside S b))
    (measurable_env L k x a b)
private theorem tailRow_le (L k : ℕ) (S : Finset Site) (x : Site) (ω : Config) (a b : Site) :
    tailRow L k S x ω a b ≤ env L k x ω a b := by
  classical
  unfold tailRow
  split_ifs <;> simp
private theorem tailRow_mono (L k : ℕ) (S : Finset Site) (x a b : Site) :
    Monotone fun ω => tailRow L k S x ω a b := by
  classical
  intro ω η h
  change tailRow L k S x ω a b ≤ tailRow L k S x η a b
  by_cases hη : cluster η x ⊆ (S : Set Site) ∧ cluster η b ⊆ (S : Set Site)
  · have hω : cluster ω x ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site) :=
      ⟨(cluster_mono h x).trans hη.1, (cluster_mono h b).trans hη.2⟩
    simp [tailRow, hω, hη]
  · rw [show tailRow L k S x η a b = env L k x η a b by simp [tailRow, hη]]
    exact (tailRow_le L k S x ω a b).trans (env_mono L k x a b h)

private theorem eventually_zero_tail (L k : ℕ) (x : Site) (ω : Config)
    (hω : ∀ x : Site, (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Site, tailRow L k (boxSites n) x ω a b = 0 := by
  classical
  obtain ⟨R, hR⟩ := (Auxiliary818.eventually_subset_boxSites (hω x)).exists
  have hnear : ∀ᶠ n : ℕ in atTop, ∀ b ∈ boxSites (R + L), cluster ω b ⊆ (boxSites n : Set Site) :=
    (boxSites (R + L)).eventually_all.2 fun b _ => Auxiliary818.eventually_subset_boxSites (hω b)
  filter_upwards [Auxiliary818.eventually_subset_boxSites (hω x), hnear] with n hn hne
  intro a b
  by_cases ha : a ∈ cluster ω x
  · by_cases hb : b ∈ boxSites (R + L)
    · simp [tailRow, hn, hne b hb]
    · have hz : rate L a b = 0 := by
        have hfar : ¬ ∀ i, |(b - a) i| ≤ (L : ℤ) := by
          intro h
          apply hb
          rw [Auxiliary818.mem_boxSites]
          intro i
          have hc := (Auxiliary818.mem_boxSites R a).1 (hR ha) i
          have hd := h i
          simp only [Pi.sub_apply] at hd
          rw [abs_le] at hc hd ⊢
          push_cast
          constructor <;> linarith
        rw [rate, interaction, ite_eq_right_iff.2 (fun h => (hfar h.2).elim), ENNReal.ofReal_zero]
      simp [tailRow, env, hz]
  · simp [tailRow, env, ha]

private theorem row_error (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (x : Site) (ω : Config) (a b : Site) :
    ‖finiteRow L S F x ω a b - row L F x ω a b‖ₑ ≤ 4 * tailRow L p S x ω a b := by
  classical
  by_cases h : cluster ω x ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site)
  · have hb : b ∈ S := h.2 (mem_cluster_self ω b)
    have h0 := Auxiliary818.cluster_window_eq S ω x h.1
    have hB := Auxiliary818.cluster_window_eq S ω b h.2
    by_cases ha : a ∈ cluster ω x
    · have ha' : a ∈ S := h.1 ha
      simp [finiteRow, row, ha, ha', hb, h0, hB]
    · simp [finiteRow, row, ha, h0]
  · rw [tailRow, ite_eq_right h]
    calc
      _ ≤ ‖finiteRow L S F x ω a b‖ₑ + ‖row L F x ω a b‖ₑ := eNorm_sub_le
      _ ≤ 2 * env L p x ω a b + 2 * env L p x ω a b :=
        add_le_add (finiteRow_bound L p S hF x ω a b) (row_bound L p hF x ω a b)
      _ = _ := by rw [← add_mul]; norm_num

private theorem monotone_seed_integral (L : ℕ) (A : Finset Site) (βs : ℝ≥0)
    {c b : ℝ≥0} (hcb : c ≤ b) {G : Config → ℝ≥0∞} (hm : Measurable G) (hg : Monotone G) :
    (∫⁻ q, G (seed A q) ∂law L βs c) ≤ ∫⁻ q, G (seed A q) ∂law L βs b := by
  classical
  have hmap (t : ℝ≥0) :
      (∫⁻ q, G (seed A q) ∂law L βs t) =
        ∫⁻ ω, G (Bridge.toBondConfig ω) ∂PercLib.Probability.prodBernoulli (profile L A βs t) := by
    rw [← lintegral_map hm (Auxiliary59.measurable_seedConfig A), seed_map,
      lintegral_map hm Bridge.measurable_toBondConfig]
  rw [hmap, hmap]
  refine PercLib.Probability.lintegral_prodBernoulli_mono _ _ ?_
    (hm.comp Bridge.measurable_toBondConfig) ?_
  · intro e
    by_cases hi : e ∈ Interior A
    · simp [profile, hi]
    by_cases he : e ∈ Exterior A
    · simpa only [profile, hi, he, ite_false, ite_true] using
        PercLib.Percolation.Bond.intensityProfile_mono (Bridge.boxKernel L) hcb e
    · simpa only [profile, hi, he, ite_false] using
        PercLib.Percolation.Bond.intensityProfile_mono (Bridge.boxKernel L)
          (tsub_le_tsub_right hcb βs) e
  · intro ω η h
    apply hg
    intro e
    exact Bool.le_iff_imp.2 fun he => (Bridge.toBondConfig_apply _ _).2
      (h ((Bridge.toBondConfig_apply _ _).1 he))

private noncomputable def majorant (L p : ℕ) (x : Site) (ω : Config) : ℝ≥0∞ :=
  ∑' a : Site, ∑' b : Site, 2 * env L p x ω a b

private theorem measurable_majorant (L p : ℕ) (x : Site) : Measurable (majorant L p x) :=
  Measurable.tsum fun a => Measurable.tsum fun b => measurable_const.mul (measurable_env L p x a b)

private theorem monotone_majorant (L p : ℕ) (x : Site) : Monotone (majorant L p x) :=
  fun _ _ h => tsum_le_tsum fun a => tsum_le_tsum fun b => mul_le_mul_right (env_mono L p x a b h) 2

private theorem majorant_integral_lt_top {L : ℕ} (hL : 1 ≤ L) (p : ℕ) {c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (βs : ℝ≥0) (A : Finset Site) {x : Site} (hx : x ∈ A) :
    (∫⁻ q, majorant L p x (seed A q) ∂law L βs c) < ⊤ := by
  simp only [majorant, ENNReal.tsum_mul_left]
  have hm : Measurable (fun q : Sample => ∑' a, ∑' b, env L p x (seed A q) a b) :=
    (Measurable.tsum fun a => Measurable.tsum fun b => measurable_env L p x a b).comp
      (Auxiliary59.measurable_seedConfig A)
  rw [lintegral_const_mul _ hm]
  exact ENNReal.mul_lt_top (by simp) (lintegral_env_seed hL p hc βs A hx)

private noncomputable def tailMass (L p : ℕ) (x : Site) (S : Finset Site) (ω : Config) : ℝ≥0∞ :=
  ∑' a : Site, ∑' b : Site, tailRow L p S x ω a b

private theorem measurable_tailMass (L p : ℕ) (x : Site) (S : Finset Site) :
    Measurable (tailMass L p x S) :=
  Measurable.tsum fun a => Measurable.tsum fun b => measurable_tailRow L p S x a b

private theorem tailMass_le (L p : ℕ) (x : Site) (S : Finset Site) (ω : Config) :
    tailMass L p x S ω ≤ majorant L p x ω :=
  tsum_le_tsum fun a => tsum_le_tsum fun b => (tailRow_le L p S x ω a b).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

private theorem tail_limit {L : ℕ} (hL : 1 ≤ L) (p : ℕ) {c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (βs : ℝ≥0) (A : Finset Site) {x : Site} (hx : x ∈ A) :
    Tendsto (fun n : ℕ => ∫⁻ q, tailMass L p x (boxSites n) (seed A q) ∂law L βs c) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := law L βs c)]
  apply tendsto_lintegral_filter_of_dominated_convergence (fun q => majorant L p x (seed A q))
  · exact Eventually.of_forall fun n => (measurable_tailMass L p x _).comp (Auxiliary59.measurable_seedConfig A)
  · exact Eventually.of_forall fun n => ae_of_all _ fun q => tailMass_le L p x _ _
  · exact (majorant_integral_lt_top hL p hc βs A hx).ne
  · filter_upwards [ae_seed_finite hc βs A] with q hq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_zero_tail L p x (seed A q) hq] with n hn
    simp [tailMass, hn]

private theorem flux_uniform {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (βs : ℝ≥0) (A : Finset Site) {x : Site} (hx : x ∈ A)
    {F : Set Site → ℝ} (hF : ∀ B, ‖F B‖ ≤ (size B).toReal ^ p) :
    TendstoUniformlyOn (fun n => finiteFlux L A (boxSites n) βs F x) (latticeFlux L A βs F x)
      atTop (Icc (βs : ℝ) (b : ℝ)) := by
  let D (n : ℕ) := ∫⁻ q, tailMass L p x (boxSites n) (seed A q) ∂law L βs b
  have hDb (n : ℕ) : D n < ⊤ :=
    (lintegral_mono (fun q => tailMass_le L p x (boxSites n) (seed A q))).trans_lt
      (majorant_integral_lt_top hL p hb βs A hx)
  have hD : Tendsto D atTop (𝓝 0) := tail_limit hL p hb βs A hx
  have hscaled : Tendsto (fun n => 4 * D n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)) hD (Or.inr (by simp))
  have hd := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hscaled
  simp only [ENNReal.toReal_zero, Function.comp_def] at hd
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn t ht
  let μ := law L βs t.toNNReal
  let U (q : Sample) := ∑' a : Site, ∑' c : Site, finiteRow L (boxSites n) F x (seed A q) a c
  let V (q : Sample) := ∑' a : Site, ∑' c : Site, row L F x (seed A q) a c
  have hμ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hE : (∫⁻ q, majorant L p x (seed A q) ∂μ) < ⊤ :=
    majorant_integral_lt_top hL p ((ENNReal.coe_le_coe.2 hμ).trans_lt hb) βs A hx
  have hU : Integrable U μ := ⟨((Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_finiteRow L _ F x a c).comp (Auxiliary59.measurable_seedConfig A)).aestronglyMeasurable,
    (lintegral_mono fun q => sum_bound (finiteRow_bound L p _ hF x (seed A q))).trans_lt hE⟩
  have hV : Integrable V μ := ⟨((Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_row L F x a c).comp (Auxiliary59.measurable_seedConfig A)).aestronglyMeasurable,
    (lintegral_mono fun q => sum_bound (row_bound L p hF x (seed A q))).trans_lt hE⟩
  have hmD : Measurable (fun q : Sample => tailMass L p x (boxSites n) (seed A q)) :=
    (measurable_tailMass L p x _).comp (Auxiliary59.measurable_seedConfig A)
  have hcompare : ‖∫ q, (U q - V q) ∂μ‖ₑ ≤ 4 * D n := by
    unfold D
    rw [← lintegral_const_mul _ hmD]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono_ae (g := fun q => 4 * tailMass L p x (boxSites n) (seed A q)) ?_).trans ?_)
    · filter_upwards [ae_lt_top ((measurable_majorant L p x).comp (Auxiliary59.measurable_seedConfig A)) hE.ne]
        with q hf
      dsimp only [U, V]
      rw [sum_sub_of_bound (finiteRow_bound L p _ hF x (seed A q)) (row_bound L p hF x (seed A q)) hf]
      simp_rw [tailMass, ← ENNReal.tsum_mul_left]
      exact sum_bound (row_error L p _ hF x (seed A q))
    · exact monotone_seed_integral L A βs hμ (measurable_const.mul (measurable_tailMass L p x _))
        (fun _ _ h => mul_le_mul_right (tsum_le_tsum fun a =>
          tsum_le_tsum fun b => tailRow_mono L p _ x a b h) 4)
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ q, U q ∂μ) - ∫ q, V q ∂μ‖ < ε
  rw [← integral_sub hU hV]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp : (4 : ℝ≥0∞) ≠ ⊤) (hDb n).ne) hcompare
  exact (show ‖∫ q, (U q - V q) ∂μ‖ ≤ _ by simpa using hr).trans_lt hn

private theorem score_limit {L : ℕ} (p : ℕ) (hp : 1 ≤ p) {t : ℝ}
    (ht : (t.toNNReal : ℝ≥0∞) < criticalIntensity L)
    (βs : ℝ≥0) (A : Finset Site) {x : Site} (hx : x ∈ A)
    {F : Set Site → ℝ} (hF : ∀ B, ‖F B‖ ≤ (size B).toReal ^ p) :
    Tendsto (fun n => finiteScore L A (boxSites n) βs F x t) atTop (𝓝 (latticeScore L A βs F x t)) := by
  classical
  have h0 (K : Set Site) (hK : ¬ K.Finite) : F K = 0 := by
    have hK' : size K = ⊤ := by simp [Set.Infinite.encard_eq hK]
    have h := hF K
    rw [hK', ENNReal.toReal_top, zero_pow (by omega : p ≠ 0)] at h
    exact norm_le_zero_iff.mp h
  have hme : Measurable (fun ω : Config => F (cluster ω x)) := by
    have h := Auxiliary45.measurable_pair_of_zero_infinite
      (fun K B => if B.Finite then F K else 0) (fun K B hK => by simp [h0 K hK])
      (fun K B hB => by simp [hB]) x x
    convert h using 1
    funext ω
    split_ifs with hf
    · rfl
    · exact h0 _ hf
  have hm : Measurable (fun ω : Config => size (cover L A ω) ^ p) :=
    (Bridge.measurable_coe_encard.comp (cover_measurable L A)).pow_const p
  let ν := law L βs t.toNNReal
  have hi : (∫⁻ q : Sample, size (cover L A q.1) ^ p ∂ν) < ⊤ :=
    ((measurePreserving_fst (μ := percolationMeasure L t.toNNReal)
      (ν := percolationMeasure L (t.toNNReal - βs))).lintegral_comp hm).trans_lt
      (cover_power_lt_top ht A _)
  simp only [finiteScore, latticeScore]
  refine tendsto_integral_filter_of_dominated_convergence (fun q : Sample => (size (cover L A q.1) ^ p).toReal)
    ?_ ?_ (integrable_toReal_of_lintegral_ne_top (hm.comp measurable_fst).aemeasurable hi.ne) ?_
  · exact Eventually.of_forall fun n =>
      ((hme.comp (window_measurable _)).comp (Auxiliary59.measurable_seedConfig A)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := percolationMeasure L (t.toNNReal - βs))).ae
      (Auxiliary2965.ae_finite_clusters ht),
      (Measure.quasiMeasurePreserving_snd (μ := percolationMeasure L t.toNNReal)).ae
        (ae_short L (t.toNNReal - βs))] with q hfin hshort
    have hcov : (cover L A q.1).Finite := (neighbourhood L A).finite_toSet.biUnion
      (fun z _ => hfin z)
    have htop : size (cover L A q.1) ≠ ⊤ := by
      change ENat.toENNReal (cover L A q.1).encard ≠ ⊤
      rw [hcov.encard_eq_coe_toFinset_card]
      exact ENNReal.natCast_ne_top _
    rw [ENNReal.toReal_pow]
    refine (hF _).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono htop ?_) _)
    exact size_mono ((cluster_mono (window_le _ _) x).trans (cluster_seed_root_subset L A q hx hshort))
  · filter_upwards [ae_seed_finite ht βs A] with q hq
    apply tendsto_const_nhds.congr'
    filter_upwards [Auxiliary818.eventually_subset_boxSites (hq x)] with n hn
    rw [Auxiliary818.cluster_window_eq _ _ _ hn]

private theorem latticeFlux_norm_le {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (βs : ℝ≥0) (A : Finset Site) {x : Site} (hx : x ∈ A)
    {F : Set Site → ℝ} (hF : ∀ B, ‖F B‖ ≤ (size B).toReal ^ p)
    {t : ℝ} (ht : t ≤ (b : ℝ)) :
    ‖latticeFlux L A βs F x t‖ ≤ (∫⁻ q, majorant L p x (seed A q) ∂law L βs b).toReal := by
  have hμ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht
  have hbound : ‖latticeFlux L A βs F x t‖ₑ ≤
      ∫⁻ q, majorant L p x (seed A q) ∂law L βs b :=
    (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono fun q => sum_bound (row_bound L p hF x (seed A q))).trans
        (monotone_seed_integral L A βs hμ (measurable_majorant L p x) (monotone_majorant L p x)))
  simpa using ENNReal.toReal_mono (majorant_integral_lt_top hL p hb βs A hx).ne hbound

private theorem flux_eq {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {t : ℝ}
    (ht : (t.toNNReal : ℝ≥0∞) < criticalIntensity L)
    (βs : ℝ≥0) (A : Finset Site) {x : Site} (hx : x ∈ A)
    {F : Set Site → ℝ} (hF : ∀ B, ‖F B‖ ≤ (size B).toReal ^ p) :
    (∫ q : Sample, ∑' B : {B : Set Site // B ∈ clusters (seed A q) ∧ B ≠ cluster (seed A q) x},
        (mergeRate L (cluster (seed A q) x) B).toReal *
          (F (cluster (seed A q) x ∪ B) - F (cluster (seed A q) x)) ∂law L βs t.toNNReal) =
      latticeFlux L A βs F x t := by
  unfold latticeFlux
  apply integral_congr_ae
  have hm : Measurable (fun q : Sample => majorant L p x (seed A q)) :=
    (measurable_majorant L p x).comp (Auxiliary59.measurable_seedConfig A)
  filter_upwards [ae_seed_finite ht βs A,
    ae_lt_top hm (majorant_integral_lt_top hL p ht βs A hx).ne] with q hq hE
  exact (flux_row_eq L F x (seed A q) hq (fun a => Summable.of_eNorm
    ((tsum_le_tsum (row_bound L p hF x (seed A q) a)).trans_lt ((le_tsum _ a).trans_lt hE)).ne)).2.symm

end Z6.Auxiliary924

namespace Z6.Common.SeededGenerator

open Z6.Auxiliary924
open Z6.Auxiliary2965 (size)
open Z6.Auxiliary818 (boxSites)

universe u

theorem seededScore_hasDerivWithinAt_of_inputs
    (h_merger_generator_deriv_offset : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
    (J o : Sym2 Λ → ℝ) (forced : Sym2 Λ → Prop) (_instP : DecidablePred forced)
    (f : Finset (Finset Λ) → ℝ) (β : ℝ),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if forced e.1 then (if ω e = true then 1 else 0) else
        if ω e = true then 1 - Real.exp (-((b - o e.1) * J e.1))
        else Real.exp (-((b - o e.1) * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    {L : ℕ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) (βs : ℝ≥0)
    {b : ℝ≥0} (hsb : βs ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let seedLaw := fun (c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - βs))
    let later := fun (q : (Bond → Bool) × (Bond → Bool)) => ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    ∃ C : ℝ, ∀ (F : Set Site → ℝ), (∀ B, ‖F B‖ ≤ ((B.encard : ℝ≥0∞)).toReal ^ p) →
      let score := fun t : ℝ => ∫ q, F (later q) ∂seedLaw t.toNNReal
      let flux := fun t : ℝ =>
        ∫ q, ∑' B : {B : Set Site // B ∈ clusters (seedConfig A q.1 q.2) ∧ B ≠ later q},
            (mergeRate L (later q) B).toReal * (F (later q ∪ B) - F (later q))
          ∂seedLaw t.toNNReal
      (∀ c : ℝ≥0, βs ≤ c → c ≤ b → HasDerivWithinAt score (flux c) (Set.Ici (βs : ℝ)) (c : ℝ)) ∧
      (∀ t ∈ Set.Icc (βs : ℝ) b, ‖flux t‖ ≤ C) ∧
      ContinuousOn flux (Set.Icc (βs : ℝ) b) ∧
      ∀ s t : ℝ, (βs : ℝ) ≤ s → s ≤ t → t ≤ b → (∫ u in s..t, flux u) = score t - score s := by
  intro Site seedLaw later
  obtain ⟨x, hx⟩ := hA
  obtain ⟨d, hbd, hd⟩ := exists_between hb
  lift d to ℝ≥0 using hd.ne_top
  have hbd' : b < d := ENNReal.coe_lt_coe.mp hbd
  have hbmem : (b : ℝ) ∈ Icc (βs : ℝ) (d : ℝ) :=
    ⟨by exact_mod_cast hsb, by exact_mod_cast hbd'.le⟩
  refine ⟨(∫⁻ q, majorant L p x (seed A q) ∂law L βs b).toReal, ?_⟩
  intro F hF score flux
  have hscore : score = latticeScore L A βs F x := by
    funext t
    unfold score latticeScore
    simp_rw [later, Auxiliary57.later_eq_cluster A _ _ hx]
    rfl
  have hflux (t : ℝ) (ht : t ≤ (d : ℝ)) : flux t = latticeFlux L A βs F x t := by
    have htd : t.toNNReal ≤ d := by simpa using Real.toNNReal_le_toNNReal ht
    have hlater : later = fun q => cluster (seed A q) x :=
      funext fun q => Auxiliary57.later_eq_cluster A q.1 q.2 hx
    unfold flux
    rw [hlater]
    exact flux_eq p hL ((ENNReal.coe_le_coe.mpr htd).trans_lt hd) βs A hx hF
  have hfinite : ∀ᶠ n : ℕ in atTop, ContinuousOn (finiteFlux L A (boxSites n) βs F x) (Ici (βs : ℝ)) ∧
      ∀ t ∈ Ici (βs : ℝ), HasDerivWithinAt (finiteScore L A (boxSites n) βs F x)
        (finiteFlux L A (boxSites n) βs F x t) (Ici (βs : ℝ)) t := by
    filter_upwards [Z6.Auxiliary818.eventually_subset_boxSites (Set.finite_singleton x)] with n hn
    exact (finite_derivative h_merger_generator_deriv_offset L A _ βs F (hn (mem_singleton x))).symm
  obtain ⟨hder, hcont, hint⟩ := calculus_of_flux_limit (latticeScore L A βs F x) (latticeFlux L A βs F x)
    (fun n => finiteScore L A (boxSites n) βs F x) (fun n => finiteFlux L A (boxSites n) βs F x)
    hfinite (flux_uniform p hL hd βs A hx hF) (fun t ht => by
      have htd : t.toNNReal ≤ d := by simpa using Real.toNNReal_le_toNNReal ht.2
      exact score_limit p hp ((ENNReal.coe_le_coe.mpr htd).trans_lt hd) βs A hx hF)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hsc hcb
    have hcd : (c : ℝ) < (d : ℝ) := by exact_mod_cast hcb.trans_lt hbd'
    rw [hscore, hflux c hcd.le]
    exact hder c ⟨by exact_mod_cast hsc, hcd⟩
  · intro t ht
    have htd : t ≤ (d : ℝ) := ht.2.trans hbmem.2
    rw [hflux t htd]
    exact latticeFlux_norm_le p hL hb βs A hx hF ht.2
  · have hsub : Icc (βs : ℝ) (b : ℝ) ⊆ Icc (βs : ℝ) (d : ℝ) :=
      Icc_subset_Icc_right hbmem.2
    exact (hcont.mono hsub).congr fun t ht => hflux t (hsub ht).2
  · intro s t hs hst ht
    have htd : t ≤ (d : ℝ) := ht.trans hbmem.2
    rw [hscore]
    calc
      _ = ∫ u in s..t, latticeFlux L A βs F x u := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hst] at hu
        exact hflux u (hu.2.trans htd)
      _ = _ := hint s t hs hst htd

end Z6.Common.SeededGenerator
