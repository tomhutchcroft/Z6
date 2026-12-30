module

public import Z6.Proofs.VolumeMarkedTwoPointRatioFlowAux
import Z6.Proofs.MomentGeneratorAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.RootedLaw

/-!
# Free-box transfer, lattice limit

Box-to-lattice transfer for root-cluster scores with one-sided derivative at `β = 0`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary832

open Auxiliary2965 (Site Config size rate restrictedRate finiteWeight measurable_size
  measurable_mem size_shift rate_row reroot_rows)

theorem measurable_row (L : ℕ) (F : Set Site → ℝ) (a b : Site) :
    Measurable fun ω => row L F ω a b := by
  classical
  exact (measurable_const.mul (Auxiliary45.measurable_pair_of_zero_infinite (gain F)
    (fun A B h => by simp [gain, h]) (fun A B h => by simp [gain, h]) 0 b)).ite
      ((measurable_mem 0 a).inter (measurable_mem 0 b).compl) measurable_const

theorem measurable_finiteRow (L : ℕ) (S : Finset Site) (F : Set Site → ℝ) (a b : Site) :
    Measurable fun ω => finiteRow L S F ω a b := by
  classical
  by_cases h : a ∈ S ∧ b ∈ S
  · simpa only [finiteRow, ite_eq_left h, Function.comp_def] using
      (measurable_row L F a b).comp (window_measurable S)
  · simpa only [finiteRow, ite_eq_right h] using
      (measurable_const : Measurable fun _ : Config => (0 : ℝ))

@[expose] noncomputable def envelope (L p : ℕ) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if a ∈ cluster ω 0 then rate L a b * (2 * (size (cluster ω 0) + size (cluster ω b)) ^ p)
  else 0

theorem measurable_envelope (L p : ℕ) (a b : Site) :
    Measurable fun ω => envelope L p ω a b := by
  classical
  exact (measurable_const.mul (measurable_const.mul
    (((measurable_size 0).add (measurable_size b)).pow_const p))).ite
    (measurable_mem 0 a) measurable_const

theorem monotone_envelope (L p : ℕ) (a b : Site) :
    Monotone fun ω => envelope L p ω a b := by
  classical
  intro ω η h
  dsimp only [envelope]
  by_cases ha : a ∈ cluster ω 0
  · rw [ite_eq_left ha, ite_eq_left (cluster_mono h 0 ha)]
    gcongr <;> exact ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono h _))
  · rw [ite_eq_right ha]
    exact bot_le

theorem row_bound (L p : ℕ) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖row L F ω a b‖ₑ ≤ envelope L p ω a b := by
  classical
  unfold row envelope
  split_ifs with h h'
  · let A := cluster ω 0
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
    exact mul_le_mul_right hnorm _
  · exact (h' h.1).elim
  · simp
  · simp

theorem finiteRow_bound (L p : ℕ) (S : Finset Site) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) (ω : Config) (a b : Site) :
    ‖finiteRow L S F ω a b‖ₑ ≤ envelope L p ω a b := by
  classical
  unfold finiteRow
  split_ifs
  · exact (row_bound L p hF _ a b).trans (monotone_envelope L p a b (window_le S ω))
  · simp

theorem lintegral_envelope_lt_top {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {β : ℝ≥0}
    (h3 : volumeMoment L β (p + 1) < ⊤) :
    (∫⁻ ω, ∑' a : Site, ∑' b : Site, envelope L p ω a b ∂percolationMeasure L β) < ⊤ := by
  classical
  let q (ω : Config) (a : Site) (A : Set Site) :=
    ∑' b : Site, rate L a b * (2 * (size A + size (cluster ω b)) ^ p)
  have hm (x a : Site) : Measurable fun ω => q ω a (cluster ω x) :=
    Measurable.tsum fun b => measurable_const.mul
      (measurable_const.mul (((measurable_size x).add (measurable_size b)).pow_const p))
  have hq (ω : Config) (a z : Site) (A : Set Site) :
      q (shiftConfig z ω) (a + z) ((· + z) '' A) = q ω a A := by
    unfold q
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun b => ?_
    change rate L (a + z) (b + z) *
      (2 * (size ((· + z) '' A) + size (cluster (shiftConfig z ω) (b + z))) ^ p) = _
    rw [size_shift, show size ((· + z) '' A) = size A by
      unfold size
      rw [(add_left_injective z).encard_image]]
    simp only [rate, add_sub_add_right_eq_sub]
  simp_rw [show ∀ (ω : Config) (a : Site),
      (∑' b, envelope L p ω a b) =
        (if a ∈ cluster ω 0 then q ω a (cluster ω 0) else 0) from
    fun ω a => by by_cases ha : a ∈ cluster ω 0 <;> simp [q, envelope, ha]]
  rw [reroot_rows L β q hm hq]
  have hle (a b : ℝ≥0∞) : a * (2 * (a + b) ^ p) ≤ 2 ^ (p + 1) * (a ^ (p + 1) + b ^ (p + 1)) := by
    have hp (z : ℝ≥0∞) : z * (2 * (z + z) ^ p) = 2 ^ (p + 1) * z ^ (p + 1) := by
      rw [← two_mul, mul_pow]
      ring
    rcases le_total a b with h | h
    · calc
        _ ≤ b * (2 * (b + b) ^ p) := by gcongr
        _ = 2 ^ (p + 1) * b ^ (p + 1) := hp _
        _ ≤ _ := mul_le_mul_right (show b ^ (p + 1) ≤ a ^ (p + 1) + b ^ (p + 1) from le_add_left le_rfl) _
    · calc
        _ ≤ a * (2 * (a + a) ^ p) := by gcongr
        _ = 2 ^ (p + 1) * a ^ (p + 1) := hp _
        _ ≤ _ := mul_le_mul_right (show a ^ (p + 1) ≤ a ^ (p + 1) + b ^ (p + 1) from le_add_right le_rfl) _
  have hvol (x : Site) :
      (∫⁻ ω, size (cluster ω x) ^ (p + 1) ∂percolationMeasure L β) = volumeMoment L β (p + 1) := by
    have he := lintegral_cluster_add L β 0 x (fun C => (C.encard : ℝ≥0∞) ^ (p + 1))
    simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using he
  calc
    _ ≤ ∫⁻ ω, ∑' b : Site, (rate L 0 b * 2 ^ (p + 1)) *
        (size (cluster ω 0) ^ (p + 1) + size (cluster ω b) ^ (p + 1)) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      change size (cluster ω 0) * (∑' b : Site, rate L 0 b *
        (2 * (size (cluster ω 0) + size (cluster ω b)) ^ p)) ≤ _
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun b => ?_
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_right (hle _ _) _
    _ = (1 * 2 ^ (p + 1)) * (volumeMoment L β (p + 1) + volumeMoment L β (p + 1)) := by
      have hme (b : Site) : Measurable fun ω =>
          size (cluster ω 0) ^ (p + 1) + size (cluster ω b) ^ (p + 1) :=
        ((measurable_size 0).pow_const (p + 1)).add ((measurable_size b).pow_const (p + 1))
      have hm' (b : Site) : Measurable fun ω =>
          (rate L 0 b * 2 ^ (p + 1)) * (size (cluster ω 0) ^ (p + 1) + size (cluster ω b) ^ (p + 1)) :=
        (hme b).const_mul _
      rw [lintegral_tsum fun b => (hm' b).aemeasurable]
      have he (b : Site) :
          (∫⁻ ω, (rate L 0 b * 2 ^ (p + 1)) * (size (cluster ω 0) ^ (p + 1) + size (cluster ω b) ^ (p + 1))
            ∂percolationMeasure L β) =
          (rate L 0 b * 2 ^ (p + 1)) * (volumeMoment L β (p + 1) + volumeMoment L β (p + 1)) := by
        rw [lintegral_const_mul _ (hme b), lintegral_add_left ((measurable_size 0).pow_const (p + 1)),
          hvol, hvol]
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, rate_row L 0 hL]
    _ < ⊤ := ENNReal.mul_lt_top (by rw [one_mul]; exact ENNReal.pow_lt_top (by norm_num)) (ENNReal.add_lt_top.2 ⟨h3, h3⟩)

abbrev windowSites (L n : ℕ) : Finset Site :=
  Finset.Icc ((fun _ => -((2 * n + L : ℕ) : ℤ)) : Site) (fun _ => ((2 * n + L : ℕ) : ℤ))

def Localized (n : ℕ) (ω : Config) (x : Site) : Prop :=
  (∀ i, |x i| ≤ (n : ℤ)) ∧ ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (n : ℤ)

theorem measurableSet_localized (n : ℕ) (x : Site) :
    MeasurableSet {ω | Localized n ω x} := by
  classical
  unfold Localized
  change MeasurableSet ({ω : Config | ∀ i, |x i| ≤ (n : ℤ)} ∩
    {ω : Config | ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (n : ℤ)})
  refine (MeasurableSet.const _).inter ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun y => ?_
  by_cases h : ∀ i, |y i - x i| ≤ (n : ℤ)
  · simp [h]
  · convert (measurable_mem x y).compl using 1
    ext ω
    simp [h]

theorem eventually_localized (ω : Config) (x : Site) (hx : (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, Localized n ω x := by
  filter_upwards [eventually_subset_sites (Set.finite_singleton x),
    eventually_subset_sites (hx.image (· - x))] with n hx hy
  exact ⟨(mem_sites n x).1 (hx (Set.mem_singleton x)),
    fun y hy' i => (mem_sites n (y - x)).1 (hy ⟨y, hy', rfl⟩) i⟩

noncomputable def tailRow (L p n : ℕ) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if Localized n ω 0 ∧ Localized n ω b then 0 else 2 * envelope L p ω a b

theorem measurable_tailRow (L p n : ℕ) (a b : Site) :
    Measurable fun ω => tailRow L p n ω a b := by
  classical
  exact measurable_const.ite ((measurableSet_localized n 0).inter (measurableSet_localized n b))
    ((measurable_envelope L p a b).const_mul _)

theorem tailRow_le (L p n : ℕ) (ω : Config) (a b : Site) :
    tailRow L p n ω a b ≤ 2 * envelope L p ω a b := by
  classical
  unfold tailRow
  split_ifs <;> simp

theorem monotone_tailRow (L p n : ℕ) (a b : Site) :
    Monotone fun ω => tailRow L p n ω a b := by
  classical
  intro ω η h
  dsimp only [tailRow]
  split_ifs with hω hη hη
  · rfl
  · exact bot_le
  · exact (hω ⟨⟨hη.1.1, fun y hy => hη.1.2 y (cluster_mono h 0 hy)⟩,
      ⟨hη.2.1, fun y hy => hη.2.2 y (cluster_mono h b hy)⟩⟩).elim
  · exact mul_le_mul_right (monotone_envelope L p a b h) _

theorem eventually_zero_tail (L p : ℕ) (ω : Config)
    (hω : ∀ x : Site, (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Site, tailRow L p n ω a b = 0 := by
  classical
  obtain ⟨R, hR⟩ := (eventually_subset_sites (hω 0)).exists
  let B := Finset.Icc ((fun _ => -((R + L : ℕ) : ℤ)) : Site) (fun _ => ((R + L : ℕ) : ℤ))
  have hB : ∀ᶠ n : ℕ in atTop, ∀ b ∈ B, Localized n ω b :=
    B.eventually_all.2 fun b _ => eventually_localized ω b (hω b)
  filter_upwards [eventually_localized ω 0 (hω 0), hB] with n hn hnear
  intro a b
  by_cases ha : a ∈ cluster ω 0
  · by_cases hb : b ∈ B
    · simp [tailRow, hn, hnear b hb]
    · have hz : rate L a b = 0 := by
        have hfar : ¬ ∀ i, |(b - a) i| ≤ (L : ℤ) := by
          intro h
          apply hb
          rw [mem_sites]
          intro i
          have hc := (mem_sites R a).1 (hR ha) i
          have hd := h i
          simp only [Pi.sub_apply] at hd
          rw [abs_le] at hc hd ⊢
          push_cast
          constructor <;> linarith
        rw [rate, interaction, ite_eq_right (fun h => hfar h.2), ENNReal.ofReal_zero]
      simp [tailRow, envelope, hz]
  · simp [tailRow, envelope, ha]

theorem window_localized {L n : ℕ}
    (hbox : ∀ (m R : ℕ) (x : Site) (ω : Config), (∀ i, |x i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) ω) x =
          cluster ω x)
    (ω : Config) (x : Site) (hx : Localized n ω x) :
    cluster (window (windowSites L n) ω) x = cluster ω x :=
  hbox (2 * n + L) n x ω (fun i => by push_cast; linarith [hx.1 i]) hx.2

theorem row_error {L n : ℕ} (p : ℕ)
    (hwindow : ∀ ω x, Localized n ω x → cluster (window (windowSites L n) ω) x = cluster ω x)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    (ω : Config) (a b : Site) :
    ‖finiteRow L (windowSites L n) F ω a b - row L F ω a b‖ₑ ≤ tailRow L p n ω a b := by
  classical
  by_cases h : Localized n ω 0 ∧ Localized n ω b
  · have hb : b ∈ windowSites L n := (mem_sites _ b).2 fun i => by
      push_cast
      linarith [h.2.1 i]
    have h0 := hwindow ω 0 h.1
    have hb' := hwindow ω b h.2
    by_cases ha : a ∈ cluster ω 0
    · have ha' : a ∈ windowSites L n := (mem_sites _ a).2 fun i => by
        push_cast
        have hi := h.1.2 a ha i
        simp only [Pi.zero_apply, sub_zero] at hi
        linarith
      simp [finiteRow, row, tailRow, h, hb, ha', h0, hb']
    · simp [finiteRow, row, tailRow, h, hb, ha, h0]
  · rw [tailRow, ite_eq_right h, two_mul]
    exact eNorm_sub_le.trans (add_le_add (finiteRow_bound L p _ hF _ _ _) (row_bound L p hF _ _ _))

theorem tail_integral_tendsto {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (h3 : volumeMoment L b (p + 1) < ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∑' a : Site, ∑' c : Site, tailRow L p n ω a c
      ∂percolationMeasure L b) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := percolationMeasure L b)]
  apply tendsto_lintegral_filter_of_dominated_convergence
    (fun ω => 2 * ∑' a : Site, ∑' c : Site, envelope L p ω a c)
  · exact Eventually.of_forall fun n => Measurable.tsum fun a => Measurable.tsum fun c =>
      measurable_tailRow L p n a c
  · refine Eventually.of_forall fun n => ae_of_all _ fun ω => ?_
    simp_rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun a => tsum_le_tsum fun c => tailRow_le L p n ω a c
  · rw [lintegral_const_mul _ (Measurable.tsum fun a => Measurable.tsum fun c =>
      measurable_envelope L p a c)]
    exact ENNReal.mul_ne_top (by simp) (lintegral_envelope_lt_top p hL h3).ne
  · filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_zero_tail L p ω hω] with n hn
    simp [hn]

theorem sum_bound {Y : Site → Site → ℝ} {E : Site → Site → ℝ≥0∞}
    (hY : ∀ a b, ‖Y a b‖ₑ ≤ E a b) :
    ‖∑' a, ∑' b, Y a b‖ₑ ≤ ∑' a, ∑' b, E a b :=
  eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun a =>
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun b => hY a b))

theorem sum_sub_of_bound {X Y : Site → Site → ℝ} {E : Site → Site → ℝ≥0∞}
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

theorem flux_uniform {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (h3 : volumeMoment L b (p + 1) < ⊤)
    (hwindow : ∀ n ω x, Localized n ω x → cluster (window (windowSites L n) ω) x = cluster ω x)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    TendstoUniformlyOn (fun n => finiteFlux L (windowSites L n) F)
      (latticeFlux L F) atTop (Icc 0 (b : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let E (ω : Config) := ∑' a : Site, ∑' c : Site, envelope L p ω a c
  let D (n : ℕ) (ω : Config) := ∑' a : Site, ∑' c : Site, tailRow L p n ω a c
  have hme : Measurable E := Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_envelope L p a c
  have h := ((ENNReal.continuousAt_toReal (x := 0) ENNReal.zero_ne_top).tendsto.comp
    (tail_integral_tendsto p hL hb h3))
  rw [ENNReal.toReal_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn t ht
  let μ := percolationMeasure L t.toNNReal
  let U (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L (windowSites L n) F ω a c
  let V (ω : Config) := ∑' a : Site, ∑' c : Site, row L F ω a c
  have hμ : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hm : volumeMoment L t.toNNReal (p + 1) < ⊤ :=
    volumeMoment_lt_top ((ENNReal.coe_le_coe.2 hμ).trans_lt hb) _
  have hE : (∫⁻ ω, E ω ∂μ) < ⊤ := lintegral_envelope_lt_top p hL hm
  have hU : Integrable U μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_finiteRow L _ F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (finiteRow_bound L p _ hF ω)).trans_lt hE⟩
  have hV : Integrable V μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_row L F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (row_bound L p hF ω)).trans_lt hE⟩
  have hDt (ω : Config) : D n ω ≤ 2 * E ω := by
    simp_rw [D, E, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun a => tsum_le_tsum fun c => tailRow_le L p n ω a c
  have hD : (∫⁻ ω, D n ω ∂percolationMeasure L b) < ⊤ :=
    (lintegral_mono hDt).trans_lt (by
      rw [lintegral_const_mul _ hme]
      exact ENNReal.mul_lt_top (by simp) (lintegral_envelope_lt_top p hL h3))
  have hcompare : ‖∫ ω, (U ω - V ω) ∂μ‖ₑ ≤ ∫⁻ ω, D n ω ∂percolationMeasure L b := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae (g := D n) ?_).trans ?_)
    · filter_upwards [ae_lt_top hme hE.ne] with ω hf
      dsimp only [U, V]
      rw [sum_sub_of_bound (finiteRow_bound L p _ hF ω) (row_bound L p hF ω) hf]
      exact sum_bound (row_error p (hwindow n) hF ω)
    · exact monotone_percolation_integral hμ (Measurable.tsum fun a => Measurable.tsum fun c =>
        measurable_tailRow L p n a c) (fun _ _ h' => tsum_le_tsum fun a => tsum_le_tsum fun c =>
          monotone_tailRow L p n a c h')
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ ω, U ω ∂μ) - ∫ ω, V ω ∂μ‖ < ε
  rw [← integral_sub hU hV]
  exact (by simpa using ENNReal.toReal_mono hD.ne hcompare : _ ≤ _).trans_lt hn

theorem score_limit {L : ℕ} (p : ℕ) (hp : 1 ≤ p) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hwindow : ∀ n ω x, Localized n ω x → cluster (window (windowSites L n) ω) x = cluster ω x)
    {F : Set Site → ℝ} (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) :
    Tendsto (fun n => finiteScore L (windowSites L n) F β) atTop (𝓝 (latticeScore L F β)) := by
  classical
  have h0 (A : Set Site) (hA : ¬A.Finite) : F A = 0 := by
    have htop : A.encard = ⊤ := Set.encard_eq_top_iff.mpr hA
    exact norm_le_zero_iff.mp (by simpa [size, htop, zero_pow (by omega : p ≠ 0)] using hF A)
  have hme : Measurable fun ω => F (cluster ω 0) := by
    have h := Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if B.Finite then F A else 0) (fun A B hA => by simp [h0 A hA])
      (fun A B hB => by simp [hB]) 0 0
    convert h using 1
    funext ω
    split_ifs with hf
    · rfl
    · exact h0 _ hf
  have hs : Integrable (fun ω => (size (cluster ω 0) ^ p).toReal) (percolationMeasure L β) :=
    integrable_toReal_of_lintegral_ne_top ((measurable_size 0).pow_const p).aemeasurable
      (volumeMoment_lt_top hβ p).ne
  simp only [finiteScore, latticeScore, Real.toNNReal_coe]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hs ?_
  · exact Eventually.of_forall fun n => (hme.comp (window_measurable _)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    rw [ENNReal.toReal_pow]
    refine (hF _).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hω ?_) _)
    exact ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono (window_le _ ω) 0))
  · filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_localized ω 0 (hω 0)] with n hn
    rw [hwindow n ω 0 hn]

universe u

theorem finite_derivative_within
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S) (F : Set Site → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (finiteScore L S F) (finiteFlux L S F t) (Ici 0) t := by
  classical
  let V := ULift.{u} S
  let ρ : V ≃ S := Equiv.ulift
  let order : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : DecidableEq V := order.toDecidableEq
  let J := restrictedRate L ρ
  let o : V := ρ.symm ⟨0, h0⟩
  have ho : (ρ o : Site) = 0 := by simp [o]
  let f (C : Finset V) := F ((fun v => (ρ v : Site)) '' (C : Set V))
  have h := h_merger_generator_deriv V inferInstance inferInstance J
    (fun _ => NNReal.coe_nonneg _) (rootScore f o) t ht
  simp only [← Auxiliary27.partition_eq_draft] at h
  simp_rw [← Auxiliary27.opening_sum_eq_block_generator J (rootScore f o),
    @finite_opening_sum V inferInstance order f o J] at h
  have hscore (x : ℝ) (hx : 0 ≤ x) :
      finiteScore L S F x = ∑ η, finiteWeight J x η * rootScore f o (Auxiliary27.partition η) := by
    have he (ω : Config) : F (cluster (window S ω) 0) =
        rootScore f o (Auxiliary27.partition (fun e => ω (liftBond ρ e))) := by
      rw [Auxiliary27.partition_eq_blocks, rootScore_blocks, ← ho, cluster_window_finset]
    unfold finiteScore
    simp_rw [he]
    rw [finite_integral L S ρ x.toNNReal (fun η => rootScore f o (Auxiliary27.partition η)),
      Real.coe_toNNReal x hx]
  have hflux : finiteFlux L S F t = ∑ η, finiteWeight J t η *
      ∑ a : V, ∑ b : V, cross f o (Auxiliary27.components η) J a b := by
    simp only [finiteFlux, finiteRow_sum L S ρ o ho]
    rw [finite_integral L S ρ t.toNNReal
      (fun η => ∑ a : V, ∑ b : V, cross f o (Auxiliary27.components η) J a b),
      Real.coe_toNNReal t ht]
  rw [hflux]
  exact h.hasDerivWithinAt.congr_of_mem (fun x hx => hscore x hx) ht

theorem finiteFlux_continuous (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (F : Set Site → ℝ) : Continuous (finiteFlux L S F) := by
  classical
  let ρ : S ≃ S := Equiv.refl S
  let J := restrictedRate L ρ
  let o : S := ⟨0, h0⟩
  let f (C : Finset S) := F ((fun v => (ρ v : Site)) '' (C : Set S))
  let P (t : ℝ) : ℝ := ∑ η, finiteWeight J t η *
    ∑ a : S, ∑ b : S, cross f o (Auxiliary27.components η) J a b
  have hP : Continuous P := by
    apply continuous_finsetSum
    intro η _
    apply Continuous.mul _ continuous_const
    unfold finiteWeight
    apply continuous_finsetProd
    intro e _
    split_ifs <;> fun_prop
  have he : finiteFlux L S F = P ∘ fun t : ℝ => (t.toNNReal : ℝ) := by
    funext t
    simp only [finiteFlux, finiteRow_sum L S ρ o rfl, Function.comp]
    rw [finite_integral L S ρ t.toNNReal
      (fun η => ∑ a : S, ∑ b : S, cross f o (Auxiliary27.components η) J a b)]
  rw [he]
  exact hP.comp continuous_real_toNNReal.subtype_val

theorem lattice_hasDerivWithinAt
    (h_merger_generator_deriv : ∀ (Λ : Type u) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    {L : ℕ} (p : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) {F : Set Site → ℝ}
    (hbox : ∀ (m R : ℕ) (x : Site) (ω : Config), (∀ i, |x i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) ω) x =
          cluster ω x)
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p)
    {β b : ℝ≥0} (hβb : β < b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (h3 : volumeMoment L b (p + 1) < ⊤) :
    HasDerivWithinAt (latticeScore L F) (latticeFlux L F β) (Ici 0) β := by
  have hwindow : ∀ n ω x, Localized n ω x →
      cluster (window (windowSites L n) ω) x = cluster ω x :=
    fun n ω x hx => window_localized hbox ω x hx
  have h0 (n : ℕ) : (0 : Site) ∈ windowSites L n :=
    (mem_sites _ 0).2 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity)
  refine Auxiliary818.hasDerivWithinAt_of_flux_limit (latticeScore L F) (latticeFlux L F)
    (fun n => finiteScore L (windowSites L n) F) (fun n => finiteFlux L (windowSites L n) F)
    (β := (β : ℝ)) (b := (b : ℝ)) β.coe_nonneg (by exact_mod_cast hβb)
    (fun n => finiteFlux_continuous L _ (h0 n) F)
    (fun n t ht => finite_derivative_within h_merger_generator_deriv L _ (h0 n) F ht)
    (flux_uniform p hL hb h3 hwindow hF) ?_ ?_
  · intro t ht
    have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
    have h := score_limit p hp ((ENNReal.coe_le_coe.2 htb).trans_lt hb) hwindow hF
    rwa [Real.coe_toNNReal t ht.1] at h
  · intro t
    unfold latticeFlux
    congr 2
    rcases le_total t 0 with h | h
    · simp [max_eq_right h, Real.toNNReal_of_nonpos h]
    · simp [max_eq_left h]

end Auxiliary832
end Z6
