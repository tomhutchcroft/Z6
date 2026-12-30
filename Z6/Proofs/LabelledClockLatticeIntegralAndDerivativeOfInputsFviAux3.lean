module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Proofs.MomentGeneratorAux
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux2
import Z6.Foundations.TwoPoint
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Bridge.Moments
import Z6.Model.Monotonicity
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux

/-!
# Label and contact sums of the labelled clock identity

The exterior-label sums `∑_(x',y') f(y'-x') D(x,x';y,y')` and the contact sums `∑_(x,y) J(x-b)
J(y-c) (…)` of the free box converge to their lattice versions, uniformly on `[0, β₂]` for `β₂ <
β_c`, along finite windows; both are bounded by the label bound `χ² + 2 𝔼|K_0|²` at `β₂`.
-/

open Filter MeasureTheory
open scoped NNReal ENNReal Topology
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

/-! ### Elementary tools -/

theorem enorm_mul_ofReal_le {a : ℂ} (ha : ‖a‖ ≤ 1) (r : ℝ) :
    ‖a * (r : ℂ)‖ₑ ≤ ENNReal.ofReal |r| := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg r) ha)

theorem summable_of_tsum_enorm_ne_top {ι : Type*} {g : ι → ℂ} (h : ∑' i, ‖g i‖ₑ ≠ ⊤) :
    Summable g :=
  Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [eNorm_eq_nnNorm]
    using h))

theorem norm_le_toReal_of_enorm_le {z : ℂ} {B : ℝ≥0∞} (hB : B ≠ ⊤) (h : ‖z‖ₑ ≤ B) :
    ‖z‖ ≤ B.toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hB h

theorem enorm_tsum_tsum_le (g : Site → Site → ℂ) :
    ‖∑' x', ∑' y', g x' y'‖ₑ ≤ ∑' x', ∑' y', ‖g x' y'‖ₑ :=
  eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun _ => eNorm_tsum_le_tsum_eNorm)

/-- A double family with finite summed norms: both levels are summable. -/
theorem summable_of_tsum_tsum_enorm_ne_top {g : Site → Site → ℂ}
    (h : ∑' x', ∑' y', ‖g x' y'‖ₑ ≠ ⊤) :
    (∀ x', Summable (g x')) ∧ Summable fun x' => ∑' y', g x' y' := by
  refine ⟨fun x' => summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top h
    (le_tsum (fun x' => ∑' y', ‖g x' y'‖ₑ) x')), ?_⟩
  exact summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top h
    (tsum_le_tsum fun _ => eNorm_tsum_le_tsum_eNorm))

/-- A double family supported in `D × D` sums to its finite double sum. -/
theorem tsum_tsum_eq_sum_sum (D : Finset Site) (g : Site → Site → ℂ) :
    ∑' x', ∑' y', (if x' ∈ D ∧ y' ∈ D then g x' y' else 0) = ∑ x' ∈ D, ∑ y' ∈ D, g x' y' := by
  classical
  rw [tsum_eq_sum (s := D) fun x' hx' => by simp [hx']]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  rw [tsum_eq_sum (s := D) fun y' hy' => by simp [hy']]
  exact Finset.sum_congr rfl fun y' hy' => by simp [hx', hy']

theorem summable_sum_sum_ite (D : Finset Site) (g : Site → Site → ℂ) :
    (∀ x', Summable fun y' => if x' ∈ D ∧ y' ∈ D then g x' y' else 0) ∧
      Summable fun x' => ∑' y', (if x' ∈ D ∧ y' ∈ D then g x' y' else 0) := by
  classical
  refine ⟨fun x' => summable_of_ne_finset_zero (s := D) fun y' hy' => by simp [hy'], ?_⟩
  exact summable_of_ne_finset_zero (s := D) fun x' hx' => by simp [hx']

/-! ### The label bound -/

/-- The label bound `χ² + 2 𝔼|K_0|²`. -/
noncomputable def labelBound (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  susceptibility L β ^ 2 + 2 * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β

theorem labelBound_mono (L : ℕ) {β β₂ : ℝ≥0} (h : β ≤ β₂) :
    labelBound L β ≤ labelBound L β₂ := by
  unfold labelBound
  gcongr ?_ ^ 2 + 2 * ?_
  · exact susceptibility_mono L h
  · exact lintegral_cluster_mono L h (Bridge.measurable_coe_encard.pow_const 2)
      fun K K' hK => pow_le_pow_left₀ zero_le (ENat.toENNReal_le.2 (Set.encard_le_encard hK)) 2

theorem labelBound_ne_top {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) :
    labelBound L β₂ ≠ ⊤ := by
  have h1 := lintegral_encard_pow_lt_top hβ₂ 1
  have h2 := lintegral_encard_pow_lt_top hβ₂ 2
  simp only [pow_one] at h1
  unfold labelBound susceptibility
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top h1.ne, ENNReal.mul_ne_top (by norm_num) h2.ne⟩

/-! ### Exterior-label sums -/

/-- The exterior-label sum of the free-box window `D`, deleted set `U`. -/
noncomputable def boxLabel (L : ℕ) (β : ℝ≥0) (D U : Finset Site) (f : Site → ℂ)
    (x y : Site) : ℂ :=
  ∑ x' ∈ D, ∑ y' ∈ D, f (y' - x') * (thinDeficit L β (Auxiliary818.window D) U x x' y y' : ℂ)

/-- The lattice exterior-label sum. -/
noncomputable def latLabel (L : ℕ) (β : ℝ≥0) (U : Finset Site) (f : Site → ℂ)
    (x y : Site) : ℂ :=
  ∑' x' : Site, ∑' y' : Site, f (y' - x') * (vertexDeficit L β U x x' y y' : ℂ)

theorem tsum_enorm_latLabel_le (L : ℕ) (β : ℝ≥0) (U : Finset Site) {f : Site → ℂ}
    (hf : ∀ d, ‖f d‖ ≤ 1) (x y : Site) :
    ∑' x', ∑' y', ‖f (y' - x') * (vertexDeficit L β U x x' y y' : ℂ)‖ₑ ≤ labelBound L β := by
  refine le_trans (tsum_le_tsum fun x' => tsum_le_tsum fun y' =>
    enorm_mul_ofReal_le (hf _) _) ?_
  have := tsum_ofReal_abs_thinDeficit_le L β (T := id) (fun ω => le_rfl) U x y
  simp only [thinDeficit_id] at this
  exact this

theorem norm_latLabel_le {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    {β : ℝ≥0} (hβ : β ≤ β₂) (U : Finset Site) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1)
    (x y : Site) : ‖latLabel L β U f x y‖ ≤ (labelBound L β₂).toReal :=
  norm_le_toReal_of_enorm_le (labelBound_ne_top hβ₂) ((enorm_tsum_tsum_le _).trans
    ((tsum_enorm_latLabel_le L β U hf x y).trans (labelBound_mono L hβ)))

theorem norm_boxLabel_le {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    {β : ℝ≥0} (hβ : β ≤ β₂) (D U : Finset Site) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1)
    (x y : Site) : ‖boxLabel L β D U f x y‖ ≤ (labelBound L β₂).toReal := by
  refine norm_le_toReal_of_enorm_le (labelBound_ne_top hβ₂) ?_
  calc ‖boxLabel L β D U f x y‖ₑ
      ≤ ∑ x' ∈ D, ∑ y' ∈ D, ‖f (y' - x') *
          (thinDeficit L β (Auxiliary818.window D) U x x' y y' : ℂ)‖ₑ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => eNorm_sum_le _ _)
    _ ≤ ∑' x', ∑' y', ENNReal.ofReal |thinDeficit L β (Auxiliary818.window D) U x x' y y'| :=
        (Finset.sum_le_sum fun x' _ => (Finset.sum_le_sum fun y' _ =>
          enorm_mul_ofReal_le (hf _) _).trans (sum_le_tsum D)).trans (sum_le_tsum D)
    _ ≤ labelBound L β := tsum_ofReal_abs_thinDeficit_le L β (Auxiliary818.window_le D) U x y
    _ ≤ labelBound L β₂ := labelBound_mono L hβ

/-- **Label sums converge**, uniformly on `[0, β₂]`, along finite windows. -/
theorem label_tendsto {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (x y : Site) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ‖boxLabel L β D U f x y - latLabel L β U f x y‖ ≤ ε := by
  have hε6 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 6) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [uniform_window_gap hβ₂ U x y hε6] with D hD β hβ
  set a : Site → Site → ℂ := fun x' y' => if x' ∈ D ∧ y' ∈ D then
    f (y' - x') * (thinDeficit L β (Auxiliary818.window D) U x x' y y' : ℂ) else 0
  set v : Site → Site → ℂ := fun x' y' => f (y' - x') * (vertexDeficit L β U x x' y y' : ℂ)
  have hv : ∑' x', ∑' y', ‖v x' y'‖ₑ ≠ ⊤ := ne_top_of_le_ne_top
    (labelBound_ne_top hβ₂) ((tsum_enorm_latLabel_le L β U hf x y).trans (labelBound_mono L hβ))
  obtain ⟨hv1, hv2⟩ := summable_of_tsum_tsum_enorm_ne_top hv
  obtain ⟨ha1, ha2⟩ := summable_sum_sum_ite D fun x' y' =>
    f (y' - x') * (thinDeficit L β (Auxiliary818.window D) U x x' y y' : ℂ)
  have hbox : boxLabel L β D U f x y = ∑' x', ∑' y', a x' y' :=
    (tsum_tsum_eq_sum_sum D _).symm
  have hdiff : boxLabel L β D U f x y - latLabel L β U f x y =
      ∑' x', ∑' y', (a x' y' - v x' y') := by
    rw [hbox, latLabel, ← ha2.tsum_sub hv2]
    exact tsum_congr fun x' => ((ha1 x').tsum_sub (hv1 x')).symm
  have hpt (x' y' : Site) : ‖a x' y' - v x' y'‖ₑ ≤ ENNReal.ofReal |(if x' ∈ D ∧ y' ∈ D then
      thinDeficit L β (Auxiliary818.window D) U x x' y y' else 0) - vertexDeficit L β U x x' y y'| := by
    have : a x' y' - v x' y' = f (y' - x') * (((if x' ∈ D ∧ y' ∈ D then
        thinDeficit L β (Auxiliary818.window D) U x x' y y' else 0) - vertexDeficit L β U x x' y y' : ℝ) :
          ℂ) := by
      simp only [a, v]
      split_ifs <;> push_cast <;> ring
    rw [this]
    exact enorm_mul_ofReal_le (hf _) _
  refine norm_le_toReal_of_enorm_le ENNReal.ofReal_ne_top ?_ |>.trans
    (by rw [ENNReal.toReal_ofReal hε.le])
  rw [hdiff]
  refine (enorm_tsum_tsum_le _).trans ((tsum_le_tsum fun x' => tsum_le_tsum fun y' =>
    hpt x' y').trans (hD β hβ |>.trans ?_))
  rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Contact sums -/

theorem interaction_eq_zero_of_notMem_supBall (L : ℕ) {x b : Site} (hx : x ∉ supBall b L) :
    interaction L (x - b) = 0 := by
  apply Bridge.interaction_eq_zero_of_notMem
  intro h
  apply hx
  rw [mem_supBall]
  intro i
  have h' := Finset.mem_Icc.mp h
  have h1 := h'.1 i
  have h2 := h'.2 i
  simp only [Pi.sub_apply] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sum_interaction_le_one (L : ℕ) (T : Finset Site) (b : Site) :
    ∑ x ∈ T, interaction L (x - b) ≤ 1 := by
  rw [← Finset.sum_image (f := interaction L) (g := fun x => x - b)
    (fun x _ y _ h => sub_left_injective h)]
  exact ((Bridge.summable_interaction L).sum_le_tsum _
    (fun z _ => Bridge.interaction_nonneg L z)).trans (Auxiliary336.tsum_interaction_le_one' L)

theorem tsum_notMem_interaction (L : ℕ) (U : Finset Site) (b : Site) (G : Site → ℂ) :
    ∑' x : {v : Site // v ∉ U}, (interaction L ((x : Site) - b) : ℂ) * G x =
      ∑ x ∈ supBall b L \ U, (interaction L (x - b) : ℂ) * G x := by
  classical
  rw [show (∑' x : {v : Site // v ∉ U}, (interaction L ((x : Site) - b) : ℂ) * G x) =
      ∑' x : ({v : Site | v ∉ U} : Set Site), (interaction L ((x : Site) - b) : ℂ) * G x from rfl,
    tsum_subtype ({v : Site | v ∉ U} : Set Site) (fun x => (interaction L (x - b) : ℂ) * G x)]
  rw [tsum_eq_sum (s := supBall b L \ U)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.indicator_of_mem (by simpa using (Finset.mem_sdiff.mp hx).2)]
  · intro x hx
    by_cases hU : x ∈ U
    · rw [Set.indicator_of_notMem (by simpa using hU)]
    · rw [Set.indicator_of_mem (by simpa using hU), interaction_eq_zero_of_notMem_supBall L
        (fun h => hx (Finset.mem_sdiff.mpr ⟨h, hU⟩))]
      simp

theorem sum_sdiff_interaction (L : ℕ) (D U : Finset Site) (b : Site) (hb : supBall b L ⊆ D)
    (G : Site → ℂ) :
    ∑ x ∈ D \ U, (interaction L (x - b) : ℂ) * G x =
      ∑ x ∈ supBall b L \ U, (interaction L (x - b) : ℂ) * G x := by
  symm
  apply Finset.sum_subset (Finset.sdiff_subset_sdiff hb le_rfl)
  intro x hx hx'
  have : x ∉ supBall b L := fun h => hx' (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hx).2⟩)
  rw [interaction_eq_zero_of_notMem_supBall L this]
  simp

theorem norm_sum_interaction_le (L : ℕ) (T T' : Finset Site) (b c : Site)
    (G : Site → Site → ℂ) {A : ℝ} (hA : 0 ≤ A) (hG : ∀ x ∈ T, ∀ y ∈ T', ‖G x y‖ ≤ A) :
    ‖∑ x ∈ T, ∑ y ∈ T', (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) * G x y‖ ≤
      A := by
  have hJ (z : Site) : ‖(interaction L z : ℂ)‖ = interaction L z := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L z)]
  calc _ ≤ ∑ x ∈ T, ∑ y ∈ T', interaction L (x - b) * interaction L (y - c) * A := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun y hy => ?_))
        rw [norm_mul, norm_mul, hJ, hJ]
        exact mul_le_mul_of_nonneg_left (hG x hx y hy)
          (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
    _ = (∑ x ∈ T, interaction L (x - b)) * (∑ y ∈ T', interaction L (y - c)) * A := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ 1 * 1 * A := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (sum_interaction_le_one L T b)
          (sum_interaction_le_one L T' c)
          (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _) zero_le_one) hA
    _ = A := by ring

/-- The contact sum of the free-box window `D`. -/
noncomputable def boxContact (L : ℕ) (β : ℝ≥0) (D U : Finset Site) (f : Site → ℂ)
    (b c : Site) : ℂ :=
  ∑ x ∈ D \ U, ∑ y ∈ D \ U,
    (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) * boxLabel L β D U f x y

/-- The lattice contact sum. -/
noncomputable def latContact (L : ℕ) (β : ℝ≥0) (U : Finset Site) (f : Site → ℂ)
    (b c : Site) : ℂ :=
  ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
    (interaction L ((x : Site) - b) : ℂ) * (interaction L ((y : Site) - c) : ℂ) *
      latLabel L β U f x y

theorem latContact_eq (L : ℕ) (β : ℝ≥0) (U : Finset Site) (f : Site → ℂ) (b c : Site) :
    latContact L β U f b c = ∑ x ∈ supBall b L \ U, ∑ y ∈ supBall c L \ U,
      (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) * latLabel L β U f x y := by
  unfold latContact
  have h1 (x : Site) : ∑' y : {v : Site // v ∉ U}, (interaction L (x - b) : ℂ) *
      (interaction L ((y : Site) - c) : ℂ) * latLabel L β U f x y =
      (interaction L (x - b) : ℂ) * ∑ y ∈ supBall c L \ U,
        (interaction L (y - c) : ℂ) * latLabel L β U f x y := by
    simp_rw [mul_assoc]
    rw [tsum_mul_left, tsum_notMem_interaction L U c (fun y => latLabel L β U f x y)]
  simp_rw [h1]
  rw [tsum_notMem_interaction L U b (fun x => ∑ y ∈ supBall c L \ U,
    (interaction L (y - c) : ℂ) * latLabel L β U f x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem boxContact_eq (L : ℕ) (β : ℝ≥0) (D U : Finset Site) (f : Site → ℂ) (b c : Site)
    (hb : supBall b L ⊆ D) (hc : supBall c L ⊆ D) :
    boxContact L β D U f b c = ∑ x ∈ supBall b L \ U, ∑ y ∈ supBall c L \ U,
      (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) * boxLabel L β D U f x y := by
  unfold boxContact
  have h1 (x : Site) : ∑ y ∈ D \ U, (interaction L (x - b) : ℂ) *
      (interaction L (y - c) : ℂ) * boxLabel L β D U f x y =
      (interaction L (x - b) : ℂ) * ∑ y ∈ supBall c L \ U,
        (interaction L (y - c) : ℂ) * boxLabel L β D U f x y := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_sdiff_interaction L D U c hc (fun y => boxLabel L β D U f x y)]
  simp_rw [h1]
  rw [sum_sdiff_interaction L D U b hb (fun x => ∑ y ∈ supBall c L \ U,
    (interaction L (y - c) : ℂ) * boxLabel L β D U f x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem norm_boxContact_le {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    {β : ℝ≥0} (hβ : β ≤ β₂) (D U : Finset Site) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1)
    (b c : Site) : ‖boxContact L β D U f b c‖ ≤ (labelBound L β₂).toReal :=
  norm_sum_interaction_le L _ _ b c _ ENNReal.toReal_nonneg fun x _ y _ =>
    norm_boxLabel_le hβ₂ hβ D U hf x y

theorem norm_latContact_le {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    {β : ℝ≥0} (hβ : β ≤ β₂) (U : Finset Site) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1)
    (b c : Site) : ‖latContact L β U f b c‖ ≤ (labelBound L β₂).toReal := by
  rw [latContact_eq]
  exact norm_sum_interaction_le L _ _ b c _ ENNReal.toReal_nonneg fun x _ y _ =>
    norm_latLabel_le hβ₂ hβ U hf x y

/-- **Contact sums converge**, uniformly on `[0, β₂]`, along finite windows: the interaction has
finite range, so only finitely many contacts enter. -/
theorem contact_tendsto {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (b c : Site) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂,
      ‖boxContact L β D U f b c - latContact L β U f b c‖ ≤ ε := by
  have hfin : ∀ᶠ D : Finset Site in atTop, ∀ x ∈ supBall b L, ∀ y ∈ supBall c L, ∀ β ≤ β₂,
      ‖boxLabel L β D U f x y - latLabel L β U f x y‖ ≤ ε :=
    (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
      label_tendsto hβ₂ U hf x y hε
  filter_upwards [hfin, eventually_ge_atTop (supBall b L ∪ supBall c L)] with D hD hsub β hβ
  rw [boxContact_eq L β D U f b c (Finset.union_subset_left hsub)
    (Finset.union_subset_right hsub), latContact_eq, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  exact norm_sum_interaction_le L _ _ b c _ hε.le fun x hx y hy =>
    hD x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 β hβ

/-- Contact sums converge uniformly over all deleted sets and contacts inside a fixed ball. -/
theorem contact_tendsto_ball {L : ℕ} {β₂ : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (B : Finset Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ U ⊆ B, ∀ b ∈ B, ∀ c ∈ B, ∀ β ≤ β₂,
      ‖boxContact L β D U f b c - latContact L β U f b c‖ ≤ ε := by
  have h := (eventually_all_finset B.powerset).mpr fun U _ =>
    (eventually_all_finset B).mpr fun b _ => (eventually_all_finset B).mpr fun c _ =>
      contact_tendsto hβ₂ U hf b c hε
  filter_upwards [h] with D hD U hU b hb c hc
  exact hD U (Finset.mem_powerset.mpr hU) b hb c hc

end Auxiliary2343
end Z6
