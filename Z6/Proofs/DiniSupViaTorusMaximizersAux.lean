module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import all Z6.Common.RootScoreFlux
import all Z6.Proofs.MarkedTransformMergerEquationAux
import all Z6.Proofs.ContinuationNoSubcriticalBoundaryAttainmentAux
import all Z6.Proofs.VarianceEvolutionContDiffOn
import all Z6.Common.VarianceBudgetLsc
import all Z6.Common.RootScoreComplex
import Z6.Common.RootScore
import Z6.Common.ParametricScoreDerivative
import Z6.Proofs.VarianceFinitenessC2

/-!
# Joint regularity for the maximum over the torus

The truncation bound for merger fluxes is uniform over the normalized tests, so it also gives
joint continuity when the test varies continuously with intensity and frequency.
-/

section
open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1354
noncomputable section

open Auxiliary2965 (Site Config size restrictedRate finiteWeight)
open Auxiliary818 (boxSites)
open Auxiliary852.MarkedTransform
open Auxiliary921
open Common.RootScore Common.ParametricScore

variable {L : ℕ} {b : ℝ≥0}
variable {X : Type} [TopologicalSpace X]

private theorem box_joint (L : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (t : X → ℝ) (ht : Continuous t) (F : X → Set Site → ℝ)
    (hc : ∀ A : Set Site, A.Finite → Continuous fun x => F x A) :
    Continuous fun x => finiteFlux L S (F x) (t x) := by
  let ρ : S ≃ S := Equiv.refl S
  let J := restrictedRate L ρ
  let o : S := ⟨0, h0⟩
  let f (x : X) (C : Finset S) := F x ((fun v => (ρ v : Site)) '' (C : Set S))
  let P (x : X) : ℝ := ∑ η, finiteWeight J (t x).toNNReal η *
    ∑ a : S, ∑ b : S, cross (f x) o (Auxiliary27.components η) J a b
  have hP : Continuous P := by
    apply continuous_finsetSum
    intro η _
    apply Continuous.mul
    · unfold finiteWeight
      apply continuous_finsetProd
      intro e _
      split_ifs <;> fun_prop
    apply continuous_finsetSum
    intro a _
    apply continuous_finsetSum
    intro c _
    have hf (C : Finset S) : Continuous fun x => f x C :=
      hc _ (C.finite_toSet.image _)
    unfold cross
    split_ifs
    · exact continuous_const.mul ((hf _).sub (hf _))
    · exact continuous_const
  refine hP.congr fun x => ?_
  simp only [P, finiteFlux, finiteRow_sum L S ρ o rfl]
  rw [finite_integral L S ρ (t x).toNNReal
    (fun η => ∑ a : S, ∑ b : S, cross (f x) o (Auxiliary27.components η) J a b)]

private theorem rows_joint (p : ℕ) (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (h0 : (0 : Site) ∉ U)
    (t : X → ℝ) (htc : Continuous t) (hw : ∀ x, t x ∈ Icc (0 : ℝ) b)
    (G : X → Set Site → ℝ) (hG : ∀ x A, ‖G x A‖ ≤ (size A).toReal ^ p)
    (hg : ∀ x A u, u ∈ U → G x (insert u A) = G x A)
    (hc : ∀ A : Set Site, A.Finite → Continuous fun x => G x A) :
    Continuous fun x => avg L (rows L U (G x)) (t x) := by
  refine TendstoUniformly.continuous (p := atTop) (F := fun n x =>
    finiteFlux L (boxSites n \ U) (G x) (t x)) ?_
    (Eventually.of_forall fun n => box_joint L _
      (Finset.mem_sdiff.mpr ⟨Auxiliary818.zero_boxSites n, h0⟩) t htc G hc).frequently
  let E (ω : Config) := ∑' a : Site, ∑' c : Site, 2 * Auxiliary818.env L p ω a c
  let D (n : ℕ) (ω : Config) := ∑' a : Site, ∑' c : Site, Auxiliary818.tailRow L p (boxSites n) ω a c
  have hme : Measurable E := Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_const.mul (Auxiliary818.measurable_env L p a c)
  have hDm (n : ℕ) : Measurable (D n) := Measurable.tsum fun a => Measurable.tsum fun c =>
    Auxiliary818.measurable_tailRow L p (boxSites n) a c
  have hmono (n : ℕ) : Monotone (D n) := fun _ _ h => tsum_le_tsum fun a => tsum_le_tsum fun c =>
    Auxiliary818.tailRow_mono L p _ a c h
  have hfin (n : ℕ) : (∫⁻ ω, D n ω ∂percolationMeasure L b) < ⊤ := by
    refine (lintegral_mono (g := E) fun ω => tsum_le_tsum fun a => tsum_le_tsum fun c => ?_).trans_lt
      (lintegral_envelope_lt_top p hL hb)
    exact (Auxiliary818.tailRow_le L p _ ω a c).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hD : Tendsto (fun n => ∫⁻ ω, D n ω ∂percolationMeasure L b) atTop (𝓝 0) :=
    Auxiliary818.tail_integral_tendsto hL p hb
  have hscaled : Tendsto (fun n => 4 * ∫⁻ ω, D n ω ∂percolationMeasure L b) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)) hD (Or.inr (by simp))
  have htend := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hscaled
  simp only [ENNReal.toReal_zero, Function.comp_def] at htend
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn x
  let F := G x
  have hF := hG x
  have hd := hg x
  generalize htx : t x = u
  have ht : u ∈ Icc (0 : ℝ) b := htx ▸ hw x
  let μ := percolationMeasure L u.toNNReal
  let W (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L (boxSites n \ U) F ω a c
  let V := rows L U F
  have hμ : u.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have ht' := (ENNReal.coe_le_coe.2 hμ).trans_lt hb
  have hE : (∫⁻ ω, E ω ∂μ) < ⊤ := lintegral_envelope_lt_top p hL ht'
  have hw (ω : Config) (a c : Site) :
      ‖finiteRow L (boxSites n \ U) F ω a c‖ₑ ≤ 2 * Auxiliary818.env L p ω a c := by
    rw [← Auxiliary833.Box.envelope_eq]
    exact Auxiliary833.Box.finiteRow_bound L p _ hF ω a c
  have hv (ω : Config) (a c : Site) :
      ‖row L F (closeAt U ω) a c‖ₑ ≤ 2 * Auxiliary818.env L p ω a c :=
    (row_bound L p hF _ a c).trans (mul_le_mul_right (Auxiliary818.env_mono L p a c
      (Auxiliary13.closeAt_le U ω)) 2)
  have hW : Integrable W μ := ⟨(Measurable.tsum fun a => Measurable.tsum fun c =>
    Auxiliary833.Box.measurable_finiteRow L (boxSites n \ U) F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (hw ω)).trans_lt hE⟩
  have hV : Integrable V μ := rows_integrable p hL ht' U hF
  have hcompare : ‖∫ ω, (W ω - V ω) ∂μ‖ₑ ≤ 4 * ∫⁻ ω, D n ω ∂percolationMeasure L b := by
    rw [← lintegral_const_mul _ (hDm n)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono_ae (g := fun ω => 4 * D n ω) ?_).trans ?_)
    · filter_upwards [ae_lt_top hme hE.ne] with ω hf
      dsimp only [W, V, rows]
      rw [Auxiliary833.Box.sum_sub_of_bound (hw ω) (hv ω) hf]
      simp_rw [D, ← ENNReal.tsum_mul_left]
      exact sum_bound (row_error_diff L p _ U h0 hF hd ω)
    · exact Auxiliary921.monotone_percolation_integral hμ (measurable_const.mul (hDm n))
        (fun _ _ h => mul_le_mul_right (hmono n h) 4)
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ ω, W ω ∂μ) - ∫ ω, V ω ∂μ‖ < ε
  rw [← integral_sub hW hV]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp : (4 : ℝ≥0∞) ≠ ⊤) (hfin n).ne) hcompare
  exact (show ‖∫ ω, (W ω - V ω) ∂μ‖ ≤ _ by simpa using hr).trans_lt hn

private theorem zero_joint (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (h0 : (0 : Site) ∉ U)
    (t : X → ℝ) (ht : Continuous t) (hw : ∀ x, t x ∈ Icc (0 : ℝ) b)
    (F : X → Set Site → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hF : ∀ x (A : Set Site), A.Finite → A.Nonempty → ‖F x A‖ ≤ K * (size A).toReal)
    (hc : ∀ A : Set Site, A.Finite → Continuous fun x => F x A) :
    Continuous fun x => avg L (offFlux L (F x) U 0) (t x) := by
  let G (x : X) (A : Set Site) := if A.Finite ∧ (A \ (U : Set Site)).Nonempty then
      F x (A \ (U : Set Site)) / K else 0
  have hG (x : X) (A : Set Site) : ‖G x A‖ ≤ (size A).toReal ^ 1 := by
    rw [pow_one]
    unfold G
    split_ifs with h
    · rcases hk.eq_or_lt with hK | hK
      · simp [← hK]
      rw [norm_div, Real.norm_of_nonneg hk, div_le_iff₀ hK, mul_comm]
      refine (hF x _ (h.1.sdiff) h.2).trans (mul_le_mul_of_nonneg_left ?_ hk)
      exact ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr h.1.encard_lt_top.ne)
        (ENat.toENNReal_le.mpr (Set.encard_le_encard Set.sdiff_subset))
    · rw [norm_zero]
      positivity
  have hd (x : X) (A : Set Site) (u : Site) (hu : u ∈ U) : G x (insert u A) = G x A := by
    have he : insert u A \ (U : Set Site) = A \ (U : Set Site) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe]
      grind
    simp only [G, he, Set.finite_insert]
  have hg (A : Set Site) (ha : A.Finite) : Continuous fun x => G x A := by
    unfold G
    split_ifs
    · exact (hc _ ha.sdiff).div_const _
    · exact continuous_const
  refine ((rows_joint 1 hL hb U h0 t ht hw G hG hd hg).const_mul K).congr fun x => ?_
  have he (A : Set Site) (hf : A.Finite) (hn : A.Nonempty) (ha : ∀ a ∈ A, a ∉ U) :
      F x A = K * G x A := by
    have he : A \ (U : Set Site) = A :=
      Set.Subset.antisymm Set.sdiff_subset (fun a h => ⟨h, ha a h⟩)
    simp only [G, he, hf, hn, and_self, ↓reduceIte]
    by_cases hK : K = 0
    · have hz := hF x A hf hn
      rw [hK, zero_mul] at hz
      rw [hK, zero_mul, norm_le_zero_iff.mp hz]
    · exact (mul_div_cancel₀ _ hK).symm
  unfold avg
  rw [← integral_const_mul]
  exact integral_congr_ae ((ae_scaled 1 hL (Auxiliary928.subcrit hb (hw x)) U h0
    (hG x) (hd x) he).mono fun _ h => h.2.symm)

private theorem flux_joint (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (y : Site) (hy : y ∉ U)
    (t : X → ℝ) (ht : Continuous t) (hw : ∀ x, t x ∈ Icc (0 : ℝ) b)
    (F : X → Set Site → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hF : ∀ x (A : Set Site), A.Finite → A.Nonempty → ‖F x A‖ ≤ K * (size A).toReal)
    (hc : ∀ A : Finset Site, Continuous fun x => F x A) :
    Continuous fun x => avg L (offFlux L (F x) U y) (t x) := by
  let V := U.image (· - y)
  have hV : V.image (· + y) = U := by
    rw [Finset.image_image, show ((· + y) ∘ (· - y) : Site → Site) = id from
      funext fun a => sub_add_cancel a y, Finset.image_id]
  have h0 : (0 : Site) ∉ V := by
    intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
    exact hy (sub_eq_zero.mp he ▸ ha)
  let G (x : X) (A : Set Site) := F x ((· + y) '' A)
  have hG (x : X) (A : Set Site) (hf : A.Finite) (hn : A.Nonempty) :
      ‖G x A‖ ≤ K * (size A).toReal := by
    simpa only [size, (add_left_injective y).encard_image] using
      hF x _ (hf.image (· + y)) (hn.image _)
  have hg (A : Set Site) (ha : A.Finite) : Continuous fun x => G x A := by
    obtain ⟨B, he⟩ := (ha.image (· + y)).exists_finset_coe
    unfold G
    rw [← he]
    exact hc B
  refine (zero_joint hL hb V h0 t ht hw G K hk hG hg).congr fun x => ?_
  have he : offFlux L (F x) U y ∘ shiftConfig y = offFlux L (G x) V 0 := by
    funext ω
    simpa only [hV, G, Function.comp_apply] using shift_flux L (F x) V y ω
  rw [← he]
  exact (measurePreserving_shiftConfig L (t x).toNNReal y).integral_comp' _

private abbrev Freq := UnitAddTorus (Fin 6)
private abbrev I (b : ℝ≥0) := Icc (0 : ℝ) b
private abbrev Dom (b : ℝ≥0) := ↥(I b) × Freq
private abbrev mass (A : Set Site) := (A.encard : ℝ≥0∞).toReal
private def Joint (b : ℝ≥0) {E : Type} [TopologicalSpace E] (f : ℝ → Freq → E) :=
  Continuous fun x : Dom b => f x.1.val x.2

private def Smooth (b : ℝ≥0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Freq → E) :=
  Joint b f ∧ ∃ d : ℝ → Freq → E, Joint b d ∧
    ∀ t ∈ I b, ∀ θ, HasDerivWithinAt (fun s => f s θ) (d t θ) (I b) t

private def Reg (b : ℝ≥0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Freq → Set Site → E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset Site,
    Joint b (fun t θ => F t θ A) ∧ ∃ d : ℝ → Freq → E, Joint b d ∧
      ∀ t ∈ I b, ∀ θ, HasDerivWithinAt (fun s => F s θ A) (d t θ) (I b) t ∧
        ‖F t θ A‖ ≤ C ∧ ‖d t θ‖ ≤ C

private theorem time_cont : Continuous fun x : Dom b => x.1.val :=
  continuous_subtype_val.comp continuous_fst

namespace Reg
variable {E : Type} [NormedField E] [NormedAlgebra ℝ E]

private theorem scalar {f : ℝ → Freq → E} (hf : Smooth b f) : Reg b (fun t θ _ => f t θ) := by
  obtain ⟨hc, d, hd, hh⟩ := hf
  unfold Joint at hc hd
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  exact ⟨max (max C D) 0, le_max_right _ _, fun _ => ⟨hc, d, hd, fun t ht θ =>
    ⟨hh t ht θ, (hC (⟨t, ht⟩, θ) trivial).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hD (⟨t, ht⟩, θ) trivial).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩⟩

private theorem time (hb : 0 < (b : ℝ)) {g : ℝ → E} (h : ContDiffOn ℝ 1 g (I b)) :
    Reg b (fun t _ _ => g t) := by
  obtain ⟨hf, hd⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hb)).mp h
  exact scalar ⟨h.continuousOn.comp_continuous time_cont (fun x => x.1.property), fun t _ =>
    derivWithin g (I b) t, hd.comp_continuous time_cont (fun x => x.1.property),
    fun t ht _ => (hf t ht).hasDerivWithinAt⟩

private theorem fixed (g : Freq → Set Site → E) (h : ∀ θ A, ‖g θ A‖ ≤ 1)
    (hc : ∀ A : Finset Site, Continuous fun θ => g θ A) : Reg b (fun _ => g) :=
  ⟨1, zero_le_one, fun A => ⟨(hc A).comp continuous_snd, fun _ _ => 0, continuous_const,
    fun t _ θ => ⟨hasDerivWithinAt_const _ _ _, h θ A, by simp⟩⟩⟩

private theorem congr {F G : ℝ → Freq → Set Site → E} (hf : Reg b F)
    (h : ∀ A : Finset Site, ∀ t ∈ I b, ∀ θ, G t θ A = F t θ A) : Reg b G := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun A => ?_⟩
  obtain ⟨hc, d, hd, hh⟩ := hf A
  unfold Joint at hc
  refine ⟨hc.congr fun x => (h A _ x.1.property x.2).symm, d, hd, fun t ht θ =>
    ⟨((hh t ht θ).1.congr_of_mem (fun s hs => h A s hs θ) ht), ?_⟩⟩
  rw [h A t ht θ]
  exact (hh t ht θ).2

private theorem sub {F G : ℝ → Freq → Set Site → E} (hf : Reg b F) (hg : Reg b G) :
    Reg b (fun t θ A => F t θ A - G t θ A) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun A => ?_⟩
  obtain ⟨cf, d, hc, hd⟩ := hf A
  obtain ⟨cg, e, he, he'⟩ := hg A
  unfold Joint at cf cg hc he
  refine ⟨cf.sub cg, fun t θ => d t θ - e t θ, hc.sub he, fun t ht θ => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hd t ht θ
  obtain ⟨h₄, h₅, h₆⟩ := he' t ht θ
  exact ⟨h₁.fun_sub h₄, (norm_sub_le _ _).trans (add_le_add h₂ h₅),
    (norm_sub_le _ _).trans (add_le_add h₃ h₆)⟩

private theorem mul {F G : ℝ → Freq → Set Site → E} (hf : Reg b F) (hg : Reg b G) :
    Reg b (fun t θ A => F t θ A * G t θ A) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D + C * D, by positivity, fun A => ?_⟩
  obtain ⟨cf, d, hc, hd⟩ := hf A
  obtain ⟨cg, e, he, he'⟩ := hg A
  unfold Joint at cf cg hc he
  refine ⟨cf.mul cg, fun t θ => d t θ * G t θ A + F t θ A * e t θ,
    (hc.mul cg).add (cf.mul he), fun t ht θ => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hd t ht θ
  obtain ⟨h₄, h₅, h₆⟩ := he' t ht θ
  have hm {x y : E} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖x * y‖ ≤ C * D := by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) hC
  exact ⟨h₁.fun_mul h₄, (hm h₂ h₅).trans (le_add_of_nonneg_right (by positivity)),
    (norm_add_le _ _).trans (add_le_add (hm h₃ h₅) (hm h₂ h₆))⟩

private theorem map {F : ℝ → Freq → Set Site → E} {E' : Type} [NormedField E'] [NormedAlgebra ℝ E']
    (hf : Reg b F) (l : E →L[ℝ] E') : Reg b (fun t θ A => l (F t θ A)) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨‖l‖ * C, by positivity, fun A => ?_⟩
  obtain ⟨cf, d, hc, hd⟩ := hf A
  refine ⟨l.continuous.comp cf, fun t θ => l (d t θ), l.continuous.comp hc, fun t ht θ => ?_⟩
  obtain ⟨hh, h₁, h₂⟩ := hd t ht θ
  exact ⟨l.hasFDerivAt.comp_hasDerivWithinAt t hh, l.le_of_opNorm_le_of_le le_rfl h₁,
    l.le_of_opNorm_le_of_le le_rfl h₂⟩

private theorem norm_sq {H : ℝ → Freq → Set Site → ℂ} (hf : Reg b H) :
    Reg b (fun t θ A => ‖H t θ A‖ ^ 2) := by
  have hr := hf.map Complex.reCLM
  have hi := hf.map Complex.imCLM
  have hn := fixed (b := b) (fun _ _ => (-1 : ℝ)) (fun _ _ => by simp)
    (fun _ => continuous_const)
  refine ((hr.mul hr).sub (hn.mul (hi.mul hi))).congr fun A t _ θ => ?_
  simp [Complex.sq_norm, Complex.normSq_apply]

end Reg

-- The parametric derivative formula applies below the upper endpoint.
-- Extend to that endpoint using continuity of both the score and its derivative.
private theorem extend_left {f d : ℝ → ℝ} (hb : 0 < (b : ℝ))
    (hf : ContinuousOn f (I b)) (hc : ContinuousOn d (I b))
    (hd : ∀ t ∈ Ico (0 : ℝ) b, HasDerivWithinAt f (d t) (Ici 0) t) :
    ∀ t ∈ I b, HasDerivWithinAt f (d t) (I b) t := by
  rintro t ⟨ht, htb⟩
  rcases htb.eq_or_lt with rfl | h
  · have hdi (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) b) : HasDerivAt f (d x) x :=
      (hd x ⟨hx.1.le, hx.2⟩).hasDerivAt (Ici_mem_nhds hx.1)
    have htend : Tendsto (fun x => deriv f x) (𝓝[<] (b : ℝ)) (𝓝 (d b)) := by
      have hl : 𝓝[<] (b : ℝ) ≤ 𝓝[I b] (b : ℝ) :=
        nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hb) Ioo_subset_Icc_self)
      refine ((hc b ⟨hb.le, le_rfl⟩).tendsto.mono_left hl).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hb] with x hx using (hdi x hx).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun x hx => (hdi x hx).differentiableAt.differentiableWithinAt)
      ((hf b ⟨hb.le, le_rfl⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT hb) htend).mono Icc_subset_Iic_self
  · exact (hd t ⟨ht, h⟩).mono Icc_subset_Ici_self

private theorem slice {f : ℝ → Freq → ℝ} (h : Joint b f) (θ : Freq) :
    ContinuousOn (fun t => f t θ) (I b) := by
  unfold Joint at h
  exact continuousOn_iff_continuous_domRestrict.mpr (h.comp (continuous_id.prodMk
    (continuous_const (y := θ))))

variable (w : Auxiliary872.Window L b)
include w

private theorem joint_score (F : ℝ → Freq → Set Site → ℝ) (C : ℝ)
    (hu : ∀ t ∈ I b, ∀ θ (A : Set Site), A.Finite → A.Nonempty → ‖F t θ A‖ ≤ C * mass A)
    (hc : ∀ A : Finset Site, Joint b fun t θ => F t θ A) :
    Joint b (fun t θ => Auxiliary872.score L (F t θ) t) := by
  have h := Auxiliary851.root_joint (Auxiliary851.makeWindow w.range w.sub) _ (time_cont (b := b))
    (fun x => x.1.property) (fun x A => (F x.1.val x.2 A : ℂ)) C
    (fun x A hf hn => by simpa only [Complex.norm_real] using hu _ x.1.property x.2 A hf hn)
    (fun A => Complex.continuous_ofReal.comp (hc A))
  simpa only [Joint, Auxiliary872.score, Function.comp_def, integral_complex_ofReal, Complex.ofReal_re]
    using Complex.continuous_re.comp h

private theorem moving (F D : ℝ → Freq → Set Site → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ t ∈ I b, ∀ θ (A : Set Site), A.Finite → A.Nonempty → ‖F t θ A‖ ≤ C * mass A)
    (hv : ∀ t ∈ I b, ∀ θ (A : Set Site), A.Finite → A.Nonempty → ‖D t θ A‖ ≤ C * mass A)
    (hc : ∀ A : Finset Site, Joint b fun t θ => F t θ A)
    (hc' : ∀ A : Finset Site, Joint b fun t θ => D t θ A)
    (hd : ∀ A : Finset Site, ∀ t ∈ I b, ∀ θ,
      HasDerivWithinAt (fun s => F s θ A) (D t θ A) (I b) t) :
    Smooth b (fun t θ => Auxiliary872.score L (F t θ) t) := by
  let d := fun t θ => avg L (offFlux L (F t θ) ∅ 0) t + Auxiliary872.score L (D t θ) t
  have hf := joint_score w F C hu hc
  have hh : Joint b d := (flux_joint w.range w.sub ∅ 0 (Finset.notMem_empty _) _
    (time_cont (b := b)) (fun x => x.1.property) (fun x => F x.1.val x.2) C hC
    (fun x => hu _ x.1.property x.2) hc).add (joint_score w D C hv hc')
  refine ⟨hf, d, hh, fun t ht θ => extend_left w.pos (slice hf θ) (slice hh θ) ?_ t ht⟩
  intro u h
  have hu' : u ∈ I b := ⟨h.1, h.2.le⟩
  have hub : u.toNNReal < b := (Real.toNNReal_lt_iff_lt_coe h.1).mpr h.2
  have hF (r : ℝ) (hr : r ∈ I b) (A : Set Site) (ha : A.Finite) (hn : A.Nonempty) :
      ‖F r θ A‖ ≤ C * mass A ^ 1 := by simpa only [pow_one] using hu r hr θ A ha hn
  have hp := rootScore_param_hasDerivWithinAt_of_inputs @rootScore_hasDerivWithinAt
    @rootScoreOff_flux_bound_continuous_integral w.range 1 le_rfl w.sub
    (fun r => F r θ) (fun r => D r θ) C hF
    (fun r hr => by simpa only [pow_one] using hv r hr θ) (fun A r hr => hd A r hr θ) hub
  have h₁ := rootScore_hasDerivWithinAt w.range 1 le_rfl C (hF u hu') (w.sc hu')
  have h₂ := rootScoreOff_hasDerivWithinAt w.range 1 le_rfl C (hF u hu') ∅ 0
    (Finset.notMem_empty _) (w.sc hu')
  have he (ω : Config) : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  change HasDerivWithinAt _ (avg L (offFlux L (F u θ) ∅ 0) u) _ _ at h₂
  simp only [he] at h₂
  rw [Real.coe_toNNReal _ h.1] at hp h₁ h₂
  rw [← h₁.derivWithin (uniqueDiffOn_Ici 0 u h.1), h₂.derivWithin (uniqueDiffOn_Ici 0 u h.1)] at hp
  exact hp

private theorem weighted {F : ℝ → Freq → Set Site → ℝ} (hf : Reg b F) :
    Reg b (fun t θ _ => Auxiliary872.score L (fun A => mass A * F t θ A) t) := by
  obtain ⟨C, hC, h⟩ := hf
  choose d hd using fun A => (h A).2
  refine Reg.scalar (moving w _ (fun t θ A => mass A * finLift (fun B => d B t θ) A)
    C hC ?_ ?_ ?_ ?_ ?_)
  · intro t ht θ A ha _
    obtain ⟨B, rfl⟩ := ha.exists_finset_coe
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ mass B from ENNReal.toReal_nonneg), mul_comm]
    exact mul_le_mul_of_nonneg_right (((hd B).2 t ht θ).2.1) ENNReal.toReal_nonneg
  · intro t ht θ A ha _
    obtain ⟨B, rfl⟩ := ha.exists_finset_coe
    rw [finLift_coe, norm_mul, Real.norm_of_nonneg (show 0 ≤ mass B from ENNReal.toReal_nonneg),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (((hd B).2 t ht θ).2.2) ENNReal.toReal_nonneg
  · exact fun A => continuous_const.mul (h A).1
  · intro A
    simp only [finLift_coe]
    exact continuous_const.mul (hd A).1
  · intro A t ht θ
    rw [finLift_coe]
    exact ((hd A).2 t ht θ).1.const_mul _

private theorem vb {F : ℝ → Freq → Set Site → ℝ} (hf : Reg b F) :
    Reg b (fun t θ _ => volumeBiasedReal L t.toNNReal (F t θ)) := by
  have hi := Reg.time w.pos (w.chi.inv fun _ ht => (w.chi_pos ht).ne')
  refine ((weighted w hf).mul hi).congr fun _ t _ θ => ?_
  simp only [volumeBiasedReal, Auxiliary872.score, mass, div_eq_mul_inv, Pi.inv_apply]

private theorem vbComplex {F : ℝ → Freq → Set Site → ℂ} (hf : Reg b F) :
    Reg b (fun t θ _ => volumeBiasedComplex L t.toNNReal (fun _ => F t θ)) := by
  have hr := (weighted w (hf.map Complex.reCLM)).map Complex.ofRealCLM
  have hi := (weighted w (hf.map Complex.imCLM)).map Complex.ofRealCLM
  have hc := Reg.time w.pos (g := fun _ => -Complex.I) contDiffOn_const
  have hinv := (Reg.time w.pos (w.chi.inv fun _ ht => (w.chi_pos ht).ne')).map Complex.ofRealCLM
  refine ((hr.sub (hi.mul hc)).mul hinv).congr fun _ t ht θ => ?_
  obtain ⟨C, _, h⟩ := hf
  have hint := Auxiliary922.integrable_score (p := 1) (K := C) (F := fun A => (mass A : ℂ) * F t θ A)
    (w.sc ht) (by
      intro A ha _
      obtain ⟨B, rfl⟩ := ha.exists_finset_coe
      obtain ⟨_, _, _, hd⟩ := h B
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hd t ht θ).2.1 ENNReal.toReal_nonneg) ∅ 0
  have he (ω : Config) : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  simp only [he] at hint
  unfold volumeBiasedComplex
  rw [← integral_re_add_im hint]
  simp [Auxiliary872.score, mass, div_eq_mul_inv]

private theorem off_real (F : Freq → Set Site → ℝ) (hF : ∀ θ A, ‖F θ A‖ ≤ mass A)
    (hc : ∀ A : Finset Site, Continuous fun θ => F θ A) :
    ∃ D : ℝ, ∀ (A : Finset Site) (x : {x : Site // x ∉ A}), ∃ d : ℝ → Freq → ℝ,
      Joint b d ∧ ∀ t ∈ I b, ∀ θ, ‖d t θ‖ ≤ D ∧
      HasDerivWithinAt (fun s : ℝ => ∫ ω, F θ (cluster (closeAt A ω) x)
        ∂percolationMeasure L s.toNNReal) (d t θ) (I b) t := by
  obtain ⟨D, hD⟩ := rootScoreOff_flux_bound_continuous_integral w.range 1 le_rfl w.sub
  have hu (θ : Freq) (B : Set Site) (_ : B.Finite) (_ : B.Nonempty) :
      ‖F θ B‖ ≤ 1 * mass B ^ 1 := by simpa only [one_mul, pow_one] using hF θ B
  refine ⟨D * 1, fun A x => ⟨fun t θ => avg L (offFlux L (F θ) A x) t, ?_, fun t ht θ => ?_⟩⟩
  · exact flux_joint w.range w.sub A x x.property _ (time_cont (b := b))
      (fun z => z.1.property) (fun z => F z.2) 1 zero_le_one
      (fun z B _ _ => by simpa only [one_mul] using hF z.2 B)
      (fun B => (hc B).comp continuous_snd)
  refine ⟨(hD 1 _ (hu θ) A x x.property).1 t ht, ?_⟩
  have h := rootScoreOff_hasDerivWithinAt w.range 1 le_rfl 1 (hu θ) A x x.property (w.sc ht)
  rw [Real.coe_toNNReal _ ht.1] at h
  exact h.mono Icc_subset_Ici_self

private theorem off_complex (F : Freq → Set Site → ℂ) (hF : ∀ θ A, ‖F θ A‖ ≤ mass A)
    (hfc : ∀ A : Finset Site, Continuous fun θ => F θ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Finset Site) (x : {x : Site // x ∉ A}), ∃ d : ℝ → Freq → ℂ,
      Joint b d ∧ ∀ t ∈ I b, ∀ θ, ‖d t θ‖ ≤ D ∧
      HasDerivWithinAt (fun s : ℝ => ∫ ω, F θ (cluster (closeAt A ω) x)
        ∂percolationMeasure L s.toNNReal) (d t θ) (I b) t := by
  obtain ⟨C, hc⟩ := off_real w (fun θ A => (F θ A).re)
    (fun θ A => (Complex.abs_re_le_norm _).trans (hF θ A))
    (fun A => Complex.continuous_re.comp (hfc A))
  obtain ⟨D, hd⟩ := off_real w (fun θ A => (F θ A).im)
    (fun θ A => (Complex.abs_im_le_norm _).trans (hF θ A))
    (fun A => Complex.continuous_im.comp (hfc A))
  refine ⟨max (C + D) 0, le_max_right _ _, fun A x => ?_⟩
  obtain ⟨r, hr, hr'⟩ := hc A x
  obtain ⟨i, hi, hi'⟩ := hd A x
  refine ⟨fun t θ => (r t θ : ℂ) + i t θ * Complex.I,
    (Complex.continuous_ofReal.comp hr).add ((Complex.continuous_ofReal.comp hi).mul
      continuous_const), fun t ht θ => ⟨?_, ?_⟩⟩
  · refine (norm_add_le _ _).trans (le_trans ?_ (le_max_left _ _))
    simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one] using
      add_le_add (hr' t ht θ).1 (hi' t ht θ).1
  · refine ((hr' t ht θ).2.ofReal_comp.fun_add
      ((hi' t ht θ).2.ofReal_comp.mul_const Complex.I)).congr_of_mem (fun s hs => ?_) ht
    exact (integral_re_add_im (Auxiliary922.integrable_score (F := F θ) (K := 1) (p := 1)
      (w.sc hs) (fun B _ _ => by simpa only [one_mul, pow_one] using hF θ B) A x)).symm

-- Multiply through by Gχ before differentiating the finite exterior sum.

private theorem contact :
    Reg b (fun t θ => contactOperator L t.toNNReal (fourierMark θ)) := by
  let F := fun θ : Freq => finLift fun C => ∑ y ∈ C, mFourier y θ
  obtain ⟨D, hD, hd⟩ := off_complex w F (by
    intro θ A
    unfold F
    rw [← Auxiliary928.mark_mass, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary265.norm_fourierMark_le θ A)) (by
      intro A
      simp only [F, finLift_coe]
      exact continuous_finsetSum _ fun y _ => (mFourier y).continuous)
  let a := fun t : ℝ => flowG L t.toNNReal * chiReal L t.toNNReal
  have ha (t : ℝ) (ht : t ∈ I b) : a t ≠ 0 :=
    (mul_pos (Auxiliary243.flowG_pos w.range (w.sc ht)) (w.chi_pos ht)).ne'
  let T := fun (t : ℝ) θ => contactOperator L t.toNNReal (fourierMark θ)
  have raw : Reg b (fun t θ A => (a t : ℂ) * T t θ A) := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn w.chi.continuousOn
    refine ⟨max K D, hD.trans (le_max_right _ _), fun A => ?_⟩
    choose d h using hd A
    let S := Auxiliary47.attachCandidatesOff L A
    let c := fun x : {x : Site // x ∉ A} => (attachWeight L A x : ℂ)
    have hT := Auxiliary851.contact (Auxiliary851.makeWindow w.range w.sub) _ (time_cont (b := b))
      (fun x => x.1.property) Prod.snd continuous_snd A
    refine ⟨(Complex.continuous_ofReal.comp
      ((w.g.mul w.chi).continuousOn.comp_continuous time_cont (fun z => z.1.property))).mul hT,
      fun t θ => (∑ x ∈ S, c x * d x t θ) / A.card, ?_, fun t ht θ => ⟨?_, ?_, ?_⟩⟩
    · exact (continuous_finsetSum S fun x _ => continuous_const.mul (h x).1).div_const _
    · refine ((HasDerivWithinAt.fun_sum (u := S) fun x _ =>
        (((h x).2 t ht θ).2.const_mul (c x))).div_const _).congr_of_mem (fun s hs => ?_) ht
      dsimp only [T]
      rw [Auxiliary928.contact_sum (w.sc hs) θ A]
      change (a s : ℂ) * (((a s * A.card : ℝ) : ℂ)⁻¹ * _) = _
      rw [Complex.ofReal_mul (a s) (A.card : ℝ), Complex.ofReal_natCast, mul_inv, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ha s hs)), one_mul,
        div_eq_inv_mul]
    · have hg := Auxiliary243.flowG_pos w.range (w.sc ht)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ a t from
        (mul_pos hg (w.chi_pos ht)).le)]
      refine (mul_le_mul_of_nonneg_left (Auxiliary214.norm_contactOperator_fourierMark_le w.range
        (w.sc ht) θ A) (mul_pos hg (w.chi_pos ht)).le).trans ?_
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul]
      exact (le_abs_self _).trans ((hK t ht).trans (le_max_left _ _))
    · by_cases ha' : A.card = 0
      · simpa only [ha', Nat.cast_zero, div_zero, norm_zero] using hD.trans (le_max_right K D)
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun x : {x : Site // x ∉ A} => D * attachWeight L A x) (fun x _ => ?_)).trans ?_)
      · rw [norm_mul, mul_comm, show ‖c x‖ = attachWeight L A x by
          simp only [c, Complex.norm_real, Real.norm_of_nonneg (attachWeight_nonneg L A x)]]
        exact mul_le_mul_of_nonneg_right ((h x).2 t ht θ).1 (attachWeight_nonneg _ _ _)
      · rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (Auxiliary927.sum_attachWeight_le_card w.range A) hD).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hinv := Complex.ofRealCLM.contDiff.comp_contDiffOn ((w.g.mul w.chi).inv ha)
  refine ((Reg.time w.pos hinv).mul raw).congr fun A t ht θ => ?_
  change T t θ A = ((a t)⁻¹ : ℝ) * ((a t : ℂ) * T t θ A)
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (ha t ht))]

omit w in
private theorem inv {f : ℝ → Freq → ℝ} (h : Reg b (fun t θ _ => f t θ))
    (hne : ∀ t ∈ I b, ∀ θ, f t θ ≠ 0) : Reg b (fun t θ _ => (f t θ)⁻¹) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨hc, d, hd, hh⟩ := h ∅
  unfold Joint at hc hd
  refine Reg.scalar ⟨hc.inv₀ (fun x => hne _ x.1.property x.2),
    fun t θ => -d t θ / f t θ ^ 2, ?_, fun t ht θ => ?_⟩
  · refine (hd.neg.div (hc.pow 2) (fun x => pow_ne_zero _ (hne _ x.1.property x.2))).congr ?_
    intro x
    simp only [Pi.pow_apply, Pi.div_apply, Pi.neg_apply]
  exact (hh t ht θ).1.inv (hne t ht θ)

private theorem mark :
    Smooth b (fun t θ => (markVariance L t.toNNReal θ).toReal) := by
  have hx := Reg.fixed (b := b) fourierMark Auxiliary265.norm_fourierMark_le
    (Auxiliary851.fourier id continuous_id)
  have hc := Reg.fixed (b := b) (fun θ A => conj (fourierMark θ A))
    (fun θ A => by rw [RCLike.norm_conj]; exact Auxiliary265.norm_fourierMark_le θ A)
    (fun A => continuous_star.comp (Auxiliary851.fourier id continuous_id A))
  have hp : Reg b (fun t θ _ => phi L t.toNNReal θ) :=
    (vb w hx.norm_sq).congr fun _ t ht θ => (fourier_mark_norm (w.sc ht) θ).symm
  have hp' (t : ℝ) (ht : t ∈ I b) (θ : Freq) : phi L t.toNNReal θ ≠ 0 := by
    obtain ⟨_, _, h, h'⟩ := phi_bounds w.range (w.sc ht) θ
    exact (h.trans_le h').ne'
  have hr : Reg b (fun t θ _ => markRayleigh L t.toNNReal θ) := by
    refine ((vbComplex w (hc.mul (contact w))).mul
      ((inv hp hp').map Complex.ofRealCLM)).congr fun _ t _ θ => ?_
    simp [markRayleigh, div_eq_mul_inv]
  have hn := (contact w).sub (hr.mul hx)
  have hm : Reg b (fun t θ _ => (markVariance L t.toNNReal θ).toReal) := by
    refine (vb w hn.norm_sq).congr fun _ t ht θ => ?_
    rw [Auxiliary49.volumeBiasedReal_eq_toReal (w.sc ht) _ (fun _ => sq_nonneg _)]
    simp only [Auxiliary214.ofReal_norm_sq, markVariance, markResidual]
    rfl
  obtain ⟨_, _, h⟩ := hm
  obtain ⟨cf, d, cd, hd⟩ := h ∅
  exact ⟨cf, d, cd, fun t ht θ => (hd t ht θ).1⟩

end
end Auxiliary1354
end Z6
end

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1354

/-- Joint continuity of the mark variance and its intensity derivative, including the right derivative
at zero. -/
theorem mark_joint {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hp : 0 < (b : ℝ)) :
    let A (t : ℝ) (θ : UnitAddTorus (Fin 6)) := (markVariance L t.toNNReal θ).toReal
    Continuous (fun x : ↥(Icc (0 : ℝ) b) × UnitAddTorus (Fin 6) => A x.1.val x.2) ∧
    ∃ d : ℝ → UnitAddTorus (Fin 6) → ℝ,
      Continuous (fun x : ↥(Icc (0 : ℝ) b) × UnitAddTorus (Fin 6) => d x.1.val x.2) ∧
      ∀ t ∈ Icc (0 : ℝ) b, ∀ θ,
        HasDerivWithinAt (fun s => A s θ) (d t θ) (Icc (0 : ℝ) b) t := by
  exact mark (L := L) (b := b) ⟨hL, hb, hp, (Auxiliary851.makeWindow hL hb).real_param⟩

private theorem of_joint {L : ℕ} {b β : ℝ≥0} (h : (β : ℝ) < b)
    (A d : ℝ → UnitAddTorus (Fin 6) → ℝ)
    (hc : Continuous (fun x : ↥(Icc (0 : ℝ) b) × UnitAddTorus (Fin 6) => A x.1.val x.2))
    (hd : Continuous (fun x : ↥(Icc (0 : ℝ) b) × UnitAddTorus (Fin 6) => d x.1.val x.2))
    (hh : ∀ t ∈ Icc (0 : ℝ) b, ∀ θ,
        HasDerivWithinAt (fun s => A s θ) (d t θ) (Icc (0 : ℝ) b) t) :
    (∀ θ, DifferentiableWithinAt ℝ (fun t => A t θ) (Set.Ici 0) (β : ℝ)) ∧
    Continuous (A β) ∧ Continuous (fun θ => timeDeriv L (fun t => A t θ) β) := by
  let x : ↥(Icc (0 : ℝ) b) := ⟨β, β.coe_nonneg, h.le⟩
  have hder (θ : UnitAddTorus (Fin 6)) :
      HasDerivWithinAt (fun t => A t θ) (d β θ) (Ici 0) β := by
    refine (hh β x.property θ).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds h)] with s hs hs' using ⟨hs, hs'.le⟩
  have hj : Continuous fun θ : UnitAddTorus (Fin 6) => (x, θ) :=
    continuous_const.prodMk continuous_id
  refine ⟨fun θ => (hder θ).differentiableWithinAt,
    hc.comp hj, ((hd.comp hj).div_const (derivWithin (flowTime L) (Ici 0) β)).congr ?_⟩
  intro θ
  unfold timeDeriv
  rw [(hder θ).derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
  rfl

theorem regularity {L : ℕ} (hL : 1 ≤ L) :
    let A (t : ℝ) (θ : UnitAddTorus (Fin 6)) := (markVariance L t.toNNReal θ).toReal
    ∀ βlo βhi : ℝ≥0, (βhi : ℝ≥0∞) < criticalIntensity L →
      ∀ β ∈ Set.Icc βlo βhi,
        (∀ θ, markVariance L β θ < ⊤ ∧
          DifferentiableWithinAt ℝ (fun t => A t θ) (Set.Ici 0) (β : ℝ)) ∧
        Continuous (A β) ∧
        Continuous (fun θ => timeDeriv L (fun t => A t θ) β) := by
  intro A _ hi hhi β hβ
  have hs := (ENNReal.coe_le_coe.mpr hβ.2).trans_lt hhi
  obtain ⟨b, hlt, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
  have h : (β : ℝ) < b := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt)
  obtain ⟨hc, d, hd, hh⟩ := mark_joint hL hb (β.coe_nonneg.trans_lt h)
  obtain ⟨hder, hc', ht⟩ := of_joint (L := L) h A d hc hd hh
  exact ⟨fun θ => ⟨mark_variance_evolution_c2 hL hs θ, hder θ⟩, hc', ht⟩

private theorem interior {Y : Type} [TopologicalSpace Y] {b x : ℝ}
    (hx : 0 < x) (hxb : x < b) {f : ℝ → Y → ℝ}
    (h : Continuous fun z : ↥(Icc (0 : ℝ) b) × Y => f z.1.val z.2) (y : Y) :
    ContinuousAt (fun z : ℝ × Y => f z.1 z.2) (x, y) := by
  have hb := (hx.trans hxb).le
  have hc : Continuous (fun z : ℝ × Y => (projIcc 0 b hb z.1, z.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  refine (h.comp hc).continuousAt.congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (Icc_mem_nhds hx hxb)] with z hz
  simp only [Function.comp_apply, projIcc_of_mem hb (show z.1 ∈ Icc 0 b from hz)]

/-- Joint regularity near an interior intensity for the compact maximum argument. -/
theorem mark_interior {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hpos : 0 < (β : ℝ)) :
    let A (t : ℝ) (θ : UnitAddTorus (Fin 6)) := (markVariance L t.toNNReal θ).toReal
    ∃ d : ℝ → UnitAddTorus (Fin 6) → ℝ,
      (∀ θ, ContinuousAt (fun z : ℝ × UnitAddTorus (Fin 6) => A z.1 z.2) (β, θ)) ∧
      (∀ θ, ContinuousAt (fun z : ℝ × UnitAddTorus (Fin 6) => d z.1 z.2) (β, θ)) ∧
      ∀ᶠ t in 𝓝 (β : ℝ), ∀ θ, HasDerivAt (fun s => A s θ) (d t θ) t := by
  intro A
  obtain ⟨b, hlt, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have h : (β : ℝ) < b := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt)
  obtain ⟨hc, d, hd, hh⟩ := mark_joint hL hb (hpos.trans h)
  refine ⟨d, interior (f := A) hpos h hc, interior (f := d) hpos h hd, ?_⟩
  filter_upwards [Ioo_mem_nhds hpos h] with t ht θ
  exact (hh t (Ioo_subset_Icc_self ht) θ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Z6.Auxiliary1354
end
