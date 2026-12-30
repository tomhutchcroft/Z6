module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.MarkedTransformMergerEquationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.FutureVolumeExteriorFormulaAux

/-! The normalization argument follows the normalization used in
`Z6.Evolution.NormalizedVolumeMomentEvolution`. -/

public section

open MeasureTheory UnitAddTorus Filter Finset Set
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6

universe u

namespace Auxiliary852.MarkedTransform

private theorem scaled_power {f : ℝ → ℝ} {s : Set ℝ} {x r : ℝ}
    (hf : HasDerivWithinAt f (f x * r) s x) (n : ℕ) :
    HasDerivWithinAt (fun b => f b ^ n) (f x ^ n * (n * r)) s x := by
  convert hf.fun_pow n using 1
  cases n with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring

private theorem scale_derivative {L : ℕ} {β : ℝ≥0}
    (hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β)
    (hv : DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Ici 0) β)
    (n : ℕ) :
    let T := flowG L β * chiReal L β
    HasDerivWithinAt (fun b => chiReal L b * zetaReal L b ^ n)
      ((chiReal L β * zetaReal L β ^ n) * ((1 + n * (vRate L β + 2)) * T))
      (Ici 0) β := by
  let T := flowG L β * chiReal L β
  have hcp := chiReal_pos hb
  have ht : T ≠ 0 := (mul_pos hg hcp).ne'
  have hC : HasDerivWithinAt (chiReal L) (chiReal L β * T) (Ici 0) β := by
    convert hc.hasDerivWithinAt using 1
    dsimp only [T, flowG]
    field_simp
  have hlog : HasDerivWithinAt (fun b => Real.log (flowV L b)) (vRate L β * T) (Ici 0) β := by
    convert hv.hasDerivWithinAt using 1
    rw [vRate, timeDeriv_eq _ β.coe_nonneg hb]
    exact div_mul_cancel₀ _ ht
  have hV : HasDerivWithinAt (flowV L) (flowV L β * (vRate L β * T)) (Ici 0) β := by
    have hd := hlog.exp
    rw [Real.exp_log (flowV_pos hb)] at hd
    apply hd.congr_of_eventuallyEq_of_mem _ β.coe_nonneg
    have hnear := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb)
    filter_upwards [nhdsWithin_le_nhds hnear] with b h
    exact (Real.exp_log (flowV_pos h)).symm
  have hZ : HasDerivWithinAt (zetaReal L) (zetaReal L β * ((vRate L β + 2) * T))
      (Ici 0) β := by
    have hd := hV.mul (hC.fun_pow 2)
    have he : (fun b => flowV L b * chiReal L b ^ 2) =ᶠ[𝓝[Ici 0] (β : ℝ)] zetaReal L := by
      filter_upwards [nhdsWithin_le_nhds (eventually_chiReal_pos hb)] with b h
      exact div_mul_cancel₀ _ (pow_ne_zero _ h.ne')
    apply (hd.congr_of_eventuallyEq_of_mem he.symm β.coe_nonneg).congr_deriv
    simp only [flowV, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  convert hC.mul (scaled_power hZ n) using 1
  ring

private theorem normalized_deriv {L : ℕ} {β : ℝ≥0}
    (hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β)
    (hv : DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Ici 0) β)
    (n : ℕ) (N : ℝ → ℂ) (N' : ℂ) (hN : HasDerivWithinAt N N' (Ici 0) β) :
    HasDerivWithinAt (fun b => N b / ((chiReal L b * zetaReal L b ^ n : ℝ) : ℂ))
      ((flowG L β * chiReal L β : ℝ) •
        (N' / ((flowG L β * chiReal L β ^ 2 * zetaReal L β ^ n : ℝ) : ℂ) -
          (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) *
            (N β / ((chiReal L β * zetaReal L β ^ n : ℝ) : ℂ))))
      (Ici 0) β := by
  have hden := (scale_derivative hb hg hc hv n).ofReal_comp
  have hcp := chiReal_pos hb
  have hZ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hb)
  have hd0 : ((chiReal L β * zetaReal L β ^ n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hcp (pow_pos hZ n)).ne'
  have hq := hN.div hden hd0
  convert hq using 1
  have hG0 : (flowG L β : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hc0 : (chiReal L β : ℂ) ≠ 0 := by exact_mod_cast hcp.ne'
  have hz0 : (zetaReal L β : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp
  ring
open Auxiliary2965 (Site Config size measurable_size measurable_mem rate)
open Auxiliary818 (window)

/-- The product of the mark sums over the labels `1, ..., n+1`, on finite sets (zero otherwise). -/
private noncomputable def psi {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) :
    Set Site → ℂ :=
  finLift fun A => ∏ i : Fin (n + 1), ∑ x ∈ A, mFourier (x : Fin 6 → ℤ) (h i.succ)

private theorem psi_coe {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (A : Finset Site) :
    psi h (A : Set Site) = ∏ i : Fin (n + 1), ∑ x ∈ A, mFourier (x : Fin 6 → ℤ) (h i.succ) :=
  finLift_coe _ A

private theorem psi_infinite {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) {A : Set Site}
    (hA : ¬ A.Finite) : psi h A = 0 := by
  simp [psi, finLift, hA]

private abbrev Parts (n : ℕ) :=
  ↥((Finset.univ : Finset (Fin (n + 2))).powerset.filter (fun I => 0 ∈ I ∧ Iᶜ.Nonempty))

private noncomputable def markSum (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℂ :=
  ∑' x : A, mFourier (x : Site) θ

private noncomputable def markProd {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (I : Finset ι) (A : Set Site) : ℂ :=
  ∏ i ∈ I, markSum (h i) A

private theorem markSum_finite (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    markSum θ (A : Set Site) = ∑ x ∈ A, mFourier x θ :=
  by
    unfold markSum
    exact Finset.tsum_subtype' A (fun x => mFourier x θ)
private theorem markSum_union (θ : UnitAddTorus (Fin 6)) {A B : Set Site}
    (hA : A.Finite) (hB : B.Finite) (hAB : Disjoint A B) :
    markSum θ (A ∪ B) = markSum θ A + markSum θ B := by
  classical
  rw [← hA.coe_toFinset, ← hB.coe_toFinset, ← Finset.coe_union]
  simp only [markSum_finite]
  exact Finset.sum_union (by simpa using hAB)

private theorem psi_erase {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    {A : Set Site} (hA : A.Finite) :
    psi h A = markProd h ((Finset.univ : Finset (Fin (n + 2))).erase 0) A := by
  classical
  rw [← hA.coe_toFinset, psi_coe]
  simp_rw [← markSum_finite]
  let f (i : Fin (n + 2)) := if i = 0 then 1 else markSum (h i) (A : Set Site)
  have h1 : (∏ i, f i) = ∏ i : Fin (n + 1), markSum (h i.succ) A := by
    rw [Fin.prod_univ_succ]
    simp [f]
  have h2 := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ (0 : Fin (n + 2)))
  rw [h1] at h2
  have hz : f 0 = 1 := by simp [f]
  rw [hz, mul_one] at h2
  rw [hA.coe_toFinset]
  rw [← h2]
  exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)

private theorem gain_split {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    {A B : Set Site} (hA : A.Finite) (hB : B.Finite) (hd : Disjoint A B) :
    psi h (A ∪ B) - psi h A = ∑ I : Parts n, markProd h (I.1.erase 0) A * markProd h I.1ᶜ B := by
  classical
  let Q := (Finset.univ : Finset (Fin (n + 2))).erase 0
  let P := fun J : Finset (Fin (n + 2)) => markProd h J B * markProd h (Q \ J) A
  rw [psi_erase h (hA.union hB), psi_erase h hA]
  simp only [markProd, markSum_union _ hA hB hd]
  simp_rw [add_comm (markSum (h _) A)]
  rw [Finset.prod_add, ← Finset.sum_filter_add_sum_filter_not _ (fun J => J.Nonempty)]
  have hempty : Q.powerset.filter (fun J => ¬ J.Nonempty) = {∅} := by
    ext J
    simp [Finset.not_nonempty_iff_eq_empty]; rintro rfl; exact Finset.empty_subset _
  rw [hempty]
  simp only [sum_singleton, Finset.prod_empty, Finset.sdiff_empty, one_mul, add_sub_cancel_right]
  rw [← Finset.sum_attach]
  symm
  refine Finset.sum_bij (fun I _ => ⟨I.1ᶜ, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · have hI := (Finset.mem_filter.mp I.2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun i hi =>
      Finset.mem_erase.mpr ⟨fun e => (Finset.mem_compl.mp hi) (e ▸ hI.1), Finset.mem_univ _⟩),
      hI.2⟩
  · intro I _ J _ he
    exact Subtype.ext (compl_injective (congrArg Subtype.val he))
  · rintro ⟨J, hJ⟩ _
    have hJ' := (Finset.mem_filter.mp hJ).2
    have h0 : 0 ∉ J := fun h0 =>
      (Finset.ne_of_mem_erase ((Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1) h0)) rfl
    refine ⟨⟨Jᶜ, Finset.mem_filter.mpr ⟨by simp, Finset.mem_compl.mpr h0, by simpa⟩⟩,
      Finset.mem_univ _, Subtype.ext (compl_compl J)⟩
  · intro I _
    have hI : Q \ I.1ᶜ = I.1.erase 0 := by ext i; simp [Q, and_comm]
    change markProd h (I.1.erase 0) A * markProd h I.1ᶜ B =
      markProd h I.1ᶜ B * markProd h (Q \ I.1ᶜ) A
    rw [hI, mul_comm]

private theorem norm_markProd {ι : Type*} (h : ι → UnitAddTorus (Fin 6)) (I : Finset ι)
    {A : Set Site} (hA : A.Finite) : ‖markProd h I A‖ₑ ≤ size A ^ I.card := by
  classical
  rw [← hA.coe_toFinset]
  simp only [markProd, markSum_finite, size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [ofReal_norm]
  have hf (i : ι) : ‖∑ x ∈ hA.toFinset, mFourier x (h i)‖ₑ ≤ (hA.toFinset.card : ℝ≥0∞) := by
    refine (eNorm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ hA.toFinset, (1 : ℝ≥0∞) := Finset.sum_le_sum fun x _ => by
        simpa only [← ofReal_norm, ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (Auxiliary23.norm_mFourier_apply_le (h i) x)
      _ = _ := by simp
  simpa only [Finset.prod_const] using Finset.prod_le_prod (s := I) fun i _ => hf i

private theorem norm_psi_le {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (A : Set Site) :
    ‖psi h A‖ ≤ (size A).toReal ^ (n + 1) := by
  classical
  by_cases hA : A.Finite
  · rw [psi_erase h hA]
    have htop : size A ≠ ⊤ := ENat.toENNReal_ne_top.2 (Set.encard_ne_top_iff.mpr hA)
    have hc : ((Finset.univ : Finset (Fin (n + 2))).erase 0).card = n + 1 := by simp
    have hn := norm_markProd h (Finset.univ.erase 0) hA
    rw [hc] at hn
    simpa [ENNReal.toReal_pow] using ENNReal.toReal_mono (ENNReal.pow_ne_top htop) hn
  · simp [psi_infinite h hA, size, Set.encard_eq_top_iff.mpr hA]
private theorem integrable_flux {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {F : Set Site → ℝ}
    (hF : ∀ A, ‖F A‖ ≤ (size A).toReal ^ p) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω => ∑' a : Site, ∑' b : Site, row L F ω a b) (percolationMeasure L β) :=
  ⟨(Measurable.tsum fun a => Measurable.tsum fun c => measurable_row L F a c).aestronglyMeasurable,
    (lintegral_mono fun ω => sum_bound (row_bound L p hF ω)).trans_lt
      (lintegral_envelope_lt_top p hL hβ)⟩

private theorem measurable_psi {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) :
    Measurable fun ω : Config => psi h (cluster ω 0) := by
  classical
  have h' := Auxiliary45.measurable_pair_of_zero_infinite
    (fun A B => if B.Finite then psi h A else 0) (fun A B hA => by simp [psi_infinite h hA])
    (fun A B hB => by simp [hB]) 0 0
  convert h' using 1
  funext ω
  split_ifs with hf
  · rfl
  · exact psi_infinite h hf
private theorem integrable_psi {L : ℕ} {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω : Config => psi h (cluster ω 0)) (percolationMeasure L β) := by
  refine Integrable.mono' (g := fun ω => (size (cluster ω 0) ^ (n + 1)).toReal) ?_
    (measurable_psi h).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  · exact integrable_toReal_of_lintegral_ne_top
      ((measurable_size 0).pow_const (n + 1)).aemeasurable (volumeMoment_lt_top hβ (n + 1)).ne
  · rw [ENNReal.toReal_pow]
    exact norm_psi_le h _

private theorem integral_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ = ((∫ ω, (f ω).re ∂μ : ℝ) : ℂ) + Complex.I * ((∫ ω, (f ω).im ∂μ : ℝ) : ℂ) := by
  have hre : Integrable (fun ω => ((f ω).re : ℂ)) μ := (Complex.reCLM.integrable_comp hf).ofReal
  have him : Integrable (fun ω => ((f ω).im : ℂ)) μ := (Complex.imCLM.integrable_comp hf).ofReal
  calc ∫ ω, f ω ∂μ = ∫ ω, (((f ω).re : ℂ) + Complex.I * ((f ω).im : ℂ)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω => by
          apply Complex.ext <;> simp)
    _ = _ := by
        rw [integral_add hre (him.const_mul Complex.I), integral_const_mul,
          integral_complex_ofReal, integral_complex_ofReal]

/-- The merger sum of `psi` over the other clusters, rooted at the cluster of the origin. -/
private noncomputable def gflux (L : ℕ) {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (ω : Config) : ℂ :=
  ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((mergeRate L (cluster ω 0) B).toReal : ℂ) *
      (psi h (cluster ω 0 ∪ B) - psi h (cluster ω 0))

private theorem ae_envelope_lt_top {L : ℕ} (p : ℕ) (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, (∑' a : Site, ∑' b : Site, (2 * Auxiliary818.env L p ω a b)) ≠ ⊤ := by
  have hm : Measurable fun ω => ∑' a : Site, ∑' b : Site, (2 * Auxiliary818.env L p ω a b) :=
    Measurable.tsum fun a => Measurable.tsum fun b => measurable_const.mul (Auxiliary818.measurable_env L p a b)
  filter_upwards [ae_lt_top hm (lintegral_envelope_lt_top p hL hβ).ne] with ω hω using hω.ne

private theorem gflux_eq {L : ℕ} (hL : 1 ≤ L) {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∫ ω, gflux L h ω ∂percolationMeasure L β =
      ((latticeFlux L (fun A => (psi h A).re) β : ℝ) : ℂ) +
        Complex.I * ((latticeFlux L (fun A => (psi h A).im) β : ℝ) : ℂ) := by
  have hFre : ∀ A, ‖(fun A => (psi h A).re) A‖ ≤ (size A).toReal ^ (n + 1) :=
    fun A => (Complex.abs_re_le_norm _).trans (norm_psi_le h A)
  have hFim : ∀ A, ‖(fun A => (psi h A).im) A‖ ≤ (size A).toReal ^ (n + 1) :=
    fun A => (Complex.abs_im_le_norm _).trans (norm_psi_le h A)
  have hI1 := integrable_flux (n + 1) hL hFre hβ
  have hI2 := integrable_flux (n + 1) hL hFim hβ
  have hpt : ∀ᵐ ω ∂percolationMeasure L β, gflux L h ω =
      ((∑' a : Site, ∑' b : Site, row L (fun A => (psi h A).re) ω a b : ℝ) : ℂ) +
        Complex.I * ((∑' a : Site, ∑' b : Site, row L (fun A => (psi h A).im) ω a b : ℝ) : ℂ) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_envelope_lt_top (n + 1) hL hβ] with ω hfin hE
    obtain ⟨s1, e1⟩ := flux_row_eq L (n + 1) hFre ω hfin hE
    obtain ⟨s2, e2⟩ := flux_row_eq L (n + 1) hFim ω hfin hE
    rw [e1, e2, gflux, Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_left]
    rw [← Summable.tsum_add (Complex.summable_ofReal.mpr s1)
      ((Complex.summable_ofReal.mpr s2).mul_left Complex.I)]
    refine tsum_congr fun B => ?_
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  refine (integral_congr_ae hpt).trans ((integral_add hI1.ofReal (hI2.ofReal.const_mul Complex.I)).trans ?_)
  simp only [integral_const_mul, integral_complex_ofReal]
  simp [latticeFlux]
  exact integral_complex_ofReal

private theorem psi_hasDerivWithinAt
    (h_merger_generator_deriv : FiniteGenerator.{u})
    {L : ℕ} (hL : 1 ≤ L) {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (hbox : ∀ (m R : ℕ) (x : Site) (ω : Config), (∀ i, |x i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) ω) x =
          cluster ω x)
    (hmom : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → volumeMoment L b (n + 1) < ⊤)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (fun t : ℝ => ∫ ω, psi h (cluster ω 0) ∂percolationMeasure L t.toNNReal)
      (∫ ω, gflux L h ω ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ) := by
  obtain ⟨b, hβb, hbc⟩ : ∃ b : ℝ≥0, β < b ∧ (b : ℝ≥0∞) < criticalIntensity L := by
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
    exact ⟨r, ENNReal.coe_lt_coe.mp hr1, hr2⟩
  have hFre : ∀ A, ‖(fun A => (psi h A).re) A‖ ≤ (size A).toReal ^ (n + 1) :=
    fun A => (Complex.abs_re_le_norm _).trans (norm_psi_le h A)
  have hFim : ∀ A, ‖(fun A => (psi h A).im) A‖ ≤ (size A).toReal ^ (n + 1) :=
    fun A => (Complex.abs_im_le_norm _).trans (norm_psi_le h A)
  have hre := lattice_hasDerivWithinAt h_merger_generator_deriv (n + 1) (by omega) hL hbox hFre
    hmom hβb hbc
  have him := lattice_hasDerivWithinAt h_merger_generator_deriv (n + 1) (by omega) hL hbox hFim
    hmom hβb hbc
  have hc := hre.ofReal_comp.add (him.ofReal_comp.const_mul Complex.I)
  rw [gflux_eq hL h hβ]
  have hN (t : ℝ) (ht' : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < criticalIntensity L) :
      (∫ ω, psi h (cluster ω 0) ∂percolationMeasure L t.toNNReal) =
        ((fun y => ((latticeScore L (fun A => (psi h A).re) y : ℝ) : ℂ)) +
          fun y => Complex.I * ((latticeScore L (fun A => (psi h A).im) y : ℝ) : ℂ)) t := by
    rw [integral_split (integrable_psi h ht')]
    rfl
  refine hc.congr_of_eventuallyEq ?_ ?_
  · have hnear : ∀ᶠ t in 𝓝[Set.Ici 0] (β : ℝ), ENNReal.ofReal t < criticalIntensity L :=
      nhdsWithin_le_nhds ((ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually
        (gt_mem_nhds (by simpa using hβ)))
    filter_upwards [hnear] with t ht
    exact hN t ht
  · exact hN (β : ℝ) (by simpa using hβ)
private theorem side_eq {ι : Type*} (L : ℕ) (β : ℝ≥0)
    (h : ι → UnitAddTorus (Fin 6)) (I : Finset ι) (hI : I.Nonempty) {A : Set Site}
    (hA : A.Finite) (ha : (size A).toReal ≠ 0) :
    ((size A).toReal : ℂ) * finLift (markedClusterTest L β h I hI) A =
      markProd h I A / (zetaReal L β : ℂ) ^ (I.card - 1) := by
  classical
  have ha' : ((size A).toReal : ℂ) ≠ 0 := by exact_mod_cast ha
  have hc := Nat.sub_add_cancel (Finset.card_pos.mpr hI : 1 ≤ I.card)
  have hm (i : ι) : fourierMark (h i) A = (((size A).toReal : ℂ))⁻¹ * markSum (h i) A := rfl
  simp only [finLift, dite_eq_left hA, markedClusterTest, hA.coe_toFinset, hm, normalizedVolume,
    markProd, markSum, Finset.prod_mul_distrib, Finset.prod_const]
  push_cast
  change ((size A).toReal : ℂ) * ((((size A).toReal : ℂ) / (zetaReal L β : ℂ)) ^ (I.card - 1) * _) = _
  rw [div_pow, inv_pow]
  generalize (size A).toReal = a at ha' ⊢
  calc
    _ = ((a : ℂ) * (a : ℂ) ^ (I.card - 1)) * ((a : ℂ) ^ I.card)⁻¹ *
        ((∏ i ∈ I, ∑' x : A, mFourier (x : Site) (h i)) / (zetaReal L β : ℂ) ^ (I.card - 1)) := by ring
    _ = _ := by rw [← pow_succ', hc, mul_inv_cancel₀ (pow_ne_zero _ ha'), one_mul]

private theorem mark_pointwise (L : ℕ) (β : ℝ≥0) {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (K : Set Site) (hne : K.Nonempty) :
    (((K.encard : ℝ≥0∞)).toReal : ℂ) *
        finLift (markedClusterTest L β (fun i : Fin (n + 1) => h i.succ)
          Finset.univ Finset.univ_nonempty) K = psi h K / (zetaReal L β : ℂ) ^ n := by
  classical
  by_cases hK : K.Finite
  · rw [side_eq L β _ _ _ hK (size_pos hK hne).ne']
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    congr 1
    rw [← hK.coe_toFinset, psi_coe]
    simp only [markProd, markSum_finite]
  · simp [finLift, hK, psi_infinite h hK, Set.encard_eq_top_iff.mpr hK]

private theorem markedTransform_eq (L : ℕ) {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (hh : ∑ i, h i = 0) (β : ℝ≥0) :
    markedTransform L β h hh =
      (∫ ω, psi h (cluster ω 0) ∂percolationMeasure L β) /
        ((chiReal L β * zetaReal L β ^ n : ℝ) : ℂ) := by
  unfold markedTransform volumeBiasedComplex
  have hpt : ∀ ω : Config, (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      finLift (markedClusterTest L β (fun i : Fin (n + 1) => h i.succ) Finset.univ
        Finset.univ_nonempty) (cluster ω 0) = psi h (cluster ω 0) / (zetaReal L β : ℂ) ^ n :=
    fun ω => mark_pointwise L β h _ ⟨0, mem_cluster_self ω 0⟩
  simp_rw [hpt]
  rw [integral_div, div_div]
  push_cast
  rw [mul_comm]

private theorem reroot_pair {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (H : Set Site → Set Site → ℂ)
    (hm : ∀ x, Measurable fun ω => pairSum H ω x)
    (hf : Integrable (fun ω => pairSum H ω 0) (percolationMeasure L β))
    (hc : ∀ z A B, mFourier z θ * H ((· + z) '' A) ((· + z) '' B) = H A B) :
    (∫ ω, pairSum H ω 0 ∂percolationMeasure L β) =
      ∫ ω, markSum θ (cluster ω 0) * pairSum H ω 0 /
        ((size (cluster ω 0)).toReal : ℂ) ∂percolationMeasure L β := by
  classical
  let t (ω : Config) (x y : Site) := if y ∈ cluster ω x then
    mFourier x θ * pairSum H ω x / ((size (cluster ω x)).toReal : ℂ) else 0
  have ht (x y : Site) : Measurable fun ω => t ω x y :=
    (measurable_const.mul (hm x) |>.div (Complex.continuous_ofReal.measurable.comp
      ((measurable_size x).ennreal_toReal))).ite (measurable_mem x y) measurable_const
  have hinv (ω : Config) (z x y : Site) : t (shiftConfig z ω) (x + z) (y + z) = t ω x y := by
    have h := pairSum_shift H ω x z (mFourier (-z) θ) (fun A B => by
      rw [← hc z A B, ← mul_assoc, ← mFourier_add, neg_add_cancel, mFourier_zero, ContinuousMap.one_apply, one_mul])
    unfold t
    rw [add_mem_cluster_shiftConfig_iff]
    split_ifs
    · rw [Auxiliary2965.size_shift, h, mFourier_add, mul_assoc (mFourier x θ),
        ← mul_assoc (mFourier z θ), ← mFourier_add, add_neg_cancel, mFourier_zero,
        ContinuousMap.one_apply, one_mul]
    · rfl
  let μ := percolationMeasure L β
  have hout : (∑' y, ∫⁻ ω, ‖t ω 0 y‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun y => (ht 0 y).eNorm.aemeasurable]
    refine ne_of_lt ((lintegral_mono_ae ?_).trans_lt hf.hasFiniteIntegral)
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    let A := cluster ω 0
    have he : (fun y => ‖t ω 0 y‖ₑ) = A.indicator
        (fun _ => ‖pairSum H ω 0 / ((size A).toReal : ℂ)‖ₑ) := by
      funext y; by_cases hy : y ∈ cluster ω 0 <;> simp [t, A, hy, mFourier_zero]
    rw [he, ← _root_.tsum_subtype]
    have h0 : size A ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have htop : size A ≠ ⊤ := hω
    rw [ENNReal.tsum_set_const, ← ofReal_norm, ← ofReal_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 htop),
      ENNReal.ofReal_toReal htop, ← mul_div_assoc, mul_comm (size A) _]
    exact (ENNReal.mul_div_cancel_right h0 htop).le
  have hin : (∑' x, ∫⁻ ω, ‖t ω x 0‖ₑ ∂μ) ≠ ⊤ := by
    rw [← (Equiv.neg Site).tsum_eq]
    convert hout using 1
    refine tsum_congr fun x => ?_
    rw [← (measurePreserving_shiftConfig L β x).lintegral_comp (ht 0 x).eNorm]
    exact lintegral_congr fun ω => congrArg (fun w : ℂ => ‖w‖ₑ) (by
      change t ω (-x) 0 = t (shiftConfig x ω) 0 x
      simpa only [neg_add_cancel, zero_add] using (hinv ω x (-x) 0).symm)
  refine (integral_congr_ae ?_).trans ((Auxiliary45.complex_integral_mass_transport L β t ht hinv hout hin).trans
    (integral_congr_ae (Eventually.of_forall fun ω => ?_)))
  · filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    have := (hω 0).fintype
    rw [show (fun y => t ω 0 y) = (cluster ω 0).indicator
        (fun _ => pairSum H ω 0 / ((size (cluster ω 0)).toReal : ℂ)) by
      funext y; simp [t, Set.indicator_apply, mFourier_zero],
      ← _root_.tsum_subtype, tsum_fintype]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have he : (size (cluster ω 0)).toReal = Fintype.card (cluster ω 0) := by
      rw [size, ← Set.coe_fintypeCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
    have he' : ((Fintype.card (cluster ω 0) : ℕ) : ℂ) = ((size (cluster ω 0)).toReal : ℂ) := by exact_mod_cast he.symm
    rw [he']
    field_simp [show (((size (cluster ω 0)).toReal : ℂ)) ≠ 0 by
      exact_mod_cast (size_pos (hω 0) ⟨0, mem_cluster_self ω 0⟩).ne']
  · have he : (∑' x : cluster ω 0, mFourier (x : Site) θ * pairSum H ω 0 /
        ((size (cluster ω 0)).toReal : ℂ)) = markSum θ (cluster ω 0) * pairSum H ω 0 /
          ((size (cluster ω 0)).toReal : ℂ) := by rw [tsum_div_const, tsum_mul_right]; rfl
    refine (tsum_congr (g := (cluster ω 0).indicator (fun x => mFourier x θ *
      pairSum H ω 0 / ((size (cluster ω 0)).toReal : ℂ))) (fun x => ?_)).trans
        ((_root_.tsum_subtype _ _).symm.trans he)
    by_cases hx : x ∈ cluster ω 0
    · have hx' : 0 ∈ cluster ω x := (cluster_eq_of_mem hx).symm ▸ mem_cluster_self ω 0
      simp only [t, ite_eq_left hx', Set.indicator_of_mem hx]
      have hpair : pairSum H ω x = pairSum H ω 0 := by unfold pairSum; rw [cluster_eq_of_mem hx]
      rw [hpair, cluster_eq_of_mem hx]
    · have hx' : 0 ∉ cluster ω x := fun h => hx ((cluster_eq_of_mem h).symm ▸ mem_cluster_self ω x)
      simp [t, hx, hx']

private noncomputable def weightSplit {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (I : Parts n) (A B : Set Site) : ℂ :=
  open Classical in if A.Finite ∧ B.Finite then
    ((mergeRate L A B).toReal : ℂ) * (markProd h (I.1.erase 0) A * markProd h I.1ᶜ B) else 0

private theorem part_card {n : ℕ} (I : Parts n) : (I.1.erase 0).card + I.1ᶜ.card = n + 1 := by
  have hi := (Finset.mem_filter.mp I.2).2.1
  rw [Finset.card_erase_of_mem hi, Finset.card_compl, Fintype.card_fin]
  have hc := Finset.card_pos.mpr ⟨0, hi⟩
  have hu := Finset.card_le_univ I.1
  simp only [Fintype.card_fin] at hu
  omega

private theorem norm_weightSplit {L n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (I : Parts n) (A B : Set Site) :
    ‖weightSplit L h I A B‖ₑ ≤ mergeRate L A B * (size A + size B) ^ (n + 1) := by
  classical
  unfold weightSplit
  split_ifs with hf
  · simp only [eNorm_mul]
    have hr : ‖((mergeRate L A B).toReal : ℂ)‖ₑ ≤ mergeRate L A B := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    refine mul_le_mul' hr ((mul_le_mul' (norm_markProd h (I.1.erase 0) hf.1)
      (norm_markProd h I.1ᶜ hf.2)).trans ?_)
    rw [← part_card I, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (le_add_right le_rfl) _)
      (pow_le_pow_left' (le_add_left le_rfl) _)
  · simp

private theorem character_prod {ι : Type*} (z : Site) (h : ι → UnitAddTorus (Fin 6)) (S : Finset ι) :
    (∏ i ∈ S, mFourier z (h i)) = mFourier z (∑ i ∈ S, h i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mFourier, fourier_apply, AddCircle.toCircle_zero]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add]
    rfl
private theorem markProd_shift {ι : Type*} (z : Site) (h : ι → UnitAddTorus (Fin 6))
    (I : Finset ι) (A : Set Site) :
    markProd h I ((· + z) '' A) = (∏ i ∈ I, mFourier z (h i)) * markProd h I A := by
  unfold markProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold markSum
  change (∑' x : ↥((Equiv.addRight z) '' A), mFourier (x : Site) (h i)) = _
  rw [← ((Equiv.addRight z).image A).tsum_eq (fun x => mFourier (x : Site) (h i))]
  change (∑' x : A, mFourier ((x : Site) + z) (h i)) = _
  simp only [mFourier_add, mul_comm, tsum_mul_left]
private theorem weightSplit_shift {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (hh : ∑ i, h i = 0) (I : Parts n) (z : Site) (A B : Set Site) :
    mFourier z (h 0) * weightSplit L h I ((· + z) '' A) ((· + z) '' B) =
      weightSplit L h I A B := by
  classical
  have hfin (C : Set Site) : ((· + z) '' C).Finite ↔ C.Finite :=
    Set.finite_image_iff (add_left_injective z).injOn
  simp only [weightSplit, hfin, Auxiliary45.mergeRate_shift]
  split_ifs
  · rw [markProd_shift, markProd_shift]
    have hI := (Finset.mem_filter.mp I.2).2.1
    have hp : mFourier z (h 0) * ((∏ i ∈ I.1.erase 0, mFourier z (h i)) *
        ∏ i ∈ I.1ᶜ, mFourier z (h i)) = 1 := by
      rw [← mul_assoc, mul_comm (mFourier _ _), Finset.prod_erase_mul _ _ hI,
        ← Finset.prod_union disjoint_compl_right, sup_compl_eq_top, Finset.top_eq_univ,
        character_prod, hh]
      simp [mFourier, fourier_apply, AddCircle.toCircle_zero]
    linear_combination ( ((mergeRate L A B).toReal : ℂ) *
      markProd h (I.1.erase 0) A * markProd h I.1ᶜ B ) * hp
  · simp

private theorem split_majorant {L n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (I : Parts n)
    (ω : Config) :
    ∑' B : Others ω (cluster ω 0), ‖weightSplit L h I (cluster ω 0) B‖ₑ ≤
      ∑' a : Site, ∑' b : Site, Auxiliary818.env L (n + 1) ω a b := by
  classical
  refine (tsum_le_tsum fun B : Others ω (cluster ω 0) => norm_weightSplit (L := L) h I (cluster ω 0) B).trans ?_
  rw [Auxiliary818.sum_cluster_rows L (fun B => (size (cluster ω 0) + size B) ^ (n + 1)) ω]
  exact tsum_le_tsum fun a => tsum_le_tsum fun b => by
    by_cases ha : a ∈ cluster ω 0 <;> by_cases hb : b ∈ cluster ω 0 <;> simp [Auxiliary818.env, ha, hb]

end Auxiliary852.MarkedTransform
open Auxiliary852.MarkedTransform
open Auxiliary2965 (size)

set_option linter.unusedVariables false in
/-- The side containing label zero represents the unordered partition. The ordered pair law uses the
per-site merger bracket divided by Gχ². The intensity derivative with fixed torus frequencies is
converted to a time derivative. -/
theorem marked_transform_merger_equation_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type u) (instFintype : Fintype Λ) (instDecidableEq : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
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
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0) :
    let F := fun b : ℝ => markedTransform L b.toNNReal h hh
    let parts := (univ : Finset (Fin (n + 2))).powerset.filter
      (fun I => 0 ∈ I ∧ Iᶜ.Nonempty)
    let Site := Fin 6 → ℤ
    let side := fun I (hI : I.Nonempty) => finLift (markedClusterTest L β h I hI)
    let test := fun (I : parts) (A B : Set Site) =>
      let hp := (mem_filter.mp I.property).2
      side I.1 ⟨0, hp.1⟩ A * side (I.1)ᶜ hp.2 B
    let weight := fun (A B : Set Site) =>
      (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B
    let term := fun I : parts =>
      rootBracketComplex L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          ((weight A B).toReal : ℂ) * test I A B) / ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)
    (∀ I : parts, rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, weight A B * ‖test I A B‖ₑ) < ⊤) ∧
    volumeMoment L β (n + 3) < ⊤ ∧ 0 < flowG L β ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (β : ℝ) ∧
    HasDerivWithinAt F
      ((flowG L β * chiReal L β : ℝ) •
        ((∑ I : parts, term I) - (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * F β))
      (Set.Ici 0) (β : ℝ) := by
  classical
  intro F parts Site side test weight term
  have hM (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
      volumeMoment L b p < ⊤ :=
    volumeMoment_lt_top_of_ui p ((h_subcritical_uniform_integrability L hL b hb).2.1 p)
  let m := h_moment_generator L hL β hβ
  have hG := Auxiliary818.flowG_pos_of_normalization hβ m.2.1
  have hv := m.2.2.2.2.1
  have hc := (m.1 1 le_rfl).2.differentiableWithinAt
  rw [show (fun b : ℝ => (volumeMoment L b.toNNReal 1).toReal) = chiReal L by
    funext b; simp only [volumeMoment_one, chiReal]] at hc
  have hN := psi_hasDerivWithinAt h_merger_generator_deriv hL h
    (fun m R x ω hx hy => by
      convert ((h_box_truncation L).1 m R x ω hx).2 hy using 1
      congr 1
      funext e
      change Auxiliary818.window (Auxiliary818.boxSites m) ω e = _
      simp only [Auxiliary818.window, Auxiliary818.mem_boxSites]) (fun b hb => hM b hb _) hβ
  let U := fun I : parts => weightSplit L h I
  have hMeas (I : parts) := measurable_pairSum (U I)
    (fun A B hA => by simp [U, weightSplit, hA]) (fun A B hB => by simp [U, weightSplit, hB])
  let μ := percolationMeasure L β
  have hE := Auxiliary818.lintegral_env_lt_top hL (n + 1) hβ
  have hInt (I : parts) : Integrable (fun ω => pairSum (U I) ω 0) μ :=
    ⟨(hMeas I 0).aestronglyMeasurable, (lintegral_mono fun ω =>
      eNorm_tsum_le_tsum_eNorm.trans (split_majorant (L := L) h I ω)).trans_lt hE⟩
  have hsum : (∫ ω, gflux L h ω ∂μ) = ∑ I : parts, ∫ ω, pairSum (U I) ω 0 ∂μ := by
    rw [← integral_finsetSum _ (fun I _ => hInt I)]
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_envelope_lt_top (n + 1) hL hβ] with ω hω hEnv
    rw [gflux, show (∑ I : parts, pairSum (U I) ω 0) = ∑' B : Others ω (cluster ω 0),
        ∑ I : parts, U I (cluster ω 0) B by
      exact (Summable.tsum_finsetSum fun I _ => Summable.of_eNorm
        ((split_majorant (L := L) h I ω).trans_lt (lt_of_le_of_lt
          (tsum_le_tsum fun a => tsum_le_tsum fun b => le_mul_of_one_le_left bot_le (by norm_num))
          hEnv.lt_top)).ne).symm]
    refine tsum_congr fun B => ?_
    obtain ⟨b, hb⟩ := B.2.1
    have hbfin := hb ▸ hω b
    have hd : Disjoint (cluster ω 0) B.1 := Set.disjoint_left.2 fun x hx hxB =>
      B.2.2 (hb.symm.trans ((cluster_eq_of_mem (hb.symm ▸ hxB)).symm.trans (cluster_eq_of_mem hx)))
    rw [gain_split h (hω 0) hbfin hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [U, weightSplit, hω 0, hbfin]
  have hpiece (I : parts) (A B : Set Site) (hA : A.Finite) (hB : B.Finite)
      (ha : A.Nonempty) (hb : B.Nonempty) :
      ((weight A B).toReal : ℂ) * test I A B =
        markSum (h 0) A * U I A B / (zetaReal L β : ℂ) ^ n := by
    have hi := (Finset.mem_filter.mp I.2).2
    have hk : (I.1.card - 1) + ((I.1ᶜ).card - 1) = n := by
      have h := part_card I
      rw [Finset.card_erase_of_mem hi.1] at h
      have hj := Finset.card_pos.mpr hi.2
      omega
    have hp : markProd h I.1 A = markSum (h 0) A * markProd h (I.1.erase 0) A := by
      unfold markProd
      rw [mul_comm, Finset.prod_erase_mul _ _ hi.1]
    calc
      _ = (((size A).toReal : ℂ) * side I.1 ⟨0, hi.1⟩ A) *
          (((size B).toReal : ℂ) * side I.1ᶜ hi.2 B) * ((mergeRate L A B).toReal : ℂ) := by
        simp only [weight, test, ENNReal.toReal_mul, Complex.ofReal_mul, size]; ring
      _ = _ := by
        dsimp only [side, U]
        have hIA : I.1.Nonempty := ⟨0, hi.1⟩
        rw [side_eq L β h I.1 hIA hA (size_pos hA ha).ne',
          side_eq L β h I.1ᶜ hi.2 hB (size_pos hB hb).ne',
          div_mul_div_comm, ← pow_add, hk, hp]
        simp only [weightSplit, hA, hB, and_self, ite_true]
        ring
  have hTerm (I : parts) : term I = (∫ ω, pairSum (U I) ω 0 ∂μ) /
      ((flowG L β * chiReal L β ^ 2 * zetaReal L β ^ n : ℝ) : ℂ) := by
    rw [reroot_pair hβ _ _ (hMeas I) (hInt I) (weightSplit_shift L h hh I)]
    unfold term rootBracketComplex
    rw [show ((flowG L β * chiReal L β ^ 2 * zetaReal L β ^ n : ℝ) : ℂ) =
      (zetaReal L β : ℂ) ^ n * ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← div_div]
    apply congrArg (fun c : ℂ => c / ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ))
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    have he : (∑' B : Others ω (cluster ω 0), ((weight (cluster ω 0) B).toReal : ℂ) *
        test I (cluster ω 0) B) = (∑' B : Others ω (cluster ω 0),
          markSum (h 0) (cluster ω 0) * U I (cluster ω 0) B) / (zetaReal L β : ℂ) ^ n := by
      rw [← tsum_div_const]
      refine tsum_congr fun B => ?_
      obtain ⟨b, hb⟩ := B.2.1
      exact hpiece I _ _ (hω 0) (hb ▸ hω b) ⟨0, mem_cluster_self ω 0⟩ (hb ▸ ⟨b, mem_cluster_self ω b⟩)
    rw [he, tsum_mul_left]
    unfold pairSum size
    ring
  refine ⟨?_, hM β hβ _, hG, hv, ?_⟩
  · intro I
    let k : ℝ≥0∞ := ‖((zetaReal L β : ℂ) ^ n)⁻¹‖ₑ
    unfold rootBracket
    refine (lintegral_mono_ae (g := fun ω => k * ∑' a : Auxiliary2965.Site, ∑' b : Auxiliary2965.Site,
      Auxiliary818.env L (n + 1) ω a b) ?_).trans_lt ?_
    · filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_encard_cluster_ne_top hβ] with ω hω htop
      let A := cluster ω 0
      have h0 : size A ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
      have hmark : ‖markSum (h 0) A‖ₑ ≤ size A := by simpa [markProd] using norm_markProd h {0} (hω 0)
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine (tsum_le_tsum (g := fun B : Others ω A => k * ‖U I A B‖ₑ) fun B => ?_).trans ?_
      · obtain ⟨b, hb⟩ := B.2.1
        have hB := hb ▸ hω b
        have hW : weight A B ≠ ⊤ := ENNReal.mul_ne_top
          (ENNReal.mul_ne_top htop (ENat.toENNReal_ne_top.2 (Set.encard_ne_top_iff.mpr hB)))
          (by change mergeRate L (cluster ω 0) B ≠ ⊤
              rw [← (hω 0).coe_toFinset]; exact (Auxiliary57.mergeRate_lt_top L (hω 0).toFinset B).ne)
        have hw : ‖((weight A B).toReal : ℂ)‖ₑ = weight A B := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hW]
        rw [← hw, ← eNorm_mul, hpiece I _ _ (hω 0) hB ⟨0, mem_cluster_self ω 0⟩
          (hb ▸ ⟨b, mem_cluster_self ω b⟩), div_eq_mul_inv]
        simp only [eNorm_mul]
        refine (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hmark _) _) _).trans_eq ?_
        change ((size A * ‖U I A B‖ₑ) * k) * (size A)⁻¹ = k * ‖U I A B‖ₑ
        rw [show ((size A * ‖U I A B‖ₑ) * k) * (size A)⁻¹ =
          size A * (size A)⁻¹ * (k * ‖U I A B‖ₑ) by ac_rfl,
          ENNReal.mul_inv_cancel h0 htop, one_mul]
      · rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (split_majorant (L := L) h I ω) k
    · rw [lintegral_const_mul _ (Measurable.tsum fun a => Measurable.tsum fun b => Auxiliary818.measurable_env L _ a b)]
      exact ENNReal.mul_lt_top eNorm_lt_top hE
  · convert normalized_deriv (by simpa using hβ) hG hc hv n _ _ hN using 1
    · funext t
      have ht : (max t 0).toNNReal = t.toNNReal := by rcases le_total t 0 with h | h <;> simp [h, Real.toNNReal_of_nonpos]
      simp [F, markedTransform_eq L h hh, chiReal, zetaReal, ht]
    · simp only [F, markedTransform_eq L h hh, hTerm, ← Finset.sum_div, ← hsum, Real.toNNReal_coe, μ]

end Z6
