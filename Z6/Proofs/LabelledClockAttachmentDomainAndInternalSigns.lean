module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Combinatorics.PivotalMonotone
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Foundations.TwoPoint

/-!
# Signs of the labelled clock attachment, domain-loss and internal-opening terms

amp:spatial-section
-/

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology RealInnerProductSpace

public section

namespace Z6

namespace Auxiliary730

section ComplexSign

open scoped ComplexOrder

theorem integral_complex_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (h : ∀ a, 0 ≤ g a) : 0 ≤ ∫ a, g a ∂μ := by
  by_cases hi : Integrable g μ
  · rw [Complex.nonneg_iff]
    constructor
    · have : (∫ a, g a ∂μ).re = ∫ a, (g a).re ∂μ := (integral_re hi).symm
      rw [this]
      exact integral_nonneg fun a => ((Complex.nonneg_iff.1 (h a)).1)
    · have : (∫ a, g a ∂μ).im = ∫ a, (g a).im ∂μ := (integral_im hi).symm
      rw [this]
      have h0 : (fun a => (g a).im) = fun _ => (0 : ℝ) := by
        funext a; exact ((Complex.nonneg_iff.1 (h a)).2).symm
      rw [h0]; simp
  · rw [integral_undef hi]

theorem div_ofReal_nonneg {z : ℂ} (hz : 0 ≤ z) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ z / (r : ℂ) := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact mul_nonneg hz (Complex.zero_le_real.2 (inv_nonneg.2 hr))

theorem rootBracketComplex_nonneg (L : ℕ) (β : ℝ≥0)
    (G : (Bond → Bool) → Set (Fin 6 → ℤ) → ℂ) (hG : ∀ ω, 0 ≤ G ω (cluster ω 0)) :
    0 ≤ rootBracketComplex L β G :=
  integral_complex_nonneg fun ω => div_ofReal_nonneg (hG ω) _ ENNReal.toReal_nonneg

theorem complex_nonneg_of_nonneg {r : ℝ} (h : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.zero_le_real.2 h

theorem re_nonneg_of_nonneg {z : ℂ} (h : 0 ≤ z) : 0 ≤ z.re := (Complex.nonneg_iff.1 h).1

theorem interaction_ofReal_nonneg (L : ℕ) (z : Fin 6 → ℤ) : 0 ≤ (interaction L z : ℂ) :=
  Complex.zero_le_real.2 (Bridge.interaction_nonneg L z)

theorem finLift_nonneg {G : Finset (Fin 6 → ℤ) → ℂ} (hG : ∀ F, 0 ≤ G F) (K : Set (Fin 6 → ℤ)) :
    0 ≤ finLift G K := by
  unfold finLift
  split_ifs
  · exact hG _
  · exact le_rfl

theorem closeAt_anti {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (ω : Bond → Bool) :
    closeAt V ω ≤ closeAt U ω := by
  classical
  intro e
  by_cases h2 : ∃ a ∈ U, a ∈ e.1
  · have h1 : ∃ a ∈ V, a ∈ e.1 := by obtain ⟨a, ha, hae⟩ := h2; exact ⟨a, h ha, hae⟩
    simp only [closeAt, h1, h2, ite_true]
    exact le_rfl
  · by_cases h1 : ∃ a ∈ V, a ∈ e.1
    · simp only [closeAt, h1, h2, ite_true, ite_false]
      exact Bool.false_le _
    · simp only [closeAt, h1, h2, ite_false]
      exact le_rfl

theorem clusterOff_mono {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (ω : Bond → Bool)
    (x : Fin 6 → ℤ) : clusterOff V ω x ⊆ clusterOff U ω x := by
  intro y hy
  obtain ⟨hxV, hy⟩ := hy
  exact ⟨fun hx => hxV (h hx), cluster_mono (closeAt_anti h ω) x hy⟩

theorem twoPointOff_anti (L : ℕ) (β : ℝ≥0) {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V)
    (y y' : Fin 6 → ℤ) : twoPointOff L β V y y' ≤ twoPointOff L β U y y' :=
  measure_mono fun ω hω => clusterOff_mono h ω y hω

theorem twoPointOff_ne_top (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)) (y y' : Fin 6 → ℤ) :
    twoPointOff L β U y y' ≠ ⊤ :=
  measure_ne_top _ _

theorem labelledRootAttachment_nonneg (L : ℕ) (β : ℝ≥0) (F : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) (x y : {v : Fin 6 → ℤ // v ∉ F}) (f : (Fin 6 → ℤ) → ℂ)
    (hf : ∀ z, 0 ≤ f z) : 0 ≤ labelledRootAttachment L β F ω x y f := by
  unfold labelledRootAttachment
  refine finLift_nonneg (fun A => tsum_nonneg fun C => mul_nonneg (Complex.zero_le_real.2
    ENNReal.toReal_nonneg) (finLift_nonneg (fun B => Finset.sum_nonneg fun w _ =>
      tsum_nonneg fun y' => mul_nonneg (hf _) (Complex.zero_le_real.2 (sub_nonneg.2 ?_))) _)) _
  exact ENNReal.toReal_mono (twoPointOff_ne_top L β F y y')
    (twoPointOff_anti L β Finset.subset_union_left y y')

theorem labelledAttachmentX_nonneg (L : ℕ) (β : ℝ≥0) (f : (Fin 6 → ℤ) → ℂ) (φ : ℕ → ℂ)
    (hf : ∀ z, 0 ≤ f z) (hφ : ∀ n, 0 ≤ φ n) : 0 ≤ labelledAttachmentX L β f φ := by
  unfold labelledAttachmentX
  refine rootBracketComplex_nonneg L β _ fun ω => finLift_nonneg (fun F => ?_) _
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => mul_nonneg (hφ _) ?_
  refine tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
    (mul_nonneg (interaction_ofReal_nonneg L _) (interaction_ofReal_nonneg L _)) ?_
  exact integral_complex_nonneg fun ω' => labelledRootAttachment_nonneg L β F ω' x y f hf

theorem tsum_real_eq_toReal {ι : Type*} (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑' i, g i = (∑' i, ENNReal.ofReal (g i)).toReal := by
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun i => (ENNReal.toReal_ofReal (hg i)).symm

theorem tsum2_real_eq_toReal {ι κ : Type*} (g : ι → κ → ℝ) (hg : ∀ i j, 0 ≤ g i j)
    (hfin : (∑' i, ∑' j, ENNReal.ofReal (g i j)) ≠ ⊤) :
    ∑' i, ∑' j, g i j = (∑' i, ∑' j, ENNReal.ofReal (g i j)).toReal := by
  rw [ENNReal.tsum_toReal_eq fun i => ne_top_of_le_ne_top hfin (le_tsum _ i)]
  exact tsum_congr fun i => tsum_real_eq_toReal (g i) (hg i)

theorem vertexMass_toReal (L : ℕ) (β : ℝ≥0) (f : (Fin 6 → ℤ) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (U : Finset (Fin 6 → ℤ)) (hvd : ∀ u z v y, 0 ≤ vertexDeficit L β U u z v y) (x y : Fin 6 → ℤ)
    (hvm : (∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
      ENNReal.ofReal (f (y' - x') * vertexDeficit L β U x x' y y')) < ⊤) :
    (∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
        ((f (y' - x') : ℂ) * (vertexDeficit L β U x x' y y' : ℂ))) =
      (((∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
        ENNReal.ofReal (f (y' - x') * vertexDeficit L β U x x' y y')).toReal : ℝ) : ℂ) := by
  have h1 : ∀ x' y' : Fin 6 → ℤ, ((f (y' - x') : ℂ) * (vertexDeficit L β U x x' y y' : ℂ)) =
      ((f (y' - x') * vertexDeficit L β U x x' y y' : ℝ) : ℂ) := fun _ _ => by push_cast; rfl
  simp_rw [h1]
  rw [← tsum2_real_eq_toReal _ (fun x' y' => mul_nonneg (hf _) (hvd _ _ _ _)) hvm.ne]
  simp_rw [← Complex.ofReal_tsum]

theorem contact_ne_top (L : ℕ) (U : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ)
    (vm : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (hvm : ∀ x y, vm x y ≠ ⊤) :
    (∑' x : {z : Fin 6 → ℤ // z ∉ U}, ∑' y : {z : Fin 6 → ℤ // z ∉ U},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) * vm x y) ≠ ⊤ := by
  set box : Finset (Fin 6 → ℤ) := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
  set t : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (interaction L (x - b) * interaction L (y - c)) * vm x y with ht
  have hsub : (∑' x : {z : Fin 6 → ℤ // z ∉ U}, ∑' y : {z : Fin 6 → ℤ // z ∉ U},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) * vm x y) ≤
      ∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ, t x y := by
    calc _ ≤ ∑' x : {z : Fin 6 → ℤ // z ∉ U}, ∑' y : Fin 6 → ℤ, t x.val y :=
          tsum_le_tsum fun x => tsum_comp_le_tsum_of_injective
            Subtype.val_injective (fun y => t x.val y)
      _ ≤ _ := tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun x => ∑' y : Fin 6 → ℤ, t x y)
  refine ne_top_of_le_ne_top ?_ hsub
  have hx0 : ∀ x ∉ box.image (fun z => z + b), ∀ y, t x y = 0 := by
    intro x hx y
    have : interaction L (x - b) = 0 := by
      refine Bridge.interaction_eq_zero_of_notMem L _ fun h => hx ?_
      exact Finset.mem_image.2 ⟨x - b, h, by simp⟩
    simp [ht, this]
  have hy0 : ∀ x, ∀ y ∉ box.image (fun z => z + c), t x y = 0 := by
    intro x y hy
    have : interaction L (y - c) = 0 := by
      refine Bridge.interaction_eq_zero_of_notMem L _ fun h => hy ?_
      exact Finset.mem_image.2 ⟨y - c, h, by simp⟩
    simp [ht, this]
  rw [tsum_eq_sum (s := box.image (fun z => z + b)) fun x hx => by simp [hx0 x hx]]
  refine ENNReal.sum_ne_top.2 fun x _ => ?_
  rw [tsum_eq_sum (s := box.image (fun z => z + c)) fun y hy => hy0 x y hy]
  exact ENNReal.sum_ne_top.2 fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvm x y)

theorem contracted_eq (L : ℕ) (β : ℝ≥0) (f : (Fin 6 → ℤ) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (U : Finset (Fin 6 → ℤ)) (hvd : ∀ u z v y, 0 ≤ vertexDeficit L β U u z v y)
    (hvm : ∀ x y : Fin 6 → ℤ, (∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
      ENNReal.ofReal (f (y' - x') * vertexDeficit L β U x x' y y')) < ⊤) (b c : Fin 6 → ℤ) :
    (∑' x : {v : Fin 6 → ℤ // v ∉ U}, ∑' y : {v : Fin 6 → ℤ // v ∉ U},
      (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
        ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
          ((f (y' - x') : ℂ) * (vertexDeficit L β U x x' y y' : ℂ))) =
      (((∑' x : {z : Fin 6 → ℤ // z ∉ U}, ∑' y : {z : Fin 6 → ℤ // z ∉ U},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          (∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
            ENNReal.ofReal (f (y' - x') * vertexDeficit L β U x.val x' y.val y'))).toReal : ℝ) : ℂ) := by
  set vm : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun x y => ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
    ENNReal.ofReal (f (y' - x') * vertexDeficit L β U x x' y y') with hvmdef
  have hne : ∀ x y, vm x y ≠ ⊤ := fun x y => (hvm x y).ne
  have h1 : ∀ x y : {z : Fin 6 → ℤ // z ∉ U},
      (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
        ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
          ((f (y' - x') : ℂ) * (vertexDeficit L β U x x' y y' : ℂ)) =
      ((interaction L ((x : Fin 6 → ℤ) - b) * interaction L ((y : Fin 6 → ℤ) - c) *
        (vm x y).toReal : ℝ) : ℂ) := by
    intro x y
    rw [vertexMass_toReal L β f hf U hvd x y (hvm x y)]
    push_cast; rfl
  rw [tsum_congr fun x => tsum_congr fun y => h1 x y]
  have hg : ∀ x y : {z : Fin 6 → ℤ // z ∉ U},
      0 ≤ interaction L ((x : Fin 6 → ℤ) - b) * interaction L ((y : Fin 6 → ℤ) - c) *
        (vm x y).toReal := fun x y => mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _)
          (Bridge.interaction_nonneg L _)) ENNReal.toReal_nonneg
  have hof : ∀ x y : {z : Fin 6 → ℤ // z ∉ U},
      ENNReal.ofReal (interaction L ((x : Fin 6 → ℤ) - b) * interaction L ((y : Fin 6 → ℤ) - c) *
        (vm x y).toReal) =
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) * vm x y := by
    intro x y
    rw [ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg L _)
      (Bridge.interaction_nonneg L _)), ENNReal.ofReal_toReal (hne x y)]
  have hfin := contact_ne_top L U b c vm hne
  have : (∑' x : {v : Fin 6 → ℤ // v ∉ U}, ∑' y : {v : Fin 6 → ℤ // v ∉ U},
      (((interaction L ((x : Fin 6 → ℤ) - b) * interaction L ((y : Fin 6 → ℤ) - c) *
        (vm x y).toReal : ℝ)) : ℂ)) = (((∑' x : {v : Fin 6 → ℤ // v ∉ U},
        ∑' y : {v : Fin 6 → ℤ // v ∉ U}, (interaction L ((x : Fin 6 → ℤ) - b) *
          interaction L ((y : Fin 6 → ℤ) - c) * (vm x y).toReal : ℝ) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun x => (Complex.ofReal_tsum _).symm
  rw [this]
  congr 1
  rw [tsum2_real_eq_toReal _ hg (by simpa only [hof] using hfin)]
  simp only [hof]
  rfl

theorem contact_anti {L : ℕ} {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (b c : Fin 6 → ℤ)
    (vmU vmV : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (hvm : ∀ x y, vmV x y ≤ vmU x y) :
    (∑' x : {z : Fin 6 → ℤ // z ∉ V}, ∑' y : {z : Fin 6 → ℤ // z ∉ V},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) * vmV x y) ≤
    ∑' x : {z : Fin 6 → ℤ // z ∉ U}, ∑' y : {z : Fin 6 → ℤ // z ∉ U},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) * vmU x y := by
  let ι : {z : Fin 6 → ℤ // z ∉ V} → {z : Fin 6 → ℤ // z ∉ U} :=
    fun x => ⟨x.val, fun hx => x.2 (h hx)⟩
  have hι : Function.Injective ι := fun x y hxy => Subtype.ext (show x.val = y.val from congrArg (fun z : {z : Fin 6 → ℤ // z ∉ U} => z.val) hxy)
  calc _ ≤ ∑' x : {z : Fin 6 → ℤ // z ∉ V}, ∑' y : {z : Fin 6 → ℤ // z ∉ U},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) * vmU x y := by
        refine tsum_le_tsum fun x => ?_
        refine le_trans (tsum_le_tsum fun y => mul_le_mul' le_rfl (hvm _ _)) ?_
        exact tsum_comp_le_tsum_of_injective hι
          (fun y : {z : Fin 6 → ℤ // z ∉ U} =>
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              vmU x.val y.val)
    _ ≤ _ := tsum_comp_le_tsum_of_injective hι
        (fun x : {z : Fin 6 → ℤ // z ∉ U} => ∑' y : {z : Fin 6 → ℤ // z ∉ U},
          ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
            vmU x.val y.val)

theorem bondRate_nonneg (L : ℕ) (e : Bond) : 0 ≤ bondRate L e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [bondRate, Sym2.lift_mk]
    exact Bridge.interaction_nonneg L _

theorem le_update_true (ω : Bond → Bool) (e : Bond) : ω ≤ Function.update ω e true := by
  intro x
  by_cases hx : x = e
  · subst hx
    simp
  · simp [Function.update_of_ne hx]

theorem labelledDomainLoss_re_nonneg (L : ℕ) (β : ℝ≥0) (f : (Fin 6 → ℤ) → ℝ) (φ : ℕ → ℝ)
    (hf : ∀ z, 0 ≤ f z) (hφ : ∀ n, 0 ≤ φ n)
    (hvd : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y)
    (hvdm : ∀ U V : Finset (Fin 6 → ℤ), U ⊆ V → ∀ u z v y,
      vertexDeficit L β V u z v y ≤ vertexDeficit L β U u z v y)
    (hvm : ∀ (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ), (∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
      ENNReal.ofReal (f (y' - x') * vertexDeficit L β U x x' y y')) < ⊤) :
    0 ≤ (labelledDomainLoss L β (fun z => (f z : ℂ)) (fun n => (φ n : ℂ))).re := by
  have key : ∀ (F A : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ),
      0 ≤ (∑' x : {v : Fin 6 → ℤ // v ∉ F}, ∑' y : {v : Fin 6 → ℤ // v ∉ F},
        (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
          ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
            ((f (y' - x') : ℂ) * (vertexDeficit L β F x x' y y' : ℂ))) -
        (∑' x : {v : Fin 6 → ℤ // v ∉ F ∪ A}, ∑' y : {v : Fin 6 → ℤ // v ∉ F ∪ A},
        (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
          ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
            ((f (y' - x') : ℂ) * (vertexDeficit L β (F ∪ A) x x' y y' : ℂ))) := by
    intro F A b c
    rw [sub_nonneg, contracted_eq L β f hf F (hvd F) (hvm F) b c,
      contracted_eq L β f hf (F ∪ A) (hvd (F ∪ A)) (hvm (F ∪ A)) b c, Complex.real_le_real]
    have hne := contact_ne_top L F b c (fun x y => ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
      ENNReal.ofReal (f (y' - x') * vertexDeficit L β F x x' y y'))
      (fun x y => (hvm F x y).ne)
    refine ENNReal.toReal_mono hne (contact_anti Finset.subset_union_left b c
      (fun x y => ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
        ENNReal.ofReal (f (y' - x') * vertexDeficit L β F x x' y y'))
      (fun x y => ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
        ENNReal.ofReal (f (y' - x') * vertexDeficit L β (F ∪ A) x x' y y')) fun x y => ?_)
    refine tsum_le_tsum fun x' => tsum_le_tsum fun y' => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (hvdm F (F ∪ A) Finset.subset_union_left _ _ _ _) (hf _)
  unfold labelledDomainLoss
  dsimp only
  have hnn : 0 ≤ rootBracketComplex L β fun ω => finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, (φ (pivotalDist ω b c) : ℂ) *
        ∫ ω', (∑' C : clustersOff F ω', ((mergeRate L F C).toReal : ℂ) *
          finLift (fun A => (∑' x : {v : Fin 6 → ℤ // v ∉ F}, ∑' y : {v : Fin 6 → ℤ // v ∉ F},
        (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
          ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
            ((f (y' - x') : ℂ) * (vertexDeficit L β F x x' y y' : ℂ))) -
        (∑' x : {v : Fin 6 → ℤ // v ∉ F ∪ A}, ∑' y : {v : Fin 6 → ℤ // v ∉ F ∪ A},
        (interaction L ((x : Fin 6 → ℤ) - b) : ℂ) * (interaction L ((y : Fin 6 → ℤ) - c) : ℂ) *
          ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
            ((f (y' - x') : ℂ) * (vertexDeficit L β (F ∪ A) x x' y y' : ℂ)))) C)
          ∂percolationMeasure L β := by
    refine rootBracketComplex_nonneg L β _ fun ω => finLift_nonneg (fun F => ?_) _
    refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => mul_nonneg
      (Complex.zero_le_real.2 (hφ _)) ?_
    refine integral_complex_nonneg fun ω' => tsum_nonneg fun C => mul_nonneg
      (Complex.zero_le_real.2 ENNReal.toReal_nonneg) ?_
    exact finLift_nonneg (fun A => key F A b c) C
  exact (Complex.nonneg_iff.1 hnn).1

theorem labelledInternalOpening_re_nonneg (L : ℕ) (β : ℝ≥0) (f : (Fin 6 → ℤ) → ℝ) (φ : ℕ → ℝ)
    (hf : ∀ z, 0 ≤ f z) (hφ : Antitone φ)
    (hvd : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y) :
    0 ≤ (labelledInternalOpening L β (fun z => (f z : ℂ)) (fun n => (φ n : ℂ))).re := by
  unfold labelledInternalOpening
  refine (Complex.nonneg_iff.1 (rootBracketComplex_nonneg L β _ fun ω => ?_)).1
  unfold finLift
  split_ifs with hfin
  · refine Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun c hc => mul_nonneg ?_ ?_
    · have hb' : b ∈ cluster ω 0 := (Set.Finite.mem_toFinset hfin).1 hb
      have hc' : c ∈ cluster ω 0 := (Set.Finite.mem_toFinset hfin).1 hc
      have hbc : c ∈ cluster ω b := by rw [cluster_eq_of_mem hb']; exact hc'
      refine tsum_nonneg fun e => mul_nonneg (Complex.zero_le_real.2 (bondRate_nonneg L _)) ?_
      rw [sub_nonneg, Complex.real_le_real]
      exact hφ (pivotalDist_antitone (le_update_true ω e.1) hbc)
    · exact tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
        (mul_nonneg (interaction_ofReal_nonneg L _) (interaction_ofReal_nonneg L _))
        (tsum_nonneg fun x' => tsum_nonneg fun y' => mul_nonneg
          (Complex.zero_le_real.2 (hf _)) (Complex.zero_le_real.2 (hvd _ _ _ _ _)))
  · exact le_rfl

end ComplexSign

end Auxiliary730

theorem labelled_clock_attachment_domain_and_internal_signs_of_inputs
    (h_exterior_deficits_nonneg_and_domain_order :
      ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (U U' : Finset (Fin 6 → ℤ)) (_hUU' : U ⊆ U'),
      let μ := percolationMeasure L β
      (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
        let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
          ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
        offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
        0 ≤ offDeficit L β U' p q u v ∧
        offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
        offDeficit L β U p q u v ≤ common.toReal) ∧
      ∀ u z v y : Fin 6 → ℤ,
        0 ≤ vertexDeficit L β U' u z v y ∧
        vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
        vertexDeficit L β U u z v y ≤
          (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
            y ∈ clusterOff U ω u}).toReal)
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : (Fin 6 → ℤ) → ℝ) (φ : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) (hφ : ∀ n, 0 ≤ φ n) :
    let μ := percolationMeasure L β
    let vertexMass (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (weight : (Fin 6 → ℤ) → ℝ) :
        ℝ≥0∞ :=
      ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
        ENNReal.ofReal (weight (y' - x') * vertexDeficit L β U x x' y y')
    let contact (U : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ) (weight : (Fin 6 → ℤ) → ℝ) :
        ℝ≥0∞ :=
      ∑' x : {z : Fin 6 → ℤ // z ∉ U}, ∑' y : {z : Fin 6 → ℤ // z ∉ U},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          vertexMass U x y weight
    let attach (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
        (x y : {z : Fin 6 → ℤ // z ∉ F}) (weight : (Fin 6 → ℤ) → ℝ) : ℝ≥0∞ :=
      let A := clusterOff F ω x
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clustersOff F ω ∧ C ≠ A},
        mergeRate L A C * ∑' w : C.val, ∑' y' : Fin 6 → ℤ,
          ENNReal.ofReal (weight (y' - w.val)) * twoPointOff L β F y y'
    let attachMass (weight : (Fin 6 → ℤ) → ℝ) :=
      rootBracket L β (fun ω A => finLift (fun F =>
        ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (φ (pivotalDist ω b c)) *
          ∑' x : {z : Fin 6 → ℤ // z ∉ F}, ∑' y : {z : Fin 6 → ℤ // z ∉ F},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              ∫⁻ ω', attach F ω' x y weight ∂μ) A)
    let lossMass := rootBracket L β (fun ω A => finLift (fun F =>
      ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (φ (pivotalDist ω b c)) *
        ∫⁻ ω', ∑' C : clustersOff F ω',
          mergeRate L F C * finLift (fun D => contact F b c f + contact (F ∪ D) b c f) C ∂μ) A)
    let openingMass := rootBracket L β (fun ω A => finLift (fun F =>
      ∑ b ∈ F, ∑ c ∈ F, contact F b c f *
        ∑' e : {e : Bond // ω e = false ∧ ∀ z ∈ e.1, z ∈ F},
          ENNReal.ofReal (bondRate L e *
            |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)|)) A)
    (∀ U x y, vertexMass U x y f < ⊤) →
    attachMass f < ⊤ → attachMass (fun z => f (-z)) < ⊤ → lossMass < ⊤ →
    let F : (Fin 6 → ℤ) → ℂ := fun z => (f z : ℂ)
    let Φ : ℕ → ℂ := fun n => (φ n : ℂ)
    0 ≤ (labelledAttachmentX L β F Φ).re ∧
    0 ≤ (labelledAttachmentY L β F Φ).re ∧
    0 ≤ (labelledDomainLoss L β F Φ).re ∧
    (Antitone φ → openingMass < ⊤ → 0 ≤ (labelledInternalOpening L β F Φ).re) := by
  intro μ vertexMass contact attach attachMass lossMass openingMass hvm _hA _hA' _hL F Φ
  have hvd : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y := fun U u z v y =>
    ((h_exterior_deficits_nonneg_and_domain_order L β hβ U U (subset_refl U)).2 u z v y).1
  have hvdm : ∀ U V : Finset (Fin 6 → ℤ), U ⊆ V → ∀ u z v y,
      vertexDeficit L β V u z v y ≤ vertexDeficit L β U u z v y := fun U V hUV u z v y =>
    ((h_exterior_deficits_nonneg_and_domain_order L β hβ U V hUV).2 u z v y).2.1
  refine ⟨?_, ?_, ?_, fun hanti _ => ?_⟩
  · exact Auxiliary730.re_nonneg_of_nonneg (Auxiliary730.labelledAttachmentX_nonneg L β F Φ
      (fun z => Auxiliary730.complex_nonneg_of_nonneg (hf z))
      (fun n => Auxiliary730.complex_nonneg_of_nonneg (hφ n)))
  · exact Auxiliary730.re_nonneg_of_nonneg (Auxiliary730.labelledAttachmentX_nonneg L β (fun z => F (-z)) Φ
      (fun z => Auxiliary730.complex_nonneg_of_nonneg (hf (-z)))
      (fun n => Auxiliary730.complex_nonneg_of_nonneg (hφ n)))
  · exact Auxiliary730.labelledDomainLoss_re_nonneg L β f φ hf hφ hvd hvdm hvm
  · exact Auxiliary730.labelledInternalOpening_re_nonneg L β f φ hf hanti hvd

end Z6

end
