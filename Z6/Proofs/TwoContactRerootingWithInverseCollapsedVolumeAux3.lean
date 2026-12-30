module

public import Mathlib
public import Z6.Defs.Sec2
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Bridge.Moments
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2

/-! The exterior sum `∑_(A ∈ clustersOff F ω) w(A)` is a site sum, hence a measurable function of the
configuration with every bond touching `F` closed. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace Z6.Auxiliary538

/-- The site-sum form of the exterior sum off `F`. -/
noncomputable def gg (F : Finset (Fin 6 → ℤ)) (w : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' y : Fin 6 → ℤ, open Classical in
    if (∀ a ∈ F, cluster (closeAt F ω) y ≠ {a}) then
      w (cluster (closeAt F ω) y) / ((cluster (closeAt F ω) y).encard : ℝ≥0∞) else 0

theorem cluster_closeAt_of_mem {F : Finset (Fin 6 → ℤ)} {x : Fin 6 → ℤ} (hx : x ∈ F)
    (ω : Bond → Bool) : cluster (closeAt F ω) x = {x} := by
  classical
  ext y
  constructor
  · intro hy
    have hy' : Relation.ReflTransGen (fun a b => ∃ h : a ≠ b,
        closeAt F ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) x y := hy
    have : y = x := by
      induction hy' with
      | refl => rfl
      | @tail u w hpre hbc ih =>
        obtain ⟨hne, hb⟩ := hbc
        exfalso
        have hux : u = x := ih hpre
        have hm : meets F ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
          ⟨x, hx, by rw [← hux]; exact Sym2.mem_mk_left u w⟩
        rw [closeAt_apply] at hb
        simp only [hm, ite_true] at hb
        exact absurd hb (by simp)
    exact this
  · intro hy
    rw [Set.mem_singleton_iff.1 hy]
    exact mem_cluster_self _ x

theorem clustersOff_eq_pred (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    clustersOff F ω = {C | C ∈ clusters (closeAt F ω) ∧ ∀ a ∈ F, C ≠ {a}} := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, fun a ha heq => hx ?_⟩
    have : x ∈ cluster (closeAt F ω) x := mem_cluster_self _ x
    rw [heq] at this
    rw [Set.mem_singleton_iff.1 this]
    exact ha
  · rintro ⟨⟨x, rfl⟩, hP⟩
    refine ⟨x, fun hx => hP x hx ?_, rfl⟩
    exact cluster_closeAt_of_mem hx ω

theorem sum_clustersOff_eq_gg (F : Finset (Fin 6 → ℤ)) (w : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) (hfin : ∀ y, (cluster (closeAt F ω) y).Finite) :
    (∑' A : clustersOff F ω, w A.1) = gg F w ω := by
  classical
  have h1 := tsum_sites_pred (closeAt F ω) hfin (fun C => ∀ a ∈ F, C ≠ {a}) w
  have h2 : (∑' A : clustersOff F ω, w A.1) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters (closeAt F ω) ∧ ∀ a ∈ F, C ≠ {a}}, w C.1 :=
    tsum_congr_set_coe w (clustersOff_eq_pred F ω)
  refine h2.trans (h1.symm.trans ?_)
  unfold gg
  refine tsum_congr fun y => ?_
  by_cases hP : ∀ a ∈ F, cluster (closeAt F ω) y ≠ {a}
  · simp
  · simp [hP]

theorem closeAt_closeAt (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    closeAt F (closeAt F ω) = closeAt F ω := by
  funext e
  simp only [closeAt_apply]
  by_cases hm : meets F e <;> simp [hm]

theorem gg_closeAt (F : Finset (Fin 6 → ℤ)) (w : Set (Fin 6 → ℤ) → ℝ≥0∞) (ω : Bond → Bool) :
    gg F w (closeAt F ω) = gg F w ω := by
  simp only [gg, closeAt_closeAt]

theorem measurable_cluster_closeAt (F : Finset (Fin 6 → ℤ)) (y : Fin 6 → ℤ) :
    Measurable fun ω => cluster (closeAt F ω) y :=
  (Bridge.measurable_cluster y).comp (measurable_closeAt F)

theorem measurable_gg (F : Finset (Fin 6 → ℤ)) {w : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (hw : Measurable w) : Measurable (gg F w) := by
  classical
  refine Measurable.tsum fun y => ?_
  have hP : MeasurableSet {C : Set (Fin 6 → ℤ) | ∀ a ∈ F, C ≠ {a}} := by
    have : {C : Set (Fin 6 → ℤ) | ∀ a ∈ F, C ≠ {a}} = ⋂ a ∈ F, {C | C ≠ {a}} := by
      ext C
      simp
    rw [this]
    exact Finset.measurableSet_biInter F fun a _ => (measurableSet_singleton _).compl
  have hψ : Measurable fun C : Set (Fin 6 → ℤ) =>
      if (∀ a ∈ F, C ≠ {a}) then w C / (C.encard : ℝ≥0∞) else 0 :=
    Measurable.ite hP (hw.div Bridge.measurable_coe_encard) measurable_const
  exact hψ.comp (measurable_cluster_closeAt F y)

theorem cluster_closeAt_subset (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) (y : Fin 6 → ℤ) :
    cluster (closeAt F ω) y ⊆ cluster ω y := by
  classical
  intro z hz
  have hz0 : Relation.ReflTransGen (fun a b => ∃ h : a ≠ b,
      closeAt F ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) y z := hz
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hz0
  obtain ⟨hne, hb⟩ := hab
  refine ⟨hne, ?_⟩
  rw [closeAt_apply] at hb
  by_cases hm : meets F ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
  · simp only [hm, ite_true] at hb
    exact absurd hb (by simp)
  · simpa only [hm, ite_false] using hb

theorem ae_eq_tsum_indicator_of_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Ψ : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (P : Finset (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞)
    (h : ∀ (ω : Bond → Bool) (Fs : Finset (Fin 6 → ℤ)), cluster ω 0 = (Fs : Set (Fin 6 → ℤ)) →
      (∀ y, (cluster ω y).Finite) → Ψ ω (Fs : Set (Fin 6 → ℤ)) = P Fs ω) :
    (fun ω => Ψ ω (cluster ω 0)) =ᵐ[percolationMeasure L β] fun ω =>
      ∑' Fs : Finset (Fin 6 → ℤ),
        {ω' : Bond → Bool | cluster ω' 0 = (Fs : Set (Fin 6 → ℤ))}.indicator (P Fs) ω := by
  classical
  filter_upwards [ae_all_cluster_finite hβ] with ω hω
  have hc : cluster ω 0 = ((hω 0).toFinset : Set (Fin 6 → ℤ)) := by
    rw [Set.Finite.coe_toFinset]
  rw [tsum_eq_single (hω 0).toFinset]
  · rw [Set.indicator_of_mem (by exact hc), ← h ω _ hc hω]
    exact congrArg (Ψ ω) hc
  · intro Fs hFs
    refine Set.indicator_of_notMem (fun h' => hFs ?_) _
    have : cluster ω 0 = (Fs : Set (Fin 6 → ℤ)) := h'
    rw [← Finset.coe_inj, ← hc, this]

end Z6.Auxiliary538

end
