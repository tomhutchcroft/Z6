module

public import Z6.External.Russo
public import Z6.Foundations.TwoPoint
import Z6.Evolution.GeneratorAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Model.Monotonicity
import Z6.Foundations.TreeGraphBounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiating susceptibility for switching

For the sum over sites in the switching proof, BK bounds the closed-pivotal derivative by a
convolution of two connection functions with the interaction. A larger subcritical intensity gives
one summable majorant on an open interval.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

public section

namespace Z6.Auxiliary43

private abbrev Site := Fin 6 → ℤ

private theorem connection_witness {ω : Bond → Bool} {u v : Site}
    (h : v ∈ cluster ω u) :
    ∃ F : Finset Bond, (∀ e ∈ F, ω e = true) ∧
      (∀ e ∈ F, ∀ z ∈ e.1, z ∈ cluster ω u) ∧
      (∀ η : Bond → Bool, (∀ e ∈ F, η e = true) → v ∈ cluster η u) := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, by simp, fun _ _ => Relation.ReflTransGen.refl⟩
  | @tail a b hua hab ih =>
    obtain ⟨F, hopen, hend, hforce⟩ := ih
    obtain ⟨hne, hab⟩ := hab
    let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    refine ⟨insert e F, ?_, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hab
      · exact hopen f hf
    · intro f hf z hz
      rcases Finset.mem_insert.mp hf with rfl | hf
      · change z ∈ s(a, b) at hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hua
        · exact hua.tail ⟨hne, hab⟩
      · exact hend f hf z hz
    · intro η hη
      exact (hforce η fun f hf => hη f (Finset.mem_insert_of_mem hf)).tail
        ⟨hne, hη e (Finset.mem_insert_self e F)⟩

private theorem disjoint_connections {ω : Bond → Bool} {a b x : Site}
    (hx : x ∉ cluster ω 0) (ha : a ∈ cluster ω 0) (hb : x ∈ cluster ω b) :
    ω ∈ DisjointOccurrence {η | a ∈ cluster η 0} {η | x ∈ cluster η b} := by
  obtain ⟨F, hF, hFe, hFa⟩ := connection_witness ha
  obtain ⟨H, hH, hHe, hHx⟩ := connection_witness hb
  refine ⟨F, H, Finset.disjoint_left.mpr ?_, hF, hH, hFa, hHx⟩
  intro e heF heH
  let z := e.1.out.1
  have hz : z ∈ e.1 := Sym2.out_fst_mem e.1
  have heq := (cluster_eq_of_mem (hHe e heH z hz)).symm.trans
    (cluster_eq_of_mem (hFe e heF z hz))
  exact hx (heq ▸ hb)

private theorem closed_pivotal_bk (L : ℕ) (β : ℝ≥0) (x a b : Site)
    (hab : ¬ (s(a, b)).IsDiag) :
    percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} ⟨s(a, b), hab⟩ ∩
        {ω | ω ⟨s(a, b), hab⟩ = false}) ≤
      twoPoint L β a * twoPoint L β (x - b) + twoPoint L β b * twoPoint L β (x - a) := by
  classical
  let A (u v : Site) : Set (Bond → Bool) := {ω | v ∈ cluster ω u}
  let D (u v : Site) := DisjointOccurrence (A 0 u) (A v x)
  let e : Bond := ⟨s(a, b), hab⟩
  have hsub : PivotalEvent (A 0 x) e ∩ {ω | ω e = false} ⊆ D a b ∪ D b a := by
    rintro ω ⟨hp, he⟩
    change ω e = false at he
    have hclosed : Function.update ω e false = ω := by
      funext f
      by_cases hf : f = e <;> simp [hf, he]
    have hx : x ∉ cluster ω 0 := by
      have h := hp.2
      rwa [hclosed] at h
    have hopen := (Auxiliary27.components_iff (Function.update ω e true) 0 x).2 hp.1
    have hforce : PercLib.Probability.FiniteProfile.force e true ω =
        Function.update ω e true := by
      funext f
      by_cases hf : f = e <;> simp [PercLib.Probability.FiniteProfile.force, hf, Function.update_of_ne]
    rw [← hforce] at hopen
    rw [Auxiliary27.components_force, Auxiliary27.merge_iff] at hopen
    have hcluster (u v : Site) : Auxiliary27.components ω u v ↔ v ∈ cluster ω u :=
      Auxiliary27.components_iff ω u v
    simp only [hcluster] at hopen
    rcases hopen with hx' | ⟨ha | hb, hxa | hxb⟩
    · exact (hx hx').elim
    · exact (hx (cluster_eq_of_mem ha ▸ (mem_cluster_comm ω x a).1 hxa)).elim
    · exact Or.inl (disjoint_connections hx ha ((mem_cluster_comm ω x b).1 hxb))
    · exact Or.inr (disjoint_connections hx hb ((mem_cluster_comm ω x a).1 hxa))
    · exact (hx (cluster_eq_of_mem hb ▸ (mem_cluster_comm ω x b).1 hxb)).elim
  have hbk (u v : Site) : percolationMeasure L β (D u v) ≤
      twoPoint L β u * twoPoint L β (x - v) := by
    rw [← Auxiliary13.percolationMeasure_mem_cluster L β v x]
    exact percolationMeasure_bk L β (isUpperSet_connection 0 u) (isUpperSet_connection v x)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (hbk a b) (hbk b a)))

private theorem twoPoint_mono_intensity (L : ℕ) {β γ : ℝ≥0} (h : β ≤ γ) (x : Site) :
    twoPoint L β x ≤ twoPoint L γ x := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem x)) ?_
  intro A B hAB
  by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · simp [Set.indicator_apply, hx]

private noncomputable def connectionProduct (L : ℕ) (γ : ℝ≥0) (x a b : Site) : ℝ≥0∞ :=
  Auxiliary2965.rate L a b * (twoPoint L γ a * twoPoint L γ (x - b))

private noncomputable def derivativeBound (L : ℕ) (γ : ℝ≥0) (x : Site) : ℝ≥0∞ :=
  ∑' a, ∑' b, connectionProduct L γ x a b

private theorem tsum_derivativeBound {L : ℕ} (hL : 1 ≤ L) (γ : ℝ≥0) :
    ∑' x, derivativeBound L γ x = susceptibility L γ * susceptibility L γ := by
  unfold derivativeBound
  rw [tsum_comm]
  have hrow (a b : Site) : ∑' x, connectionProduct L γ x a b =
      Auxiliary2965.rate L a b * (twoPoint L γ a * susceptibility L γ) := by
    have ht : ∑' x : Site, twoPoint L γ (x - b) = susceptibility L γ :=
      ((Equiv.subRight b).tsum_eq (twoPoint L γ)).trans (tsum_twoPoint L γ)
    unfold connectionProduct
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ht]
  calc
    _ = ∑' a : Site, ∑' b : Site, ∑' x : Site, connectionProduct L γ x a b :=
      tsum_congr fun a => tsum_comm
    _ = _ := by
      simp_rw [hrow, ENNReal.tsum_mul_right, Auxiliary2965.rate_row L _ hL, one_mul]
      rw [ENNReal.tsum_mul_right, tsum_twoPoint]

private theorem russo_sum_le_bound {L : ℕ} {β γ : ℝ≥0} (h : β ≤ γ) (x : Site) :
    (∑' e : Bond, ENNReal.ofReal (bondRate L e) *
        percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})) ≤
      derivativeBound L γ x + derivativeBound L γ x := by
  let P := {p : Site × Site | ¬ (s(p.1, p.2)).IsDiag}
  let toBond (p : P) : Bond := ⟨s(p.1.1, p.1.2), p.2⟩
  have hsurj : Function.Surjective toBond := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩
  let g (e : Bond) := ENNReal.ofReal (bondRate L e) *
    percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})
  let f (p : Site × Site) := connectionProduct L γ x p.1 p.2 +
    connectionProduct L γ x p.2 p.1
  have hprod (p : P) : g (toBond p) ≤ f p := by
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have hbk := closed_pivotal_bk L β x a b hab
    have hr : interaction L (b - a) = interaction L (a - b) := by
      rw [← neg_sub b a, Bridge.interaction_neg]
    change ENNReal.ofReal (bondRate L ⟨s(a, b), hab⟩) * _ ≤
      connectionProduct L γ x a b + connectionProduct L γ x b a
    rw [bondRate_eq, Sym2.lift_mk]
    unfold connectionProduct Auxiliary2965.rate
    rw [← hr, ← mul_add]
    apply mul_le_mul_right (hbk.trans ?_) _
    exact add_le_add
      (mul_le_mul' (twoPoint_mono_intensity L h a) (twoPoint_mono_intensity L h (x - b)))
      (mul_le_mul' (twoPoint_mono_intensity L h b) (twoPoint_mono_intensity L h (x - a)))
  calc
    (∑' e, g e) ≤ ∑' p : P, g (toBond p) := tsum_le_tsum_comp_of_surjective hsurj g
    _ ≤ ∑' p : P, f p := tsum_le_tsum hprod
    _ ≤ ∑' p : Site × Site, f p := tsum_comp_le_tsum_of_injective Subtype.val_injective f
    _ = derivativeBound L γ x + derivativeBound L γ x := by
      have hswap : (∑' p : Site × Site, connectionProduct L γ x p.2 p.1) =
          ∑' p : Site × Site, connectionProduct L γ x p.1 p.2 :=
        (Equiv.prodComm Site Site).tsum_eq (fun p => connectionProduct L γ x p.1 p.2)
      unfold f derivativeBound
      rw [tsum_add, hswap, tsum_prod]

private noncomputable def russoSum (L : ℕ) (β : ℝ≥0) (x : Site) : ℝ :=
  ∑' e : Bond, bondRate L e *
    (percolationMeasure L β
      (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal

private theorem russoSum_norm_le {L : ℕ} {β γ : ℝ≥0} (h : β ≤ γ) (x : Site)
    (hfin : derivativeBound L γ x + derivativeBound L γ x ≠ ⊤)
    (hsum : Summable (fun e : Bond => bondRate L e *
      (percolationMeasure L β
        (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)) :
    ‖russoSum L β x‖ ≤ (derivativeBound L γ x + derivativeBound L γ x).toReal := by
  have hr (e : Bond) : 0 ≤ bondRate L e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b => exact Bridge.interaction_nonneg _ _
  have ht (e : Bond) : 0 ≤ bondRate L e *
      (percolationMeasure L β
        (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal :=
    mul_nonneg (hr e) ENNReal.toReal_nonneg
  unfold russoSum
  rw [Real.norm_of_nonneg (tsum_nonneg ht)]
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
  rw [ENNReal.ofReal_tsum_of_nonneg ht hsum]
  simp_rw [ENNReal.ofReal_mul (hr _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact russo_sum_le_bound h x

/-- The sitewise closed-pivotal series can be summed to differentiate the susceptibility. -/
theorem chiReal_deriv_tsum_russo {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hpoint : ∀ (b : ℝ≥0), (b : ℝ≥0∞) < criticalIntensity L → ∀ x : Fin 6 → ℤ,
      Summable (fun e : Bond => bondRate L e *
        (percolationMeasure L b
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) ∧
      HasDerivWithinAt (fun t : ℝ => (twoPoint L t.toNNReal x).toReal)
        (∑' e : Bond, bondRate L e *
          (percolationMeasure L b
            (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)
        (Set.Ici 0) b) :
    Summable (fun x => ∑' e : Bond, bondRate L e *
      (percolationMeasure L β
        (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) ∧
    HasDerivWithinAt (chiReal L)
      (∑' x, ∑' e : Bond, bondRate L e *
        (percolationMeasure L β
          (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)
      (Set.Ici 0) β := by
  obtain ⟨c, hβc, hc⟩ := exists_between hβ
  let γ := c.toNNReal
  have hcoe : (γ : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc.ne_top
  have hγ : (γ : ℝ≥0∞) < criticalIntensity L := hcoe.symm ▸ hc
  have hβγ : β < γ := ENNReal.coe_lt_coe.1 (hcoe.symm ▸ hβc)
  let U (x : Site) := derivativeBound L γ x + derivativeBound L γ x
  have hU : (∑' x, U x) ≠ ⊤ := by
    unfold U
    rw [tsum_add, tsum_derivativeBound hL]
    have hχ := (susceptibility_lt_top hγ).ne
    have hχ₂ := ENNReal.mul_ne_top hχ hχ
    exact ENNReal.add_ne_top.mpr ⟨hχ₂, hχ₂⟩
  have hdom : Summable (fun x => (U x).toReal) := ENNReal.summable_toReal hU
  have hUfin (x : Site) : U x ≠ ⊤ := ne_top_of_le_ne_top hU (le_tsum U x)
  let t : Set ℝ := Ioo 0 γ
  have hβt : (β : ℝ) ∈ t := ⟨NNReal.coe_pos.mpr hβ0, NNReal.coe_lt_coe.mpr hβγ⟩
  have hb_le (b : ℝ) (hb : b ∈ t) : b.toNNReal ≤ γ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb.1.le]
    exact hb.2.le
  have hb_sub (b : ℝ) (hb : b ∈ t) : (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 (hb_le b hb)).trans_lt hγ
  have hd (x : Site) (b : ℝ) (hb : b ∈ t) :
      HasDerivAt (fun s : ℝ => (twoPoint L s.toNNReal x).toReal)
        (russoSum L b.toNNReal x) b := by
    have hv := (hpoint b.toNNReal (hb_sub b hb) x).2
    rw [Real.coe_toNNReal _ hb.1.le] at hv
    exact hv.hasDerivAt (Ici_mem_nhds hb.1)
  have hbound (x : Site) (b : ℝ) (hb : b ∈ t) :
      ‖russoSum L b.toNNReal x‖ ≤ (U x).toReal :=
    russoSum_norm_le (hb_le b hb) x (hUfin x) (hpoint b.toNNReal (hb_sub b hb) x).1
  have hβdom (x : Site) : ‖russoSum L β x‖ ≤ (U x).toReal := by
    simpa only [Real.toNNReal_coe] using hbound x β hβt
  refine ⟨Summable.of_norm_bounded hdom hβdom, ?_⟩
  have hdiff := hasDerivAt_tsum_of_isPreconnected hdom isOpen_Ioo
    (convex_Ioo 0 (γ : ℝ)).isPreconnected hd hbound hβt
    (by simpa only [Real.toNNReal_coe] using summable_twoPoint_toReal hβ) hβt
  simp only [Real.toNNReal_coe] at hdiff
  have heq : (fun b : ℝ => ∑' x : Site, (twoPoint L b.toNNReal x).toReal) =ᶠ[𝓝 (β : ℝ)]
      chiReal L := by
    filter_upwards [isOpen_Ioo.mem_nhds hβt] with b hb
    rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L b.toNNReal), tsum_twoPoint, chiReal]
  exact (hdiff.congr_of_eventuallyEq heq.symm).hasDerivWithinAt

end Z6.Auxiliary43

end
