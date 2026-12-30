module

public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Switching.Prefix

/-!
# The switching identity for one separating bond
Source: `tp:switch`.
-/

public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Switching

theorem measurable_update (e : Bond) (c : Bool) :
    Measurable (fun ω : Config => Function.update ω e c) := by fun_prop

theorem cluster_eq_iff (ω : Config) (x y : Pt) :
    cluster ω x = cluster ω y ↔ y ∈ cluster ω x :=
  ⟨fun h => h ▸ mem_cluster_self ω y, fun h => (cluster_eq_of_mem h).symm⟩

theorem measurableSet_open (e : Bond) : MeasurableSet {ω : Config | ω e = true} :=
  measurableSet_eq_fun (measurable_pi_apply e) measurable_const

theorem measurableSet_pivotal (e : Bond) (x y : Pt) :
    MeasurableSet {ω : Config | e ∈ pivotalBonds ω x y} :=
  (measurableSet_open e).inter ((measurableSet_connected x y).inter
    ((measurableSet_connected x y).preimage (measurable_update e false)).compl)

/-- The bond joining two distinct sites. -/
@[expose] def bd (u v : Pt) (h : u ≠ v) : Bond := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- One summand of `openTest`. -/
@[expose] noncomputable def openTerm (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (u v : Pt) (h : u ≠ v)
    (ω : Config) : ℝ≥0∞ :=
  if bd u v h ∈ pivotalBonds ω 0 x ∧ u ∈ cluster (Function.update ω (bd u v h) false) 0 then
    b (Function.update ω (bd u v h) false) u v else 0

/-- One summand of `closedTest`, without its rate. -/
@[expose] noncomputable def closedTerm (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (u v : Pt)
    (ω : Config) : ℝ≥0∞ :=
  if x ∉ cluster ω 0 ∧ u ∈ cluster ω 0 ∧ v ∈ cluster ω x then b ω u v else 0

theorem measurable_openTerm (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞)
    (hm : ∀ u v, Measurable (fun ω => b ω u v)) (u v : Pt) (h : u ≠ v) :
    Measurable (openTerm x b u v h) :=
  Measurable.ite ((measurableSet_pivotal _ _ _).inter
    ((measurableSet_connected 0 u).preimage (measurable_update _ false)))
    ((hm u v).comp (measurable_update _ false)) measurable_const

theorem measurable_closedTerm (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞)
    (hm : ∀ u v, Measurable (fun ω => b ω u v)) (u v : Pt) :
    Measurable (closedTerm x b u v) :=
  Measurable.ite ((measurableSet_connected 0 x).compl.inter
    ((measurableSet_connected 0 u).inter (measurableSet_connected x v))) (hm u v) measurable_const

theorem openTest_eq (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (ω : Config) :
    openTest x b ω = ∑' u : Pt, ∑' v : Pt, if h : u ≠ v then openTerm x b u v h ω else 0 := rfl

theorem closedTest_eq (L : ℕ) (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (ω : Config) :
    closedTest L x b ω = ∑' u : Pt, ∑' v : Pt,
      ENNReal.ofReal (interaction L (v - u)) * closedTerm x b u v ω := by
  unfold closedTest
  by_cases h : cluster ω 0 = cluster ω x
  · have hx := (cluster_eq_iff ω 0 x).1 h
    simp only [h, ite_true, closedTerm]
    simp [h ▸ hx]
  · have hx : x ∉ cluster ω 0 := fun hh => h ((cluster_eq_iff ω 0 x).2 hh)
    rw [ite_eq_right h, tsum_subtype (cluster ω 0) (fun u : Pt => ∑' v : cluster ω x,
      ENNReal.ofReal (interaction L ((v : Pt) - u)) * b ω u v)]
    refine tsum_congr fun u => ?_
    by_cases hu : u ∈ cluster ω 0
    · rw [Set.indicator_of_mem hu, tsum_subtype (cluster ω x) (fun v : Pt =>
        ENNReal.ofReal (interaction L (v - u)) * b ω u v)]
      refine tsum_congr fun v => ?_
      by_cases hv : v ∈ cluster ω x <;> simp [closedTerm, hx, hu, hv]
    · simp [closedTerm, hu]

/-- Opening a bond between the two clusters makes it separating, and conversely. -/
theorem openTerm_update (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (u v : Pt) (h : u ≠ v)
    (ω : Config) :
    (if ω (bd u v h) = false then openTerm x b u v h (Function.update ω (bd u v h) true) else 0) =
      closedTerm x b u v ω := by
  set e := bd u v h with he
  have hev : e.1 = s(u, v) := rfl
  by_cases hω : ω e = false
  · have hback : Function.update (Function.update ω e true) e false = ω := by
      rw [Function.update_idem, ← hω, Function.update_eq_self]
    rw [ite_eq_left hω]
    unfold openTerm closedTerm
    rw [← he, hback]
    refine if_congr ⟨fun hh => ?_, fun hh => ?_⟩ rfl rfl
    · have hu : u ∈ cluster (Function.update (Function.update ω e true) e false) 0 := by
        rw [hback]; exact hh.2
      have h1 := pivotal_far hh.1 hev hu
      rw [hback] at h1
      have h2 := hh.1.2.2
      rw [hback] at h2
      exact ⟨h2, hh.2, (mem_cluster_comm ω x v).2 h1.2⟩
    · refine ⟨⟨by simp, ?_, by rw [hback]; exact hh.1⟩, hh.2.1⟩
      have hsub : ∀ z, cluster ω z ⊆ cluster (Function.update ω e true) z := fun z => by
        have := cluster_update_subset (Function.update ω e true) e z
        rwa [hback] at this
      have hv0 : v ∈ cluster (Function.update ω e true) 0 :=
        step_mem (e := e) (by simp) (hsub 0 hh.2.1) hev
      rw [← cluster_eq_of_mem hv0]
      exact hsub v ((mem_cluster_comm ω x v).1 hh.2.2)
  · have ho : ω e = true := by simpa using hω
    rw [ite_eq_right hω]
    unfold closedTerm
    rw [ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    have hv := step_mem ho h2 hev
    apply h1
    rw [← cluster_eq_of_mem hv]
    exact (mem_cluster_comm ω x v).1 h3

theorem measure_open_eq_zero {L : ℕ} {β : ℝ≥0} (e : Bond) (he : bondRate L e = 0) :
    percolationMeasure L β {ω | ω e = true} = 0 := by
  have hp : percolationProfile L β e = 0 := by
    apply Subtype.ext
    rw [coe_percolationProfile, he]
    simp
  have hset : {ω : Bond → Bool | ω e = true} =
      Set.pi ({e} : Finset Bond) (fun _ => {true}) := by
    ext ω
    simp
  rw [percolationMeasure_eq_bernoulliPi, bernoulliPi, hset, Measure.infinitePi_pi]
  · simp [hp]
  · intro i hi
    exact measurableSet_singleton true

theorem bondRate_bd (L : ℕ) (u v : Pt) (h : u ≠ v) :
    bondRate L (bd u v h) = interaction L (v - u) := by
  rw [bondRate_eq]; rfl

theorem aBond_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) : 0 < aBond L β := by
  have hj := entryJ_pos hL
  have hb' : (0 : ℝ) < β := hb
  refine div_pos hj (sub_pos.2 ?_)
  rw [Real.one_lt_exp_iff]
  positivity

/-- The switching weight of one ordered pair. -/
theorem term_switch {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (hm : ∀ u v, Measurable (fun ω => b ω u v))
    (u v : Pt) (h : u ≠ v) :
    ENNReal.ofReal (aBond L β) * ∫⁻ ω, openTerm x b u v h ω ∂percolationMeasure L β =
      ENNReal.ofReal (interaction L (v - u)) *
        ∫⁻ ω, closedTerm x b u v ω ∂percolationMeasure L β := by
  set e := bd u v h with he
  have hsupp : ∀ ω, openTerm x b u v h ω =
      if ω e = true then openTerm x b u v h ω else 0 := by
    intro ω
    by_cases ho : ω e = true
    · rw [ite_eq_left ho]
    · rw [ite_eq_right ho]
      exact ite_eq_right fun hh => ho hh.1.1
  by_cases hr : interaction L (v - u) = entryJ L
  · have hw := (((switching_lemma hL hb hs).1 {e} (by
      intro f hf
      rw [Finset.mem_singleton.1 hf, he, bondRate_bd, hr]) (openTerm x b u v h)
        (measurable_openTerm x b hm u v h)).2)
    have hup : ∀ ω : Config, (fun f => if f ∈ ({e} : Finset Bond) then true else ω f) =
        Function.update ω e true := by
      intro ω
      funext f
      by_cases hf : f = e <;> simp [hf]
    simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at hw hup
    simp only [hup] at hw
    rw [hr, lintegral_congr hsupp]
    refine Eq.trans hw.symm ?_
    congr 1
    exact lintegral_congr fun ω => openTerm_update x b u v h ω
  · have hz : interaction L (v - u) = 0 := by
      rw [interaction_eq_ite] at hr ⊢
      split_ifs with hc
      · exact absurd (ite_eq_left hc) hr
      · rfl
    have h0 : ∫⁻ ω, openTerm x b u v h ω ∂percolationMeasure L β = 0 := by
      rw [lintegral_eq_zero_iff (measurable_openTerm x b hm u v h)]
      have : ∀ᵐ ω ∂percolationMeasure L β, ¬ ω e = true := by
        rw [ae_iff]
        simpa using measure_open_eq_zero (β := β) e (by rw [he, bondRate_bd, hz])
      filter_upwards [this] with ω hω
      rw [hsupp, ite_eq_right hω]; rfl
    rw [h0, hz]
    simp

theorem lintegral_openTest (L : ℕ) (β : ℝ≥0) (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞)
    (hm : ∀ u v, Measurable (fun ω => b ω u v)) :
    ∫⁻ ω, openTest x b ω ∂percolationMeasure L β = ∑' u : Pt, ∑' v : Pt,
      if h : u ≠ v then ∫⁻ ω, openTerm x b u v h ω ∂percolationMeasure L β else 0 := by
  have hmt : ∀ u v, Measurable fun ω => if h : u ≠ v then openTerm x b u v h ω else 0 := by
    intro u v
    by_cases h : u ≠ v
    · simpa [h] using measurable_openTerm x b hm u v h
    · simp [h]
  simp_rw [openTest_eq]
  rw [lintegral_tsum fun u => (Measurable.tsum fun v => hmt u v).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_tsum fun v => (hmt u v).aemeasurable]
  refine tsum_congr fun v => ?_
  by_cases h : u ≠ v <;> simp [h]

theorem lintegral_closedTest (L : ℕ) (β : ℝ≥0) (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞)
    (hm : ∀ u v, Measurable (fun ω => b ω u v)) :
    ∫⁻ ω, closedTest L x b ω ∂percolationMeasure L β = ∑' u : Pt, ∑' v : Pt,
      ENNReal.ofReal (interaction L (v - u)) *
        ∫⁻ ω, closedTerm x b u v ω ∂percolationMeasure L β := by
  have hmt := measurable_closedTerm x b hm
  simp_rw [closedTest_eq]
  rw [lintegral_tsum fun u => (Measurable.tsum fun v => (hmt u v).const_mul _).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_tsum fun v => ((hmt u v).const_mul _).aemeasurable]
  exact tsum_congr fun v => lintegral_const_mul _ (hmt u v)

theorem measurable_closedTest (L : ℕ) (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞)
    (hm : ∀ u v, Measurable (fun ω => b ω u v)) : Measurable (closedTest L x b) := by
  have : closedTest L x b = fun ω => ∑' u : Pt, ∑' v : Pt,
      ENNReal.ofReal (interaction L (v - u)) * closedTerm x b u v ω :=
    funext (closedTest_eq L x b)
  rw [this]
  exact Measurable.tsum fun u => Measurable.tsum fun v =>
    (measurable_closedTerm x b hm u v).const_mul _

/-- The switching identity before normalization. -/
theorem switch_mul {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (hm : ∀ u v, Measurable (fun ω => b ω u v)) :
    ENNReal.ofReal (aBond L β) * ∫⁻ ω, openTest x b ω ∂percolationMeasure L β =
      ∫⁻ ω, closedTest L x b ω ∂percolationMeasure L β := by
  rw [lintegral_openTest L β x b hm, lintegral_closedTest L β x b hm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  by_cases h : u ≠ v
  · rw [dite_eq_left h]
    exact term_switch hL hb hs x b hm u v h
  · have h' : u = v := not_not.1 h
    subst h'
    simp [interaction]

/-- Source: `tp:switch`. -/
theorem cutIdentity_proof (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hb : 0 < β) (hs : Subcritical L β)
    (x : Pt) (b : Config → Pt → Pt → ℝ≥0∞) (hm : ∀ u v, Measurable (fun ω => b ω u v)) :
    (∫⁻ ω, openTest x b ω ∂percolationMeasure L β) /
      ENNReal.ofReal (chiReal L β * nCut L β) =
    (∫⁻ ω, closedTest L x b ω ∂percolationMeasure L β) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  have ha := aBond_pos hL hb
  have h0 : ENNReal.ofReal (aBond L β) ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  have hd : flowG L β * chiReal L β ^ 2 = aBond L β * (chiReal L β * nCut L β) := by
    rw [nCut]; field_simp
  rw [← switch_mul hL hb hs x b hm, hd, ENNReal.ofReal_mul ha.le,
    ENNReal.mul_div_mul_left _ _ h0 ENNReal.ofReal_ne_top]

end Z6.TwoPoint.Switching
end
