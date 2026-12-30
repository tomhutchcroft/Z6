module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.RootedLaw
public import Z6.Evolution.GeneratorAux

/-!
# The lattice susceptibility derivative

Finite-cluster localization passes the merger generator to the lattice.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2965

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
noncomputable abbrev size (A : Set Site) : ℝ≥0∞ := A.encard
noncomputable abbrev rate (L : ℕ) (a b : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (interaction L (b - a))

@[expose] noncomputable def pairRow (L : ℕ) (f : Set Site → Set Site → ℝ≥0∞)
    (ω : Config) (x a b : Site) : ℝ≥0∞ :=
  open Classical in
  if a ∈ cluster ω x ∧ b ∉ cluster ω x then
    rate L a b * size (cluster ω b) * f (cluster ω x) (cluster ω b)
  else 0

theorem rate_row (L : ℕ) (a : Site) (hL : 1 ≤ L) :
    (∑' b : Site, rate L a b) = 1 := by
  unfold rate
  calc
    _ = ∑' z : Site, ENNReal.ofReal (interaction L z) :=
      (Equiv.subRight a).tsum_eq _
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
    Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) (by omega),
    ENNReal.ofReal_one]

theorem measurable_size (x : Site) :
    Measurable fun ω : Config => size (cluster ω x) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)

theorem measurable_mem (x y : Site) :
    MeasurableSet {ω : Config | y ∈ cluster ω x} :=
  Bridge.measurable_cluster x (measurableSet_mem y)

theorem size_shift (ω : Config) (x z : Site) :
    size (cluster (shiftConfig z ω) (x + z)) = size (cluster ω x) := by
  unfold size
  rw [cluster_shiftConfig, (add_left_injective z).encard_image]

open Classical in
theorem reroot_rows (L : ℕ) (β : ℝ≥0)
    (q : Config → Site → Set Site → ℝ≥0∞)
    (hm : ∀ x a, Measurable fun ω => q ω a (cluster ω x))
    (hq : ∀ ω a z A, q (shiftConfig z ω) (a + z) ((· + z) '' A) = q ω a A) :
    (∫⁻ ω, ∑' a : Site, (if a ∈ cluster ω 0 then q ω a (cluster ω 0) else 0)
      ∂percolationMeasure L β) =
    ∫⁻ ω, size (cluster ω 0) * q ω 0 (cluster ω 0) ∂percolationMeasure L β := by
  classical
  let t (ω : Config) (x a : Site) :=
    if a ∈ cluster ω x then q ω a (cluster ω x) else 0
  have ht (x a : Site) : Measurable (fun ω => t ω x a) :=
    (hm x a).ite (measurable_mem x a) measurable_const
  have hinv (ω : Config) (z x a : Site) :
      t (shiftConfig z ω) (z + x) (z + a) = t ω x a := by
    rw [add_comm z x, add_comm z a]
    unfold t
    exact if_congr (add_mem_cluster_shiftConfig_iff z ω x a)
      (by rw [cluster_shiftConfig, hq]) rfl
  change (∫⁻ ω, ∑' a, t ω 0 a ∂percolationMeasure L β) = _
  have htransport :
      (∫⁻ ω, ∑' a, t ω 0 a ∂percolationMeasure L β) =
        ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := by
    rw [lintegral_tsum fun a => (ht 0 a).aemeasurable,
      lintegral_tsum fun x => (ht x 0).aemeasurable, ← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun x => ?_
    change (∫⁻ ω, t ω 0 (-x) ∂percolationMeasure L β) =
      ∫⁻ ω, t ω x 0 ∂percolationMeasure L β
    rw [← (measurePreserving_shiftConfig L β (-x)).lintegral_comp (ht 0 (-x))]
    refine lintegral_congr fun ω => ?_
    simpa only [neg_add_cancel, add_zero] using hinv ω (-x) x 0
  rw [htransport]
  refine lintegral_congr fun ω => ?_
  simp only [t, mem_cluster_comm ω _ (0 : Site)]
  calc
    (∑' x : Site, (if x ∈ cluster ω 0 then q ω 0 (cluster ω x) else 0)) =
        ∑' x : Site, (if x ∈ cluster ω 0 then q ω 0 (cluster ω 0) else 0) := by
      refine tsum_congr fun x => ?_
      split_ifs with hx
      · rw [cluster_eq_of_mem hx]
      · rfl
    _ = _ := by
      rw [← ENNReal.tsum_set_const, tsum_subtype (cluster ω 0) (fun _ => q ω 0 (cluster ω 0))]
      rfl

private theorem lintegral_size_sq (L : ℕ) (β : ℝ≥0) (x : Site) :
    (∫⁻ ω, size (cluster ω x) ^ 2 ∂percolationMeasure L β) = volumeMoment L β 2 := by
  unfold volumeMoment
  rw [← (measurePreserving_shiftConfig L β x).lintegral_comp ((measurable_size x).pow_const 2)]
  refine lintegral_congr fun ω => ?_
  simpa only [zero_add] using congrArg (· ^ 2) (size_shift ω 0 x)

private noncomputable def rowEnvelope (L : ℕ) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if a ∈ cluster ω 0 then rate L a b * size (cluster ω b) else 0

private theorem measurable_rowEnvelope (L : ℕ) (a b : Site) :
    Measurable fun ω => rowEnvelope L ω a b := by
  classical
  exact (measurable_const.mul (measurable_size b)).ite (measurable_mem 0 a) measurable_const

private theorem rowEnvelope_mono (L : ℕ) (a b : Site) :
    Monotone fun ω => rowEnvelope L ω a b := by
  classical
  intro ω η h
  dsimp only [rowEnvelope]
  split_ifs with ha hb
  · exact mul_le_mul_right (ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono h b))) _
  · exact (hb (cluster_mono h 0 ha)).elim
  · exact bot_le
  · exact le_rfl

private theorem lintegral_envelope_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' a : Site, ∑' b : Site, rowEnvelope L ω a b ∂percolationMeasure L β) < ⊤ := by
  classical
  let q (ω : Config) (a : Site) (_ : Set Site) :=
    ∑' b : Site, rate L a b * size (cluster ω b)
  have hm (x a : Site) : Measurable fun ω => q ω a (cluster ω x) :=
    Measurable.tsum fun b => measurable_const.mul (measurable_size b)
  have hq (ω : Config) (a z : Site) (A : Set Site) :
      q (shiftConfig z ω) (a + z) ((· + z) '' A) = q ω a A := by
    unfold q
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun b => ?_
    simp [rate, size_shift, add_sub_add_right_eq_sub]
  simp_rw [show ∀ (ω : Config) (a : Site),
      (∑' b, rowEnvelope L ω a b) =
        (if a ∈ cluster ω 0 then q ω a (cluster ω 0) else 0) from
    fun ω a => by by_cases ha : a ∈ cluster ω 0 <;> simp [q, rowEnvelope, ha]]
  rw [reroot_rows L β q hm hq]
  have hab (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
    rcases le_total a b with h | h
    · exact (mul_le_mul_left h b).trans (by simp only [pow_two]; exact le_add_left le_rfl)
    · exact (mul_le_mul_right h a).trans (by simp only [pow_two]; exact le_add_right le_rfl)
  calc
    _ ≤ ∫⁻ ω, ∑' b : Site, rate L 0 b *
        (size (cluster ω 0) ^ 2 + size (cluster ω b) ^ 2) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      change size (cluster ω 0) * (∑' b : Site, rate L 0 b * size (cluster ω b)) ≤ _
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun b => by
        rw [mul_left_comm]
        exact mul_le_mul_right (hab _ _) _
    _ = volumeMoment L β 2 + volumeMoment L β 2 := by
      have hm' (b : Site) : Measurable fun ω : Config =>
          rate L 0 b * (size (cluster ω 0) ^ 2 + size (cluster ω b) ^ 2) :=
        measurable_const.mul (((measurable_size 0).pow_const 2).add ((measurable_size b).pow_const 2))
      rw [lintegral_tsum fun b => (hm' b).aemeasurable]
      have he (b : Site) :
          (∫⁻ ω, rate L 0 b * (size (cluster ω 0) ^ 2 + size (cluster ω b) ^ 2)
            ∂percolationMeasure L β) =
          rate L 0 b * (volumeMoment L β 2 + volumeMoment L β 2) := by
        have hsum : Measurable fun ω : Config =>
            size (cluster ω 0) ^ 2 + size (cluster ω b) ^ 2 :=
          ((measurable_size 0).pow_const 2).add ((measurable_size b).pow_const 2)
        rw [lintegral_const_mul _ hsum, lintegral_add_left ((measurable_size 0).pow_const 2),
          lintegral_size_sq, lintegral_size_sq]
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, rate_row L 0 hL, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨volumeMoment_lt_top hβ 2, volumeMoment_lt_top hβ 2⟩

/-! The susceptibility derivative is obtained from finite restrictions of the
rooted cluster. The opening gain is indexed by ordered pairs with exactly the
first endpoint in the root cluster. -/

@[expose] noncomputable def restrictedRate {V : Type*} {S : Finset Site}
    (L : ℕ) (ρ : V ≃ S) (e : Sym2 V) : ℝ :=
  Bridge.boxKernel L (e.map (fun v => (ρ v : Site)))

private def liftBond {V : Type*} {S : Finset Site} (ρ : V ≃ S) (e : Auxiliary27.Bond V) : Bond :=
  ⟨e.1.map (fun v => (ρ v : Site)), (Sym2.isDiag_map (Subtype.val_injective.comp ρ.injective)).not.mpr e.2⟩

private theorem liftBond_injective {V : Type*} {S : Finset Site} (ρ : V ≃ S) :
    Function.Injective (liftBond ρ) := by
  intro e f h
  exact Subtype.ext (Sym2.map.injective (Subtype.val_injective.comp ρ.injective)
    (congrArg Subtype.val h))

private noncomputable def window (S : Finset Site) (ω : Config) : Config :=
  open Classical in fun e => if ∀ u ∈ e.1, u ∈ S then ω e else false

private theorem window_measurable (S : Finset Site) : Measurable (window S) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  dsimp only [window]
  split_ifs
  · exact measurable_pi_apply e
  · exact measurable_const

private theorem window_le (S : Finset Site) (ω : Config) : window S ω ≤ ω := by
  classical
  intro e
  unfold window
  split_ifs <;> simp

private theorem cluster_window_eq (S : Finset Site) (ω : Config) (x : Site)
    (h : cluster ω x ⊆ (S : Set Site)) :
    cluster (window S ω) x = cluster ω x := by
  refine le_antisymm (cluster_mono (window_le S ω) x) ?_
  intro y hy
  change Relation.ReflTransGen _ x y at hy ⊢
  induction hy with
  | refl => exact .refl
  | @tail u v hxu huv ih =>
    obtain ⟨hne, hopen⟩ := huv
    have hu : u ∈ S := h hxu
    have hv : v ∈ S := h (hxu.tail ⟨hne, hopen⟩)
    exact ih.tail ⟨hne, by simpa [window, hu, hv] using hopen⟩

private theorem cluster_window_image {V : Type*} {S : Finset Site} (ρ : V ≃ S)
    (ω : Config) (x : V) :
    cluster (window S ω) (ρ x : Site) =
      (fun v => (ρ v : Site)) '' {y : V | Auxiliary27.components (fun e => ω (liftBond ρ e)) x y} := by
  classical
  ext y
  constructor
  · intro hy
    change Relation.ReflTransGen _ (ρ x : Site) y at hy
    induction hy with
    | refl => exact ⟨x, (Auxiliary27.components _).iseqv.refl x, rfl⟩
    | @tail u v hxu huv ih =>
      obtain ⟨u', hp, rfl⟩ := ih
      obtain ⟨hne, hopen⟩ := huv
      have ho : (ρ u' : Site) ∈ S ∧ v ∈ S ∧
          ω ⟨s((ρ u' : Site), v), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
        simpa [window, and_assoc] using hopen
      let y : V := ρ.symm ⟨v, ho.2.1⟩
      have hyv : (ρ y : Site) = v := by simp [y]
      refine ⟨y, (Auxiliary27.components_iff _ _ _).2 ?_, hyv⟩
      refine ((Auxiliary27.components_iff _ _ _).1 hp).tail
        ⟨Sym2.mk_isDiag_iff.not.mpr (fun heq => hne ((congrArg (fun w => (ρ w : Site)) heq).trans hyv)), ?_⟩
      convert ho.2.2 using 3
      simp [liftBond, hyv]
  · rintro ⟨z, hz, rfl⟩
    change Auxiliary27.components (fun e => ω (liftBond ρ e)) x z at hz
    rw [Auxiliary27.components_iff] at hz
    change Relation.ReflTransGen _ (ρ x : Site) (ρ z : Site)
    induction hz with
    | refl => exact .refl
    | @tail u v hxu huv ih =>
      obtain ⟨hne, hopen⟩ := huv
      have hne' : (ρ u : Site) ≠ (ρ v : Site) := fun h =>
        hne (Sym2.mk_isDiag_iff.mpr (ρ.injective (Subtype.ext h)))
      have ho : ω ⟨s((ρ u : Site), (ρ v : Site)), Sym2.mk_isDiag_iff.not.mpr hne'⟩ = true := hopen
      exact ih.tail ⟨hne', by simpa [window, (ρ u).2, (ρ v).2] using ho⟩

private theorem size_window {V : Type*} [Fintype V] {S : Finset Site} (ρ : V ≃ S)
    (ω : Config) (x : V) :
    size (cluster (window S ω) (ρ x : Site)) =
      (Auxiliary27.classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) x).card := by
  have hi : Function.Injective (fun v => (ρ v : Site)) := Subtype.val_injective.comp ρ.injective
  rw [cluster_window_image, size, hi.encard_image]
  have h : {y : V | Auxiliary27.components (fun e => ω (liftBond ρ e)) x y} =
      (Auxiliary27.classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) x : Set V) := by
    ext y
    exact (Auxiliary27.mem_classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) x y).symm
  rw [h]
  simp

open Classical in
noncomputable def rootCard {V : Type*} (o : V) (π : Finset (Finset V)) : ℝ :=
  ∑ A ∈ π, if o ∈ A then (A.card : ℝ) else 0

private theorem rootCard_blocks {V : Type*} [Fintype V] (o : V) (π : Setoid V) :
    rootCard o (Auxiliary27.blocks π) = (Auxiliary27.classFinset π o).card := by
  classical
  unfold rootCard
  rw [Finset.sum_eq_single (Auxiliary27.classFinset π o)]
  · simp [Auxiliary27.mem_classFinset]
  · intro A hA hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
    refine ite_eq_right (fun h => (hne ?_).elim)
    apply (Auxiliary27.classFinset_eq_iff π o x).2
      (π.iseqv.symm ((Auxiliary27.mem_classFinset π x o).1 h)) |>.symm
  · intro h
    exact (h (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)).elim

open Classical in
noncomputable def cross {V : Type*} [Fintype V] (o : V) (π : Setoid V)
    (J : Sym2 V → ℝ) (a b : V) : ℝ :=
  if π o a ∧ ¬ π o b then J s(a, b) * (Auxiliary27.classFinset π b).card else 0

private theorem rootCard_increment {V : Type*} [Fintype V] (o : V) (π : Setoid V)
    (J : Sym2 V → ℝ) (a b : V) :
    J s(a, b) * (rootCard o (Auxiliary27.blocks (Auxiliary27.merge π s(a, b))) - rootCard o (Auxiliary27.blocks π)) =
      cross o π J a b + cross o π J b a := by
  classical
  simp only [rootCard_blocks]
  have hd (u v : V) (huv : ¬ π u v) :
      Disjoint (Auxiliary27.classFinset π u) (Auxiliary27.classFinset π v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact huv (π.iseqv.trans ((Auxiliary27.mem_classFinset _ _ _).1 hx)
      (π.iseqv.symm ((Auxiliary27.mem_classFinset _ _ _).1 hy)))
  by_cases ha : π o a <;> by_cases hb : π o b
  · rw [Auxiliary27.classFinset_merge_same π a b o (π.iseqv.trans (π.iseqv.symm ha) hb)]
    simp [cross, ha, hb]
  · have hn : ¬ π a b := fun h => hb (π.iseqv.trans ha h)
    rw [Auxiliary27.classFinset_merge_left π a b o ha, Finset.card_union_of_disjoint (hd a b hn),
      (Auxiliary27.classFinset_eq_iff π o a).2 ha]
    simp [cross, ha, hb]
  · have hn : ¬ π a b := fun h => ha (π.iseqv.trans hb (π.iseqv.symm h))
    rw [Auxiliary27.classFinset_merge_right π a b o hb, Finset.card_union_of_disjoint (hd a b hn),
      (Auxiliary27.classFinset_eq_iff π o b).2 hb]
    simp [cross, ha, hb, Sym2.eq_swap (a := a) (b := b)]
  · rw [Auxiliary27.classFinset_merge_other π a b o ha hb]
    simp [cross, ha, hb]

theorem finite_opening_sum {V : Type*} [Fintype V] [LinearOrder V]
    (o : V) (J : Sym2 V → ℝ) (ω : Auxiliary27.Bond V → Bool) :
    (∑ e : Auxiliary27.Bond V, J e.1 *
      (rootCard o (Auxiliary27.partition (PercLib.Probability.FiniteProfile.force e true ω)) -
        rootCard o (Auxiliary27.partition ω))) =
      ∑ a : V, ∑ b : V, cross o (Auxiliary27.components ω) J a b := by
  classical
  let π := Auxiliary27.components ω
  let G (e : Sym2 V) :=
    J e * (rootCard o (Auxiliary27.blocks (Auxiliary27.merge π e)) - rootCard o (Auxiliary27.blocks π))
  have hopening : (∑ e : Auxiliary27.Bond V, J e.1 *
      (rootCard o (Auxiliary27.partition (PercLib.Probability.FiniteProfile.force e true ω)) -
        rootCard o (Auxiliary27.partition ω))) = ∑ e : Auxiliary27.Bond V, G e.1 := by
    apply Finset.sum_congr rfl
    intro e _
    rw [Auxiliary27.partition_eq_blocks, Auxiliary27.components_force, Auxiliary27.partition_eq_blocks]
  have hsum : (∑ e : Auxiliary27.Bond V, G e.1) =
      ∑ e ∈ (Finset.univ : Finset V).sym2 with ¬ e.IsDiag, G e := by
    rw [← Finset.sum_subtype]
    intro e
    simp
  rw [hopening, hsum, ← Auxiliary27.half_offDiag_eq_sym2 (Finset.univ : Finset V) G]
  have hsplit :
      (∑ p ∈ (Finset.univ : Finset V).offDiag, G s(p.1, p.2)) =
        ∑ a : V, ∑ b : V, G s(a, b) := by
    have heq : (Finset.univ : Finset V).offDiag =
        ((Finset.univ : Finset V) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2) := by
      ext p
      simp
    rw [heq, Finset.sum_filter,
      ← Finset.sum_product (f := fun p : V × V => G s(p.1, p.2))]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ _
    by_cases hab : a = b
    · subst b
      simp [G, rootCard_increment, cross]
    · simp [hab]
  rw [hsplit]
  simp_rw [show ∀ a b, G s(a, b) = cross o π J a b + cross o π J b a from
    rootCard_increment o π J, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => cross o π J b a)]
  ring

private noncomputable def finiteRow (L : ℕ) (S : Finset Site) (ω : Config)
    (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if a ∈ S ∧ b ∈ S then pairRow L (fun _ _ => 1) (window S ω) 0 a b else 0

private theorem finiteRow_sum {V : Type*} [Fintype V] (L : ℕ) (S : Finset Site)
    (ρ : V ≃ S) (o : V) (ho : (ρ o : Site) = 0) (ω : Config) :
    (∑' a : Site, ∑' b : Site, finiteRow L S ω a b) =
      ∑ a : V, ∑ b : V, ENNReal.ofReal
        (cross o (Auxiliary27.components (fun e => ω (liftBond ρ e))) (restrictedRate L ρ) a b) := by
  classical
  let g (a b : Site) := pairRow L (fun _ _ => 1) (window S ω) 0 a b
  have hg (a : Site) :
      (∑' b, finiteRow L S ω a b) = (S : Set Site).indicator (fun a => ∑' b : S, g a b) a := by
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem (show a ∈ (S : Set Site) from ha)]
      change (∑' b : Site, finiteRow L S ω a b) = ∑' b : (S : Set Site), g a b
      rw [tsum_subtype (S : Set Site) (g a)]
      exact tsum_congr fun b => by by_cases hb : b ∈ S <;> simp [finiteRow, ha, hb, g]
    · simp [finiteRow, ha]
  simp_rw [hg]
  rw [← tsum_subtype (S : Set Site) (fun a => ∑' b : S, g a b)]
  simp only [tsum_fintype]
  trans ∑ a : V, ∑ b : S, g (ρ a) b
  · exact (Equiv.sum_comp ρ (fun a : S => ∑ b : S, g a b)).symm
  refine Finset.sum_congr rfl fun a _ => ?_
  trans ∑ b : V, g (ρ a) (ρ b)
  · exact (Equiv.sum_comp ρ (fun b : S => g (ρ a) b)).symm
  refine Finset.sum_congr rfl fun b _ => ?_
  have hi : Function.Injective (fun v => (ρ v : Site)) := Subtype.val_injective.comp ρ.injective
  have hmem (v : V) : (ρ v : Site) ∈ cluster (window S ω) (0 : Site) ↔
      Auxiliary27.components (fun e => ω (liftBond ρ e)) o v := by
    rw [← ho, cluster_window_image ρ ω o, hi.mem_set_image]
    rfl
  unfold g pairRow cross
  simp only [hmem]
  split_ifs
  · rw [mul_one, size_window ρ ω b, restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk,
      ENNReal.ofReal_mul (Bridge.interaction_nonneg L _), ENNReal.ofReal_natCast]
  · simp

@[expose] noncomputable def finiteWeight {V : Type*} [Fintype V] [DecidableEq V] (J : Sym2 V → ℝ) (b : ℝ)
    (η : Auxiliary27.Bond V → Bool) : ℝ :=
  ∏ e, if η e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))

private theorem finite_integral {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (S : Finset Site) (ρ : V ≃ S) (β : ℝ≥0)
    (F : (Auxiliary27.Bond V → Bool) → ℝ≥0∞) (hF : ∀ η, F η ≠ ⊤) :
    (∫⁻ ω, F (fun e => ω (liftBond ρ e)) ∂percolationMeasure L β).toReal =
      ∑ η, finiteWeight (restrictedRate L ρ) β η *
        (F η).toReal := by
  classical
  open ProbabilityTheory in
  let μ (e : Bond) := bernoulliMeasure true false (percolationProfile L β e)
  have hmap : (percolationMeasure L β).map (fun ω (e : Auxiliary27.Bond V) => ω (liftBond ρ e)) =
      Measure.infinitePi (fun e : Auxiliary27.Bond V => μ (liftBond ρ e)) :=
    PercLib.Probability.infinitePi_map_comp_injective μ (liftBond_injective ρ)
  rw [← lintegral_map Measurable.of_discrete (by fun_prop :
    Measurable fun ω : Config => fun e : Auxiliary27.Bond V => ω (liftBond ρ e)), hmap, lintegral_fintype]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun η _ => ?_
    rw [ENNReal.toReal_mul, mul_comm (F η).toReal, Measure.infinitePi_singleton,
      tprod_fintype, ENNReal.toReal_prod, finiteWeight]
    congr 1
    refine Finset.prod_congr (by ext e; simp) fun e _ => ?_
    have hp := coe_percolationProfile L β (liftBond ρ e)
    have hrate : bondRate L (liftBond ρ e) = restrictedRate L ρ e.1 := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simpa only [liftBond, restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk] using
          (show bondRate L ⟨s((ρ a : Site), (ρ b : Site)), _⟩ = interaction L ((ρ b : Site) - ρ a) from rfl)
    rw [hrate, neg_mul] at hp
    change (μ (liftBond ρ e)).real {η e} = _
    cases hη : η e <;>
      simp [μ, hp]
  · intro η _
    exact ENNReal.mul_ne_top (hF η) (measure_ne_top _ _)

noncomputable def finiteChi (L : ℕ) (S : Finset Site) (b : ℝ) : ℝ :=
  (∫⁻ ω, size (cluster (window S ω) 0) ∂percolationMeasure L b.toNNReal).toReal

noncomputable def finiteFlux (L : ℕ) (S : Finset Site) (b : ℝ) : ℝ :=
  (∫⁻ ω, ∑' a : Site, ∑' c : Site, finiteRow L S ω a c
    ∂percolationMeasure L b.toNNReal).toReal

theorem finiteFlux_clamp (L : ℕ) (S : Finset Site) (t : ℝ) :
    finiteFlux L S t = finiteFlux L S t.toNNReal := by
  simp only [finiteFlux, Real.toNNReal_coe]

theorem finiteChi_eq {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (S : Finset Site) (ρ : V ≃ S) (o : V) (ho : (ρ o : Site) = 0) (β : ℝ≥0) :
    finiteChi L S β = ∑ η, finiteWeight (restrictedRate L ρ) β η * rootCard o (Auxiliary27.partition η) := by
  classical
  have he (ω : Config) : size (cluster (window S ω) 0) =
      (Auxiliary27.classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) o).card := by
    simpa only [ho] using size_window ρ ω o
  unfold finiteChi
  simp_rw [Real.toNNReal_coe, he]
  rw [finite_integral L S ρ β (fun η => (Auxiliary27.classFinset (Auxiliary27.components η) o).card)
    (fun _ => ENNReal.natCast_ne_top _)]
  simp_rw [Auxiliary27.partition_eq_blocks, rootCard_blocks, ENNReal.toReal_natCast]

theorem finiteFlux_eq {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ) (S : Finset Site) (ρ : V ≃ S) (o : V) (ho : (ρ o : Site) = 0) (β : ℝ≥0) :
    finiteFlux L S β = ∑ η, finiteWeight (restrictedRate L ρ) β η *
      ∑ a : V, ∑ b : V, cross o (Auxiliary27.components η) (restrictedRate L ρ) a b := by
  classical
  let F (η : Auxiliary27.Bond V → Bool) :=
    ∑ a : V, ∑ b : V, ENNReal.ofReal (cross o (Auxiliary27.components η) (restrictedRate L ρ) a b)
  have hf (η : Auxiliary27.Bond V → Bool) :
      (F η).toReal = ∑ a : V, ∑ b : V, cross o (Auxiliary27.components η) (restrictedRate L ρ) a b := by
    unfold F
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun b _ => ENNReal.toReal_ofReal ?_
        unfold cross
        split_ifs
        · exact mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
        · exact le_rfl
      · simp
    · simp
  unfold finiteFlux
  simp_rw [Real.toNNReal_coe, finiteRow_sum L S ρ o ho]
  rw [finite_integral L S ρ β F (fun _ => by simp [F])]
  simp only [hf]

def sites (n : ℕ) : Finset Site :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

private theorem mem_sites (n : ℕ) (x : Site) : x ∈ sites n ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  rw [sites, Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

theorem zero_sites (n : ℕ) : (0 : Site) ∈ sites n := by
  simp [mem_sites]

private theorem eventually_subset_sites {A : Set Site} (hA : A.Finite) :
    ∀ᶠ n : ℕ in atTop, A ⊆ (sites n : Set Site) := by
  apply hA.eventually_all.2
  intro x _
  simp only [Finset.mem_coe, mem_sites]
  apply eventually_all.2
  intro i
  filter_upwards [eventually_ge_atTop (x i).natAbs] with n hn
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

theorem ae_finite_clusters {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ x : Site, (cluster ω x).Finite := by
  apply ae_all_iff.2
  intro x
  have h := ae_lt_top ((measurable_size x).pow_const 2)
    (by rw [lintegral_size_sq]; exact (volumeMoment_lt_top hβ 2).ne)
  filter_upwards [h] with ω hω
  rw [← Set.encard_ne_top_iff]
  intro htop
  simp [size, htop] at hω

private theorem monotone_percolation_integral {L : ℕ} {β b : ℝ≥0} (hβb : β ≤ b)
    {F : Config → ℝ≥0∞} (hm : Measurable F) (hF : Monotone F) :
    (∫⁻ ω, F ω ∂percolationMeasure L β) ≤ ∫⁻ ω, F ω ∂percolationMeasure L b := by
  simp only [Bridge.percolationMeasure_eq_map, lintegral_map hm Bridge.measurable_toBondConfig]
  apply PercLib.Probability.lintegral_prodBernoulli_mono _ _
    (fun e => PercLib.Percolation.Bond.intensityProfile_mono _ hβb e)
    (hm.comp Bridge.measurable_toBondConfig)
  intro ω η h
  apply hF
  intro e
  exact Bool.le_iff_imp.2 fun he => (Bridge.toBondConfig_apply _ _).2
    (h ((Bridge.toBondConfig_apply _ _).1 he))

private noncomputable def tailRow (L : ℕ) (S : Finset Site) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  open Classical in
  if cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site) then 0
  else rowEnvelope L ω a b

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

private theorem measurable_tailRow (L : ℕ) (S : Finset Site) (a b : Site) :
    Measurable fun ω => tailRow L S ω a b := by
  classical
  exact measurable_const.ite ((measurable_inside S 0).inter (measurable_inside S b))
    (measurable_rowEnvelope L a b)

private theorem tailRow_le (L : ℕ) (S : Finset Site) (ω : Config) (a b : Site) :
    tailRow L S ω a b ≤ rowEnvelope L ω a b := by
  classical
  unfold tailRow
  split_ifs <;> simp

private theorem tailRow_mono (L : ℕ) (S : Finset Site) (a b : Site) :
    Monotone fun ω => tailRow L S ω a b := by
  classical
  intro ω η h
  change tailRow L S ω a b ≤ tailRow L S η a b
  by_cases hη : cluster η 0 ⊆ (S : Set Site) ∧ cluster η b ⊆ (S : Set Site)
  · have hω : cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site) :=
      ⟨(cluster_mono h 0).trans hη.1, (cluster_mono h b).trans hη.2⟩
    simp [tailRow, hω, hη]
  · rw [show tailRow L S η a b = rowEnvelope L η a b by simp [tailRow, hη]]
    exact (tailRow_le L S ω a b).trans (rowEnvelope_mono L a b h)

private theorem pairRow_le_envelope (L : ℕ) (ω : Config) (a b : Site) :
    pairRow L (fun _ _ => 1) ω 0 a b ≤ rowEnvelope L ω a b := by
  classical
  by_cases ha : a ∈ cluster ω 0 <;> by_cases hb : b ∈ cluster ω 0 <;>
    simp [pairRow, rowEnvelope, ha, hb]

private theorem finiteRow_le_envelope (L : ℕ) (S : Finset Site) (ω : Config) (a b : Site) :
    finiteRow L S ω a b ≤ rowEnvelope L ω a b := by
  classical
  unfold finiteRow
  split_ifs
  · exact (pairRow_le_envelope L _ a b).trans (rowEnvelope_mono L a b (window_le S ω))
  · exact bot_le

private theorem row_compare (L : ℕ) (S : Finset Site) (ω : Config) (a b : Site) :
    (pairRow L (fun _ _ => 1) ω 0 a b ≤ finiteRow L S ω a b + tailRow L S ω a b) ∧
    (finiteRow L S ω a b ≤ pairRow L (fun _ _ => 1) ω 0 a b + tailRow L S ω a b) := by
  classical
  by_cases h : cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site)
  · have hb : b ∈ S := h.2 (mem_cluster_self ω b)
    have he : finiteRow L S ω a b = pairRow L (fun _ _ => 1) ω 0 a b := by
      by_cases ha : a ∈ cluster ω 0
      · have ha' : a ∈ S := h.1 ha
        simp [finiteRow, ha', hb, pairRow, cluster_window_eq S ω 0 h.1,
          cluster_window_eq S ω b h.2]
      · simp [finiteRow, pairRow, cluster_window_eq S ω 0 h.1, ha]
    simp [he, tailRow, h]
  · exact ⟨by simpa only [tailRow, ite_eq_right h] using
      (pairRow_le_envelope L ω a b).trans (le_add_left le_rfl),
      by simpa only [tailRow, ite_eq_right h] using
      (finiteRow_le_envelope L S ω a b).trans (le_add_left le_rfl)⟩

private theorem eventually_zero_tail (L : ℕ) (ω : Config)
    (hω : ∀ x : Site, (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Site, tailRow L (sites n) ω a b = 0 := by
  classical
  obtain ⟨R, hR⟩ := (eventually_subset_sites (hω 0)).exists
  have hnear : ∀ᶠ n : ℕ in atTop, ∀ b ∈ sites (R + L), cluster ω b ⊆ (sites n : Set Site) :=
    (sites (R + L)).eventually_all.2 fun b _ => eventually_subset_sites (hω b)
  filter_upwards [eventually_subset_sites (hω 0), hnear] with n hn hne
  intro a b
  by_cases ha : a ∈ cluster ω 0
  · by_cases hb : b ∈ sites (R + L)
    · simp [tailRow, hn, hne b hb]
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
      simp [tailRow, rowEnvelope, hz]
  · simp [tailRow, rowEnvelope, ha]

private theorem tail_integral_tendsto {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∑' a : Site, ∑' c : Site, tailRow L (sites n) ω a c
      ∂percolationMeasure L b) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := percolationMeasure L b)]
  apply tendsto_lintegral_filter_of_dominated_convergence
    (fun ω => ∑' a : Site, ∑' c : Site, rowEnvelope L ω a c)
  · exact Eventually.of_forall fun n => Measurable.tsum fun a => Measurable.tsum fun c =>
      measurable_tailRow L (sites n) a c
  · exact Eventually.of_forall fun n => ae_of_all _ fun ω => tsum_le_tsum fun a =>
      tsum_le_tsum fun c => tailRow_le L (sites n) ω a c
  · exact (lintegral_envelope_lt_top hL hb).ne
  · filter_upwards [ae_finite_clusters hb] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_zero_tail L ω hω] with n hn
    simp [hn]

@[expose] noncomputable def mergerRows (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' a : Site, ∑' b : Site, pairRow L (fun _ _ => 1) ω 0 a b ∂percolationMeasure L β

theorem mergerRows_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : mergerRows L β < ⊤ :=
  (lintegral_mono fun ω => tsum_le_tsum fun a => tsum_le_tsum fun b =>
    pairRow_le_envelope L ω a b).trans_lt (lintegral_envelope_lt_top hL hβ)

private theorem flux_difference {L : ℕ} (hL : 1 ≤ L) {β b : ℝ≥0}
    (hβb : β ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (S : Finset Site) :
    |finiteFlux L S β - (mergerRows L β).toReal| ≤
      (∫⁻ ω, ∑' a : Site, ∑' c : Site, tailRow L S ω a c ∂percolationMeasure L b).toReal := by
  let T (ω : Config) := ∑' a : Site, ∑' c : Site, tailRow L S ω a c
  let F (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L S ω a c
  let G (ω : Config) := ∑' a : Site, ∑' c : Site, pairRow L (fun _ _ => 1) ω 0 a c
  let μ := percolationMeasure L β
  have hs := (ENNReal.coe_le_coe.2 hβb).trans_lt hb
  have hE := (lintegral_envelope_lt_top hL hs).ne
  have hT : (∫⁻ ω, T ω ∂percolationMeasure L b) ≠ ⊤ :=
    ne_top_of_le_ne_top (lintegral_envelope_lt_top hL hb).ne
      (lintegral_mono fun ω => tsum_le_tsum fun a => tsum_le_tsum fun c => tailRow_le L S ω a c)
  have hG : (∫⁻ ω, G ω ∂μ) ≠ ⊤ := (mergerRows_lt_top hL hs).ne
  have hF : (∫⁻ ω, F ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top hE
    (lintegral_mono fun ω => tsum_le_tsum fun a => tsum_le_tsum fun c => finiteRow_le_envelope L S ω a c)
  have hTm : Measurable T := Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_tailRow L S a c
  have hTm' : Monotone T := fun _ _ h => tsum_le_tsum fun a => tsum_le_tsum fun c =>
    tailRow_mono L S a c h
  have hTb := monotone_percolation_integral (L := L) hβb hTm hTm'
  have compare (U V : Config → ℝ≥0∞) (hV : (∫⁻ ω, V ω ∂μ) ≠ ⊤)
      (h : ∀ ω, U ω ≤ V ω + T ω) :
      (∫⁻ ω, U ω ∂μ).toReal ≤ (∫⁻ ω, V ω ∂μ).toReal +
        (∫⁻ ω, T ω ∂percolationMeasure L b).toReal := by
    have hud := (lintegral_mono (μ := μ) h).trans_eq (lintegral_add_right _ hTm)
    have huv := hud.trans (add_le_add_right hTb _)
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hV, hT⟩) huv).trans_eq
      (ENNReal.toReal_add hV hT)
  have hGF := compare G F hF fun ω => by
    dsimp only [G, F, T]
    simp_rw [← tsum_add]
    exact tsum_le_tsum fun a => tsum_le_tsum fun c => (row_compare L S ω a c).1
  have hFG := compare F G hG fun ω => by
    dsimp only [G, F, T]
    simp_rw [← tsum_add]
    exact tsum_le_tsum fun a => tsum_le_tsum fun c => (row_compare L S ω a c).2
  simp only [finiteFlux, Real.toNNReal_coe]
  change |(∫⁻ ω, F ω ∂μ).toReal - (∫⁻ ω, G ω ∂μ).toReal| ≤ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem flux_uniform {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    TendstoUniformlyOn (fun n => finiteFlux L (sites n))
      (fun t : ℝ => (mergerRows L t.toNNReal).toReal) atTop (Icc 0 (b : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have h := ((ENNReal.continuousAt_toReal (x := 0) ENNReal.zero_ne_top).tendsto.comp
    (tail_integral_tendsto hL hb))
  rw [ENNReal.toReal_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm, Real.dist_eq]
  have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  simpa only [Real.coe_toNNReal t ht.1] using (flux_difference hL htb hb (sites n)).trans_lt hn

theorem chi_limit {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n => finiteChi L (sites n) β) atTop (𝓝 (chiReal L β)) := by
  have h : Tendsto (fun n => ∫⁻ ω, size (cluster (window (sites n) ω) 0)
      ∂percolationMeasure L β) atTop (𝓝 (susceptibility L β)) := by
    unfold susceptibility
    apply tendsto_lintegral_filter_of_dominated_convergence (fun ω => size (cluster ω 0))
    · exact Eventually.of_forall fun n => (measurable_size 0).comp (window_measurable (sites n))
    · exact Eventually.of_forall fun n => ae_of_all _ fun ω =>
        ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono (window_le (sites n) ω) 0))
    · exact (susceptibility_lt_top hβ).ne
    · filter_upwards [ae_finite_clusters hβ] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_subset_sites (hω 0)] with n hn
      rw [cluster_window_eq _ _ _ hn]
  simpa only [finiteChi, Real.toNNReal_coe, chiReal_coe, Function.comp_def] using
    (ENNReal.continuousAt_toReal (susceptibility_lt_top hβ).ne).tendsto.comp h

end Z6.Auxiliary2965
