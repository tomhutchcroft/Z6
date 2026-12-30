module
public import Mathlib
public import Z6.Evolution.AttachmentNormalizationAux
public import Z6.Foundations.Rerooting
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.Brackets
public import Z6.Defs.Sec2
import Z6.Foundations.TwoPoint.Translation
import Z6.Bridge.Sharpness
/-!
# Finite-box moments and their derivative
The root-cluster power `|K_0|^k` in the free box `sites n` is an expectation over finitely many
bond states; the finite merger generator gives its derivative, the expectation of the merger sum
over the other blocks. The file also holds the box-to-lattice limit, the identification of the
bracket with twice the merger row, and the covariance computation for the v-rate.
-/
@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6.Auxiliary818
open Z6.Auxiliary2965
universe u
private def liftBond {V : Type*} {S : Finset Site} (ρ : V ≃ S) (e : Auxiliary27.Bond V) : Bond :=
  ⟨e.1.map (fun v => (ρ v : Site)), (Sym2.isDiag_map (Subtype.val_injective.comp ρ.injective)).not.mpr e.2⟩
private theorem liftBond_injective {V : Type*} {S : Finset Site} (ρ : V ≃ S) :
    Function.Injective (liftBond ρ) := by
  intro e f h
  exact Subtype.ext (Sym2.map.injective (Subtype.val_injective.comp ρ.injective)
    (congrArg Subtype.val h))
noncomputable def window (S : Finset Site) (ω : Config) : Config :=
  open Classical in fun e => if ∀ u ∈ e.1, u ∈ S then ω e else false
theorem window_measurable (S : Finset Site) : Measurable (window S) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  dsimp only [window]
  split_ifs
  · exact measurable_pi_apply e
  · exact measurable_const
theorem window_le (S : Finset Site) (ω : Config) : window S ω ≤ ω := by
  classical
  intro e
  unfold window
  split_ifs <;> simp
theorem cluster_window_eq (S : Finset Site) (ω : Config) (x : Site)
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
open Classical in
noncomputable def crossK {V : Type*} [Fintype V] (k : ℕ) (o : V) (π : Setoid V)
    (J : Sym2 V → ℝ) (a b : V) : ℝ :=
  if π o a ∧ ¬ π o b then
    J s(a, b) * ((((Auxiliary27.classFinset π o).card : ℝ) + (Auxiliary27.classFinset π b).card) ^ k -
      ((Auxiliary27.classFinset π o).card : ℝ) ^ k)
  else 0
private theorem rootCard_incrementK {V : Type*} [Fintype V] (k : ℕ) (o : V) (π : Setoid V)
    (J : Sym2 V → ℝ) (a b : V) :
    J s(a, b) * (rootCard o (Auxiliary27.blocks (Auxiliary27.merge π s(a, b))) ^ k -
        rootCard o (Auxiliary27.blocks π) ^ k) =
      crossK k o π J a b + crossK k o π J b a := by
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
    simp [crossK, ha, hb]
  · have hn : ¬ π a b := fun h => hb (π.iseqv.trans ha h)
    have h := (Auxiliary27.classFinset_eq_iff π o a).2 ha
    rw [Auxiliary27.classFinset_merge_left π a b o ha, Finset.card_union_of_disjoint (hd a b hn)]
    simp [crossK, ha, hb, h]
  · have hn : ¬ π a b := fun h => ha (π.iseqv.trans hb (π.iseqv.symm h))
    have h := (Auxiliary27.classFinset_eq_iff π o b).2 hb
    rw [Auxiliary27.classFinset_merge_right π a b o hb, Finset.card_union_of_disjoint (hd a b hn)]
    simp [crossK, ha, hb, h, Sym2.eq_swap (a := a) (b := b), add_comm]
  · rw [Auxiliary27.classFinset_merge_other π a b o ha hb]
    simp [crossK, ha, hb]
theorem finite_opening_sumK {V : Type*} [Fintype V] [LinearOrder V] (k : ℕ)
    (o : V) (J : Sym2 V → ℝ) (ω : Auxiliary27.Bond V → Bool) :
    (∑ e : Auxiliary27.Bond V, J e.1 *
      (rootCard o (Auxiliary27.partition (PercLib.Probability.FiniteProfile.force e true ω)) ^ k -
        rootCard o (Auxiliary27.partition ω) ^ k)) =
      ∑ a : V, ∑ b : V, crossK k o (Auxiliary27.components ω) J a b := by
  classical
  let π := Auxiliary27.components ω
  let G (e : Sym2 V) :=
    J e * (rootCard o (Auxiliary27.blocks (Auxiliary27.merge π e)) ^ k - rootCard o (Auxiliary27.blocks π) ^ k)
  have hopening : (∑ e : Auxiliary27.Bond V, J e.1 *
      (rootCard o (Auxiliary27.partition (PercLib.Probability.FiniteProfile.force e true ω)) ^ k -
        rootCard o (Auxiliary27.partition ω) ^ k)) = ∑ e : Auxiliary27.Bond V, G e.1 := by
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
      simp [G, rootCard_incrementK, crossK]
    · simp [hab]
  rw [hsplit]
  simp_rw [show ∀ a b, G s(a, b) = crossK k o π J a b + crossK k o π J b a from
    rootCard_incrementK k o π J, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => crossK k o π J b a)]
  ring
open Classical in
noncomputable def row (L k : ℕ) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 then
    rate L a b * ((size (cluster ω 0) + size (cluster ω b)) ^ k - size (cluster ω 0) ^ k)
  else 0
open Classical in
noncomputable def finiteRow (L k : ℕ) (S : Finset Site) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  if a ∈ S ∧ b ∈ S then row L k (window S ω) a b else 0
private theorem finiteRow_sum {V : Type*} [Fintype V] (L k : ℕ) (S : Finset Site)
    (ρ : V ≃ S) (o : V) (ho : (ρ o : Site) = 0) (ω : Config) :
    (∑' a : Site, ∑' b : Site, finiteRow L k S ω a b) =
      ∑ a : V, ∑ b : V, ENNReal.ofReal
        (crossK k o (Auxiliary27.components (fun e => ω (liftBond ρ e))) (restrictedRate L ρ) a b) := by
  classical
  let g (a b : Site) := row L k (window S ω) a b
  have hg (a : Site) :
      (∑' b, finiteRow L k S ω a b) = (S : Set Site).indicator (fun a => ∑' b : S, g a b) a := by
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem (show a ∈ (S : Set Site) from ha)]
      change (∑' b : Site, finiteRow L k S ω a b) = ∑' b : (S : Set Site), g a b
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
  have h0 : size (cluster (window S ω) 0) =
      (Auxiliary27.classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) o).card := by
    simpa only [ho] using size_window ρ ω o
  unfold g row crossK
  simp only [hmem]
  split_ifs
  · rw [h0, size_window ρ ω b, restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk,
      ENNReal.ofReal_mul (Bridge.interaction_nonneg L _),
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  · simp
noncomputable def finiteMoment (L k : ℕ) (S : Finset Site) (b : ℝ) : ℝ :=
  (∫⁻ ω, size (cluster (window S ω) 0) ^ k ∂percolationMeasure L b.toNNReal).toReal
noncomputable def finiteFlux (L k : ℕ) (S : Finset Site) (b : ℝ) : ℝ :=
  (∫⁻ ω, ∑' a : Site, ∑' c : Site, finiteRow L k S ω a c
    ∂percolationMeasure L b.toNNReal).toReal
theorem finiteFlux_clamp (L k : ℕ) (S : Finset Site) (t : ℝ) :
    finiteFlux L k S t = finiteFlux L k S t.toNNReal := by
  simp only [finiteFlux, Real.toNNReal_coe]
private theorem finiteMoment_eq {V : Type*} [Fintype V] [DecidableEq V]
    (L k : ℕ) (S : Finset Site) (ρ : V ≃ S) (o : V) (ho : (ρ o : Site) = 0) (β : ℝ≥0) :
    finiteMoment L k S β = ∑ η, finiteWeight (restrictedRate L ρ) β η *
      rootCard o (Auxiliary27.partition η) ^ k := by
  classical
  have he (ω : Config) : size (cluster (window S ω) 0) ^ k =
      ((Auxiliary27.classFinset (Auxiliary27.components (fun e => ω (liftBond ρ e))) o).card : ℝ≥0∞) ^ k := by
    simpa only [ho] using congrArg (· ^ k) (size_window ρ ω o)
  unfold finiteMoment
  simp_rw [Real.toNNReal_coe, he]
  rw [finite_integral L S ρ β (fun η => ((Auxiliary27.classFinset (Auxiliary27.components η) o).card : ℝ≥0∞) ^ k)
    (fun _ => ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
  simp_rw [Auxiliary27.partition_eq_blocks, rootCard_blocks, ENNReal.toReal_pow, ENNReal.toReal_natCast]
private theorem finiteFlux_eq {V : Type*} [Fintype V] [DecidableEq V]
    (L k : ℕ) (S : Finset Site) (ρ : V ≃ S) (o : V) (ho : (ρ o : Site) = 0) (β : ℝ≥0) :
    finiteFlux L k S β = ∑ η, finiteWeight (restrictedRate L ρ) β η *
      ∑ a : V, ∑ b : V, crossK k o (Auxiliary27.components η) (restrictedRate L ρ) a b := by
  classical
  let F (η : Auxiliary27.Bond V → Bool) :=
    ∑ a : V, ∑ b : V, ENNReal.ofReal (crossK k o (Auxiliary27.components η) (restrictedRate L ρ) a b)
  have hf (η : Auxiliary27.Bond V → Bool) :
      (F η).toReal =
        ∑ a : V, ∑ b : V, crossK k o (Auxiliary27.components η) (restrictedRate L ρ) a b := by
    unfold F
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun b _ => ENNReal.toReal_ofReal ?_
        unfold crossK
        split_ifs
        · exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2
            (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) k))
        · exact le_rfl
      · simp
    · simp
  unfold finiteFlux
  simp_rw [Real.toNNReal_coe, finiteRow_sum L k S ρ o ho]
  rw [finite_integral L S ρ β F (fun _ => by simp [F])]
  simp only [hf]
theorem finite_moment_deriv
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
    (L k : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (finiteMoment L k S) (finiteFlux L k S t) (Ici 0) t := by
  classical
  let V := ULift.{u} S
  let ρ : V ≃ S := Equiv.ulift
  let order : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : DecidableEq V := order.toDecidableEq
  let J := restrictedRate L ρ
  let o : V := ρ.symm ⟨0, h0⟩
  have ho : (ρ o : Site) = 0 := by simp [o]
  have h := h_merger_generator_deriv V inferInstance inferInstance J
    (fun _ => NNReal.coe_nonneg _) (fun π => rootCard o π ^ k) t ht
  simp only [← Auxiliary27.partition_eq_draft] at h
  simp_rw [← Auxiliary27.opening_sum_eq_block_generator J (fun π => rootCard o π ^ k),
    @finite_opening_sumK V inferInstance order k o J] at h
  have hd : HasDerivWithinAt
      (fun u => ∑ η, finiteWeight J u η * rootCard o (Auxiliary27.partition η) ^ k)
      (∑ η, finiteWeight J t η * ∑ a : V, ∑ b : V, crossK k o (Auxiliary27.components η) J a b)
      (Ici 0) t := h.hasDerivWithinAt
  apply (hd.congr_deriv ?_).congr_of_mem _ ht
  · have he := finiteFlux_eq L k S ρ o ho t.toNNReal
    rw [Real.coe_toNNReal t ht] at he
    exact he.symm
  · intro u hu
    have he := finiteMoment_eq L k S ρ o ho u.toNNReal
    rw [Real.coe_toNNReal u hu] at he
    exact he
theorem finiteFlux_continuous (L k : ℕ) (S : Finset Site) (h0 : (0 : Site) ∈ S) :
    Continuous (finiteFlux L k S) := by
  classical
  let J := restrictedRate L (Equiv.refl S)
  let o : S := ⟨0, h0⟩
  let P (t : ℝ) : ℝ := ∑ η, finiteWeight J t η *
    ∑ a : S, ∑ b : S, crossK k o (Auxiliary27.components η) J a b
  have hP : Continuous P := by
    apply continuous_finsetSum
    intro η _
    apply Continuous.mul _ continuous_const
    unfold finiteWeight
    apply continuous_finsetProd
    intro e _
    split_ifs <;> fun_prop
  have he : finiteFlux L k S = P ∘ fun t : ℝ => (t.toNNReal : ℝ) := by
    funext t
    exact (finiteFlux_clamp L k S t).trans
      (finiteFlux_eq L k S (Equiv.refl S) o rfl t.toNNReal)
  rw [he]
  exact hP.comp continuous_real_toNNReal.subtype_val
def boxSites (n : ℕ) : Finset Site :=
  Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))
theorem mem_boxSites (n : ℕ) (x : Site) : x ∈ boxSites n ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  rw [boxSites, Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩
theorem zero_boxSites (n : ℕ) : (0 : Site) ∈ boxSites n := by
  simp [mem_boxSites]
theorem eventually_subset_boxSites {A : Set Site} (hA : A.Finite) :
    ∀ᶠ n : ℕ in atTop, A ⊆ (boxSites n : Set Site) := by
  apply hA.eventually_all.2
  intro x _
  simp only [Finset.mem_coe, mem_boxSites]
  apply eventually_all.2
  intro i
  filter_upwards [eventually_ge_atTop (x i).natAbs] with n hn
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn
theorem lintegral_size_pow (L : ℕ) (β : ℝ≥0) (x : Site) (p : ℕ) :
    (∫⁻ ω, size (cluster ω x) ^ p ∂percolationMeasure L β) = volumeMoment L β p := by
  unfold volumeMoment
  rw [← (measurePreserving_shiftConfig L β x).lintegral_comp ((measurable_size x).pow_const p)]
  refine lintegral_congr fun ω => ?_
  simpa only [zero_add] using congrArg (· ^ p) (size_shift ω 0 x)
theorem pow_add_le (x y : ℝ≥0∞) (k : ℕ) : (x + y) ^ k ≤ 2 ^ k * (x ^ k + y ^ k) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ k ≤ (2 * y) ^ k := by
          gcongr
          rw [two_mul]
          exact add_le_add_left h y
      _ = 2 ^ k * y ^ k := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_left le_rfl
  · calc (x + y) ^ k ≤ (2 * x) ^ k := by
          gcongr
          rw [two_mul]
          exact add_le_add_right h x
      _ = 2 ^ k * x ^ k := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_right le_rfl
open Classical in
noncomputable def env (L k : ℕ) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  if a ∈ cluster ω 0 then rate L a b * (size (cluster ω 0) + size (cluster ω b)) ^ k else 0
theorem measurable_env (L k : ℕ) (a b : Site) : Measurable fun ω => env L k ω a b := by
  classical
  exact (measurable_const.mul (((measurable_size 0).add (measurable_size b)).pow_const k)).ite
    (measurable_mem 0 a) measurable_const
theorem env_mono (L k : ℕ) (a b : Site) : Monotone fun ω => env L k ω a b := by
  classical
  intro ω η h
  dsimp only [env]
  have hs (x : Site) : size (cluster ω x) ≤ size (cluster η x) :=
    ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono h x))
  split_ifs with ha hb
  · gcongr
    · exact hs 0
    · exact hs b
  · exact (hb (cluster_mono h 0 ha)).elim
  · exact bot_le
  · exact le_rfl
theorem row_le_env (L k : ℕ) (ω : Config) (a b : Site) : row L k ω a b ≤ env L k ω a b := by
  classical
  unfold row env
  by_cases ha : a ∈ cluster ω 0
  · by_cases hb : b ∈ cluster ω 0
    · simp [ha, hb]
    · simp only [ha, hb, not_false_eq_true, and_self, ↓reduceIte]
      exact mul_le_mul_right tsub_le_self _
  · simp [ha]
theorem finiteRow_le_env (L k : ℕ) (S : Finset Site) (ω : Config) (a b : Site) :
    finiteRow L k S ω a b ≤ env L k ω a b := by
  classical
  unfold finiteRow
  split_ifs
  · exact (row_le_env L k _ a b).trans (env_mono L k a b (window_le S ω))
  · exact bot_le
theorem lintegral_env_lt_top {L : ℕ} (hL : 1 ≤ L) (k : ℕ) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' a : Site, ∑' b : Site, env L k ω a b ∂percolationMeasure L β) < ⊤ := by
  classical
  let q (ω : Config) (a : Site) (A : Set Site) :=
    ∑' b : Site, rate L a b * (size A + size (cluster ω b)) ^ k
  have hm (x a : Site) : Measurable fun ω => q ω a (cluster ω x) :=
    Measurable.tsum fun b => measurable_const.mul
      (((measurable_size x).add (measurable_size b)).pow_const k)
  have hq (ω : Config) (a z : Site) (A : Set Site) :
      q (shiftConfig z ω) (a + z) ((· + z) '' A) = q ω a A := by
    have hsz : size ((· + z) '' A) = size A := by
      unfold size
      rw [(add_left_injective z).encard_image]
    unfold q
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun b => ?_
    show rate L (a + z) (b + z) * (size ((· + z) '' A) +
      size (cluster (shiftConfig z ω) (b + z))) ^ k = rate L a b * (size A + size (cluster ω b)) ^ k
    rw [hsz, size_shift]
    simp only [rate, add_sub_add_right_eq_sub]
  simp_rw [show ∀ (ω : Config) (a : Site),
      (∑' b, env L k ω a b) =
        (if a ∈ cluster ω 0 then q ω a (cluster ω 0) else 0) from
    fun ω a => by by_cases ha : a ∈ cluster ω 0 <;> simp [q, env, ha]]
  rw [reroot_rows L β q hm hq]
  have hab (x y : ℝ≥0∞) : x * (x + y) ^ k ≤ 2 ^ (k + 1) * (x ^ (k + 1) + y ^ (k + 1)) := by
    calc x * (x + y) ^ k ≤ (x + y) * (x + y) ^ k := by gcongr; exact le_self_add
      _ = (x + y) ^ (k + 1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_add_le x y (k + 1)
  calc
    _ ≤ ∫⁻ ω, ∑' b : Site, rate L 0 b *
        (2 ^ (k + 1) * (size (cluster ω 0) ^ (k + 1) + size (cluster ω b) ^ (k + 1)))
          ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      change size (cluster ω 0) *
        (∑' b : Site, rate L 0 b * (size (cluster ω 0) + size (cluster ω b)) ^ k) ≤ _
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun b => by
        rw [mul_left_comm]
        exact mul_le_mul_right (hab _ _) _
    _ = 2 ^ (k + 1) * (volumeMoment L β (k + 1) + volumeMoment L β (k + 1)) := by
      have hsum (b : Site) : Measurable fun ω : Config =>
          2 ^ (k + 1) * (size (cluster ω 0) ^ (k + 1) + size (cluster ω b) ^ (k + 1)) :=
        measurable_const.mul (((measurable_size 0).pow_const _).add ((measurable_size b).pow_const _))
      have hm' (b : Site) : Measurable fun ω : Config =>
          rate L 0 b * (2 ^ (k + 1) * (size (cluster ω 0) ^ (k + 1) +
            size (cluster ω b) ^ (k + 1))) := measurable_const.mul (hsum b)
      rw [lintegral_tsum fun b => (hm' b).aemeasurable]
      have he (b : Site) :
          (∫⁻ ω, rate L 0 b * (2 ^ (k + 1) * (size (cluster ω 0) ^ (k + 1) +
            size (cluster ω b) ^ (k + 1))) ∂percolationMeasure L β) =
          rate L 0 b * (2 ^ (k + 1) * (volumeMoment L β (k + 1) + volumeMoment L β (k + 1))) := by
        have hs2 : Measurable fun ω : Config =>
            size (cluster ω 0) ^ (k + 1) + size (cluster ω b) ^ (k + 1) :=
          ((measurable_size 0).pow_const _).add ((measurable_size b).pow_const _)
        rw [lintegral_const_mul _ (hsum b), lintegral_const_mul _ hs2,
          lintegral_add_left (f := fun ω : Config => size (cluster ω 0) ^ (k + 1))
            ((measurable_size 0).pow_const _), lintegral_size_pow, lintegral_size_pow]
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, rate_row L 0 hL, one_mul]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp))
      (ENNReal.add_lt_top.2 ⟨volumeMoment_lt_top hβ _, volumeMoment_lt_top hβ _⟩)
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
open Classical in
noncomputable def tailRow (L k : ℕ) (S : Finset Site) (ω : Config) (a b : Site) : ℝ≥0∞ :=
  if cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site) then 0 else env L k ω a b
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
theorem measurable_tailRow (L k : ℕ) (S : Finset Site) (a b : Site) :
    Measurable fun ω => tailRow L k S ω a b := by
  classical
  exact measurable_const.ite ((measurable_inside S 0).inter (measurable_inside S b))
    (measurable_env L k a b)
theorem tailRow_le (L k : ℕ) (S : Finset Site) (ω : Config) (a b : Site) :
    tailRow L k S ω a b ≤ env L k ω a b := by
  classical
  unfold tailRow
  split_ifs <;> simp
theorem tailRow_mono (L k : ℕ) (S : Finset Site) (a b : Site) :
    Monotone fun ω => tailRow L k S ω a b := by
  classical
  intro ω η h
  change tailRow L k S ω a b ≤ tailRow L k S η a b
  by_cases hη : cluster η 0 ⊆ (S : Set Site) ∧ cluster η b ⊆ (S : Set Site)
  · have hω : cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site) :=
      ⟨(cluster_mono h 0).trans hη.1, (cluster_mono h b).trans hη.2⟩
    simp [tailRow, hω, hη]
  · rw [show tailRow L k S η a b = env L k η a b by simp [tailRow, hη]]
    exact (tailRow_le L k S ω a b).trans (env_mono L k a b h)
theorem row_compare (L k : ℕ) (S : Finset Site) (ω : Config) (a b : Site) :
    (row L k ω a b ≤ finiteRow L k S ω a b + tailRow L k S ω a b) ∧
    (finiteRow L k S ω a b ≤ row L k ω a b + tailRow L k S ω a b) := by
  classical
  by_cases h : cluster ω 0 ⊆ (S : Set Site) ∧ cluster ω b ⊆ (S : Set Site)
  · have hb : b ∈ S := h.2 (mem_cluster_self ω b)
    have he : finiteRow L k S ω a b = row L k ω a b := by
      by_cases ha : a ∈ cluster ω 0
      · have ha' : a ∈ S := h.1 ha
        simp [finiteRow, ha', hb, row, cluster_window_eq S ω 0 h.1,
          cluster_window_eq S ω b h.2]
      · simp [finiteRow, row, cluster_window_eq S ω 0 h.1, ha]
    simp [he, tailRow, h]
  · exact ⟨by simpa only [tailRow, ite_eq_right_iff, h, imp_false, not_false_eq_true, ↓reduceIte] using
      (row_le_env L k ω a b).trans (le_add_left le_rfl),
      by simpa only [tailRow, ite_eq_right_iff, h, imp_false, not_false_eq_true, ↓reduceIte] using
      (finiteRow_le_env L k S ω a b).trans (le_add_left le_rfl)⟩
theorem eventually_zero_tail (L k : ℕ) (ω : Config)
    (hω : ∀ x : Site, (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Site, tailRow L k (boxSites n) ω a b = 0 := by
  classical
  obtain ⟨R, hR⟩ := (eventually_subset_boxSites (hω 0)).exists
  have hnear : ∀ᶠ n : ℕ in atTop, ∀ b ∈ boxSites (R + L), cluster ω b ⊆ (boxSites n : Set Site) :=
    (boxSites (R + L)).eventually_all.2 fun b _ => eventually_subset_boxSites (hω b)
  filter_upwards [eventually_subset_boxSites (hω 0), hnear] with n hn hne
  intro a b
  by_cases ha : a ∈ cluster ω 0
  · by_cases hb : b ∈ boxSites (R + L)
    · simp [tailRow, hn, hne b hb]
    · have hz : rate L a b = 0 := by
        have hfar : ¬ ∀ i, |(b - a) i| ≤ (L : ℤ) := by
          intro h
          apply hb
          rw [mem_boxSites]
          intro i
          have hc := (mem_boxSites R a).1 (hR ha) i
          have hd := h i
          simp only [Pi.sub_apply] at hd
          rw [abs_le] at hc hd ⊢
          push_cast
          constructor <;> linarith
        rw [rate, interaction, ite_eq_right_iff.2 (fun h => (hfar h.2).elim), ENNReal.ofReal_zero]
      simp [tailRow, env, hz]
  · simp [tailRow, env, ha]
theorem tail_integral_tendsto {L : ℕ} (hL : 1 ≤ L) (k : ℕ) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∑' a : Site, ∑' c : Site, tailRow L k (boxSites n) ω a c
      ∂percolationMeasure L b) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := percolationMeasure L b)]
  apply tendsto_lintegral_filter_of_dominated_convergence
    (fun ω => ∑' a : Site, ∑' c : Site, env L k ω a c)
  · exact Eventually.of_forall fun n => Measurable.tsum fun a => Measurable.tsum fun c =>
      measurable_tailRow L k (boxSites n) a c
  · exact Eventually.of_forall fun n => ae_of_all _ fun ω => tsum_le_tsum fun a =>
      tsum_le_tsum fun c => tailRow_le L k (boxSites n) ω a c
  · exact (lintegral_env_lt_top hL k hb).ne
  · filter_upwards [ae_finite_clusters hb] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_zero_tail L k ω hω] with n hn
    simp [hn]
noncomputable def latticeFlux (L k : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' a : Site, ∑' b : Site, row L k ω a b ∂percolationMeasure L β
theorem latticeFlux_lt_top {L : ℕ} (hL : 1 ≤ L) (k : ℕ) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : latticeFlux L k β < ⊤ :=
  (lintegral_mono fun ω => tsum_le_tsum fun a => tsum_le_tsum fun b =>
    row_le_env L k ω a b).trans_lt (lintegral_env_lt_top hL k hβ)
private theorem flux_difference {L : ℕ} (hL : 1 ≤ L) (k : ℕ) {β b : ℝ≥0}
    (hβb : β ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (S : Finset Site) :
    |finiteFlux L k S β - (latticeFlux L k β).toReal| ≤
      (∫⁻ ω, ∑' a : Site, ∑' c : Site, tailRow L k S ω a c ∂percolationMeasure L b).toReal := by
  let T (ω : Config) := ∑' a : Site, ∑' c : Site, tailRow L k S ω a c
  let F (ω : Config) := ∑' a : Site, ∑' c : Site, finiteRow L k S ω a c
  let G (ω : Config) := ∑' a : Site, ∑' c : Site, row L k ω a c
  let μ := percolationMeasure L β
  have hs := (ENNReal.coe_le_coe.2 hβb).trans_lt hb
  have hE := (lintegral_env_lt_top hL k hs).ne
  have hT : (∫⁻ ω, T ω ∂percolationMeasure L b) ≠ ⊤ :=
    ne_top_of_le_ne_top (lintegral_env_lt_top hL k hb).ne
      (lintegral_mono fun ω => tsum_le_tsum fun a => tsum_le_tsum fun c =>
        tailRow_le L k S ω a c)
  have hG : (∫⁻ ω, G ω ∂μ) ≠ ⊤ := (latticeFlux_lt_top hL k hs).ne
  have hF : (∫⁻ ω, F ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top hE
    (lintegral_mono fun ω => tsum_le_tsum fun a => tsum_le_tsum fun c =>
      finiteRow_le_env L k S ω a c)
  have hTm : Measurable T := Measurable.tsum fun a => Measurable.tsum fun c =>
    measurable_tailRow L k S a c
  have hTm' : Monotone T := fun _ _ h => tsum_le_tsum fun a => tsum_le_tsum fun c =>
    tailRow_mono L k S a c h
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
    exact tsum_le_tsum fun a => tsum_le_tsum fun c => (row_compare L k S ω a c).1
  have hFG := compare F G hG fun ω => by
    dsimp only [G, F, T]
    simp_rw [← tsum_add]
    exact tsum_le_tsum fun a => tsum_le_tsum fun c => (row_compare L k S ω a c).2
  simp only [finiteFlux, Real.toNNReal_coe]
  change |(∫⁻ ω, F ω ∂μ).toReal - (∫⁻ ω, G ω ∂μ).toReal| ≤ _
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem flux_uniform {L : ℕ} (hL : 1 ≤ L) (k : ℕ) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    TendstoUniformlyOn (fun n => finiteFlux L k (boxSites n))
      (fun t : ℝ => (latticeFlux L k t.toNNReal).toReal) atTop (Icc 0 (b : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have h := ((ENNReal.continuousAt_toReal (x := 0) ENNReal.zero_ne_top).tendsto.comp
    (tail_integral_tendsto hL k hb))
  rw [ENNReal.toReal_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm, Real.dist_eq]
  have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  simpa only [Real.coe_toNNReal t ht.1] using (flux_difference hL k htb hb (boxSites n)).trans_lt hn
theorem moment_limit {L : ℕ} (k : ℕ) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n => finiteMoment L k (boxSites n) β) atTop
      (𝓝 (volumeMoment L β k).toReal) := by
  have h : Tendsto (fun n => ∫⁻ ω, size (cluster (window (boxSites n) ω) 0) ^ k
      ∂percolationMeasure L β) atTop (𝓝 (volumeMoment L β k)) := by
    unfold volumeMoment
    apply tendsto_lintegral_filter_of_dominated_convergence (fun ω => size (cluster ω 0) ^ k)
    · exact Eventually.of_forall fun n =>
        ((measurable_size 0).comp (window_measurable (boxSites n))).pow_const k
    · exact Eventually.of_forall fun n => ae_of_all _ fun ω =>
        pow_le_pow_left' (ENat.toENNReal_le.2 (Set.encard_le_encard
          (cluster_mono (window_le (boxSites n) ω) 0))) k
    · exact (volumeMoment_lt_top hβ k).ne
    · filter_upwards [ae_finite_clusters hβ] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_subset_boxSites (hω 0)] with n hn
      rw [cluster_window_eq _ _ _ hn]
  simpa only [finiteMoment, Real.toNNReal_coe, Function.comp_def] using
    (ENNReal.continuousAt_toReal (volumeMoment_lt_top hβ k).ne).tendsto.comp h
theorem hasDerivWithinAt_of_flux_limit (chi G : ℝ → ℝ) (Fc Ff : ℕ → ℝ → ℝ) {β b : ℝ}
    (hβ0 : 0 ≤ β) (hβb : β < b) (hcont : ∀ n, Continuous (Ff n))
    (hfinite : ∀ n t, 0 ≤ t → HasDerivWithinAt (Fc n) (Ff n t) (Ici 0) t)
    (hu : TendstoUniformlyOn Ff G atTop (Icc 0 b))
    (hlim : ∀ t ∈ Icc 0 b, Tendsto (fun n => Fc n t) atTop (𝓝 (chi t)))
    (hclamp : ∀ t, G (max t 0) = G t) :
    HasDerivWithinAt chi (G β) (Ici 0) β := by
  have hGc : ContinuousOn G (Icc 0 b) := hu.continuousOn
    (Eventually.of_forall fun n => (hcont n).continuousOn).frequently
  have hing (t : ℝ) (ht : t ∈ Icc 0 b) : IntervalIntegrable G volume 0 t :=
    ((hGc.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hint (t : ℝ) (ht : t ∈ Icc 0 b) :
      (∫ u in 0..t, G u) = chi t - chi 0 := by
    have hlims : Tendsto (fun n => ∫ u in 0..t, Ff n u) atTop (𝓝 (∫ u in 0..t, G u)) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hden : 0 < t + 1 := by linarith [ht.1]
      have hε' : 0 < ε / (t + 1) := div_pos hε hden
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu _ hε'] with n hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hcont n).intervalIntegrable _ _)
        (hing t ht)]
      have hB := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun u => Ff n u - G u) (C := ε / (t + 1)) (fun u hu' => by
          rw [uIoc_of_le ht.1] at hu'
          rw [← dist_eq_norm, dist_comm]
          exact (hn u ⟨hu'.1.le, hu'.2.trans ht.2⟩).le)
      rw [sub_zero, abs_of_nonneg ht.1] at hB
      exact hB.trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith)
    have hfin (n : ℕ) : (∫ u in 0..t, Ff n u) = Fc n t - Fc n 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (fun u hu => (hfinite n u hu.1).continuousWithinAt.mono fun v hv => hv.1)
        (fun u hu => (hfinite n u hu.1.le).mono fun v hv => hu.1.le.trans hv.le)
        ((hcont n).intervalIntegrable _ _)
    simp_rw [hfin] at hlims
    exact tendsto_nhds_unique hlims
      ((hlim t ht).sub (hlim 0 ⟨le_rfl, hβ0.trans hβb.le⟩))
  have hnear : ContinuousOn G (Iio b) := by
    have he : G ∘ (fun t : ℝ => max t 0) = G := funext hclamp
    rw [← he]
    exact hGc.comp (by fun_prop) (fun t ht => ⟨le_max_right _ _, max_le ht.le (hβ0.trans hβb.le)⟩)
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hing β ⟨hβ0, hβb.le⟩)
    (hnear.stronglyMeasurableAtFilter isOpen_Iio _ hβb)
    (hnear.continuousAt (Iio_mem_nhds hβb))).add_const (chi 0)
  have he (t : ℝ) (ht : t ∈ Icc 0 b) :
      chi t = (∫ u in 0..t, G u) + chi 0 := by rw [hint t ht, sub_add_cancel]
  have hevent : chi =ᶠ[𝓝[Ici 0] β] (fun t => (∫ u in 0..t, G u) + chi 0) := by
    filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hβb)] with t ht htb
    exact he t ⟨ht, htb.le⟩
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq hevent (he β ⟨hβ0, hβb.le⟩)
end Z6.Auxiliary818
