module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Combinatorics.PivotalOrder
import Z6.Combinatorics.PivotalCutChain
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.External.BK
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux3

/-! # Middle cuts and the marked connection kernel -/

public section

open Classical MeasureTheory UnitAddTorus Set Filter
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

namespace Auxiliary1008

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

@[expose] noncomputable def mass (A : Set Site) : ℝ≥0∞ := A.encard

abbrev side (ω : Config) (u : Site) (e : Bond) :=
  cluster (Function.update ω e false) u

private theorem closed_le (ω : Config) (e : Bond) : Function.update ω e false ≤ ω := by
  intro f
  by_cases h : f = e <;> simp [h, Function.update_of_ne]

private theorem cluster_eq_of_le_of_internal_agreement {η ω : Config} (hle : η ≤ ω)
    (u : Site) (h : ∀ e : Bond, (∀ x ∈ e.val, x ∈ cluster ω u) → η e = ω e) :
    cluster η u = cluster ω u := by
  refine (cluster_mono hle u).antisymm ?_
  intro z hz
  induction hz with
  | refl => exact mem_cluster_self η u
  | @tail a b ha hab ih =>
    obtain ⟨hne, hopen⟩ := hab
    let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    have he := h e (Sym2.forall_mem_pair.mpr ⟨ha, ha.tail ⟨hne, hopen⟩⟩)
    exact ih.tail ⟨hne, he.trans hopen⟩

private theorem endpoints {ω : Config} {u v : Site} {e : Bond}
    (he : e ∈ pivotalBonds ω u v) :
    ∃ a ∈ side ω u e, ∃ b ∈ side ω v e, e.val = s(a, b) := by
  classical
  obtain ⟨σ, hσ, _, hu, hv, _, τ, hτ⟩ :=
    pivotal_cut_chain he.2.1 {e} (by
      intro f hf
      have h : f = e := by simpa using hf
      exact h.symm ▸ he)
  have hclosed : (fun f : Bond => if f ∈ ({e} : Finset Bond) then false else ω f) =
      Function.update ω e false := by
    funext f
    by_cases hf : f = e <;> simp [hf, Function.update_of_ne]
  have eq_cluster {A : Set Site} {z : Site}
      (hA : A ∈ clusters (Function.update ω e false)) (hz : z ∈ A) :
      cluster (Function.update ω e false) z = A := by
    obtain ⟨w, rfl⟩ := hA
    exact cluster_eq_of_mem hz
  have hu' := eq_cluster (hclosed ▸ hσ 0) hu
  have hv' := eq_cluster (hclosed ▸ hσ (Fin.last _)) hv
  let j : Fin ({e} : Finset Bond).card := ⟨0, by simp⟩
  obtain ⟨a, ha, b, hb, h⟩ := hτ j
  have hτe : (τ j).val = e := Finset.mem_singleton.mp (τ j).property
  have hfirst : j.castSucc = 0 := rfl
  have hlast : j.succ =
      Fin.last ({e} : Finset Bond).card := by ext; simp [j]
  rw [hfirst, ← hu'] at ha
  rw [hlast, ← hv'] at hb
  exact ⟨a, ha, b, hb, by simpa [hτe] using h⟩

private theorem side_strict_of_index {ω : Config} {u v : Site}
    (p : (TreeWitnesses.openGraph ω).Walk u v) (hp : p.IsPath)
    {e f : Bond} (he : e ∈ pivotalBonds ω u v) (hf : f ∈ pivotalBonds ω u v)
    (hef : p.edges.idxOf e.val < p.edges.idxOf f.val) :
    side ω u e ⊂ side ω u f := by
  have hne : e.val ≠ f.val := fun h => (ne_of_lt hef) (congrArg p.edges.idxOf h)
  have havoid := ((Auxiliary21.key ω e p hp.isTrail.edges_nodup
    (SimpleGraph.Reachable.refl _) (Auxiliary21.not_reach he)).2 f.val
      (Auxiliary21.mem_edges p hf) hne.symm).2 hef
  have hside : cluster (Function.update (Function.update ω e false) f false) u =
      side ω u e := cluster_eq_of_le_of_internal_agreement (closed_le _ _) _ (by
    intro g hg
    by_cases hgf : g = f
    · subst g
      obtain ⟨a, ha, b, _, hab⟩ := endpoints hf
      have hm : a ∈ f.val := by rw [hab]; exact Sym2.mem_mk_left _ _
      exact (havoid a hm ((SimpleGraph.reachable_iff_reflTransGen u a).2 (hg a hm))).elim
    · exact Function.update_of_ne hgf _ _)
  refine ⟨?_, ?_⟩
  · rw [← hside]
    exact cluster_mono (update_false_le_update_false (closed_le ω e) f) _
  · obtain ⟨a, _, b, hb, hab⟩ := endpoints he
    have hb' : b ∈ e.val := by rw [hab]; exact Sym2.mem_mk_right _ _
    have hreach := ((Auxiliary21.key ω f p hp.isTrail.edges_nodup
      (SimpleGraph.Reachable.refl _) (Auxiliary21.not_reach hf)).2 e.val
        (Auxiliary21.mem_edges p he) hne).1 hef b hb'
    exact fun hsub => he.2.2 ((hsub ((SimpleGraph.reachable_iff_reflTransGen u b).1 hreach)).trans
      ((mem_cluster_comm _ _ _).mp hb))

@[expose] noncomputable def rank (ω : Config) (u v : Site) (e : Bond) : ℕ :=
  {f ∈ pivotalBonds ω u v | side ω u f ⊆ side ω u e}.ncard

@[expose] def middle (m : ℕ) (ω : Config) (u v : Site) (e : Bond) : Prop :=
  m ≤ 3 * rank ω u v e ∧ 3 * rank ω u v e ≤ 2 * m

@[expose] def small (m : ℕ) (R : ℝ) (ω : Config) (u v : Site) : Prop :=
  ∃ e ∈ pivotalBonds ω u v, middle m ω u v e ∧
    mass (side ω u e) ⊓ mass (side ω v e) ≤ ENNReal.ofReal R

private theorem middle_count {m : ℕ} (hm : 2 ≤ m) {ω : Config} {u v : Site}
    (hN : m ≤ pivotalDist ω u v) :
    ∃ E : Finset Bond, 0 < E.card ∧ m ≤ 4 * E.card ∧
      ∀ e ∈ E, e ∈ pivotalBonds ω u v ∧ middle m ω u v e := by
  classical
  have hpiv : (pivotalBonds ω u v).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    change pivotalDist ω u v ≠ 0
    omega)
  obtain ⟨e, he⟩ := hpiv
  obtain ⟨p, hp⟩ := ((SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph ω) u v).2 he.2.1).exists_isPath
  let P := pivotalBonds ω u v
  have hP : P.Finite := pivotalBonds_finite he.2.1
  let f : Bond → ℕ := fun g => p.edges.idxOf g.val
  have hf : Set.InjOn f P := fun g hg k hk h => Subtype.ext
    ((List.idxOf_inj (Auxiliary21.mem_edges p hg)).mp h)
  let F := hP.toFinset.image f
  have hF : F.card = pivotalDist ω u v := by
    rw [Finset.card_image_of_injOn (fun _ hg _ hk h =>
      hf (hP.mem_toFinset.mp hg) (hP.mem_toFinset.mp hk) h)]
    exact (Set.ncard_eq_toFinset_card P hP).symm
  let q := F.orderIsoOfFin hF
  let t : P ≃ F := Equiv.ofBijective (fun g : P => ⟨f g, Finset.mem_image.mpr
      ⟨g, hP.mem_toFinset.mpr g.property, rfl⟩⟩)
    ⟨fun g k h => Subtype.ext (hf g.property k.property (congrArg Subtype.val h)),
      fun k => by
        obtain ⟨g, hg, h⟩ := Finset.mem_image.mp k.property
        exact ⟨⟨g, hP.mem_toFinset.mp hg⟩, Subtype.ext h⟩⟩
  let a : Fin (pivotalDist ω u v) ≃ P := q.toEquiv.trans t.symm
  have ha (j : Fin (pivotalDist ω u v)) : f (a j).val = (q j).val :=
    congrArg Subtype.val (Equiv.apply_symm_apply t (q j))
  have hr (j : Fin (pivotalDist ω u v)) : rank ω u v (a j) = j.val + 1 := by
    have hset :
        {g ∈ P | side ω u g ⊆ side ω u (a j)} =
          (fun i => (a i).val) '' (Set.Iic j) := by
      ext g
      constructor
      · rintro ⟨hg, hs⟩
        obtain ⟨i, hi⟩ := a.surjective ⟨g, hg⟩
        have hsEq : (a i).val = g := congrArg Subtype.val hi
        subst g
        refine ⟨i, Set.mem_Iic.mpr (le_of_not_gt (fun hj => ?_)), rfl⟩
        have hh : f (a j).val < f (a i).val := by
          rw [ha, ha]
          exact q.strictMono hj
        exact (side_strict_of_index p hp (a j).property (a i).property hh).2 hs
      · rintro ⟨i, hi, rfl⟩
        refine ⟨(a i).property, ?_⟩
        rcases (show i ≤ j from hi).lt_or_eq with hi | rfl
        · have hh : f (a i).val < f (a j).val := by
            rw [ha, ha]
            exact q.strictMono hi
          exact (side_strict_of_index p hp (a i).property (a j).property hh).1
        · exact Set.Subset.rfl
    unfold rank
    rw [show pivotalBonds ω u v = P from rfl, hset,
      Set.ncard_image_of_injective _ (f := fun i => (a i).val) (Subtype.val_injective.comp a.injective),
      ← Finset.coe_Iic, Set.ncard_coe_finset, Fin.card_Iic]
  let I := Finset.Icc ((m + 2) / 3 - 1) (2 * m / 3 - 1)
  have hI (k : I) : k.val < pivotalDist ω u v := by
    have hk := (Finset.mem_Icc.mp k.property).2
    omega
  let inj : I ↪ Bond :=
    ⟨fun k => a ⟨k, hI k⟩, fun k l h => Subtype.ext
      (congrArg Fin.val (a.injective (Subtype.ext h)))⟩
  let E := I.attach.map inj
  have hE : E.card = 2 * m / 3 - ((m + 2) / 3) + 1 := by
    simp only [E, Finset.card_map, Finset.card_attach, I, Nat.card_Icc]
    omega
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hE]
    omega
  · rw [hE]
    omega
  · intro g hg
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hg
    have hk := Finset.mem_Icc.mp k.property
    refine ⟨(a ⟨k, hI k⟩).property, ?_⟩
    change m ≤ 3 * rank ω u v (a ⟨k, hI k⟩) ∧ _
    rw [show inj k = (a ⟨k, hI k⟩).val from rfl, hr]
    change m ≤ 3 * (k.val + 1) ∧ 3 * (k.val + 1) ≤ 2 * m
    omega

@[expose] noncomputable def rate (L : ℕ) (b : ℝ≥0) : ℝ :=
  entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)

theorem rate_bounds {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (1 / 2 : ℝ) ≤ b) : 0 < rate L b ∧ rate L b ≤ 2 := by
  have hj := entryJ_pos hL
  have hgap : (b : ℝ) * entryJ L ≤ Real.exp ((b : ℝ) * entryJ L) - 1 := by
    linarith [Real.add_one_le_exp ((b : ℝ) * entryJ L)]
  have hb' : 0 < (b : ℝ) := by linarith
  have he := (mul_pos hb' hj).trans_le hgap
  exact ⟨div_pos hj he, (div_le_iff₀ he).mpr
    (by linarith [mul_le_mul_of_nonneg_right hb hj.le])⟩

@[expose] noncomputable def J (L : ℕ) (x : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (interaction L x)

@[expose] noncomputable def IJ (L : ℕ) (b : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ θ : UnitAddTorus (Fin 6),
    (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
      ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b

private noncomputable def smooth (L : ℕ) (b : ℝ≥0) : Site → ℝ≥0∞ :=
  J L ⋆ᵣ₊ volumeMarkedTwoPoint L b

private theorem Jneg (L : ℕ) (x : Site) : J L (-x) = J L x := by
  change ENNReal.ofReal (interaction L (-x)) = ENNReal.ofReal (interaction L x)
  rw [Bridge.interaction_neg]

private theorem Jmass {L : ℕ} (hL : 1 ≤ L) : ∑' x, J L x = 1 := by
  unfold J
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

private theorem smooth_parseval {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L b) :
    ∑' x, smooth L b x ^ 2 ≤
      (volumeMoment L b 2) ^ 2 * (IJ L b / ENNReal.ofReal (corrLength L b ^ 6)) := by
  let V := volumeMoment L b 2
  let Q := markedKernel L b
  let K := interaction L ⋆ᵣ₊ Q
  have hv : V ≠ ⊤ := (volumeMoment_lt_top hb 2).ne
  have hh (x : Site) : volumeMarkedTwoPoint L b x ≠ ⊤ := by
    have h := le_tsum (volumeMarkedTwoPoint L b) x
    rw [Auxiliary75.volumeMarked_sum] at h
    exact ne_top_of_le_ne_top hv h
  have hq0 (x : Site) : 0 ≤ Q x := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hQs := (Auxiliary75.marked_mass hb).1
  have hJs := Bridge.summable_interaction L
  have hJ0 := Bridge.interaction_nonneg L
  have hK := Auxiliary501.conv_summable hJ0 hq0 hJs hQs
  have hK0 := Auxiliary501.conv_nonneg hJ0 hq0
  have hQ (x : Site) : V * ENNReal.ofReal (Q x) = volumeMarkedTwoPoint L b x := by
    have hVpos : 0 < V.toReal := by
      rw [show V.toReal = chiReal L b * zetaReal L b from volumeSecondMoment_toReal_eq hb]
      exact mul_pos (chiReal_pos (by simpa using hb))
        (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb)))
    calc
      _ = ENNReal.ofReal V.toReal * ENNReal.ofReal (Q x) := by
        rw [ENNReal.ofReal_toReal hv]
      _ = ENNReal.ofReal (V.toReal * Q x) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ = _ := by
        change ENNReal.ofReal (V.toReal * ((volumeMarkedTwoPoint L b x).toReal / V.toReal)) = _
        rw [mul_div_cancel₀ _ hVpos.ne', ENNReal.ofReal_toReal (hh x)]
  have hs (x : Site) : smooth L b x = V * ENNReal.ofReal (K x) := by
    rw [smooth, show K x = (interaction L ⋆ᵣ₊ Q) x from rfl,
      Auxiliary501.ofReal_conv hJ0 hq0 hJs hQs, Auxiliary501.conv_eq, Auxiliary501.conv_eq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [mul_left_comm, hQ]
    rfl
  have hInt :
      (∫⁻ θ : UnitAddTorus (Fin 6),
        ‖∑' z, (K z : ℂ) • mFourier z θ‖ₑ ^ 2) =
      IJ L b / ENNReal.ofReal (corrLength L b ^ 6) := by
    have hnorm (θ : UnitAddTorus (Fin 6)) :
        ‖∑' z, (K z : ℂ) • mFourier z θ‖ₑ ^ 2 =
        (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) := by
      change ‖∑' z, ((interaction L ⋆ᵣ₊ Q) z : ℂ) • mFourier z θ‖ₑ ^ 2 = _
      rw [Auxiliary501.conv_hat hJs hQs (Bridge.interaction_neg L), eNorm_mul, mul_pow]
      change ‖markedKernelHat L b θ‖ₑ ^ 2 * _ = _
      conv_lhs => rw [Auxiliary426.marked_eq_re]
      rw [Auxiliary426.enorm_ofReal_sq, mul_comm]
      rfl
    simp_rw [hnorm]
    rw [IJ, nuMeasure, lintegral_smul_measure, smul_eq_mul, mul_comm,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top]
  have hp (x : Site) : smooth L b x ^ 2 =
      V ^ 2 * ENNReal.ofReal (K x ^ 2) := by rw [hs, mul_pow, ENNReal.ofReal_pow (hK0 x)]
  simp_rw [hp]
  rw [ENNReal.tsum_mul_left, Auxiliary501.parseval_real (c := K) hK, hInt]

private theorem shifted_smooth_le (L : ℕ) (b : ℝ≥0) (x y : Site) :
    ∑' z, smooth L b (z - x) * smooth L b (z - y) ≤
      ∑' z, smooth L b z ^ 2 := by
  let S := ∑' z, smooth L b z ^ 2
  have h := Auxiliary426.tsum_cs (f := fun z => smooth L b (z - x)) (g := fun z => smooth L b (z - y))
  have h₁ : (∑' z, smooth L b (z - x) ^ 2) = S := (Equiv.subRight x).tsum_eq (fun z => smooth L b z ^ 2)
  have h₂ : (∑' z, smooth L b (z - y) ^ 2) = S := (Equiv.subRight y).tsum_eq (fun z => smooth L b z ^ 2)
  rw [h₁, h₂, ← pow_two] at h
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp (by simpa only [ENNReal.rpow_two] using h)

private theorem diagram_le {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L b) (x y : Site) :
    ∑' a, ∑' c, smooth L b (a - x) * J L (c - a) * smooth L b (c - y) ≤
      (volumeMoment L b 2) ^ 2 * (IJ L b / ENNReal.ofReal (corrLength L b ^ 6)) := by
  calc
    _ = ∑' a : Site, ∑' r : Site, J L r *
        (smooth L b (a - x) * smooth L b (a - (y - r))) := by
      refine tsum_congr fun a => ?_
      rw [← (Equiv.addRight a).tsum_eq]
      refine tsum_congr fun r => ?_
      change smooth L b (a - x) * J L (r + a - a) * smooth L b (r + a - y) = _
      rw [add_sub_cancel_right]
      rw [show r + a - y = a - (y - r) by abel]
      ac_rfl
    _ = ∑' r : Site, J L r * ∑' a : Site, smooth L b (a - x) * smooth L b (a - (y - r)) := by
      rw [tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' r : Site, J L r * ∑' a, smooth L b a ^ 2 :=
      tsum_le_tsum fun r => mul_le_mul' le_rfl (shifted_smooth_le L b x (y - r))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right, Jmass hL, one_mul]
      exact smooth_parseval hb hξ

private theorem cluster_witness {ω : Config} {x z : Site} (hz : z ∈ cluster ω x) :
    ∃ F : Finset Bond, (∀ e ∈ F, ω e = true) ∧
      (∀ e ∈ F, ∀ w ∈ e.val, w ∈ cluster ω x) ∧
      ∀ η : Config, (∀ e ∈ F, η e = true) → z ∈ cluster η x := by
  classical
  induction hz with
  | refl => exact ⟨∅, by simp, by simp, fun η _ => mem_cluster_self η x⟩
  | @tail a b ha hab ih =>
    obtain ⟨F, hF, hends, hforce⟩ := ih
    obtain ⟨hne, hopen⟩ := hab
    let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    refine ⟨insert e F, ?_, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hopen
      · exact hF f hf
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact Sym2.forall_mem_pair.mpr ⟨ha, ha.tail ⟨hne, hopen⟩⟩
      · exact hends f hf
    · intro η hη
      exact (hforce η (fun f hf => hη f (Finset.mem_insert_of_mem hf))).tail
        ⟨hne, hη _ (Finset.mem_insert_self _ _)⟩

private def arm (u a z : Site) : Set Config :=
  {ω | a ∈ cluster ω u ∧ z ∈ cluster ω u}

private theorem arm_measurable (u a z : Site) : MeasurableSet (arm u a z) :=
  (Bridge.measurable_cluster u (measurableSet_mem a)).inter
    (Bridge.measurable_cluster u (measurableSet_mem z))

private theorem arm_upper (u a z : Site) : IsUpperSet (arm u a z) :=
  fun _ _ h hω => ⟨cluster_mono h u hω.1, cluster_mono h u hω.2⟩

private theorem two_arm_occurs {η ω : Config} (hle : η ≤ ω) {u v a c z w : Site}
    (hu : η ∈ arm u a z) (hv : η ∈ arm v c w) (hsep : v ∉ cluster η u) :
    ω ∈ DisjointOccurrence (arm u a z) (arm v c w) := by
  classical
  obtain ⟨F₁, h₁, h₁e, h₁f⟩ := cluster_witness hu.1
  obtain ⟨F₂, h₂, h₂e, h₂f⟩ := cluster_witness hu.2
  obtain ⟨H₁, k₁, k₁e, k₁f⟩ := cluster_witness hv.1
  obtain ⟨H₂, k₂, k₂e, k₂f⟩ := cluster_witness hv.2
  refine ⟨F₁ ∪ F₂, H₁ ∪ H₂, Finset.disjoint_left.mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hf
    obtain ⟨p, hp⟩ : ∃ p, p ∈ e.val := by
      induction e.val using Sym2.ind with
      | _ x y => exact ⟨x, Sym2.mem_mk_left _ _⟩
    have hp₁ := (Finset.mem_union.mp he).elim (fun h => h₁e e h p hp) (fun h => h₂e e h p hp)
    have hp₂ := (Finset.mem_union.mp hf).elim (fun h => k₁e e h p hp) (fun h => k₂e e h p hp)
    exact hsep (hp₁.trans ((mem_cluster_comm _ _ _).mp hp₂))
  · intro e he
    exact Bool.le_iff_imp.mp (hle e)
      ((Finset.mem_union.mp he).elim (h₁ e) (h₂ e))
  · intro e he
    exact Bool.le_iff_imp.mp (hle e)
      ((Finset.mem_union.mp he).elim (k₁ e) (k₂ e))
  · intro cfg h
    exact ⟨h₁f cfg (fun e he => h e (Finset.mem_union_left _ he)),
      h₂f cfg (fun e he => h e (Finset.mem_union_right _ he))⟩
  · intro cfg h
    exact ⟨k₁f cfg (fun e he => h e (Finset.mem_union_left _ he)),
      k₂f cfg (fun e he => h e (Finset.mem_union_right _ he))⟩

noncomputable def splitMass (ω : Config) (u v a c : Site) : ℝ≥0∞ :=
  if a ∈ cluster ω u ∧ c ∈ cluster ω v ∧ v ∉ cluster ω u then
    mass (cluster ω u) * mass (cluster ω v) else 0

private theorem splitMass_measurable (u v a c : Site) :
    Measurable fun ω => splitMass ω u v a c := by
  unfold splitMass
  exact Measurable.ite ((Bridge.measurable_cluster u (measurableSet_mem a)).inter
    ((Bridge.measurable_cluster v (measurableSet_mem c)).inter
      (Bridge.measurable_cluster u (measurableSet_mem v)).compl))
    ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster u)).mul
      (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster v))) measurable_const

private theorem arm_sum (L : ℕ) (b : ℝ≥0) (u a : Site) :
    ∑' z, percolationMeasure L b (arm u a z) = volumeMarkedTwoPoint L b (a - u) := by
  classical
  simp_rw [← lintegral_indicator_one (arm_measurable _ _ _)]
  have hm : MeasurableSet {ω : Config | a ∈ cluster ω u} :=
    Bridge.measurable_cluster u (measurableSet_mem a)
  rw [← lintegral_tsum (f := fun z => (arm u a z).indicator 1)
    (fun z => (measurable_const.indicator (arm_measurable u a z)).aemeasurable),
    ← Auxiliary426.marked_translate L b u a,
    ← lintegral_indicator hm]
  refine lintegral_congr fun ω => ?_
  by_cases ha : a ∈ cluster ω u
  · rw [Set.indicator_of_mem (show ω ∈ {η : Config | a ∈ cluster η u} from ha)]
    change (∑' z : Site, (arm u a z).indicator 1 ω) = mass (cluster ω u)
    rw [mass, ← ENNReal.tsum_set_one, tsum_subtype (cluster ω u) (fun _ => (1 : ℝ≥0∞))]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ cluster ω u <;> simp [arm, ha, hz]
  · rw [Set.indicator_of_notMem (show ω ∉ {η : Config | a ∈ cluster η u} from ha)]
    exact tsum_eq_zero_iff.mpr fun z => Set.indicator_of_notMem (fun (h : ω ∈ arm u a z) => ha h.1) _

private theorem splitMass_le (L : ℕ) (b : ℝ≥0) (U : Finset Site) (u v a c : Site) :
    ∫⁻ ω, splitMass (closeAt U ω) u v a c ∂percolationMeasure L b ≤
      volumeMarkedTwoPoint L b (a - u) * volumeMarkedTwoPoint L b (c - v) := by
  classical
  let E (z w : Site) : Set Config := closeAt U ⁻¹'
    ((arm u a z ∩ arm v c w) ∩ {ω | v ∉ cluster ω u})
  have hE (z w : Site) : MeasurableSet (E z w) :=
    (((arm_measurable u a z).inter (arm_measurable v c w)).inter
      (Bridge.measurable_cluster u (measurableSet_mem v)).compl).preimage (measurable_closeAt U)
  have hre (ω : Config) : splitMass (closeAt U ω) u v a c =
      ∑' z : Site, ∑' w : Site, (E z w).indicator (1 : Config → ℝ≥0∞) ω := by
    unfold splitMass
    split_ifs with h
    · have hmass (A : Set Site) : mass A = ∑' z, A.indicator (fun _ => (1 : ℝ≥0∞)) z :=
        (ENNReal.tsum_set_one A).symm.trans (tsum_subtype A (fun _ => (1 : ℝ≥0∞)))
      rw [hmass, hmass, ← ENNReal.tsum_mul_right]
      simp_rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => tsum_congr fun w => ?_
      by_cases hz : z ∈ cluster (closeAt U ω) u <;>
        by_cases hw : w ∈ cluster (closeAt U ω) v <;>
        simp [E, arm, h.1, h.2.1, h.2.2, hz, hw]
    · symm
      refine tsum_eq_zero_iff.mpr (fun z => tsum_eq_zero_iff.mpr (fun w => ?_))
      exact Set.indicator_of_notMem (fun (he : ω ∈ E z w) => h ⟨he.1.1.1, he.1.2.1, he.2⟩) _
  simp_rw [hre]
  rw [lintegral_tsum (f := fun z ω => ∑' w, (E z w).indicator 1 ω)
    (fun z => (Measurable.tsum (f := fun w => (E z w).indicator 1) fun w =>
      measurable_const.indicator (hE z w)).aemeasurable)]
  have hrow (z : Site) :
      (∫⁻ ω, ∑' w : Site, (E z w).indicator 1 ω ∂percolationMeasure L b) =
      ∑' w : Site, percolationMeasure L b (E z w) := by
    rw [lintegral_tsum (f := fun w => (E z w).indicator 1)
      (fun w => (measurable_const.indicator (hE z w)).aemeasurable)]
    exact tsum_congr (fun w => lintegral_indicator_one (hE z w))
  simp_rw [hrow, ← arm_sum L b u a, ← arm_sum L b v c]
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun z => tsum_le_tsum fun w =>
    (measure_mono (fun ω (h : ω ∈ E z w) =>
      two_arm_occurs (Auxiliary13.closeAt_le U ω) h.1.1 h.1.2 h.2)).trans
      (percolationMeasure_bk L b (arm_upper u a z) (arm_upper v c w))

theorem ae_supported (L : ℕ) (b : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L b, ∀ e : Bond, ω e = true → bondRate L e = entryJ L := by
  rw [ae_all_iff]
  intro e
  rcases Auxiliary218.bondRate_cases L e with h | h
  · have hz : percolationMeasure L b {ω | ω e = true} = 0 := by
      rw [Auxiliary218.percolation_eval_true, h]
      simp
    rw [ae_iff]
    exact measure_mono_null (fun _ hn => by
      by_contra he
      exact hn (fun ht => (he ht).elim)) hz
  · exact Eventually.of_forall (fun _ _ => h)

private theorem contact_rate {L : ℕ} {a c : Site} (hac : a ≠ c) :
    bondRate L (Auxiliary107.contact a c) = interaction L (c - a) := by
  rw [bondRate_eq, Auxiliary107.contact_val hac]
  rfl

private theorem closeAt_update (U : Finset Site) (ω : Config) (e : Bond) :
    Function.update (closeAt U ω) e false = closeAt U (Function.update ω e false) := by
  classical
  funext f
  by_cases h : f = e <;> by_cases ht : ∃ z ∈ U, z ∈ f.val <;>
    simp [closeAt, ht, h, Function.update_of_ne]

private theorem closeAt_cluster (U : Finset Site) (ω : Config) (u : Site)
    (h : ∀ z ∈ cluster ω u, z ∉ U) : cluster (closeAt U ω) u = cluster ω u := by
  classical
  apply cluster_eq_of_le_of_internal_agreement (Auxiliary13.closeAt_le U ω)
  intro e he
  have hn : ¬ ∃ z ∈ U, z ∈ e.val := fun ⟨z, hz, hze⟩ => h z (he z hze) hz
  simp [closeAt, hn]

noncomputable def cut (L : ℕ) (ω : Config) (u v a c : Site) : ℝ≥0∞ :=
  if J L (c - a) ≠ 0 ∧ ω (Auxiliary107.contact a c) = true then
    splitMass (Function.update ω (Auxiliary107.contact a c) false) u v a c else 0

private theorem cut_measurable (L : ℕ) (u v a c : Site) :
    Measurable fun ω => cut L ω u v a c := by
  classical
  have hc : MeasurableSet {ω : Config | ω (Auxiliary107.contact a c) = true} := by
    change MeasurableSet ((fun ω : Config => ω (Auxiliary107.contact a c)) ⁻¹' {true})
    exact (measurable_pi_apply (Auxiliary107.contact a c)) (measurableSet_singleton true)
  unfold cut
  by_cases h : J L (c - a) = 0
  · simp only [h, ne_eq, not_true_eq_false, false_and, ite_false]
    exact measurable_const
  · simp only [h, ne_eq, not_false_eq_true, true_and]
    exact Measurable.ite hc
      ((splitMass_measurable u v a c).comp measurable_update_left) measurable_const

noncomputable def cutSum (L : ℕ) (ω : Config) (u v : Site) : ℝ≥0∞ :=
  ∑' a : Site, ∑' c : Site, cut L ω u v a c

noncomputable def largeWeight (L m : ℕ) (R : ℝ) (ω : Config) (u v : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (4 / ((m : ℝ) * R ^ 2)) * cutSum L ω u v

theorem largeWeight_measurable (L m : ℕ) (R : ℝ) (u v : Site) :
    Measurable fun ω => largeWeight L m R ω u v :=
  (Measurable.tsum fun a => Measurable.tsum fun c => cut_measurable L u v a c).const_mul _

theorem one_le_largeWeight {L m : ℕ} (hL : 1 ≤ L) (hm : 2 ≤ m)
    {R : ℝ} (hR : 0 < R) {ω : Config} (hω : ∀ e, ω e = true → bondRate L e = entryJ L)
    (U : Finset Site) (u v : Site) (hv : v ∈ cluster ω u)
    (hU : ∀ z ∈ cluster ω u, z ∉ U)
    (hN : m ≤ pivotalDist ω u v) (hn : ¬ small m R ω u v) :
    1 ≤ largeWeight L m R (closeAt U ω) u v := by
  classical
  obtain ⟨E, _, hEcard, hE⟩ := middle_count hm hN
  choose a ha c hc heq using fun e : E => endpoints (hE e e.property).1
  have hac (e : E) : a e ≠ c e := by
    intro h
    exact (hE e e.property).1.2.2 ((ha e).trans ((mem_cluster_comm _ _ _).mp (h ▸ hc e)))
  have hcontact (e : E) : Auxiliary107.contact (a e) (c e) = e.val :=
    Subtype.ext ((Auxiliary107.contact_val (hac e)).trans (heq e).symm)
  have hinj : Function.Injective (fun e : E => (a e, c e)) := fun e f h =>
    Subtype.ext (by
      have h1 : a e = a f := congrArg Prod.fst h
      have h2 : c e = c f := congrArg Prod.snd h
      rw [← hcontact e, ← hcontact f, h1, h2])
  have hterm (e : E) : ENNReal.ofReal (R ^ 2) ≤
      cut L (closeAt U ω) u v (a e) (c e) := by
    have hP := (hE e e.property).1
    have hsize : ENNReal.ofReal R < mass (side ω u e) ⊓ mass (side ω v e) :=
      lt_of_not_ge (fun h => hn ⟨e, hP, (hE e e.property).2, h⟩)
    have hl (z : Site) (hz : z ∈ side ω u e) : z ∉ U := hU z (cluster_mono (closed_le ω e) u hz)
    have hr (z : Site) (hz : z ∈ side ω v e) : z ∉ U := hU z
      (hv.trans (cluster_mono (closed_le ω e) v hz))
    have hop : (closeAt U ω) e = true := by
      have hn' : ¬ ∃ z ∈ U, z ∈ e.val.val := by
        rintro ⟨z, hz, he⟩
        rw [heq e] at he
        rcases Sym2.mem_iff.mp he with rfl | rfl
        · exact hl _ (ha e) hz
        · exact hr _ (hc e) hz
      simp [closeAt, hn', hP.1]
    have hmass : ENNReal.ofReal (R ^ 2) ≤ mass (side ω u e) * mass (side ω v e) := by
      rw [pow_two, ENNReal.ofReal_mul hR.le]
      exact mul_le_mul' ((hsize.trans_le inf_le_left).le) ((hsize.trans_le inf_le_right).le)
    have hrate : J L (c e - a e) = ENNReal.ofReal (entryJ L) := by
      change ENNReal.ofReal (interaction L (c e - a e)) = _
      rw [← contact_rate (hac e), hcontact, hω _ hP.1]
    rw [cut, hrate, hcontact, ite_eq_left ⟨(ENNReal.ofReal_pos.mpr (entryJ_pos hL)).ne', hop⟩,
      closeAt_update, splitMass, closeAt_cluster U _ u hl, closeAt_cluster U _ v hr,
      ite_eq_left ⟨ha e, hc e, hP.2.2⟩]
    exact hmass
  let D := ENNReal.ofReal (R ^ 2)
  have hsum : (E.card : ℝ≥0∞) * D ≤ cutSum L (closeAt U ω) u v := by
    calc
      _ = ∑ _e ∈ E.attach, D := by simp [nsmul_eq_mul]
      _ ≤ ∑ e ∈ E.attach, cut L (closeAt U ω) u v (a e) (c e) :=
        Finset.sum_le_sum fun e _ => hterm e
      _ = ∑ p ∈ E.attach.image (fun e => (a e, c e)),
          cut L (closeAt U ω) u v p.1 p.2 :=
        (Finset.sum_image (f := fun (p : Site × Site) => cut L (closeAt U ω) u v p.1 p.2)
          (fun _ _ _ _ h => hinj h)).symm
      _ ≤ _ := by
        rw [cutSum, ← tsum_prod]
        exact sum_le_tsum _
  have hcE : (m : ℝ) / 4 ≤ (E.card : ℝ) := by
    have hcE' : (m : ℝ) ≤ 4 * (E.card : ℝ) := by exact_mod_cast hEcard
    linarith
  have hbase : ENNReal.ofReal ((m : ℝ) * R ^ 2 / 4) ≤
      (E.card : ℝ≥0∞) * D := by
    rw [show (m : ℝ) * R ^ 2 / 4 = ((m : ℝ) / 4) * R ^ 2 by ring,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' ((ENNReal.ofReal_le_ofReal hcE).trans_eq (ENNReal.ofReal_natCast _)) le_rfl
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpos : 0 < (m : ℝ) * R ^ 2 := by positivity
  have hunit : ENNReal.ofReal (4 / ((m : ℝ) * R ^ 2)) *
      ENNReal.ofReal ((m : ℝ) * R ^ 2 / 4) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hh : (4 / ((m : ℝ) * R ^ 2)) * ((m : ℝ) * R ^ 2 / 4) = 1 := by field_simp
    rw [hh, ENNReal.ofReal_one]
  rw [← hunit, largeWeight]
  exact mul_le_mul' le_rfl (hbase.trans hsum)

abbrev SwitchOne (L : ℕ) (b : ℝ≥0) : Prop :=
  ∀ e : Bond, bondRate L e = entryJ L → ∀ G : Config → ℝ≥0∞, Measurable G →
    ENNReal.ofReal (entryJ L) *
      (∫⁻ ω, (if ω e = false then G (Function.update ω e true) else 0)
        ∂percolationMeasure L b) =
    ENNReal.ofReal (rate L b) *
      (∫⁻ ω, (if ω e = true then G ω else 0) ∂percolationMeasure L b)

private theorem cut_integral {L : ℕ} {b : ℝ≥0} (hsw : SwitchOne L b)
    (hr : 0 < rate L b) (U : Finset Site) (u v a c : Site) :
    ∫⁻ ω, cut L (closeAt U ω) u v a c ∂percolationMeasure L b ≤
      J L (c - a) / ENNReal.ofReal (rate L b) *
        (volumeMarkedTwoPoint L b (a - u) * volumeMarkedTwoPoint L b (c - v)) := by
  classical
  by_cases hac : a = c
  · subst c
    simp [cut, J, interaction_eq_ite]
  let e := Auxiliary107.contact a c
  have he : Auxiliary107.contact a c = e := rfl
  by_cases hrate : bondRate L e = 0
  · have hj : J L (c - a) = 0 := by
      unfold J
      rw [← contact_rate hac, he, hrate, ENNReal.ofReal_zero]
    simp [cut, hj]
  have heRate := (Auxiliary218.bondRate_cases L e).resolve_left hrate
  by_cases hU : ∃ z ∈ U, z ∈ e.val
  · have hz (ω : Config) : closeAt U ω e = false := by simp [closeAt, hU]
    simp [cut, he, hz]
  let G (ω : Config) := splitMass (closeAt U (Function.update ω e false)) u v a c
  have hG : Measurable G := (splitMass_measurable u v a c).comp
    ((measurable_closeAt U).comp measurable_update_left)
  have hJ : J L (c - a) = ENNReal.ofReal (entryJ L) := by
    unfold J
    rw [← contact_rate hac, he, heRate]
  have hj0 : J L (c - a) ≠ 0 := by rw [hJ]; exact (ENNReal.ofReal_pos.mpr ((Auxiliary218.entryJ_nonneg' L).lt_of_ne' (hrate ∘ heRate.trans))).ne'
  have hopen (ω : Config) : cut L (closeAt U ω) u v a c =
      (if ω e = true then G ω else 0) := by
    have hc' : closeAt U ω e = ω e := by simp [closeAt, hU]
    simp only [cut, he, hc', closeAt_update, G, and_iff_right hj0]
  have hclosed (ω : Config) :
      (if ω e = false then G (Function.update ω e true) else 0) ≤ splitMass (closeAt U ω) u v a c := by
    split_ifs with h
    · have hh : Function.update (Function.update ω e true) e false = ω := by
        rw [Function.update_idem, ← h, Function.update_eq_self]
      simp only [G, hh, le_rfl]
    · exact zero_le
  simp_rw [hopen]
  have hr' : ENNReal.ofReal (rate L b) ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [show J L (c - a) / ENNReal.ofReal (rate L b) *
        (volumeMarkedTwoPoint L b (a - u) * volumeMarkedTwoPoint L b (c - v)) =
      (J L (c - a) * (volumeMarkedTwoPoint L b (a - u) * volumeMarkedTwoPoint L b (c - v))) /
        ENNReal.ofReal (rate L b) by simp only [div_eq_mul_inv]; ac_rfl]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hr') (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm, ← hsw e heRate G hG, ← hJ]
  exact mul_le_mul' le_rfl ((lintegral_mono hclosed).trans (splitMass_le L b U u v a c))

@[expose] noncomputable def connectionWeight (L m : ℕ) (R : ℝ) (ω : Config) (t v : Site) : ℝ≥0∞ :=
  ∑' u : Site, ∑' s : Site, (J L (v - u) * J L (s - t)) * largeWeight L m R ω u s

theorem connectionWeight_measurable (L m : ℕ) (R : ℝ) (t v : Site) :
    Measurable fun ω => connectionWeight L m R ω t v :=
  Measurable.tsum fun u => Measurable.tsum fun s =>
    (largeWeight_measurable L m R u s).const_mul _

@[expose] noncomputable def sourceFactor (L m : ℕ) (b : ℝ≥0) (R : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (4 / ((m : ℝ) * R ^ 2)) / ENNReal.ofReal (rate L b)) *
    ((volumeMoment L b 2) ^ 2 * (IJ L b / ENNReal.ofReal (corrLength L b ^ 6)))

private theorem smooth_sum (L : ℕ) (b : ℝ≥0) (t c : Site) :
    ∑' s : Site, J L (s - t) * volumeMarkedTwoPoint L b (c - s) = smooth L b (c - t) := by
  rw [smooth, Auxiliary501.conv_eq, ← (Equiv.addRight t).tsum_eq]
  refine tsum_congr fun s => ?_
  change J L (s + t - t) * volumeMarkedTwoPoint L b (c - (s + t)) = _
  rw [add_sub_cancel_right, show c - (s + t) = c - t - s by abel]

private theorem swap_sums (f : Site → Site → Site → Site → ℝ≥0∞) :
    (∑' u, ∑' s, ∑' a, ∑' c, f u s a c) = ∑' a, ∑' c, ∑' u, ∑' s, f u s a c := by
  calc
    _ = ∑' p : Site × Site, ∑' q : Site × Site, f p.1 p.2 q.1 q.2 := by simp_rw [tsum_prod']
    _ = _ := by rw [tsum_comm]; simp_rw [tsum_prod']

theorem connectionWeight_integral {L m : ℕ} {b : ℝ≥0} {R : ℝ} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L b)
    (hr : 0 < rate L b) (hsw : SwitchOne L b) (U : Finset Site) (t v : Site) :
    ∫⁻ ω, connectionWeight L m R (closeAt U ω) t v ∂percolationMeasure L b ≤
      sourceFactor L m b R := by
  let H := volumeMarkedTwoPoint L b
  let j := J L
  let f := ENNReal.ofReal (4 / ((m : ℝ) * R ^ 2)) / ENNReal.ofReal (rate L b)
  have hlarge (u s : Site) :
      ∫⁻ ω, largeWeight L m R (closeAt U ω) u s ∂percolationMeasure L b ≤
        f * ∑' a : Site, ∑' c : Site, (j (c - a) * (H (a - u) * H (c - s))) := by
    unfold largeWeight cutSum
    have hme (a c : Site) :
        Measurable fun ω => cut L (closeAt U ω) u s a c :=
      (cut_measurable L u s a c).comp (measurable_closeAt U)
    rw [lintegral_const_mul _ (Measurable.tsum fun a => Measurable.tsum fun c => hme a c),
      lintegral_tsum (fun a => (Measurable.tsum fun c => hme a c).aemeasurable)]
    simp_rw [lintegral_tsum (fun c => (hme _ c).aemeasurable)]
    dsimp only [f]
    simp_rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => tsum_le_tsum fun c => ?_
    refine (mul_le_mul' le_rfl (cut_integral hsw hr U u s a c)).trans_eq ?_
    simp only [j, H, div_eq_mul_inv]
    ac_rfl
  have hl (u s : Site) :
      Measurable fun ω => largeWeight L m R (closeAt U ω) u s :=
    (largeWeight_measurable L m R u s).comp (measurable_closeAt U)
  unfold connectionWeight
  rw [lintegral_tsum (fun u => (Measurable.tsum fun s => (hl u s).const_mul _).aemeasurable)]
  simp_rw [lintegral_tsum (fun s => ((hl _ s).const_mul _).aemeasurable),
    lintegral_const_mul _ (hl _ _)]
  calc
    _ ≤ ∑' u : Site, ∑' s : Site, (j (v - u) * j (s - t)) *
        (f * ∑' a : Site, ∑' c : Site, j (c - a) * (H (a - u) * H (c - s))) :=
      tsum_le_tsum fun u => tsum_le_tsum fun s => mul_le_mul' le_rfl (hlarge u s)
    _ = f * ∑' u : Site, ∑' s : Site, ∑' a : Site, ∑' c : Site,
        j (c - a) * ((j (u - v) * H (a - u)) * (j (s - t) * H (c - s))) := by
      simp_rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun u => tsum_congr fun s => tsum_congr fun a => tsum_congr fun c => ?_
      rw [show j (v - u) = j (u - v) by change J L (v - u) = _; rw [← neg_sub u v, Jneg]]
      ac_rfl
    _ = f * ∑' a : Site, ∑' c : Site, smooth L b (a - v) * j (c - a) * smooth L b (c - t) := by
      rw [swap_sums]
      congr 1
      refine tsum_congr fun a => tsum_congr fun c => ?_
      simp_rw [ENNReal.tsum_mul_left]
      rw [smooth_sum, mul_assoc, ENNReal.tsum_mul_right, smooth_sum]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (diagram_le hL hb hξ v t)

end Auxiliary1008

end Z6
