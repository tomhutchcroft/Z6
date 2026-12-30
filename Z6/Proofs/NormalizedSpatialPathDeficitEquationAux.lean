module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.ClusterShapeScoreDifference
import all Z6.Proofs.EntryInitialMarginsAndPathsAux
import Z6.Proofs.ClusterSizeBandIntensityDerivativeBoundAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import all Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.Rerooting
import Z6.Model.Monotonicity
import Z6.Bridge.Moments
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux

/-!
# Mixed differentiation of the spatial path hierarchy
On compact subcritical intervals away from zero we control the intensity derivatives by summable
weights with polynomial moments.
-/
public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6.Auxiliary565
noncomputable section
open Auxiliary545
variable {L n : ℕ} {b t : ℝ≥0}

private def score (L : ℕ) (a : ℝ) := (rangeCount L : ℝ) * (a⁻¹ + entryJ L)
private theorem score_nn (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) : 0 ≤ score L a :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (entryJ_pos hL).le)

private theorem incident_bound (L : ℕ) (A : Block) :
    ((Auxiliary218.finite_bonds L A.finite_toSet).toFinset.card : ℝ) ≤ sz A * rangeCount L := by
  let F := (Auxiliary218.finite_bonds L A.finite_toSet).toFinset
  have hs (e : F) : ∃ v w, e.1.1 = s(v, w) ∧ v ∈ A ∧ w - v ∈ Auxiliary797.steps L := by
    obtain ⟨hr,v,hv,ha⟩ := (Auxiliary218.finite_bonds L A.finite_toSet).mem_toFinset.mp e.2
    exact ⟨v, _, (Sym2.other_spec hv).symm, ha, Auxiliary797.displacement_mem (Sym2.other_spec hv).symm hr⟩
  choose v w he hv hw using hs
  let g (e : F) := (v e, w e - v e)
  have hg : Function.Injective g := by
    intro i j h
    have h₁ : v i = v j := congrArg Prod.fst h
    have h₂ : w i - v i = w j - v j := congrArg Prod.snd h
    exact Subtype.ext (Subtype.ext ((he i).trans (by rw [h₁,sub_left_inj.mp (show w i - v j = w j - v j by rw [h₁] at h₂; exact h₂),he j])))
  have hc : F.card ≤ (A ×ˢ Auxiliary797.steps L).card := by
    rw [← Fintype.card_coe F, ← Finset.card_univ, ← Finset.card_image_of_injective _ hg]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨hv e, hw e⟩
  rw [Finset.card_product,Auxiliary797.card_steps] at hc
  exact_mod_cast hc

private def wt (L : ℕ) (e : Bond) (q : Bool) (x : ℝ) :=
  if q = true then 1 - Real.exp (-x * bondRate L e) else Real.exp (-x * bondRate L e)

private theorem wt_bound (hL : 1 ≤ L) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (e : Bond) (y : Bool) :
    DifferentiableAt ℝ (wt L e y) x ∧ 0 ≤ wt L e y x ∧
    |deriv (wt L e y) x| ≤ (a⁻¹ + entryJ L) * wt L e y x := by
  have h : 0 ≤ bondRate L e := by
    rcases Auxiliary218.bondRate_cases L e with h|h
    · rw [h]
    rw [h]; exact (entryJ_pos hL).le
  have h' : bondRate L e ≤ entryJ L := by
    rcases Auxiliary218.bondRate_cases L e with h|h
    · rw [h]; exact (entryJ_pos hL).le
    rw [h]
  have hd := ((hasDerivAt_id' x).neg.mul_const (bondRate L e)).exp
  have h1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha.le.trans hx)) h)
  have hp := Real.exp_pos (-x * bondRate L e)
  cases y
  · have he : deriv (wt L e false) x = _ := hd.deriv
    rw [he]; simp only [wt,Bool.false_eq_true,ite_false,Pi.neg_apply]
    refine ⟨hd.differentiableAt,hp.le,?_⟩
    rw [abs_mul,abs_of_pos hp,abs_mul,abs_neg,abs_one,one_mul,abs_of_nonneg h,mul_comm]
    exact mul_le_mul_of_nonneg_right (h'.trans (le_add_of_nonneg_left (by positivity))) hp.le
  have he : deriv (wt L e true) x = _ := (hd.const_sub 1).deriv
  rw [he]; simp only [wt,ite_true,Pi.neg_apply]
  refine ⟨(hd.const_sub 1).differentiableAt,sub_nonneg.mpr h1,?_⟩
  rw [abs_neg,abs_mul,abs_of_pos hp,abs_mul,abs_neg,abs_one,one_mul,abs_of_nonneg h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (entryJ_pos hL).le)
    (sub_nonneg.mpr h1))
  rw [inv_mul_eq_div,le_div_iff₀ ha]
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x * bondRate L e)) hp.le
  rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero] at h2
  rw [← neg_mul] at h2
  nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hp.le h)]

private theorem shape_bound (hL : 1 ≤ L) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (U A : Block) (u : Auxiliary545.Site) (hu : u ∉ U) :
    let f (b : ℝ) := (percolationMeasure L b.toNNReal {ω | clusterOff U ω u = (A : Set Auxiliary545.Site)}).toReal
    DifferentiableAt ℝ f x ∧ |deriv f x| ≤ score L a * sz A * f x := by
  intro f
  have hfinite := Auxiliary218.finite_bonds L A.finite_toSet
  let F := hfinite.toFinset
  let extend (s : F → Bool) (e : Bond) : Bool := if he : e ∈ F then s ⟨e, he⟩ else false
  let S : Set (F → Bool) := {s | clusterOff U (extend s) u = (A : Set Site)}
  have hshape (b : ℝ≥0) :
      percolationMeasure L b {ω | clusterOff U ω u = (A : Set Site)} =
        percolationMeasure L b (cylinder F S) := by
    apply measure_congr
    filter_upwards [ae_open_has_positive_rate L b] with ω hω
    change clusterOff U ω u = (A : Set Site) ↔ clusterOff U (extend (F.restrict ω)) u = _
    rw [clusterOff_of_notMem hu, clusterOff_of_notMem hu]
    have hlocal (e : Bond) (he : ∃ a ∈ e.1, a ∈ (A : Set Site)) :
        closeAt U ω e = closeAt U (extend (F.restrict ω)) e := by
      have hraw : ω e = extend (F.restrict ω) e := by
        by_cases hf : e ∈ F
        · simp [extend, hf, Finset.restrict]
        · have hfalse : ω e = false := Bool.eq_false_of_not_eq_true fun ht =>
            hf (hfinite.mem_toFinset.mpr ⟨hω e ht, he⟩)
          simp [extend, hf, hfalse]
      simp only [closeAt, hraw]
    exact ⟨fun h => cluster_eq_of_incident_agreement h hlocal,
      fun h => cluster_eq_of_incident_agreement h fun e he => (hlocal e he).symm⟩
  let weight (b : ℝ) (e : Bond) (q : Bool) :=
    if q = true then 1 - Real.exp (-b * bondRate L e) else Real.exp (-b * bondRate L e)
  let T := S.toFinite.toFinset
  have hformula (b : ℝ) (hb : 0 ≤ b) :
      (percolationMeasure L b.toNNReal {ω | clusterOff U ω u = (A : Set Site)}).toReal =
        ∑ s ∈ T, ∏ e : F, weight b e (s e) := by
    let p := percolationProfile L b.toNNReal
    let μ (e : F) := ProbabilityTheory.bernoulliMeasure true false (p e)
    rw [hshape b.toNNReal]
    change (Measure.infinitePi (fun e : Bond =>
      ProbabilityTheory.bernoulliMeasure true false (p e)) (cylinder F S)).toReal = _
    rw [Measure.infinitePi_cylinder _ (S.toFinite.measurableSet)]
    change ((Measure.pi μ) S).toReal = _
    have hT : (T : Set (F → Bool)) = S := S.toFinite.coe_toFinset
    rw [← hT, ← sum_measure_singleton, ENNReal.toReal_sum (fun s _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simpa only [measureReal_def, weight, Real.coe_toNNReal _ hb] using
      bernoulli_singleton_real L b.toNNReal e (s e)
  let W (s : F → Bool) (b : ℝ) := ∏ e : F, wt L e (s e) b
  have he : f =ᶠ[𝓝 x] fun b => ∑ s ∈ T, W s b := by
    filter_upwards [eventually_gt_nhds (ha.trans_le hx)] with b hb using hformula b hb.le
  have hw (s : F → Bool) (e : F) := wt_bound hL ha hx e (s e)
  have hd s := HasDerivAt.fun_finsetProd (u := Finset.univ) fun e _ => (hw s e).1.hasDerivAt
  have hd' := (HasDerivAt.fun_sum (u := T) fun s _ => hd s).congr_of_eventuallyEq he
  refine ⟨hd'.differentiableAt,?_⟩
  rw [hd'.deriv, he.eq_of_nhds, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun s _ => ?_
  refine (Finset.abs_sum_le_sum_abs ..).trans <| le_trans (b :=
    ∑ _e : F, (a⁻¹ + entryJ L) * W s x) (Finset.sum_le_sum fun e _ => ?_) ?_
  · have hp := Finset.prod_nonneg (s := (Finset.univ.erase e)) (fun j _ => (hw s j).2.1)
    rw [smul_eq_mul,abs_mul,abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (hw s e).2.2 hp).trans_eq ?_
    conv_rhs => unfold W; rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
    ring
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc]
  have hj := entryJ_pos hL
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun e _ => (hw s e).2.1)
  exact (mul_le_mul_of_nonneg_right (incident_bound L A) (by positivity : 0 ≤ a⁻¹ + entryJ L)).trans_eq
    (by unfold score; ring)

private theorem p_bound (hL : 1 ≤ L) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (U A : Block) :
    let f (b : ℝ) := p L b.toNNReal U A
    DifferentiableAt ℝ f x ∧ |deriv f x| ≤ score L a * sz A * f x := by
  intro f
  by_cases h : Disjoint A U ∧ A.Nonempty
  · obtain ⟨u,hu⟩ := h.2
    have he (b : ℝ) : f b =
        (percolationMeasure L b.toNNReal {ω | clusterOff U ω u = (A : Set Auxiliary545.Site)}).toReal := by
      simp only [f,p,Auxiliary93.shapeProb,Auxiliary93.mem_shape_event hu]
    rw [funext he]
    exact shape_bound hL ha hx U A u (Finset.disjoint_left.mp h.1 hu)
  have he : f = fun _ => 0 := by
    funext b
    by_cases hd : Disjoint A U
    · have he := Finset.not_nonempty_iff_eq_empty.mp (fun hn => h ⟨hd,hn⟩)
      simp [f,p,he]
    simp [f,p,Auxiliary93.shapeProb_eq_zero hd]
  rw [he]
  simp

private theorem span_bound {U A : Block} (hp : p L b U A ≠ 0) {x y : Auxiliary545.Site}
    (hx : x ∈ A) (hy : y ∈ A) : ‖y-x‖ ≤ sz A * L := by
  have hm : percolationMeasure L b {ω | clusterOff U ω x = (A : Set Auxiliary545.Site)} ≠ 0 := by
    simp only [p,Auxiliary93.shapeProb,Auxiliary93.mem_shape_event hx] at hp
    exact fun h => hp (by rw [h,ENNReal.toReal_zero])
  obtain ⟨ω,hω,hc⟩ : ∃ ω, clusterOff U ω x = (A : Set Auxiliary545.Site) ∧ ∀ e, ω e = true → 0 < bondRate L e := by
    by_contra hn
    apply hm
    exact measure_eq_zero_iff_ae_notMem.mpr ((Auxiliary797.ae_supported L b).mono fun ω h he => hn ⟨ω,he,h⟩)
  change clusterOff U ω x = (A : Set Auxiliary545.Site) at hω
  by_cases h : x ∈ U
  · rw [clusterOff_of_mem h] at hω
    exact (show x ∈ (∅ : Set Auxiliary545.Site) from hω.symm ▸ Finset.mem_coe.mpr hx).elim
  rw [clusterOff_of_notMem h] at hω
  have reach : ∀ k : ℕ, k ≤ A.card → ∀ z ∈ cluster (closeAt U ω) x,
      (A.filter (fun u => ‖u-x‖ < ‖z-x‖)).card ≤ k → ‖z-x‖ ≤ (k : ℝ) * L := by
    intro k
    induction k with
    | zero =>
      intro _ z _ hz
      by_cases hzx : z = x
      · simp [hzx]
      exact False.elim ((not_lt_of_ge hz) (Finset.card_pos.mpr ⟨x,
        Finset.mem_filter.mpr ⟨hx,by simpa using norm_sub_pos_iff.mpr hzx⟩⟩))
    | succ k ih =>
      intro hk z hz hc'
      by_contra! hlt
      let r := (k : ℝ) * L
      have hpath : ∀ v ∈ cluster (closeAt U ω) x, r < ‖v-x‖ →
          ∃ u ∈ A, ∃ w ∈ A, ‖u-x‖ ≤ r ∧ r < ‖w-x‖ ∧ ‖w-u‖ ≤ L := by
        intro v hv
        change Relation.ReflTransGen _ _ _ at hv
        induction hv with
        | refl => intro hh; rw [sub_self,norm_zero] at hh; exact False.elim (hh.not_ge (by unfold r; positivity))
        | @tail u v hu huv hi =>
          intro hh
          rcases le_or_gt ‖u-x‖ r with hux|hux
          · refine ⟨u,Finset.mem_coe.mp (hω ▸ (show u ∈ cluster (closeAt U ω) x from hu)),
              v,Finset.mem_coe.mp (hω ▸ (show v ∈ cluster (closeAt U ω) x from hu.tail huv)),hux,hh,?_⟩
            obtain ⟨hne,he⟩ := huv
            have hr := hc ⟨s(u,v),Sym2.mk_isDiag_iff.not.mpr hne⟩ (by
              unfold closeAt at he; split at he <;> simp_all only [Bool.false_eq_true])
            rw [Auxiliary218.bondRate_mk,interaction] at hr
            split_ifs at hr with hv
            · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
                rw [Int.norm_eq_abs]; exact_mod_cast hv.2 i
            exact (lt_irrefl _ hr).elim
          exact hi hux
      rw [Nat.cast_succ,add_mul,one_mul] at hlt
      obtain ⟨u,hu,w,hw,hux,hwx,hw'⟩ := hpath z hz (by unfold r; linarith)
      have hwz : ‖w-x‖ < ‖z-x‖ := by
        unfold r at hux
        linarith [norm_sub_le_norm_sub_add_norm_sub w u x]
      have hcard : (A.filter (fun u => ‖u-x‖ < ‖w-x‖)).card <
          (A.filter (fun u => ‖u-x‖ < ‖z-x‖)).card := by
        refine Finset.card_lt_card ⟨?_,fun hf =>
          (lt_irrefl _) (Finset.mem_filter.mp (hf (Finset.mem_filter.mpr ⟨hw,hwz⟩))).2⟩
        exact fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          (Finset.mem_filter.mp hi).2.trans hwz⟩
      exact hwx.not_ge (ih (by omega) w (hω.symm ▸ Finset.mem_coe.mpr hw) (by omega))
  exact reach A.card le_rfl y (hω.symm ▸ Finset.mem_coe.mpr hy) (Finset.card_filter_le ..)

variable {a : ℝ} {ι : Type} {f : ι → ℝ → ℝ} {r : ι → ℝ}

private structure Regular (L : ℕ) (a : ℝ) (t : ℝ≥0) (f : ι → ℝ → ℝ) (r : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ r i
  pos : ∀ i x, 0 ≤ f i x
  big : ∀ i x, f i x ≠ 0 → 1 ≤ r i
  diff : ∀ i x, a ≤ x → DifferentiableAt ℝ (f i) x ∧
    |deriv (f i) x| ≤ score L a * r i * f i x
  mom : ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, x.toNNReal ≤ t →
    Summable (fun i => f i x * r i ^ k) ∧ ∑' i, f i x * r i ^ k ≤ C

private def Inside (L : ℕ) (r : ℝ) (A : Block) : Prop :=
  sz A ≤ r ∧ ∀ x ∈ A, ‖x‖ ≤ r * L
private def Fits (L : ℕ) (f : ι → ℝ → ℝ) (r : ι → ℝ) (A : ι → Block) :=
  ∀ i x, f i x ≠ 0 → Inside L (r i) (A i)

private def extend (L : ℕ) (f : ι → ℝ → ℝ) (U A : ι → Block) (i : ι × Block) (x : ℝ) :=
  f i.1 x * q L x.toNNReal (U i.1) (A i.1) i.2
private def radius (r : ι → ℝ) (i : ι × Block) := 3 * r i.1 * sz i.2

private theorem ext_data {A U : ι → Block} (hf : Regular L a t f r)
    (i : ι × Block) (x : ℝ) (h : extend L f U A i x ≠ 0) :
    f i.1 x ≠ 0 ∧ 1 ≤ r i.1 ∧ 1 ≤ sz i.2 ∧ r i.1 + 1 + sz i.2 ≤ radius r i := by
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
  have h3 := hf.big _ _ h1
  have h4 : 1 ≤ sz i.2 := by exact_mod_cast (valid h2).2.card_pos
  exact ⟨h1,h3,h4,by unfold radius; nlinarith⟩

private theorem ext_fit {A U : ι → Block} (hf : Regular L a t f r) (ha : Fits L f r A) :
    Fits L (extend L f U A) (radius r) Prod.snd := by
  rintro ⟨i,B⟩ x h
  obtain ⟨h1,h2,h3,h4⟩ := ext_data hf _ _ h
  obtain ⟨hp,hw⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2
  obtain ⟨u,hu,v,hv,hd⟩ := Auxiliary547.link (L := L) (A := A i) (B := B)
    (fun hz => hw (by simp [w,hz]))
  have hu' := (ha i x h1).2 u hu
  dsimp only at *
  refine ⟨by linarith,fun z hz => ?_⟩
  have hh := span_bound hp hv hz
  linarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) L),
    norm_le_norm_sub_add z v, norm_le_norm_sub_add v u]

private theorem old_fit {A U B : ι → Block} (hf : Regular L a t f r) (hb : Fits L f r B) :
    Fits L (extend L f U A) (radius r) (fun i => B i.1) := by
  intro i x h
  obtain ⟨h1,_,h3,h4⟩ := ext_data hf _ _ h
  have h5 : r i.1 ≤ radius r i := by linarith
  exact ⟨(hb _ _ h1).1.trans h5,fun z hz => ((hb _ _ h1).2 z hz).trans
    (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _))⟩

private theorem extend_reg (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hf : Regular L a t f r) (U A : ι → Block) (hA : Fits L f r A) :
    Regular L a t (extend L f U A) (radius r) := by
  refine ⟨fun i => mul_nonneg (mul_nonneg (by norm_num) (hf.nn _)) (Nat.cast_nonneg _),
    fun _ _ => mul_nonneg (hf.pos ..) (qp ..),fun i x h => ?_,?_,?_⟩
  · obtain ⟨_,h₁,h₂,h₃⟩ := ext_data hf i x h
    linarith
  · rintro ⟨i,B⟩ x hx
    let g (y : ℝ) := q L y.toNNReal (U i) (A i) B
    obtain ⟨hd,hb⟩ := hf.diff i x hx
    obtain ⟨hp,hs⟩ := p_bound hL ha hx (U i) B
    have hg : DifferentiableAt ℝ g x := hp.mul_const _
    have hq : |deriv g x| ≤ score L a * sz B * g x := by
      unfold g q
      rw [deriv_mul_const hp, abs_mul,abs_of_nonneg (show 0 ≤ w L (A i) B from ENNReal.toReal_nonneg),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs ENNReal.toReal_nonneg
    refine ⟨hd.fun_mul hg,?_⟩
    change |deriv (fun y => f i y * g y) x| ≤ _ * (f i x * g x)
    rw [deriv_fun_mul hd hg]
    have hfx := hf.pos i x
    have hgx : 0 ≤ g x := qp ..
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hgx,abs_of_nonneg hfx]
    refine (add_le_add (mul_le_mul_of_nonneg_right hb hgx)
      (mul_le_mul_of_nonneg_left hq hfx)).trans ?_
    by_cases hz : f i x * g x = 0
    · exact le_of_eq (by linear_combination (score L a * (r i + sz B - radius r (i,B))) * hz)
    obtain ⟨_,_,_,hr⟩ := ext_data hf (U := U) (A := A) (i,B) x hz
    dsimp only at hr
    nlinarith only [mul_le_mul_of_nonneg_right (show r i + sz B ≤ radius r (i,B) by linarith)
      (mul_nonneg (score_nn hL ha) (mul_nonneg hfx hgx))]
  intro k
  obtain ⟨C,hC⟩ := hf.mom (k+1)
  refine ⟨3^k * (C * M L t k),fun x hx => ?_⟩
  let c (i : ι) (B : Block) := q L x.toNNReal (U i) (A i) B * sz B ^ k
  have hm := mp L t k
  have hd := (hC x hx).1.mul_right (M L t k)
  have hh i : Summable (c i) ∧ f i x * r i ^ k * ∑' B, c i B ≤
      f i x * r i ^ (k+1) * M L t k := by
    obtain ⟨hs,he⟩ := qm hL ht hx (U i) (A i) k
    refine ⟨hs,?_⟩
    by_cases hz : f i x = 0
    · simp [hz]
    have h := he.trans (mul_le_mul_of_nonneg_right (hA i x hz).1 hm)
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (hf.pos i x) (pow_nonneg (hf.nn i) k))).trans_eq
      (by rw [pow_succ]; ring)
  have hs := spm (fun i => mul_nonneg (hf.pos i x) (pow_nonneg (hf.nn i) k))
    (fun _ _ => mul_nonneg (qp ..) (pow_nonneg (Nat.cast_nonneg _) k)) hd hh
  have eq : (fun i => extend L f U A i x * radius r i ^ k) =
      fun i : ι × Block => 3^k * (f i.1 x * r i.1 ^ k * c i.1 i.2) := by
    funext i; simp only [extend,radius,c,mul_pow]; ring
  rw [eq]
  refine ⟨hs.mul_left _,?_⟩
  rw [tsum_mul_left,hs.tsum_prod]
  simp only [tsum_mul_left]
  have hs' := hs.prod
  simp only [tsum_mul_left] at hs'
  exact mul_le_mul_of_nonneg_left ((hs'.tsum_le_tsum (fun i => (hh i).2) hd).trans
    (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hC x hx).2 hm)) (by positivity)

private theorem pull {κ : Type} (hf : Regular L a t f r) (e : κ ≃ ι) :
    Regular L a t (fun i => f (e i)) (fun i => r (e i)) := by
  refine ⟨fun i => hf.nn _,fun i => hf.pos _,fun i => hf.big _,fun i => hf.diff _,fun k => ?_⟩
  obtain ⟨C,hC⟩ := hf.mom k
  exact ⟨C,fun x hx => ⟨e.summable_iff.mpr (hC x hx).1,
    (e.tsum_eq (fun i => f i x * r i ^ k)).le.trans (hC x hx).2⟩⟩

private def mass (L : ℕ) {n : ℕ} [NeZero n] (A : Tuple n) (x : ℝ) := m L x.toNNReal 0 A

private theorem one_eq (L : ℕ) (A : Tuple 1) (x : ℝ) :
    mass L A x = p L x.toNNReal ∅ (A 0) * (Auxiliary155.siteWeight (A 0) 0).toReal := by
  rw [mass,m,pathWeight_one,ENNReal.toReal_one,mul_one]
  by_cases h : 0 ∈ A 0
  · have he : Auxiliary155.tupleEvent A = {ω | cluster ω 0 = (A 0 : Set Auxiliary545.Site)} := by
      ext ω
      exact ⟨fun hh => occ (hh.1 0) h, fun hh =>
        ⟨fun i => by rw [Subsingleton.elim i 0]; exact ⟨0,hh⟩,Function.injective_of_subsingleton _⟩⟩
    rw [he,measureReal_def,Auxiliary93.rootProb_eq,ite_eq_left h,p]
  simp [Auxiliary155.siteWeight,h]

private theorem root_data (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    Regular L a t (mass L (n := 1)) (fun A => sz (A 0)) ∧
    Fits L (mass L (n := 1)) (fun A => sz (A 0)) (fun A => A 0) := by
  have h0 {A : Tuple 1} {x : ℝ} (h : mass L A x ≠ 0) : 0 ∈ A 0 := by
    by_contra hn; simp [one_eq,Auxiliary155.siteWeight,hn] at h
  refine ⟨⟨fun _ => Nat.cast_nonneg _,fun _ _ => mn ..,fun i x h => ?_,?_,?_⟩,?_⟩
  · exact_mod_cast (Finset.card_pos.mpr ⟨0,h0 h⟩)
  · intro A x hx
    obtain ⟨hd,hb⟩ := p_bound hL ha hx ∅ (A 0)
    rw [funext (one_eq L A)]
    refine ⟨hd.mul_const _,?_⟩
    rw [deriv_mul_const hd,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg
  · intro k
    refine ⟨M L t k,fun x hx => ?_⟩
    have hb := subcrit hx ht
    let g (B : Block) := percolationMeasure L x.toNNReal {ω | cluster ω 0 = (B : Set Auxiliary545.Site)} *
      (B.card : ℝ≥0∞)^k
    have he : ∑' B, g B = volumeMoment L x.toNNReal k := by
      simpa only [g,volumeMoment,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe] using
        (lintegral_comp_cluster_eq_tsum hb (fun S => (S.encard : ℝ≥0∞)^k)).symm
    have hm : volumeMoment L x.toNNReal k ≤ volumeMoment L t k :=
      lintegral_cluster_mono L hx (Bridge.measurable_coe_encard.pow_const k)
        (fun _ _ h => pow_le_pow_left' (ENat.toENNReal_le.mpr (Set.encard_le_encard h)) k)
    have hs := ENNReal.summable_toReal (he.trans_ne (volumeMoment_lt_top hb k).ne)
    let e := Equiv.funUnique (Fin 1) Block
    have hle (A : Tuple 1) : mass L A x * sz (A 0)^k ≤ (g (e A)).toReal := by
      change _ ≤ (g (A 0)).toReal
      by_cases hz : 0 ∈ A 0
      · have hc : 1 ≤ sz (A 0) := by exact_mod_cast (Finset.card_pos.mpr ⟨_,hz⟩)
        simp only [one_eq,Auxiliary155.siteWeight,hz,ite_true,ENNReal.toReal_inv,g,Auxiliary93.rootProb_eq,
          ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,p,sz]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ENNReal.toReal_nonneg
          (inv_le_one_of_one_le₀ hc)) (by positivity)
      simp [one_eq,Auxiliary155.siteWeight,hz]
    have hs' := e.summable_iff.mpr hs
    have hs'' := Summable.of_nonneg_of_le (fun A =>
      mul_nonneg (mn ..) (pow_nonneg (Nat.cast_nonneg _) k)) hle hs'
    refine ⟨hs'',(hs''.tsum_le_tsum hle hs').trans ?_⟩
    rw [e.tsum_eq (fun B => (g B).toReal),← ENNReal.tsum_toReal_eq (fun B => by unfold g; finiteness),he]
    exact ENNReal.toReal_mono (volumeMoment_lt_top ht k).ne hm
  intro A x h
  refine ⟨le_rfl,fun z hz => ?_⟩
  simpa using span_bound (mul_ne_zero_iff.mp ((one_eq L A x) ▸ h : p L x.toNNReal ∅ (A 0) *
      (Auxiliary155.siteWeight (A 0) 0).toReal ≠ 0)).1 (h0 h) hz

private theorem paths (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) : ∃ r, Regular L a t (mass L (n := n+1)) r ∧
    ∀ j : Fin (n+1), Fits L (mass L (n := n+1)) r (fun A => A j) := by
  induction n with
  | zero =>
    obtain ⟨h,g⟩ := root_data hL ha ht
    exact ⟨_,h,fun j => by rw [show j = 0 by omega]; exact g⟩
  | succ n ih =>
    obtain ⟨r,hr,hf⟩ := ih
    let e := extE (n+1)
    have he : mass L (n := n+2) = fun i =>
        extend L (mass L (n := n+1)) pathUnion last (e.symm i) := by
      funext i x
      obtain ⟨⟨A,B⟩,rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      exact msnoc L _ A B
    have h := extend_reg hL ha ht hr pathUnion last (hf _)
    rw [he]
    refine ⟨_,pull h e.symm,?_⟩
    intro j i x hx
    obtain ⟨⟨A,B⟩,rfl⟩ := e.surjective i
    simp only [e.symm_apply_apply] at hx ⊢
    change Inside L _ ((Fin.snoc A B : Tuple (n+2)) j)
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ext_fit hr (hf _) _ _ hx
    | cast j => rw [Fin.snoc_castSucc]; exact old_fit hr (hf j) _ _ hx

private theorem envelope (hL : 1 ≤ L) (ha : 0 < a) (hat : a ≤ t) (hf : Regular L a t f r)
    (k : ℕ) : ∃ g : ι → ℝ, Summable g ∧ ∀ i x, x ∈ Icc a (t : ℝ) → f i x * r i ^ k ≤ g i := by
  have ht {x : ℝ} (hx : x ≤ t) : x.toNNReal ≤ t := by simpa using Real.toNNReal_mono hx
  let F i x := f i x * r i ^ k
  let H i x := score L a * (f i x * r i ^ (k+1))
  have hd i x (hx : a ≤ x) := (hf.diff i x hx).1
  have hc i : ContinuousOn (H i) (Icc a (t : ℝ)) := fun x hx =>
    (continuousAt_const.mul ((hd i x hx.1).continuousAt.mul continuousAt_const)).continuousWithinAt
  have hi i := (hc i).intervalIntegrable_of_Icc (μ := volume) hat
  have hn i x : 0 ≤ H i x := mul_nonneg (score_nn hL ha)
    (mul_nonneg (hf.pos ..) (pow_nonneg (hf.nn _) _))
  refine ⟨fun i => F i a + ∫ x in a..(t : ℝ), H i x, ((hf.mom k).choose_spec a (ht hat)).1.add ?_,?_⟩
  · obtain ⟨C,hC⟩ := hf.mom (k+1)
    apply summable_of_sum_le (c := ∫ _x in a..(t : ℝ), score L a * C)
      (fun i => intervalIntegral.integral_nonneg hat (fun x _ => hn i x))
    intro s
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    refine intervalIntegral.integral_mono_on hat (by rw [show (fun x => ∑ i ∈ s, H i x) = ∑ i ∈ s, H i by ext; simp]; exact IntervalIntegrable.sum s (fun i _ => hi i))
      intervalIntegrable_const (fun x hx => ?_)
    simp only [H,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (((hC x (ht hx.2)).1.sum_le_tsum s
      (fun i _ => mul_nonneg (hf.pos ..) (pow_nonneg (hf.nn _) _))).trans (hC _ (ht hx.2)).2)
      (score_nn hL ha)
  intro i x hx
  have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := F i) (g' := fun u => deriv (f i) u * r i ^ k) (φ := H i) hx.1
    (fun u hu => ((hd i u hu.1).continuousAt.mul continuousAt_const).continuousWithinAt)
    (fun u hu => ((hd i u hu.1.le).hasDerivAt.mul_const _).hasDerivWithinAt)
    ((hc i).integrableOn_Icc.mono_set (Icc_subset_Icc_right hx.2))
    (fun u hu => (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf.diff i u hu.1.le).2)
      (pow_nonneg (hf.nn _) k)).trans_eq (by unfold H; rw [pow_succ]; ring))
  exact sub_le_iff_le_add'.mp (hh.trans (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (ae_of_all _ (hn i)) (hi i)))

open InnerProductSpace
open Auxiliary896 (Controls)
private abbrev lap (g : Space → ℂ) := Laplacian.laplacian g 0

private theorem wave_cost (z : Auxiliary545.Site) {R : ℝ} (hr : 1 ≤ R) (hz : ‖z‖ ≤ 2 * R * L) :
    Auxiliary896.cost z ≤ ENNReal.ofReal ((1 + 24 * (L : ℝ)^2) * R^2) := by
  have hh : ‖latticeEuclid z‖^2 ≤ ∑ _i : Fin 6, (2 * R * L)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    simpa [latticeEuclid,Int.norm_eq_abs] using
      ((norm_le_pi_norm z i).trans hz)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  rw [Auxiliary896.cost,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

private theorem waves {R : ℝ} {X Y : Block} (hr : 1 ≤ R) (hx : Inside L R X) (hy : Inside L R Y) :
    Controls (fun k => V (-k) X * V k Y) (ENNReal.ofReal ((1 + 24 * (L : ℝ)^2) * R^4)) := by
  have he : (fun k => V (-k) X * V k Y) =
      fun k => ∑' x : (X : Set Auxiliary545.Site), ∑' y : (Y : Set Auxiliary545.Site), F16.latticePhase k (y.val-x.val) := by
    funext k; simp only [phase_sub,tsum_mul_left,tsum_mul_right]
    exact (congrArg₂ (· * ·) (Finset.tsum_subtype X (F16.latticePhase (-k)))
      (Finset.tsum_subtype Y (F16.latticePhase k))).symm
  rw [he]
  refine (Auxiliary896.controls_tsum (fun x : (X : Set Auxiliary545.Site) => Auxiliary896.controls_tsum (fun y : (Y : Set Auxiliary545.Site) =>
    (Auxiliary896.phase (y.val-x.val)).mono (wave_cost (L := L) (y.val-x.val) hr (by
      linarith [norm_sub_le y.val x.val,hx.2 x.val x.property,hy.2 y.val y.property]))))).mono ?_
  have hcard (A : Block) : Fintype.card (A : Set Auxiliary545.Site) = A.card :=
    (Fintype.card_congr (Equiv.refl A : (A : Set Auxiliary545.Site) ≃ A)).trans (Fintype.card_coe _)
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,hcard, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ R * (R * ((1 + 24 * (L : ℝ)^2) * R^2)) := by gcongr; exact hx.1; exact hy.1
    _ = _ := by ring

private theorem smooth {g : ι → Space → ℂ} {u : ι → ℝ} (hu : Summable u)
    (hg : ∀ i, Controls (g i) (ENNReal.ofReal (u i))) :
    (∀ z, Summable (fun i => g i z)) ∧ ContDiff ℝ 2 (fun z => ∑' i, g i z) ∧
      HasSum (fun i => lap (g i)) (lap (fun z => ∑' i, g i z)) := by
  have hd (i) : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (g i) := (hg i ENNReal.ofReal_ne_top).1
  have bound (k : ℕ) (i : ι) (z : Space) (hk : (k : ℕ∞) ≤ 2) :
      ‖iteratedFDeriv ℝ k (g i) z‖ ≤ |u i| := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((hg i ENNReal.ofReal_ne_top).2 k (by exact_mod_cast hk) z)
    rw [toReal_eNorm,ENNReal.toReal_ofReal'] at h
    exact h.trans (max_le (le_abs_self _) (abs_nonneg _))
  have hs (_ : ℕ) (_ : True) := hu.abs
  refine ⟨fun z => .of_norm_bounded hu.abs fun i => by
    simpa only [norm_iteratedFDeriv_zero] using bound 0 i z (by simp),
    contDiff_tsum hd (fun k _ => hs k trivial) bound,?_⟩
  let e := EuclideanSpace.basisFun (Fin 6) ℝ
  have hh : HasSum (fun i => iteratedFDeriv ℝ 2 (g i) 0)
      (iteratedFDeriv ℝ 2 (fun z => ∑' i, g i z) 0) := by
    rw [iteratedFDeriv_tsum_apply hd (fun k _ => hs k trivial) bound (by simp)]
    exact (Summable.of_norm_bounded hu.abs (fun i => bound 2 i 0 (by simp))).hasSum
  simp only [lap,laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  exact hasSum_sum fun j _ => ContinuousMultilinearMap.hasSum_eval hh ![e j,e j]

private def Mixed (F : ℝ → Space → ℂ) (x : ℝ) : Prop :=
  ∃ D : Space → ℂ, ContDiff ℝ 2 (F x) ∧ ContDiff ℝ 2 D ∧
    (∀ z, HasDerivAt (fun y => F y z) (D z) x) ∧
    HasDerivAt (fun y => (lap (F y)).re) (lap D).re x

private def total (f : ι → ℝ → ℝ) (G : ι → Space → ℂ) (x : ℝ) (z : Space) :=
  ∑' i, (f i x : ℂ) * G i z

private theorem series_data (hL : 1 ≤ L) (ha : 0 < a) (hf : Regular L a t f r)
    {G : ι → Space → ℂ} {k : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ i x, f i x ≠ 0 → Controls (G i) (ENNReal.ofReal (C * r i^k)))
    {x : ℝ} (hx : x ∈ Ioo a (t : ℝ)) :
    (∀ z, Summable (fun i => (f i x : ℂ) * G i z)) ∧ Mixed (total f G) x := by
  let F i (u : ℝ) (z : Space) := (u : ℂ) * G i z
  let H i (u : ℝ) := u * (lap (G i)).re
  have scale (i : ι) (u : ℝ) (hu : u ≠ 0 → ∃ y, f i y ≠ 0) :
      Controls (F i u) (ENNReal.ofReal (|u| * (C * r i ^ k))) ∧
      (lap (F i u)).re = H i u := by
    by_cases hz : u = 0
    · simp [hz,F,H,lap,Controls]; exact contDiff_const
    obtain ⟨y,hy⟩ := hu hz
    have h := hg i y hy
    refine ⟨?_,?_⟩
    · rw [ENNReal.ofReal_mul (abs_nonneg _),← Real.norm_eq_abs,← Complex.norm_real,ofReal_norm]
      exact h.scale _
    change (Laplacian.laplacian ((u : ℂ) • G i) 0).re = _
    rw [laplacian_smul _ (h ENNReal.ofReal_ne_top).1.contDiffAt]
    simp [H,lap]
  have sd (u : ι → ℝ) (hu : ∀ i, u i ≠ 0 → ∃ y, f i y ≠ 0)
      (hs : Summable (fun i => |u i| * (C * r i ^ k))) :
      (∀ z, Summable (fun i => F i (u i) z)) ∧
      ContDiff ℝ 2 (fun z => ∑' i, F i (u i) z) ∧
      HasSum (fun i => H i (u i)) (lap (fun z => ∑' i, F i (u i) z)).re := by
    obtain ⟨h₁,h₂,h₃⟩ := smooth hs (fun i => (scale i _ (hu i)).1)
    exact ⟨h₁,h₂,(h₃.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous).congr_fun
      (fun i => (scale i _ (hu i)).2.symm)⟩

  have base (y : ℝ) (hy : y ∈ Ioo a (t : ℝ)) := sd (fun i => f i y)
    (fun i hi => ⟨y,hi⟩) (by
      simp only [abs_of_nonneg (hf.pos _ y),mul_left_comm (f _ y) C]
      exact ((hf.mom k).choose_spec y (by simpa using Real.toNNReal_mono hy.2.le)).1.mul_left C)
  obtain ⟨g,hg₁,hg₂⟩ := envelope hL ha (hx.1.trans hx.2).le hf (k+1)
  let u i := score L a * C * g i
  have hu : Summable u := hg₁.mul_left _
  have d (i : ι) y (hy : y ∈ Ioo a (t : ℝ)) := hf.diff i y hy.1.le
  have dn i y (hy : y ∈ Ioo a (t : ℝ)) (h : deriv (f i) y ≠ 0) : ∃ z, f i z ≠ 0 := by
    refine ⟨y,fun he => ?_⟩
    have := (d i y hy).2
    rw [he,mul_zero] at this
    exact h (abs_nonpos_iff.mp this)
  have le i y (hy : y ∈ Ioo a (t : ℝ)) : |deriv (f i) y| * (C * r i ^ k) ≤ u i := by
    refine (mul_le_mul_of_nonneg_right (d i y hy).2
      (mul_nonneg hc (pow_nonneg (hf.nn _) _))).trans ?_
    exact le_trans (le_of_eq (by rw [pow_succ]; ring))
      (mul_le_mul_of_nonneg_left (hg₂ i y (Ioo_subset_Icc_self hy))
        (mul_nonneg (score_nn hL ha) hc))
  obtain ⟨_,hcd,hlap⟩ := sd (fun i => deriv (f i) x) (fun i => dn i x hx)
    (Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _)
      (mul_nonneg hc (pow_nonneg (hf.nn i) _))) (fun i => le i x hx) hu)
  refine ⟨(base x hx).1,_,(base x hx).2.1,hcd,fun z => ?_,?_⟩
  · refine hasDerivAt_tsum_of_isPreconnected (g := fun i y => F i (f i y) z)
      (g' := fun i y => F i (deriv (f i) y) z) hu isOpen_Ioo (convex_Ioo ..).isPreconnected
      (fun i y hy => (d i y hy).1.hasDerivAt.ofReal_comp.mul_const _) ?_ hx ((base x hx).1 z) hx
    intro i y hy
    have h := (scale i _ (dn i y hy)).1.val z
    rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _)
      (mul_nonneg hc (pow_nonneg (hf.nn i) _)))] at h
    exact h.trans (le i y hy)
  rw [← hlap.tsum_eq]
  refine (hasDerivAt_tsum_of_isPreconnected (g := fun i y => H i (f i y))
    (g' := fun i y => H i (deriv (f i) y)) (hu.mul_left 6) isOpen_Ioo (convex_Ioo ..).isPreconnected
    (fun i y hy => (d i y hy).1.hasDerivAt.mul_const _) ?_ hx (base x hx).2.2.summable hx).congr_of_eventuallyEq ?_
  swap
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (base y hy).2.2.tsum_eq.symm
  intro i y hy
  obtain ⟨h,h'⟩ := scale i _ (dn i y hy)
  have hh := h.curvature ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (mul_nonneg hc (pow_nonneg (hf.nn _) _)))] at hh
  rw [Real.norm_eq_abs,← h']
  exact hh.trans (mul_le_mul_of_nonneg_left (le i y hy) (by norm_num))

private theorem cycle_smooth (hL : 1 ≤ L) (ha : 0 < a)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ) ∈ Ioo a (t : ℝ)) (n : ℕ) :
    ContDiff ℝ 2 (phasedCycleSum L b (n+2) 1) := by
  obtain ⟨r,hr,hf⟩ := paths hL ha ht (n+1)
  let G (A : Tuple (n+2)) k := Auxiliary545.close L k A
  have hg (A : Tuple (n+2)) (x) (h : mass L A x ≠ 0) :
      Controls (G A) (ENNReal.ofReal ((1 + 24 * (L : ℝ)^2) * r A ^ 5)) := by
    refine ((waves (hr.big A x h) (hf 0 A x h) (hf 1 A x h)).scale
      (w L (last A) (A 0) : ℂ)).mono ?_
    rw [← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right ((wl hL _ _).trans (hf (Fin.rev 0) A x h).1)
      (by positivity : 0 ≤ (1 + 24 * (L : ℝ)^2) * r A ^ 4)).trans_eq (by ring)
  obtain ⟨hs,_,hd,_⟩ := series_data hL ha hr (by positivity) hg hb
  have he : phasedCycleSum L b (n+2) 1 = total (mass L) G b := by
    funext k
    rw [← cbr (subcrit (show b ≤ t by exact_mod_cast hb.2.le) ht)]
    have h := hs k
    simp only [mass,Real.toNNReal_coe] at h
    simpa only [total,mass,Real.toNNReal_coe] using
      (bracket (f := fun A => G A k) h).2.tsum_eq.symm
  exact he.symm ▸ hd

variable [NeZero n]
private abbrev Idx (n : ℕ) := (Tuple n × Block) × Block
private def side (L : ℕ) (U : Tuple n × Block → Block) :=
  extend L (extend L (mass L (n := n)) pathUnion (fun A => A 0)) U (fun i => last i.1)
private def factor (i : Idx n) (k : Space) := V (-k) i.1.2 * V k i.2
private abbrev del₁ (i : Tuple n × Block) := pathUnion i.1
private abbrev del₂ (i : Tuple n × Block) := pathUnion i.1 ∪ i.2

private theorem sides (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (U : Tuple n × Block → Block) {x : ℝ} (hx : x ∈ Ioo a (t : ℝ)) :
    (∀ k, Summable (fun i => (side L U i x : ℂ) * factor i k)) ∧
    Mixed (total (side L U) factor) x := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨r,hr,hf⟩ := paths hL ha ht n
    have h₁ := extend_reg hL ha ht hr pathUnion (fun A => A 0) (hf 0)
    have h₂ := extend_reg hL ha ht h₁ U (fun i => last i.1) (old_fit hr (hf _))
    exact series_data hL ha h₂ (G := factor) (k := 4) (C := 1 + 24 * (L : ℝ)^2)
      (by positivity) (fun i y h => waves (h₂.big i y h)
        (old_fit h₁ (ext_fit hr (hf 0)) i y h)
        (ext_fit h₁ (old_fit hr (hf _)) i y h)) hx

private theorem side_eq (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] {x : ℝ} (hx : x ∈ Ioo a (t : ℝ)) :
    phasedPathDeficit L x.toNNReal n =
      total (side L (del₁ (n := n))) factor x - total (side L (del₂ (n := n))) factor x := by
  have hb := subcrit (show x.toNNReal ≤ t by simpa using Real.toNNReal_mono hx.2.le) ht
  funext k
  have h₁ := (sides hL ha ht (del₁ (n := n)) hx).1 k
  have h₂ := (sides hL ha ht (del₂ (n := n)) hx).1 k
  have he : endF (n := n) L x.toNNReal k = H L x.toNNReal k :=
    reveal hb k fun U u v => (exterior_deficit_by_root_exposure_of_inputs
      (fun _ _ _ _ _ h => cluster_conditioning_indep _ _ _ _ h) L _ hb U u v 1 k).2.2.2.2.2
  change rootBracketComplex L _ (F16.pathSum L n (endF L x.toNNReal k)) = _ - _
  rw [he,← (hsum hL hb k _ hb).tsum_eq]
  unfold total
  rw [← h₁.tsum_sub h₂,(h₁.sub h₂).tsum_prod]
  have hh := (h₁.sub h₂).prod
  rw [hh.tsum_prod]
  refine tsum_congr fun A => ?_

  let C := last A
  let U := pathUnion A

  have hs (_X : Block) (D : Block) :=
    (series hL hb le_rfl D C (k := 1) zero_le_one (f := V k) (fun Y => by simpa using vs k Y)).1.summable
  simp only [term,H,F,test,inc,T]
  rw [← tsum_mul_left]
  refine tsum_congr fun X => ?_
  rw [← (hs X U).tsum_sub (hs X (U ∪ X)),← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun Y => ?_
  simp only [side,extend,mass,del₁,del₂,factor,Complex.ofReal_mul]
  ring

/-- The intensity derivative commutes with the real Laplacian of a phased path, and the cycle term has
two continuous frequency derivatives. -/
theorem mixed_path (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < (b : ℝ))
    (n : ℕ) [NeZero n] :
    ContDiff ℝ 2 (phasedCycleSum L b (n+2) 1) ∧
    ∃ D : EuclideanSpace ℝ (Fin 6) → ℂ, ContDiff ℝ 2 D ∧
      (∀ z, HasDerivAt (fun y : ℝ => phasedPathDeficit L y.toNNReal n z) (D z) (b : ℝ)) ∧
      HasDerivAt (fun y : ℝ => (Laplacian.laplacian (phasedPathDeficit L y.toNNReal n) 0).re)
        (Laplacian.laplacian D 0).re (b : ℝ) := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨a,ha,ha'⟩ := exists_between hb₀
  have hx : (b : ℝ) ∈ Ioo a (t : ℝ) := ⟨ha',by exact_mod_cast hbt⟩
  have hc (U : Tuple n × Block → Block) (x) (h : x ∈ Ioo a (t : ℝ)) :
      ContDiff ℝ 2 (total (side L U) factor x) := (sides hL ha ht U h).2.choose_spec.1
  obtain ⟨D,_,hD,hd,h₁⟩ := (sides hL ha ht (del₁ (n := n)) hx).2
  obtain ⟨E,_,hE,he,h₂⟩ := (sides hL ha ht (del₂ (n := n)) hx).2
  refine ⟨cycle_smooth hL ha ht hx n,D-E,hD.sub hE,fun z => ?_,?_⟩
  · refine ((hd z).sub (he z)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with x h using congrFun (side_eq hL ha ht n h) z
  rw [hD.contDiffAt.laplacian_sub hE.contDiffAt,Complex.sub_re]
  refine (h₁.sub h₂).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with x h
  dsimp only [Pi.sub_apply,lap]
  rw [side_eq hL ha ht n h,(hc del₁ x h).contDiffAt.laplacian_sub
    (hc del₂ x h).contDiffAt,Complex.sub_re]

end
end Z6.Auxiliary565
