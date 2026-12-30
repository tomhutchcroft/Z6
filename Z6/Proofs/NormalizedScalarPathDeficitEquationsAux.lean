module

public import Mathlib
public import Z6.Defs.Sec7
import all Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import all Z6.Proofs.VolumeMarkedPathFiniteness
import all Z6.Proofs.PhasedOuterIntegrabilityAux2
import all Z6.Proofs.RankOnePathDeficitLossIdentities

/-!
# Endpoint contraction for the scalar path errors

The exterior attachment weights have finite support. We exchange their sums with the exterior
growth integral before taking the path bracket.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6.Auxiliary564
noncomputable section

abbrev X := Fin 6 → ℤ
abbrev B := Finset X
abbrev Ω := Bond → Bool
abbrev E := ℂ × ℂ × ℂ
abbrev Out (U : B) := {x : X // x ∉ U}
abbrev Path (n : ℕ) := Fin n → B

variable {L n : ℕ} {β : ℝ≥0}

private def sites (L : ℕ) (U A : B) := (Auxiliary47.attachCandidates L A).subtype (· ∉ U)

private theorem zero_site {U A : B} {u : Out U} (hu : u ∉ sites L U A) :
    attachWeight L A u = 0 :=
  Auxiliary47.attachWeight_zero_of_notMem L A u (fun h => hu (Finset.mem_subtype.mpr h))

private def pair (L : ℕ) (U A D : B) := sites L U A ×ˢ sites L U D
private def wt (L : ℕ) (A D : B) {U : B} (p : Out U × Out U) :=
  attachWeight L A p.1 * attachWeight L D p.2

private def contract (L : ℕ) (U A D : B) (f : X → X → ℂ) :=
  ∑ p ∈ pair L U A D, (wt L A D p : ℂ) * f p.1 p.2

private theorem contract_eq (L : ℕ) (U A D : B) (f : X → X → ℂ) :
    contract L U A D f = ∑' u : Out U, ∑' v : Out U,
      ((attachWeight L A u * attachWeight L D v : ℝ) : ℂ) * f u v := by
  rw [contract, pair, Finset.sum_product, tsum_eq_sum (s := sites L U A)]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [tsum_eq_sum (s := sites L U D) (fun v hv => by simp [zero_site hv])]
    rfl
  · intro u hu
    simp [zero_site hu]

private theorem contract_add (L : ℕ) (U A D : B) (f g : X → X → ℂ) :
    contract L U A D (fun u v => f u v + g u v) =
      contract L U A D f + contract L U A D g := by
  simp only [contract, mul_add, Finset.sum_add_distrib]

private theorem contract_sub (L : ℕ) (U A D : B) (f g : X → X → ℂ) :
    contract L U A D (fun u v => f u v - g u v) =
      contract L U A D f - contract L U A D g := by
  simp only [contract, mul_sub, Finset.sum_sub_distrib]

private theorem contract_mul (L : ℕ) (U A D : B) (z : ℂ) (f : X → X → ℂ) :
    contract L U A D (fun u v => z * f u v) = z * contract L U A D f := by
  simp only [contract, Finset.mul_sum, mul_left_comm z]

private theorem contract_real (L : ℕ) (U A D : B) (f : X → X → ℝ) :
    contract L U A D (fun u v => f u v) =
      ((∑' u : Out U, ∑' v : Out U, attachWeight L A u * attachWeight L D v * f u v : ℝ) : ℂ) := by
  simp only [contract_eq, Complex.ofReal_tsum, Complex.ofReal_mul]

private theorem end_eq (L : ℕ) (β : ℝ≥0) (U A D V : B) (h : U ⊆ V) (m : ℕ+) :
    contract L U A D (fun u v => offDeficit L β V 1 m u v) =
      (pathEndDeficit L β A D V 1 m : ℂ) := by
  rw [contract_real, pathEndDeficit]
  congr 1
  let F (u v : X) := attachWeight L A u * attachWeight L D v * offDeficit L β V 1 m u v
  have hz (u v) (hu : u ∈ U ∨ v ∈ U) : F u v = 0 := by
    simp only [F, Auxiliary555.offDeficit_eq_zero one_ne_zero m.ne_zero (hu.imp (fun ha => h ha) (fun ha => h ha)), mul_zero]
  trans ∑' u : Out U, ∑' v : X, F u v
  · exact tsum_congr fun u => tsum_subtype_eq_of_support_subset (s := {x | x ∉ U})
      (f := F u) (fun v hv h' => hv (hz _ _ (.inr h')))
  exact tsum_subtype_eq_of_support_subset (s := {x | x ∉ U}) (f := fun u => ∑' v, F u v)
    (fun u hu h' => hu (by simp only [fun v => hz u v (.inl h'), tsum_zero]))

private theorem packed (L : ℕ) (U A D : B) (f : X → X → E) :
    (∑ b ∈ A, ∑ c ∈ D, ∑' u : Out U, ∑' v : Out U,
      (interaction L (u.val - b) * interaction L (v.val - c) * ((1 : ℝ≥0) : ℝ)) • f u v) =
    (contract L U A D (fun u v => (f u v).1),
     contract L U A D (fun u v => (f u v).2.1),
     contract L U A D (fun u v => (f u v).2.2)) := by
  have hz {G : B} {u : Out U} (hu : u ∉ sites L U G) (b : X) (hb : b ∈ G) :
      interaction L (u.val - b) = 0 := by
    apply Bridge.interaction_eq_zero_of_notMem
    intro h
    apply hu; apply Finset.mem_subtype.mpr; apply Finset.mem_biUnion.mpr
    exact ⟨b, hb, Finset.mem_image.mpr ⟨_, h, by simp⟩⟩
  simp only [NNReal.coe_one, mul_one]
  trans ∑ b ∈ A, ∑ c ∈ D, ∑ p ∈ pair L U A D,
    (interaction L (p.1.val - b) * interaction L (p.2.val - c)) • f p.1 p.2
  · refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
    rw [pair, Finset.sum_product, tsum_eq_sum (s := sites L U A)
      (fun u hu => by simp [hz hu b hb])]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tsum_eq_sum (s := sites L U D) (fun v hv => by simp [hz hv c hc])]
  trans ∑ p ∈ pair L U A D, wt L A D p • f p.1 p.2
  · simp only [wt, attachWeight, Finset.sum_mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm (s := pair L U A D)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  ext1
  · simp [contract, Prod.fst_sum, Complex.real_smul]
  · ext1 <;> simp [contract, Prod.fst_sum, Prod.snd_sum, Complex.real_smul]

private def row (U : B) (R : Set X → ℝ) (f : B → ℂ) (ω : Ω) :=
  ∑' Y : clustersOff U ω, (R Y.val : ℂ) * finLift f Y

private theorem row_int (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U W : B) (k : ℕ) {R : Set X → ℝ}
    (hr : ∀ Y, R Y = (mergeRate L W Y * (Y.encard : ℝ≥0∞) ^ k).toReal)
    (f : B → ℂ) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ Y, ‖f Y‖ ≤ C) :
    Integrable (row U R f) (percolationMeasure L β) ∧
    ∀ᵐ ω ∂percolationMeasure L β,
      Summable fun Y : clustersOff U ω => (R Y.val : ℂ) * finLift f Y := by
  let s (ω : Ω) (Y : clustersOff U ω) := mergeRate L W Y * (Y.val.encard : ℝ≥0∞) ^ k
  obtain ⟨hm,ht⟩ := Auxiliary889.row_data hL β U W k
  have hn := (ht.trans_lt (ENNReal.mul_lt_top (by finiteness) (volumeMoment_lt_top hb k))).ne
  have hp (ω : Ω) (Y : clustersOff U ω) :
      ‖(R Y.val : ℂ) * finLift f Y‖ ≤ (s ω Y).toReal * C := by
    rw [norm_mul, Complex.norm_real, hr, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    unfold finLift
    split
    · exact hf _
    · simpa using hc
  have hs := ae_lt_top' hm.aemeasurable hn
  constructor
  · have hm' : Measurable (row U R f) := Auxiliary45.measurable_tsum_clustersOff_complex U
      (fun Y => (R Y : ℂ) * finLift f Y) (fun Y h => by simp [finLift,h])
    apply ((integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn).mul_const C).mono'
      hm'.aestronglyMeasurable
    filter_upwards [hs] with ω hω
    have hh := (ENNReal.summable_toReal (f := s ω) hω.ne).mul_right C
    exact (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hh (hp ω)).norm).trans
      (((Summable.of_norm_bounded hh (hp ω)).norm.tsum_le_tsum (hp ω) hh).trans_eq (by
        rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun i => ((le_tsum (s ω) i).trans_lt hω).ne)]))
  filter_upwards [hs] with ω hω using
    Summable.of_norm_bounded ((ENNReal.summable_toReal (f := s ω) hω.ne).mul_right C) (hp ω)

private def change (L : ℕ) (β : ℝ≥0) (U : B) (R : Set X → ℝ) (g : B → ℂ) :=
  ∫ ω, row U R (fun Y => g (U ∪ Y) - g U) ω ∂percolationMeasure L β

private theorem change_contract (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U A D W : B) (k : ℕ) {R : Set X → ℝ}
    (hr : ∀ Y, R Y = (mergeRate L W Y * (Y.encard : ℝ≥0∞) ^ k).toReal)
    (m : ℕ+) :
    contract L U A D (fun u v => change L β U R (fun V => offDeficit L β V 1 m u v)) =
    change L β U R (fun V => pathEndDeficit L β A D V 1 m) := by
  let F (p : Out U × Out U) (V : B) : ℂ := offDeficit L β V 1 m p.1 p.2
  let d (p : Out U × Out U) (Y : B) := F p (U ∪ Y) - F p U
  let C := (volumeMoment L β 1).toReal * (volumeMoment L β m).toReal
  have hf (p) (V) : ‖F p V‖ ≤ C := by
    unfold F
    rw [Complex.norm_real, Real.norm_of_nonneg (Auxiliary47.offDeficit_nonneg hb V 1 m le_rfl m.property _ _)]
    exact Auxiliary271.offDeficit_le hb _ _ _ le_rfl m.property _ _
  have hc : 0 ≤ C := by unfold C; positivity
  have h (p) := row_int hL hb U W k hr (d p) (add_nonneg hc hc)
    (fun Y => (norm_sub_le ..).trans (add_le_add (hf p _) (hf p _)))
  let s := pair L U A D
  let w (p : Out U × Out U) := (wt L A D p : ℂ)
  change (∑ p ∈ s, w p * ∫ ω, row U R (d p) ω ∂percolationMeasure L β) = _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s (fun p _ => (h p).1.const_mul (w p))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun p => (h p).2)] with ω hω
  have hs := hasSum_sum (s := s) (fun p _ => (hω p).hasSum.mul_left (w p))
  refine hs.tsum_eq.symm.trans (tsum_congr fun Y => ?_)
  unfold finLift
  split
  · rename_i hY
    dsimp only
    rw [← end_eq L β U A D _ Finset.subset_union_left m, ← end_eq L β U A D U le_rfl m]
    unfold contract
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [d, F, w]; ring
  simp

private theorem change_real (L : ℕ) (β : ℝ≥0) (U : B) (R : Set X → ℝ) (f : B → ℝ) :
    change L β U R (fun Y => f Y) =
      ((∫ ω, ∑' Y : clustersOff U ω, R Y.val * finLift (fun T => f (U ∪ T) - f U) Y
        ∂percolationMeasure L β : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun Y => ?_
  unfold finLift
  split <;> simp

private def d0 (L : ℕ) (β : ℝ≥0) (U : B) (u v : X) :=
  ∑' z : X, ∑' y : X, F16.latticePhase 0 (y - z) * (vertexDeficit L β U u z v y : ℂ)

private theorem d0_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : B) (u v : X) :
    d0 L β U u v = (offDeficit L β U 1 (1 : ℕ+) u v : ℂ) := by
  obtain ⟨hs,he⟩ := Auxiliary47.offDeficit_one_eq_tsum_vertex hb U u v
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, he, hs.tsum_prod]
  simp [d0, F16.latticePhase, Complex.ofReal_tsum]

private theorem phased_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (A D U : B) :
    phasedPathEndDeficit L β A D U 0 = (pathEndDeficit L β A D U 1 1 : ℂ) := by
  unfold phasedPathEndDeficit pathEndDeficit
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun u => ?_
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  rw [Complex.ofReal_mul _ (offDeficit ..)]
  exact congrArg (fun z : ℂ => ((attachWeight L A u * attachWeight L D v : ℝ) : ℂ) * z) (d0_eq hb U u v)

private def r (L : ℕ) (β : ℝ≥0) (U : B) (p m : ℕ+) (u v : X) (ω : Ω) :=
  finLift (fun S => (((S.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 S U *
    momentDeletionIncrement L β U S m v : ℝ) : ℂ)) (clusterOff U ω u)
private def r₂ (L : ℕ) (β : ℝ≥0) (U : B) (u v : X) (ω : Ω) :=
  finLift (fun S => ((zetaReal L β * S.card * contactResidual L β 2 S U *
    momentDeletionIncrement L β U S 1 v : ℝ) : ℂ)) (clusterOff U ω u)
private def ra (L : ℕ) (β : ℝ≥0) (U : B) (m : ℕ+) (u v : X) (ω : Ω) :=
  finLift (fun S => (S.card : ℝ) * contactResidual L β 1 S U *
    momentDeletionIncrement L β U S m v) (clusterOff U ω u)
private def rk (L : ℕ) (β : ℝ≥0) (U : B) (u v : X) (ω : Ω) :=
  finLift (fun S => (2 * (S.card : ℝ) ^ 2 * contactResidual L β 1 S U +
    zetaReal L β * S.card * contactResidual L β 2 S U) * momentDeletionIncrement L β U S 1 u)
    (clusterOff U ω v)

private theorem r_eq (L : ℕ) (β : ℝ≥0) (U : B) (m : ℕ+) (u v : X) (ω : Ω) :
    r L β U 1 m u v ω = (ra L β U m u v ω : ℂ) := by
  unfold r ra finLift
  split <;> simp
private theorem r₂_eq (L : ℕ) (β : ℝ≥0) (U : B) (u v : X) (ω : Ω) :
    r L β U 1 2 u v ω + 2 * r L β U 2 1 v u ω + r₂ L β U v u ω =
    ((ra L β U 2 u v ω + rk L β U u v ω : ℝ) : ℂ) := by
  rw [r_eq, Complex.ofReal_add, add_assoc]
  congr 1
  unfold r r₂ rk finLift
  split <;> simp
  ring

private def rule (L : ℕ) (β : ℝ≥0) (U J : B) (g t c : ℝ) (H : X → X → ℂ) (u v : X) : E :=
  let W (Y : Set X) := (mergeRate L U Y).toReal
  let Wm (Y : Set X) := (mergeRate L J Y).toReal * (Y.encard : ℝ≥0∞).toReal
  let q (m : ℕ+) (V : B) (u v : X) := (offDeficit L β V 1 m u v : ℂ)
  ((g : ℂ) * H u v + change L β U W (fun V => d0 L β V u v) - (t : ℂ) * d0 L β U u v,
   (J.card : ℂ) * ((g : ℂ) * (∫ ω, r L β U 1 1 u v ω + r L β U 1 1 v u ω ∂percolationMeasure L β) +
     change L β U W (fun V => q 1 V u v) - (t : ℂ) * q 1 U u v) +
     (g * J.card : ℝ) * ((c : ℂ) * q 1 U u v) + change L β U Wm (fun V => q 1 V u v),
   (g : ℂ) * (∫ ω, r L β U 1 2 u v ω + 2 * r L β U 2 1 v u ω + r₂ L β U v u ω
     ∂percolationMeasure L β) + change L β U W (fun V => q 2 V u v) - (t : ℂ) * q 2 U u v)

private def raw (L : ℕ) (β : ℝ≥0) (A D U J : B) (g t c : ℝ) (H : X → X → ℂ) : E :=
  ∑ b ∈ A, ∑ a ∈ D, ∑' u : Out U, ∑' v : Out U,
    (interaction L (u.val - b) * interaction L (v.val - a) * ((1 : ℝ≥0) : ℝ)) • rule L β U J g t c H u v

private theorem raw_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A D U J : B) (g t c : ℝ) (H : X → X → ℂ) :
    let W (Y : Set X) := (mergeRate L U Y).toReal
    let Wm (Y : Set X) := (mergeRate L J Y).toReal * (Y.encard : ℝ≥0∞).toReal
    let F (V : B) := phasedPathEndDeficit L β A D V 0
    let f (m : ℕ+) (V : B) := pathEndDeficit L β A D V 1 m
    let dm (m : ℕ+) (R : Set X → ℝ) :=
      ∫ ω, ∑' Y : clustersOff U ω, R Y.val * finLift (fun T => f m (U ∪ T) - f m U) Y
        ∂percolationMeasure L β
    let ends (s : X → X → Ω → ℝ) :=
      g * ∑' u : Out U, ∑' v : Out U,
        attachWeight L A u * attachWeight L D v * ∫ ω, s u v ω ∂percolationMeasure L β
    raw L β A D U J g t c H =
      ((g : ℂ) * (∑' u : Out U, ∑' v : Out U,
        (attachWeight L A u * attachWeight L D v : ℝ) * H u v) - F U * (t : ℂ) + change L β U W F,
       ((J.card * (ends (fun u v ω => ra L β U 1 u v ω + ra L β U 1 v u ω) -
          t * f 1 U + dm 1 W) + g * J.card * c * f 1 U + dm 1 Wm : ℝ) : ℂ),
       ((ends (fun u v ω => ra L β U 2 u v ω + rk L β U u v ω) - t * f 2 U + dm 2 W : ℝ) : ℂ)) := by
  intro W Wm F f dm ends
  have hw := change_contract hL hb U A D U 0 (R := W) (fun Y => by simp [W])
  have hm := change_contract hL hb U A D J 1 (R := Wm) (fun Y => by simp [Wm,ENNReal.toReal_mul])
  rw [raw, packed]
  dsimp only [rule]
  unfold W at hw
  unfold Wm at hm
  simp only [contract_add, contract_sub, contract_mul, d0_eq hb, hw, hm, end_eq L β U A D U le_rfl]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [F]
    simp only [phased_eq hb, contract_eq]
    ring
  · dsimp only [f, dm, ends]
    simp only [r_eq, ← Complex.ofReal_add, integral_complex_ofReal, contract_real, change_real]
    push_cast
    ring
  · dsimp only [f, dm, ends]
    simp only [r₂_eq, integral_complex_ofReal, contract_real, change_real]
    push_cast
    ring

variable [NeZero n]
private abbrev Paths (n : ℕ) [NeZero n] (ω : Ω) :=
  {A : Path n // (fun j => (A j : Set X)) ∈ cycleTuples n ω (cluster ω 0)}

private theorem summed {ω : Ω} {r : ℕ} (hg : Auxiliary877.good L n r ω)
    (hf : (cluster ω 0).Finite) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Path n → V) :
    HasSum (fun A : Paths n ω => (pathWeight L A.val).toReal • f A.val)
      (F16.pathSum L n f ω (cluster ω 0)) := by
  unfold F16.pathSum finLift
  simp only [dite_eq_left hf]
  rw [hf.coe_toFinset]
  apply Summable.hasSum
  apply summable_of_hasFiniteSupport
  have hfin : {A : Path n | ∀ i, A i ∈ (Auxiliary877.window L n r).powerset}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin n => ((Auxiliary877.window L n r).powerset : Set B))
      (fun _ => Finset.finite_toSet _)
  apply (hfin.preimage (f := fun A : Paths n ω => A.val) Subtype.val_injective.injOn).subset
  intro A hA i
  apply Finset.mem_powerset.mpr
  refine Auxiliary877.path_within hg le_rfl A.property ?_ i
  intro hz
  exact hA (by simp [hz])

private abbrev obsC (L : ℕ) (f : Path n → ℂ) (ω : Ω) :=
  F16.pathSum L n f ω (cluster ω 0) / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)
private abbrev obsR (L : ℕ) (f : Path n → ℝ) (ω : Ω) :=
  F16.pathSum L n f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
private abbrev obsE (L : ℕ) (f : Ω → Path n → E) (ω : Ω) :=
  (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ •
    ∑' A : Paths n ω, (pathWeight L A.val).toReal • f ω A.val

private theorem row_eq {ω : Ω} {r : ℕ} (hg : Auxiliary877.good L n r ω)
    (hf : (cluster ω 0).Finite) (f : Ω → Path n → E) (R C D : Path n → ℂ)
    (A K : Path n → ℝ) (he : ∀ a, f ω a = (R a - C a + D a, (A a : ℂ), (K a : ℂ))) :
    obsE L f ω = (obsC L R ω - obsC L C ω + obsC L D ω,
      (obsR L A ω : ℂ), (obsR L K ω : ℂ)) := by
  have hs := (((summed hg hf R).sub (summed hg hf C)).add (summed hg hf D)).prodMk
    ((Complex.ofRealCLM.hasSum (summed hg hf A)).prodMk (Complex.ofRealCLM.hasSum (summed hg hf K)))
  have h := hs.congr_fun (g := fun a : Paths n ω => (pathWeight L a.val).toReal • f ω a.val)
    (fun a => by simp [he, Prod.smul_mk, smul_add, smul_sub, Complex.real_smul])
  unfold obsE obsR obsC
  rw [h.tsum_eq]
  simp [Prod.smul_mk, Complex.real_smul, div_eq_inv_mul, mul_sub]

private theorem transfer (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {R C D : Path n → ℂ} {A K : Path n → ℝ} {f : Ω → Path n → E}
    (hR : Integrable (obsC L R) (percolationMeasure L β))
    (hC : Integrable (obsC L C) (percolationMeasure L β))
    (hD : Integrable (obsC L D) (percolationMeasure L β))
    (hA : Integrable (obsR L A) (percolationMeasure L β))
    (hK : Integrable (obsR L K) (percolationMeasure L β))
    (_hi : Integrable (obsE L f) (percolationMeasure L β))
    (he : ∀ ω a, f ω a = (R a - C a + D a, (A a : ℂ), (K a : ℂ))) :
    (∫ ω, obsE L f ω ∂percolationMeasure L β) =
    (rootBracketComplex L β (F16.pathSum L n R) - rootBracketComplex L β (F16.pathSum L n C) +
      rootBracketComplex L β (F16.pathSum L n D),
     (rootBracketReal L β (F16.pathSum L n A) : ℂ),
     (rootBracketReal L β (F16.pathSum L n K) : ℂ)) := by
  have eq : obsE L f =ᵐ[percolationMeasure L β] (fun ω =>
      (obsC L R ω - obsC L C ω + obsC L D ω, (obsR L A ω : ℂ), (obsR L K ω : ℂ))) := by
    filter_upwards [(Auxiliary877.card_bound_integral hL hb n 0).1, Auxiliary45.ae_all_clusters_finite hb] with ω hw hf
    obtain ⟨r,hr⟩ := hw
    exact row_eq hr (hf 0) f R C D A K (he ω)
  rw [integral_congr_ae eq]
  refine (integral_pair ((hR.sub hC).add hD) (hA.ofReal.prodMk hK.ofReal)).trans ?_
  refine Prod.ext ?_ ?_
  · exact (integral_add (hR.sub hC) hD).trans (congrArg (· + _) (integral_sub hR hC))
  · exact (integral_pair hA.ofReal hK.ofReal).trans (Prod.ext integral_complex_ofReal integral_complex_ofReal)

end
end Z6.Auxiliary564
