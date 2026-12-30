module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Combinatorics.PivotalMonotone

/-! Near deletion on the alternating cycle. -/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary1292
noncomputable section

abbrev X := Fin 6 → ℤ
abbrev Conf := Bond → Bool
abbrev Env (g : ContactGraph) := Option (Fin g.n) → Conf
abbrev Tup (g : ContactGraph) := Fin g.n → Finset X
abbrev Lab (g : ContactGraph) := Fin g.m → X × X
abbrev Eff (g : ContactGraph) := Fin g.n → Conf
abbrev Test (g : ContactGraph) := Eff g → Tup g → Lab g → ℝ≥0∞
abbrev Del (g : ContactGraph) := Tup g → Fin g.n → Finset X
variable {g : ContactGraph} {L : ℕ} {β : ℝ≥0}

abbrev law (g : ContactGraph) (D : Del g) (ω : Env g) (A : Tup g) :=
  (∀ i, g.odd i = false → (A i : Set X) ∈ clusters (ω (some i))) ∧
  ∀ i, g.odd i = true → (A i : Set X) ∈ clustersOff (D A i) (ω (some i))

abbrev eff (g : ContactGraph) (D : Del g) (ω : Env g) (A : Tup g) (i : Fin g.n) :=
  if g.odd i then closeAt (D A i) (ω (some i)) else ω (some i)

abbrev raw (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (D : Del g)
    (a : Fin g.n → ℕ) (F : Test g) :=
  exposureSum L β g r (law g D) (eff g D) a (fun η A ℓ _ => F η A ℓ)

abbrev vol {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset X) :=
  ∏ i, ((A i).card : ℝ≥0∞) ^ a i

abbrev Fits (g : ContactGraph) (A : Tup g) (ℓ : Lab g) :=
  ∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2

abbrev Valid (g : ContactGraph) (r : Fin g.n) (D : Del g) (ω : Env g) (ℓ : Lab g)
    (A : Tup g) := (law g D ω A ∧ (0 : X) ∈ A r) ∧ Fits g A ℓ

abbrev step (g : ContactGraph) (r : Fin g.n) (D : Del g) (a : Fin g.n → ℕ)
    (F : Test g) (ω : Env g) (ℓ : Lab g) (A : Tup g) : ℝ≥0∞ :=
  if Valid g r D ω ℓ A then vol a A * F (eff g D ω A) A ℓ / (A r).card else 0

abbrev price (L : ℕ) (g : ContactGraph) (ℓ : Lab g) :=
  ∏ e, ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))

abbrev μ (L : ℕ) (β : ℝ≥0) (g : ContactGraph) :=
  Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β

-- Count independently chosen vertex labels, as in AlternatingCycleSmallVolumeMassAux.
theorem count {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset X) :
    (∑' v : (i : Fin n) → Fin (a i) → X,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) = vol a A := by
  rw [Auxiliary170.prod_tsum_weights (fun i (v : Fin (a i) → X) =>
    ∏ s, if v s ∈ A i then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Auxiliary170.prod_tsum_weights (fun (_ : Fin (a i)) (x : X) => if x ∈ A i then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_sum (s := A i) (fun x hx => ite_eq_right hx)]
  simp

theorem expand (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (D : Del g)
    (a : Fin g.n → ℕ) (F : Test g) :
    raw L β g r D a F =
      ∫⁻ ω, ∑' ℓ, price L g ℓ * ∑' A, step g r D a F ω ℓ A ∂μ L β g := by
  apply lintegral_congr
  intro ω
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm (f := fun ℓ A => price L g ℓ * step g r D a F ω ℓ A)]
  refine tsum_congr fun A => ?_
  by_cases h : law g D ω A ∧ (0 : X) ∈ A r
  · rw [ite_eq_left h]
    simp only [labelledWeight, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, count]
    simp only [
      ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ℓ => ?_
    by_cases he : Fits g A ℓ
    · simp only [step, ite_eq_left (show Valid g r D ω ℓ A from ⟨h, he⟩), ite_eq_left (he _),
        ENNReal.div_eq_inv_mul, price]
      ac_rfl
    · obtain ⟨e, he'⟩ := not_forall.mp he
      have hz : (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
          ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he')
      simp [step, Valid, he, hz]
  · simp [step, Valid, h]

abbrev Stable (g : ContactGraph) (D : Del g) :=
  ∀ A B, (∀ i, g.odd i = false → A i = B i) → D A = D B

abbrev Incident (g : ContactGraph) :=
  ∀ i, ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i

theorem stableNear (g : ContactGraph) : Stable g g.evenNeighbourUnion := by
  intro A B h
  funext i
  exact Finset.biUnion_congr rfl fun j hj => h j (Finset.mem_filter.mp hj).2.1

theorem stableAll (g : ContactGraph) : Stable g (fun A _ => g.evenUnion A) := by
  intro A B h
  funext i
  exact Finset.biUnion_congr rfl fun j hj => h j (Finset.mem_filter.mp hj).2

theorem rooted {A : Tup g} {D : Del g} {ω : Env g} (h : law g D ω A)
    (i : Fin g.n) {x : X} (hx : x ∈ A i) :
    cluster (eff g D ω A i) x = (A i : Set X) := by
  have hm : (A i : Set X) ∈ clusters (eff g D ω A i) := by
    unfold eff
    split_ifs with hi
    · obtain ⟨y, -, hy⟩ := h.2 i hi
      exact ⟨y, hy.symm⟩
    · exact h.1 i (by simpa using hi)
  obtain ⟨y, hy⟩ := hm
  exact (cluster_eq_of_mem (show x ∈ cluster _ y by rw [hy]; exact hx)).trans hy

theorem unique {r : Fin g.n} {D : Del g} {ω : Env g} {ℓ : Lab g} {A B : Tup g}
    (hi : Incident g) (hd : Stable g D)
    (h : Valid g r D ω ℓ A) (k : Valid g r D ω ℓ B) : A = B := by
  have eq (i) (he : eff g D ω A i = eff g D ω B i) : A i = B i := by
    obtain ⟨x,hx,hx'⟩ : ∃ x, x ∈ A i ∧ x ∈ B i := by
      obtain ⟨e, he'|he'⟩ := hi i
      · exact he' ▸ ⟨_, (h.2 e).1, (k.2 e).1⟩
      · exact he' ▸ ⟨_, (h.2 e).2, (k.2 e).2⟩
    apply Finset.coe_injective
    rw [← rooted h.1.1 i hx, ← rooted k.1.1 i hx', he]
  have d := hd A B fun i h' => eq i (by simp [eff, h'])
  exact funext fun i => eq i (by rw [eff, eff, d])

theorem close_le {U V : Finset X} (h : U ⊆ V) (ω : Conf) : closeAt V ω ≤ closeAt U ω := by
  intro e
  unfold closeAt
  split_ifs with hV hU hU
  · exact le_rfl
  · simp
  · obtain ⟨x,hx,hx'⟩ := hU
    exact absurd ⟨x,h hx,hx'⟩ hV
  · exact le_rfl

theorem enlarge {r : Fin g.n} {D E : Del g} {ω : Env g} {ℓ : Lab g} {B : Tup g}
    (hf : ∀ i x, (cluster (ω (some i)) x).Finite)
    (hd : Stable g D) (hs : ∀ A i, D A i ⊆ E A i)
    (hb : Valid g r E ω ℓ B) :
    ∃ A, Valid g r D ω ℓ A ∧ B ≤ A ∧ ∀ i, g.odd i = false → B i = A i := by
  have hex (i) : ∃ S : Finset X, B i ⊆ S ∧ (g.odd i = false → B i = S) ∧
      (g.odd i = true → (S : Set X) ∈ clustersOff (D B i) (ω (some i))) := by
    cases hi : g.odd i
    · exact ⟨B i, le_rfl, fun _ => rfl, by simp⟩
    · obtain ⟨x, hx, he⟩ := hb.1.1.2 i hi
      have fin := (hf i x).subset (cluster_mono (show closeAt (D B i) (ω (some i)) ≤
        ω (some i) by intro e; unfold closeAt; split <;> simp) x)
      refine ⟨fin.toFinset, ?_, by simp, fun _ => ⟨x, fun h => hx (hs B i h), fin.coe_toFinset⟩⟩
      intro y hy
      exact fin.mem_toFinset.mpr (cluster_mono (close_le (hs B i) _) x
        (show y ∈ cluster _ _ by rw [← he]; exact hy))
  choose A ha using hex
  have eq := fun i => (ha i).2.1
  refine ⟨A, ⟨⟨⟨fun i hi => ?_, fun i hi => ?_⟩, (ha r).1 hb.1.2⟩,
    fun e => ⟨(ha _).1 (hb.2 e).1, (ha _).1 (hb.2 e).2⟩⟩, fun i => (ha i).1, eq⟩
  · rw [← eq i hi]; exact hb.1.1.1 i hi
  · rw [← hd B A eq]; exact (ha i).2.2 hi

theorem collapse {r : Fin g.n} {D : Del g} {ω : Env g} {ℓ : Lab g} {A : Tup g}
    (hi : Incident g) (hd : Stable g D) (h : Valid g r D ω ℓ A)
    (a : Fin g.n → ℕ) (F : Test g) :
    (∑' B, step g r D a F ω ℓ B) = vol a A * F (eff g D ω A) A ℓ / (A r).card := by
  rw [tsum_eq_single A (fun B hn => ite_eq_right (fun h' => hn (unique hi hd h' h)))]
  exact ite_eq_left h

abbrev one (g : ContactGraph) : Test g := fun _ _ _ => 1

theorem compare (hb : (β : ℝ≥0∞) < criticalIntensity L) {r : Fin g.n} (hr : g.odd r = false)
    (hi : Incident g) {D E : Del g} (hd : Stable g D) (he : Stable g E)
    (hs : ∀ A i, D A i ⊆ E A i) (a b : Fin g.n → ℕ) (F : Test g)
    (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h0 : ∀ ω ℓ A, Valid g r D ω ℓ A → c * (vol a A * F (eff g D ω A) A ℓ) ≤ vol b A)
    (h1 : ∀ ω ℓ A B, Valid g r D ω ℓ A → Valid g r E ω ℓ B → B ≤ A →
      (∀ i, g.odd i = false → B i = A i) →
      vol b B + c * (vol a A * F (eff g D ω A) A ℓ) ≤ vol b A) :
    raw L β g r E b (one g) + c * raw L β g r D a F ≤ raw L β g r D b (one g) := by
  rw [expand, expand, expand, ← lintegral_const_mul' _ _ hc]
  refine (le_lintegral_add _ _).trans (lintegral_mono_ae ?_)
  have hf : ∀ᵐ ω ∂μ L β g, ∀ i x, (cluster (ω (some i)) x).Finite := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Option (Fin g.n) => percolationMeasure L β)
      (some i)).quasiMeasurePreserving.ae (Auxiliary2965.ae_finite_clusters hb)
  filter_upwards [hf] with ω hω
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun ℓ => ?_
  simp only [ENNReal.tsum_mul_left, mul_left_comm c (price L g ℓ), ← mul_add]
  apply mul_le_mul_right
  rw [tsum_add, ENNReal.tsum_mul_left]
  by_cases hx : ∃ B, Valid g r E ω ℓ B
  · obtain ⟨B,hB⟩ := hx
    obtain ⟨A,hA,hle,eq⟩ := enlarge hω hd hs hB
    rw [collapse hi he hB, collapse hi hd hA, collapse hi hd hA, eq r hr]
    simp only [one, mul_one, div_eq_mul_inv, ← mul_assoc c _ (↑(A r).card : ℝ≥0∞)⁻¹, ← add_mul]
    exact mul_le_mul_left (h1 ω ℓ A B hA hB hle eq) _
  · have hz (B) : step g r E b (one g) ω ℓ B = 0 := ite_eq_right (fun h => hx ⟨B,h⟩)
    simp only [hz, tsum_zero, zero_add, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    unfold step
    split_ifs with h
    · simp only [one, mul_one, div_eq_mul_inv, ← mul_assoc c _ (↑(A r).card : ℝ≥0∞)⁻¹]
      exact mul_le_mul_left (h0 ω ℓ A h) _
    · simp

theorem raw_lt (hb : (β : ℝ≥0∞) < criticalIntensity L) {r : Fin g.n} (hr : g.odd r = false)
    (hi : Incident g) (hg : (∃ k, g = ContactGraph.cycle k) ∨ (∃ n c, g = ContactGraph.path n c))
    (a : Fin g.n → ℕ) :
    raw L β g r g.evenNeighbourUnion a (one g) < ⊤ := by
  let D : Del g := fun _ _ => ∅
  have h := compare hb hr hi (D := D) (fun _ _ _ => rfl) (stableNear g)
    (fun _ _ => Finset.empty_subset _) a a (one g) 0 ENNReal.zero_ne_top
    (by simp) (by
      intro ω ℓ A B _ _ h _
      simp only [zero_mul, add_zero, vol]
      exact Finset.prod_le_prod fun i _ =>
        pow_le_pow_left' (Nat.cast_le.mpr (Finset.card_le_card (h i))) _)
  rw [zero_mul, add_zero] at h
  refine lt_of_le_of_lt h (Auxiliary164.raw_finite hb g r a (Auxiliary164.conn_of_hg g hg) _ _ ∅ ?_)
  intro ω A ha
  refine ⟨by simp, fun i _ => ?_⟩
  simp only [Finset.biUnion_empty]
  cases hi' : g.odd i
  · obtain ⟨x,hx⟩ := ha.1 i hi'
    refine ⟨x, by simp, ?_⟩
    rwa [show closeAt ∅ (ω (some i)) = ω (some i) by funext e; simp [closeAt], eq_comm]
  · exact ha.2 i hi'

abbrev mass (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (F : Test g) := exposureIe L β g r a (fun η A ℓ _ => F η A ℓ)

theorem mass_eq (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (F : Test g) : mass L β g r a F =
    (raw L β g r g.evenNeighbourUnion a F).toReal / exposureUnit L β g a := rfl

theorem mass_scale (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (F : Test g) (d : ℝ≥0∞) (hd : d ≠ ⊤) :
    mass L β g r a (fun η A ℓ => d * F η A ℓ) = d.toReal * mass L β g r a F := by
  rw [mass_eq, mass_eq, expand, expand, ← mul_div_assoc, ← ENNReal.toReal_mul,
    ← lintegral_const_mul' _ _ hd]
  congr 2
  apply lintegral_congr
  intro ω
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ℓ => tsum_congr fun A => ?_
  unfold step
  split <;> simp only [div_eq_mul_inv, mul_zero]; ac_rfl

theorem mass_add (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (F G : Test g) (hm : ∀ A ℓ, Measurable fun η => F η A ℓ)
    (hu : 0 ≤ exposureUnit L β g a) :
    mass L β g r a (fun η A ℓ => F η A ℓ + G η A ℓ) ≤
      mass L β g r a F + mass L β g r a G := by
  let D := g.evenNeighbourUnion
  have hmeas (ℓ : Lab g) (A : Tup g) : Measurable fun ω => step g r D a F ω ℓ A := by
    apply Measurable.ite
    · simp only [Valid, law, Set.ofPred_and, Set.ofPred_forall]
      refine ((MeasurableSet.inter (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun _ => ?_) (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun _ => ?_)).inter (MeasurableSet.const _)).inter
        (MeasurableSet.iInter fun _ => (MeasurableSet.const _).inter (MeasurableSet.const _))
      · have hh : MeasurableSet {w : Conf | (A i : Set X) ∈ clusters w} := by
          change MeasurableSet {w : Conf | ∃ x, cluster w x = (A i : Set X)}
          rw [Set.ofPred_exists]
          exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
        exact hh.preimage (measurable_pi_apply (some i))
      · exact (Auxiliary45.measurableSet_mem_clustersOff _ _).preimage (measurable_pi_apply (some i))
    · refine (measurable_const.mul ((hm A ℓ).comp (measurable_pi_iff.mpr fun i => ?_))).div_const _
      unfold eff
      split_ifs
      · exact (measurable_closeAt _).comp (measurable_pi_apply _)
      · exact measurable_pi_apply _
    · exact measurable_const
  have he : raw L β g r D a (fun η A ℓ => F η A ℓ + G η A ℓ) =
      raw L β g r D a F + raw L β g r D a G := by
    have m : Measurable fun ω => ∑' ℓ, price L g ℓ * ∑' A, step g r D a F ω ℓ A :=
      Measurable.tsum fun ℓ => measurable_const.mul (Measurable.tsum (hmeas ℓ))
    rw [expand, expand, expand, ← lintegral_add_left m]
    refine lintegral_congr fun ω => ?_
    rw [← tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, ← tsum_add]
    congr 1
    refine tsum_congr fun A => ?_
    unfold step
    split <;> simp [div_eq_mul_inv, mul_add, add_mul]
  rw [mass_eq, mass_eq, mass_eq, he, ← add_div]
  exact div_le_div_of_nonneg_right ENNReal.toReal_add_le hu

abbrev gap (A : Finset X) (S : Set X) : ℝ≥0∞ := ((A : Set X) \ S).encard
abbrev frac (A : Finset X) (S : Set X) : ℝ≥0∞ := gap A S / A.card

theorem gap_le (A : Finset X) (S : Set X) : gap A S ≤ A.card := by
  simpa [gap] using ENat.toENNReal_mono (Set.encard_le_encard
    (Set.sdiff_subset : (A : Set X) \ S ⊆ A))

theorem frac_le (A : Finset X) (S : Set X) : frac A S ≤ 1 := by
  by_cases h : A.card = 0
  · have hz := gap_le A S
    rw [h, Nat.cast_zero, nonpos_iff_eq_zero] at hz
    simp [frac, hz]
  rw [frac, ENNReal.div_le_iff (by exact_mod_cast h) (by simp), one_mul]
  exact gap_le _ _

abbrev keep (A : Finset X) (S : Set X) := A.filter fun x => x ∈ S
theorem split_card (A : Finset X) (S : Set X) :
    gap A S + ((keep A S).card : ℝ≥0∞) = A.card := by
  have h := congrArg ENat.toENNReal (Set.encard_sdiff_add_encard_inter (A : Set X) S)
  rw [show (A : Set X) ∩ S = ↑(keep A S) by ext; simp [keep]] at h
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at h
  simpa [gap] using h

theorem mass_mono (hb : (β : ℝ≥0∞) < criticalIntensity L) {r : Fin g.n}
    {a : Fin g.n → ℕ} {F G : Test g}
    (hf : raw L β g r g.evenNeighbourUnion a (one g) < ⊤)
    (hg : ∀ η A ℓ, G η A ℓ ≤ 1)
    (h : ∀ ω ℓ A, Valid g r g.evenNeighbourUnion ω ℓ A →
      F (eff g g.evenNeighbourUnion ω A) A ℓ ≤ G (eff g g.evenNeighbourUnion ω A) A ℓ) :
    mass L β g r a F ≤ mass L β g r a G := by
  have hfin : raw L β g r g.evenNeighbourUnion a G < ⊤ :=
    lt_of_le_of_lt (Auxiliary164.exposure_mono L β g r _ _ a _ _ fun η A ℓ _ => hg η A ℓ) hf
  rw [mass_eq, mass_eq]
  apply div_le_div_of_nonneg_right _ (Auxiliary164.exposureUnit_nonneg hb g a)
  apply ENNReal.toReal_mono hfin.ne
  rw [expand, expand]
  refine lintegral_mono fun ω => tsum_le_tsum fun ℓ => mul_le_mul_right
    (tsum_le_tsum fun A => ?_) _
  unfold step
  split_ifs with hA
  · exact ENNReal.div_le_div_right (mul_le_mul_right (h ω ℓ A hA) _) _
  · exact le_rfl

abbrev allD (g : ContactGraph) : Del g := fun A _ => g.evenUnion A
abbrev R (g : ContactGraph) (j : Fin g.n) (l : Fin g.m) (η : Eff g) (A : Tup g) (ℓ : Lab g) :=
  clusterOff (g.evenUnion A) (η j) (ℓ l).2

abbrev loss (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ) :=
  mass L β g r a (one g) - exposureIall L β g r a (fun _ _ _ _ => 1)

theorem near_sub (g : ContactGraph) (A : Tup g) (i : Fin g.n) :
    g.evenNeighbourUnion A i ⊆ g.evenUnion A := by
  intro x hx
  obtain ⟨t,ht,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2.1⟩,hx⟩

theorem same {r j : Fin g.n} {l : Fin g.m} (hj : g.odd j = true) (hl : (g.ends l).2 = j)
    {A B : Tup g} {ω : Env g} {ℓ : Lab g}
    (hb : Valid g r (allD g) ω ℓ B) (eq : ∀ i, g.odd i = false → B i = A i) :
    R g j l (eff g g.evenNeighbourUnion ω A) A ℓ = (B j : Set X) := by
  have hu : g.evenUnion B = g.evenUnion A := congrFun (stableAll g B A eq) j
  have hh : (ℓ l).2 ∈ B j := hl ▸ (hb.2 l).2
  have ht := rooted hb.1.1 j hh
  simp only [eff, hj, ↓reduceIte, allD, hu] at ht
  have key : closeAt (g.evenUnion A) (closeAt (g.evenNeighbourUnion A j) (ω (some j))) =
      closeAt (g.evenUnion A) (ω (some j)) := by
    funext e
    unfold closeAt
    split_ifs with h h'
    · rfl
    · obtain ⟨x,hx,hx'⟩ := h'
      exact absurd ⟨x, near_sub g A j hx, hx'⟩ h
    · rfl
  obtain ⟨x,hx,he⟩ := hb.1.1.2 j hj
  have hn : (ℓ l).2 ∉ g.evenUnion A := by
    rw [← hu]
    exact Auxiliary257.notMem_of_mem_cluster_closeAt hx (by rw [← he]; exact hh)
  simp only [R, eff, hj, ↓reduceIte, Auxiliary257.clusterOff_of_notMem hn, key, ht]

theorem to_loss {r : Fin g.n} {a b : Fin g.n → ℕ} {F : Test g} {d : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 ≤ d)
    (hf : raw L β g r g.evenNeighbourUnion b (one g) < ⊤)
    (h : raw L β g r (allD g) b (one g) + ENNReal.ofReal d *
      raw L β g r g.evenNeighbourUnion a F ≤ raw L β g r g.evenNeighbourUnion b (one g)) :
    d * (raw L β g r g.evenNeighbourUnion a F).toReal / exposureUnit L β g b ≤
      loss L β g r b := by
  have ht := ENNReal.add_lt_top.mp (h.trans_lt hf)
  have he := ENNReal.toReal_mono hf.ne h
  rw [ENNReal.toReal_add ht.1.ne ht.2.ne, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd] at he
  change _ ≤ _ / _ - (raw L β g r (allD g) b (one g)).toReal / exposureUnit L β g b
  rw [le_sub_iff_add_le', ← add_div]
  exact div_le_div_of_nonneg_right he (Auxiliary164.exposureUnit_nonneg hb _ _)

abbrev missed (g : ContactGraph) (j : Fin g.n) (l e : Fin g.m) : Test g :=
  fun η A ℓ => if (ℓ e).1 ∉ R g j l η A ℓ then 1 else 0

abbrev lost (g : ContactGraph) (j : Fin g.n) (l : Fin g.m) (m : ℝ) : Test g :=
  fun η A ℓ => if 4 * m ≤ ((A j).card : ℝ) then frac (A j) (R g j l η A ℓ) else 0

theorem vol_mono {n : ℕ} {A B : Fin n → Finset X} (a : Fin n → ℕ) (h : B ≤ A) :
    vol a B ≤ vol a A :=
  Finset.prod_le_prod fun i _ => pow_le_pow_left' (Nat.cast_le.mpr (Finset.card_le_card (h i))) _

theorem first {r j : Fin g.n} {l e : Fin g.m} (hj : g.odd j = true)
    (hl : (g.ends l).2 = j) (he : (g.ends e).1 = j)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hr : g.odd r = false) (hi : Incident g)
    (a : Fin g.n → ℕ) (hf : raw L β g r g.evenNeighbourUnion a (one g) < ⊤) :
    mass L β g r a (missed g j l e) ≤ loss L β g r a := by
  rw [mass_eq, ← one_mul (raw _ _ _ _ _ _ _).toReal]
  apply to_loss hb zero_le_one hf
  apply compare hb hr hi (stableNear g) (stableAll g) (near_sub g) _ _ _ _ ENNReal.ofReal_ne_top
  · intro ω ℓ A _
    unfold missed
    split <;> simp
  · intro ω ℓ A B _ hB h eq
    have hx : (ℓ e).1 ∈ (B j : Set X) := he ▸ (hB.2 e).1
    simpa [missed, same hj hl hB eq, hx] using vol_mono a h

theorem vol_extra {n : ℕ} (s : List (Fin n)) (j : Fin n) (A : Fin n → Finset X) :
    vol (markVector (s ++ [j])) A = vol (markVector s) A * (A j).card := by
  simp only [vol, markVector, List.count_append, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem second {r j : Fin g.n} {l : Fin g.m} (hj : g.odd j = true)
    (hl : (g.ends l).2 = j)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hr : g.odd r = false) (hi : Incident g)
    (s : List (Fin g.n)) (hs : s.length = 2) {t : ℝ} (ht : 0 < t)
    (hf : raw L β g r g.evenNeighbourUnion (markVector (s ++ [j])) (one g) < ⊤) :
    t * mass L β g r (markVector s) (lost g j l (t * zetaReal L β)) ≤
      loss L β g r (markVector (s ++ [j])) := by
  let m := t * zetaReal L β
  have hz := Auxiliary214.zetaReal_pos' hb
  have hm : 0 < m := mul_pos ht hz
  have hu : exposureUnit L β g (markVector (s ++ [j])) =
      exposureUnit L β g (markVector s) * zetaReal L β := by
    simp [exposureUnit, sum_markVector, hs]
  have he (x : ℝ) : t * (x / exposureUnit L β g (markVector s)) =
      m * x / exposureUnit L β g (markVector (s ++ [j])) := by
    rw [hu, show m * x = (t * x) * zetaReal L β by unfold m; ring,
      mul_div_mul_right _ _ hz.ne', mul_div_assoc]
  rw [mass_eq, he]
  apply to_loss hb hm.le hf
  have bound (η : Eff g) (A : Tup g) (ℓ : Lab g) :
      ENNReal.ofReal m * (vol (markVector s) A * lost g j l m η A ℓ) ≤
      vol (markVector s) A * gap (A j) (R g j l η A ℓ) := by
    rw [mul_left_comm]
    apply mul_le_mul_right
    unfold lost
    split_ifs with h
    · have hd : ENNReal.ofReal m ≤ (A j).card := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hn := (ENNReal.ofReal_pos.mpr hm).trans_le hd
      exact (mul_le_mul_left hd _).trans (ENNReal.mul_div_cancel hn.ne' (by simp)).le
    · simp
  apply compare hb hr hi (stableNear g) (stableAll g) (near_sub g) _ _ _ _ ENNReal.ofReal_ne_top
  · intro ω ℓ A _
    rw [vol_extra]
    exact (bound _ _ _).trans (mul_le_mul_right (gap_le _ _) _)
  · intro ω ℓ A B _ hB h eq
    rw [vol_extra, vol_extra]
    refine (add_le_add (mul_le_mul_left (vol_mono _ h) _) (bound _ _ _)).trans ?_
    rw [same hj hl hB eq, ← mul_add, add_comm]
    have hh : keep (A j) (B j : Set X) = B j := by
      ext x; simp only [keep, Finset.mem_filter, Finset.mem_coe]; exact and_iff_right_of_imp fun hx => h j hx
    have ht' := split_card (A j) (B j : Set X)
    erw [hh] at ht'
    rw [ht']

theorem drop {A : Finset X} {S : Set X} {m : ℝ} (ha : 4 * m ≤ (A.card : ℝ))
    (hs : (S.encard : ℝ≥0∞) < ENNReal.ofReal (2 * m)) : 1 ≤ 4 * frac A S := by
  have h : (↑(keep A S).card : ℝ≥0∞) ≤ S.encard := by
    have ht := ENat.toENNReal_mono (Set.encard_le_encard
      (show (keep A S : Set X) ⊆ S from fun _ hx => (Finset.mem_filter.mp hx).2))
    rw [Set.encard_coe_eq_coe_finsetCard] at ht
    simpa using ht
  have hp := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hs)
  have hn : (A.card : ℝ≥0∞) ≠ 0 := by
    have : 0 < (A.card : ℝ) := by linarith
    exact_mod_cast this.ne'
  have hk : (↑(keep A S).card : ℝ≥0∞) + (keep A S).card ≤ A.card := by
    refine (add_le_add (h.trans hs.le) (h.trans hs.le)).trans ?_
    rw [← ENNReal.ofReal_add hp.le hp.le, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hg : (↑(keep A S).card : ℝ≥0∞) ≤ gap A S :=
    (ENNReal.add_le_add_iff_right (by simp : (↑(keep A S).card : ℝ≥0∞) ≠ ⊤)).mp
      (hk.trans (split_card A S).symm.le)
  rw [frac, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hn) (by simp), one_mul]
  calc
    _ = gap A S + (keep A S).card := (split_card A S).symm
    _ ≤ gap A S + gap A S := add_le_add le_rfl hg
    _ ≤ _ := by rw [← two_mul]; exact mul_le_mul_left (by norm_num) _

theorem powers (A : Finset X) (S : Set X) (d : ℕ) (hd : d ≤ 2) :
    (A.card : ℝ≥0∞)^d ≤ (keep A S).card ^ d + (A.card : ℝ≥0∞)^d * (4 * frac A S) := by
  let x := (A.card : ℝ≥0∞)
  let y := ((keep A S).card : ℝ≥0∞)
  let z := gap A S
  have h : z + y = x := split_card _ _
  have hy : y ≤ x := le_add_self.trans h.le
  have hf : z ≤ x * frac A S := by
    by_cases hx : x = 0
    · exact (gap_le A S).trans (by rw [show (A.card : ℝ≥0∞) = 0 from hx]; simp [hx])
    exact (ENNReal.mul_div_cancel hx (by simp [x])).symm.le
  change x ^ d ≤ y ^ d + x ^ d * (4 * frac A S)
  interval_cases d
  · simp
  · simp only [pow_one]
    calc
      x = y + z := by rw [add_comm,h]
      _ ≤ y + x * frac A S := add_le_add le_rfl hf
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left' (by norm_num)
  · calc
      x^2 = y^2 + (x+y)*z := by rw [← h]; ring
      _ ≤ y^2 + (x+x)*(x*frac A S) :=
        add_le_add le_rfl (mul_le_mul' (add_le_add le_rfl hy) hf)
      _ = y^2 + x^2 * (2 * frac A S) := by ring
      _ ≤ _ := by gcongr; norm_num

abbrev vwt {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset X)
    (v : (i : Fin n) → Fin (a i) → X) : ℝ≥0∞ :=
  ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0

theorem labels {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset X) (j : Fin n) (hj : a j ≤ 2)
    (S : Set X) :
    (∑' v, vwt a A v * (if ∃ u, v j u ∉ S then 1 else 0)) ≤
      vol a A * (4 * frac (A j) S) := by
  let B := Function.update A j (keep (A j) S)
  have h : B ≤ A := by
    intro i; by_cases hi : i = j
    · subst i; rw [show B j = _ from Function.update_self ..]; exact Finset.filter_subset _ _
    · simp [B, hi]
  have hf : vol a B ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top (by simp)
  apply ENNReal.le_of_add_le_add_left hf
  refine le_trans (b := vol a A) ?_ ?_
  · rw [← count, ← count, ← tsum_add]
    apply tsum_le_tsum
    intro v
    change vwt a B v + vwt a A v * (if ∃ u, v j u ∉ S then 1 else 0) ≤ vwt a A v
    split_ifs with hv
    · obtain ⟨u,hu⟩ := hv
      have hz : vwt a B v = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_univ u) ?_)
        simp [B, keep, hu]
      change vwt a B v + vwt a A v * 1 ≤ vwt a A v
      rw [hz, zero_add, mul_one]
    · rw [mul_zero, add_zero]
      refine Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun u _ => ?_
      split_ifs with h' h'' <;> first | exact le_rfl | exact bot_le | exact absurd (h i h') h''
  · let Q (C : Fin n → Finset X) := ∏ i ∈ Finset.univ.erase j, ((C i).card : ℝ≥0∞) ^ a i
    have eq (C) : vol a C = ((C j).card : ℝ≥0∞) ^ a j * Q C :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have eq' : Q B = Q A := Finset.prod_congr rfl fun i hi => by
      rw [show B i = A i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
    rw [eq A, eq B, eq', show B j = keep (A j) S from Function.update_self ..,
      mul_right_comm _ (Q A), ← add_mul]
    exact mul_le_mul_left (powers _ _ _ hj) _

abbrev cost (m : ℝ) (A : Finset X) (x : X) (S : Set X) : ℝ≥0∞ :=
  (if 4 * m ≤ (A.card : ℝ) ∧ x ∉ S then 1 else 0) +
    4 * (if 4 * m ≤ (A.card : ℝ) then frac A S else 0)

theorem cost_le (m : ℝ) (A : Finset X) (x : X) (S : Set X) : cost m A x S ≤ 5 := by
  refine le_trans (b := 1 + 4 * (1 : ℝ≥0∞)) ?_ (by norm_num)
  apply add_le_add
  · split <;> simp
  · apply mul_le_mul_right; split
    · exact frac_le _ _
    · exact bot_le

abbrev bad (m : ℝ) (A : Finset X) (x : X) (S : Set X) {d : ℕ} (v : Fin d → X) : ℝ≥0∞ :=
  if 4 * m ≤ (A.card : ℝ) ∧
      (x ∉ S ∨ (S.encard : ℝ≥0∞) < ENNReal.ofReal (2 * m) ∨ ∃ u, v u ∉ S) then 1 else 0

theorem labels_cost {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset X) (j : Fin n)
    (hj : a j ≤ 2) (m : ℝ) (x : X) (S : Set X) :
    (∑' v, vwt a A v * bad m (A j) x S (v j)) ≤ vol a A * cost m (A j) x S := by
  by_cases ha : 4 * m ≤ ((A j).card : ℝ)
  · by_cases h : x ∉ S ∨ (S.encard : ℝ≥0∞) < ENNReal.ofReal (2 * m)
    · have hc : 1 ≤ cost m (A j) x S := by
        rcases h with h|h
        · simp [cost, ha, h]
        · exact (drop ha h).trans (by simp [cost, ha])
      rw [← count, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun v => mul_le_mul_right ?_ _
      unfold bad
      split <;> first | exact hc | exact bot_le
    · push Not at h
      simp only [bad, cost, ha, h.1, not_lt.mpr h.2, not_true_eq_false, false_or, true_and,
        ↓reduceIte, zero_add]
      exact labels a A j hj S
  · simp [bad, cost, ha]

theorem charge {r j : Fin g.n} (a : Fin g.n → ℕ) (hj : a j ≤ 2)
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : raw L β g r g.evenNeighbourUnion a (one g) < ⊤)
    (m : ℝ) (e : Fin g.m) (S : Eff g → Tup g → Lab g → Set X) :
    exposureIe L β g r a (fun η A ℓ v => bad m (A j) (ℓ e).1 (S η A ℓ) (v j)) ≤
      mass L β g r a (fun η A ℓ => cost m (A j) (ℓ e).1 (S η A ℓ)) := by
  let F : Test g := fun η A ℓ => cost m (A j) (ℓ e).1 (S η A ℓ)
  have hfin : raw L β g r g.evenNeighbourUnion a F < ⊤ := by
    refine lt_of_le_of_lt (Auxiliary164.exposure_mono L β g r _ _ a _ (fun _ _ _ _ => 5)
      fun _ _ _ _ => cost_le ..) ?_
    change raw L β g r g.evenNeighbourUnion a (fun _ _ _ => 5) < ⊤
    rw [expand]
    rw [expand] at hf
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hf (by norm_num : (5 : ℝ≥0∞) < ⊤))
    rw [← lintegral_mul_const' _ _ (by norm_num)]
    refine lintegral_mono fun ω => ?_
    simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun ℓ => tsum_le_tsum fun A => ?_
    unfold step
    split <;> simp [one, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  rw [mass_eq]
  unfold exposureIe
  apply div_le_div_of_nonneg_right _ (Auxiliary164.exposureUnit_nonneg hb _ _)
  apply ENNReal.toReal_mono hfin.ne
  refine lintegral_mono fun ω => tsum_le_tsum fun A => ?_
  dsimp only [law]
  split_ifs
  · apply ENNReal.div_le_div_right
    unfold labelledWeight
    refine tsum_le_tsum fun ℓ => ?_
    simp only [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, count]
    exact mul_le_mul_right (labels_cost a A j hj _ _ _) _
  · exact le_rfl

abbrev inside (A : Finset X) (η : Conf) (e : Bond) :=
  if ∀ x ∈ e.val, x ∈ A then η e else false

theorem restrict (A U : Finset X) (η : Conf) (x : X) (hx : cluster η x = (A : Set X)) :
    clusterOff U (inside A η) x = clusterOff U η x := by
  have hsub : cluster (closeAt U η) x ⊆ A := by
    rw [← hx]
    exact cluster_mono (by intro e; unfold closeAt; split <;> simp) x
  have eq : cluster (closeAt U (inside A η)) x = cluster (closeAt U η) x := by
    refine (cluster_mono (monotone_closeAt U (show inside A η ≤ η by
      intro e; unfold inside; split <;> simp)) x).antisymm ?_
    intro y hy
    change Relation.ReflTransGen _ x y at hy ⊢
    induction hy with
    | refl => exact .refl
    | @tail a b hxa hab ih =>
      obtain ⟨hne, hopen⟩ := hab
      refine ih.tail ⟨hne, ?_⟩
      have ha : a ∈ A := hsub hxa
      have hb : b ∈ A := hsub (hxa.tail ⟨hne,hopen⟩)
      simpa [closeAt, inside, ha, hb] using hopen
  simp only [clusterOff, eq]

theorem meas_cost (m : ℝ) (A U : Finset X) (x y : X) :
    Measurable fun η => cost m A y (clusterOff U η x) := by
  have hm : Measurable fun η => gap A (clusterOff U η x) := by
    have eq (S : Set X) : gap A S = ∑ z ∈ A, if z ∉ S then (1 : ℝ≥0∞) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, gap,
        show (A : Set X) \ S = ↑(A.filter fun z => z ∉ S) by ext; simp,
        Set.encard_coe_eq_coe_finsetCard]
      simp
    simp_rw [eq]
    exact Finset.measurable_fun_sum _ fun z _ => Measurable.ite
      (Auxiliary257.measurableSet_mem_clusterOff U x z).compl measurable_const measurable_const
  refine Measurable.add (Measurable.ite ?_ measurable_const measurable_const)
    (measurable_const.mul (Measurable.ite (MeasurableSet.const _) (hm.div_const _) measurable_const))
  exact (MeasurableSet.const _).inter (Auxiliary257.measurableSet_mem_clusterOff U x y).compl

theorem cost_div (m : ℝ) (A : Finset X) (x : X) (S : Set X) :
    cost m A x S / 5 ≤ 1 := by
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), one_mul]
  exact cost_le ..

theorem mass_div (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (F : Test g) :
    mass L β g r a (fun η A ℓ => F η A ℓ / 5) = mass L β g r a F / 5 := by
  simp only [div_eq_mul_inv, mul_comm _ (5 : ℝ≥0∞)⁻¹]
  rw [mass_scale _ _ _ _ _ _ _ (by norm_num)]
  simp [mul_comm]

end
end Z6.Auxiliary1292
