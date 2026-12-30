module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Mixed spatial pair bound -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

private noncomputable def internalMoment (p : ℕ) (A : Finset Site) : ℝ≥0∞ :=
  ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
    ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ p)

private noncomputable abbrev pairAverage (L : ℕ) (b : ℝ≥0)
    (F : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
  Auxiliary415.pairNum L b F / ENNReal.ofReal (flowG L b * chiReal L b ^ 2)

private theorem pairAverage_mono {L : ℕ} {b : ℝ≥0}
    {F G : Set Site → Set Site → ℝ≥0∞} (h : ∀ A B, F A B ≤ G A B) :
    pairAverage L b F ≤ pairAverage L b G :=
  ENNReal.div_le_div_right (Auxiliary415.pairNum_mono_on fun _ B _ _ => h _ B) _

private theorem pairAverage_add {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F G : Set Site → Set Site → ℝ≥0∞) :
    pairAverage L b (fun A B => F A B + G A B) =
      pairAverage L b F + pairAverage L b G := by
  unfold pairAverage
  rw [Auxiliary415.pairNum_add hb, ENNReal.add_div]

private theorem pairAverage_const_mul {L : ℕ} {b : ℝ≥0}
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (F : Set Site → Set Site → ℝ≥0∞) :
    pairAverage L b (fun A B => c * F A B) = c * pairAverage L b F := by
  unfold pairAverage
  rw [Auxiliary415.pairNum_const_mul hc, mul_div_assoc]

private theorem pair_left_lift {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ≥0∞) :
    pairAverage L b (fun A B => finLift (fun A' => finLift (fun _ => F A') B) A) =
      pairAverage L b (fun A _ => finLift F A) := by
  classical
  unfold pairAverage Auxiliary415.pairNum rootBracket
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hω
  congr 1
  apply tsum_congr
  intro B
  obtain ⟨x, hx⟩ := B.property.1
  have hB : (B : Set Site).Finite := hx ▸ hω x
  simp only [finLift, dite_eq_left (hω 0), dite_eq_left hB]

private theorem internalMoment_translate (p : ℕ) (z : Site) (A : Set Site) :
    finLift (internalMoment p) ((· + z) '' A) = finLift (internalMoment p) A := by
  classical
  let e : Site ↪ Site := (Equiv.addRight z).toEmbedding
  by_cases hA : A.Finite
  · obtain ⟨a, rfl⟩ := hA.exists_finset_coe
    rw [show (fun x : Site => x + z) '' (a : Set Site) = (a.map e : Set Site) from
      (Finset.coe_map e a).symm, finLift_coe, finLift_coe]
    have he (x : Site) : (Equiv.addRight z) x = x + z := rfl
    simp only [internalMoment, Finset.card_map, Finset.sum_map, e,
      Equiv.toEmbedding_apply, he, add_sub_add_right_eq_sub]
  · have hA' : ¬ ((· + z) '' A).Finite := fun h =>
      hA (h.of_finite_image (Equiv.addRight z).injective.injOn)
    simp only [finLift, dite_eq_right hA, dite_eq_right hA']

private noncomputable def uniformMean {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (s.card : ℝ≥0∞)⁻¹ * ∑ x ∈ s, f x

private theorem uniformMean_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (c : ℝ≥0∞) :
    uniformMean s (fun _ => c) = c := by
  have hcard : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp only [uniformMean, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hcard (by simp), one_mul]

private theorem uniformMean_add {α : Type*} (s : Finset α) (f g : α → ℝ≥0∞) :
    uniformMean s (fun x => f x + g x) = uniformMean s f + uniformMean s g := by
  simp only [uniformMean, Finset.sum_add_distrib, mul_add]

private theorem uniformMean_mul {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    uniformMean s (fun x => f x * c) = uniformMean s f * c := by
  simp only [uniformMean, ← Finset.sum_mul, mul_assoc]

private theorem uniformMean_mono {α : Type*} (s : Finset α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ s, f x ≤ g x) : uniformMean s f ≤ uniformMean s g :=
  mul_le_mul_right (Finset.sum_le_sum h) _

private theorem internalMoment_eq_mean (p : ℕ) (A : Finset Site) :
    internalMoment p A = uniformMean (A ×ˢ A)
      (fun uv => ENNReal.ofReal ‖latticeEuclid (uv.1 - uv.2)‖ ^ p) := by
  simp only [internalMoment, uniformMean, Finset.card_product, Nat.cast_mul, pow_two,
    Finset.sum_product, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- Average the elementary power bound over the two pairs of uniform vertices. -/
private theorem internalMoment_mul_le (i j : ℕ) (A B : Set Site) :
    finLift (internalMoment i) A * finLift (internalMoment j) B ≤
      finLift (internalMoment (i + j)) A + finLift (internalMoment (i + j)) B := by
  classical
  by_cases hA : A.Finite
  · by_cases hB : B.Finite
    · obtain ⟨a, rfl⟩ := hA.exists_finset_coe
      obtain ⟨b, rfl⟩ := hB.exists_finset_coe
      simp only [finLift_coe]
      rcases a.eq_empty_or_nonempty with rfl | ha
      · simp [internalMoment]
      rcases b.eq_empty_or_nonempty with rfl | hb
      · simp [internalMoment]
      let w (uv : Site × Site) := ENNReal.ofReal ‖latticeEuclid (uv.1 - uv.2)‖
      have hp (x y : ℝ≥0∞) : x ^ i * y ^ j ≤ x ^ (i + j) + y ^ (i + j) := by
        rw [pow_add, pow_add]
        rcases le_total x y with h | h
        · exact (mul_le_mul_left (pow_le_pow_left' h i) _).trans le_add_self
        · exact (mul_le_mul_right (pow_le_pow_left' h j) _).trans le_self_add
      simp only [internalMoment_eq_mean]
      change uniformMean (a ×ˢ a) (fun x => w x ^ i) *
        uniformMean (b ×ˢ b) (fun y => w y ^ j) ≤
        uniformMean (a ×ˢ a) (fun x => w x ^ (i + j)) +
        uniformMean (b ×ˢ b) (fun y => w y ^ (i + j))
      calc
        _ = uniformMean (a ×ˢ a) (fun x => uniformMean (b ×ˢ b) (fun y => w x ^ i * w y ^ j)) := by
          rw [← uniformMean_mul]
          apply congrArg (uniformMean (a ×ˢ a))
          funext x
          rw [mul_comm, ← uniformMean_mul]
          exact congrArg (uniformMean (b ×ˢ b)) (funext fun y => mul_comm _ _)
        _ ≤ uniformMean (a ×ˢ a) (fun x => uniformMean (b ×ˢ b)
            (fun y => w x ^ (i + j) + w y ^ (i + j))) :=
          uniformMean_mono _ fun x _ => uniformMean_mono _ fun y _ => hp (w x) (w y)
        _ = _ := by
          simp only [uniformMean_add, uniformMean_const (hb.product hb),
            uniformMean_const (ha.product ha)]
    · simp [finLift, hB]
  · simp [finLift, hA]

private theorem volumeBiased_lift_bound {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (f g k : Finset Site → ℝ≥0∞)
    {a c : ℝ≥0∞} (ha : a ≠ ⊤) (hc : c ≠ ⊤)
    (h : ∀ A, A.Nonempty → f A ≤ a * g A + c * k A) :
    volumeBiased L b (finLift f) ≤
      a * volumeBiased L b (finLift g) + c * volumeBiased L b (finLift k) :=
  Auxiliary2967.vb_linear_bound hb _ _ _ a c ha hc
    (fun A hA => by simpa only [finLift_coe] using h A hA)

private theorem positive_error_mean {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (D : Finset Site → ℝ) {d : ℝ} (hd : 0 < d)
    (hvar : volumeBiased L b (finLift fun A => ENNReal.ofReal ((D A - 1) ^ 2)) ≤
      ENNReal.ofReal (2 * d)) :
    volumeBiased L b (finLift fun A => ENNReal.ofReal (D A - 1)) ≤
      ENNReal.ofReal (2 * Real.sqrt d) := by
  let r := Real.sqrt d
  let q := (2 * r)⁻¹
  have hr : 0 < r := Real.sqrt_pos.2 hd
  have hr₂ : r ^ 2 = d := Real.sq_sqrt hd.le
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h := Auxiliary2967.vb_linear_bound hb
    (finLift fun A => ENNReal.ofReal (D A - 1))
    (finLift fun A => ENNReal.ofReal ((D A - 1) ^ 2)) (fun _ => 1)
    (ENNReal.ofReal q) (ENNReal.ofReal r) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun A _ => by
      simp only [finLift_coe, mul_one, ← ENNReal.ofReal_mul hq,
        ← ENNReal.ofReal_add (mul_nonneg hq (sq_nonneg _)) hr.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [q]
      rw [← sub_le_iff_le_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * r)]
      nlinarith only [sq_nonneg ((D A - 1) - r)])
  calc
    _ ≤ ENNReal.ofReal q * ENNReal.ofReal (2 * d) + ENNReal.ofReal r := by
      rw [Auxiliary2967.vb_one hb, mul_one] at h
      exact h.trans (add_le_add (mul_le_mul_right hvar _) le_rfl)
    _ = ENNReal.ofReal (2 * r) := by
      rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add (by positivity) hr.le]
      congr 1
      dsimp only [q]
      rw [← hr₂]
      field_simp
      ring

/-- Upper bound on the first marginal using the positive part of its density error. -/
private theorem first_marginal_bound {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (D : Finset Site → ℝ)
    (H J : Finset Site → ℝ≥0∞) {d : ℝ} (hd : 0 < d)
    {c g mt ms : ℝ≥0∞} (hc : c ≠ ⊤) (hg : g ≠ ⊤) (hmt : mt ≠ ⊤)
    (hD : ∀ A : Finset Site, A.Nonempty → ENNReal.ofReal (D A) ≤ g)
    (hvar : volumeBiased L b (finLift fun A => ENNReal.ofReal ((D A - 1) ^ 2)) ≤
      ENNReal.ofReal (2 * d))
    (hH : volumeBiased L b (finLift H) = mt) (hJ : volumeBiased L b (finLift J) = ms)
    (hseed : ∀ A, A.Nonempty → H A ≤ c * (mt + J A)) :
    volumeBiased L b (finLift fun A => ENNReal.ofReal (D A) * H A) ≤
      mt + c * (ENNReal.ofReal (2 * Real.sqrt d) * mt + g * ms) := by
  let e (A : Finset Site) := ENNReal.ofReal (D A - 1)
  have he (A : Finset Site) (hA : A.Nonempty) : e A ≤ g :=
    calc
      e A ≤ ENNReal.ofReal (D A) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ g := hD A hA
  have herr : volumeBiased L b (finLift fun A => e A * H A) ≤
      c * (ENNReal.ofReal (2 * Real.sqrt d) * mt + g * ms) := by
    calc
      _ ≤ (c * mt) * volumeBiased L b (finLift e) + (c * g) * volumeBiased L b (finLift J) := by
        apply volumeBiased_lift_bound hb _ _ _ (ENNReal.mul_ne_top hc hmt) (ENNReal.mul_ne_top hc hg)
        intro A hA
        calc
          _ ≤ e A * (c * (mt + J A)) := mul_le_mul_right (hseed A hA) _
          _ = (c * mt) * e A + c * e A * J A := by ring
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right (he A hA) _) _)
      _ ≤ (c * mt) * ENNReal.ofReal (2 * Real.sqrt d) + (c * g) * ms := by
        rw [hJ]
        gcongr
        exact positive_error_mean hb D hd hvar
      _ = _ := by ring
  calc
    _ ≤ 1 * volumeBiased L b (finLift H) + 1 * volumeBiased L b (finLift fun A => e A * H A) := by
      apply volumeBiased_lift_bound hb _ _ _ ENNReal.one_ne_top ENNReal.one_ne_top
      intro A _
      rw [one_mul, one_mul]
      rw [show H A + e A * H A = (1 + e A) * H A by rw [add_mul, one_mul]]
      refine mul_le_mul_left ?_ _
      calc
        ENNReal.ofReal (D A) = ENNReal.ofReal (1 + (D A - 1)) := by ring_nf
        _ ≤ 1 + e A := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_add_le
    _ ≤ _ := by simpa only [one_mul, hH] using add_le_add (le_refl mt) herr

private theorem finLift_two_mul (f g : Finset Site → ℝ≥0∞) (A B : Set Site) :
    finLift (fun A' => finLift (fun B' => f A' * g B') B) A = finLift f A * finLift g B := by
  classical
  by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [finLift, hA, hB]

private theorem lifted_seed_bound {L p : ℕ} {s t : ℝ≥0} {c m : ℝ≥0∞}
    (h : ∀ A : Finset Site, A.Nonempty →
      seedSpatialMoment L s t p A ≤ c * (m + internalMoment p A)) (A : Set Site) :
    finLift (seedSpatialMoment L s t p) A ≤ c * (m + finLift (internalMoment p) A) := by
  classical
  by_cases hA : A.Finite
  · obtain ⟨a, rfl⟩ := hA.exists_finset_coe
    rw [finLift_coe, finLift_coe]
    rcases a.eq_empty_or_nonempty with rfl | ha
    · simp [seedSpatialMoment]
    · exact h a ha
  · simp [finLift, hA]

private theorem mixed_pair_assembly {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (H J Iₛ Jₛ : Set Site → ℝ≥0∞) {ci cj mi mj : ℝ≥0∞}
    (hci : ci ≠ ⊤) (hcj : cj ≠ ⊤) (hmi : mi ≠ ⊤) (hmj : mj ≠ ⊤)
    (hI : ∀ A, H A ≤ ci * (mi + Iₛ A))
    (hJ : ∀ B, J B ≤ cj * (mj + Jₛ B)) :
    pairAverage L b (fun A B => H A * J B) ≤
      cj * (mj * pairAverage L b (fun A _ => H A) +
        ci * (mi * pairAverage L b (fun _ B => Jₛ B) +
          pairAverage L b (fun A B => Iₛ A * Jₛ B))) := by
  calc
    _ ≤ pairAverage L b (fun A B =>
        cj * (mj * H A + ci * (mi * Jₛ B + Iₛ A * Jₛ B))) := by
      apply pairAverage_mono
      intro A B
      calc
        _ ≤ H A * (cj * (mj + Jₛ B)) := mul_le_mul_right (hJ B) _
        _ = cj * (mj * H A + H A * Jₛ B) := by ring
        _ ≤ cj * (mj * H A + (ci * (mi + Iₛ A)) * Jₛ B) := by gcongr; exact hI A
        _ = _ := by ring
    _ = _ := by
      simp only [pairAverage_const_mul _ hcj, pairAverage_add hb,
        pairAverage_const_mul _ hmj, pairAverage_const_mul _ hci, pairAverage_const_mul _ hmi]

private theorem mixed_scalar_bound {G d Ci Cj mi mj si sj sij : ℝ}
    (hG : 0 < G) (hCi : 1 ≤ Ci) (hCj : 1 ≤ Cj)
    (hmi : 0 ≤ mi) (hmj : 0 ≤ mj) (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hsij : 0 ≤ sij) :
    ENNReal.ofReal (Cj / G) *
        (ENNReal.ofReal mj * (ENNReal.ofReal mi + ENNReal.ofReal (Ci / G) *
          (ENNReal.ofReal (2 * Real.sqrt d) * ENNReal.ofReal mi +
            ENNReal.ofReal G⁻¹ * ENNReal.ofReal si)) +
          ENNReal.ofReal (Ci / G) * (ENNReal.ofReal mi * (ENNReal.ofReal G⁻¹ * ENNReal.ofReal sj) +
            (ENNReal.ofReal G⁻¹ * ENNReal.ofReal sij + ENNReal.ofReal G⁻¹ * ENNReal.ofReal sij))) ≤
      ENNReal.ofReal (2 * Ci * Cj *
        ((1 + Real.sqrt d / G) / G * mi * mj + (si * mj + mi * sj + sij) / G ^ 3)) := by
  have hCi₀ : 0 ≤ Ci := zero_le_one.trans hCi
  have hCj₀ : 0 ≤ Cj := zero_le_one.trans hCj
  let C := 2 * Ci * Cj
  have hCjC : Cj ≤ C := by
    calc
      Cj = 1 * Cj := (one_mul _).symm
      _ ≤ C := mul_le_mul_of_nonneg_right (by linarith) hCj₀
  have hCiCjC : Ci * Cj ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hCi₀ hCj₀]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = Cj * (mi * mj / G) + C * (Real.sqrt d * mi * mj / G ^ 2) +
        (Ci * Cj) * ((si * mj + mi * sj) / G ^ 3) + C * (sij / G ^ 3) := by
          dsimp [C]
          field_simp
          ring
    _ ≤ C * (mi * mj / G) + C * (Real.sqrt d * mi * mj / G ^ 2) +
        C * ((si * mj + mi * sj) / G ^ 3) + C * (sij / G ^ 3) := by gcongr
    _ = _ := by field_simp; ring

set_option linter.unusedVariables false in
/-- The mixed seed moment bound, conditional on the seed, window, and rerooting inputs. -/
theorem spatial_mixed_pair_bound_of_inputs
    (h_spatial_seed_bound : ∀ (p : ℕ) (hp : 2 ≤ p)
          (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
          ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
            seedSpatialMoment L βs βt p A ≤
              ENNReal.ofReal (C / flowG L βs) * (ENNReal.ofReal (twoPointMoment L βt p) +
                (((A.card : ℝ≥0∞) ^ 2)⁻¹ * ∑ u ∈ A, ∑ u' ∈ A,
                ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p))))
    (h_crude_spatial_window_transport : ∀ (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
          (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
          ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
            entryS0 L / 2 ≤ flowTime L βs ∧ βs ≤ βt ∧
            (∀ F : Finset (Fin 6 → ℤ) → ℝ≥0∞,
              (rootBracket L βs (fun ω A =>
                  ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                    (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                      finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                        F A') (B : Set (Fin 6 → ℤ))) A) /
                ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) =
                volumeBiased L βs (finLift fun A =>
                  ENNReal.ofReal (attachRate L βs 1 A) * F A)) ∧
            volumeBiased L βs (finLift fun A => ENNReal.ofReal ((attachRate L βs 1 A - 1) ^ 2)) ≤
              ENNReal.ofReal (2 * flowLambda L βt) ∧
            (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L βs 1 A ≤ (flowG L βs)⁻¹) ∧
            volumeBiased L βs (finLift fun A =>
                ENNReal.ofReal (((seedSpatialMoment L βs βt 0 A).toReal - 1) ^ 2)) ≤
              ENNReal.ofReal ((C * (κ * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs)) ^ 2) ∧
            ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
              seedSpatialMoment L βs βt 0 A ≤ ENNReal.ofReal (1 + C / flowG L βs) ∧
                ENNReal.ofReal (1 - C / flowG L βs) ≤ seedSpatialMoment L βs βt 0 A)
    (h_spatial_reroot : ∀ (L : ℕ) (βs βt : ℝ≥0) (hst : βs < βt)
          (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          seedSpatialMoment L βs βt 0 A =
            susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
              ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
                ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
        volumeBiased L βs (finLift fun A =>
            ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
              ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
          ENNReal.ofReal (twoPointMoment L βs p) ∧
        volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
          ENNReal.ofReal (twoPointMoment L βt p))
    (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - Real.log (1 / flowLambda L βt) →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  seedSpatialMoment L βs βt i A' *
            seedSpatialMoment L βs βt j B') (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (C * ((1 + Real.sqrt (flowLambda L βt) / flowG L βs) / flowG L βs * twoPointMoment L βt i * twoPointMoment L βt j +
            (twoPointMoment L βs i * twoPointMoment L βt j + twoPointMoment L βt i * twoPointMoment L βs j + twoPointMoment L βs (i + j)) /
              flowG L βs ^ 3)) := by
  classical
  obtain ⟨Ci₀, Ni, hseed_i⟩ := h_spatial_seed_bound i hi δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cj₀, Nj, hseed_j⟩ := h_spatial_seed_bound j hj δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, Nw, hwindow⟩ :=
    h_crude_spatial_window_transport 1 (Or.inl rfl) δ M c₀ K K' hc₀ hc₀1
  let Ci := max Ci₀ 1
  let Cj := max Cj₀ 1
  have hCi : 1 ≤ Ci := le_max_right _ _
  have hCj : 1 ≤ Cj := le_max_right _ _
  refine ⟨2 * Ci * Cj, max (max Ni Nj) (max Nw (max 1 ⌈2 * c₀⁻¹⌉₊)), ?_⟩
  intro L hL T hist βt hβt ht₀ htT βs htime
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨hs₀, hst, hmarginal, hvar, hcap, _⟩ :=
    hwindow L (by omega) T hist βt hβt ht₀ htT βs (by simpa using htime)
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  let G := flowG L βs
  let d := flowLambda L βt
  have hG : 0 < G := Auxiliary243.flowG_pos hL₁ hβs
  obtain ⟨hβt_half, hd_upper⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hist hβt ht₀ htT
  have hd : 0 < d :=
    flowLambda_pos hL₁ (by linarith only [hβt_half]) (by simpa using hβt)
  have hd_small : d < 1 := by
    have hLlarge : ⌈2 * c₀⁻¹⌉₊ ≤ L := by omega
    have hcount : L ≤ rangeCount L := by have := two_mul_le_rangeCount L; omega
    have hlarge : 2 * c₀⁻¹ ≤ (rangeCount L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hLlarge.trans hcount)
    have hcount_pos : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL₁
    have hc_inv : 0 < c₀⁻¹ := inv_pos.mpr hc₀
    apply hd_upper.trans_lt
    rw [entryJ, ← div_eq_mul_inv, div_lt_one hcount_pos]
    linarith
  have hst' : βs < βt := by
    refine lt_of_le_of_ne hst fun heq => ?_
    have hlog : 0 < Real.log (1 / d) := Real.log_pos ((lt_div_iff₀ hd).2 (by simpa using hd_small))
    change flowTime L βs = flowTime L βt - Real.log (1 / d) at htime
    rw [heq] at htime
    linarith
  let mt (p : ℕ) := ENNReal.ofReal (twoPointMoment L βt p)
  let ms (p : ℕ) := ENNReal.ofReal (twoPointMoment L βs p)
  let H := seedSpatialMoment L βs βt
  let J := internalMoment
  let g := ENNReal.ofReal G⁻¹
  let ci := ENNReal.ofReal (Ci / G)
  let cj := ENNReal.ofReal (Cj / G)
  have hci : ci ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcj : cj ≠ ⊤ := ENNReal.ofReal_ne_top
  have hseedI (A : Finset Site) (hA : A.Nonempty) : H i A ≤ ci * (mt i + J i A) :=
    (hseed_i L (by omega) T hist βs βt hst' hβt hs₀ htT A hA).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (le_max_left Ci₀ 1) hG.le)) _)
  have hseedJ (A : Finset Site) (hA : A.Nonempty) : H j A ≤ cj * (mt j + J j A) :=
    (hseed_j L (by omega) T hist βs βt hst' hβt hs₀ htT A hA).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (le_max_left Cj₀ 1) hG.le)) _)
  have hJ (p : ℕ) : volumeBiased L βs (finLift (J p)) = ms p :=
    (h_spatial_reroot L βs βt hst' hβt p).2.1
  have hHi : volumeBiased L βs (finLift (H i)) = mt i :=
    (h_spatial_reroot L βs βt hst' hβt i).2.2
  have hcap' (A : Set Site) : ENNReal.ofReal (finLift (attachRate L βs 1) A) ≤ g := by
    by_cases hA : A.Finite
    · obtain ⟨a, rfl⟩ := hA.exists_finset_coe
      rw [finLift_coe]
      rcases a.eq_empty_or_nonempty with rfl | ha
      · simp [attachRate]
      · exact ENNReal.ofReal_le_ofReal (hcap a ha)
    · simp [finLift, hA]
  have hleft :
      pairAverage L βs (fun A _ => finLift (H i) A) ≤
        mt i + ci * (ENNReal.ofReal (2 * Real.sqrt d) * mt i + g * ms i) := by
    rw [← pair_left_lift hβs (H i)]
    unfold pairAverage Auxiliary415.pairNum
    rw [hmarginal (H i)]
    exact first_marginal_bound hβs (attachRate L βs 1) (H i) (J i) hd
      hci ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (fun A hA => ENNReal.ofReal_le_ofReal (hcap A hA)) hvar hHi (hJ i) hseedI
  have hleftJ (p : ℕ) : pairAverage L βs (fun A _ => finLift (J p) A) ≤ g * ms p := by
    simpa only [← hJ p] using
      Auxiliary415.pair_left_le hL₁ hβs hcap' (finLift (J p))
  have hrightJ (p : ℕ) : pairAverage L βs (fun _ B => finLift (J p) B) ≤ g * ms p := by
    simpa only [← hJ p] using
      Auxiliary415.pair_right_le hL₁ hβs hcap' (finLift (J p)) (fun z A => internalMoment_translate p z A)
  have hJJ :
      pairAverage L βs (fun A B => finLift (J i) A * finLift (J j) B) ≤
        g * ms (i + j) + g * ms (i + j) := by
    calc
      _ ≤ pairAverage L βs (fun A B => finLift (J (i + j)) A + finLift (J (i + j)) B) :=
        pairAverage_mono (internalMoment_mul_le i j)
      _ ≤ _ := by
        rw [pairAverage_add hβs]
        exact add_le_add (hleftJ _) (hrightJ _)
  change pairAverage L βs (fun A B => finLift (fun A' =>
    finLift (fun B' => H i A' * H j B') B) A) ≤ _
  simp_rw [finLift_two_mul]
  refine (mixed_pair_assembly hβs _ _ _ _ hci hcj ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (lifted_seed_bound hseedI) (lifted_seed_bound hseedJ)).trans ?_
  calc
    _ ≤ cj * (mt j * (mt i + ci * (ENNReal.ofReal (2 * Real.sqrt d) * mt i + g * ms i)) +
        ci * (mt i * (g * ms j) + (g * ms (i + j) + g * ms (i + j)))) := by
      have hfirst := mul_le_mul_right hleft (mt j)
      have hsecond := add_le_add (mul_le_mul_right (hrightJ j) (mt i)) hJJ
      exact mul_le_mul_right (add_le_add hfirst (mul_le_mul_right hsecond ci)) cj
    _ ≤ _ := by
      have hm (b : ℝ≥0) (p : ℕ) : 0 ≤ twoPointMoment L b p :=
        tsum_nonneg fun x => mul_nonneg (by positivity) (normalizedTwoPoint_nonneg L b x)
      exact mixed_scalar_bound hG hCi hCj (hm βt i) (hm βt j) (hm βs i) (hm βs j) (hm βs (i + j))

end Z6

end
