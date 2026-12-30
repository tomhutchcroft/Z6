module

public import Mathlib
public import Z6.Defs.Sec2
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Bridge.Moments

/-! The weight `wt A b c = |A|² J_A(b) J_A(c)` of an exterior cluster, the mass-transport weight `GG`,
and its measurability and translation covariance. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace Z6.Auxiliary538

/-- `J_A(b) = ∑_(x ∈ A) J(b - x)`. -/
@[expose] noncomputable def jmass (L : ℕ) (A : Set (Fin 6 → ℤ)) (b : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' x : A, ENNReal.ofReal (interaction L (b - x.val))

/-- `|A|² J_A(b) J_A(c)`. -/
@[expose] noncomputable def wt (L : ℕ) (A : Set (Fin 6 → ℤ)) (b c : Fin 6 → ℤ) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) ^ 2 * jmass L A b * jmass L A c

/-- The exterior moment `h_F(b, c) = 𝔼^F ∑_C |C|² J_C(b) J_C(c)` of the paper. -/
@[expose] noncomputable def hh (L : ℕ) (β : ℝ≥0) (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ) :
    ℝ≥0∞ :=
  ∫⁻ ω, ∑' A : clustersOff F ω, wt L A.val b c ∂percolationMeasure L β

/-- The mass-transport weight of the ordered pair `(A, B)`. -/
@[expose] noncomputable def GG (L : ℕ)
    (Φ : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (int : Set (Fin 6 → ℤ) → (Bond → Bool) → (Bond → Bool))
    (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  finLift (fun F : Finset (Fin 6 → ℤ) =>
    ∑ b ∈ F, ∑ c ∈ F, wt L A b c * Φ (int F ω) F b c) B

theorem measurable_jmass (L : ℕ) (b : Fin 6 → ℤ) :
    Measurable fun A : Set (Fin 6 → ℤ) => jmass L A b := by
  classical
  have h : (fun A : Set (Fin 6 → ℤ) => jmass L A b) = fun A =>
      ∑' x : Fin 6 → ℤ, A.indicator (fun x => ENNReal.ofReal (interaction L (b - x))) x := by
    funext A
    exact tsum_subtype A (fun x => ENNReal.ofReal (interaction L (b - x)))
  rw [h]
  refine Measurable.tsum fun x => ?_
  have : (fun A : Set (Fin 6 → ℤ) =>
      A.indicator (fun x => ENNReal.ofReal (interaction L (b - x))) x) = fun A =>
      if x ∈ A then ENNReal.ofReal (interaction L (b - x)) else 0 := by
    funext A
    simp only [Set.indicator_apply]
  rw [this]
  exact Measurable.ite (measurableSet_mem x) measurable_const measurable_const

theorem measurable_wt (L : ℕ) (b c : Fin 6 → ℤ) :
    Measurable fun A : Set (Fin 6 → ℤ) => wt L A b c :=
  (((Bridge.measurable_coe_encard).pow_const 2).mul (measurable_jmass L b)).mul
    (measurable_jmass L c)

theorem measurable_GG {L : ℕ}
    {Φ : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    {int : Set (Fin 6 → ℤ) → (Bond → Bool) → (Bond → Bool)}
    (hΦ : ∀ (F : Finset (Fin 6 → ℤ)) b c, Measurable fun ω => Φ (int F ω) F b c)
    (A B : Finset (Fin 6 → ℤ)) :
    Measurable fun ω => GG L Φ int ω (A : Set (Fin 6 → ℤ)) B := by
  simp only [GG, finLift_coe]
  exact Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ =>
    measurable_const.mul (hΦ B b c)

theorem jmass_shift (L : ℕ) (A : Set (Fin 6 → ℤ)) (b z : Fin 6 → ℤ) :
    jmass L ((· + z) '' A) (z + b) = jmass L A b := by
  unfold jmass
  rw [tsum_image (fun x : Fin 6 → ℤ => ENNReal.ofReal (interaction L (z + b - x)))
    (add_left_injective z).injOn]
  refine tsum_congr fun x => ?_
  have : z + b - (x.val + z) = b - x.val := by abel
  simp only [this]

theorem wt_shift (L : ℕ) (A : Set (Fin 6 → ℤ)) (b c z : Fin 6 → ℤ) :
    wt L ((· + z) '' A) (z + b) (z + c) = wt L A b c := by
  unfold wt
  rw [jmass_shift, jmass_shift, (add_left_injective z).injOn.encard_image]

theorem GG_shift {L : ℕ}
    {Φ : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    {int : Set (Fin 6 → ℤ) → (Bond → Bool) → (Bond → Bool)}
    (hcov : ∀ (z : Fin 6 → ℤ) (ω : Bond → Bool) (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ),
      Φ (int (F.map (Equiv.addLeft z).toEmbedding : Finset (Fin 6 → ℤ)) (shiftConfig z ω))
        (F.map (Equiv.addLeft z).toEmbedding) (z + b) (z + c) = Φ (int F ω) F b c)
    (z : Fin 6 → ℤ) (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) :
    GG L Φ int (shiftConfig z ω) ((· + z) '' A) ((· + z) '' B) = GG L Φ int ω A B := by
  classical
  unfold GG
  by_cases hB : B.Finite
  · obtain ⟨Fs, rfl⟩ := hB.exists_finset_coe
    have himg : ((· + z) '' (↑Fs : Set (Fin 6 → ℤ))) =
        ↑(Fs.map (Equiv.addLeft z).toEmbedding) := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding,
        Equiv.coe_addLeft]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, add_comm z a⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, add_comm a z⟩
    rw [himg, finLift_coe, finLift_coe, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addLeft]
    rw [wt_shift, hcov]
  · have hB' : ¬ ((· + z) '' B).Finite := fun h =>
      hB ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
    simp only [finLift, hB, hB', dite_false]

theorem tsum_fin_two_eq {α : Type*} (Q : α → α → ℝ≥0∞) :
    ∑' y : Fin 2 → α, Q (y 0) (y 1) = ∑' a, ∑' b, Q a b := by
  rw [← (piFinTwoEquiv fun _ : Fin 2 => α).symm.tsum_eq]
  exact tsum_prod (f := Q)

theorem tsum_fin_two_prod {α : Type*} (g : Fin 2 → α → ℝ≥0∞) :
    ∑' x : Fin 2 → α, ∏ j, g j (x j) = ∏ j, ∑' a, g j a := by
  simp only [Fin.prod_univ_two]
  rw [tsum_fin_two_eq (fun a b => g 0 a * g 1 b)]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem term_eq (L : ℕ) (β : ℝ≥0) (hζ : 0 < zetaReal L β)
    (Φ : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (int : Set (Fin 6 → ℤ) → (Bond → Bool) → (Bond → Bool)) (ω : Bond → Bool)
    (A : Set (Fin 6 → ℤ)) (hA : A.Finite) (hA0 : A.Nonempty)
    (F : Set (Fin 6 → ℤ)) (hF : F.Finite) (hF0 : F.Nonempty) :
    (∑' (_ : A) (_ : F) (x : Fin 2 → A) (y : Fin 2 → F),
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
        (ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F) *
          finLift (fun S => Φ (int F ω) S ((y 0).val) ((y 1).val)) F)) =
      GG L Φ int ω A F := by
  classical
  obtain ⟨Fs, rfl⟩ := hF.exists_finset_coe
  have ha0 : (A.encard : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Set.encard_pos.2 hA0).ne'
  have hatop : (A.encard : ℝ≥0∞) ≠ ⊤ := by exact_mod_cast hA.encard_lt_top.ne
  have hf0 : ((Fs : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Set.encard_pos.2 hF0).ne'
  have hftop : ((Fs : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ≠ ⊤ := by
    exact_mod_cast (Set.finite_coe_iff.1 inferInstance : (Fs : Set (Fin 6 → ℤ)).Finite).encard_lt_top.ne
  set a : ℝ≥0∞ := (A.encard : ℝ≥0∞) with ha
  set f : ℝ≥0∞ := ((Fs : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) with hf
  have hr : ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β (Fs : Set (Fin 6 → ℤ))) =
      a / f := by
    have hfpos : 0 < f.toReal := ENNReal.toReal_pos hf0 hftop
    have h1 : normalizedVolume L β A / normalizedVolume L β (Fs : Set (Fin 6 → ℤ)) =
        a.toReal / f.toReal := by
      unfold normalizedVolume
      rw [div_div_div_cancel_right₀ hζ.ne']
    rw [h1, ENNReal.ofReal_div_of_pos hfpos, ENNReal.ofReal_toReal hatop,
      ENNReal.ofReal_toReal hftop]
  have hfr : f * (a / f) = a := by
    rw [mul_comm]
    exact ENNReal.div_mul_cancel hf0 hftop
  simp only [finLift_coe, hr, ENNReal.tsum_set_const]
  rw [tsum_comm]
  have hx : ∀ y : Fin 2 → (↑Fs : Set (Fin 6 → ℤ)),
      (∑' x : Fin 2 → A, ∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) =
        jmass L A (y 0).val * jmass L A (y 1).val := fun y => by
    rw [tsum_fin_two_prod (fun j (a : A) => ENNReal.ofReal (interaction L ((y j).val - a.val))),
      Fin.prod_univ_two]
    rfl
  simp only [ENNReal.tsum_mul_right, hx]
  have hy : ∑' y : Fin 2 → (↑Fs : Set (Fin 6 → ℤ)),
      (jmass L A (y 0).val * jmass L A (y 1).val) * (a / f * Φ (int ↑Fs ω) Fs (y 0).val (y 1).val) =
      ∑ b ∈ Fs, ∑ c ∈ Fs, (jmass L A b * jmass L A c) * (a / f * Φ (int ↑Fs ω) Fs b c) := by
    rw [tsum_fin_two_eq (fun b c : (↑Fs : Set (Fin 6 → ℤ)) =>
      (jmass L A b.val * jmass L A c.val) * (a / f * Φ (int ↑Fs ω) Fs b.val c.val))]
    let G : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun b c =>
      jmass L A b * jmass L A c * (a / f * Φ (int ↑Fs ω) Fs b c)
    have h2 : ∀ b : Fin 6 → ℤ, ∑' c : (↑Fs : Set (Fin 6 → ℤ)), G b c.val = ∑ c ∈ Fs, G b c :=
      fun b => Finset.tsum_subtype' Fs (G b)
    rw [tsum_congr (fun b : (↑Fs : Set (Fin 6 → ℤ)) => h2 b.val)]
    exact Finset.tsum_subtype' Fs (fun b => ∑ c ∈ Fs, G b c)
  rw [hy]
  unfold GG
  rw [finLift_coe]
  show a * (f * _) = _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold wt
  calc a * (f * (jmass L A b * jmass L A c * (a / f * Φ (int ↑Fs ω) Fs b c)))
      = a * (f * (a / f)) * (jmass L A b * jmass L A c) * Φ (int ↑Fs ω) Fs b c := by ring
    _ = _ := by rw [hfr]; ring

end Z6.Auxiliary538

end
