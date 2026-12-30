module

public import Z6.TwoPoint.Exit.Box
public import Z6.TwoPoint.Exit.Shapes
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-!
# The box rows `U_R` and `h_R`
The later sums are finite for each `R` because the box is centred at the target. The inequality
`self_bound` is the one absorbed in the criterion. Nothing is assumed about the later intensity.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Exit
open Auxiliary93

theorem box_shift (R : ℕ) (y z : Pt) (ω : Config) :
    boxConfig R (y + z) (shiftConfig z ω) = shiftConfig z (boxConfig R y ω) := by
  funext e
  obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e
  rw [shiftConfig_apply_bondTranslate]
  simp only [boxConfig, shiftConfig_apply_bondTranslate]
  refine if_congr ?_ rfl rfl
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b => simp [bondTranslate_mk]

theorem pE_shift (L : ℕ) (γ : ℝ≥0) (R : ℕ) (A : Finset Pt) (x y z : Pt) :
    pE L γ R (A.image (· + z)) (x + z) (y + z) = pE L γ R A x y := by
  rw [pE, ← (measurePreserving_shiftConfig L γ z).measure_preimage
    (measurableSet_later R _ _ _).nullMeasurableSet, pE]
  refine congrArg _ (Set.ext fun ω => ?_)
  change y + z ∈ clusterOff (A.image (· + z)) (boxConfig R (y + z) (shiftConfig z ω)) (x + z) ↔
    y ∈ clusterOff A (boxConfig R y ω) x
  rw [box_shift, Auxiliary276.clusterOff_shiftConfig]
  exact (add_left_injective z).mem_set_image

theorem pE_le_full (L : ℕ) (γ : ℝ≥0) (R : ℕ) (A : Finset Pt) (x y : Pt) :
    pE L γ R A x y ≤ pE L γ R ∅ 0 (y - x) := by
  have h := pE_shift L γ R ∅ 0 (y - x) x
  rw [Finset.image_empty, zero_add, sub_add_cancel] at h
  rw [← h]
  refine measure_mono fun ω hω => ⟨Finset.notMem_empty x, ?_⟩
  refine cluster_mono (fun e => ?_) x hω.2
  simp only [closeAt]
  split_ifs <;> simp_all

theorem pE_mem (L : ℕ) (γ : ℝ≥0) (R : ℕ) {A : Finset Pt} {x : Pt} (hx : x ∈ A) (y : Pt) :
    pE L γ R A x y = 0 := by
  simp [pE, clusterOff_of_mem hx]

/-- The support of the later row at the origin is finite. -/
theorem pE_far (L : ℕ) (γ : ℝ≥0) (R : ℕ) (y : Pt)
    (hy : y ∉ Finset.Icc (fun _ : Fin 6 => -(R : ℤ)) (fun _ => (R : ℤ))) :
    pE L γ R ∅ 0 y = 0 := by
  rw [pE]
  refine le_antisymm ((measure_mono (t := ∅) fun ω hω => hy ?_).trans (by simp)) bot_le
  rcases Relation.ReflTransGen.cases_head hω.2 with h | ⟨c, ⟨hne, ho⟩, -⟩
  · rw [← h, Finset.mem_Icc]
    constructor <;> intro i <;> simp
  · have hb := (close_open ho).2
    simp only [boxConfig] at hb
    split_ifs at hb with hbox
    have h0 := hbox 0 (Sym2.mem_mk_left _ _)
    rw [Finset.mem_Icc]
    constructor <;> intro i <;> have := abs_le.1 (h0 i) <;> simp at this ⊢ <;> omega

variable (L : ℕ) (β γ : ℝ≥0) (R : ℕ) (i : Fin 6) (b : ℝ)

/-- `U_R^A(x)`. -/
def uE (A : Finset Pt) (x : Pt) : ℝ≥0∞ := ∑' y, wE i b y * pE L γ R A x y

/-- `|B| h_R(B)`. -/
def yE (B : Finset Pt) : ℝ≥0∞ := ∑' y, wE i b y * hE L β γ R B y

/-- `κ` in `ℝ≥0∞`. -/
def kE : ℝ≥0∞ := ENNReal.ofReal (kappa L β γ)

/-- `U_R` is finite, for every later intensity. -/
theorem uE_ne_top : uE L γ R i b ∅ 0 ≠ ⊤ := by
  rw [uE, tsum_eq_sum (s := Finset.Icc (fun _ : Fin 6 => -(R : ℤ)) (fun _ => (R : ℤ)))
    fun y hy => by rw [pE_far L γ R y hy, mul_zero]]
  exact ENNReal.sum_ne_top.2 fun y _ => ENNReal.mul_ne_top (wE_ne_top i b y)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (pE_le_one L γ R ∅ 0 y))

theorem uE_le (A : Finset Pt) (x : Pt) : uE L γ R i b A x ≤ wE i b x * uE L γ R i b ∅ 0 := by
  calc _ ≤ ∑' y, wE i b y * pE L γ R ∅ 0 (y - x) := by
        unfold uE
        gcongr with y
        exact pE_le_full L γ R A x y
    _ = _ := by
        rw [uE, ← ENNReal.tsum_mul_left, ← (Equiv.addRight x).tsum_eq]
        refine tsum_congr fun y => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right, wE_add]
        ring

theorem attach_shift (B : Finset Pt) (v z : Pt) :
    attachWeight L (B.image (· + z)) (v + z) = attachWeight L B v := by
  rw [attachWeight, Finset.sum_image fun _ _ _ _ h => add_right_cancel h, attachWeight]
  exact Finset.sum_congr rfl fun u _ => by rw [add_sub_add_right_eq_sub]

theorem hE_shift (B : Finset Pt) (y z : Pt) :
    hE L β γ R (B.image (· + z)) (y + z) = hE L β γ R B y := by
  rw [hE, hE, ← (Equiv.addRight z).tsum_eq]
  simp only [Equiv.coe_addRight, attach_shift, pE_shift]
  congr 1
  exact if_congr (by simp) rfl rfl

theorem yE_shift (B : Finset Pt) (z : Pt) :
    yE L β γ R i b (B.image (· + z)) = wE i b z * yE L β γ R i b B := by
  rw [yE, yE, ← ENNReal.tsum_mul_left, ← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [Equiv.coe_addRight, hE_shift, wE_add]
  ring

theorem yE_eq (B : Finset Pt) : yE L β γ R i b B =
    sS i b B + kE L β γ * ∑' v, ENNReal.ofReal (attachWeight L B v) * uE L γ R i b B v := by
  simp only [yE, hE, mul_add]
  rw [tsum_add]
  congr 1
  · rw [sS, ← sum_mem]
    exact tsum_congr fun y => by split_ifs <;> simp
  · simp_rw [uE, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun v => tsum_congr fun y => ?_
    rw [kE]
    ring

/-- Crude bound. Source: `eq:tp-Y`. -/
theorem yE_le (B : Finset Pt) : yE L β γ R i b B ≤
    (1 + kE L β γ * jE L i b * uE L γ R i b ∅ 0) * sS i b B := by
  rw [yE_eq]
  calc _ ≤ sS i b B + kE L β γ * ∑' v, ENNReal.ofReal (attachWeight L B v) *
        (wE i b v * uE L γ R i b ∅ 0) := by
        gcongr with v
        exact uE_le L γ R i b B v
    _ = _ := by
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right, attach_tilt]
        ring

variable {L β γ}

/-- The summed box exit bound, valid also at a deleted start. -/
theorem uE_exposed (hL : 1 ≤ L) (hs : Subcritical L β) (hle : β ≤ γ) (A : Finset Pt) (x : Pt) :
    uE L γ R i b A x ≤ ∑' C : Finset Pt,
      percolationMeasure L β (Auxiliary108.exitEvent A x C x) * yE L β γ R i b C := by
  by_cases hx : x ∈ A
  · simp [uE, pE_mem L γ R hx]
  simp_rw [yE, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_le_tsum fun y => ?_
  refine (mul_le_mul_right (boxExitE hL hs hle A R x y hx) _).trans (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun C => by ring

/-- `h_R` in `ℝ≥0∞`. -/
def yN (L : ℕ) (β γ : ℝ≥0) (R : ℕ) (i : Fin 6) (b : ℝ) (B : Finset Pt) : ℝ≥0∞ :=
  yE L β γ R i b B / B.card

theorem yN_shift (B : Finset Pt) (z : Pt) :
    yN L β γ R i b (B.image (· + z)) = wE i b z * yN L β γ R i b B := by
  rw [yN, yE_shift, card_shift, mul_div_assoc, yN]

theorem yN_le (B : Finset Pt) : yN L β γ R i b B ≤
    (1 + kE L β γ * jE L i b * uE L γ R i b ∅ 0) * xS i b B := by
  rw [yN, xS, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (yE_le L β γ R i b B) _

/-- `h_R ≤ X_+ + p T h_R`, unnormalised. Source: `tp:exit`, step 2. -/
theorem yE_row (hL : 1 ≤ L) (hs : Subcritical L β) (hle : β ≤ γ) (B : Finset Pt) :
    yE L β γ R i b B ≤ sS i b B + kE L β γ * ∑' C, edge L β B C * yN L β γ R i b C := by
  rw [yE_eq]
  gcongr
  calc _ ≤ ∑' v, ENNReal.ofReal (attachWeight L B v) * ∑' C : Finset Pt,
        percolationMeasure L β (Auxiliary108.exitEvent B v C v) * yE L β γ R i b C := by
        gcongr with v
        exact uE_exposed R i b hL hs hle B v
    _ = _ := by
        rw [group_ends]
        refine tsum_congr fun C => ?_
        obtain rfl | hC := C.eq_empty_or_nonempty
        · simp [edge]
        · have hc : (C.card : ℝ≥0∞) ≠ 0 := by simpa using hC.ne_empty
          rw [edge, yN]
          calc _ = shapeProb L β B C * (mergeRate L B C *
                (C.card * (yE L β γ R i b C / C.card))) := by
                rw [ENNReal.mul_div_cancel hc (ENNReal.natCast_ne_top _)]
            _ = _ := by ring

/-- `χ Ξ_R`. -/
def qE (L : ℕ) (β γ : ℝ≥0) (R : ℕ) (i : Fin 6) (b : ℝ) : ℝ≥0∞ :=
  ∑' A, rootedMass L β A * (xS i (-b) A * yN L β γ R i b A)

theorem rootProb_empty (L : ℕ) (β : ℝ≥0) : rootProb L β ∅ = 0 := by
  rw [rootProb, rootProb_eq]
  simp

/-- `U_R ≤ χ Ξ_R`. -/
theorem uE_le_qE (hL : 1 ≤ L) (hs : Subcritical L β) (hle : β ≤ γ) :
    uE L γ R i b ∅ 0 ≤ qE L β γ R i b := by
  refine (uE_exposed R i b hL hs hle ∅ 0).trans (le_of_eq ?_)
  rw [qE]
  unfold yN
  rw [← root_free L β i b (yE L β γ R i b) (yE_shift L β γ R i b)]
  exact tsum_congr fun C => by rw [exit_prob, rootProb, rootProb_eq]

theorem qE_le (hs : Subcritical L β) : qE L β γ R i b ≤
    (1 + kE L β γ * jE L i b * uE L γ R i b ∅ 0) * tE L β i b := by
  rw [← mass_XX hs, qE, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  calc _ ≤ rootedMass L β A * (xS i (-b) A *
        ((1 + kE L β γ * jE L i b * uE L γ R i b ∅ 0) * xS i b A)) := by
        gcongr
        exact yN_le R i b A
    _ = _ := by ring

/-- `Ξ_R ≤ m + p Ê[D_- h_R]` after exchanging the two earlier clusters. -/
theorem qE_exchange (hL : 1 ≤ L) (hs : Subcritical L β) (hle : β ≤ γ) :
    qE L β γ R i b ≤ tE L β i b + kE L β γ *
      ∑' C, rootProb L β C * (yN L β γ R i b C * row L β i (-b) C) := by
  have hx := exchange hL β i b (xS i (-b)) (yN L β γ R i b) (xS_shift i (-b)) (yN_shift R i b)
  unfold row
  rw [← hx, ← mass_XX hs, qE, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [rootedMass, rootProb_empty]
  have hc : (A.card : ℝ≥0∞) ≠ 0 := by simpa using hA.ne_empty
  have hy : (A.card : ℝ≥0∞) * yN L β γ R i b A ≤ A.card * xS i b A +
      kE L β γ * ∑' C, edge L β A C * yN L β γ R i b C := by
    rw [card_mul_xS, yN, ENNReal.mul_div_cancel hc (ENNReal.natCast_ne_top _)]
    exact yE_row R i b hL hs hle A
  calc _ = rootProb L β A * xS i (-b) A * (A.card * yN L β γ R i b A) := by rw [rootedMass]; ring
    _ ≤ rootProb L β A * xS i (-b) A * (A.card * xS i b A +
          kE L β γ * ∑' C, edge L β A C * yN L β γ R i b C) := by gcongr
    _ = _ := by rw [rootedMass]; ring

/-- The self-consistent inequality in `ℝ≥0∞`. `c = Gχ`, `e` is any majorant of the row error.
Source: `tp:exit`, step 3. -/
theorem self_bound (hL : 1 ≤ L) (hs : Subcritical L β) (hle : β ≤ γ) (c g : ℝ≥0∞)
    (e : Finset Pt → ℝ≥0∞)
    (he : ∀ C, row L β i (-b) C ≤ c * (C.card * (g * xS i (-b) C + e C))) :
    qE L β γ R i b ≤ tE L β i b + kE L β γ * c * (g * qE L β γ R i b +
      (1 + kE L β γ * jE L i b * uE L γ R i b ∅ 0) *
        ∑' C, rootedMass L β C * (xS i b C * e C)) := by
  refine (qE_exchange R i b hL hs hle).trans ?_
  rw [mul_assoc (kE L β γ) c]
  gcongr
  rw [qE]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  calc _ ≤ rootProb L β C * (yN L β γ R i b C *
        (c * (C.card * (g * xS i (-b) C + e C)))) := by
        gcongr
        exact he C
    _ = c * (g * (rootedMass L β C * (xS i (-b) C * yN L β γ R i b C)) +
          rootedMass L β C * (yN L β γ R i b C * e C)) := by rw [rootedMass]; ring
    _ ≤ c * (g * (rootedMass L β C * (xS i (-b) C * yN L β γ R i b C)) +
          rootedMass L β C * ((1 + kE L β γ * jE L i b * uE L γ R i b ∅ 0) *
            xS i b C * e C)) := by
        gcongr
        exact yN_le R i b C
    _ = _ := by ring

end Z6.TwoPoint.Exit
end
