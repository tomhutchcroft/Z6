module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundAux
import Z6.Proofs.EvenOverlapBoundaryFormula
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TripleContactPairMoments

/-!
# Odd-first path boundary on a history window: the pointwise argument

The piece estimate, the step for one initial mark list, the combination `core` and the assembly
`assemble`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2721
open Auxiliary1027
noncomputable section

variable {n s u : ℕ} {b : Bool} {Γ : ℝ}

abbrev path := ContactGraph.path
abbrev first (n : ℕ) : Fin (n + 1) := ⟨0, Nat.succ_pos _⟩
abbrev inc (hu : u + s ≤ n) (i : Fin (s + 1)) : Fin (n + 1) :=
  ⟨u + i, by omega⟩

theorem inc_inj (hu : u + s ≤ n) : Function.Injective (inc hu) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem inc_parity (hu : u + s ≤ n) (b : Bool) (i : Fin (s + 1)) :
    (path s ((u % 2 == 1) != b)).odd i = (path n b).odd (inc hu i) := by
  change ((i.val % 2 == 1) != ((u % 2 == 1) != b)) = (((u + i.val) % 2 == 1) != b)
  have h : (u + i.val) % 2 = (u % 2 + i.val % 2) % 2 := Nat.add_mod _ _ _
  rw [h]
  have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hi2 : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hu2 with e | e <;> rcases hi2 with f | f <;> cases b <;> rw [e, f] <;> decide

theorem incidence (s : ℕ) (hs : 2 ≤ s) (b : Bool) (e : Fin (s + 1))
    (he : e = first s ∨ e = Fin.last s) :
    ∃ H, ∃ j, (path s b).ends j = (e, H) ∨ (path s b).ends j = (H, e) := by
  rcases he with rfl | rfl
  · let j : Fin s := ⟨0, by omega⟩
    exact ⟨j.succ, j, Or.inl rfl⟩
  · let j : Fin s := ⟨s - 1, by omega⟩
    have h : j.succ = Fin.last s := Fin.ext (by change s - 1 + 1 = s; omega)
    exact ⟨j.castSucc, j, Or.inr (Prod.ext rfl h)⟩

theorem span (o e d : Fin (n + 1)) (hed : e ≠ d)
    (ho : (path n b).odd o = true) (he : (path n b).odd e = false)
    (hd : (path n b).odd d = false)
    (ht : (e ≤ o ∧ e ≤ d) ∨ (o ≤ e ∧ d ≤ e)) :
    ∃ (s u : ℕ) (hu : u + s ≤ n) (O E D : Fin (s + 1)),
      2 ≤ s ∧ o = inc hu O ∧ e = inc hu E ∧ d = inc hu D ∧
        (E = first s ∨ E = Fin.last s) := by
  have hoe : o ≠ e := by intro h; rw [h, he] at ho; contradiction
  have hod : o ≠ d := by intro h; rw [h, hd] at ho; contradiction
  rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨n - e.val, e.val, by omega, ⟨o.val - e.val, by omega⟩, first _,
      ⟨d.val - e.val, by omega⟩, by omega, ?_, ?_, ?_, Or.inl rfl⟩ <;>
      apply Fin.ext <;> unfold inc <;> simp only <;> omega
  · refine ⟨e.val, 0, by omega, ⟨o.val, by omega⟩, Fin.last _,
      ⟨d.val, by omega⟩, by omega, ?_, ?_, ?_, Or.inr rfl⟩ <;>
      apply Fin.ext <;> unfold inc <;> simp

theorem supported (hu : u + s ≤ n) (O D : Fin (s + 1)) (i : Fin (n + 1))
    (h : i ∉ Set.range (inc hu)) : markVector [inc hu O, inc hu D] i = 0 := by
  apply List.count_eq_zero.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl)
  · exact h ⟨O, rfl⟩
  · exact h ⟨D, rfl⟩

theorem transported (hu : u + s ≤ n) (O D j : Fin (s + 1)) :
    markVector [inc hu O, inc hu D] (inc hu j) = markVector [O, D] j := by
  simp [markVector, List.count_cons, (inc_inj hu).eq_iff]

theorem different (n : ℕ) (b : Bool) (j : Fin n) :
    (path n b).odd j.castSucc ≠ (path n b).odd j.succ := by
  change ((j.val % 2 == 1) != b) ≠ (((j.val + 1) % 2 == 1) != b)
  have h : j.val % 2 = 0 ∧ (j.val + 1) % 2 = 1 ∨
      j.val % 2 = 1 ∧ (j.val + 1) % 2 = 0 := by omega
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> cases b <;> rw [h, h'] <;> decide

theorem degree (i : Fin (n + 1)) :
    (Finset.univ.filter fun j : Fin n => j.castSucc = i ∨ j.succ = i).card ≤ 2 := by
  let s : Finset ℕ := {i.val, i.val - 1}
  have h : (Finset.univ.filter fun j : Fin n => j.castSucc = i ∨ j.succ = i).image
      Fin.val ⊆ s := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rcases (Finset.mem_filter.mp hj).2 with rfl | rfl <;> simp [s]
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _ |>.trans (by simp))

theorem smaller (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1))) (hs : s ≤ n) :
    Γ ≤ 1 / (1000 * ((s : ℝ) + 1)) := by
  refine hΓmax.trans (one_div_le_one_div_of_le (by positivity) ?_)
  gcongr

theorem absorb {l G C e : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hG : 0 < G) (hG1 : G ≤ 1)
    (hC : 0 < C) (he : e ≤ 1) : C * l ^ (1 : ℝ) ≤ C * l ^ e / Real.sqrt G :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl1 he) hC.le).trans
    (le_div_self (by positivity) (Real.sqrt_pos.2 hG) (Real.sqrt_le_one.mpr hG1))

abbrev cost (n : ℕ) (Γ : ℝ) : ℝ := 1 - 30 * ((n : ℝ) + 1) * Γ
abbrev goalPower (n : ℕ) (Γ : ℝ) : ℝ := 1 - (30 * (n : ℝ) + 35) * Γ

theorem combine {l G P H B X Y Z W : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hG : 0 < G) (hG1 : G ≤ 1)
    (hΓ : 0 < Γ) (hs : s ≤ n) (hp : 0 < P) (hh : 0 < H) (hb : 0 < B)
    (hpr : X ≤ l ^ (-5 * Γ * ((n : ℝ) - s)) * Y + P * l ^ (1 : ℝ))
    (hy : Y = Z + W)
    (hhg : Z ≤ H * l ^ (cost s Γ) / Real.sqrt G)
    (hlw : W ≤ B * l ^ (1 - (30 * (s : ℝ) + 1) * Γ) / Real.sqrt G) :
    X ≤ (H + B + P) * l ^ (cost n Γ) / Real.sqrt G := by
  have hlow : W ≤ B * l ^ (cost s Γ) / Real.sqrt G := by
    refine hlw.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 ?_) hb.le) (Real.sqrt_nonneg _))
    unfold cost
    linarith
  have hY : Y ≤ (H + B) * l ^ (cost s Γ) / Real.sqrt G := by
    rw [hy, add_mul, add_div]
    exact add_le_add hhg hlow
  have hc : cost n Γ ≤ 1 := sub_le_self _ (by positivity)
  refine hpr.trans ?_
  rw [add_mul (H + B) P, add_div]
  refine add_le_add ((mul_le_mul_of_nonneg_left hY (by positivity)).trans ?_)
    (absorb hl hl1 hG hG1 hp hc)
  rw [← mul_div_assoc, mul_left_comm, ← Real.rpow_add hl]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hl hl1 ?_) (by positivity)) (Real.sqrt_nonneg _)
  have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
  unfold cost
  linarith only [mul_nonneg (sub_nonneg.mpr hs') hΓ.le]

theorem finish {ι : Type} [Fintype ι] {l G B C X Y : ℝ} (f : ι → ℝ)
    (hl : 0 < l) (hl1 : l ≤ 1) (hG : 0 < G) (hG1 : G ≤ 1)
    (hΓ : 0 < Γ) (hB : 0 < B)
    (hm : X ≤ Y + l ^ (-5 * Γ) * ∑ i, f i)
    (hy : Y ≤ B * l ^ (1 : ℝ))
    (hf : ∀ i, f i ≤ C * l ^ (cost n Γ) / Real.sqrt G) :
    X ≤ (B + Fintype.card ι * C) * l ^ (goalPower n Γ) / Real.sqrt G := by
  have he : goalPower n Γ ≤ 1 := sub_le_self _ (by positivity)
  rw [add_mul B, add_div]
  refine hm.trans (add_le_add (hy.trans (absorb hl hl1 hG hG1 hB he)) ?_)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i))
    (by positivity : 0 ≤ l ^ (-5 * Γ))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show goalPower n Γ = -5 * Γ + cost n Γ by unfold goalPower cost; ring, Real.rpow_add hl]
  exact le_of_eq (by ring)

abbrev initial (n : ℕ) (j : Option (Fin (n+1))) :=
  j.elim [first n, Fin.last n] (fun i => [first n, Fin.last n, i])

theorem mark_degree (n : ℕ) (j : Option (Fin (n+1))) :
    2 ≤ ∑ i, markVector (initial n j) i ∧
      (∑ i, markVector (initial n j) i) ≤ 4 ∧ (initial n j).length ≤ 3 := by
  rw [sum_markVector]
  cases j <;> simp [initial]

theorem loop_castSucc (n : ℕ) : ∀ j : Fin n, j.castSucc ≠ j.succ := by
  intro k h
  have he : k.val = k.val + 1 := congrArg Fin.val h
  omega

theorem conn_path (n : ℕ) : ∀ i jp : Fin (n + 1), Relation.ReflTransGen
    (fun x y => ∃ k : Fin n, (k.castSucc = x ∧ k.succ = y) ∨ (k.castSucc = y ∧ k.succ = x)) i jp :=
  Auxiliary164.conn_of_hg (ContactGraph.path n false) (.inr ⟨n, false, rfl⟩)

/-- The cutoff exponent of the history conclusions. -/
abbrev cutOf (L : ℕ) (β : ℝ≥0) (j Γ : ℝ) : ℝ := Γ * Real.log j / Real.log (flowLambda L β)

theorem lam_pow_mul {l j Γ : ℝ} (c : ℝ) (hl : 0 < l) (hl1 : l < 1) (hj : 0 < j) :
    l ^ (c * (Γ * Real.log j / Real.log l)) = j ^ (c * Γ) := by
  have h0 : Real.log l ≠ 0 := (Real.log_neg hl hl1).ne
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hj]
  congr 1
  field_simp

theorem lam_pow_neg {l j Γ : ℝ} (hl : 0 < l) (hl1 : l < 1) (hj : 0 < j) :
    l ^ (-(Γ * Real.log j / Real.log l)) = j ^ (-Γ) := by
  simpa using lam_pow_mul (Γ := Γ) (-1) hl hl1 hj

theorem cut_pos {l j Γ : ℝ} (hΓ : 0 < Γ) (hl : 0 < l) (hl1 : l < 1) (hj : 0 < j) (hj1 : j < 1) :
    0 < Γ * Real.log j / Real.log l :=
  div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hΓ (Real.log_neg hj hj1)) (Real.log_neg hl hl1)

/-- The sum of all piece constants, a uniform constant for the pieces. -/
abbrev Cmax (n : ℕ) (Ca Cb : Fin (n + 1) → ℝ) (Cs : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
  ∑ s, ∑ u, (Ca s + Cb s + Cs s u)

theorem le_Cmax {n : ℕ} {Ca Cb : Fin (n + 1) → ℝ} {Cs : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hCs : ∀ s u, 0 < Cs s u) (hCa : ∀ s, 0 < Ca s) (hCb : ∀ s, 0 < Cb s) (s u : Fin (n + 1)) :
    Ca s + Cb s + Cs s u ≤ Cmax n Ca Cb Cs := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ u, (Ca s + Cb s + Cs s u))
    (fun s _ => Finset.sum_nonneg fun u _ => by have := hCs s u; have := hCa s; have := hCb s; positivity)
    (Finset.mem_univ s))
  exact Finset.single_le_sum (f := fun u => Ca s + Cb s + Cs s u)
    (fun u _ => by have := hCs s u; have := hCa s; have := hCb s; positivity) (Finset.mem_univ u)

theorem Cmax_pos {n : ℕ} {Ca Cb : Fin (n + 1) → ℝ} {Cs : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hCs : ∀ s u, 0 < Cs s u) (hCa : ∀ s, 0 < Ca s) (hCb : ∀ s, 0 < Cb s) :
    0 < Cmax n Ca Cb Cs := by
  have h := le_Cmax hCs hCa hCb 0 0
  have := hCs 0 0; have := hCa 0; have := hCb 0
  linarith

/-- One piece: the move of the root and the three estimates of the subpath. -/
theorem piece {n : ℕ} {Γ : ℝ} (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1)))
    {L : ℕ} {j : ℝ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hG : 0 < flowG L β) (hG1 : flowG L β ≤ 1)
    (hj : 0 < j) (hj1 : j < 1)
    (Cs : Fin (n + 1) → Fin (n + 1) → ℝ) (Ca Cb : Fin (n + 1) → ℝ)
    (hCs : ∀ s u, 0 < Cs s u) (hCa : ∀ s, 0 < Ca s) (hCb : ∀ s, 0 < Cb s)
    (hsub : ∀ s u : Fin (n + 1), ∀ hc : 1 ≤ s.val ∧ u.val + s.val ≤ n,
      SubQ n s.val u.val hc.2 Γ 1 (Cs s u) L j β)
    (hlarge : ∀ s : Fin (n + 1), 2 ≤ s.val ∧ s.val ≤ n → LargeQ s.val Γ (Ca s) L j β)
    (hsmall : ∀ s : Fin (n + 1), 2 ≤ s.val ∧ s.val ≤ n → SmallQ s.val Γ (Cb s) L j β)
    (b : Bool) (o e d : Fin (n + 1)) (ho : (path n b).odd o = true) (he : (path n b).odd e = false)
    (hd : (path n b).odd d = false) (hed : e ≠ d) (ht : (e ≤ o ∧ e ≤ d) ∨ (o ≤ e ∧ d ≤ e)) :
    J L β (cutOf L β j Γ) (path n b) (first n) (markVector [o, d]) (F L β (path n b) o e d) ≤
      Cmax n Ca Cb Cs * j ^ (cost n Γ) / Real.sqrt (flowG L β) := by
  obtain ⟨s, u, hu, O, E, D, hs, rfl, rfl, rfl, hE⟩ := span o e d hed ho he hd ht
  have hsn : s ≤ n := by omega
  have hsm := smaller hΓmax hsn
  let c := (u % 2 == 1) != b
  let q := path s c
  have ho' : q.odd O = true := (inc_parity hu b O).trans ho
  have he' : q.odd E = false := (inc_parity hu b E).trans he
  have hd' : q.odd D = false := (inc_parity hu b D).trans hd
  have hne : E ≠ D := fun h => hed (congrArg (inc hu) h)
  obtain ⟨H, hH⟩ := incidence s hs c E hE
  let sF : Fin (n + 1) := ⟨s, by omega⟩
  let uF : Fin (n + 1) := ⟨u, by omega⟩
  have hhi := hlarge sF ⟨hs, hsn⟩ c O E D ho' he' hd' hne H hE hH
  have hlo := hsmall sF ⟨hs, hsn⟩ c O E D ho' he' hd' hne H hE hH
  have hpr := hsub sF uF ⟨by show 1 ≤ s; omega, hu⟩ b (first s)
    (markVector [inc hu O, inc hu D]) (markVector [O, D])
    (by rw [sum_markVector]; exact Nat.le_refl 2) (by rw [sum_markVector]; exact (by norm_num : 2 ≤ 4))
    (supported hu O D) (transported hu O D) (fun _ S _ _ => F L β q O E D S)
    (fun _ _ _ _ => damp_le β _) (fun _ _ _ => measurable_const)
    (fun _ S S' _ _ => F_mono L β q O E D ho' he' hd' S S')
    (Or.inr (by
      intro z η S ℓ v
      change F L β q O E D S = F L β q O E D (fun i => (S i).image (· + z))
      unfold F
      simp only [Finset.coe_image, ← Set.image_inter (add_left_injective z), Auxiliary45.mergeRate_shift]))
  have hsplit := split_rate hβ (cutOf L β j Γ) (g := q) ⟨s, c, rfl⟩ (first s) (markVector [O, D])
    (F L β q O E D) (fun _ => damp_le β _)
    (fun S => (mergeRate L (S H) (S E)).toReal)
    (flowG L β ^ (3 / 2 : ℝ) * chiReal L β)
  have hcomb := combine hj hj1.le hG hG1 hΓ hsn (hCs sF uF) (hCa sF) (hCb sF) hpr hsplit
    (hhi.1.trans hhi.2) hlo.1
  refine ((le_of_eq (reroot hβ hl (cutOf L β j Γ) (g := path n b) rfl (first n)
    (inc hu (first s)) _ _ _)).trans hcomb).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_Cmax hCs hCa hCb sF uF)
    (Real.rpow_nonneg hj.le _)) (Real.sqrt_nonneg _)

/-- The estimate for one initial mark list. -/
theorem each {n : ℕ} {Γ : ℝ} (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1)))
    {L : ℕ} {j : ℝ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β < 1) (hG : 0 < flowG L β)
    (hG1 : flowG L β ≤ 1) (hj : 0 < j) (hj1 : j < 1)
    (Cs : Fin (n + 1) → Fin (n + 1) → ℝ) (Ca Cb : Fin (n + 1) → ℝ) (Cc : Option (Fin (n + 1)) → ℝ)
    (hCs : ∀ s u, 0 < Cs s u) (hCa : ∀ s, 0 < Ca s) (hCb : ∀ s, 0 < Cb s) (hCc : ∀ jp, 0 < Cc jp)
    (hsub : ∀ s u : Fin (n + 1), ∀ hc : 1 ≤ s.val ∧ u.val + s.val ≤ n,
      SubQ n s.val u.val hc.2 Γ 1 (Cs s u) L j β)
    (hlarge : ∀ s : Fin (n + 1), 2 ≤ s.val ∧ s.val ≤ n → LargeQ s.val Γ (Ca s) L j β)
    (hsmall : ∀ s : Fin (n + 1), 2 ≤ s.val ∧ s.val ≤ n → SmallQ s.val Γ (Cb s) L j β)
    (hclu : ∀ jp : Option (Fin (n + 1)), CluQ (n + 1) n Fin.castSucc Fin.succ (first n)
      (markVector (initial n jp)) Γ 1 (Cc jp) L j β)
    (b : Bool) (jp : Option (Fin (n + 1))) :
    boundaryError L β (path n b) (first n) (markVector (initial n jp)) (cutOf L β j Γ) ≤
      (Cc jp + (Fintype.card (Triple (path n b)) : ℝ) * Cmax n Ca Cb Cs) *
        j ^ (goalPower n Γ) / Real.sqrt (flowG L β) := by
  let g := path n b
  have hcut : 0 < cutOf L β j Γ := cut_pos hΓ hl hl1 hj hj1
  have hf : ∀ t : Triple g, J L β (cutOf L β j Γ) g (first n) (placed t) (single L β t) ≤
      Cmax n Ca Cb Cs * j ^ (cost n Γ) / Real.sqrt (flowG L β) := by
    intro t
    obtain ⟨ho, he, hd, hne, ht⟩ := triple_spec t
    exact piece hΓ hΓmax hβ hl hG hG1 hj hj1 Cs Ca Cb hCs hCa hCb hsub hlarge hsmall b _ _ _
      ho he hd hne ht
  let bad : Shapes g → Prop := fun S =>
    (∃ i, j ^ (-Γ) < normalizedVolume L β (S i)) ∨
    (∃ i, j ^ (-3 * Γ) < max (attachRate L β 1 (S i)) (attachRate L β 2 (S i))) ∨
    ∃ k : Fin n, ENNReal.ofReal (flowG L β * chiReal L β * j ^ (-Γ)) <
      mergeRate L (S k.castSucc) (S k.succ)
  have hm := Auxiliary1027.move hβ hG hl hl1.le hcut (g := g) ⟨n, b, rfl⟩ (first n) (initial n jp)
    (mark_degree n jp).2.2 bad
    (fun S h i => by
      have h' := le_of_not_gt fun hi => h (.inl ⟨i, hi⟩)
      rw [lam_pow_neg hl hl1 hj]
      exact h')
    (fun S => (even_overlap_boundary_formula L g S).2.2.2)
  rw [lam_pow_mul (-5) hl hl1 hj] at hm
  have htail := ((hclu jp).2.2.1 g.odd (different n b) degree).2
  have htail' : J L β (cutOf L β j Γ) g (first n) (markVector (initial n jp))
      (fun A => @ite ℝ≥0∞ (bad A) (Classical.propDecidable (bad A)) 1 0) ≤
        Cc jp * j ^ (1 : ℝ) := by
    convert htail using 1
    unfold J
    congr 2
    funext x A y z
    beta_reduce
    congr 1
  exact finish (fun t : Triple g => J L β (cutOf L β j Γ) g (first n) (placed t) (single L β t))
    hj hj1.le hG hG1 hΓ (hCc jp) hm htail' hf

/-- The index type of the finitely many window families used by the argument. -/
abbrev IdxT (n : ℕ) :=
  (Fin (n + 1) × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Fin (n + 1) ⊕ Option (Fin (n + 1))

/-- The family attached to an index: subpath pruning, large and small neighbour rate
estimates, and the graph truncation for an initial mark list. -/
def QFam (n : ℕ) (Γ : ℝ) : IdxT n → ℝ → ℕ → ℝ → ℝ≥0 → Prop
  | .inl p => fun C L j β => ∀ hc : 1 ≤ p.1.val ∧ p.2.val + p.1.val ≤ n,
      SubQ n p.1.val p.2.val hc.2 Γ 1 C L j β
  | .inr (.inl s) => fun C L j β => 2 ≤ s.val ∧ s.val ≤ n → LargeQ s.val Γ C L j β
  | .inr (.inr (.inl s)) => fun C L j β => 2 ≤ s.val ∧ s.val ≤ n → SmallQ s.val Γ C L j β
  | .inr (.inr (.inr jp)) =>
      CluQ (n + 1) n Fin.castSucc Fin.succ (first n) (markVector (initial n jp)) Γ 1

abbrev Cs' {n : ℕ} (Cf : IdxT n → ℝ) : Fin (n + 1) → Fin (n + 1) → ℝ := fun s u => Cf (.inl (s, u))
abbrev Ca' {n : ℕ} (Cf : IdxT n → ℝ) : Fin (n + 1) → ℝ := fun s => Cf (.inr (.inl s))
abbrev Cb' {n : ℕ} (Cf : IdxT n → ℝ) : Fin (n + 1) → ℝ := fun s => Cf (.inr (.inr (.inl s)))
abbrev Cc' {n : ℕ} (Cf : IdxT n → ℝ) : Option (Fin (n + 1)) → ℝ :=
  fun jp => Cf (.inr (.inr (.inr jp)))

/-- The final constant. -/
abbrev Ctot {n : ℕ} (Cf : IdxT n → ℝ) : ℝ :=
  ∑ p : Bool × Option (Fin (n + 1)),
    (Cc' Cf p.2 + (Fintype.card (Triple (path n p.1)) : ℝ) * Cmax n (Ca' Cf) (Cb' Cf) (Cs' Cf))

theorem Ctot_pos {n : ℕ} {Cf : IdxT n → ℝ} (hCf : ∀ i, 0 < Cf i) : 0 < Ctot Cf := by
  have hmax := Cmax_pos (Ca := Ca' Cf) (Cb := Cb' Cf) (Cs := Cs' Cf) (fun s u => hCf _)
    (fun s => hCf _) (fun s => hCf _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun p : Bool × Option (Fin (n + 1)) => Cc' Cf p.2 +
      (Fintype.card (Triple (path n p.1)) : ℝ) * Cmax n (Ca' Cf) (Cb' Cf) (Cs' Cf))
    (fun p _ => by have := hCf (.inr (.inr (.inr p.2))); positivity) (Finset.mem_univ (false, none)))
  have := hCf (.inr (.inr (.inr none)))
  have : 0 ≤ (Fintype.card (Triple (path n false)) : ℝ) * Cmax n (Ca' Cf) (Cb' Cf) (Cs' Cf) := by
    positivity
  exact add_pos_of_pos_of_nonneg (by assumption) this

/-- The pointwise estimate on the history window. -/
theorem core {n : ℕ} {Γ : ℝ} (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1)))
    {L : ℕ} {j : ℝ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β < 1) (hG : 0 < flowG L β)
    (hG1 : flowG L β ≤ 1) (hj : 0 < j) (hj1 : j < 1) {Cf : IdxT n → ℝ} (hCf : ∀ i, 0 < Cf i)
    (H : ∀ i, QFam n Γ i (Cf i) L j β) : TgtQ n Γ (Ctot Cf) L j β := by
  intro oddStart g root baseMarks marks jp
  have h := each hΓ hΓmax hβ hl hl1 hG hG1 hj hj1 (Cs' Cf) (Ca' Cf) (Cb' Cf) (Cc' Cf)
    (fun s u => hCf _) (fun s => hCf _) (fun s => hCf _) (fun s => hCf _)
    (fun s u => H (.inl (s, u))) (fun s => H (.inr (.inl s)))
    (fun s => H (.inr (.inr (.inl s)))) (fun jp => H (.inr (.inr (.inr jp)))) oddStart jp
  have hmax := Cmax_pos (Ca := Ca' Cf) (Cb := Cb' Cf) (Cs := Cs' Cf) (fun s u => hCf _)
    (fun s => hCf _) (fun s => hCf _)
  have hle := Finset.single_le_sum
    (f := fun p : Bool × Option (Fin (n + 1)) => Cc' Cf p.2 +
      (Fintype.card (Triple (path n p.1)) : ℝ) * Cmax n (Ca' Cf) (Cb' Cf) (Cs' Cf))
    (fun p _ => by have := hCf (.inr (.inr (.inr p.2))); positivity) (Finset.mem_univ (oddStart, jp))
  have h2 := h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hj.le _)) (Real.sqrt_nonneg _))
  cases jp <;> exact h2

/-- Assembly: from the five families to the family of the target. -/
theorem assemble {K₀ c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {Cmom : ℕ → ℝ}
    {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ} (n : ℕ) {Γ : ℝ} (hΓ : 0 < Γ)
    (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1)))
    (hclu : ∀ jp : Option (Fin (n + 1)), 2 ≤ ∑ i, markVector (initial n jp) i →
      (∑ i, markVector (initial n jp) i) ≤ 4 →
      Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv
        (CluQ (n + 1) n Fin.castSucc Fin.succ (first n) (markVector (initial n jp)) Γ 1))
    (hsub : ∀ s u : ℕ, 1 ≤ s → ∀ (hu : u + s ≤ n),
      Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (SubQ n s u hu Γ 1))
    (hlarge : ∀ s : ℕ, 2 ≤ s → s ≤ n → Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (LargeQ s Γ))
    (hsmall : ∀ s : ℕ, 2 ≤ s → s ≤ n → Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (SmallQ s Γ)) :
    Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (TgtQ n Γ) := by
  apply fam'_to_fam
  intro M
  have hQ : ∀ i : IdxT n, Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (QFam n Γ i) := by
    rintro (⟨s, u⟩ | s | s | jp)
    · exact fam'_forall (Q := fun hc => SubQ n s.val u.val hc.2 Γ 1)
        fun hc => fam_to_fam' (hsub s.val u.val hc.1 hc.2)
    · exact fam'_forall (Q := fun _ => LargeQ s.val Γ)
        fun hc => fam_to_fam' (hlarge s.val hc.1 hc.2)
    · exact fam'_forall (Q := fun _ => SmallQ s.val Γ)
        fun hc => fam_to_fam' (hsmall s.val hc.1 hc.2)
    · exact fam_to_fam' (hclu jp (mark_degree n jp).1 (mark_degree n jp).2.1)
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ := fam_uniform (QFam n Γ) hQ M
  refine ⟨J, hJ, K₁, hK₁, Ctot Cf, Ctot_pos hCf, min j₀ (1 / (C₀ + 1)),
    ⟨lt_min hj₀ (by positivity), (min_le_left _ _).trans_lt hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx
  have hjj' : j < j₀ := lt_of_lt_of_le hjj (min_le_left _ _)
  have hjC : j < 1 / (C₀ + 1) := lt_of_lt_of_le hjj (min_le_right _ _)
  have hall := H L a b j β hL hjj' ctx
  obtain ⟨hab, hj, h1b, blk, small, hβa, hS, hwin⟩ := ctx
  obtain ⟨hcj, hlj, -⟩ := blk β hS
  have hl : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hc₀ hj) hcj
  have hl1 : flowLambda L β < 1 := by
    refine lt_of_le_of_lt hlj ((mul_lt_mul_of_pos_left hjC hC₀).trans_le ?_)
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  obtain ⟨hG, hG1⟩ := scales hL hS.1
  exact core hΓ hΓmax hS.1 hl hl1 hG hG1 hj (hjj'.trans hj₀1) hCf (hall)

end
end Auxiliary2721
end Z6
