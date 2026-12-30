module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux4
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux5

/-! # Rerooting from the collapsed cluster to the two-contact measure -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary538

theorem shiftConfig_eq (a : Fin 6 → ℤ) (ω : Bond → Bool) (e : Bond) :
    shiftConfig a ω e = ω ⟨e.val.map (-a + ·), fun h =>
      e.property ((Sym2.isDiag_map (Equiv.addLeft (-a)).injective).mp h)⟩ := by
  have hb : bondTranslate a ⟨e.val.map (-a + ·), fun h =>
      e.property ((Sym2.isDiag_map (Equiv.addLeft (-a)).injective).mp h)⟩ = e := by
    refine Subtype.ext ?_
    change (e.val.map (-a + ·)).map (· + a) = e.val
    rw [Sym2.map_map]
    have : ((· + a) ∘ (-a + ·) : (Fin 6 → ℤ) → (Fin 6 → ℤ)) = id := by
      funext x
      simp
    rw [this]
    exact congrFun Sym2.map_id _
  have h := shiftConfig_apply_bondTranslate a ω ⟨e.val.map (-a + ·), fun h =>
      e.property ((Sym2.isDiag_map (Equiv.addLeft (-a)).injective).mp h)⟩
  rw [hb] at h
  exact h

theorem measurable_internal (F : Set (Fin 6 → ℤ)) :
    Measurable (fun ω : Bond → Bool => fun e : Bond =>
      if ∀ x ∈ e.val, x ∈ F then ω e else false) := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  by_cases h : ∀ x ∈ e.val, x ∈ F
  · simp only [eq_true h, ite_true]
    exact measurable_pi_apply e
  · simp only [eq_false h, ite_false]
    exact measurable_const

theorem internal_openAt (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    (fun e : Bond => if ∀ x ∈ e.val, x ∈ (F : Set (Fin 6 → ℤ)) then openAt F ω e else false) =
      (fun e : Bond => if ∀ x ∈ e.val, x ∈ (F : Set (Fin 6 → ℤ)) then ω e else false) := by
  classical
  funext e
  by_cases h : ∀ x ∈ e.val, x ∈ (F : Set (Fin 6 → ℤ))
  · have h1 : ∀ s : Sym2 (Fin 6 → ℤ), ∃ a, a ∈ s := fun s =>
      Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) s
    obtain ⟨a, ha⟩ := h1 e.val
    have hm : meets F e := ⟨a, by simpa using h a ha, ha⟩
    simp only [eq_true h, openAt, eq_true hm, ite_true]
  · simp only [eq_false h, ite_false]

theorem internal_shift (z : Fin 6 → ℤ) (ω : Bond → Bool) (F : Finset (Fin 6 → ℤ)) :
    (fun e : Bond => if ∀ x ∈ e.val,
        x ∈ ((F.map (Equiv.addLeft z).toEmbedding : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))
        then shiftConfig z ω e else false) =
      (fun e : Bond => (fun e' : Bond =>
        if ∀ x ∈ e'.val, x ∈ (F : Set (Fin 6 → ℤ)) then ω e' else false)
        ⟨e.val.map (-z + ·), fun h =>
          e.property ((Sym2.isDiag_map (Equiv.addLeft (-z)).injective).mp h)⟩) := by
  classical
  funext e
  rw [shiftConfig_eq]
  have hiff : (∀ x ∈ e.val,
      x ∈ ((F.map (Equiv.addLeft z).toEmbedding : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))) ↔
        ∀ x ∈ e.val.map (-z + ·), x ∈ (F : Set (Fin 6 → ℤ)) := by
    constructor
    · intro h x hx
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
      have := h a ha
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, Set.mem_image,
        Finset.mem_coe] at this
      obtain ⟨b, hb, rfl⟩ := this
      simpa using hb
    · intro h x hx
      have := h (-z + x) (Sym2.mem_map.2 ⟨x, hx, rfl⟩)
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, Set.mem_image,
        Finset.mem_coe]
      exact ⟨-z + x, this, by simp⟩
  simp only [hiff]

end Auxiliary538

theorem two_contact_rerooting_with_inverse_collapsed_volume_of_inputs
    (h_resolved_two_contact_mass_and_marginal :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let contacts := fun
                    (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) →
                        ℝ≥0∞) =>
                  rootBracket L β (fun ω A =>
                    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                      ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                          f ω A C v w (fun j => x j) (fun j => y j)) /
                    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
            let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
            let mass := contacts (fun _ _ _ _ _ _ _ => 1)
            mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
              mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧
              ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
                contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
                  mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (h_cluster_conditioning_indep :
      ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (E : Set (Bond → Bool))
        (_ : MeasurableSet E),
        percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
          percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
            percolationMeasure L β (closeAt A ⁻¹' E))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let G := flowG L β
    let χ := chiReal L β
    let shift (x : Site) (e : Bond) : Bond :=
      ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
    let internal (F : Set Site) (ω : Bond → Bool) :=
      fun e : Bond => if ∀ x ∈ e.val, x ∈ F then ω e else false
    let h (F : Finset Site) (b c : Site) :=
      ∫⁻ ω, ∑' A : clustersOff F ω, (A.val.encard : ℝ≥0∞) ^ 2 *
        (∑' x : A.val, ENNReal.ofReal (interaction L (b - x.val))) *
        (∑' y : A.val, ENNReal.ofReal (interaction L (c - y.val))) ∂percolationMeasure L β
    let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
        (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
          ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A F v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (G ^ 2 * χ ^ 3)
    ∀ Φ : (Bond → Bool) → Finset Site → Site → Site → ℝ≥0∞,
      (∀ F b c, Measurable fun ω => Φ ω F b c) →
      (∀ (ω : Bond → Bool) (F : Finset Site) (b c x : Site),
        Φ (ω ∘ shift (-x)) (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) = Φ ω F b c) →
      rootBracket L β (fun ω => finLift fun F =>
        ∑ b ∈ F, ∑ c ∈ F, h F b c * Φ (internal F ω) F b c) =
      ENNReal.ofReal (G ^ 2 * χ ^ 3) *
        two (fun ω A F _ _ _ y => ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F) *
          finLift (fun S => Φ (internal F ω) S (y 0) (y 1)) F) := by
  have _ := h_resolved_two_contact_mass_and_marginal
  have _ := h_cluster_conditioning_indep
  intro Site G χ shift internal h two Φ hΦm hΦinv
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  have hZ0 : ENNReal.ofReal (G ^ 2 * χ ^ 3) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hcore := Auxiliary538.core hβ hζ Φ internal
    (fun F b c => (hΦm F b c).comp (Auxiliary538.measurable_internal F))
    (fun F b c ω => by
      have h3 : internal (F : Set (Fin 6 → ℤ)) (Auxiliary538.openAt F ω) = internal F ω :=
        Auxiliary538.internal_openAt F ω
      rw [h3])
    (fun z ω F b c => by
      have h1 := hΦinv (internal F ω) F b c z
      have h2 : internal (F.map (Equiv.addLeft z).toEmbedding : Finset (Fin 6 → ℤ))
          (shiftConfig z ω) = (internal F ω) ∘ shift (-z) := Auxiliary538.internal_shift z ω F
      rw [h2]
      exact h1)
  refine hcore.trans ?_
  refine Eq.symm ?_
  rw [mul_comm]
  exact ENNReal.div_mul_cancel hZ0 ENNReal.ofReal_ne_top

end Z6

end
