module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryItems
public import Z6.Proofs.SeparatedTripleShortStretchErrorsAux
public import Z6.Proofs.SeparatedTripleShortStretchErrorsAux2
public import Z6.Proofs.SeparatedTripleShortStretchErrorsAux4
public import Z6.Proofs.SeparatedTripleShortStretchErrorsAux5

/-!
# Separated-triple short-stretch errors

ana:triple-contact
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate
open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary2366

end Auxiliary2366

set_option linter.unusedVariables false in
/-- The error is the sum of the two volume errors and six singleton errors in the normalized
generator. Conditional on the five inputs. -/
theorem separated_triple_short_stretch_errors_of_inputs
    (h_entry_marked_contact_pivotal_moment : ∀ (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        ∀ (j : ℕ), 1 ≤ j → ∀ i : Fin (j + 1),
          ν j (fun ω _ u w =>
              ENNReal.ofReal (((pivotalDist ω (u i) w : ℝ) / nχ) ^ r)) ≤
            ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
              (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ))
    (h_entry_marked_contact_short_stretch_moment : ∀ (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
          ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω u v |
                p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                  p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal R
        ∀ (j : ℕ), 1 ≤ j → ∀ (i : Fin (j + 1)) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          ν j (fun ω _ u w =>
              if E ω (u i) w m R then
                ENNReal.ofReal ((1 + (pivotalDist ω (u i) w : ℝ) / nχ) ^ r) else 0) ≤
            ENNReal.ofReal (C₁ * G⁻¹ * (1 + flowB L β) ^ r *
              (nχ / (m : ℝ)) ^ (1 / 2 : ℝ) *
              Real.exp (-((β : ℝ) * a * (m : ℝ) / (32 * Real.sqrt R)))) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
              (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ))
    (h_pair_contact_interpolation_bounds : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ (C₁ C₂ : ℕ → ℝ → ℝ) (C₃ : ℕ → ℕ → ℝ),
      ∀ (j r N : ℕ), 1 ≤ j → ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let d := flowLambda L β
          pair (fun A C => Y A C ^ j) ≤ ENNReal.ofReal (C₁ j ε * d ^ (1 - ε)) ∧
            pair (fun A C => Y A C * Z A ^ r) ≤ ENNReal.ofReal (C₂ r ε * d ^ (1 - ε)) ∧
            ∀ a : ℝ, 0 < a →
              pair (fun A C => if ENNReal.ofReal (d ^ (-a)) < max (Z A) (Z C) then
                Y A C ^ j else 0) ≤ ENNReal.ofReal (C₃ j N * d ^ (a * N)))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_pair_normalized_contact_moment_on_history : ∀ (j : ℕ) (hj : 1 ≤ j)
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀),
    ∃ K₁ > (0 : ℝ), ∃ C₁ : ℝ, ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b jₕ : ℝ), a ≤ b → 0 < jₕ → jₕ < j₀ →
      1 + b ≤ jₕ ^ (-K₀) →
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2) →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / jₕ) ≤ flowTime L β →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        pair (fun A C => Y A C ^ j) ≤
          ENNReal.ofReal (C₁ * flowB L β ^ j) *
            (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let mV (b : ℝ≥0) := ⌈n b / 100⌉₊
        let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
        let RV (b : ℝ≥0) := zetaReal L b * d ^ (2 * ι₀)
        let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
        let switch (b : ℝ≥0) := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
        let ν₂ (b : ℝ≥0) (F : (Bond → Bool) → (Fin 3 → Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :=
          rootBracket L b (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
              ∑' u : Fin 3 → (A : Set (Fin 6 → ℤ)), (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) (fun i => (u i).1) w
              ∂percolationMeasure L b) C) / ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
        let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
          ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω u v |
                p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                  p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal R
        ∀ b : ℝ≥0, b ≤ β → y ≤ chiReal L b →
          let m'' := ⌈(mS b : ℝ)/8⌉₊
          let vol := ν₂ b (fun σ u w => (pivotalDist σ (u 0) w : ℝ≥0∞) *
            ((if E σ (u 0) w (mV b) (RV b) then 1 else 0) + ENNReal.ofReal (Real.exp (-RV b / M₀))))
          let src := ∑ i ∈ ({0,2} : Finset (Fin 3)), ∑ j ∈ ({0,2} : Finset (Fin 3)),
            ν₂ b (fun σ u w => if E σ (u j) w m'' (RS b) then (pivotalDist σ (u i) w : ℝ≥0∞) else 0)
          (2 * vol + 6 * src) / ENNReal.ofReal (n b) ≤ ENNReal.ofReal (d ^ 2) ∧
          c * d ^ (-ι₀) ≤ (b : ℝ) * switch b * mV b / Real.sqrt (RV b) ∧
          c * d ^ (-ι₀) ≤ (b : ℝ) * switch b * mS b / Real.sqrt (RS b) ∧
          d ^ (-ι₀) ≤ RV b / M₀ ∧ (n b)⁻¹ ≤ d ^ 20 := by
  obtain ⟨Mb, hMb, cG, hcG, Kp, hKp, Kz, hKz, Ca, hCa, hpar⟩ :=
    Auxiliary2366.params h_pair_contact_interpolation_bounds h_stopped_normalized_volume_moments
      h_pair_normalized_contact_moment_on_history δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C1, L1, hp1⟩ := h_entry_marked_contact_pivotal_moment 1 le_rfl δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C2, L2, hp2⟩ :=
    h_entry_marked_contact_pivotal_moment 2 (by norm_num) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cs, L3, hs1⟩ :=
    h_entry_marked_contact_short_stretch_moment 1 le_rfl δ M c₀ K K' hδ hc₀ hc₀₁
  clear h_entry_marked_contact_pivotal_moment h_entry_marked_contact_short_stretch_moment
    h_pair_contact_interpolation_bounds h_stopped_normalized_volume_moments
    h_pair_normalized_contact_moment_on_history
  obtain ⟨d₁, hd₁, -, hsmall⟩ :=
    Auxiliary2366.small_errors C1 C2 Cs ((1 + Kp) * (1 + Kz)) Mb cG (by positivity) hMb hcG
  have hd₀ : 0 < min (min d₁ (1 / (Ca * 2 ^ 21))) (1 / 2) :=
    lt_min (lt_min hd₁ (by positivity)) (by norm_num)
  obtain ⟨L₀, hL₀⟩ := hpar _ hd₀
  have hMbpos : 0 < Mb := by linarith
  refine ⟨1 / (2 * 100 * Mb), by positivity, max L₀ (max L1 (max L2 L3)), ?_⟩
  intro L hL T hist β hβ ht0 htT
  obtain ⟨hL1, hdpos, hdd₀, hdhalf, hχβ, hζβ, hball⟩ :=
    hL₀ L (le_trans (le_max_left _ _) hL) T hist β hβ ht0 htT
  have hLp1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLp2 : L2 ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hL
  have hLp3 : L3 ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hL
  have hdd₁ : flowLambda L β ≤ d₁ := hdd₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdCa : flowLambda L β ≤ 1 / (Ca * 2 ^ 21) :=
    hdd₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd1 : flowLambda L β ≤ 1 := by linarith
  dsimp only
  intro b hbβ hyb
  obtain ⟨hb, hbhalf, hbT, hb12, hcGb, hGb, hχb, hζb, hbB, hBM, hBζ, ha16, hn, hlb0, hlb, hVβb,
    hpair, hz3, hz5⟩ := hball b hbβ hyb
  set d := flowLambda L β with hd
  set G := flowG L b with hG
  set χ := chiReal L b with hχ
  set ζ := zetaReal L b with hζ
  set B := flowB L b with hB
  set a := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1) with ha
  set N := G * χ / a with hN
  have hapos : 0 < a := by linarith
  have hNpos : 0 < N := by positivity
  have hBpos : 0 < B := by linarith
  have hζ0 : 0 ≤ ζ := hζb.le
  -- conjunct 5
  have hc5 : N⁻¹ ≤ d ^ 20 := Auxiliary2366.inv_le_pow hCa hdpos hlb0 hn hlb hdCa
  obtain ⟨hNd, hN20⟩ := Auxiliary2366.big_N hdpos hdhalf hNpos hc5
  -- the radii
  have hsq : N / 32 ≤ Real.sqrt ζ := by
    rw [hBζ]
    have h1 : G * χ = a * N := by rw [hN]; field_simp
    have h2 : (1 / 2 : ℝ) * (a * N) ≤ B * (G * χ) := by
      rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : N / 32 ≤ 1 / 2 * (a * N) := by
      have := mul_le_mul_of_nonneg_right ha16 hNpos.le
      linarith only [this]
    calc N / 32 ≤ B * (G * χ) := h3.trans h2
      _ = B * G * χ := by ring
  set ι : ℝ := 1 / 100000 with hι
  set κS : ℝ := 23 / 1000 with hκS
  have hRV : 2 ≤ ζ * d ^ (2 * ι) :=
    Auxiliary2366.radius_ge_two hdpos hd1 (by rw [hι]; norm_num) hζ0 hsq hNd hN20
  have hRS : 2 ≤ ζ * d ^ (2 * κS + 2 * ι) :=
    Auxiliary2366.radius_ge_two hdpos hd1 (by rw [hι, hκS]; norm_num) hζ0 hsq hNd hN20
  -- the stretch lengths
  have hmV : N / 100 ≤ (⌈N / 100⌉₊ : ℝ) := Nat.le_ceil _
  have hmV8 : 8 ≤ ⌈N / 100⌉₊ := by
    have : (8 : ℝ) ≤ ⌈N / 100⌉₊ := by linarith only [hmV, hN20]
    exact_mod_cast this
  have hds : d ≤ d ^ κS := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hdpos hd1 (show κS ≤ 1 by rw [hκS]; norm_num)
  have hmS : N * d ^ κS ≤ (⌈N * d ^ κS⌉₊ : ℝ) := Nat.le_ceil _
  have hm'' : (⌈N * d ^ κS⌉₊ : ℝ) / 8 ≤ (⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ : ℝ) := Nat.le_ceil _
  have hm''8 : 8 ≤ ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ := by
    have h1 : N * d ≤ N * d ^ κS := mul_le_mul_of_nonneg_left hds hNpos.le
    have : (8 : ℝ) ≤ ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ := by linarith only [hNd, h1, hmS, hm'']
    exact_mod_cast this
  have hm''pos : (0 : ℝ) < ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ := by
    have : (8 : ℝ) ≤ ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ := by exact_mod_cast hm''8
    linarith
  have hmVpos : (0 : ℝ) < ⌈N / 100⌉₊ := by
    have : (8 : ℝ) ≤ ⌈N / 100⌉₊ := by exact_mod_cast hmV8
    linarith
  -- conjuncts 2 and 3
  have hsqRV : Real.sqrt (ζ * d ^ (2 * ι)) = Real.sqrt ζ * d ^ (0 + ι) := by
    rw [zero_add]; exact Auxiliary2366.sqrt_mul_rpow hζ0 hdpos ι
  have hsqRS : Real.sqrt (ζ * d ^ (2 * κS + 2 * ι)) = Real.sqrt ζ * d ^ (κS + ι) := by
    rw [show 2 * κS + 2 * ι = 2 * (κS + ι) by ring]; exact Auxiliary2366.sqrt_mul_rpow hζ0 hdpos _
  have hc2 := Auxiliary2366.stretch_arg (m := ⌈N / 100⌉₊) (k := 100) (s := 0) hb12 hapos hGb hχb hBpos hBM
    hdpos (by norm_num) hBζ (by rw [Real.rpow_zero, mul_one]; exact hmV) hsqRV
  have hc3' := Auxiliary2366.stretch_arg (m := ⌈N * d ^ κS⌉₊) (k := 1) (s := κS) hb12 hapos hGb hχb
    hBpos hBM hdpos one_pos hBζ (by rw [div_one]; exact hmS) hsqRS
  have hc3'' := Auxiliary2366.stretch_arg (m := ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊) (k := 8) (s := κS) hb12 hapos
    hGb hχb hBpos hBM hdpos (by norm_num) hBζ
    (by have : N * d ^ κS / 8 ≤ (⌈N * d ^ κS⌉₊ : ℝ) / 8 := by linarith
        exact this.trans hm'') hsqRS
  have hdι : 0 < d ^ (-ι) := Real.rpow_pos_of_pos hdpos _
  have hc3 : 1 / (2 * 100 * Mb) * d ^ (-ι) ≤
      (b : ℝ) * a * (⌈N * d ^ κS⌉₊ : ℝ) / Real.sqrt (ζ * d ^ (2 * κS + 2 * ι)) := by
    refine le_trans ?_ hc3'
    gcongr
    linarith
  -- conjunct 4
  have hc4 := Auxiliary2366.cap_ratio (ι := ι) hdpos hχβ hχb hζβ hVβb hyb
  -- conjunct 1
  set e := Real.exp (-(ζ * d ^ (2 * ι)) / (zetaReal L β * d ^ (4 * (11 / 5000) + 3 * ι)))
    with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hee : e ≤ Real.exp (-d ^ (-ι)) := by
    rw [he, Real.exp_le_exp, neg_div]
    linarith
  have hW0 : 0 ≤ (1 + Kp) * (1 + Kz) := by positivity
  have hqV : N / ⌈N / 100⌉₊ ≤ 100 := by
    rw [div_le_iff₀ hmVpos]; linarith
  have hqS : N / ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ ≤ 100 * d⁻¹ ^ 2 := by
    rw [div_le_iff₀ hm''pos]
    have h1 : N * d ≤ N * d ^ κS := mul_le_mul_of_nonneg_left hds hNpos.le
    have h2 : N * d / 8 ≤ (⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ : ℝ) := by linarith
    have hdi : 1 ≤ d⁻¹ := (one_le_inv₀ hdpos).mpr hd1
    have h3 : 100 * d⁻¹ ^ 2 * (N * d / 8) = 100 / 8 * N * d⁻¹ := by
      field_simp
    have h4 : N ≤ 100 * d⁻¹ ^ 2 * (N * d / 8) := by
      have h5 := mul_le_mul_of_nonneg_left hdi (show 0 ≤ 100 / 8 * N by linarith only [hNpos])
      rw [h3]; linarith only [h5, hNpos]
    exact h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hxV : d ^ (-ι) / (6400 * Mb) ≤
      (b : ℝ) * a * ⌈N / 100⌉₊ / (32 * Real.sqrt (ζ * d ^ (2 * ι))) := by
    have h := div_le_div_of_nonneg_right hc2 (show (0 : ℝ) ≤ 32 by norm_num)
    have e1 : d ^ (-ι) / (6400 * Mb) = 1 / (2 * 100 * Mb) * d ^ (-ι) / 32 := by
      field_simp; ring
    have e2 : (b : ℝ) * a * ⌈N / 100⌉₊ / (32 * Real.sqrt (ζ * d ^ (2 * ι))) =
        (b : ℝ) * a * ⌈N / 100⌉₊ / Real.sqrt (ζ * d ^ (2 * ι)) / 32 := by
      ring
    rw [e1, e2]; exact h
  have hxS : d ^ (-ι) / (6400 * Mb) ≤
      (b : ℝ) * a * ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ /
        (32 * Real.sqrt (ζ * d ^ (2 * κS + 2 * ι))) := by
    have h := div_le_div_of_nonneg_right hc3'' (show (0 : ℝ) ≤ 32 by norm_num)
    have e1 : d ^ (-ι) / (6400 * Mb) ≤ 1 / (2 * 8 * Mb) * d ^ (-ι) / 32 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / (2 * 8 * Mb) * d ^ (-ι) / 32 * (6400 * Mb) = 12.5 * d ^ (-ι) := by
        field_simp; ring
      rw [this]; linarith
    have e2 : (b : ℝ) * a * ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ /
        (32 * Real.sqrt (ζ * d ^ (2 * κS + 2 * ι))) =
        (b : ℝ) * a * ⌈(⌈N * d ^ κS⌉₊ : ℝ) / 8⌉₊ /
          Real.sqrt (ζ * d ^ (2 * κS + 2 * ι)) / 32 := by
      ring
    rw [e2]; exact e1.trans h
  obtain ⟨hsv, hss, hea, hsa⟩ := hsmall d G B _ _ _ _ e hdpos hdd₁ hcGb hBpos.le hBM
    (div_nonneg hNpos.le (Nat.cast_nonneg _)) hqV (div_nonneg hNpos.le (Nat.cast_nonneg _)) hqS
    hxV hxS he0 hee
  have hGi : 0 ≤ G⁻¹ := inv_nonneg.mpr hGb.le
  have hGh : 0 ≤ G ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hGb.le _
  have hshortX (q x : ℝ) (hq : 0 ≤ q) :
      Cs * G⁻¹ * (1 + B) ^ 1 * q ^ (1 / 2 : ℝ) * Real.exp (-x) ≤
        |Cs| * G⁻¹ * (1 + B) * q ^ (1 / 2 : ℝ) * Real.exp (-x) := by
    rw [pow_one]
    have h0 : 0 ≤ G⁻¹ * (1 + B) * q ^ (1 / 2 : ℝ) * Real.exp (-x) :=
      mul_nonneg (mul_nonneg (mul_nonneg hGi (by linarith)) (Real.rpow_nonneg hq _))
        (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right (le_abs_self Cs) h0
    simpa only [mul_assoc] using this
  have hsnn (q x : ℝ) (hq : 0 ≤ q) :
      0 ≤ |Cs| * G⁻¹ * (1 + B) * q ^ (1 / 2 : ℝ) * Real.exp (-x) * ((1 + Kp) * (1 + Kz)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hGi)
      (by linarith)) (Real.rpow_nonneg hq _)) (Real.exp_pos _).le) hW0
  have hA1 := (hp1 L hLp1 T hist b hb hbhalf hbT 2 (by norm_num) 0).trans
    (Auxiliary2366.input_le (X := C1 * G ^ (-(1 / 2) : ℝ) * B ^ 1) (x := |C1| * G ^ (-(1 / 2) : ℝ) * B)
      (by rw [pow_one]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) hGh) hBpos.le)
      hKp hKz hpair hz3 (by norm_num) (by norm_num))
  have hA2 (i : Fin 3) := (hp2 L hLp2 T hist b hb hbhalf hbT 2 (by norm_num) i).trans
    (Auxiliary2366.input_le (X := C2 * G ^ (-(1 / 2) : ℝ) * B ^ 2)
      (x := |C2| * G ^ (-(1 / 2) : ℝ) * B ^ 2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hGh) (by positivity))
      hKp hKz hpair hz5 (by norm_num) (by norm_num))
  have hSV := (hs1 L hLp3 T hist b hb hbhalf hbT 2 (by norm_num) 0 _ _ hmV8 hRV).trans
    (Auxiliary2366.input_le (hshortX _ _ (div_nonneg hNpos.le (Nat.cast_nonneg _)))
      hKp hKz hpair hz5 (by norm_num) (by norm_num))
  have hSS (i : Fin 3) := (hs1 L hLp3 T hist b hb hbhalf hbT 2 (by norm_num) i _ _ hm''8 hRS).trans
    (Auxiliary2366.input_le (hshortX _ _ (div_nonneg hNpos.le (Nat.cast_nonneg _)))
      hKp hKz hpair hz5 (by norm_num) (by norm_num))
  have hc1 := (Auxiliary2366.errors_le hb hNpos _ _ _ _ e _ _ _ _ hA1 hA2 hSV hSS).trans
    (Auxiliary2366.rhs_le (X := d ^ 2 / 28) (D := d ^ 2) _ _ _ _ (hsnn _ _ (div_nonneg hNpos.le (Nat.cast_nonneg _)))
      (hsnn _ _ (div_nonneg hNpos.le (Nat.cast_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hGh) hBpos.le) hW0)
      (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hGh) (by positivity)) hW0)
      he0 le_rfl le_rfl le_rfl le_rfl hsv hss hea hsa (by linarith))
  exact ⟨hc1, hc2, hc3, hc4, hc5⟩

end Z6
