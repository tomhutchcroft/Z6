module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

/-! # Future volume transport -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The norms use the cluster marginal of rootedLaw, which is the volume-biased law.
Time integrals are in the intensity coordinate with Jacobian Gχ. The mean, composition and
plane-wave identity hold for all subcritical times; the norm bounds for D and D - 1 use the slope
condition. -/
theorem future_volume_transport_of_inputs
    (h_future_volume_semigroup_mean : ∀ (L : ℕ) (_hL : 1 ≤ L) (βs βt : ℝ≥0) (_hst : βs ≤ βt)
        (_hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
          ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
      let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
        (chiReal L b / (chiReal L c * A.card)) •
          ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
      let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
      (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
      (∀ f : Set Site → ℝ≥0∞, Measurable f →
        (∀ A : Finset Site, A.Nonempty →
          Ppos βs βt 0 A = 0 ∧
          (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
          ∀ g : Set Site → ℝ≥0∞, Measurable g →
            Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
        (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
          Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
        volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
      (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
        Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
        (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
          ∫ q, f q.1 ∂rootedLaw L βt) ∧
      (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
        MemLp (fun q => f q.1) p (rootedLaw L βt) →
        (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
          Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
            (seedLaw βs βt)) ∧
        eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
          Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)))
    (h_future_volume_sprinkling : ∀ (κ : ℝ) (_hκ : κ < 1),
      ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
          let Site := Fin 6 → ℤ
          let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
          let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
          (∀ A : Finset Site, A.Nonempty → ∀ v : Site,
            let term := fun w : Site =>
              (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
            Summable term ∧
            futureJoinProb L βs βt A v ≤
              (if v ∈ A then 1 else 0) + ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w)) ∧
          (∀ A : Finset Site, A.Nonempty →
            seedSpatialMoment L βs βt 0 A < ⊤ ∧
            D βs βt A ≤ chiReal L βs / chiReal L βt +
              chiReal L βs * ((βt : ℝ) - βs)) ∧
          chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs ∧
          Dinf ≤ ENNReal.ofReal (C / flowG L βs))
    (h_future_volume_terminal_derivative : ∀ (L : ℕ) (_hL : 1 ≤ L) (βs βt : ℝ≥0) (_hst : βs ≤ βt)
        (_hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
        (chiReal L b / (chiReal L c * A.card)) •
          ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
      let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
      ∀ A : Finset Site, A.Nonempty →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
          (seedLaw βs βt) ∧
        HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
          (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
        let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b)
    (h_future_volume_error_norms : ∀ (κ : ℝ) (_hκ : κ < 1),
      ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
          let Site := Fin 6 → ℤ
          let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
          let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
          let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          eLpNorm e 2 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))
    (h_future_fourier_mark_transport : ∀ (L : ℕ) (_hL : 1 ≤ L) (βs βt : ℝ≥0) (_hst : βs ≤ βt)
        (_hβt : (βt : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
        (chiReal L b / (chiReal L c * A.card)) •
          ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
      ∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
        let X := fourierMark θ
        let J := fun b : ℝ =>
          (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
            Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
        (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
          Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
            (seedLaw βs b)) ∧
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
          ∫ b in (βs : ℝ)..(βt : ℝ), J b)
    (κ : ℝ) (hκ : κ < 1) :
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    let Site := Fin 6 → ℤ
    let seedLaw := fun (b c : ℝ≥0) =>
      (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
    let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
        ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
    let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
    (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
    (∀ f : Set Site → ℝ≥0∞, Measurable f →
      (∀ A : Finset Site, A.Nonempty →
        Ppos βs βt 0 A = 0 ∧
        (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
        ∀ g : Set Site → ℝ≥0∞, Measurable g →
          Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
      (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
        Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
      volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
    (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
      Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
      (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
        ∫ q, f q.1 ∂rootedLaw L βt) ∧
    (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
      MemLp (fun q => f q.1) p (rootedLaw L βt) →
      (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
        Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
          (seedLaw βs βt)) ∧
      eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
        Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
    (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
      let X := fourierMark θ
      let J := fun b : ℝ =>
        (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
          Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
      Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
      (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
          (seedLaw βs b)) ∧
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
        ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
    ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
      (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
      ∀ A : Finset Site, A.Nonempty →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
          (seedLaw βs βt) ∧
        HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
          (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
        let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
      let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      eLpNorm e 2 (rootedLaw L βs) ≤
        ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))) := by
  obtain ⟨Cs, hCs, hspr⟩ := h_future_volume_sprinkling κ hκ
  obtain ⟨Ce, hCe, herr⟩ := h_future_volume_error_norms κ hκ
  refine ⟨max Cs Ce, hCs.trans_le (le_max_left _ _), ?_⟩
  intro L hL βs βt hst ht
  have hm := h_future_volume_semigroup_mean L hL βs βt hst ht
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2,
    h_future_fourier_mark_transport L hL βs βt hst ht, ?_⟩
  intro hslope
  have hs := hspr L hL βs βt hst ht hslope
  have he := herr L hL βs βt hst ht hslope
  have enlarge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
      ENNReal.ofReal (a * x) ≤ ENNReal.ofReal (b * x) := by
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (ha.trans hab)]
    gcongr
  refine ⟨hs.2.2.2.trans ?_, h_future_volume_terminal_derivative L hL βs βt hst ht,
    he.1, he.2.1, he.2.2.trans ?_⟩
  · simp only [div_eq_mul_inv]
    exact enlarge hCs.le (le_max_left Cs Ce) _
  · simp only [div_eq_mul_inv, mul_assoc]
    exact enlarge hCe.le (le_max_right Cs Ce) _

end Z6
