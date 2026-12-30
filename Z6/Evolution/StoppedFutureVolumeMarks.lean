module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.TwoPoint.Translation
import Z6.Bridge.Critical

/-!
# Stopped future volume marks

The finite range bounds the future cluster by the union of terminal clusters rooted in a
deterministic finite neighbourhood of the seed.
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary63

private abbrev Site := Fin 6 → ℤ
private abbrev Sample := (Bond → Bool) × (Bond → Bool)
private noncomputable abbrev mass (C : Set Site) := (C.encard : ℝ≥0∞)
private noncomputable abbrev later (A : Finset Site) (q : Sample) :=
  ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
private noncomputable abbrev seedLaw (L : ℕ) (b c : ℝ≥0) :=
  (percolationMeasure L c).prod (percolationMeasure L (c - b))

private def box (L : ℕ) := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))

private theorem ae_short (L : ℕ) (β : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ a b : Site, ∀ h : a ≠ b,
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b - a ∈ box L := by
  apply ae_all_iff.2
  intro a
  apply ae_all_iff.2
  intro b
  by_cases hin : b - a ∈ box L
  · exact Filter.Eventually.of_forall fun _ _ _ => hin
  by_cases hab : a = b
  · exact Filter.Eventually.of_forall fun _ h => (h hab).elim
  let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
  have hm : (percolationMeasure L β).map (fun ω => ω e) = Measure.dirac false := by
    unfold percolationMeasure
    rw [Measure.infinitePi_map_eval]
    convert ProbabilityTheory.bernoulliMeasure_zero true false using 2
    apply Subtype.ext
    simp [e, Bridge.interaction_eq_zero_of_notMem L _ hin]
  have hf : ∀ᵐ ω ∂percolationMeasure L β, ω e = false := by
    apply (ae_map_iff (f := fun ω : Bond → Bool => ω e) (μ := percolationMeasure L β)
      (measurable_pi_apply e).aemeasurable (p := fun b : Bool => b = false) (Set.toFinite _).measurableSet).mp
    rw [hm]
    simp
  filter_upwards [hf] with ω hω
  intro _ ho
  exact (Bool.false_ne_true (hω.symm.trans ho)).elim

private def neighbourhood (L : ℕ) (A : Finset Site) :=
  A ∪ A.biUnion (fun a => (box L).image (a + ·))

private theorem later_subset (L : ℕ) (A : Finset Site) (q : Sample)
    (hq : ∀ a b : Site, ∀ h : a ≠ b,
      q.2 ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b - a ∈ box L) :
    later A q ⊆ ⋃ z ∈ neighbourhood L A, cluster q.1 z := by
  intro x hx
  obtain ⟨a, ha, hp⟩ := Set.mem_iUnion₂.mp hx
  change Relation.ReflTransGen _ a x at hp
  clear hx
  induction hp with
  | refl => exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_union_left _ ha, mem_cluster_self _ _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hne, he⟩ := hbc
    by_cases hc : c ∈ A
    · exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_union_left _ hc, mem_cluster_self _ _⟩
    by_cases hb : b ∈ A
    · have ht : ∃ z ∈ A, z ∈ (s(b,c) : Sym2 Site) := ⟨b, hb, Sym2.mem_mk_left ..⟩
      have hn : ¬ ∀ z ∈ (s(b,c) : Sym2 Site), z ∈ A :=
        fun h => hc (h c (Sym2.mem_mk_right ..))
      simp only [seedConfig, ite_eq_left ht, ite_eq_right hn] at he
      exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b, hb, Finset.mem_image.mpr ⟨c - b, hq b c hne he, by simp⟩⟩), mem_cluster_self _ _⟩
    · have ht : ¬ ∃ z ∈ A, z ∈ (s(b,c) : Sym2 Site) := by
        rintro ⟨z, hz, hm⟩
        rcases Sym2.mem_iff.mp hm with rfl | rfl
        · exact hb hz
        · exact hc hz
      simp only [seedConfig, ite_eq_right ht] at he
      obtain ⟨z, hz, hzb⟩ := Set.mem_iUnion₂.mp ih
      exact Set.mem_iUnion₂.mpr ⟨z, hz, Relation.ReflTransGen.tail hzb ⟨hne, he⟩⟩

private theorem cluster_power_finite (L : ℕ) (c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (z : Site) (k : ℕ) :
    (∫⁻ ω, mass (cluster ω z) ^ k ∂percolationMeasure L c) < ⊤ := by
  have ht := lintegral_cluster_add L c 0 z (fun C => mass C ^ k)
  simp only [zero_add, mass, (add_left_injective z).encard_image] at ht
  exact ht.trans_lt (lintegral_encard_pow_lt_top hc k)

private theorem later_power_finite (L : ℕ) (b c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (i : ℕ) :
    (∫⁻ q, mass (later A q) ^ (i + 1) ∂seedLaw L b c) < ⊤ := by
  classical
  let S := neighbourhood L A
  let m := fun (q : Sample) (z : Site) => mass (cluster q.1 z)
  have hm (z : Site) : Measurable fun q : Sample => m q z :=
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster z)).comp measurable_fst
  have h := (Measure.quasiMeasurePreserving_snd (μ := percolationMeasure L c)).ae
    (ae_short L (c - b))
  refine (lintegral_mono_ae (g := fun q => (S.card : ℝ≥0∞) ^ i *
    ∑ z ∈ S, m q z ^ (i+1)) ?_).trans_lt ?_
  · filter_upwards [h] with q hq
    have hs := ENat.toENNReal_mono ((Set.encard_le_encard (later_subset L A q hq)).trans
      (S.set_encard_biUnion_le (cluster q.1)))
    change _ ≤ ENat.toENNRealRingHom _ at hs
    rw [map_sum] at hs
    change mass (later A q) ≤ ∑ z ∈ S, m q z at hs
    refine (pow_le_pow_left' hs (i + 1)).trans ?_
    have hb := ENNReal.rpow_sum_le_const_mul_sum_rpow S (m q)
      (p := ((i : ℝ) + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) i] : 1 ≤ (i : ℝ) + 1)
    rw [add_sub_cancel_right] at hb
    simpa only [← Nat.cast_succ, ENNReal.rpow_natCast] using hb
  · rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
      lintegral_finsetSum _ (fun z _ => (hm z).pow_const _)]
    apply ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_ne_top _).lt_top)
    apply ENNReal.sum_lt_top.mpr
    intro z _
    have hp := (measurePreserving_fst (μ := percolationMeasure L c)
      (ν := percolationMeasure L (c - b))).lintegral_comp
      ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster z)).pow_const (i+1))
    exact hp.trans_lt (cluster_power_finite L c hc z (i+1))

private theorem mark_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : Ω → ℝ≥0∞) (i : ℕ) {D : ℝ≥0∞} (hD : D ≠ 0) :
    (∫⁻ ω, m ω * (m ω ^ i / D) ∂μ) = (∫⁻ ω, m ω ^ (i + 1) ∂μ) / D := by
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← pow_succ']
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hD)

private theorem mean_mark (L : ℕ) (b c : ℝ≥0)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (i : ℕ)
    (transport : ∀ f : Set Site → ℝ≥0∞, Measurable f →
      volumeBiased L b (finLift fun A =>
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
          ∫⁻ q, mass (later A q) * f (later A q) ∂seedLaw L b c) = volumeBiased L c f) :
    volumeBiased L b (finLift fun A =>
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) *
        ENNReal.ofReal (zetaReal L c) ^ i) *
        ∫⁻ q, mass (later A q) ^ (i + 1) ∂seedLaw L b c) =
      ENNReal.ofReal ((volumeMoment L c (i+1)).toReal / (chiReal L c * zetaReal L c ^ i)) := by
  have hc' : ENNReal.ofReal (c : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hz : 0 < zetaReal L c := zero_lt_one.trans_le (one_le_zetaReal hc')
  have hχ := chiReal_pos hc'
  let D := ENNReal.ofReal (zetaReal L c) ^ i
  have hD : D ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hz).ne'
  have hDf : D ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hm := transport (fun C => mass C ^ i / D)
    ((Bridge.measurable_coe_encard.pow_const i).div measurable_const)
  simp_rw [mark_integral _ _ _ hD] at hm
  convert hm using 1
  · apply congrArg (volumeBiased L b)
    apply congrArg finLift
    funext A
    change _ / (_ * D) * _ = _ / _ * (_ / D)
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hDf) (Or.inr hD)]
    ac_rfl
  · rw [volumeBiased, mark_integral _ _ _ hD, ENNReal.ofReal_div_of_pos (mul_pos hχ (pow_pos hz _)),
      ENNReal.ofReal_toReal (volumeMoment_lt_top hc _).ne, ENNReal.ofReal_mul hχ.le,
      ENNReal.ofReal_pow hz.le, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hc).ne]
    change _ / (_ * D) = (_ / D) / _
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hDf) (Or.inr hD), volumeMoment]
    ac_rfl

end Auxiliary63

/-- The earlier intensity realizes the prescribed logarithmic lookback. -/
theorem stopped_future_volume_marks_of_inputs
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_future_volume_transport : ∀ (κ : ℝ) (_hκ : κ < 1),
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
            ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let Site := Fin 6 → ℤ
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
          ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
      ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧ flowTime L βs = s ∧
        chiReal L βs = d ^ (10 * (n + 1)) * chiReal L βt ∧
        ∀ i : ℕ,
          (∀ A : Finset Site, A.Nonempty →
            (∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw βs βt) < ⊤) ∧
          volumeBiased L βs (finLift (U βs βt i)) = ENNReal.ofReal (z βt (i + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, L₀, window⟩ :=
    h_stopped_scale_window (10 * ((n : ℝ) + 1)) 1 (by positivity) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, transport⟩ := h_future_volume_transport 0 zero_lt_one
  refine ⟨max 1 L₀, ?_⟩
  intro L hL T H t ht hentry hend Site d h s z seedLaw later U
  have hL₁ := (le_max_left 1 L₀).trans hL
  have hw := window L ((le_max_right 1 L₀).trans hL) T H
  obtain ⟨b, hbt, hbentry, htime⟩ := (hw.2.1 t ht hentry hend).2.2.2.2
  have hb := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have hhalf : entryS0 L / 2 ≤ flowTime L t :=
    (half_le_self (sq_nonneg (entryR L))).trans hentry
  have htpos : 0 < (t : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
    (hw.2.2 t ht hhalf hend).1
  have hd : 0 < d := flowLambda_pos hL₁ htpos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hχt : 0 < chiReal L t := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hχb : 0 < chiReal L b := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  refine ⟨b, hbt, hbentry, htime, ?_, ?_⟩
  · apply Real.log_injOn_pos hχb (mul_pos (pow_pos hd _) hχt)
    change Real.log (chiReal L b) = Real.log (chiReal L t) -
      10 * ((n : ℝ) + 1) * Real.log (1 / d) at htime
    rw [htime, Real.log_mul (pow_pos hd _).ne' hχt.ne', Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  · intro i
    refine ⟨fun A _ => Auxiliary63.later_power_finite L b t ht A i, ?_⟩
    exact Auxiliary63.mean_mark L b t ht i fun f hf => ((transport L hL₁ b t hbt ht).2.1 f hf).2.2

end Z6
