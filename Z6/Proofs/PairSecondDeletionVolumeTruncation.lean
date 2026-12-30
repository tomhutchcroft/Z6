module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Proofs.PairSecondDeletionVolumeTruncationAux
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting

/-!
# Second-deletion volume truncation

The second loss is cut at the volume threshold by a pointwise comparison of second and first
deletion moments; the exceptional row is bounded by Cauchy-Schwarz against the first attachment
row and the all-power tail of the pair law.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem pair_second_deletion_volume_truncation_of_inputs
    (_h_mixed_return_volume_mark_truncation : ∀ (C₀ : ℝ) (_hC₀ : 0 < C₀) (m i j : ℕ) (_hm : m = 1 ∨ m = 2) (_hij : i + j ≤ 4) (P : ℝ) (_hP : 0 < P)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let ζ := zetaReal L β
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          let b := d ^ (-(1/10000) : ℝ)
          let ρ (A : Finset (Fin 6 → ℤ)) :=
            (∑' x, ENNReal.ofReal (attachWeight L A x) *
              ∫⁻ ω in {ω | ENNReal.ofReal (b * ζ) < ((clusterOff A ω x).encard : ℝ≥0∞)},
                ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * ζ * A.card)
          (∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
            ρ A < ⊤ ∧ contactLoss L β 2 A B ≤ 2 * b * contactLoss L β 1 A B + (ρ A).toReal) ∧
          (∀ A B : Set (Fin 6 → ℤ), Z A ≤ ENNReal.ofReal b → Z B ≤ ENNReal.ofReal b →
            Z A ^ i * Z B ^ j ≤ ENNReal.ofReal (b ^ 4)) ∧
          pair (fun A B => Z A ^ i * Z B ^ j * f B * finLift ρ A) ≤ ENNReal.ofReal (C * d ^ P) ∧
          pair (fun A B => if Z A > ENNReal.ofReal b ∨ Z B > ENNReal.ofReal b then
            Z A ^ i * Z B ^ j * f B * lossAC m A B else 0) ≤ ENNReal.ofReal (C * d ^ P))
    (h_pivotal_pair_all_power_tail : ∀ (n : ℕ) (q P ν aY aG : ℝ) (_hq : 0 < q) (_hP : 0 < P) (_hν : 0 < ν)
    (_haY : 0 ≤ aY) (_haG : 0 ≤ aG) (_hInsert : aY = 0 ∨ aG = 0)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
              (A'.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                  ENNReal.ofReal (attachWeight L A' x) *
                    ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
          let ShapeMarks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞
          ∀ μ : Measure (ShapeMarks × (Fin n → ℝ≥0∞)),
            (∀ f : ShapeMarks → ℝ≥0∞, Measurable f →
              (∫⁻ p, f p.1 ∂μ) = E (fun A C => f (Z A, Z C, Y A C))) →
            (∀ k : Fin n, ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
              (∫⁻ p, f (p.2 k) ∂μ) =
                marked (fun ω _ _ x v => f (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ)))) →
            (∫⁻ p, let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                    if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                      Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                    else 0 ∂μ) ≤ ENNReal.ofReal (C * lam ^ P))
    (h_attachment_row_marginal_and_loss_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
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
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (ρ P : ℝ) (hρ : 0 < ρ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let tail (A : Finset Site) := R A (fun C =>
            if ENNReal.ofReal (lam ^ (-ρ)) < Z C then Z C else 0)
          (∀ A B : Finset Site, A.Nonempty → Disjoint A B →
            loss 2 A B ≤ ENNReal.ofReal (2 * lam ^ (-ρ)) * loss 1 A B + tail A) ∧
          volumeBiased L β (finLift (fun A => tail A ^ 2)) ≤ ENNReal.ofReal (C * lam ^ P) := by
  refine ⟨1, one_pos, ?_⟩
  intros
  obtain ⟨Cr, hCr, Hrow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr, Hr⟩ := Hrow δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C', hC', Lt, Ht⟩ := h_pivotal_pair_all_power_tail 0 2 P ρ 0 1 (by norm_num) hP hρ
    le_rfl zero_le_one (Or.inl rfl) δ M c₀ K K' hc₀ hc₀₁ hδ
  refine ⟨C', hC', max (max Lr Lt) 1, ?_⟩
  intro L hL T hstand β hβ hs hT
  have hist := hstand.1
  have hLr : Lr ≤ L := by omega
  have hLt : Lt ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hrow := Hr L hLr T hist β hβ hs hT
  have htail := Ht L hLt T hist β hβ hs hT
  have hGpos := Auxiliary282.flowG_pos_stopped hL1 hist hβ hs hT
  intro Site G χ ζ lam Z R ell loss tail
  refine ⟨?_, ?_⟩
  · intro A B hA hdis
    have hl : ∀ m : ℕ, loss m (A : Set Site) (B : Set Site) =
        ell m A B / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A.card) := fun m => by
      show finLift (fun A' : Finset Site => finLift (fun C' : Finset Site =>
        ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card))
          (B : Set Site)) (A : Set Site) = _
      rw [finLift_coe, finLift_coe]
    rw [hl 2, hl 1]
    exact Auxiliary1030.loss_trunc hβ hGpos A B hA (lam ^ (-ρ))
  · have hg : Measurable (fun s : ℝ≥0∞ => if ENNReal.ofReal (lam ^ (-ρ)) < s / ENNReal.ofReal ζ then
        s / ENNReal.ofReal ζ else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_id.div_const _))
        (measurable_id.div_const _) measurable_const
    have hpt : ∀ K : Set Site, K.Nonempty → finLift (fun A : Finset Site => tail A ^ 2) K ≤
        ENNReal.ofReal G⁻¹ * attachmentRow L β (fun _ C =>
          (if ENNReal.ofReal (lam ^ (-ρ)) < Z C then Z C else 0) ^ 2) K := by
      intro K hK
      by_cases hf : K.Finite
      · obtain ⟨A, rfl⟩ : ∃ A : Finset Site, K = ↑A := ⟨hf.toFinset, hf.coe_toFinset.symm⟩
        rw [finLift_coe]
        have hne : A.Nonempty := by simpa using hK
        exact Auxiliary1030.tail_sq_le L β A (fun s => if ENNReal.ofReal (lam ^ (-ρ)) < s / ENNReal.ofReal ζ
          then s / ENNReal.ofReal ζ else 0) hg (hrow.1 A hne)
          (hrow.2.2 A ∅ 1 hne (Finset.disjoint_empty_right A) (Or.inl rfl)).1
      · simp [finLift, hf]
    have hvb : volumeBiased L β (finLift fun A : Finset Site => tail A ^ 2) ≤
        ENNReal.ofReal G⁻¹ * volumeBiased L β (attachmentRow L β (fun _ C =>
          (if ENNReal.ofReal (lam ^ (-ρ)) < Z C then Z C else 0) ^ 2)) := by
      unfold volumeBiased
      rw [← mul_div_assoc]
      refine ENNReal.div_le_div_right ?_ _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      have := hpt (cluster ω 0) ⟨0, mem_cluster_self ω 0⟩
      calc _ ≤ ((cluster ω 0).encard : ℝ≥0∞) * (ENNReal.ofReal G⁻¹ * attachmentRow L β (fun _ C =>
          (if ENNReal.ofReal (lam ^ (-ρ)) < Z C then Z C else 0) ^ 2) (cluster ω 0)) :=
            mul_le_mul_right this _
        _ = _ := by ring
    have hvbAR : ∀ f : Set Site → Set Site → ℝ≥0∞, volumeBiased L β (attachmentRow L β f) =
        Auxiliary1030.pairE L β (ENNReal.ofReal (G * χ ^ 2)) f := fun f => by
      rw [Auxiliary1030.pairE_eq]
      exact hrow.2.1 f
    obtain ⟨ν, hν⟩ := Auxiliary1030.exists_shape_measure hβ ζ (G * χ) (ENNReal.ofReal (G * χ ^ 2))
    let φ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) :=
      fun s => (s, fun k => Fin.elim0 k)
    have hφ : Measurable φ := measurable_id.prodMk measurable_const
    let hfun : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ := fun s =>
      if ENNReal.ofReal (lam ^ (-ρ)) < 1 + s.1 + s.2.1 + s.2.2 then
        (1 + s.1 + s.2.1 + s.2.2) ^ (2 : ℝ) * s.2.2 ^ (0 : ℝ) *
          ENNReal.ofReal (G⁻¹ ^ (1 : ℝ))
      else 0
    have hXi : Measurable fun s : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => 1 + s.1 + s.2.1 + s.2.2 := by
      fun_prop
    have hfun_meas : Measurable hfun :=
      Measurable.ite (measurableSet_lt measurable_const hXi)
        (((hXi.pow_const _).mul ((measurable_snd.comp measurable_snd).pow_const _)).mul
          measurable_const) measurable_const
    have hint := htail (ν.map φ)
      (by
        intro f hf
        exact (lintegral_map (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) => f p.1)
          (hf.comp measurable_fst) hφ).trans ((hν f hf).trans (by rw [Auxiliary1030.pairE_eq])))
      (fun k => Fin.elim0 k)
    have hint2 : ∫⁻ s, hfun s ∂ν ≤ ENNReal.ofReal (C' * lam ^ P) := by
      rw [← lintegral_map (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) => hfun p.1)
        (hfun_meas.comp measurable_fst) hφ]
      refine le_of_eq_of_le ?_ hint
      refine lintegral_congr fun p => ?_
      simp [hfun]
      rfl
    rw [hν hfun hfun_meas] at hint2
    calc _ ≤ _ := hvb
      _ = ENNReal.ofReal G⁻¹ * Auxiliary1030.pairE L β (ENNReal.ofReal (G * χ ^ 2)) (fun _ C =>
          (if ENNReal.ofReal (lam ^ (-ρ)) < Z C then Z C else 0) ^ 2) := by rw [hvbAR]
      _ = Auxiliary1030.pairE L β (ENNReal.ofReal (G * χ ^ 2)) (fun _ C => ENNReal.ofReal G⁻¹ *
          (if ENNReal.ofReal (lam ^ (-ρ)) < Z C then Z C else 0) ^ 2) :=
          (Auxiliary1030.pairE_const_mul _ ENNReal.ofReal_ne_top _).symm
      _ ≤ Auxiliary1030.pairE L β (ENNReal.ofReal (G * χ ^ 2)) (fun A B =>
          hfun ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ, (B.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
            mergeRate L A B / ENNReal.ofReal (G * χ))) := by
          refine Auxiliary1030.pairE_mono_on fun ω C hC hne => ?_
          by_cases h : ENNReal.ofReal (lam ^ (-ρ)) < Z C
          · simp only [h, ↓reduceIte]
            have hXi' : ENNReal.ofReal (lam ^ (-ρ)) <
                1 + ((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ +
                  (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ +
                  mergeRate L (cluster ω 0) C / ENNReal.ofReal (G * χ) :=
              lt_of_lt_of_le h (Auxiliary282.le_xi_mid _ _ _)
            simp only [hfun, hXi', ↓reduceIte, ENNReal.rpow_zero, mul_one, Real.rpow_one]
            have h2 : (1 + ((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ +
                  (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ +
                  mergeRate L (cluster ω 0) C / ENNReal.ofReal (G * χ)) ^ (2 : ℝ) =
                (1 + ((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ +
                  (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ +
                  mergeRate L (cluster ω 0) C / ENNReal.ofReal (G * χ)) ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
            rw [h2, mul_comm]
            gcongr
            exact Auxiliary282.le_xi_mid _ _ _
          · simp only [h, ↓reduceIte]
            simp
      _ ≤ _ := hint2

end Z6

end
