module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
import all Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2Aux
import all Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2Aux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2Aux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2Aux4
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux8
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux9
import all Z6.Proofs.LeadingMarkedTraceWord
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.UnmarkedRunFrequencyIntegralAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Proofs.CappedCycleExcludedEvenShapesAltAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
import all Z6.Proofs.PolynomialAttachmentOnInitialHistory
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.PhiBounds

/-! # Assembly of the marked history trace estimates -/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped ENNReal NNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2652.AlternatingMarkedTraceProfilesOnHistory

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion
open Auxiliary2986.LeadingMarkedTraceWord (TestSeries)
open Auxiliary170 (Shape Site)

private theorem Local.single_site {L m : ℕ} [NeZero m] {β : ℝ≥0} {j c A M : ℝ}
    (h : Local L β j c A M) (hm : 1408 ≤ 2*m)
    (l : Fin m) (f : Finset Site → ℝ≥0∞) (hf : ∀ X, f X ≤ 1)
    (e o : Fin m → Finset Site → ℝ≥0∞) (J : Finset (Fin m)) (hj : J ⊆ {l})
    (he : ∀ i A, e i A ≤ vol L β 0 A) (ho : ∀ i A, o i A ≤ vol L β 0 A)
    (hez : ∀ i A (z : Site), e i (z +ᵥ A) = e i A) (hoz : ∀ i A (z : Site), o i (z +ᵥ A) = o i A)
    (hs : ∀ i ∉ J, ∀ A, o i A = 1)
    (hcase : (l ∉ J ∧ e l = f) ∨ (l ∈ J ∧ o l = f))
    (x : ℝ≥0∞)
    (hc : x < ⊤ ∧ ‖(x.toReal:ℂ) - (∫ θ, cappedTrace L β (fun _ => 0) (fun _ => 0)
      e o (fun _ _ => 1) θ ∂nuMeasure L β) / (continuumC4:ℂ)‖ ≤
      physicalConst m c A M*j + physicalConst m c A M*j^(1/100:ℝ)) :
    x ≤ ENNReal.ofReal (resultConst m c A M) *
      ((∑' X : Shape, Auxiliary1208.prob L β X * f X.val) + ENNReal.ofReal (j^(0.000002:ℝ))) := by
  have hj' : J.card ≤ 3 := (Finset.card_le_card hj).trans (by simp)
  let W := mkWord h.hd (fun _ => 0) (fun _ => 0) J e o (fun _ _ => 1)
    (by simpa using hm) hj' (by simp) he ho (by simp) (by simp) (fun i _ => hs i) hez hoz
  have hS (i : Fin m) : i ∈ W.S ↔ i ∉ J := by
    change i ∈ Finset.univ.filter (fun j => 0 = (0:ℕ) ∧ j ∉ J) ↔ _
    simp
  have hu i : W.o i = o i := by
    change capped L β 0 (o i) = o i
    funext A; simp [capped]
  refine h.single_bound W l f hf ?_ (fun _ => rfl) ?_ ?_ x hc.1 hc.2
  · exact fun i hi => (hS i).mpr fun hu => hi (Finset.mem_singleton.mp (hj hu))
  · intro i
    rw [hu]
    exact ⟨ho i, fun _ => rfl⟩
  rcases hcase with ⟨hl,hf⟩ | ⟨hl,hf⟩
  · refine Or.inl ⟨(hS l).mpr hl,fun A => ?_⟩
    change ((capped L β 0 (e l) A.val).toReal : ℂ) = _
    simp [hf,capped]
  exact Or.inr ⟨fun hh => (hS l).mp hh hl,(hu l).trans hf⟩

set_option linter.unusedVariables false in
private theorem aux35_history (m : ℕ) [NeZero m]
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ))) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
          (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
            UnitAddTorus (Fin 6))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := j ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C * (ε + j ^ (0.000002 : ℝ))
        (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let model := fun z => profilePsi z ^ (2 * m) *
              (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
              ∏ j ∈ J, profile j z
            let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
            (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            Integrable model omegaMeasure ∧ I < ⊤ ∧
            |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
        (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
          (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
          let test := fun j => if j = l then f else fun _ => 1
          let bound := ENNReal.ofReal C * ((∑' A, prob A * f A) + ENNReal.ofReal
            (j ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound) := by
  classical
  let M := momentConst Cmom
  let D := scalarConst c₀ C₀ M
  let C := resultConst m c₀ C₀ M
  let H := 145+C₀+C₀^(1/128:ℝ)
  have hM : 0 < M := by unfold M momentConst; positivity
  have hC := result_pos m hc₀ hC₀ hM
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨j₀, hj₀, hsmall⟩ := choose_small hH (show (0:ℝ) < 0.000004 by norm_num)
  refine ⟨momentOrder, by decide, 1, one_pos, C, gt_iff_lt.mpr hC, j₀, hj₀, ?_⟩
  intro L hL a b j hab hj hj' htime Site S hist βa hβa hea β hβ ht
  have hj1 : j ≤ 1 := (hj'.trans hj₀.2).le
  have hs (F s : ℝ) (hF : 0 ≤ F) (hF' : F ≤ H) (he : 0.000004 ≤ s) : F*j^s ≤ 1 :=
    (mul_le_mul hF' (Real.rpow_le_rpow_of_exponent_ge hj hj1 he) (by positivity) hH.le).trans
      (hsmall j hj hj')
  have hsmallC (s : ℝ) (he : 0.000004 ≤ s) : C₀*j^s ≤ 1 :=
    hs C₀ s hC₀.le ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 145)).trans (le_add_of_nonneg_right (Real.rpow_nonneg hC₀.le (1/128:ℝ)))) he
  have hb : (β : ℝ≥0∞) < criticalIntensity L := hβ.1
  have hp := hist β hβ
  dsimp only at hp
  obtain ⟨hdlo,hdhi,hG,_,_,_,_,heta,hhalf,_,_,hmom,hprof,hop,hhs,hboundary⟩ := hp
  obtain ⟨_,hd,hξ,hid⟩ := Auxiliary269.stopped_facts hL hb hhalf
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hhalf)
  have hd1 : flowLambda L β ≤ 1 := hdhi.trans (by simpa only [Real.rpow_one] using hsmallC 1 (by norm_num))
  have hη : eta1 L β ≤ 1 :=
    ((le_add_right (le_add_right le_rfl)).trans heta).trans
      (ENNReal.ofReal_le_one.mpr (by simpa only [Real.rpow_one] using hsmallC 1 (by norm_num)))
  have hV : ∀ k, k+1 ≤ momentOrder → volumeBiased L β (Auxiliary1207.V L β k) ≤ ENNReal.ofReal M :=
    normalized_moment hb Cmom (fun k h₁ h₂ => (hmom k h₁ h₂).2.1)
  have hO : OperatorBounds L β j C₀ := by
    have e : (-1/128:ℝ) = -(1/128) := by norm_num
    refine ⟨fun θ => ?_, fun θ => ?_, fun θ => (hop θ).2.2, hhs⟩
    · rw [e]
      exact (hop θ).1
    · rw [e]
      exact (hop θ).2.1
  have hq := hs (144+C₀) 0.000004 (by positivity)
    ((add_le_add_left (by norm_num : (144:ℝ) ≤ 145) C₀).trans (le_add_of_nonneg_right (Real.rpow_nonneg hC₀.le (1/128:ℝ)))) le_rfl
  have hwide := inner_le_wide hd hj hC₀ hdhi
    (hs (C₀^(1/128:ℝ)) (1/128-0.000001) (by positivity)
      (by unfold H; linarith) (by norm_num))
  have hchart := chart_bound hb hξ hj hC₀ hdhi (hsmallC (1-6*0.000001) (by norm_num)) hid
  have hsmallle : j^(-0.000001:ℝ) ≤ j^(-1/128:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have hop' θ (hθ : θ ∈ innerBall L β j) :=
    hO.near θ (hθ.trans (hsmallle.trans (le_mul_of_one_le_left (by positivity) (by norm_num))))
  have hzero : (0 : Freq) ∈ innerBall L β j := by
    change rescaled L β 0 ≤ _
    simp only [rescaled, show torusFreqNorm 0 = 0 by simp [torusFreqNorm], zero_mul]
    positivity
  have hopZero : F22.operatorProfileError L β 0 ≤ 1 :=
    (hop' 0 hzero).trans (ENNReal.ofReal_le_one.mpr (hsmallC _ (by norm_num)))
  have hprof' θ (hθ : rescaled L β θ ≤ 2*j^(-0.000001:ℝ)) :
      (|(phi L β θ)⁻¹-1-rescaled L β θ^2/12| + |F22.scalarAttachmentRatio L β θ-1| ≤ C₀*j^(0.00002:ℝ)) ∧
      MomentEstimate L β θ (C₀*(c₀⁻¹)^(0.00002:ℝ)) ∧
      markVariance L β θ ≤ ENNReal.ofReal (C₀*j^(3/5-4/1000000:ℝ)) := by
    have hh := hprof θ (by simpa only [show (-(1/1000000):ℝ) = -0.000001 by norm_num] using hθ)
    obtain ⟨_,_,_,hs,hv,hm⟩ := hh
    rw [show (2/100000:ℝ) = 0.00002 by norm_num] at hs hv
    refine ⟨?_,?_,hm⟩
    · refine le_trans ?_ hs
      repeat' first | exact le_rfl | refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    · exact hv.trans ((mul_le_mul_of_nonneg_left
        (rpow_rescale hj.le hd.le hc₀ hdlo (show (0:ℝ) ≤ 0.00002 by norm_num)) hC₀.le).trans_eq (by ring))
  have hφ θ (hθ : rescaled L β θ ≤ 2*j^(-0.000001:ℝ)) :
      |(phi L β θ)⁻¹-1-rescaled L β θ^2/12| ≤ 1 :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans ((hprof' θ hθ).1.trans (hsmallC _ (by norm_num)))
  have htwice θ (hθ : θ ∈ innerBall L β j) : rescaled L β θ ≤ 2*j^(-0.000001:ℝ) :=
    hθ.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hray θ (hθ : θ ∈ innerBall L β j) : |F22.scalarAttachmentRatio L β θ-1| ≤ 1 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans ((hprof' θ (htwice θ hθ)).1.trans (hsmallC _ (by norm_num)))
  have hbad := bad_probability hb hj hC₀ hc₀ hdlo hboundary
  have hcomp := history_compression hL hβ₀ hb hξ hj hC₀ hc₀ hdlo hdhi hd1
    hop' (fun θ hθ => hφ θ (htwice θ hθ)) (fun θ hθ => (hprof' θ (htwice θ hθ)).2.2) hboundary
  have hSeries : TestSeries L β := by
    intro θ t ht X Y
    exact (Auxiliary1207.block_bound hL hb θ 0 t ht X Y).1
  have hB : 0 < boundaryConst c₀ C₀ := by unfold boundaryConst; positivity
  have hsc : C₀*(c₀⁻¹)^(0.00002:ℝ) ≤ D := by unfold D scalarConst; linarith
  have hDM : M ≤ D := by
    have h₁ : 0 ≤ C₀*(c₀⁻¹)^(0.00002:ℝ) := by positivity
    unfold D scalarConst; linarith
  have hD4 : 4 ≤ D := by
    have h₁ : 0 ≤ C₀*(c₀⁻¹)^(0.00002:ℝ) := by positivity
    unfold D scalarConst; linarith
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) hD4
  have hData : Data L β j D 1 86400 := by
    refine ⟨hL,hb,hβ₀,hξ,hd,hd1,hD4,hwide,by norm_num,hSeries,hopZero,?_,?_,?_⟩
    · intro k hk
      have hv := (hV k (by unfold momentOrder; omega)).trans (ENNReal.ofReal_le_ofReal hDM)
      have heq : (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) = Auxiliary1207.V L β k := by
        funext A
        exact (ENNReal.ofReal_pow (Auxiliary1207.vol_nn L β A) k).symm
      rw [heq]
      exact hv
    · intro θ hθ
      obtain ⟨_,hφ',hr⟩ := phi_and_ray hL hb θ (hφ θ (htwice θ hθ)) (hray θ hθ)
      have hy : 0 < F22.psiAtFrequency L β θ := by rw [F22.psiAtFrequency, Auxiliary460.psi_eq]; positivity
      exact ⟨(div_le_div_of_nonneg_left hy.le (by norm_num) (by linarith)).trans hφ',
        hr.trans (mul_le_mul_of_nonneg_right hD4 hy.le)⟩
    · intro θ hθ
      obtain ⟨hs,hv,_⟩ := hprof' θ (htwice θ hθ)
      refine ⟨hs.trans ?_,?_⟩
      · unfold Auxiliary2986.LeadingMarkedTraceWord.rate
        exact (mul_le_mul_of_nonneg_left (rpow_rescale hj.le hd.le hc₀ hdlo
          (show (0:ℝ) ≤ 0.00002 by norm_num)) hC₀.le).trans
          (by rw [← mul_assoc]; gcongr)
      · exact hv.trans (mul_le_mul_of_nonneg_right hsc (by positivity))
  have h : Local L β j c₀ C₀ M :=
    ⟨hL,hb,hhalf,hξ,hj,hj1,hc₀,hC₀,hM,hdlo,hdhi,hd1,hG,hη,hV,hO,hq,hwide,hchart,
      hbad,hcomp,hop',hopZero,hφ,hray,hData⟩
  intro Sh prob Z graph root half degrees ordinaryMass mass w θw u tested me integrand volPoly Ω₀ moment err
  have hmass (e o : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :
      mass e o t = Auxiliary1283.pairMass L β e o t :=
    congrArg (fun x => x / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0)))
      (raw_rows L β e o t)
  constructor
  · intro a b J test n hab hn hr hJ hsep htest hout ε profile hε hpJ happ model I
    let R : Rows m := ⟨a,b,J,test,hab,hn,hr,hJ,hsep,htest,hout⟩
    have hm := (h.clip R).1
    have hmodel := integrable_model (by omega) a b J profile hpJ
    refine ⟨fun l _ θ => tested_integrable hL hb θ (test l) (htest l), hmodel, ?_, ?_, ?_⟩
    · have hvm (k : ℕ) : moment k = vol L β k := rfl
      dsimp only [I]
      simp only [hmass, hvm]
      exact hm
    · exact h.estimate R ε hε profile hpJ happ
    · intro l f hl hf hfz pf dom If
      have hpf : ∀ z, ‖z‖ ≤ Ω₀ →
          pf z ≤ (2 * ∑' X : Sh, prob X * f X.val) / ENNReal.ofReal (profilePsi z) :=
        fun z hz => pf_bound (θw z) z prob (fun X => f X.val)
          (inverse_profile_bound hξ z Ω₀ hz hφ)
      have hdom := integrable_dominated_model a b l J profile hpJ Ω₀ pf
        (measurable_pf hb prob (fun X => f X.val) _) _ (scalar_fweight_finite hb (a l) f hf).ne hpf
      have hh := h.dominated R ε hε profile hpJ happ l hl f hf hfz
      dsimp only at hh
      have hvm (k : ℕ) : moment k = vol L β k := rfl
      dsimp only [If]
      simp only [hmass, hvm]
      exact ⟨hdom, hh.1, hh.2, hpf⟩
  · intro hr l f hf hfz fe bound
    let R : Rows m := ⟨fun _ => 0,fun _ => 0,∅,fun _ _ => 1,
      by simp,by simp,by simpa using hr,by simp,by simp,by simp,by simp⟩
    have hclip := (h.clip R).2.2
    have hfe i X : fe i X ≤ vol L β 0 X := by
      simp only [fe, vol, Auxiliary170.volumeMark, pow_zero, ENNReal.ofReal_one]
      split_ifs
      · exact hf X
      · exact le_rfl
    have hone (_i : Fin m) (X : Finset (Fin 6 → ℤ)) : (1:ℝ≥0∞) ≤ vol L β 0 X := by
      simp [vol,Auxiliary170.volumeMark]
    have hfez i X (z : Site) : fe i (z +ᵥ X) = fe i X := by
      simp only [fe]; split_ifs <;> simp [hfz]
    simp only [hmass]
    exact ⟨h.single_site hr l f hf fe (fun _ _ => 1) ∅ (Finset.empty_subset _) hfe hone
      hfez (fun _ _ _ => rfl) (fun _ _ _ => rfl) (Or.inl ⟨by simp,by simp [fe]⟩) _
      (hclip _ _ hfe hone hfez (fun _ _ _ => rfl)),
      h.single_site hr l f hf (fun _ _ => 1) fe {l} (Finset.Subset.refl _) hone hfe
      (fun _ _ _ => rfl) hfez (fun i hi X => by simp [fe,show i ≠ l by simpa using hi])
      (Or.inr ⟨by simp,by simp [fe]⟩) _ (hclip _ _ hone hfe (fun _ _ _ => rfl) hfez)⟩

end Z6.Auxiliary2652.AlternatingMarkedTraceProfilesOnHistory
end
