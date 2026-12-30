module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec8
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux3
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux4
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux5
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux8
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux9
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMass
import all Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CutoffCyclePositiveSandwichAux2

/-! # Local tests on an alternating cycle -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary2984.AlternatingCycleLocalPathTestBound

private theorem aux29_unmarked_local_test {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hχ : 0 < chiReal L β) (hz : 0 < zetaReal L β) (hξ : 0 < corrLength L β)
    (hx : 0 < flowLambda L β)
    (he : flowLambda L β = continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)))
    (u d : ℕ) [NeZero (u+(d+1))]
    (start : Fin (2*(u+(d+1)))) (hstart : (Auxiliary2984.AlternatingCycleLocalPathTestBound.g u d).odd start = false)
    {Ct R Dp err : ℝ} (hCt : 0 < Ct) (hR : 0 < R) (hDp : 0 < Dp)
    (herr0 : 0 ≤ err) (herr1 : err ≤ 1)
    (hsum : ∀ θ A C, Summable (Auxiliary1294.wave L β θ A C))
    (hprod : ∀ θ j A C, Summable (Auxiliary1294.step L β θ (Auxiliary1294.power L β θ j) A C))
    (hcoeff : ∀ A C z, ENNReal.ofReal (corrLength L β ^ 6) *
      ‖∫ θ, Auxiliary1294.power L β θ d A C * conj (mFourier z θ)‖ₑ ≤
        ENNReal.ofReal Dp * Auxiliary1294.row L β A * Auxiliary1294.row L β C)
    (hrow : (∑' X, Auxiliary1034.prob L β X * Auxiliary1294.row L β X ^ 2) ≤ ENNReal.ofReal R)
    (htrace : ∀ (j : Fin (u+(d+1))) (f : Finset Auxiliary170.Site → ℝ≥0∞),
      (∀ A, f A ≤ 1) → (∀ A (z : Auxiliary170.Site), f (z +ᵥ A) = f A) →
      Auxiliary1034.normalizedMass L β (fun A => f (A (Auxiliary170.even j))) ≤
        ENNReal.ofReal Ct * ((∑' X, Auxiliary1034.prob L β X * f X.val) + ENNReal.ofReal err))
    (F : ((i : {i : Fin (2*u+1) //
        (Auxiliary2984.AlternatingCycleLocalPathTestBound.p u).odd i = true}) → Bond → Bool) →
        (Fin (2*u+1) → Finset Auxiliary170.Site) → (Fin (2*u) → Auxiliary170.Site × Auxiliary170.Site) → ℝ≥0∞)
    (hF1 : ∀ η A ℓ, F η A ℓ ≤ 1)
    (hFm : ∀ A ℓ, Measurable fun η => F η A ℓ)
    (hFshift : ∀ (z : Auxiliary170.Site) η A ℓ, F η A ℓ =
        F (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))) :
    let G := Auxiliary2984.AlternatingCycleLocalPathTestBound.g u d
    let P := Auxiliary2984.AlternatingCycleLocalPathTestBound.p u
    let r := Auxiliary170.even (0 : Fin (u+(d+1)))
    let embed := fun i : Fin (2*u+1) => vertexEquiv u d start (.inl i)
    let edge := fun e : Fin (2*u) => edgeEquiv u d start (.inl e)
    let aF := exposureIe L β P (pRoot u) (markVector [pRoot u, Fin.last (2*u)])
      (fun η A ℓ _ => F (fun i => internalW (A i.val) (η i.val)) A ℓ)
    exposureIe L β G r (fun _ => 0)
      (fun η A ℓ _ => F (fun i => internalW (A (embed i)) (η (embed i)))
        (A ∘ embed) (ℓ ∘ edge)) ≤
      (2*Ct*(R+1) + Dp/continuumC4) * (Real.sqrt aF + err) := by
  classical
  intro G Pgraph root embed edge aF
  let k := u+(d+1)
  let U := 2*Ct*(R+1)
  let P := Dp / continuumC4
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hic : Auxiliary1292.Incident G := fun i => ⟨i, Or.inl rfl⟩
  have hcyc : (∃ n, G = ContactGraph.cycle n) ∨ (∃ n c, G = ContactGraph.path n c) :=
    Or.inl ⟨k,rfl⟩
  have hroot : G.odd root = false := rfl
  have hu₀ : 0 < exposureUnit L β G (fun _ => 0) := Auxiliary1034.denom_pos hL hb hx _
  have hraw (a : Fin G.n → ℕ) := Auxiliary1292.raw_lt hb hroot hic hcyc a
  let fpath : Auxiliary1292.Test Pgraph := fun η A ℓ => F (fun i => internalW (A i.val) (η i.val)) A ℓ
  let fcycle : Auxiliary1292.Test G := fun η A ℓ => fpath (fun j => η (embed j)) (A ∘ embed) (ℓ ∘ edge)
  have hfpathm (A : Auxiliary1292.Tup Pgraph) (ℓ : Auxiliary1292.Lab Pgraph) : Measurable fun η => fpath η A ℓ :=
    (hFm A ℓ).comp (measurable_pi_iff.mpr fun i =>
      (measurable_internalW (A i.val)).comp (measurable_pi_apply _))
  have hfcyclem (A : Auxiliary1292.Tup G) (ℓ : Auxiliary1292.Lab G) : Measurable fun η => fcycle η A ℓ := by
    change Measurable ((fun η => fpath η (A ∘ embed) (ℓ ∘ edge)) ∘
      fun (η : Auxiliary1292.Eff G) j => η (embed j))
    exact (hfpathm (A ∘ embed) (ℓ ∘ edge)).comp
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (embed j))
  have hfpath1 : ∀ η A ℓ, fpath η A ℓ ≤ 1 := fun _ _ _ => hF1 _ _ _
  have hfcycle1 : ∀ η A ℓ, fcycle η A ℓ ≤ 1 := fun _ _ _ => hF1 _ _ _
  have hpath0 : 0 ≤ aF := by
    exact div_nonneg ENNReal.toReal_nonneg (Auxiliary164.exposureUnit_nonneg hb _ _)
  let M₀ (test : Auxiliary1292.Test G) := Auxiliary1292.mass L β G root (fun _ => 0) test
  have hmon {f₁ f₂ : Auxiliary1292.Test G} (hf₂ : ∀ η A ℓ, f₂ η A ℓ ≤ 1)
      (hf : ∀ η A ℓ, f₁ η A ℓ ≤ f₂ η A ℓ) : M₀ f₁ ≤ M₀ f₂ :=
    Auxiliary1292.mass_mono hb (hraw _) hf₂ (fun ω ℓ A _ => hf _ _ _)
  have hps : (∑' X, Auxiliary1034.prob L β X) = 1 := by
    have h := Auxiliary170.prob_eval hb (fun _ => 1)
    simpa only [mul_one, Auxiliary265.volumeBiased_one hb] using h.symm
  have hshape (i : Fin G.n) (hi : G.odd i = false)
      (f : Finset Auxiliary170.Site → ℝ≥0∞) (hf : ∀ A, f A ≤ 1)
      (hs : ∀ A (t : Auxiliary170.Site), f (t +ᵥ A) = f A) (B' : ℝ) (hB' : 0 ≤ B')
      (hmean : (∑' X, Auxiliary1034.prob L β X * f X.val) ≤ ENNReal.ofReal B') :
      M₀ (fun _ A _ => f (A i)) ≤ Ct * (B'+err) := by
    have hie : i = Auxiliary170.even (Auxiliary170.half i) := (Auxiliary1034.site_parity i).resolve_right fun h => by
      have hodd : G.odd (Auxiliary170.odd (Auxiliary170.half i)) = true := by simp [G, g, ContactGraph.cycle, Auxiliary170.odd]
      exact Bool.false_ne_true (hi.symm.trans ((congrArg G.odd h).trans hodd))
    let j := Auxiliary170.half i
    have hm := (htrace j f hf hs).trans
      (mul_le_mul_right (add_le_add hmean (le_refl (ENNReal.ofReal err))) _)
    rw [← ENNReal.ofReal_add hB' herr0, ← ENNReal.ofReal_mul hCt.le] at hm
    have hh := aux29_even_site_bound L β hu₀.le j f hm
    simpa only [show i = Auxiliary170.even j from hie, M₀, max_eq_left (by positivity : 0 ≤ Ct * (B'+err))]
      using hh
  have hplain : M₀ (fun _ _ _ => 1) ≤ U := by
    have hh := hshape root hroot (fun _ => 1) (fun _ => le_rfl) (fun _ _ => rfl) 1 zero_le_one
      (by simp only [mul_one, hps, ENNReal.ofReal_one, le_refl])
    calc
      _ ≤ Ct * (1+err) := hh
      _ ≤ Ct * 2 := mul_le_mul_of_nonneg_left (by linarith) hCt.le
      _ ≤ U := by dsimp [U]; nlinarith
  have hCtP : 0 ≤ P := by unfold P; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hrowshift (A : Finset Auxiliary170.Site) (z : Auxiliary170.Site) :
      aux29_row_on L β (z +ᵥ A) = aux29_row_on L β A := by
    by_cases h : A.Nonempty
    · let A' : Auxiliary170.Shape := ⟨A,h⟩
      have hz' : (z +ᵥ A).Nonempty := (Auxiliary1294.sh A' z).property
      have hh : aux29_row_on L β (z +ᵥ A) = Auxiliary1294.row L β (Auxiliary1294.sh A' z) := by
        unfold aux29_row_on
        rw [dite_eq_left hz']
        exact congrArg (Auxiliary1294.row L β) (Subtype.ext rfl)
      rw [hh, shifted_row hL hb hsum hprod A' z]
      unfold aux29_row_on
      rw [dite_eq_left h]
    · have he' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he', aux29_row_on]
  change M₀ fcycle ≤ (U+P) * (Real.sqrt aF + err)
  refine optimize hpath0 herr0 hU hCtP ((hmon (fun _ _ _ => le_rfl) hfcycle1).trans hplain) ?_
  intro b hb'
  let fe (S : Finset Auxiliary170.Site) := if ENNReal.ofReal b < aux29_row_on L β S then (1 : ℝ≥0∞) else 0
  let e₀ := embed (pRoot u)
  let e₁ := embed (Fin.last (2*u))
  have he₀ : G.odd e₀ = false := by
    change G.odd (vertexEquiv u d start (.inl (pRoot u))) = false
    erw [start_relative u d start]
    exact hstart
  have he₁ : G.odd e₁ = false := (odd_vertexLeft u d start hstart _).trans (by
    simp [Auxiliary2984.AlternatingCycleLocalPathTestBound.p, ContactGraph.path])
  have hfe : ∀ S, fe S ≤ 1 := by intro S; unfold fe; split <;> simp
  have hfeshift : ∀ S (z : Auxiliary170.Site), fe (z +ᵥ S) = fe S := by intro S z; simp [fe, hrowshift]
  have hmean : (∑' X, Auxiliary1034.prob L β X * fe X.val) ≤ ENNReal.ofReal (R / b^2) := by
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hb')]
    have he' (X : Auxiliary170.Shape) : fe X.val = if ENNReal.ofReal b < Auxiliary1294.row L β X then 1 else 0 := by
      unfold fe aux29_row_on
      rw [dite_eq_left X.property]
    simp_rw [he']
    exact row_tail (Auxiliary1034.prob L β) (Auxiliary1294.row L β) hb' hrow
  have hbad₀ := hshape e₀ he₀ fe hfe hfeshift (R/b^2) (by positivity) hmean
  have hbad₁ := hshape e₁ he₁ fe hfe hfeshift (R/b^2) (by positivity) hmean
  let GG : Auxiliary1292.Test G := fun η A ℓ => if aux29_good L β u b (A ∘ embed) then fcycle η A ℓ else 0
  let B₀ : Auxiliary1292.Test G := fun η A ℓ => if ENNReal.ofReal b < aux29_row_on L β (A e₀) then fcycle η A ℓ else 0
  let B₁ : Auxiliary1292.Test G := fun η A ℓ =>
    if aux29_row_on L β (A e₀) ≤ ENNReal.ofReal b ∧ ENNReal.ofReal b < aux29_row_on L β (A e₁) then
      fcycle η A ℓ else 0
  have hGGm (A : Auxiliary1292.Tup G) (ℓ : Auxiliary1292.Lab G) : Measurable (fun η => GG η A ℓ) := by
    unfold GG
    split_ifs
    · exact hfcyclem _ _
    · exact measurable_const
  have hB₀m (A : Auxiliary1292.Tup G) (ℓ : Auxiliary1292.Lab G) : Measurable (fun η => B₀ η A ℓ) := by
    unfold B₀
    split_ifs
    · exact hfcyclem _ _
    · exact measurable_const
  have hpart : fcycle = fun η A ℓ => GG η A ℓ + (B₀ η A ℓ + B₁ η A ℓ) := by
    funext η A ℓ
    have hg : aux29_good L β u b (A ∘ embed) ↔
        aux29_row_on L β (A e₀) ≤ ENNReal.ofReal b ∧ aux29_row_on L β (A e₁) ≤ ENNReal.ofReal b := Iff.rfl
    by_cases h0 : aux29_row_on L β (A e₀) ≤ ENNReal.ofReal b <;>
      by_cases h1 : aux29_row_on L β (A e₁) ≤ ENNReal.ofReal b <;>
        simp only [GG, B₀, B₁, hg, h0, h1, lt_iff_not_ge, not_true_eq_false, not_false_eq_true,
          and_true, and_false, ite_true, ite_false, add_zero, zero_add]
  have hpieces : M₀ fcycle ≤ M₀ GG + (M₀ B₀ + M₀ B₁) := by
    rw [hpart]
    exact (Auxiliary1292.mass_add L β G root _ GG _ hGGm hu₀.le).trans
      (add_le_add (le_refl _) (Auxiliary1292.mass_add L β G root _ B₀ B₁ hB₀m hu₀.le))
  have hbad₀' : M₀ B₀ ≤ Ct * (R/b^2+err) :=
    (hmon (fun _ A _ => hfe (A e₀)) (fun η A ℓ => by
      unfold B₀ fe
      split_ifs
      · exact hfcycle1 _ _ _
      · exact le_rfl)).trans hbad₀
  have hbad₁' : M₀ B₁ ≤ Ct * (R/b^2+err) :=
    (hmon (fun _ A _ => hfe (A e₁)) (fun η A ℓ => by
      by_cases h : ENNReal.ofReal b < aux29_row_on L β (A e₁)
      · simp only [fe, B₁, h, and_true, ite_true]
        split_ifs
        · exact hfcycle1 _ _ _
        · exact zero_le
      · simp [B₁, fe, h])).trans hbad₁
  have hGG : M₀ GG ≤ P*b^2*aF := by
    let Fgood := fun η A ℓ => if aux29_good L β u b A then F η A ℓ else 0
    have hgFm (A : Auxiliary1292.Tup Pgraph) (ℓ : Auxiliary1292.Lab Pgraph) : Measurable fun η => Fgood η A ℓ := by
      unfold Fgood; split_ifs
      · exact hFm _ _
      · exact measurable_const
    have hgshift (z : Auxiliary170.Site) (η : (i : {i : Fin (2*u+1) // Pgraph.odd i = true}) → Bond → Bool)
        (A : Auxiliary1292.Tup Pgraph) (ℓ : Auxiliary1292.Lab Pgraph) :
        Fgood η A ℓ =
          Fgood (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
            (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) := by
      have hgood : aux29_good L β u b (fun i => (A i).image (· + z)) =
          aux29_good L β u b A := by
        simp only [aux29_good, Auxiliary170.image_eq_vadd, hrowshift]
      unfold Fgood
      by_cases hh : aux29_good L β u b A
      · have hh' : aux29_good L β u b (fun i => (A i).image (· + z)) := hgood.symm ▸ hh
        erw [ite_eq_left hh, ite_eq_left hh']
        exact hFshift z η A ℓ
      · have hh' : ¬ aux29_good L β u b (fun i => (A i).image (· + z)) := hgood.symm ▸ hh
        erw [ite_eq_right hh, ite_eq_right hh']
    have heroot : M₀ GG = Auxiliary1292.mass L β G start (fun _ => 0) GG :=
      local_test_reroot L β G Pgraph hic root start _ embed edge Fgood hgshift hgFm
    rw [heroot]
    exact aux29_good_piece hL hb hχ hz hξ hx he u d start hstart fpath hfpathm hfpath1 hDp.le hb'
      hsum hprod hcoeff
  have hBsum : 2 * (Ct * (R/b^2+err)) ≤ U/b^2 + U*err := by
    have heq : 2 * (Ct * (R/b^2+err)) = (2*Ct*R)/b^2+(2*Ct)*err := by ring
    rw [heq]
    refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity))
      (mul_le_mul_of_nonneg_right ?_ herr0)
    · dsimp [U]; nlinarith
    · dsimp [U]; nlinarith [mul_nonneg hCt.le hR.le]
  linarith

private theorem aux29_marked_local_test {k : ℕ} [NeZero k] {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < flowLambda L β) (hx1 : flowLambda L β ≤ 1) (hz : 0 < zetaReal L β)
    {ν : ℝ} (hν : 0 < ν) (a : Fin (2*k) → ℕ) (ha₄ : ∑ i, a i ≤ 4)
    (fcycle : Auxiliary1292.Test (ContactGraph.cycle k)) (hfcycle1 : ∀ η A ℓ, fcycle η A ℓ ≤ 1)
    (hfcyclem : ∀ A ℓ, Measurable fun η => fcycle η A ℓ)
    {B Ttail : ℝ} (hbound : Auxiliary1292.mass L β (ContactGraph.cycle k) (Auxiliary170.even 0)
      (fun _ => 0) fcycle ≤ B)
    (htail : exposureIe L β (ContactGraph.cycle k) (Auxiliary170.even 0) a
      (fun _ A _ _ => 1 - capInd L β a (flowLambda L β ^ (-ν)) A) ≤ Ttail * flowLambda L β) :
    Auxiliary1292.mass L β (ContactGraph.cycle k) (Auxiliary170.even 0) a fcycle ≤
      flowLambda L β ^ (-4*ν) * B + Ttail * flowLambda L β := by
  classical
  let g := ContactGraph.cycle k
  let root : Fin g.n := Auxiliary170.even (0 : Fin k)
  let lam := flowLambda L β
  let M₀ := Auxiliary1292.mass L β g root (fun _ => 0)
  have hic : Auxiliary1292.Incident g := fun i => ⟨i, Or.inl rfl⟩
  have hcyc : (∃ n, g = ContactGraph.cycle n) ∨ (∃ n c, g = ContactGraph.path n c) :=
    Or.inl ⟨k,rfl⟩
  have hroot : g.odd root = false := rfl
  have hu₀ : 0 < exposureUnit L β g (fun _ => 0) := Auxiliary1034.denom_pos hL hb hx _
  have hua : 0 < exposureUnit L β g a := Auxiliary1034.denom_pos hL hb hx _
  have hraw (a : Fin g.n → ℕ) := Auxiliary1292.raw_lt hb hroot hic hcyc a
  change Auxiliary1292.mass L β g root a fcycle ≤ _
  let cap := lam ^ (-ν)
  let fc : Auxiliary1292.Test g := fun η A ℓ => capInd L β a cap A * fcycle η A ℓ
  let ft : Auxiliary1292.Test g := fun _ A _ => 1 - capInd L β a cap A
  let ftF : Auxiliary1292.Test g := fun η A ℓ => (1 - capInd L β a cap A) * fcycle η A ℓ
  have hcap (A : Auxiliary1292.Tup g) : capInd L β a cap A ≤ 1 :=
    Finset.prod_le_one fun i _ => by split <;> simp
  have hpart : fcycle = fun η A ℓ => fc η A ℓ + ftF η A ℓ := by
    funext η A ℓ
    simp only [fc, ftF, ← add_mul, add_tsub_cancel_of_le (hcap A), one_mul]
  have hfc (A : Auxiliary1292.Tup g) (ℓ : Auxiliary1292.Lab g) : Measurable fun η => fc η A ℓ :=
    measurable_const.mul (hfcyclem A ℓ)
  have hcp := exposureIe_cap L β g root a cap (Real.rpow_nonneg hx.le _) hz hu₀.le fcycle
    ((lt_of_le_of_lt (Auxiliary164.exposure_mono L β g root _ _ _ _ _ (fun η A ℓ _ => hfcycle1 η A ℓ)) (hraw _)).ne)
  have hct : Auxiliary1292.mass L β g root a ftF ≤ Auxiliary1292.mass L β g root a ft :=
    Auxiliary1292.mass_mono hb (hraw a) (fun _ _ _ => tsub_le_self) (fun ω ℓ A _ =>
      mul_le_of_le_one_right' (hfcycle1 _ _ _))
  have hcpow : cap ^ (∑ i, a i) ≤ lam ^ (-4*ν) := by
    have hc1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (neg_nonpos.mpr hν.le)
    refine (pow_le_pow_right₀ hc1 ha₄).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    norm_num
    ring
  have hnon : 0 ≤ M₀ fcycle := div_nonneg ENNReal.toReal_nonneg hu₀.le
  have htbound : Auxiliary1292.mass L β g root a ft ≤ Ttail*lam := htail
  rw [hpart]
  refine (Auxiliary1292.mass_add L β g root _ fc ftF hfc hua.le).trans (add_le_add ?_ (hct.trans htbound))
  exact hcp.trans (mul_le_mul hcpow hbound hnon (Real.rpow_nonneg hx.le _))

/-- Average local volume labels and independent auxiliary randomness conditionally on the local
shapes, contact labels and odd configurations. The resulting bounded test is the one evaluated on
both graphs.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation.
The test `F` carries the invariance premise under a common shift of the odd configurations, all
local sets and both ends of every contact label, since the bracket is a translation-invariant
per-site average and the absolute-coordinate test `1⟨0 ∉ A₀⟩` is a counterexample. -/
theorem alternating_cycle_local_path_test_bound_alt_of_inputs
    (h_alternating_volume_block_hilbert_schmidt : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (a b c : ℕ) (r : ℕ), 18 ≤ r → Even r →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ b
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ b)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * a) * z C ^ (2 * b))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * a)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ a * block θ f test A C * (Z C : ℂ) ^ c‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C₀ * G ^ (-(3 : ℤ))))
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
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
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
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
          let bound := ENNReal.ofReal C₀ * ((∑' A, prob A * f A) + ENNReal.ofReal
            (flowLambda L β ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound))
    (h_long_alternating_run_row_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ n : ℕ, 448 ≤ n → ∃ Cn > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let χ := chiReal L β
        let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
            (normBlock A C : ℂ)
        let block := fun θ A C => ∑' z, term θ A C z
        let productTerm := fun θ (H : Sh → Sh → ℂ) A C S =>
          ((prob S).toReal : ℂ) * H A S * block θ S C
        let append := fun θ (H : Sh → Sh → ℂ) A C => ∑' S, productTerm θ H A C S
        let power := fun θ (j : ℕ) => (append θ)^[j] (block θ)
        let F := fun A => (∑' S, prob S * ‖power 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ θ j A C, Summable (productTerm θ (power θ j) A C)) ∧
        (∑' A, prob A * F A ^ 2) ≤ ENNReal.ofReal C ∧
        (∀ A, F A ≤ ENNReal.ofReal (C / G ^ 2)) ∧
        ∀ (A C' : Sh) (z : Fin 6 → ℤ),
          let invTerm := fun θ => power θ (n - 1) A C' * conj (mFourier z θ)
          Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L β ^ 6) *
              ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal Cn * F A * F C')
    (k q : ℕ) (hq : Even q) (hk : max 1424 (q + 896) ≤ 2 * k) (ν : ℝ) (hν : 0 < ν) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        ∀ start : Fin g.n, g.odd start = false →
        let p := ContactGraph.path q false
        let pRoot : Fin p.n := ⟨0, Nat.zero_lt_succ q⟩
        let embed := fun (i : Fin p.n) =>
          (⟨(start.val + i.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin g.n)
        let edge := fun (e : Fin p.m) =>
          (⟨(start.val + e.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin g.m)
        ∀ F : ((i : {i : Fin p.n // p.odd i = true}) → Bond → Bool) →
            (Fin p.n → Finset (Fin 6 → ℤ)) → (Fin p.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞,
          (∀ η A ℓ, F η A ℓ ≤ 1) →
          (∀ A ℓ, Measurable fun η => F η A ℓ) →
          (∀ (z : Fin 6 → ℤ) η A ℓ, F η A ℓ =
            F (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
              (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))) →
        let internal := fun (A : Finset (Fin 6 → ℤ)) (η : Bond → Bool) (e : Bond) =>
          if ∀ x ∈ e.val, x ∈ A then η e else false
        let aF := exposureIe L β p pRoot (markVector [pRoot, Fin.last q])
          (fun η A ℓ _ => F (fun i => internal (A i) (η i)) A ℓ)
        exposureIe L β g root a (fun η A ℓ _ =>
          F (fun i => internal (A (embed i)) (η (embed i))) (A ∘ embed) (ℓ ∘ edge)) ≤
          C * (lam + lam ^ (-4 * ν) * (Real.sqrt aF + lam ^ (2e-6 : ℝ))) := by
  classical
  obtain ⟨u, hu⟩ := hq
  have hq' : q = 2*u := by omega
  clear hu
  subst q
  obtain ⟨d, hk'⟩ : ∃ d : ℕ, k = u+(d+1) := ⟨k-u-1, by omega⟩
  subst k
  let k := u+(d+1)
  have hd : 448 ≤ d+1 := by omega
  let : NeZero k := ⟨by dsimp [k]; omega⟩
  obtain ⟨Q, hQ⟩ := exists_nat_ge ((2*(k:ℝ)+1)/ν)
  obtain ⟨tt, htt, htrace⟩ := h_alternating_marked_trace_profiles k inferInstance
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨tr, htr, hrun⟩ := h_long_alternating_run_row_bounds
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t₀, ht₀, hhs⟩ := h_alternating_volume_block_hilbert_schmidt
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  let τ₀ := min t₀ (min tt tr)
  refine ⟨τ₀, by unfold τ₀; positivity, ?_⟩
  intro τ hτ hτ₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst h1p
  simp only [τ₀, le_min_iff] at hτ₀
  obtain ⟨hτ₀, hτt, hτr⟩ := hτ₀
  have hh₀ := hhs τ hτ hτ₀
  have hh₁ := hh₀
  have hh₂ := hh₀
  obtain ⟨A, hA, N₀, h₀⟩ := hh₀ 0 0 0 18 le_rfl (by decide) Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, N₁, h₁⟩ := hh₁ (Q+4) 0 0 18 le_rfl (by decide) Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨D, hD, N₂, h₂⟩ := hh₂ 0 (Q+4) 0 18 le_rfl (by decide) Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Ct, hCt, Nt, ht⟩ := htrace τ hτ hτt Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst h1p
  obtain ⟨R, hR, hR'⟩ := hrun τ hτ hτr Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨D₀, hD₀, Nr, hr⟩ := hR' 448 le_rfl
  obtain ⟨Dp, hDp, Np, hp⟩ := hR' (d+1) hd
  obtain ⟨c,hc,_,_,_,_,_,_,Nw,Hw⟩ := stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Nj,Hj⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  let E := Real.sqrt ((A+B+D)*c⁻¹^3)
  let Ttail := (2*k : ℕ) * (E^(k-448) * (D₀ * R / continuumC4))
  let U := 2*Ct*(R+1)
  let P := Dp / continuumC4
  refine ⟨Ttail+U+P, by dsimp [Ttail,U,P,E]; positivity, 1+N₀+N₁+N₂+Nt+Nr+Np+Nw+Nj, ?_⟩
  intro L hL T H β hb htime hstop lam g root a ha ha₂ ha₄ start hstart p pRoot' embed edge F hF1 hFm hFshift internal aF
  have hL' : 1 ≤ L := by omega
  obtain ⟨hhalf, hxx⟩ := Auxiliary269.lambda_le_of_stopped hL' H.1 hb htime hstop
  obtain ⟨hχ, hx, hξ, he⟩ := Auxiliary269.stopped_facts hL' hb hhalf
  have hx1 := hxx.trans (Hj L (by omega) hL')
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hmid : entryS0 L / 2 ≤ flowTime L β := by
    have h0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
    linarith
  have hwin := (Hw L (by omega) T H.1).2.2 β hb hmid hstop
  have hG : c * lam ≤ flowG L β := by
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans hwin.2.2.2.1
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (0.287:ℝ) ≤ 1)
  have hrun₀ := hr L (by omega) T H β hb htime hstop
  have hrunp := hp L (by omega) T H β hb htime hstop
  have hrow : (∑' X, Auxiliary1034.prob L β X * Auxiliary1294.row L β X ^ 2) ≤ ENNReal.ofReal R := hrun₀.2.2.1
  have hspace₀ : Auxiliary1294.spatial L β 447 (ENNReal.ofReal (D₀ / corrLength L β ^ 6)) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hξ 6)]
    exact Auxiliary1294.space_bound hL' hb hξ hrun₀.1 hrun₀.2.1 _ _ (fun X Y z => (hrun₀.2.2.2.2 X Y z).2)
  have hBounds (u v : ℕ) (C' : ℝ) (hC' : 0 ≤ C') (hC : C' ≤ A+B+D)
      (h : ∀ θ, (∀ X Y, Summable (Auxiliary1034.term L β θ v (fun _ => 1) X Y)) ∧
        Auxiliary1034.energy L β (Auxiliary1034.kernel L β u v (fun _ => 1) θ) ≤
          ENNReal.ofReal (C' * flowG L β ^ (-(3 : ℤ)))) :
      Auxiliary1034.Bounds L β u v (E * lam ^ (-2 : ℝ)) :=
    ⟨(h 0).1, fun θ => (h θ).2.trans (ENNReal.ofReal_le_ofReal (Z6.energy_scale hC' hC hc hx hx1 hG))⟩
  have hb₀ : Auxiliary1034.Bounds L β 0 0 (E * lam ^ (-2 : ℝ)) := by
    apply hBounds 0 0 A hA.le (by linarith)
    intro θ
    have m := (h₀ L (by omega) T H β hb htime hstop).2 θ (fun _ => 1) (fun _ => le_rfl)
    exact ⟨fun X Y => (m.1 X Y).1, by simpa only [Auxiliary1034.energy, Auxiliary1034.kernel, Auxiliary1034.term,
      pow_zero, mul_one] using m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
  have hb₁ : Auxiliary1034.Bounds L β (Q+4) 0 (E * lam ^ (-2 : ℝ)) := by
    apply hBounds (Q+4) 0 B hB.le (by linarith)
    intro θ
    have m := (h₁ L (by omega) T H β hb htime hstop).2 θ (fun _ => 1) (fun _ => le_rfl)
    exact ⟨fun X Y => (m.1 X Y).1, by simpa only [Auxiliary1034.energy, Auxiliary1034.kernel, Auxiliary1034.term,
      pow_zero, mul_one] using m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
  have hb₂ : Auxiliary1034.Bounds L β 0 (Q+4) (E * lam ^ (-2 : ℝ)) := by
    apply hBounds 0 (Q+4) D hD.le (by linarith)
    intro θ
    have m := (h₂ L (by omega) T H β hb htime hstop).2 θ (fun _ => 1) (fun _ => le_rfl)
    exact ⟨fun X Y => (m.1 X Y).1, by simpa only [Auxiliary1034.energy, Auxiliary1034.kernel, Auxiliary1034.term,
      pow_zero, one_mul, mul_one] using m.2.1.trans (m.2.2.1.trans m.2.2.2)⟩
  have htail := aux29_volume_tail hL' hb hx hx1 hν (by positivity : 0 ≤ E^(k-448) * (D₀ * R / continuumC4)) Q
    (aux29_high_moment (by omega : 450 ≤ k) hL' hb (Real.sqrt_nonneg _) hD₀.le hR.le hx hx1 hχ hz hξ he
      hspace₀ hrow hν hQ hb₀ hb₁ hb₂) a ha₄
  have htrace' := (ht L (by omega) T H β hb htime hstop).2 (by omega)
  let err := lam ^ (2e-6 : ℝ)
  have herr0 : 0 ≤ err := Real.rpow_nonneg hx.le _
  have herr1 : err ≤ 1 := Real.rpow_le_one hx.le hx1 (by norm_num)
  have htraceN (j : Fin k) (f : Finset Auxiliary170.Site → ℝ≥0∞)
      (hf : ∀ A, f A ≤ 1) (hs : ∀ A (z : Auxiliary170.Site), f (z +ᵥ A) = f A) :
      Auxiliary1034.normalizedMass L β (fun A => f (A (Auxiliary170.even j))) ≤
        ENNReal.ofReal Ct * ((∑' X, Auxiliary1034.prob L β X * f X.val) + ENNReal.ofReal err) := by
    rw [← aux29_even_site_normalized L β j f]
    have hh := (htrace' j f hf hs).1
    let G := ContactGraph.cycle k
    let frow (i : Fin (2*k)) := if G.odd i then fun _ => (1 : ℝ≥0∞)
      else if Auxiliary170.half i = j then f else fun _ => 1
    change Auxiliary170.raw L β (fun _ => 0) frow (fun _ _ => 1) / Auxiliary1034.units L β k ≤ _
    let w (A : Auxiliary170.Tuple k) := ∏ i : Fin (2*k),
      if G.odd i then (1 : ℝ≥0∞) else if Auxiliary170.half i = j then f (A i) else 1
    have hraw : Auxiliary170.raw L β (fun _ => 0) frow (fun _ _ => 1) =
        Auxiliary1034.total L β (fun _ => 0) w := by
      unfold Auxiliary170.raw Auxiliary1034.total
      apply congrArg (exposureSum L β G (Auxiliary170.even 0) _ _ (fun _ => 0))
      funext η A l _
      apply Finset.prod_congr rfl
      intro i _
      unfold Auxiliary170.rowTest frow
      by_cases hi : G.odd i = true
      · erw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
        simp
      · erw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, mul_one]
        by_cases hj : Auxiliary170.half i = j
        · rw [ite_eq_left hj, ite_eq_left hj]
        · rw [ite_eq_right hj, ite_eq_right hj]
    rw [hraw]
    simp only [Auxiliary1034.total, Auxiliary170.rowLaw, Auxiliary170.effective, ENNReal.coe_one, mul_one, ite_apply,
      G, w, ContactGraph.cycle, Auxiliary170.even, Auxiliary170.half, Auxiliary1034.units, Auxiliary1034.prob, Auxiliary170.Shape,
      Fin.val_zero, Nat.mul_zero, err, lam] at hh ⊢
    convert hh using 2
    norm_num
    congr 1
  let fpath : Auxiliary1292.Test p := fun η A ℓ => F (fun i => internal (A i) (η i)) A ℓ
  let fcycle : Auxiliary1292.Test g := fun η A ℓ => fpath (fun j => η (embed j)) (A ∘ embed) (ℓ ∘ edge)
  have hfcyclem (A : Auxiliary1292.Tup g) (ℓ : Auxiliary1292.Lab g) : Measurable fun η => fcycle η A ℓ := by
    change Measurable ((fun η => F η (A ∘ embed) (ℓ ∘ edge)) ∘
      fun (η : Auxiliary1292.Eff g) i => internal (A (embed i)) (η (embed i)))
    exact (hFm _ _).comp (measurable_pi_iff.mpr fun i =>
      (measurable_internalW (A (embed i))).comp (measurable_pi_apply (embed i)))
  have hbound : Auxiliary1292.mass L β g root (fun _ => 0) fcycle ≤ (U+P)*(Real.sqrt aF+err) := by
    change (Fin (2*u+1) → Fin (2*k)) at embed
    change (Fin (2*u) → Fin (2*k)) at edge
    change (((i : {i : Fin (2*u+1) // (Auxiliary2984.AlternatingCycleLocalPathTestBound.p u).odd i = true}) →
      Bond → Bool) → (Fin (2*u+1) → Finset Auxiliary170.Site) →
      (Fin (2*u) → Auxiliary170.Site × Auxiliary170.Site) → ℝ≥0∞) at F
    have hemb : embed = fun i : Fin (2*u+1) => vertexEquiv u d start (.inl i) :=
      funext fun i => Fin.ext (val_vertexLeft u d start i).symm
    have hedge : edge = fun i : Fin (2*u) => edgeEquiv u d start (.inl i) :=
      funext fun i => Fin.ext (val_edgeLeft u d start i).symm
    change exposureIe L β g root (fun _ => 0)
      (fun η A ℓ _ => F (fun i => internal (A (embed i)) (η (embed i))) (A ∘ embed) (ℓ ∘ edge)) ≤ _
    erw [hemb, hedge]
    exact aux29_unmarked_local_test hL' hb hχ hz hξ hx he u d start hstart hCt hR hDp herr0 herr1
      hrunp.1 hrunp.2.1 (fun X Y z => by simpa only [Nat.add_sub_cancel] using (hrunp.2.2.2.2 X Y z).2)
      hrow htraceN F hF1 hFm hFshift
  have hsum := aux29_marked_local_test hL' hb hx hx1 hz hν a ha₄ fcycle (fun _ _ _ => hF1 _ _ _) hfcyclem hbound htail
  change Auxiliary1292.mass L β g root a fcycle ≤ _
  refine hsum.trans ?_
  have ht0 : 0 ≤ Ttail := by unfold Ttail E; positivity
  have hpos : 0 ≤ lam ^ (-4*ν) * (Real.sqrt aF + err) := by positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hCtP : 0 ≤ P := by unfold P; positivity
  change lam ^ (-4*ν) * ((U+P)*(Real.sqrt aF + err)) + Ttail*lam ≤
    (Ttail+U+P) * (lam + lam ^ (-4*ν) * (Real.sqrt aF + err))
  have ha' : Ttail * lam ≤ (Ttail+U+P) * lam :=
    mul_le_mul_of_nonneg_right (by linarith) hx.le
  have hb' : (U+P) * (lam ^ (-4*ν) * (Real.sqrt aF + err)) ≤
      (Ttail+U+P) * (lam ^ (-4*ν) * (Real.sqrt aF + err)) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  calc
    _ = Ttail * lam + (U+P) * (lam ^ (-4*ν) * (Real.sqrt aF + err)) := by ring
    _ ≤ _ := (add_le_add ha' hb').trans_eq (by ring)

end Z6
