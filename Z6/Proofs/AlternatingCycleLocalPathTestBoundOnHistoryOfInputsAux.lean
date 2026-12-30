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
public import Z6.Defs.Sec8
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux3
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux4
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux5
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux8
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux9
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux7
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMass
public import Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
public import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CutoffCyclePositiveSandwichAux2

/-! Their hypotheses are pointwise in `L` and `β` and contain no entry history. -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary2984.AlternatingCycleLocalPathTestBound

namespace Auxiliary2703
noncomputable section

private theorem unmarked_local_test {L : ℕ} {β : ℝ≥0}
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

private theorem marked_local_test {k : ℕ} [NeZero k] {L : ℕ} {β : ℝ≥0}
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

abbrev wave (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A C : Auxiliary170.Shape) (z : Auxiliary170.Site) :=
  mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
    ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)

abbrev block (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A C : Auxiliary170.Shape) :=
  ∑' z, wave L β θ A C z

abbrev step (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (H : Auxiliary170.Shape → Auxiliary170.Shape → ℂ)
    (A C B : Auxiliary170.Shape) :=
  ((Auxiliary1034.prob L β B).toReal : ℂ) * H A B * block L β θ B C

abbrev power (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (n : ℕ) :=
  (fun H A C => ∑' B, step L β θ H A C B)^[n] (block L β θ)

abbrev row (L : ℕ) (β : ℝ≥0) (A : Auxiliary170.Shape) :=
  (∑' S, Auxiliary1034.prob L β S * ‖power L β 0 47 A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- The constant of the local path test bound in terms of the constants of the three inputs. -/
def localConst (c A B D D₀ R Ct Dp : ℝ) (k : ℕ) : ℝ :=
  ((2 * k : ℕ) : ℝ) * (Real.sqrt ((A + B + D) * c⁻¹ ^ 3) ^ (k - 448) * (D₀ * R / continuumC4)) +
    2 * Ct * (R + 1) + Dp / continuumC4

theorem localConst_pos {c A B D D₀ R Ct Dp : ℝ} {k : ℕ} (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (hD₀ : 0 < D₀) (hR : 0 < R) (hCt : 0 < Ct) (hDp : 0 < Dp) (hk : 0 < k) :
    0 < localConst c A B D D₀ R Ct Dp k := by
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  unfold localConst
  positivity

/-- Pointwise local path test bound at one parameter of the history window. -/
theorem local_test_core {L : ℕ} {β : ℝ≥0} (hL' : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hχ : 0 < chiReal L β) (hx : 0 < flowLambda L β) (hξ : 0 < corrLength L β)
    (he : flowLambda L β =
      continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)))
    (hx1 : flowLambda L β ≤ 1) (hz : 0 < zetaReal L β)
    {c : ℝ} (hc : 0 < c) (hG : c * flowLambda L β ≤ flowG L β)
    (u d : ℕ) (hk450 : 450 ≤ u + (d + 1)) {ν : ℝ} (hν : 0 < ν)
    (Q : ℕ) (hQ : (2 * ((u + (d + 1) : ℕ) : ℝ) + 1) / ν ≤ Q)
    {A B D D₀ R Ct Dp err : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hD₀ : 0 < D₀)
    (hR : 0 < R) (hCt : 0 < Ct) (hDp : 0 < Dp) (herr0 : 0 ≤ err) (herr1 : err ≤ 1)
    (h₀ : ∀ θ, (∀ X Y, Summable (Auxiliary1034.term L β θ 0 (fun _ => 1) X Y)) ∧
        Auxiliary1034.energy L β (Auxiliary1034.kernel L β 0 0 (fun _ => 1) θ) ≤
          ENNReal.ofReal (A * flowG L β ^ (-(3 : ℤ))))
    (h₁ : ∀ θ, (∀ X Y, Summable (Auxiliary1034.term L β θ 0 (fun _ => 1) X Y)) ∧
        Auxiliary1034.energy L β (Auxiliary1034.kernel L β (Q + 4) 0 (fun _ => 1) θ) ≤
          ENNReal.ofReal (B * flowG L β ^ (-(3 : ℤ))))
    (h₂ : ∀ θ, (∀ X Y, Summable (Auxiliary1034.term L β θ (Q + 4) (fun _ => 1) X Y)) ∧
        Auxiliary1034.energy L β (Auxiliary1034.kernel L β 0 (Q + 4) (fun _ => 1) θ) ≤
          ENNReal.ofReal (D * flowG L β ^ (-(3 : ℤ))))
    (hs₀ : ∀ θ X Y, Summable (wave L β θ X Y))
    (hp₀ : ∀ θ j X Y, Summable (step L β θ (power L β θ j) X Y))
    (hf₀ : ∀ X Y z, ENNReal.ofReal (corrLength L β ^ 6) *
      ‖∫ θ, power L β θ 447 X Y * conj (mFourier z θ)‖ₑ ≤
        ENNReal.ofReal D₀ * row L β X * row L β Y)
    (hrow : (∑' X, Auxiliary1034.prob L β X * row L β X ^ 2) ≤ ENNReal.ofReal R)
    (hfp : ∀ X Y z, ENNReal.ofReal (corrLength L β ^ 6) *
      ‖∫ θ, power L β θ d X Y * conj (mFourier z θ)‖ₑ ≤
        ENNReal.ofReal Dp * row L β X * row L β Y)
    (htrace' : ∀ (l : Fin (u + (d + 1))) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞),
      (∀ A, f A ≤ 1) → (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let graph := ContactGraph.cycle (u + (d + 1))
        let root : Fin (2 * (u + (d + 1))) := ⟨0, by omega⟩
        let half := fun i : Fin (2 * (u + (d + 1))) => (⟨i.val / 2, by omega⟩ : Fin (u + (d + 1)))
        let mass := fun (fe fo : Fin (u + (d + 1)) → Finset (Fin 6 → ℤ) → ℝ≥0∞)
            (test : Fin (u + (d + 1)) → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * (u + (d + 1)))).symm i)).2
                (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let test := fun j => if j = l then f else fun _ => 1
        let bound := ENNReal.ofReal Ct * ((∑' A, prob A * f A) + ENNReal.ofReal err)
        mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
          mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound) :
    let lam := flowLambda L β
    let g := ContactGraph.cycle (u + (d + 1))
    let root : Fin g.n := ⟨0, by change 0 < 2 * (u + (d + 1)); omega⟩
    ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
    ∀ start : Fin g.n, g.odd start = false →
    let p := ContactGraph.path (2 * u) false
    let pRoot : Fin p.n := ⟨0, Nat.zero_lt_succ (2 * u)⟩
    let embed := fun (i : Fin p.n) =>
      (⟨(start.val + i.val) % (2 * (u + (d + 1))), Nat.mod_lt _ (by omega)⟩ : Fin g.n)
    let edge := fun (e : Fin p.m) =>
      (⟨(start.val + e.val) % (2 * (u + (d + 1))), Nat.mod_lt _ (by omega)⟩ : Fin g.m)
    ∀ F : ((i : {i : Fin p.n // p.odd i = true}) → Bond → Bool) →
        (Fin p.n → Finset (Fin 6 → ℤ)) → (Fin p.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞,
      (∀ η A ℓ, F η A ℓ ≤ 1) →
      (∀ A ℓ, Measurable fun η => F η A ℓ) →
      (∀ (z : Fin 6 → ℤ) η A ℓ, F η A ℓ =
        F (fun i => shiftConfig z (η i)) (fun i => (A i).image (· + z))
          (fun e => ((ℓ e).1 + z, (ℓ e).2 + z))) →
    let internal := fun (A : Finset (Fin 6 → ℤ)) (η : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.val, x ∈ A then η e else false
    let aF := exposureIe L β p pRoot (markVector [pRoot, Fin.last (2 * u)])
      (fun η A ℓ _ => F (fun i => internal (A i) (η i)) A ℓ)
    exposureIe L β g root a (fun η A ℓ _ =>
      F (fun i => internal (A (embed i)) (η (embed i))) (A ∘ embed) (ℓ ∘ edge)) ≤
      localConst c A B D D₀ R Ct Dp (u + (d + 1)) *
        (lam + lam ^ (-4 * ν) * (Real.sqrt aF + err)) := by
  classical
  have : NeZero (u + (d + 1)) := ⟨by omega⟩
  set k := u + (d + 1) with hkdef
  intro lam g root a ha ha₂ ha₄ start hstart p pRoot' embed edge F hF1 hFm hFshift internal aF
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  let E := Real.sqrt ((A+B+D)*c⁻¹^3)
  let Ttail := (2*k : ℕ) * (E^(k-448) * (D₀ * R / continuumC4))
  let U := 2*Ct*(R+1)
  let P := Dp / continuumC4
  have hspace₀ : Auxiliary1294.spatial L β 447 (ENNReal.ofReal (D₀ / corrLength L β ^ 6)) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hξ 6)]
    exact Auxiliary1294.space_bound hL' hb hξ hs₀ hp₀ _ _ hf₀
  have hBounds (u' v : ℕ) (C' : ℝ) (hC' : 0 ≤ C') (hC : C' ≤ A+B+D)
      (h : ∀ θ, (∀ X Y, Summable (Auxiliary1034.term L β θ v (fun _ => 1) X Y)) ∧
        Auxiliary1034.energy L β (Auxiliary1034.kernel L β u' v (fun _ => 1) θ) ≤
          ENNReal.ofReal (C' * flowG L β ^ (-(3 : ℤ)))) :
      Auxiliary1034.Bounds L β u' v (E * lam ^ (-2 : ℝ)) :=
    ⟨(h 0).1, fun θ => (h θ).2.trans (ENNReal.ofReal_le_ofReal (Z6.energy_scale hC' hC hc hx hx1 hG))⟩
  have hb₀ : Auxiliary1034.Bounds L β 0 0 (E * lam ^ (-2 : ℝ)) := hBounds 0 0 A hA.le (by linarith) h₀
  have hb₁ : Auxiliary1034.Bounds L β (Q+4) 0 (E * lam ^ (-2 : ℝ)) :=
    hBounds (Q+4) 0 B hB.le (by linarith) h₁
  have hb₂ : Auxiliary1034.Bounds L β 0 (Q+4) (E * lam ^ (-2 : ℝ)) :=
    hBounds 0 (Q+4) D hD.le (by linarith) h₂
  have htail := aux29_volume_tail hL' hb hx hx1 hν (by positivity : 0 ≤ E^(k-448) * (D₀ * R / continuumC4)) Q
    (aux29_high_moment (by omega : 450 ≤ k) hL' hb (Real.sqrt_nonneg _) hD₀.le hR.le hx hx1 hχ hz hξ he
      hspace₀ hrow hν hQ hb₀ hb₁ hb₂) a ha₄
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
      Fin.val_zero, Nat.mul_zero] at hh ⊢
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
    exact unmarked_local_test hL' hb hχ hz hξ hx he u d start hstart hCt hR hDp herr0 herr1
      hs₀ hp₀ hfp
      hrow htraceN F hF1 hFm hFshift
  have hsum := marked_local_test hL' hb hx hx1 hz hν a ha₄ fcycle (fun _ _ _ => hF1 _ _ _) hfcyclem hbound htail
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

/-- Replacing the flow parameter by the comparable constant `j` changes only the constant. -/
theorem convert_bound {lam j c₀ C₀ ν Cl X err y : ℝ} (hj : 0 < j) (h1 : c₀ * j ≤ lam)
    (h2 : lam ≤ C₀ * j) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hν : 0 < ν) (hX : 0 ≤ X)
    (herr : 0 ≤ err) (hCl : 0 ≤ Cl) (hy : y ≤ Cl * (lam + lam ^ (-4 * ν) * (X + err))) :
    y ≤ Cl * (C₀ + c₀ ^ (-4 * ν)) * (j + j ^ (-4 * ν) * (X + err)) := by
  have hp : lam ^ (-4 * ν) ≤ c₀ ^ (-4 * ν) * j ^ (-4 * ν) := by
    rw [← Real.mul_rpow hc₀.le hj.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ hj) h1 (by linarith)
  have hP : 0 ≤ j ^ (-4 * ν) := Real.rpow_nonneg hj.le _
  have hm1 : 0 ≤ c₀ ^ (-4 * ν) := Real.rpow_nonneg hc₀.le _
  have hY : 0 ≤ X + err := add_nonneg hX herr
  have key : C₀ * j + c₀ ^ (-4 * ν) * j ^ (-4 * ν) * (X + err) ≤
      (C₀ + c₀ ^ (-4 * ν)) * (j + j ^ (-4 * ν) * (X + err)) := by
    nlinarith [mul_nonneg hC₀.le (mul_nonneg hP hY), mul_nonneg hm1 hj.le]
  calc y ≤ Cl * (lam + lam ^ (-4 * ν) * (X + err)) := hy
    _ ≤ Cl * (C₀ * j + c₀ ^ (-4 * ν) * j ^ (-4 * ν) * (X + err)) :=
      mul_le_mul_of_nonneg_left (add_le_add h2 (mul_le_mul_of_nonneg_right hp hY)) hCl
    _ ≤ Cl * ((C₀ + c₀ ^ (-4 * ν)) * (j + j ^ (-4 * ν) * (X + err))) :=
      mul_le_mul_of_nonneg_left key hCl
    _ = _ := by ring

end

end Auxiliary2703

end Z6
