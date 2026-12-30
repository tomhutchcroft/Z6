module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux4
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CappedAlternatingTraceExterior
import all Z6.Proofs.CappedAlternatingTraceExteriorAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import all Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.AlternatingClusterKernel

/-!
# Exterior estimates uniform in both shape weights

Use the Hermitian trace at a higher unmarked rank on the exceptional set.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

open Auxiliary2974.WideBallTraceWordExpansion

open Auxiliary1208 (Freq)
open Auxiliary170 (Shape)
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}

private noncomputable abbrev cutLevel (L : ℕ) (β : ℝ≥0) :=
  ENNReal.ofReal (flowLambda L β ^ (1/100:ℝ))

private noncomputable abbrev radius (L : ℕ) (β : ℝ≥0) :=
  flowLambda L β ^ (-1/28800:ℝ)

private noncomputable abbrev cell (L : ℕ) (β : ℝ≥0) (θ : Freq) (e : Shape → ℂ)
    (o : Finset Site → ℝ≥0∞) (t : ℕ → ℝ≥0) :=
  mask L β (cutLevel L β) e (weightedBlock L β θ o t)

private theorem cell_data (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (h0 : Op L β 0 (ordinaryCut L β 0) 2)
    {e : Shape → ℂ} {o : Finset Site → ℝ≥0∞} {t : ℕ → ℝ≥0} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : ∀ A, ‖e A‖ ≤ x) (ho : ∀ A, o A ≤ ENNReal.ofReal y) (ht : ∀ n, t n ≤ 1)
    (hse : ∀ A z, e (shiftShape A z) = e A) (hso : ∀ A (z : Site), o (z +ᵥ A) = o A) :
    let K := cell L β θ e o t
    Bdd K ∧ Cov θ K ∧ Op L β θ K (2*(x*y)) := by
  intro K
  have hbd : Bdd (weightedBlock L β θ o t) := by
    refine ⟨y / flowG L β ^ 2, by positivity, fun A C => ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ y / flowG L β ^ 2), ofReal_norm]
    exact weightedBlock_norm_le hL hb θ _ hy ho _ ht A C
  refine ⟨hbd.masked _ hx he, ?_, ?_⟩
  · intro A z C
    have hh := weightedBlock_shift L β θ o hso t A C z 0
    rw [show shiftShape C 0 = C from Subtype.ext (zero_vadd ..), sub_zero] at hh
    simp only [K, cell, mask, sandwich, good_shift, hse, hh]
    split_ifs <;> ring
  · rw [show 2*(x*y) = x*(y*2) by ring]
    intro v hv hn hs
    rw [ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hy]
    let J := cell L β θ (fun _ => 1) o t
    have hh : K = mask L β (cutLevel L β) e J := by
      funext A C; simp only [K, J, cell, mask, sandwich]; split_ifs <;> simp
    rw [hh]
    refine sandwich_square _ (good_shift L β _) _ J hx he ?_ v hv hn hs
    rintro u hu ⟨N,hN,hn⟩ hs
    exact marked_square hL hb θ _ h0 _ hy ho _ ht u hu hN hn hs

private theorem ordinary_cell (_hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    {e : Shape → ℂ} {x : ℝ} (hx : 0 ≤ x) (he : ∀ A, ‖e A‖ ≤ x)
    {q : ℝ} (h : Op L β θ (ordinaryCut L β θ) q) :
    let K := cell L β θ e (fun _ => 1) (fun _ => 1)
    Op L β θ K (x*q) ∧ Auxiliary170.halfPow (energy L β K) ≤
      ENNReal.ofReal x * Auxiliary170.halfPow (energy L β (ordinaryBlock L β θ)) := by
  intro K
  constructor
  · intro v hv hn hs
    have hh : K = mask L β (cutLevel L β) e (ordinaryCut L β θ) := by
      funext A C
      simp only [K, cell, mask, ordinaryCut, cutLevel, sandwich, ordinaryBlock]
      split_ifs <;> simp
    rw [hh, ENNReal.ofReal_mul hx]
    exact sandwich_square _ (good_shift L β _) _ _ hx he h v hv hn hs
  · exact CappedAlternatingTraceExterior.sandwich_energy (wt L β)
      (fun A => boundaryOverlapWeight L β A.val ≤ cutLevel L β) e (ordinaryBlock L β θ) hx he

private theorem exterior_word (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (S : Finset (Fin m)) (hm : 704 ≤ m) (hS : m+698 ≤ 2*S.card)
    (K : Fin m → Kernel) (D : Fin m → ℝ) (hd : ∀ i, 0 ≤ D i)
    {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    (hk : ∀ i, Bdd (K i) ∧ Cov θ (K i) ∧ Op L β θ (K i) (2*D i))
    (ho : ∀ i ∈ S, Op L β θ (K i) (D i*(2*q)) ∧ Auxiliary170.halfPow (energy L β (K i)) ≤
      ENNReal.ofReal (D i) * Auxiliary170.halfPow (energy L β (ordinaryBlock L β θ))) :
    ‖∑' A, terms L β K A‖ₑ ≤ ENNReal.ofReal ((∏ i, D i) * 2^(m-2) * q^690) *
      energy L β (ordinaryBlock L β θ) := by
  obtain ⟨j,hj,hj'⟩ := adjacent S (by omega)
  have hne : j ≠ j+1 := by
    intro h
    have hz : (1 : Fin m) = 0 := add_left_cancel (a := j) (by simpa only [add_zero] using h.symm)
    have := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this
  let w := wt L β
  have hn (A) : 0 ≤ w A := ENNReal.toReal_nonneg
  have hw : HasSum w 1 := shapeWeight_sum hb
  choose B hB h using fun i => (hk i).1
  have hr (i x y) : ‖K i x y‖ ≤ ∑ i, B i := (h i x y).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ _))
  have hc (J H : Kernel) (h : Cov θ J) : Cov θ (kernelCompose w J H) := by
    intro A z C; rw [kernelCompose, ← tsum_mul_left]
    exact tsum_congr fun X => by rw [h]; ring
  let C i := ENNReal.ofReal (D i)
  let r i := C i * (2 * if i ∈ S then ENNReal.ofReal q else 1)
  have hOp i : Op L β θ (K i) (D i * (2 * if i ∈ S then q else 1)) := by
    split_ifs with hi
    · exact (ho i hi).1
    · rw [mul_one,mul_comm]; exact (hk i).2.2
  have hreq i : r i = ENNReal.ofReal (D i * (2 * if i ∈ S then q else 1)) := by
    simp only [r, C, ENNReal.ofReal_mul (hd i), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    split_ifs <;> simp
  have hjfin := (kernelEnergy_le_bounded w hn hw (K j) (h j)).trans_lt ENNReal.ofReal_lt_top
  have hh := adjacent_trace (by omega : 2 ≤ m) w hn hw (Cov θ) (ShapeCovariant θ) hc (fun _ h C A z => h A z C)
    K (fun i => (hk i).2.1) _ (Finset.sum_nonneg fun i _ => hB i) hr j r
    (fun i => by rw [hreq]; exact ENNReal.ofReal_ne_top) (fun i => by rw [hreq]; exact hOp i) hjfin
  refine hh.trans ((mul_le_mul_left (mul_le_mul' (ho _ hj').2 (ho _ hj).2) _).trans ?_)
  let E := energy L β (ordinaryBlock L β θ)
  change C (j+1) * Auxiliary170.halfPow E * (C j * Auxiliary170.halfPow E) * (∏ i ∈ (Finset.univ.erase j).erase (j+1), r i) ≤ _
  rw [show (C (j+1) * Auxiliary170.halfPow E) * (C j * Auxiliary170.halfPow E) *
      (∏ i ∈ (Finset.univ.erase j).erase (j+1), r i) =
      (C (j+1) * C j * (∏ i ∈ (Finset.univ.erase j).erase (j+1), r i)) *
        (Auxiliary170.halfPow E)^2 by rw [sq]; ac_rfl, Auxiliary170.halfSq,
      CappedAlternatingTraceExterior.trace_factor hj hj' hne C 2 (ENNReal.ofReal q)]
  refine mul_le_mul_left ?_ E
  have hd' : 0 ≤ ∏ i, D i := Finset.prod_nonneg fun i _ => hd _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hd',
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hd i),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hq]
  exact mul_le_mul_right (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr hu) (by omega)) _

private structure WordData (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero m] where
  S : Finset (Fin m)
  a : Fin m → ℕ
  b : Fin m → ℕ
  e : Fin m → Shape → ℂ
  o : Fin m → Finset Site → ℝ≥0∞
  t : Fin m → ℕ → ℝ≥0
  hm : 704 ≤ m
  hS : m+698 ≤ 2*S.card
  hn : (∑ i, (a i + b i)) ≤ 4
  he : ∀ i A, ‖e i A‖ ≤ radius L β ^ a i
  ho : ∀ i A, o i A ≤ ENNReal.ofReal (radius L β ^ b i)
  ht : ∀ i n, t i n ≤ 1
  hse : ∀ i A z, e i (shiftShape A z) = e i A
  hso : ∀ i A (z : Site), o i (z +ᵥ A) = o i A
  plain : ∀ i ∈ S, b i = 0 ∧ o i = (fun _ => 1) ∧ t i = (fun _ => 1)

private noncomputable abbrev WordData.K (W : WordData L β m) (θ : Freq) (i : Fin m) :=
  cell L β θ (W.e i) (W.o i) (W.t i)

private noncomputable abbrev WordData.D (W : WordData L β m) (i : Fin m) :=
  radius L β ^ (W.a i + W.b i)

private theorem WordData.data (W : WordData L β m) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    (h0 : Op L β 0 (ordinaryCut L β 0) 2) (θ : Freq) (i : Fin m) :
    Bdd (W.K θ i) ∧ Cov θ (W.K θ i) ∧ Op L β θ (W.K θ i) (2*W.D i) := by
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  rw [WordData.D, pow_add]
  exact cell_data hL hb θ h0 (pow_nonneg hr _) (pow_nonneg hr _) (W.he i) (W.ho i)
    (W.ht i) (W.hse i) (W.hso i)

private noncomputable abbrev WordData.trace (W : WordData L β m) (θ : Freq) :=
  ∑' A, terms L β (W.K θ) A

private theorem WordData.out (W : WordData L β m) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    (h0 : Op L β 0 (ordinaryCut L β 0) 2) (θ : Freq)
    {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hop : Op L β θ (ordinaryCut L β θ) (2*q)) :
    ‖W.trace θ‖ₑ ≤ ENNReal.ofReal ((radius L β) ^ (∑ i, (W.a i + W.b i)) * 2^(m-2) * q^690) *
      energy L β (ordinaryBlock L β θ) := by
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  rw [← Finset.prod_pow_eq_pow_sum]
  refine exterior_word hb θ W.S W.hm W.hS (W.K θ) W.D (fun _ => pow_nonneg hr _) hq hu
    (W.data hL hb hd h0 θ) ?_
  intro i hi
  obtain ⟨h1,h2,h3⟩ := W.plain i hi
  rw [WordData.K, h2, h3, WordData.D, h1, add_zero]
  exact ordinary_cell hb θ (pow_nonneg hr _) (W.he i) hop

private noncomputable abbrev high (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  ‖uniformTrace 4096 (wt L β) (ordinaryCut L β θ)‖ₑ

private theorem WordData.pointwise (W : WordData L β m) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (h0 : Op L β 0 (ordinaryCut L β 0) 2) (θ : Freq) :
    let q := flowLambda L β ^ (1/512:ℝ)
    let R := radius L β ^ (∑ i, (W.a i + W.b i)) * 2^(m-2)
    ‖W.trace θ‖ₑ ≤ ENNReal.ofReal (R * q^690) * energy L β (ordinaryBlock L β θ) +
      ENNReal.ofReal (R * (1 / flowG L β ^ 2)^2 * (q^4096)⁻¹) * high L β θ := by
  intro q R
  have hq : 0 < q := Real.rpow_pos_of_pos hd _
  by_cases h : high L β θ ≤ ENNReal.ofReal (q^4096)
  · have hp := power_op hL hb θ 11 hq.le h
    exact le_add_right (W.out hL hb hd h0 θ hq.le
      (Real.rpow_le_one hd.le hd1 (by norm_num)) (hp.mono (by linarith)))
  have hp : Op L β θ (ordinaryCut L β θ) (2*1) := by
    rw [mul_one]
    intro v hv hn hs
    obtain ⟨N,hN,hn⟩ := hn
    have hx := marked_square hL hb θ _ h0 (fun _ => 1) zero_le_one (fun _ => by simp)
      (fun _ => 1) (fun _ => le_rfl) v hv hN hn hs
    rw [ENNReal.ofReal_one, one_mul] at hx
    exact hx
  have hfull := W.out hL hb hd h0 θ zero_le_one le_rfl hp
  rw [one_pow, mul_one] at hfull
  refine le_add_left (hfull.trans ((mul_le_mul_right (bare_energy hL hb θ) _).trans
    (le_trans ?_ (mul_le_mul_right (le_of_not_ge h) _))))
  have hR : 0 ≤ R := by unfold R radius; positivity
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 / flowG L β ^ 2),
    ← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_right₀ (pow_ne_zero _ hq.ne')]

private theorem high_meas (L : ℕ) (β : ℝ≥0) : Measurable (high L β) := by
  apply Measurable.eNorm
  apply Measurable.tsum
  intro A
  apply Finset.measurable_prod
  intro i _
  apply Measurable.const_mul
  unfold ordinaryCut mask sandwich
  split_ifs
  · apply Measurable.const_mul
    exact (Measurable.tsum fun z => (mFourier z).continuous.measurable.mul_const _).div_const _
  · exact measurable_const

private theorem powers {d g c : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 < c)
    (hg : c * d ^ (0.287:ℝ) ≤ g) {n : ℕ} (hn : n ≤ 4) :
    let R := (d ^ (-1/28800:ℝ)) ^ n
    let q := d ^ (1/512:ℝ)
    R * q^690 * (1/g^2)^2 ≤ (c^4)⁻¹ * d^(1/100:ℝ) ∧
    R * (1/g^2)^2 * (q^4096)⁻¹ * (g^(-(4:ℤ)) * d^(((4096:ℝ) - 2)/288)) ≤
      ((c^4)⁻¹)^2 * d^(1/100:ℝ) := by
  intro R q
  have hG : (1/g^2)^2 = (g^4)⁻¹ := by rw [one_div, inv_pow, ← pow_mul]
  have h0 : 0 < c * d ^ (0.287:ℝ) := by positivity
  have hu := inv_anti₀ (pow_pos h0 4) (pow_le_pow_left₀ h0.le hg 4)
  rw [mul_pow, mul_inv, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_neg hd.le] at hu
  have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  dsimp only [q, R]
  rw [hG, zpow_neg, zpow_ofNat, ← Real.rpow_mul_natCast hd.le,
    ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_neg hd.le]
  constructor
  · refine (mul_le_mul_of_nonneg_left hu (by positivity :
      0 ≤ d ^ ((-1/28800:ℝ) * n) * d ^ ((1/512:ℝ) * ↑(690:ℕ)))).trans ?_
    rw [mul_left_comm, ← Real.rpow_add hd, ← Real.rpow_add hd]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by push_cast; linarith)
  · have h := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ d ^ ((-1/28800:ℝ) * n)))
        (by positivity : 0 ≤ d ^ (-((1/512:ℝ) * ↑(4096:ℕ)))))
        (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ d^(((4096:ℝ) - 2)/288)))
        (by positivity) (by positivity)
    refine h.trans ?_
    rw [show ∀ a b e f g : ℝ, a * (b * e) * f * (b * e * g) = b^2 * (a * e * f * e * g) by
      intros; ring]
    simp only [← Real.rpow_add hd]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by push_cast; linarith)

private noncomputable abbrev outsideCost (m : ℕ) (c X P : ℝ) :=
  2^(m-2) * (P * (c^4)⁻¹ + X * ((c^4)⁻¹)^2)

private theorem WordData.exterior (W : WordData L β m) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (h0 : Op L β 0 (ordinaryCut L β 0) 2)
    {c X P : ℝ} (hc : 0 < c) (hx : 0 < X) (hp : 0 < P)
    (hg : c * flowLambda L β ^ (0.287:ℝ) ≤ flowG L β)
    (hφ : (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal P)
    (hh : (∫⁻ θ in (ball L β)ᶜ, high L β θ ∂nuMeasure L β) ≤
      ENNReal.ofReal (X * flowG L β ^ (-(4:ℤ)) * flowLambda L β ^ (((4096:ℝ) - 2)/288))) :
    (∫⁻ θ in (ball L β)ᶜ, ‖W.trace θ‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (outsideCost m c X P * flowLambda L β ^ (1/100:ℝ)) := by
  let g := flowG L β
  let d := flowLambda L β
  let n := ∑ i, (W.a i + W.b i)
  let q := d ^ (1/512:ℝ)
  let R := radius L β ^ n * 2^(m-2)
  let Y := (1/g^2)^2
  let U := R * q^690
  let V := R * Y * (q^4096)⁻¹
  have hg0 : 0 < flowG L β := lt_of_lt_of_le (by positivity) hg
  have hu : 0 ≤ U := by unfold U R q d radius; positivity
  have hv : 0 ≤ V := by unfold V R q d radius Y; positivity
  have hy : 0 ≤ Y := sq_nonneg _
  have he := ((setLIntegral_le_lintegral (ball L β)ᶜ _).trans
    (integrated_energy hL hb)).trans (mul_le_mul_right hφ _)
  refine (lintegral_mono (W.pointwise hL hb hd hd1 h0)).trans ?_
  erw [lintegral_add_right (fun θ => ENNReal.ofReal U * energy L β (ordinaryBlock L β θ)) ((high_meas L β).const_mul (ENNReal.ofReal V)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right he _) (mul_le_mul_right hh _)).trans ?_
  change ENNReal.ofReal U * (ENNReal.ofReal Y * ENNReal.ofReal P) + ENNReal.ofReal V * _ ≤ _
  rw [← ENNReal.ofReal_mul hy, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hv,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨h₁,h₂⟩ := powers hd hd1 hc hg W.hn
  have h := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hp.le)
    (mul_le_mul_of_nonneg_left h₂ hx.le)) (by positivity : 0 ≤ (2:ℝ)^(m-2))
  dsimp only [outsideCost, U, V, R, n, q, Y, g, d, radius]
  refine le_trans ?_ (h.trans_eq (by ring))
  exact le_of_eq (by ring)

private theorem wide_op {θ : Freq} {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ v ∈ clusterHilbert L β θ, Auxiliary1208.sq L β (fun A => markedBlock L β (fun _ _ _ _ => 1) v A -
      ((profilePsi (Auxiliary727.freq L β θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A) ≤
      ENNReal.ofReal (d^2) * Auxiliary1208.sq L β v) :
    F22.operatorProfileError L β θ ≤ ENNReal.ofReal d := by
  apply iSup₂_le
  intro f hf
  have hu : Auxiliary1208.sq L β f.1 ≤ 1 := by
    have h := pow_le_pow_left' hf 2
    rw [one_pow, ← ENNReal.rpow_mul_natCast] at h
    norm_num at h
    exact h
  have hh := (hw f f.2).trans (mul_le_of_le_one_right' hu)
  rw [← Auxiliary727.psi_eq, ENNReal.ofReal_pow hd] at hh
  have hb := ENNReal.rpow_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_natCast_mul] at hb
  norm_num only [Nat.cast_ofNat, show (2:ℝ) * (1/2) = 1 by norm_num, ENNReal.rpow_one] at hb
  simpa only [Auxiliary1208.sq, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow] using hb

private theorem at_zero (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hp : F22.operatorProfileError L β 0 ≤ ENNReal.ofReal 1) :
    Op L β 0 (ordinaryCut L β 0) 2 := by
  let a := cutLevel L β
  let B := ordinaryBlock L β 0
  let R := rk L β 0 (psi L β 0)
  let K := mask L β a (fun _ => 1) B
  let H := mask L β a (fun _ => 1) R
  have hk' : Bdd B := by simpa only [act_zero, B] using act_bdd hL hb 0 zero_le_one 0 (fun _ => 1) (fun _ => le_rfl)
  have hbdd : Bdd H := (rk_bdd ..).masked a zero_le_one (fun _ => by simp)
  have he : Op L β 0 (K-H) 1 := by
    have h := ordinary_err hL hb₀ hb zero_le_one hp a (M := fun _ => 1) zero_le_one (fun _ => by simp)
    rw [one_mul] at h
    convert h using 1
    funext A C; simp only [K, H, B, R, mask, sandwich, Pi.sub_apply]; split_ifs <;> simp
  have hr : Op L β 0 H 1 := from_energy (by
    dsimp only [H]
    exact (mask_energy zero_le_one (fun _ => by simp) a R).trans
      (by rw [ENNReal.ofReal_one,one_pow,one_mul]; exact (rank_energy hb 0 _).trans (by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one' (ENNReal.ofReal_le_one.mpr (psi_le ..)) _)))
  intro v hv hn hs
  have hadd := Auxiliary120.square_add (wt L β) (Auxiliary77.operate (wt L β) (K-H) v) (Auxiliary77.operate (wt L β) H v)
  have hx A : Auxiliary77.operate (wt L β) (K-H) v A + Auxiliary77.operate (wt L β) H v A = Auxiliary77.operate (wt L β) K v A := by
    rw [show Auxiliary77.operate (wt L β) (K-H) v A = _ from Auxiliary120.operate_sub _ _ K H A
      (row_sum hb (hk'.masked a zero_le_one (fun _ => by simp)) hn A) (row_sum hb hbdd hn A), sub_add_cancel]
  simp only [hx] at hadd
  exact hadd.trans ((add_le_add (mul_le_mul_right (he v hv hn hs) _) (mul_le_mul_right (hr v hv hn hs) _)).trans_eq
    (by rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]; ring))

private noncomputable abbrev capped (L : ℕ) (β : ℝ≥0) (k : ℕ)
    (f : Finset Site → ℝ≥0∞) (A : Finset Site) :=
  if k = 0 ∨ normalizedVolume L β A ≤ radius L β then f A else 0

private theorem capped_le {k : ℕ} {f : Finset Site → ℝ≥0∞}
    (hf : ∀ A, f A ≤ Auxiliary170.volumeMark L β k A) (A : Finset Site) :
    capped L β k f A ≤ capWeight L β (radius L β) k A := by
  unfold capped capWeight
  split_ifs; exact hf A; exact le_rfl

private theorem capped_shift {k : ℕ} {f : Finset Site → ℝ≥0∞}
    (hf : ∀ A (z : Site), f (z +ᵥ A) = f A) (A : Finset Site) (z : Site) :
    capped L β k f (z +ᵥ A) = capped L β k f A := by
  simp only [capped, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, Finset.card_vadd_finset, hf]

private noncomputable def mkWord (hd : 0 < flowLambda L β)
    (a b : Fin m → ℕ) (J : Finset (Fin m)) (e o : Fin m → Finset Site → ℝ≥0∞)
    (t : Fin m → ℕ → ℝ≥0) (hr : 4*(∑ j, (a j + b j))+1408 ≤ 2*m) (hJ : J.card ≤ 3)
    (hn : (∑ j, (a j + b j)) ≤ 4)
    (he : ∀ i A, e i A ≤ Auxiliary170.volumeMark L β (a i) A)
    (ho : ∀ i A, o i A ≤ Auxiliary170.volumeMark L β (b i) A)
    (ht : ∀ i n, t i n ≤ 1) (hout : ∀ i ∉ J, ∀ n, t i n = 1)
    (hso : ∀ i, b i = 0 → i ∉ J → ∀ A, o i A = 1)
    (he' : ∀ i A (z : Site), e i (z +ᵥ A) = e i A)
    (ho' : ∀ i A (z : Site), o i (z +ᵥ A) = o i A) :
    WordData L β m := by
  have hR : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  let P := Finset.univ.filter fun j => b j = 0 ∧ j ∉ J
  have hP : m+698 ≤ 2*P.card := by
    have heq : Pᶜ = (Finset.univ.filter fun j => b j ≠ 0) ∪ J := by ext j; by_cases h : b j = 0 <;> simp [P,h]
    have h : Pᶜ.card ≤ (∑ j, (a j+b j)) + 3 := by
      rw [heq]; refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ hJ)
      rw [Finset.card_filter]
      exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    have hc' := Finset.card_compl_add_card P
    rw [Fintype.card_fin] at hc'; omega

  exact {
    S := P, a := a, b := b
    e := fun i A => ((capped L β (a i) (e i) A.1).toReal : ℂ)
    o := fun i => capped L β (b i) (o i)
    t := t, hm := by omega
    hS := hP, hn := hn
    he := fun i A => by
      rw [Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR _)
        ((capped_le (he i) A.1).trans (capWeight_le hR _ _))
    ho := fun i A => (capped_le (ho i) A).trans (capWeight_le hR _ _)
    ht := ht
    hse := fun i A z => by rw [shiftShape, capped_shift (he' i)]
    hso := fun i => capped_shift (ho' i)
    plain := fun i hi => by
      obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨h₁, funext fun A => by simp [capped, h₁, hso i h₁ h₂ A], funext (hout i h₂)⟩ }

open Auxiliary93 in
private theorem boundary_crude (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℝ≥0∞) (hf : ∀ A (z : Site), f (z +ᵥ A) = f A) :
    volumeBiased L β (fun A => boundaryOverlapWeight L β A * f A) ≤
      ENNReal.ofReal (1 / flowG L β ^ 2) * volumeBiased L β f := by
  let Z := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
  let χ := susceptibility L β
  have hχ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hf' (A : Finset Site) (z : Site) : f (A.image (· + z)) = f A := by
    have he : (↑(A.image (· + z)) : Set Site) = z +ᵥ (A : Set Site) := by
      ext x
      simp only [Finset.coe_image, Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm z]
    rw [he, hf]
  rw [volumeBiased_boundaryOverlapWeight_mul hb f hf, boundary_atoms hb, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  calc
    _ ≤ (∑' p : Triple, raw L β p * f p.2.1) / Z := by
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun p => ?_
      have ho : overlapFactor L β (asBoundary p) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_pos _).le)
      exact (mul_le_mul_right (mul_le_of_le_one_right' ho) _).trans_eq (by
        simp only [asBoundary, Z, div_eq_mul_inv]; ac_rfl)
    _ ≤ (χ * ∑' A, rootProb L β A * ∑' B, edge L β A B * f B) / Z := by
      apply ENNReal.div_le_div_right
      rw [tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun A => ?_
      rw [tsum_prod', ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun B => ?_
      calc
        _ = (rootProb L β A / A.card) * edge L β A B * f B * ∑' C, edge L β A C := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun C => by unfold raw; ac_rfl
        _ ≤ _ := by
          obtain rfl | ha := A.eq_empty_or_nonempty
          · rw [rootProb,rootProb_eq]; simp
          refine (mul_le_mul_right (edge_row_le hL β A) _).trans_eq ?_
          rw [show ∀ a b c d t : ℝ≥0∞, a*b*c*(d*t) = t*(a*d*(b*c)) by intros; ac_rfl,
            ENNReal.div_mul_cancel (by exact_mod_cast ha.card_ne_zero) (ENNReal.natCast_ne_top _)]
    _ ≤ (χ * (χ * ∑' A, rootedMass L β A * f A)) / Z := by
      rw [pair_marginal hL β _ hf']
      apply ENNReal.div_le_div_right
      apply mul_le_mul_right
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun A => (mul_le_mul_right (edge_row_le hL β A) _).trans_eq
        (by unfold rootedMass χ; ac_rfl)
    _ = _ := by
      rw [volumeBiased, root_mass_lintegral hb, one_div, ENNReal.ofReal_inv_of_pos
        (pow_pos (Auxiliary243.flowG_pos hL hb) _)]
      have hz : Z = ENNReal.ofReal (flowG L β ^ 2) * χ ^ 3 := by
        rw [show Z = _ from ENNReal.ofReal_mul (sq_nonneg (flowG L β)) (q := chiReal L β ^ 3),
          ENNReal.ofReal_pow (chi_pos hb).le, chi_ofReal hb]
      rw [hz, div_eq_mul_inv, ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr (pow_pos (Auxiliary243.flowG_pos hL hb) 2)).ne')
        (.inl ENNReal.ofReal_ne_top), ENNReal.inv_pow, div_eq_mul_inv]
      generalize (∑' A, rootedMass L β A * f A) = x
      change χ * (χ * x) * (_ * χ⁻¹ ^ 3) = _ * (x * χ⁻¹)
      rw [pow_succ (χ⁻¹) 2, pow_two (χ⁻¹)]
      have hm := ENNReal.mul_inv_cancel hχ (susceptibility_lt_top hb).ne
      calc
        _ = (χ * χ⁻¹) * (χ * χ⁻¹) * (ENNReal.ofReal (flowG L β ^ 2))⁻¹ * (x * χ⁻¹) := by ac_rfl
        _ = _ := by rw [hm, one_mul, one_mul]

private theorem excluded_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {a : ℝ≥0∞} :
    volumeBiased L β (boundaryOverlapWeight L β) ≤
      a + ENNReal.ofReal (1 / flowG L β ^ 2) * ∑' A : Shape,
        if boundaryOverlapWeight L β A.val ≤ a then 0 else Auxiliary1208.prob L β A := by
  let κ := boundaryOverlapWeight L β
  let f (A : Set Site) : ℝ≥0∞ := if κ A ≤ a then 0 else 1
  have h := boundary_crude hL hb f (by intros; simp only [f,κ,boundaryOverlapWeight,translationClass_vadd])
  rw [Auxiliary1208.volume_sum hb, Auxiliary1208.volume_sum hb] at h
  rw [Auxiliary1208.volume_sum hb, show (∑' A : Shape, if κ A.val ≤ a then 0 else Auxiliary1208.prob L β A) =
    ∑' A : Shape, Auxiliary1208.prob L β A * f A.val by simp only [f]; exact tsum_congr fun i => by split_ifs <;> simp]
  refine le_trans ?_ (add_le_add le_rfl h)
  conv_rhs => lhs; rw [← mul_one a, ← Auxiliary1208.prob_total hb, ← ENNReal.tsum_mul_left]
  rw [← tsum_add]
  refine tsum_le_tsum fun A => ?_
  by_cases ha : κ A.val ≤ a
  · exact le_add_right ((mul_le_mul_right ha _).trans_eq (mul_comm ..))
  · simp only [f, ha, ite_false, mul_one]; exact le_add_left le_rfl

set_option linter.unusedVariables false in
private theorem high_bridge (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {X Y : ℝ} (hh :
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
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let p := (Finset.univ.filter fun j => b j = 0 ∧ j ∉ J).card
          let H := fun θ j (A C : Sh) => if good A ∧ good C then mark (a j) A *
            block θ (mark (b j)) (test j) A C else 0
          let bound := X * cap ^ n * flowG L β ^ (-(4 : ℤ)) * lam ^ (((p : ℝ) - 2) / 288)
          352 ≤ p ∧ (∀ θ, Summable (wordTerm (H θ))) ∧
          (∫⁻ θ in {θ | Ω < torusFreqNorm θ * corrLength L β},
            ‖tr (H θ)‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal bound ∧
          bound ≤ Y * lam ^ (1 / 100 : ℝ)) (hm : 704 ≤ m) :
    (∫⁻ θ in (ball L β)ᶜ, ‖uniformTrace m (wt L β) (ordinaryCut L β θ)‖ₑ ∂nuMeasure L β) ≤
        ENNReal.ofReal (X * flowG L β ^ (-(4:ℤ)) * flowLambda L β ^ (((m:ℝ) - 2)/288)) := by
  have h := (hh (fun _ => 0) (fun _ => 0) ∅ (fun _ _ => 1) (by simp) (by simp)
    (by simp; omega) (by simp) (by simp) (by simp) (by simp)).2.2.1
  simp only [Finset.notMem_empty, not_false_eq_true, and_self, Finset.filter_true, Finset.card_fin,
    add_zero, Finset.sum_const_zero, pow_zero, mul_one, true_or, ite_true] at h
  rw [show (ball L β)ᶜ = {θ | flowLambda L β ^ (-1/128:ℝ) < torusFreqNorm θ * corrLength L β}
    by ext; simp [ball]]
  refine le_trans (le_of_eq ?_) h
  apply lintegral_congr
  intro θ
  rw [bare_trace hL hb]
  simp only [Auxiliary170.term,one_mul, pow_zero, Auxiliary170.prob]

end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
