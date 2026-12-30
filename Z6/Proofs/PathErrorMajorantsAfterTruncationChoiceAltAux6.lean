module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux2
public import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux4
public import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux5
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import all Z6.Proofs.MarkedPathDomainChangeCapAndTailsAux
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux

/-!
# Combine the normalized contributions to the three errors

Each capped test is paid from the same pair sum.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2977.PathErrorMajorantsAfterTruncationChoice

noncomputable section

open Auxiliary1100
variable {n L s : ℕ} [NeZero n] {β : ℝ≥0} {H c P : ℝ}

abbrev N (n L : ℕ) (β : ℝ≥0) := flowG L β ^ (n+2) * chiReal L β ^ (n+3)
abbrev NZ (n L : ℕ) (β : ℝ≥0) := N n L β * zetaReal L β
abbrev base (n L : ℕ) (β : ℝ≥0) := gx L β * cycleUnitU L β (n+1)
abbrev pay (n L : ℕ) (β : ℝ≥0) (H c : ℝ) :=
  charge H (flowLambda L β) c (N n L β)
abbrev payZ (n L : ℕ) (β : ℝ≥0) (H c : ℝ) :=
  charge H (flowLambda L β) c (NZ n L β)

omit [NeZero n] in
theorem Npos (n : ℕ) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < N n L β := by
  have hp : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hg := pos_of_mul_pos_left (gpos hL hb) hp.le
  exact mul_pos (pow_pos hg _) (pow_pos hp _)

omit [NeZero n] in
theorem NZpos (n : ℕ) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < NZ n L β := mul_pos (Npos n hL hb) (zpos hb)

structure Bounds (n L : ℕ) [NeZero n] (β : ℝ≥0) (H c : ℝ) : Prop where
  wave : ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 →
    splitCost L β n (alpha n) (waveTest L β k) ≤ 2 * pay n L β H c
  volume : splitCost L β n (alpha n) (fun F b d => F.card * waveTest L β 0 F b d) ≤
    2 * payZ n L β H c
  moment : splitCost L β n (alpha n) (momentTest L β) ≤ 2 * payZ n L β H c
  plain : splitCost L β n (alpha n) (Auxiliary1300.D L β 1) ≤ 2 * pay n L β H c
  extra : splitCost L β n (alpha n) (fun F b d => F.card * Auxiliary1300.D L β 1 F b d) ≤
    2 * payZ n L β H c
  high : splitCost L β n (alpha n) (Auxiliary1300.D L β 2) ≤ 2 * payZ n L β H c
  root : ∀ i : Fin n, retainedPath L β i ≤ 2 * payZ n L β H c
  domain : ∀ i : Fin n, Auxiliary1301.actual L β n i ≤ 3 * payZ n L β H c
  chord : Auxiliary536.chordTotal (n := n) L β 1 (fun _ => 1) ≤ pay n L β H c
  chordZ : ∀ i : Fin n, Auxiliary536.chordTotal L β 1 (fun A => (A i).card) ≤ payZ n L β H c
  chord₂ : Auxiliary536.chordTotal (n := n) L β 2 (fun _ => 1) ≤ payZ n L β H c

theorem close (hL : 1 ≤ L) (hb₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hH : 0 < H) (hl : 0 < flowLambda L β) (b : Bounds n L β H c)
    (w : Weight n) (hw : ∀ ω A u v, w ω A u v ≤ 1)
    (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1) (i : Fin n) :
    weighted L β w (hcost L β k) / ENNReal.ofReal (base n L β) +
      weighted L β w (acost L β i) / ENNReal.ofReal (base n L β * zetaReal L β) +
      weighted L β w (kcost L β) / ENNReal.ofReal (base n L β * zetaReal L β) ≤
      ENNReal.ofReal (20 * scale H * flowLambda L β ^ c) := by
  have hwave : weighted L β w (hcost L β k) ≤ ENNReal.ofReal 5 * pay n L β H c := by
    refine (weighted_le hb hw _).trans ((wave_bound hL hb₀ hb k (alpha n)).trans
      ((add_le_add (add_le_add (b.wave k hk) b.chord) b.plain).trans_eq ?_))
    norm_num
    ring
  have hvol : weighted L β w (acost L β i) ≤ ENNReal.ofReal 10 * payZ n L β H c := by
    refine (weighted_le hb hw _).trans ((volume_bound hL hb₀ hb i (alpha n)).trans
      ((add_le_add (add_le_add (add_le_add (add_le_add b.volume (b.chordZ i)) b.extra)
        (b.root i)) (b.domain i)).trans_eq ?_))
    norm_num
    ring
  have hmom : weighted L β w (kcost L β) ≤ ENNReal.ofReal 5 * payZ n L β H c := by
    refine (weighted_le hb hw _).trans ((moment_bound hL hb₀ hb (alpha n)).trans
      ((add_le_add (add_le_add b.moment b.chord₂) b.high).trans_eq ?_))
    norm_num
    ring
  have he : base n L β = flowLambda L β * N n L β := unit_eq n L β
  rw [he, mul_assoc (flowLambda L β)]
  refine (add_le_add (add_le_add
    (unscale hH hl (Npos n hL hb) (by norm_num) hwave)
    (unscale hH hl (NZpos n hL hb) (by norm_num) hvol))
    (unscale hH hl (NZpos n hL hb) (by norm_num) hmom)).trans_eq ?_
  have hp : 0 < scale H := by unfold scale; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

abbrev capPower (n L : ℕ) (β : ℝ≥0) := ENNReal.ofReal (flowLambda L β ^ expo n)
abbrev testsBound (L : ℕ) (β : ℝ≥0) (P : ℝ) :=
  (4 : ℝ≥0∞) * ENNReal.ofReal (P * flowLambda L β ^ (1 + ca))
abbrev rootPower (n s : ℕ) := ((s+2 : ℕ) : ℝ) * alpha n + 1/2
abbrev domainPower (n s : ℕ) := (s : ℝ) * alpha n + 1/2

def rootTail (L : ℕ) (β : ℝ≥0) (n : ℕ) (f : LabelsTest) :=
  rootBracket L β (fun ω => finLift fun F =>
    ENNReal.ofReal (switchingFactor L β ^ (n-1)) * ∑ b ∈ F, ∑ d ∈ F,
      if flowLambda L β ^ (-alpha n) * clockScale L β < (pivotalDist ω b d : ℝ) then
        ((pivotalDist ω b d).choose (n-1) : ℝ≥0∞) * f F b d else 0)

omit [NeZero n] in
theorem root_split (L : ℕ) (β : ℝ≥0) (n : ℕ) (f : LabelsTest) :
    splitCost L β n (alpha n) f = Auxiliary1304.cap L β n (alpha n) f + rootTail L β n f := by
  unfold splitCost rootTail Auxiliary1300.tailSum
  simp only [Finset.mul_sum, mul_ite, mul_zero, mul_assoc]

abbrev rawWave (L : ℕ) (β : ℝ≥0) (k : Space) : LabelsTest :=
  fun F b d => ENNReal.ofReal (Auxiliary541.errH L β k F b d)
abbrev rawVolume (L : ℕ) (β : ℝ≥0) : LabelsTest :=
  fun F b d => ENNReal.ofReal ((F.card : ℝ) * Auxiliary541.errH L β 0 F b d)
abbrev rawMoment (L : ℕ) (β : ℝ≥0) : LabelsTest :=
  fun F b d => ENNReal.ofReal (Auxiliary541.errK L β F b d)
abbrev tailSize (n L s : ℕ) (β : ℝ≥0) (C : ℝ) :=
  C * N n L β * (flowG L β)⁻¹ * flowLambda L β ^ rootPower n s

variable {C E : ℝ}
variable (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (r : Rates n s H (flowLambda L β) c (flowG L β)) (hP : P ≤ H)
    (b : PairBounds L β (testsBound L β P))

include r in
theorem root_power : 3 ≤ rootPower n s := by
  have h := mul_le_mul_of_nonneg_right
    (show (s : ℝ) ≤ ((s+2 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right s 2) (alpha_pos n).le
  exact (r.power.trans h).trans (le_add_of_nonneg_right (by norm_num))

include hL hb r in
theorem root_tail_z (hC : C ≤ H) :
    ENNReal.ofReal (tailSize n L s β C * zetaReal L β) ≤ payZ n L β H c := by
  rw [show tailSize n L s β C * zetaReal L β =
    C * NZ n L β * (flowG L β)⁻¹ * flowLambda L β ^ rootPower n s by
      unfold tailSize NZ
      ring]
  exact r.tail_le hC (root_power r) (NZpos n hL hb)

include hL hb r hP b in
theorem wave_est (hC : C ≤ H) (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1)
    (hx : Auxiliary1304.cap L β n (alpha n) (rawWave L β k) / ENNReal.ofReal (N n L β) ≤
      2 * capPower n L β * Auxiliary1304.pair L β (Auxiliary1304.ht L β k))
    (ht : rootTail L β n (rawWave L β k) ≤ ENNReal.ofReal (tailSize n L s β C)) :
    splitCost L β n (alpha n) (waveTest L β k) ≤ 2 * pay n L β H c := by
  rw [show waveTest L β k = rawWave L β k by funext F u v; exact wave_eq hL hb k hk F u v,
    root_split, two_mul]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  nth_rw 1 [← h2] at hx
  exact add_le_add (r.cap_le r.large hP (Npos n hL hb) hx (b.wave k hk))
    (ht.trans (r.tail_le hC (root_power r) (Npos n hL hb)))

include hL hb r hP b in
theorem volume_est (hC : C ≤ H)
    (hx : Auxiliary1304.cap L β n (alpha n) (rawVolume L β) / ENNReal.ofReal (NZ n L β) ≤
      2 * capPower n L β * Auxiliary1304.pair L β (fun A F => Auxiliary1304.Z L β A * Auxiliary1304.ht L β 0 A F))
    (ht : rootTail L β n (rawVolume L β) ≤ ENNReal.ofReal (tailSize n L s β C * zetaReal L β)) :
    splitCost L β n (alpha n) (fun F u v => F.card * waveTest L β 0 F u v) ≤
      2 * payZ n L β H c := by
  have he : (fun (F : Shape) u v => (F.card : ℝ≥0∞) * waveTest L β 0 F u v) =
      rawVolume L β := by
    funext F u v
    rw [wave_eq hL hb 0 (by simp), rawVolume, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [he, root_split, two_mul]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  nth_rw 1 [← h2] at hx
  exact add_le_add (r.cap_le r.large hP (NZpos n hL hb) hx b.volume)
    (ht.trans (root_tail_z hL hb r hC))

include hL hb r hP b in
theorem moment_est (hC : C ≤ H)
    (hx : Auxiliary1304.cap L β n (alpha n) (rawMoment L β) / ENNReal.ofReal (NZ n L β) ≤
      capPower n L β * Auxiliary1304.pair L β (Auxiliary1304.kt L β))
    (ht : rootTail L β n (rawMoment L β) ≤ ENNReal.ofReal (tailSize n L s β C * zetaReal L β)) :
    splitCost L β n (alpha n) (momentTest L β) ≤ 2 * payZ n L β H c := by
  rw [show momentTest L β = rawMoment L β by funext F u v; exact moment_eq hL hb F u v,
    root_split, two_mul]
  refine add_le_add (r.cap_le (a := 1) (by linarith [r.large]) hP (NZpos n hL hb) ?_ b.moment)
    (ht.trans (root_tail_z hL hb r hC))
  simpa only [ENNReal.ofReal_one, one_mul] using hx

include r in
omit [NeZero n] in
theorem domain_power : 3 ≤ domainPower n s :=
  r.power.trans (le_add_of_nonneg_right (by norm_num))

include r hP in
theorem domain_est {f : LabelsTest} {B : ℝ} {d : ℝ≥0∞}
    (hC : C ≤ H) (hE : E ≤ H) (hB : 0 < B) (hd : d ≤ testsBound L β P)
    (hx : Auxiliary1304.cap L β n (alpha n) f / ENNReal.ofReal B ≤
      ENNReal.ofReal E * capPower n L β * d)
    (ht : Auxiliary1300.tailSum L β (alpha n) (n-1) f ≤
      ENNReal.ofReal (C * B * (flowG L β)⁻¹ * flowLambda L β ^ domainPower n s)) :
    splitCost L β n (alpha n) f ≤ 2 * charge H (flowLambda L β) c B := by
  rw [splitCost, two_mul]
  exact add_le_add (r.cap_le hE hP hB hx hd) (ht.trans (r.tail_le hC (domain_power r) hB))

include hL hb r hP b in
theorem retained_est (hC : C ≤ H) (i : Fin n) {x y : ℝ≥0∞}
    (hx : retainedPath L β i / ENNReal.ofReal (NZ n L β) ≤ x)
    (ht : x ≤ y + ENNReal.ofReal (C * (flowG L β)⁻¹ * flowLambda L β ^ ((s : ℝ) * alpha n)))
    (hy : y ≤ capPower n L β * Auxiliary1304.pair L β (markedRoot L β)) :
    retainedPath L β i ≤ 2 * payZ n L β H c := by
  unfold payZ charge
  rw [← mul_assoc, ← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (NZpos n hL hb)).ne'
    ENNReal.ofReal_ne_top, two_mul]
  refine (hx.trans ht).trans (add_le_add (hy.trans ?_) (r.inverse_le hC r.power))
  simpa only [ENNReal.ofReal_one, one_mul] using
    r.pair_le (a := 1) (by linarith [r.large]) hP
      (sub_le_self (expo n) (by norm_num [gamma,ca])) b.root

include hL hb r hP b in
theorem extra_est (hC : C ≤ H) {x y z : ℝ≥0∞}
    (hx : x ≤ ENNReal.ofReal (C * NZ n L β * flowLambda L β ^ (expo n - gamma)) *
      Auxiliary1304.pair L β (markedDomain L β))
    (hy : y ≤ ENNReal.ofReal (C * NZ n L β * flowLambda L β ^ (3 : ℝ)))
    (hz : z ≤ ENNReal.ofReal (C * NZ n L β * flowLambda L β ^ (3 : ℝ)))
    (ht : ∀ i : Fin n, Auxiliary1301.actual L β n i ≤ x + y + z) (i : Fin n) :
    Auxiliary1301.actual L β n i ≤ 3 * payZ n L β H c := by
  have ha := r.big_cap_le hC hP (NZpos n hL hb) hx b.domain
  have he := r.plain_le (p := 3) hC (by linarith [r.c_le]) (NZpos n hL hb)
  exact (ht i).trans ((add_le_add (add_le_add ha (hy.trans he)) (hz.trans he)).trans_eq
    (by unfold payZ; ring))

abbrev chordSize (n L : ℕ) (β : ℝ≥0) (C p : ℝ) :=
  C * flowG L β * chiReal L β * cycleUnitU L β (n+1) * flowLambda L β ^ p

include hL hb r in
omit [NeZero n] in
theorem chord_est {p : ℝ} (hC : C ≤ H) (hp : c ≤ p) :
    ENNReal.ofReal (chordSize n L β C p) ≤ pay n L β H c ∧
    ENNReal.ofReal (chordSize n L β C p * zetaReal L β) ≤ payZ n L β H c := by
  have he : chordSize n L β C p = C * N n L β * flowLambda L β ^ (1+p) := by
    rw [Real.rpow_add r.pos, Real.rpow_one, show chordSize n L β C p =
      C * base n L β * flowLambda L β ^ p by unfold chordSize base gx; ring,
      show base n L β = flowLambda L β * N n L β from unit_eq n L β]
    ring
  rw [he, show C * N n L β * flowLambda L β ^ (1+p) * zetaReal L β =
    C * NZ n L β * flowLambda L β ^ (1+p) by unfold NZ; ring]
  exact ⟨r.plain_le hC (by gcongr) (Npos n hL hb), r.plain_le hC (by gcongr) (NZpos n hL hb)⟩

include r hP in
theorem domain_est_z {f : LabelsTest} {d : ℝ≥0∞}
    (hC : C ≤ H) (hE : E ≤ H) (hB : 0 < NZ n L β) (hd : d ≤ testsBound L β P)
    (hx : Auxiliary1304.cap L β n (alpha n) f / ENNReal.ofReal (NZ n L β) ≤
      ENNReal.ofReal E * capPower n L β * d)
    (ht : Auxiliary1300.tailSum L β (alpha n) (n-1) f ≤
      ENNReal.ofReal (C * N n L β * zetaReal L β * (flowG L β)⁻¹ *
        flowLambda L β ^ domainPower n s)) :
    splitCost L β n (alpha n) f ≤ 2 * payZ n L β H c := by
  rw [mul_assoc C (N n L β) (zetaReal L β)] at ht
  exact domain_est r hP hC hE hB hd hx ht

end
end Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
end Z6
