module

public import Mathlib
public import Z6.Foundations.TwoPoint
import all Z6.Proofs.LeadingMarkedTraceWord
import all Z6.Proofs.ShiftedRunFrequencyTails

import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import Z6.Assembly.PhiBounds
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux7
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux8
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Defs.Sec6

/-!
# Abstract cyclic words

Product-of-sums identity over `Fin n → X` and the trace of a cyclic word of rank-one kernels.
-/

public section

open scoped ComplexConjugate

namespace Z6.Auxiliary2984.TwoFrequencyMarkedCycleProfile

/-- The continuum model has a uniform tail at the radius of the coefficient ball. -/
private theorem model_tail {m : ℕ} (i : Fin (2*m)) (hi : 0 < i.val)
    (v : EuclideanSpace ℝ (Fin 6)) (hv : ‖v‖ ≤ 1) (J : Finset (Fin m))
    (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ)
    (hp : ∀ j ∈ J, ∀ p, 0 ≤ profile j p ∧ profile j p ≤ 1)
    {d : ℝ} (hd : 0 < d) :
    (∫⁻ p in {p | d ^ (-0.000001 : ℝ) / 2 < ‖p‖},
      ‖profilePsi p ^ (2*m-i.val+1) * profilePsi (p+v) ^ (i.val+1) *
        ∏ j ∈ J, profile j p‖ₑ ∂omegaMeasure) ≤
      ENNReal.ofReal
        ((2 : ℝ)^(2*m) * 12^4 * Auxiliary2986.LeadingMarkedTraceWord.unitMass * 512 *
          d ^ (0.000002 : ℝ)) := by
  let R := d ^ (-0.000001 : ℝ) / 2
  let D := (2 : ℝ)^(2*m)
  have hR : 0 < R := by dsimp [R]; positivity
  have hD : 0 ≤ D := by positivity
  have h := Auxiliary2986.LeadingMarkedTraceWord.shells omegaMeasure norm measurable_norm
    Auxiliary2986.LeadingMarkedTraceWord.unitMass_nonneg Auxiliary2986.LeadingMarkedTraceWord.continuum_mass
    hR hD (k := 4) (n := 4) (by decide) le_rfl
    {p | R < ‖p‖} (measurableSet_lt measurable_const measurable_norm)
    (fun p => ‖profilePsi p ^ (2*m-i.val+1) * profilePsi (p+v) ^ (i.val+1) *
      ∏ j ∈ J, profile j p‖ₑ) ?_
  · refine h.trans_eq ?_
    congr 1
    rw [show (6 - 2 * ((4 : ℕ) : ℝ)) = -2 by norm_num]
    have he : R ^ (-2 : ℝ) = 4 * d ^ (0.000002 : ℝ) := by
      rw [show R = (1/2 : ℝ) * d ^ (-0.000001 : ℝ) by dsimp [R]; ring,
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hd.le]
      norm_num
    rw [he]
    dsimp [D]
    ring
  · intro p hpR
    refine ⟨hpR, ?_⟩
    have h₁ := profile_mem p
    have h₂ := profile_mem (p+v)
    have hcompare := (Auxiliary2974.ShiftedRunFrequencyTails.psi_comparison (C := 2) le_rfl p v hv).2
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg h₁.1 _) (pow_nonneg h₂.1 _)) (Finset.prod_nonneg fun j hj => (hp j hj p).1))]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ D * profilePsi p ^ 4
    have hprod := Finset.prod_le_one₀ (f := fun j => profile j p)
      (fun j hj => (hp j hj p).1) (fun j hj => (hp j hj p).2)
    have htotal : 4 ≤ (2*m-i.val+1) + (i.val+1) := by omega
    calc
      _ ≤ profilePsi p ^ (2*m-i.val+1) * (2 * profilePsi p) ^ (i.val+1) :=
        (mul_le_of_le_one_right (mul_nonneg (pow_nonneg h₁.1 _) (pow_nonneg h₂.1 _)) hprod).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.1 hcompare _) (pow_nonneg h₁.1 _))
      _ = (2 : ℝ) ^ (i.val+1) * profilePsi p ^ ((2*m-i.val+1) + (i.val+1)) := by
        rw [mul_pow, pow_add]
        ring
      _ ≤ _ := mul_le_mul
        (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_of_le_one h₁.1 h₁.2 htotal)
        (pow_nonneg h₁.1 _) hD

open MeasureTheory UnitAddTorus Classical
open scoped NNReal ENNReal Pointwise
open Auxiliary1208 (Freq Shape)
open Auxiliary2974.WideBallTraceWordExpansion (terms wt mask sandwich cm psi)
open Auxiliary2986.LeadingMarkedTraceWord (Q Q_data vec tester elem Close)
open Auxiliary2975.AlternatingMarkedTraceProfiles (cutLevel radius)
variable {L m : ℕ} [NeZero m] {β : ℝ≥0} {D : ℝ}
noncomputable section

private abbrev evenN (i : Fin (2*m)) (j : Fin m) := markVector [0,i] (Auxiliary170.even j)
private abbrev oddN (i : Fin (2*m)) (j : Fin m) := markVector [0,i] (Auxiliary170.odd j)
private abbrev isEvenMark (i : Fin (2*m)) (j : Fin m) :=
  j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = false
private abbrev leftFreq (i : Fin (2*m)) (p k : Freq) (j : Fin m) :=
  delta i k j + arc i p k j

private theorem evenN_eq (i : Fin (2*m)) (j : Fin m) :
    evenN i j = (if j = 0 then 1 else 0) + (if isEvenMark i j then 1 else 0) := by
  have h0 : (0 : Fin (2*m)) = Auxiliary170.even j ↔ j = 0 := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero,Fin.val_zero]
    change 0 = 2*j.val ↔ _
    omega
  have he : i = Auxiliary170.even j ↔ isEvenMark i j := by
    simp [Fin.ext_iff,Auxiliary170.even,isEvenMark,Auxiliary170.half,ContactGraph.cycle]; omega
  simp [evenN,markVector,List.count_cons,h0,he,add_comm]

private theorem oddN_eq (i : Fin (2*m)) (j : Fin m) :
    oddN i j = if isOddMark i j then 1 else 0 := by
  have h0 : (0 : Fin (2*m)) ≠ Auxiliary170.odd j := by
    rw [← Fin.val_ne_iff,Fin.val_zero]
    change 0 ≠ 2*j.val+1
    omega
  have he : i = Auxiliary170.odd j ↔ isOddMark i j := by
    simp [Fin.ext_iff,Auxiliary170.odd,isOddMark,Auxiliary170.half,ContactGraph.cycle]; omega
  simp [oddN,markVector,List.count_cons,h0,he]

private abbrev amp (L : ℕ) (β : ℝ≥0) (i : Fin (2*m)) (k : Freq) :=
  evenAmp L β (radius L β) (evenN i) i k

private theorem amp_one (L : ℕ) (β : ℝ≥0) (i : Fin (2*m)) (k : Freq) (j : Fin m)
    (hj : j ≠ 0) (he : ¬isEvenMark i j) (A : Shape) :
    amp L β i k j A = 1 := by
  simp only [amp,evenAmp,evenN_eq,ite_eq_right he,ite_eq_right hj,Nat.add_zero,cm,true_or,
    ite_true,pow_zero,mul_one]

private theorem leftFreq_eq (i : Fin (2*m)) (p k : Freq) (j : Fin m)
    (hj : j ≠ 0) (he : ¬isEvenMark i j) :
    leftFreq i p k j = incoming i p k j := by
  rcases lt_trichotomy j (Auxiliary170.half i) with h|h|h
  · simp [leftFreq,arc,delta,incoming,hj,h.ne,h,h.le]
  · have hh : (ContactGraph.cycle m).odd i = true := by
      cases h' : (ContactGraph.cycle m).odd i <;> [exact (he ⟨h,h'⟩).elim;rfl]
    simp [leftFreq,arc,delta,incoming,hh,← h,hj,add_comm]
  simp [leftFreq,arc,delta,incoming,h.ne',not_le.mpr h,not_lt.mpr h.le]

private structure Pattern (i : Fin (2*m)) (t : Fin m → ℕ → ℝ≥0) (J : Finset (Fin m)) : Prop where
  hm : 1424 ≤ 2*m
  hi : 0 < i.val
  card : J.card ≤ 1
  ht : ∀ j n, t j n ≤ 1
  sep : ∀ j ∈ J, i.val < 2*j.val+1 ∧ 2*j.val ≠ i.val ∧ 2*(j+1).val ≠ i.val ∧
    j ≠ 0 ∧ j+1 ≠ 0
  next : ∀ j ∈ J, j+1 ∉ J

variable {i : Fin (2*m)} {t : Fin m → ℕ → ℝ≥0} {J : Finset (Fin m)}

private theorem Pattern.locate (P : Pattern i t J) {j : Fin m} (hj : j ∈ J) :
    Auxiliary170.half i < j ∧ Auxiliary170.half i < j+1 ∧ j ≠ 0 ∧ j+1 ≠ 0 := by
  obtain ⟨hlt,hne,_,hj0,hj1⟩ := P.sep j hj
  have hh : Auxiliary170.half i < j := by simp [Fin.lt_def,Auxiliary170.half]; omega
  have hn : j < j+1 := by
    have hm := P.hm
    rw [← Fin.val_ne_iff,Fin.val_zero,Fin.val_add,show (1 : Fin m).val = 1 from by simp [Nat.mod_eq_of_lt (show 1 < m by omega)]] at hj1
    rw [Fin.lt_def,Fin.val_add,show (1 : Fin m).val = 1 from by simp [Nat.mod_eq_of_lt (show 1 < m by omega)]]
    by_cases hx : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hx]; omega
    rw [show j.val + 1 = m by omega,Nat.mod_self] at hj1
    contradiction
  exact ⟨hh,hh.trans hn,hj0,hj1⟩

private theorem Pattern.amplitudes (P : Pattern i t J) (L : ℕ) (β : ℝ≥0) (k : Freq)
    (j : Fin m) (hj : j ∈ J) (A : Shape) : amp L β i k j A = 1 ∧ amp L β i k (j+1) A = 1 := by
  obtain ⟨h,h',g,g'⟩ := P.locate hj
  exact ⟨amp_one _ _ _ _ _ g (fun he => h.ne' he.1) _,
    amp_one _ _ _ _ _ g' (fun he => h'.ne' he.1) _⟩

private theorem Pattern.freqs (P : Pattern i t J) (p k : Freq) {j : Fin m} (hj : j ∈ J) :
    incoming i p k j = p ∧ leftFreq i p k (j+1) = p ∧ arc i p k j = p := by
  obtain ⟨h,h',_,_⟩ := P.locate hj
  simp [incoming,leftFreq,delta,arc,not_le.mpr h,h'.ne',not_lt.mpr h.le,not_lt.mpr h'.le]

private abbrev diagAt (L : ℕ) (β : ℝ≥0) (i : Fin (2*m)) (p k : Freq) (j : Fin m) :=
  diagPair L β (qvec L β (incoming i p k j)) (amp L β i k j) (qvec L β (leftFreq i p k j))

private abbrev partAt (L : ℕ) (β : ℝ≥0) (i : Fin (2*m)) (p k : Freq)
    (t : Fin m → ℕ → ℝ≥0) (J : Finset (Fin m)) (j : Fin m) :=
  if j ∈ J then elem L β p (t j) (qvec L β p)
  else (if j-1 ∈ J then 1 else diagAt L β i p k j) *
    coeffAt L β (radius L β) (oddN i) i p k j

private theorem Pattern.test_row (P : Pattern i t J) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (p k : Freq) {j : Fin m} (hj : j ∈ J) :
    rows L β (cutLevel L β) (radius L β) (evenN i) (oddN i) i k t p j =
      mask L β (cutLevel L β) (amp L β i k j) (tester L β p (t j)) := by
  have hn := (P.locate hj).1.ne'
  have hn' : ¬ isOddMark i j := fun h => hn h.1
  have hodd : oddAmp L β (radius L β) (oddN i) i k j = cm L β (radius L β) 0 := by
    funext E; simp [oddAmp, oddN_eq,hn',hn]
  rw [rows,hodd,(P.freqs p k hj).2.2]
  have he : shapeBlock L β p (cm L β (radius L β) 0) (t j) = tester L β p (t j) :=
    funext fun A => funext fun C => (Auxiliary2974.WideBallTraceWordExpansion.cappedBlock_eq hL hb
      (radius L β) 0 (t j) (P.ht j) p A C).symm
  rw [he]

private theorem Pattern.factor (P : Pattern i t J) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (p k : Freq) :
    mainTrace L β (evenN i) (oddN i) i k t J p = ∏ j, partAt L β i p k t J j := by
  let u j := qvec L β (leftFreq i p k j)
  let v j := qvec L β (incoming i p k j)
  let M := amp L β i k
  let K j := tester L β p (t j)
  let c := coeffAt L β (radius L β) (oddN i) i p k
  let H j A C := M j A * (if j ∈ J then K j A C else c j * u j A * conj (v (j+1) C))
  have hm (j) : Auxiliary2986.LeadingMarkedTraceWord.Bounded (M j) := by
    have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
    exact ⟨_,pow_nonneg hr _,evenAmp_le hr _ _ _ _⟩
  have hK j (_ : j ∈ J) : Auxiliary2974.WideBallTraceWordExpansion.Bdd (K j) :=
    Auxiliary2974.WideBallTraceWordExpansion.act_bdd hL hb p (Real.rpow_nonneg hd.le _) 0 (t j) (P.ht j)
  have huv j (hj : j ∈ J) : u (j+1) = v j := by
    simp only [u,v,(P.freqs p k hj).1,(P.freqs p k hj).2.1]
  have hf := factor_mixed hb J P.next u v M K c (fun _ => (Q_data hb _).1)
    (fun _ => (Q_data hb _).1) hm hK (P.amplitudes L β k) huv
  have he j : leading L β (cutLevel L β) (radius L β) (evenN i) (oddN i) i k t J p j =
      mask L β (cutLevel L β) (M j) (if j ∈ J then K j else
        mixedRank L β (leftFreq i p k j) (incoming i p k (j+1)) (c j)) := by
    by_cases hj : j ∈ J
    · rw [leading,ite_eq_left hj,ite_eq_left hj]; exact P.test_row hL hb p k hj
    rw [leading,ite_eq_right hj,ite_eq_right hj,incoming_next]
  apply Eq.trans _ (hf.trans ?_)
  · refine tsum_congr fun A => ?_
    unfold terms
    simp_rw [he]
    by_cases hg : ∀ j, boundaryOverlapWeight L β (A j).val ≤ cutLevel L β
    · refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J <;> simp [mask,sandwich,hg,hj,u,v,qvec,Q,vec,mixedRank]
    push Not at hg
    obtain ⟨j,hj⟩ := hg
    have hn := not_le.mpr hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mask,sandwich,hn])]
    symm
    by_cases h : j ∈ J
    · have hh : j-1 ∉ J := fun hp => (show j ∉ J by simpa using P.next _ hp) h
      apply Finset.prod_eq_zero (Finset.mem_univ (j-1))
      simp [hh,v,qvec,Q,hn]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [h,u,qvec,Q,hn]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J
    · simp only [partAt,hj,ite_true,v,(P.freqs p k hj).1]; rfl
    simp only [partAt,hj,ite_false]; rfl

private abbrev diagModel (i : Fin (2*m)) (s : ℝ) (j : Fin m) :=
  (if j = 0 then s else 1) * (if isEvenMark i j then s else 1)

private theorem no_root_even (hi : 0 < i.val) : ¬ isEvenMark i 0 := by
  simp [isEvenMark,Auxiliary170.half,ContactGraph.cycle, Fin.ext_iff]
  omega

private theorem root_left (hi : 0 < i.val) (p k : Freq) : leftFreq i p k 0 = p+k := by
  by_cases hj : (0 : Fin m) = Auxiliary170.half i
  · have ho : (ContactGraph.cycle m).odd i = true := by
      cases he : (ContactGraph.cycle m).odd i
      · exact (no_root_even hi ⟨hj,he⟩).elim
      · rfl
    simp [leftFreq,arc,delta,← hj,ho,add_comm]
  have hh := lt_of_le_of_ne (Fin.zero_le _) hj
  simp [leftFreq,arc,delta,hj,hh]

private theorem diag_close (h : CoeffData L β D) (P : Pattern i t J)
    {p k : Freq} (hp : core L β p) (hk : core L β k) (hq : core L β (p+k)) (j : Fin m) :
    Close (if j-1 ∈ J then 1 else diagAt L β i p k j)
      (diagModel i (vertex L β p k) j : ℂ) (allowed D) (little L β) := by
  by_cases hprev : j-1 ∈ J
  · have hh : Auxiliary170.half i < j := by simpa using (P.locate hprev).2.1
    have hj : j ≠ 0 := by simpa using (P.locate hprev).2.2.2
    have hn : ¬ isEvenMark i j := fun h => hh.ne' h.1
    simp only [hprev,ite_true,diagModel,ite_eq_right hn,ite_eq_right hj,mul_one,Complex.ofReal_one]
    exact Close.same (by rw [norm_one]; linarith [h.ap]) h.ep.le
  rw [ite_eq_right hprev,diagAt]
  by_cases hroot : j = 0
  · subst j
    have hn := no_root_even P.hi
    have ha : amp L β i k 0 = fun A => conj (clipX L β k A) := by
      funext A
      rw [amp,evenAmp,evenN_eq,ite_eq_right hn,ite_eq_right hn]
      simp only [clipX,cm,ite_true, Nat.add_zero,mul_one,map_mul,pow_one]
      split_ifs <;> simp
    rw [ha,root_left P.hi,show incoming i p k 0 = p by simp [incoming]]
    simp only [diagModel,ite_true,ite_eq_right hn,mul_one]
    exact h.reverse_marked hp hk hq
  by_cases he : isEvenMark i j
  · have ha : amp L β i k j = clipX L β k := by
      funext A
      rw [amp,evenAmp,evenN_eq,ite_eq_left he,ite_eq_left he,ite_eq_right hroot,ite_eq_right hroot]
      simp only [clipX,Nat.zero_add,mul_one]
    have hl : leftFreq i p k j = p := by simp [leftFreq,arc,delta,he.1,he.2]
    have hr : incoming i p k j = p+k := ite_eq_left ⟨hroot,he.1.le⟩
    rw [ha,hl,hr]
    simp only [diagModel,ite_eq_right hroot,ite_eq_left he,one_mul]
    exact h.marked hp hk hq
  rw [show amp L β i k j = fun _ => 1 from funext (amp_one L β i k j hroot he),
    leftFreq_eq i p k j hroot he]
  simp only [diagModel,ite_eq_right hroot,ite_eq_right he,one_mul,Complex.ofReal_one]
  exact h.unit (by unfold incoming; split_ifs <;> assumption)

private abbrev oddModel (L : ℕ) (β : ℝ≥0) (i : Fin (2*m)) (p k : Freq) (j : Fin m) :=
  if isOddMark i j then F22.psiAtFrequency L β (p+k) * F22.psiAtFrequency L β p * vertex L β p k
  else psi L β (arc i p k j)

private theorem odd_close (h : CoeffData L β D) {p k : Freq}
    (hp : core L β p) (hk : core L β k) (hq : core L β (p+k)) (j : Fin m) (ho : isOddMark i j) :
    Close (coeffAt L β (radius L β) (oddN i) i p k j)
      (oddModel L β i p k j : ℂ) (allowed D * allowed D * allowed D)
      (little L β + little L β + little L β) := by
  let f := finLift (oddAmp L β (radius L β) (oddN i) i k j)
  have hf (A : Shape) : f A.val = clipX L β k A := by
    rw [show f A.val = _ from finLift_coe _ _,oddAmp,oddN_eq,ite_eq_left ho]
    unfold isOddMark at ho
    rw [ite_eq_left ho]
  have hu := (Auxiliary1208.mark_fin h.hb p).trans_lt ENNReal.one_lt_top
  have hb : ∀ A : Shape, ‖f A.val‖ ≤ radius L β := fun A => (hf A ▸ clipX_le h.hd k A)
  have he : clusterInner L β (normalizedMark L β (p+k)) (fun A => f A * normalizedMark L β p A) =
      diagPair L β (vec L β (p+k)) (clipX L β k) (vec L β p) := by
    rw [Auxiliary1208.inner_sum h.hb ((Auxiliary1208.mark_fin h.hb _).trans_lt ENNReal.one_lt_top)
      ((Auxiliary1208.size_bound h.hb (Real.rpow_nonneg h.hd.le _) hb).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu))]
    refine tsum_congr fun A => ?_
    simp only [hf,wt,vec,mul_assoc]
  have hθ : arc i p k j = p := by simp [arc,ho.1]
  have hδ : delta i k j = k := ite_eq_left ho
  simp only [oddModel,coeffAt,ite_eq_left ho,hθ,hδ,add_comm k p,bridge,Complex.ofReal_mul]
  rw [he,← Complex.ofReal_mul (F22.psiAtFrequency L β k)]
  exact ((h.ray hq).mul (h.ray hp)).mul (h.capped hp hk hq)

open Auxiliary2986.LeadingMarkedTraceWord (yp)
open Auxiliary2974.WideBallTraceWordExpansion (major psi_le)

private theorem Pattern.ideal (P : Pattern i t J) (L : ℕ) (β : ℝ≥0) (p k : Freq)
    (f : Fin m → ℝ) (j : Fin m) :
    idealAt i J f (F22.psiAtFrequency L β p) (F22.psiAtFrequency L β (p+k)) (vertex L β p k) j =
      if j ∈ J then psi L β p * f j else
        diagModel i (vertex L β p k) j * oddModel L β i p k j := by
  by_cases hj : j ∈ J
  · obtain ⟨hlt,_,hne,_⟩ := P.locate hj
    simp [idealAt, hj, hne, hlt.ne', not_lt.mpr hlt.le,psi]
  simp only [idealAt,ite_eq_right hj,mul_one,diagModel,oddModel,isEvenMark,isOddMark,psi,arc]
  by_cases he : j = Auxiliary170.half i
  · subst j
    by_cases h : (ContactGraph.cycle m).odd i = true
    · simp [h]
      have hx := yp L β p
      field_simp
    simp [Bool.eq_false_iff.mpr h]
  simp only [he,false_and,ite_false,mul_one]
  split_ifs <;> rfl

private abbrev envelope (D : ℝ) := allowed D * (allowed D * allowed D * allowed D)

private abbrev budgetAt (L : ℕ) (β : ℝ≥0) (D : ℝ) (i : Fin (2*m))
    (p k : Freq) (J : Finset (Fin m)) (j : Fin m) :=
  envelope D * (if j ∈ plain i J then psi L β (arc i p k j) else 1)

private theorem part_close (h : CoeffData L β D) (P : Pattern i t J)
    {p k : Freq} (hp : core L β p) (hk : core L β k) (hq : core L β (p+k))
    {ε : ℝ} (he : 0 ≤ ε) (f : Fin m → ℝ) (hf : ∀ j ∈ J, 0 ≤ f j ∧ f j ≤ 1)
    (ha : ∀ j ∈ J, ‖clusterInner L β (normalizedMark L β p)
      (markedBlock L β (fun η _ x y => (t j (pivotalDist η x y) : ℂ)) (normalizedMark L β p)) -
        ((psi L β p * f j : ℝ) : ℂ)‖ ≤ ε) (j : Fin m) :
    Close (partAt L β i p k t J j)
      (idealAt i J f (F22.psiAtFrequency L β p) (F22.psiAtFrequency L β (p+k)) (vertex L β p k) j : ℂ)
      (budgetAt L β D i p k J j) (4*(ε + little L β)) := by
  rw [P.ideal,partAt,budgetAt]
  have hA : 1 ≤ allowed D := by linarith [h.ap]
  have h3 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hA) hA
  have hl := h.ep
  by_cases hj : j ∈ J
  · have hn : j ∉ plain i J := by simp [plain,hj]
    rw [ite_eq_left hj,ite_eq_left hj,ite_eq_right hn,mul_one]
    have hy : ‖((psi L β p * f j : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf j hj).1)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hf j hj).2).trans (psi_le L β p)
    exact (h.test hp (t j) (P.ht j) hy he (ha j hj)).mono
      (le_mul_of_one_le_right (by linarith) h3) (by positivity) (by linarith)
  rw [ite_eq_right hj,ite_eq_right hj,Complex.ofReal_mul]
  have hd := diag_close h P hp hk hq j
  by_cases ho : isOddMark i j
  · have hn : j ∉ plain i J := by simp [plain,ho]
    rw [ite_eq_right hn,mul_one]
    exact (hd.mul (odd_close h hp hk hq j ho)).mono le_rfl (by positivity) (by linarith)
  have hn : j ∈ plain i J := by simp [plain,hj,ho]
  simp only [ite_eq_left hn,oddModel,coeffAt,ite_eq_right ho,envelope,mul_assoc]
  have hv : ‖(psi L β (arc i p k j) : ℂ)‖ ≤
      (allowed D * allowed D * allowed D) * psi L β (arc i p k j) := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) h3
  exact (hd.mul (Close.same hv (le_refl 0))).mono (by simp only [mul_assoc]; exact le_rfl)
    (by positivity) (by linarith)

private abbrev innerConst (m : ℕ) (D : ℝ) :=
  (envelope D ^ m * (4^2 * 24^4)) * ((m:ℝ)*4)

private theorem budget_prod (h : CoeffData L β D) (P : Pattern i t J)
    (hξ : 0 < corrLength L β) {p k : Freq} (hk : position L β k ≤ 1)
    (hp : position L β p ≤ wideScale L β) :
    (∏ j, budgetAt L β D i p k J j) ≤ envelope D ^ m * (4^2 * 24^4) * major L β p := by
  have hA : 0 ≤ allowed D := by linarith [h.ap]
  have hn : 0 ≤ psi L β p := sq_nonneg _
  have hc : 2 ≤ (plain i J).card := by have := plain_many i J P.card P.hm; omega
  unfold budgetAt
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,Finset.prod_ite_mem,Finset.univ_inter,
    mul_assoc (envelope D ^ m)]
  apply mul_le_mul_of_nonneg_left _ (by unfold envelope; positivity)
  calc
    _ ≤ ∏ _j ∈ plain i J, min 1 (4*psi L β p) :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => le_min (psi_le ..) (psi_arc hξ i p k hk _ le_rfl))
    _ ≤ min 1 (4*psi L β p) ^ 2 := by
      rw [Finset.prod_const]
      exact pow_le_pow_of_le_one (by positivity) (min_le_left ..) hc
    _ ≤ (4*psi L β p) ^ 2 := pow_le_pow_left₀ (by positivity) (min_le_right ..) _
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (major_bound hξ h.hd h.hd1 p hp) (by positivity)

open Auxiliary727 (freq)

private abbrev continuumModel (L : ℕ) (β : ℝ≥0) (i : Fin (2*m)) (k : Freq)
    (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ) (p : Freq) : ℂ :=
  ((profilePsi (freq L β k) ^ 2 * (profilePsi (freq L β p) ^ (2*m-i.val+1) *
    profilePsi (freq L β p + freq L β k) ^ (i.val+1) *
      ∏ j ∈ J, profile j (freq L β p)) : ℝ) : ℂ)

private theorem interior (h : CoeffData L β D) (P : Pattern i t J)
    (hξ : 0 < corrLength L β) (hr : 2 ≤ omega0 L β)
    (hchart : omega0 L β < Real.pi * corrLength L β)
    {k : Freq} (hk : position L β k ≤ 1)
    (hshift : ∀ p, position L β p ≤ innerScale L β → core L β p ∧ core L β (p+k))
    {ε : ℝ} (he : 0 ≤ ε) (profile : Fin m → Vec → ℝ)
    (hf : ∀ j ∈ J, Measurable (profile j) ∧ ∀ z, 0 ≤ profile j z ∧ profile j z ≤ 1)
    (ha : ∀ j ∈ J, ∀ p, core L β p → ‖clusterInner L β (normalizedMark L β p)
      (markedBlock L β (fun η _ x y => (t j (pivotalDist η x y) : ℂ)) (normalizedMark L β p)) -
        ((profilePsi (freq L β p)^2 * profile j (freq L β p) : ℝ) : ℂ)‖ ≤ ε)
    (p : Freq) (hp : position L β p ≤ innerScale L β) :
    ‖mainTrace L β (evenN i) (oddN i) i k t J p - continuumModel L β i k J profile p‖ ≤
      innerConst m D * (ε + little L β) * major L β p := by
  have hpk : freq L β (p+k) = freq L β p + freq L β k := by
    apply frequency_chart_add hξ
    rw [frequency_chart_norm hξ.le p,frequency_chart_norm hξ.le k]
    apply lt_of_le_of_lt _ hchart
    change position L β p + position L β k ≤ omega0 L β
    change position L β p ≤ omega0 L β / 2 at hp
    linarith
  let f j := profile j (freq L β p)
  obtain ⟨hp₁,hq⟩ := hshift p hp
  have hk' : core L β k := hk.trans (le_trans (by norm_num) hr)
  have hc := Close.prod (part_close h P hp₁ hk' hq he f (fun j hj => (hf j hj).2 _)
    (fun j hj => by rw [psi,Auxiliary727.psi_eq]; exact ha j hj p hp₁))
  have hid : (∏ j, (idealAt i J f (F22.psiAtFrequency L β p) (F22.psiAtFrequency L β (p+k))
      (vertex L β p k) j : ℂ)) = continuumModel L β i k J profile p := by
    rw [← Complex.ofReal_prod,vertex,ideal_product i J f (yp ..) (yp ..),
      Auxiliary727.psi_eq,Auxiliary727.psi_eq,Auxiliary727.psi_eq,hpk]
  have hpw := hp.trans ((half_le_self (Real.rpow_nonneg h.hd.le _)).trans
    (Real.rpow_le_rpow_of_exponent_ge h.hd h.hd1 (by norm_num) :
      omega0 L β ≤ wideScale L β))
  rw [P.factor h.hL h.hb h.hd,← hid]
  have hl := h.ep
  exact hc.diff.trans ((mul_le_mul_of_nonneg_right (budget_prod h P hξ hk hpw)
    (by positivity)).trans_eq (by unfold innerConst; ring))

private theorem inner_nonneg (m : ℕ) (hD : 4 ≤ D) : 0 ≤ innerConst m D := by
  have : 0 < D := by linarith
  unfold innerConst envelope allowed
  positivity

private theorem coefficient_data (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hb₀ : 0 < β) (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    {Cr Cv Cd V : ℝ} (hD : 4 ≤ D) (hr : Cr ≤ D) (hv : Cv ≤ D) (hc : Cd ≤ D) (hm : V ≤ D)
    (hsmall : flowLambda L β ≤ D⁻¹ ^ 50000)
    (hs : Auxiliary2986.LeadingMarkedTraceWord.TestSeries L β)
    (hmom : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^2) ≤ ENNReal.ofReal V)
    (hbad : (∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ cutLevel L β then 0 else Auxiliary1208.prob L β A) ≤
      ENNReal.ofReal (Cd * flowLambda L β ^ (59/100:ℝ)))
    (hrate : ∀ θ, position L β θ ≤ 2 * flowLambda L β ^ (-(1/1000000:ℝ)) →
      F22.operatorProfileError L β θ < ⊤ ∧
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| +
        |F22.scalarAttachmentRatio L β θ - 1| + (F22.operatorProfileError L β θ).toReal ≤
          Cr * flowLambda L β ^ (2/100000:ℝ))
    (hvertex : ∀ p k, (∀ θ ∈ [p,k,p+k], position L β θ ≤
        2 * flowLambda L β ^ (-(1/1000000:ℝ))) →
      ‖fullVertex L β p k - (vertex L β p k : ℂ)‖ ≤
        Cv * (flowLambda L β ^ (-(1/1000000:ℝ)))^2 * flowLambda L β ^ (2/100000:ℝ)) :
    CoeffData L β D := by
  have hD' : 0 < D := by linarith
  have hΩ (θ : Freq) (hθ : core L β θ) : position L β θ ≤ 2 * flowLambda L β ^ (-(1/1000000:ℝ)) := by
    rw [show -(1/1000000:ℝ) = -0.000001 by norm_num]
    exact le_trans hθ (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hr' := mul_le_mul_of_nonneg_right hr
    (Real.rpow_nonneg hd.le (2 / 100000 : ℝ))
  refine ⟨hL,hb,hb₀,hd,hd1,hD,hs,?_,hmom.trans (ENNReal.ofReal_le_ofReal hm),
    hbad.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))),?_,?_⟩
  · have hz := hrate 0 (hΩ 0 (by simp [core,torusFreqNorm]; unfold omega0; positivity))
    apply (ENNReal.toReal_le_toReal hz.1.ne ENNReal.one_ne_top).mp
    rw [ENNReal.toReal_one]
    have hx := Auxiliary2986.LeadingMarkedTraceWord.small_rate hd hD' hsmall
    rw [show (0.00002:ℝ) = 2/100000 by norm_num] at hx
    exact (le_add_of_nonneg_left (by positivity)).trans (hz.2.trans (hr'.trans hx))
  · intro θ hθ
    have hz := hrate θ (hΩ θ hθ)
    exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hz.2.trans (hr'.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) hD'.le)))
  intro p k hp hk hpk
  have hx := hvertex p k (by
    intro θ hθ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hθ
    rcases hθ with rfl|rfl|rfl <;> apply hΩ <;> assumption)
  rw [mul_assoc,← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd] at hx
  exact hx.trans ((mul_le_mul_of_nonneg_right hv (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) hD'.le))

open Auxiliary2974.WideBallTraceWordExpansion (capWeight)
private abbrev goodTrace (L : ℕ) (β : ℝ≥0) (i : Fin (2*m)) (k : Freq) (t : Fin m → ℕ → ℝ≥0) :=
  phaseWord L β i k t (fun j A => if boundaryOverlapWeight L β A ≤ cutLevel L β then
    capWeight L β (radius L β) (evenN i j) A else 0)
      (fun j A => capWeight L β (radius L β) (oddN i j) A)

private theorem goodTrace_eq (h : CoeffData L β D) (P : Pattern i t J) (k : Freq)
    (hs : ∀ j A C, Summable (Auxiliary170.term L β 0 (oddN i j) (t j) A C))
    (hw : Summable (Auxiliary170.word L β (evenN i) (oddN i) t 0)) (p : Freq) :
    goodTrace L β i k t p = exactTrace L β (evenN i) (oddN i) i k t p := by
  have he (a : Fin m → ℕ) j A : capWeight L β (radius L β) (a j) A ≤ fullAt L β a j A := by
    unfold capWeight
    split <;> [exact le_rfl; exact bot_le]
  unfold goodTrace
  rw [phaseWord_eq_trace h.hL h.hb i k (evenN i) (oddN i) t P.ht hs hw _ _
    (fun j A => by split <;> [exact he _ _ _; exact bot_le]) (he _)]
  exact trace_rows L β (cutLevel L β) (radius L β) (evenN i) (oddN i) i k t p

private theorem total_nonneg (m : ℕ) {C X D Ct : ℝ} (hc : 0 ≤ C) (hd : 4 ≤ D) (ht : 0 ≤ Ct) :
    0 ≤ totalCost m C X (innerConst m D) Ct := by
  have ha := inner_nonneg m hd
  unfold totalCost cost outerCost continuumC4
  positivity

end
end Z6.Auxiliary2984.TwoFrequencyMarkedCycleProfile
