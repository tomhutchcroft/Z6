module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.FlowVariables
import Z6.Cycles.GraphCore
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import TauCeti.Analysis.Fourier.Monomial

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2702

section Auxiliary2973
open Auxiliary170 Auxiliary1034

private theorem energy_scale {B B' c x G : ℝ} (hB' : 0 ≤ B') (hB : B' ≤ B)
    (hc : 0 < c) (hx : 0 < x) (hx₁ : x ≤ 1) (hG : c * x ≤ G) :
    B' * G ^ (-(3 : ℤ)) ≤ (Real.sqrt (B * c⁻¹ ^ 3) * x ^ (-2 : ℝ)) ^ 2 := by
  have hB₀ : 0 ≤ B := hB'.trans hB
  have hG' : 0 < G := (mul_pos hc hx).trans_le hG
  have hinv : G⁻¹ ≤ c⁻¹ * x⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hc hx) hG
  have hxinv : 1 ≤ x⁻¹ := by simpa using inv_anti₀ hx hx₁
  rw [zpow_neg, zpow_ofNat, ← inv_pow, Real.rpow_neg hx.le, Real.rpow_two, ← inv_pow,
    mul_pow, Real.sq_sqrt (by positivity : 0 ≤ B * c⁻¹ ^ 3), ← pow_mul]
  calc
    _ ≤ B * (c⁻¹ * x⁻¹) ^ 3 :=
      mul_le_mul hB (pow_le_pow_left₀ (inv_nonneg.mpr hG'.le) hinv _) (by positivity)
        (hB'.trans hB)
    _ = (B * c⁻¹ ^ 3) * (x⁻¹)^3 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxinv (by decide)) (by positivity)

private theorem tail_scale {x ν D C : ℝ} {Q n : ℕ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hQ : 1 ≤ ν * Q - 2 * n) :
    x ^ (ν * Q) * ((D * x ^ (-2 : ℝ))^n * C) ≤ D^n * C * x := by
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
  calc
    _ = (D^n * C) * (x ^ (ν * Q) * x ^ ((-2 : ℝ) * n)) := by ring
    _ = (D^n * C) * x ^ (ν * Q - 2 * n) := by rw [← Real.rpow_add hx]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx₁ hQ) (by positivity)

private theorem bound_site_moment {m k : ℕ} [NeZero m] [NeZero (k+k)] (hm : k+k+2 ≤ m)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {D : ℝ} (hD : 0 ≤ D) {q : ℕ} (hzero : Bounds L β 0 0 D)
    (heven : Bounds L β q 0 D) (hodd : Bounds L β 0 q D) (i : Fin (2*m)) :
    normalizedMass L β (fun A => volumeMark L β q (A i)) ≤
      ENNReal.ofReal (D^(m-(k+k))) * vol (m := k+k) L β 0 0 := by
  let F (j : Fin (2*m)) := normalizedMass L β (fun A => volumeMark L β q (A j))
  have hs : spike (half i) 0 = 0 := by funext j; simp [spike]
  rcases site_parity i with hi | hi
  · calc
      F i = F (even (half i)) := congrArg F hi
      _ = vol L β (spike (half i) q) 0 := (marked_site L β q (half i)).1.symm
      _ ≤ _ := by simpa only [hs] using
        high_moment (m := m) (k := k) (a := q) (b := 0) hm hL hb (half i) hD hzero heven
  · calc
      F i = F (odd (half i)) := congrArg F hi
      _ = vol L β 0 (spike (half i) q) := (marked_site L β q (half i)).2.symm
      _ ≤ _ := by simpa only [hs] using
        high_moment (m := m) (k := k) (a := 0) (b := q) hm hL hb (half i) hD hzero hodd

end Auxiliary2973

theorem stopped_facts {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : (1 / 2 : ℝ) ≤ β) :
    0 < chiReal L β ∧ 0 < flowLambda L β ∧ 0 < corrLength L β ∧
      flowLambda L β = continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ0 : (0 : ℝ) < β := by linarith
  have hχ := chiReal_pos hβ'
  have hS := flowS_pos hL hβ0 hβ'
  have hxdef : flowS L β = xiSqReal L β / chiReal L β := rfl
  have hx : 0 < xiSqReal L β := by
    rw [hxdef] at hS
    exact (div_pos_iff_of_pos_right hχ).mp hS
  have hξ : corrLength L β ^ 2 = xiSqReal L β :=
    Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine ⟨hχ, flowLambda_pos hL hβ0 hβ', Real.sqrt_pos.mpr hx, ?_⟩
  have h6 : corrLength L β ^ 6 = xiSqReal L β ^ 3 := by
    rw [← hξ]; ring
  rw [h6]
  unfold flowLambda flowV flowS
  field_simp

section Exposure
open Auxiliary1294
open Auxiliary170 hiding prob
open Auxiliary1034 (prob)

noncomputable section
variable {L : ℕ} {β : ℝ≥0}
variable {k : ℕ} [NeZero k]

private abbrev G (k : ℕ) := ContactGraph.cycle k
private abbrev Vert (a : Fin (2*k) → ℕ) := (j : Fin (2*k)) → Fin (a j) → Pt
private abbrev W {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset Pt) (v : (i : Fin n) → Fin (a i) → Pt) :=
  ∏ i, ∏ s, if v i s ∈ A i then (1:ℝ≥0∞) else 0
private theorem count {n : ℕ} {Y : Fin n → Type} (w : (i : Fin n) → Y i → ℝ≥0∞)
    (j : Fin n) (f : Y j → ℝ≥0∞) :
    (∑' v : (i : Fin n) → Y i, (∏ i, w i (v i)) * f (v j)) =
    (∏ i ∈ Finset.univ.erase j, ∑' x, w i x) * ∑' x, w j x * f x := by
  let g : (i : Fin n) → Y i → ℝ≥0∞ := Function.update w j (fun x => w j x * f x)
  have e (v : (i : Fin n) → Y i) : (∏ i, w i (v i)) * f (v j) = ∏ i, g i (v i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← Finset.prod_erase_mul _ (fun i => g i (v i)) (Finset.mem_univ j), mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by rw [show g i = w i from Function.update_of_ne (Finset.mem_erase.mp hi).1 ..]
    · simp [g]
  simp_rw [e]
  rw [prod_tsum_weights, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [show g i = w i from Function.update_of_ne (Finset.mem_erase.mp hi).1 ..]
  · simp [g]

private theorem labels_bound {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset Pt) (j : Fin n)
    (s : Fin (a j)) (f : Pt → ℝ≥0∞) {P : ℝ≥0∞} (cap : ∀ i, ((A i).card : ℝ≥0∞) ≤ P) :
    (∑' v, W a A v * f (v j s)) ≤ P ^ ((∑ i, a i) - 1) * ∑ v ∈ A j, f v := by
  let w i (v : Fin (a i) → Pt) := ∏ t, if v t ∈ A i then (1:ℝ≥0∞) else 0
  let u (i : Fin n) (x : Pt) := if x ∈ A i then (1:ℝ≥0∞) else 0
  have hu i (g : Pt → ℝ≥0∞) : (∑' x, u i x * g x) = ∑ x ∈ A i, g x := by
    rw [tsum_eq_sum (s := A i) (fun x hx => by simp [u,hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [u,hx]
  have he i : (∑' x, u i x) = (A i).card := by simpa using hu i (fun _ => 1)
  have hw i : (∑' v, w i v) = ((A i).card : ℝ≥0∞)^a i := by
    rw [show w i = fun v => ∏ t, u i (v t) from rfl]
    simp [prod_tsum_weights (fun _ : Fin (a i) => u i), he]
  rw [count w j (fun v => f (v s)), count (fun _ : Fin (a j) => u j) s f]
  simp only [hw, hu, he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_erase_add _ a (Finset.mem_univ j), Nat.add_sub_assoc (by have := s.isLt; omega : 1 ≤ a j), pow_add,
    ← Finset.prod_pow_eq_pow_sum, ← mul_assoc]
  gcongr <;> apply cap

private abbrev contacts (L : ℕ) (A : Tuple k) (ℓ : Labels k) :=
  ∏ e, edgeWeight L (A e) (A (finRotate (2*k) e)) (ℓ e)
private abbrev eff (A : Tuple k) (ω : Option (Fin (2*k)) → Config) (i : Fin (2*k)) := effective A i (ω (some i))
private abbrev val (L : ℕ) (β : ℝ≥0) (f : (Fin (2*k) → Config) → Tuple k → Labels k → ℝ≥0∞) :=
  ∫⁻ ω, ∑' A : Tuple k, if (∀ i, rowLaw A i (ω (some i))) ∧ 0 ∈ A (even 0) then
    (∑' ℓ, contacts L A ℓ * f (eff A ω) A ℓ) / ((A (even 0)).card : ℝ≥0∞) else 0
  ∂Measure.pi fun _ => percolationMeasure L β
private abbrev oneTest (i l : Fin k) (Z P : ℝ≥0∞) (η : Fin (2*k) → Config) (A : Tuple k) (ℓ : Labels k) :=
  cost Z P (A (even l)) (η (odd i)) (A (odd i)) (ℓ (even i)).2 (ℓ (odd i)).1

-- Resolve the two labels of each odd site and integrate its own configuration.
private theorem formula (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (i l : Fin k) (Z P : ℝ≥0∞) :
    val L β (oneTest i l Z P) / Auxiliary1034.units L β k =
      Auxiliary1294.trace L β 0 (mid L β i l (middle L β Z P)) / unit L β := by
  let f (B : Finset Pt) (j : Fin k) : Cost := if j = i then cost Z P B else fun _ _ _ _ => 1
  let F := fun (A : Tuple k) (ℓ : Labels k) (j : Fin (2*k)) (ω : Config) =>
    if j = odd i then oneTest i l Z P (fun m => effective A m ω) A ℓ else 1
  have hm A ℓ j : Measurable (fun ω => if rowLaw A j ω then F A ℓ j ω else 0) := by
    apply Measurable.ite
    · unfold rowLaw; split
      · exact Auxiliary45.measurableSet_mem_clustersOff _ _
      · simpa only [clustersOff_empty] using Auxiliary45.measurableSet_mem_clustersOff ∅ (A j)
    · unfold F; split
      · simp only [oneTest, effective, show (G k).odd (odd i) = true by simp [G, ContactGraph.cycle, odd], ite_true]
        exact (cost_meas Z P _ _ _ _).comp (measurable_closeAt _)
      · exact measurable_const
    · exact measurable_const
  have eq := expose_coordinates (e := 2*k) (percolationMeasure L β) (even 0) rowLaw F (contacts L) hm
  have e (A : Tuple k) (ℓ : Labels k) (ω : Option (Fin (2*k)) → Config) :
      (∏ j, F A ℓ j (ω (some j))) = oneTest i l Z P (eff A ω) A ℓ := by
    rw [Finset.prod_eq_single (odd i) (fun j _ h => by simp [F,h]) (by simp)]
    simp [F, oneTest, eff]
  simp_rw [e] at eq
  rw [val, eq]
  let D (B E C Y : Finset Pt) j (a b : EdgeLabels) := edgeWeight L B E a * edgeWeight L E C b *
    ∫⁻ ω, obs (B ∪ C) E (f Y j) a.2 b.1 ω ∂percolationMeasure L β
  let H (B : Fin k → Finset Pt) (O : Fin k → Finset Pt) j a b :=
    Auxiliary93.shapeProb L β ∅ (B j) * D (B j) (O j) (B (j+1)) (B l) j a b
  have pair (A : Tuple k) (ℓ : Labels k) :
      contacts L A ℓ * (∏ j, ∫⁻ ω, if rowLaw A j ω then F A ℓ j ω else 0 ∂percolationMeasure L β) =
        ∏ j, H (A ∘ even) (A ∘ odd) j (ℓ (even j)) (ℓ (odd j)) := by
    have he j : (∫⁻ ω, if rowLaw A (even j) ω then F A ℓ (even j) ω else 0 ∂percolationMeasure L β) =
        Auxiliary93.shapeProb L β ∅ (A (even j)) := by
      have h : even j ≠ odd i := by intro he; have := congrArg Fin.val he; simp only [even,odd] at this; omega
      rw [Auxiliary93.shapeProb, ← lintegral_indicator_one (Auxiliary45.measurableSet_mem_clustersOff ..)]
      simp only [F,h,ite_false]; simp [rowLaw,ContactGraph.cycle,even,clustersOff_empty,Set.indicator_apply]
    have ho j : (∫⁻ ω, if rowLaw A (odd j) ω then F A ℓ (odd j) ω else 0 ∂percolationMeasure L β) =
        ∫⁻ ω, obs (A (even j) ∪ A (even (j+1))) (A (odd j)) (f (A (even l)) j)
          (ℓ (even j)).2 (ℓ (odd j)).1 ω ∂percolationMeasure L β := by
      have hij : odd j = odd i ↔ j = i := by simp [odd, Fin.ext_iff]
      have hp : (ContactGraph.cycle k).odd (odd j) = true := by simp [ContactGraph.cycle,odd]
      refine lintegral_congr fun ω => ?_
      by_cases h : j = i
      · subst i; simp [obs,f,F,rowLaw,hp,oneTest,effective,odd_neighbours]
      · simp [obs,f,F,rowLaw,hp,hij,h,odd_neighbours]
    simp only [contacts, prod_pairs, ← Finset.prod_mul_distrib, rotate_even, rotate_odd, he, ho]
    exact Finset.prod_congr rfl fun j _ => by dsimp only [H, D, Function.comp_apply]; ac_rfl
  simp_rw [pair, row_split (H _ _)]
  let Q (B O : Fin k → Finset Pt) := if 0 ∈ B 0 then (∏ j, ∑' a, ∑' b, H B O j a b) / ((B 0).card : ℝ≥0∞) else 0
  erw [tsum_twoRows Q]
  refine Eq.trans (Eq.trans ?_ (normalize (k := k) hL hb (fun B j => kr L β (f (B l) j) (B j) (B (j+1))))) ?_
  · congr 1
    refine tsum_congr fun B => ?_
    unfold Q H
    split
    · simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      rw [prod_tsum_weights (fun j E => ∑' a, ∑' b,
        Auxiliary93.shapeProb L β ∅ (B j) * D (B j) E (B (j+1)) (B l) j a b)]
      simp only [D, kr, ENNReal.tsum_mul_left]
    · simp
  · congr 1
    apply congrArg (Auxiliary1294.trace L β (0 : Fin k))
    funext v
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst j; simp [f,middle]
    · simp [f,hj,edge,Kpos,kr,J,obs,offTest]

private abbrev hit (η : Config) (V B : Finset Pt) := ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ B, path η x y z
private abbrev ind (η : Config) (V B : Finset Pt) : ℝ≥0∞ := if hit η V B then 1 else 0
private abbrev labels (i : Fin k) {a : Fin (2*k) → ℕ} (ℓ : Labels k) (v : Vert a) :=
  insert (ℓ (even i)).2 (insert (ℓ (odd i)).1 (Finset.univ.image (v (odd i))))
private abbrev event (b : Bool) (a : Fin (2*k) → ℕ) (i l : Fin k) (d : ℝ≥0∞) : LabelledTest (G k) a :=
  fun η A ℓ v => if b then d * ∑ w ∈ A (odd i), ind (η (odd i)) (insert w (labels i ℓ v)) (A (even l))
    else ind (η (odd i)) (labels i ℓ v) (A (even l))

private theorem anchored {η : Config} {x : Pt} {V E B : Finset Pt} (hx : x ∈ E)
    (hE : (E : Set Pt) ∈ clusters η) (hV : V ⊆ E)
    (r : ℝ≥0∞) (hr : ∀ v ∈ V, localCount B E η x v ≤ r) :
    ind η V B ≤ r := by
  unfold ind; split
  · rename_i h
    obtain ⟨u,hu,v,hv,z,hz,p,hp,hz'⟩ := h
    obtain ⟨a, he⟩ := hE
    have reach {t : Pt} (ht : t ∈ E) : (TreeWitnesses.openGraph η).Reachable a t :=
      (SimpleGraph.reachable_iff_reflTransGen ..).mpr (show t ∈ cluster η a by rw [he]; exact ht)
    have hze : z ∈ E := by
      change z ∈ (E : Set Pt)
      rw [← he]
      exact (SimpleGraph.reachable_iff_reflTransGen ..).mp ((reach (hV hu)).trans (p.takeUntil z hz').reachable)
    have aux (t : Pt) (ht : t ∈ V) (ht' : path η x t z) : 1 ≤ r := by
      refine le_trans ?_ (hr t ht)
      exact le_trans (by simp [hz,yes,ht']) (Finset.single_le_sum (f := fun w => if w ∈ B then yes η x t w else 0) (fun _ _ => zero_le) hze)
    exact (simple_path_union _ ((reach hx).symm.trans (reach (hV hu))) p hp z hz').elim (aux u hu) (aux v hv)
  · exact zero_le

private theorem hit_bound {η : Config} {x y : Pt} {V E B : Finset Pt} (hx : x ∈ E) (hy : y ∈ E)
    (hE : (E : Set Pt) ∈ clusters η) (hV : V ⊆ E) (r : ℝ≥0∞) (hr : ∀ v ∈ V, localCount B E η x v ≤ r) :
    ind η (insert x (insert y V)) B ≤ localCount B E η x y + r := by
  apply anchored hx hE (Finset.insert_subset hx (Finset.insert_subset hy hV))
  intro v hv
  simp only [Finset.mem_insert] at hv
  rcases hv with rfl | rfl | h
  · obtain ⟨a,he⟩ := hE
    have reach {t : Pt} (ht : t ∈ E) : (TreeWitnesses.openGraph η).Reachable a t :=
      (SimpleGraph.reachable_iff_reflTransGen ..).mpr (show t ∈ cluster η a by rw [he]; exact ht)
    obtain ⟨q,hq⟩ := ((reach hx).symm.trans (reach hy)).exists_isPath
    refine le_self_add.trans' (Finset.sum_le_sum fun z _ => ?_)
    unfold yes
    split_ifs <;> try simp_all only [le_refl,zero_le]
    rename_i h _
    obtain ⟨p,hp,hz⟩ := h
    rw [show p = .nil by simpa using hp] at hz
    simp at hz
    subst z
    exact absurd (show path η v y v from ⟨q,hq,q.start_mem_support⟩) (by assumption)
  · exact le_self_add
  · exact (hr v h).trans le_add_self

-- On the cap, sum first over any mark chosen as an endpoint. The other marks cost at most P each.
private theorem cap_sum {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset Pt) (j : Fin n)
    (hj : a j ≤ 2) (hn : 2 ≤ ∑ i, a i) {P : ℝ≥0∞} (cap : ∀ i, ((A i).card : ℝ≥0∞) ≤ P)
    {η : Config} {x y : Pt} (hx : x ∈ A j) (hy : y ∈ A j) (hE : (A j : Set Pt) ∈ clusters η)
    (B : Finset Pt) (hB : (B.card : ℝ≥0∞) ≤ P) {Z H : ℝ≥0∞} (hH : 1 ≤ H) (hP : P = H * Z) (hZ : Z ≠ 0) (hZ' : Z ≠ ⊤) (b : Bool) :
    let V := fun v : (i : Fin n) → Fin (a i) → Pt => insert x (insert y (Finset.univ.image (v j)))
    (∑' v, W a A v * (if b then H / Z * ∑ w ∈ A j, ind η (insert w (V v)) B else ind η (V v) B)) ≤
      4 * H^2 * P^(∑ i, a i) * cost Z P B η (A j) x y := by
  intro V
  let N := ∑ i, a i
  let F := localCount B (A j) η x
  let T := ∑ w ∈ A j, F w
  let U (v : (i : Fin n) → Fin (a i) → Pt) := ∑ s, F (v j s)
  have pt v : W a A v * (if b then H / Z * ∑ w ∈ A j, ind η (insert w (V v)) B else ind η (V v) B) ≤
      W a A v * (H^2 * (F y + U v) + H^2 * (T / Z)) := by
    by_cases hv : ∀ s, v j s ∈ A j
    · have hsub : Finset.univ.image (v j) ⊆ A j := Finset.image_subset_iff.mpr fun s _ => hv s
      have hu : ∀ w ∈ Finset.univ.image (v j), F w ≤ U v := by
        intro w hw; obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
        exact Finset.single_le_sum (f := fun t => F (v j t)) (fun _ _ => zero_le) hs
      apply mul_le_mul_right
      cases b
      · exact (hit_bound hx hy hE hsub _ hu).trans ((le_mul_of_one_le_left' (one_le_pow₀ hH)).trans le_self_add)
      have hh : H ≤ H^2 := by rw [sq]; exact le_mul_of_one_le_left' hH
      calc
        _ ≤ H / Z * ∑ w ∈ A j, (F y + U v + F w) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun w hw => ?_) _
          simp only [V, Finset.insert_comm w x, Finset.insert_comm w y, add_assoc]
          refine hit_bound hx hy hE (Finset.insert_subset hw hsub) _ fun t ht => ?_
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact le_add_self
          · exact (hu t ht).trans le_self_add
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc]
          refine add_le_add (mul_le_mul_left ((mul_le_mul_right (cap j) _).trans_eq ?_) _) ?_
          · rw [hP, div_eq_mul_inv, sq, mul_mul_mul_comm, ENNReal.inv_mul_cancel hZ hZ', mul_one]
          · rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm H, mul_assoc]; exact mul_le_mul_left hh _
    · push Not at hv; obtain ⟨s,hs⟩ := hv
      have hw : W a A v = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs))
      simp [hw]
  have hw : (∑' v, W a A v) ≤ P^N := by
    unfold W; rw [Auxiliary170.count_vertices, show N = ∑ i, a i from rfl, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => pow_le_pow_left' (cap i) _
  have hu : (∑' v, W a A v * U v) ≤ 2 * (P^N * (T/Z)) := by
    simp only [U, Finset.mul_sum, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine (Finset.sum_le_sum (fun s _ => labels_bound a A j s F cap)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul' (by exact_mod_cast hj) ?_
    have hp : P = H * Z := hP
    rw [show P^N = P^(N-1)*P by rw [← pow_succ, Nat.sub_add_cancel (by unfold N; omega)], mul_assoc]
    refine mul_le_mul_right ?_ _
    change T ≤ P * (T / Z)
    rw [hp, mul_assoc, ENNReal.mul_div_cancel hZ hZ']
    exact le_mul_of_one_le_left' hH
  refine (tsum_le_tsum pt).trans ?_
  simp only [mul_add, mul_left_comm (W a A _) (H^2), tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [cost, ite_eq_left hB]
  grw [hu, hw]
  change _ ≤ 4 * H^2 * P^N * (F y + T/Z)
  apply le_of_le_of_eq (le_self_add (b := 3 * H^2 * P^N * F y + H^2 * P^N * (T/Z)))
  ring

private abbrev big (L : ℕ) (β : ℝ≥0) (q : ℕ) (A : Tuple k) :=
  ∑ i, volumeMark L β q (A i)
-- Outside the cap, charge the largest site. Its extra Q powers pay for the tail.
private theorem atom (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin (2*k) → ℕ)
    (ha : ∀ i, a i ≤ 2) (hn : 2 ≤ ∑ i, a i) (hn' : ∑ i, a i ≤ 4)
    (i l : Fin k) (b : Bool) (Q : ℕ) (H : ℝ≥0∞) (hH : 1 ≤ H) (hH' : H ≠ ⊤)
    (A : Tuple k) (η : Fin (2*k) → Config) (ℓ : Labels k) (hE : (A (odd i) : Set Pt) ∈ clusters (η (odd i)))
    (hc : contacts L A ℓ ≠ 0) :
    let Z := ENNReal.ofReal (zetaReal L β)
    (∑' v, W a A v * event b a i l (H/Z) η A ℓ v) / Z^(∑ j, a j) ≤
      4 * H^6 * oneTest i l Z (H*Z) η A ℓ + (H^Q)⁻¹ * big L β (Q+6) A := by
  intro Z
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hZ : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hz).ne'
  have hZ' : Z ≠ ⊤ := ENNReal.ofReal_ne_top
  let N := ∑ j, a j
  have cancel (R : ℝ≥0∞) : (R*Z)^N / Z^N = R^N := by
    rw [mul_pow, ENNReal.mul_div_cancel_right (pow_ne_zero _ hZ) (ENNReal.pow_ne_top hZ')]
  by_cases h : ∀ j, ((A j).card : ℝ≥0∞) ≤ H * Z
  · have mem j : (ℓ j).1 ∈ A j ∧ (ℓ j).2 ∈ A (finRotate (2*k) j) := by
      by_contra hh; exact hc (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hh))
    have hx := (mem (even i)).2
    rw [rotate_even] at hx
    refine le_self_add.trans' ((ENNReal.div_le_div_right
      (cap_sum a A (odd i) (ha _) hn h hx (mem (odd i)).1 hE (A (even l)) (h _) hH rfl hZ hZ' b) _).trans ?_)
    change 4 * H^2 * (H*Z)^N * oneTest i l Z (H*Z) η A ℓ / Z^N ≤ _
    rw [div_eq_mul_inv, mul_right_comm, mul_assoc (4 * _), ← div_eq_mul_inv, cancel, mul_assoc 4, ← pow_add]
    exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_right' hH (by unfold N; omega)) _) _
  · let z j := (A j).card / Z
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
    have cap t : ((A t).card : ℝ≥0∞) ≤ z j * Z := by
      rw [← ENNReal.div_le_iff hZ hZ']
      exact hj t (Finset.mem_univ t)
    have hmax : H ≤ z j := le_of_not_ge fun hle => h (fun t => (cap t).trans (mul_le_mul_left hle Z))
    have h1 := hH.trans hmax
    have he v : event b a i l (H/Z) η A ℓ v ≤ z j ^ 2 := by
      cases b
      · exact (show ind _ _ _ ≤ 1 by unfold ind; split <;> simp).trans (one_le_pow₀ h1)
      · refine (mul_le_mul_right (Finset.sum_le_sum (fun w (_ : w ∈ A (odd i)) =>
          show ind (η (odd i)) (insert w (labels i ℓ v)) (A (even l)) ≤ 1 by unfold ind; split <;> simp)) _).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, sq]
        refine (mul_le_mul' (ENNReal.div_le_div_right hmax Z) (cap (odd i))).trans_eq ?_
        rw [div_eq_mul_inv, mul_mul_mul_comm, ENNReal.inv_mul_cancel hZ hZ', mul_one]
    have hw : (∑' v, W a A v) ≤ (z j*Z)^N := by
      unfold W N; rw [Auxiliary170.count_vertices, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun t _ => pow_le_pow_left' (cap t) _
    refine le_add_self.trans' ((ENNReal.div_le_div_right (tsum_le_tsum (fun v => mul_le_mul_right (he v) (W a A v))) _).trans ?_)
    rw [ENNReal.tsum_mul_right, div_eq_mul_inv, mul_right_comm]
    refine (mul_le_mul_left (mul_le_mul_left hw (Z^N)⁻¹) (z j^2)).trans ?_
    rw [← div_eq_mul_inv, cancel, ← pow_add]
    have hv : volumeMark L β (Q+6) (A j) = z j^(Q+6) := by
      simp [volumeMark, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, z, Z,
        ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) hz.le), ENNReal.ofReal_div_of_pos hz]
    refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum (f := fun t => volumeMark L β (Q+6) (A t)) (fun _ _ => zero_le) (Finset.mem_univ j)) _)
    rw [hv, pow_add _ Q 6, ← mul_assoc]
    exact le_trans (pow_le_pow_right' h1 (show N+2 ≤ 6 by unfold N; omega)) (le_mul_of_one_le_left' (by
      rw [← ENNReal.inv_mul_cancel (pow_ne_zero Q (zero_lt_one.trans_le hH).ne') (ENNReal.pow_ne_top hH')]
      exact mul_le_mul_right (pow_le_pow_left' hmax Q) _))

private theorem estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < flowLambda L β)
    (a : Fin (2*k) → ℕ) (ha : ∀ i, a i ≤ 2) (hn : 2 ≤ ∑ i, a i) (hn' : ∑ i, a i ≤ 4)
    (i l : Fin k) (b : Bool) (Q : ℕ) (H : ℝ≥0∞) (hH : 1 ≤ H) (hH' : H ≠ ⊤) :
    let Z := ENNReal.ofReal (zetaReal L β)
    ENNReal.ofReal (exposureIe L β (G k) (even 0) a (event b a i l (H/Z))) ≤
    4 * H^6 * (Auxiliary1294.trace L β 0 (mid L β i l (middle L β Z (H*Z))) / unit L β) +
      (H^Q)⁻¹ * ∑ j : Fin (2*k), Auxiliary1034.normalizedMass L β (fun A => volumeMark L β (Q+6) (A j)) := by
  intro Z
  let U := Auxiliary1034.units L β k
  let R := Z^(∑ i, a i)
  let f := oneTest i l Z (H*Z)
  let g := big (k := k) L β (Q+6)
  let ev := event b a i l (H/Z)
  have hunit : ENNReal.ofReal (exposureUnit L β (G k) a) = U * R := by
    have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
    unfold U R Z Auxiliary1034.units G
    rw [← ENNReal.ofReal_pow hz.le, ← ENNReal.ofReal_mul' (pow_nonneg hz.le _)]
    simp only [exposureUnit, Finset.sum_const_zero, Nat.cast_zero, zero_sub, zpow_sub₀ hz.ne', zpow_natCast, zpow_neg, div_eq_mul_inv]
    rw [mul_right_comm, mul_assoc]; rfl
  have he : (∑ j, Auxiliary1034.normalizedMass L β (fun A : Tuple k => volumeMark L β (Q+6) (A j))) =
      val L β (fun _ A _ => g A) / U := by
    have ht : Auxiliary1034.total L β (fun _ => 0) g = val L β (fun _ A _ => g A) := by
      unfold Auxiliary1034.total exposureSum val
      refine lintegral_congr fun ω => tsum_congr fun A => ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      congr 1
      unfold labelledWeight
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, Auxiliary170.count_vertices, pow_zero, Finset.prod_const, one_pow, mul_one]; rfl
    rw [← ht]
    simp only [Auxiliary1034.normalizedMass, Auxiliary1034.total_atomic, div_eq_mul_inv, g, big, Finset.mul_sum,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.sum_mul]; rfl
  have hl (ω : Option (Fin (2*k)) → Config) (A : Tuple k) :
      ((∀ j, (G k).odd j = false → (A j : Set Pt) ∈ clusters (ω (some j))) ∧
        ∀ j, (G k).odd j = true → (A j : Set Pt) ∈ clustersOff ((G k).evenNeighbourUnion A j) (ω (some j))) =
      (∀ j, rowLaw A j (ω (some j))) := by apply propext; unfold G; grind [rowLaw]
  let I (t : (Fin (2*k) → Config) → Tuple k → Labels k → ℝ≥0∞) (ω : Option (Fin (2*k)) → Config) :=
    ∑' A : Tuple k, if (∀ j, rowLaw A j (ω (some j))) ∧ 0 ∈ A (even 0) then
      (∑' ℓ, contacts L A ℓ * t (eff A ω) A ℓ) / ((A (even 0)).card : ℝ≥0∞) else 0
  have hm : Measurable (I (fun _ A _ => g A)) :=
    Measurable.tsum fun A => Measurable.ite ((Auxiliary1034.measurable_law A).inter (MeasurableSet.const _)) measurable_const measurable_const
  have hR : R ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb)))).ne'
  unfold exposureIe
  rw [he, ← formula hL hb, ENNReal.ofReal_div_of_pos (Auxiliary1034.denom_pos hL hb hx a), hunit]
  refine (ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _).trans ?_
  rw [mul_comm U, div_eq_mul_inv, ENNReal.mul_inv (.inl hR) (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)), ← mul_assoc, ← div_eq_mul_inv _ U, ← div_eq_mul_inv _ R, ← mul_div_assoc, ← mul_div_assoc, ← ENNReal.add_div]
  apply ENNReal.div_le_div_right
  unfold exposureSum val
  erw [funext (fun ω => funext (hl ω))]
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hR),
    ← lintegral_const_mul' _ _ (by finiteness : 4 * H^6 ≠ ⊤), ← lintegral_const_mul _ hm]
  erw [← lintegral_add_right _ (hm.const_mul _)]
  refine lintegral_mono fun ω => ?_
  simp only [I, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  split_ifs with h
  · have hh := h.1 (odd i)
    have hp : (ContactGraph.cycle k).odd (odd i) = true := by simp [ContactGraph.cycle,odd]
    have he' : (A (odd i) : Set Pt) ∈ clusters (eff A ω (odd i)) := by
      simp only [rowLaw, hp, ite_true] at hh
      obtain ⟨x, -, he⟩ := hh
      exact ⟨x, by simp only [eff, effective, hp, ite_true]; exact he.symm⟩
    rw [div_eq_mul_inv, mul_right_comm, div_eq_mul_inv _ ((A (even 0)).card : ℝ≥0∞), div_eq_mul_inv _ ((A (even 0)).card : ℝ≥0∞), ← mul_assoc, ← mul_assoc, ← add_mul]
    apply mul_le_mul_left
    simp only [labelledWeight, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun ℓ => ?_
    change (∑' v, contacts L A ℓ * W a A v * ev (eff A ω) A ℓ v * R⁻¹) ≤ _
    by_cases hc : contacts L A ℓ = 0
    · simp [hc]
    simp only [ENNReal.tsum_mul_right, mul_assoc (contacts L A ℓ), ENNReal.tsum_mul_left]
    rw [mul_left_comm (4 * _), mul_left_comm ((H^Q)⁻¹), ← mul_add]
    exact mul_le_mul_right (atom hb a ha hn hn' i l b Q H hH hH' A _ ℓ he' hc) _
  · simp

omit [NeZero k] in
private theorem arcs (i l : Fin k)
    (h : 449 ≤ ((2*l.val+2*k-(2*i.val+1))%(2*k))/2)
    (h' : 449 ≤ ((2*i.val+1+2*k-2*l.val)%(2*k))/2) :
    449 ≤ (l-i).val ∧ (l-i).val + 448 ≤ k := by
  rw [Fin.val_sub]
  by_cases hl : i.val < l.val
  · rw [Nat.mod_eq_of_lt (by omega : 2*i.val+1+2*k-2*l.val < 2*k)] at h'
    rw [Nat.mod_eq_sub_mod (by omega : 2*k ≤ 2*l.val+2*k-(2*i.val+1)), Nat.mod_eq_of_lt (by omega)] at h
    rw [Nat.mod_eq_sub_mod (by omega : k ≤ k - i.val + l.val), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : 2*l.val+2*k-(2*i.val+1) < 2*k)] at h
    rw [Nat.mod_eq_sub_mod (by omega : 2*k ≤ 2*i.val+1+2*k-2*l.val), Nat.mod_eq_of_lt (by omega)] at h'
    rw [Nat.mod_eq_of_lt (by omega : k - i.val + l.val < k)]
    omega
end

end Exposure

end Auxiliary2702
end Z6
