module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

/-!
# Normalized volume moment evolution

Below criticality all clusters are almost surely finite. This allows the binomial expansion of the
generator inside the rooted bracket and makes each pair summand measurable by enumeration of
finite clusters. The quotient rule on the nonnegative intensity half-line then converts the raw
derivative to the time derivative of the normalized moment.
-/

public section

open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private noncomputable abbrev size (A : Set Site) : ℝ≥0∞ := A.encard

private theorem finite_clusters_ae {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ x : Site, (cluster ω x).Finite := by
  apply ae_all_iff.2
  intro x
  have h := (measurePreserving_shiftConfig L β (-x)).quasiMeasurePreserving.ae
    (ae_encard_cluster_ne_top hβ)
  filter_upwards [h] with ω hω
  have he := cluster_shiftConfig (-x) ω x
  rw [add_neg_cancel] at he
  change size (cluster (shiftConfig (-x) ω) 0) ≠ ⊤ at hω
  simp only [size, he, (add_left_injective (-x)).encard_image] at hω
  exact Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)

private noncomputable def row (F : Set Site → Set Site → ℝ≥0∞)
    (ω : Bond → Bool) (A : Set Site) : ℝ≥0∞ :=
  ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, F A B

private noncomputable def pair (L : ℕ) (β : ℝ≥0)
    (F : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (row F)

private theorem row_meas {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → Set Site → ℝ≥0∞) :
    AEMeasurable (fun ω => row F ω (cluster ω 0)) (percolationMeasure L β) := by
  classical
  let f (ω : Bond → Bool) (A : Set Site) := ∑' B : Finset Site,
    {η : Bond → Bool | (B : Set Site) ∈ clusters η ∧ (B : Set Site) ≠ A}.indicator
      (fun _ => F A B) ω
  have hf : ∀ A : Finset Site, Measurable fun ω => f ω A := by
    intro A
    apply Measurable.tsum
    intro B
    apply measurable_const.indicator
    rw [Set.ofPred_and]
    apply MeasurableSet.inter _ (MeasurableSet.const _)
    change MeasurableSet {η : Bond → Bool | ∃ x, cluster η x = (B : Set Site)}
    simp_rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
  apply (aemeasurable_comp_cluster (F := f) hb hf).congr
  filter_upwards [finite_clusters_ae hb] with ω hω
  let A := cluster ω 0
  let S := {B : Set Site | B ∈ clusters ω ∧ B ≠ A}
  change (∑' B : Finset Site, _) = ∑' B : S, F A B
  rw [tsum_subtype S]
  calc
    _ = ∑' B : Finset Site, S.indicator (F A) B := by
      apply tsum_congr
      intro B
      simp only [Set.indicator_apply, S, A, Set.mem_ofPred_eq]
    _ = ∑' B : {B : Set Site // B.Finite}, S.indicator (F A) B.1 :=
      (show Finset Site ≃ {B : Set Site // B.Finite} from
        { toFun := fun B => ⟨B, B.finite_toSet⟩
          invFun := fun B => B.2.toFinset
          left_inv := by intro B; simp
          right_inv := by intro B; apply Subtype.ext; simp }).tsum_eq (fun B => S.indicator (F A) B.1)
    _ = _ := by
      apply (tsum_subtype {B : Set Site | B.Finite} (S.indicator (F A))).trans
      apply tsum_congr
      intro B
      by_cases hfB : B.Finite
      · simp [hfB]
      · have hn : B ∉ S := fun ⟨⟨x, hx⟩, _⟩ => hfB (hx ▸ hω x)
        simp [hfB, hn]

private theorem pair_congr {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {F H : Set Site → Set Site → ℝ≥0∞}
    (heq : ∀ A B, A.Finite → B.Finite → F A B = H A B) :
    pair L β F = pair L β H := by
  apply lintegral_congr_ae
  filter_upwards [finite_clusters_ae hb] with ω hω
  apply congrArg (· / size (cluster ω 0))
  apply tsum_congr
  intro B
  obtain ⟨x, hx⟩ := B.2.1
  exact heq _ _ (hω 0) (hx ▸ hω x)

private theorem pair_weighted_sum {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (s : Finset ℕ) (c : ℕ → ℝ≥0∞) (F : ℕ → Set Site → Set Site → ℝ≥0∞) :
    pair L β (fun A B => ∑ i ∈ s, c i * F i A B) = ∑ i ∈ s, c i * pair L β (F i) := by
  have hm i := (row_meas hb (F i)).div measurable_encard_cluster.aemeasurable
  unfold pair rootBracket
  calc
    _ = ∫⁻ ω, ∑ i ∈ s, c i * (row (F i) ω (cluster ω 0) / size (cluster ω 0))
        ∂percolationMeasure L β := by
      apply lintegral_congr
      intro ω
      simp only [row, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        ENNReal.tsum_mul_left, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [lintegral_finsetSum' s
        (f := fun i ω => c i * (row (F i) ω (cluster ω 0) / size (cluster ω 0)))
        (fun i _ => aemeasurable_const.mul (hm i))]
      apply Finset.sum_congr rfl
      intro i _
      exact lintegral_const_mul'' (c i) (hm i)

private theorem binomial_mixed (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (k : ℕ) :
    (a + b) ^ (k + 1) - (a ^ (k + 1) + b ^ (k + 1)) =
      ∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ≥0∞) *
        (a * b * (a ^ (i - 1) * b ^ (k - i))) := by
  have h := add_pow a b (k + 1)
  rw [← Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc,
    Finset.Icc_eq_cons_Ico (Nat.zero_le _), Finset.sum_cons,
    Finset.Ico_eq_cons_Ioo (Nat.zero_lt_succ k)] at h
  simp only [Finset.sum_cons, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_zero, Nat.choose_zero_right] at h
  rw [← Finset.Ico_add_one_left_eq_Ioo, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc] at h
  rw [h, ← add_assoc, ENNReal.add_sub_cancel_left (ENNReal.add_ne_top.mpr
    ⟨ENNReal.pow_ne_top ha, ENNReal.pow_ne_top hb⟩)]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
  have ei : i - 1 + 1 = i := by omega
  have ej : k - i + 1 = k + 1 - i := by omega
  rw [← ei, pow_succ, ei, ← ej, pow_succ]
  ring

private noncomputable def raw (L k : ℕ) (A B : Set Site) : ℝ≥0∞ :=
  mergeRate L A B * ((size A + size B) ^ (k + 1) - (size A ^ (k + 1) + size B ^ (k + 1)))

private noncomputable def weight (L : ℕ) (β : ℝ≥0) (k i : ℕ) (A B : Set Site) : ℝ≥0∞ :=
  size A * size B * mergeRate L A B * (ENNReal.ofReal (normalizedVolume L β A) ^ (i - 1) *
    ENNReal.ofReal (normalizedVolume L β B) ^ (k - i))

private theorem normalized_size {L : ℕ} {β : ℝ≥0} (hz : 0 < zetaReal L β) {A : Set Site}
    (hA : A.Finite) :
    ENNReal.ofReal (zetaReal L β) * ENNReal.ofReal (normalizedVolume L β A) = size A := by
  rw [normalizedVolume, ENNReal.ofReal_div_of_pos hz,
    ENNReal.ofReal_toReal (ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hA)),
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top]

private theorem expand_generator {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hz : 0 < zetaReal L β) (k : ℕ) :
    pair L β (raw L k) = ∑ i ∈ Finset.Icc 1 k, (((k + 1).choose i : ℝ≥0∞) *
      ENNReal.ofReal (zetaReal L β) ^ (k - 1)) * pair L β (weight L β k i) := by
  rw [← pair_weighted_sum hb]
  apply pair_congr hb
  intro A B hA hB
  rw [raw, binomial_mixed _ _ (ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hA))
    (ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hB)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  have he : i - 1 + (k - i) = k - 1 := by omega
  have hs : size A ^ (i - 1) * size B ^ (k - i) =
      ENNReal.ofReal (zetaReal L β) ^ (k - 1) *
        (ENNReal.ofReal (normalizedVolume L β A) ^ (i - 1) *
         ENNReal.ofReal (normalizedVolume L β B) ^ (k - i)) := by
    rw [← normalized_size hz hA, ← normalized_size hz hB, ← he, pow_add, mul_pow, mul_pow]
    ring
  rw [hs]
  unfold weight
  ring

private theorem generator_real {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hz : 0 < zetaReal L β) (D : ℝ) (hD : 0 < D) (k : ℕ)
    (hf : pair L β (raw L k) < ⊤) :
    let m := fun i => pair L β (weight L β k i) / ENNReal.ofReal D
    (∀ i ∈ Finset.Icc 1 k, m i < ⊤) ∧
    (pair L β (raw L k)).toReal = D * zetaReal L β ^ (k - 1) *
      ∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (m i).toReal := by
  dsimp only
  have h := expand_generator hb hz k
  rw [h, ENNReal.sum_lt_top] at hf
  have hpair (i : ℕ) (hi : i ∈ Finset.Icc 1 k) : pair L β (weight L β k i) < ⊤ := by
    apply ENNReal.lt_top_of_mul_ne_top_right (hf i hi).ne
    have hp : 0 < (k + 1).choose i := Nat.choose_pos (by have := (Finset.mem_Icc.mp hi).2; omega)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hz).ne')
  refine ⟨fun i hi => ENNReal.div_lt_top (hpair i hi).ne (ENNReal.ofReal_pos.mpr hD).ne', ?_⟩
  rw [h, ENNReal.toReal_sum (fun i hi => (hf i hi).ne), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_div, ENNReal.toReal_ofReal hz.le, ENNReal.toReal_ofReal hD.le]
  field_simp

private theorem flow_positive {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) : 0 < flowG L β := by
  have hg : 0 ≤ flowG L β := flowG_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hb)
  apply hg.lt_of_ne
  intro h
  have hzero : attachRate L β 1 = fun _ => 0 := by
    funext A
    simp [attachRate, ← h]
  simp [hzero, finLift, volumeBiasedReal] at hm

private theorem scaled_power {f : ℝ → ℝ} {s : Set ℝ} {x r : ℝ}
    (hf : HasDerivWithinAt f (f x * r) s x) (n : ℕ) :
    HasDerivWithinAt (fun b => f b ^ n) (f x ^ n * (n * r)) s x := by
  convert hf.fun_pow n using 1
  cases n with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring

private theorem scale_derivative {L : ℕ} {β : ℝ≥0}
    (hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β)
    (hv : DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Ici 0) β)
    (n : ℕ) :
    let T := flowG L β * chiReal L β
    HasDerivWithinAt (fun b => chiReal L b * zetaReal L b ^ n)
      ((chiReal L β * zetaReal L β ^ n) * ((1 + n * (vRate L β + 2)) * T))
      (Ici 0) β := by
  let T := flowG L β * chiReal L β
  have hcp := chiReal_pos hb
  have ht : T ≠ 0 := (mul_pos hg hcp).ne'
  have hC : HasDerivWithinAt (chiReal L) (chiReal L β * T) (Ici 0) β := by
    convert hc.hasDerivWithinAt using 1
    dsimp only [T, flowG]
    field_simp
  have hlog : HasDerivWithinAt (fun b => Real.log (flowV L b)) (vRate L β * T) (Ici 0) β := by
    convert hv.hasDerivWithinAt using 1
    rw [vRate, timeDeriv_eq _ β.coe_nonneg hb]
    exact div_mul_cancel₀ _ ht
  have hV : HasDerivWithinAt (flowV L) (flowV L β * (vRate L β * T)) (Ici 0) β := by
    have hd := hlog.exp
    rw [Real.exp_log (flowV_pos hb)] at hd
    apply hd.congr_of_eventuallyEq_of_mem _ β.coe_nonneg
    have hnear := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb)
    filter_upwards [nhdsWithin_le_nhds hnear] with b h
    exact (Real.exp_log (flowV_pos h)).symm
  have hZ : HasDerivWithinAt (zetaReal L) (zetaReal L β * ((vRate L β + 2) * T))
      (Ici 0) β := by
    have hd := hV.mul (hC.fun_pow 2)
    have he : (fun b => flowV L b * chiReal L b ^ 2) =ᶠ[𝓝[Ici 0] (β : ℝ)] zetaReal L := by
      filter_upwards [nhdsWithin_le_nhds (eventually_chiReal_pos hb)] with b h
      exact div_mul_cancel₀ _ (pow_ne_zero _ h.ne')
    apply (hd.congr_of_eventuallyEq_of_mem he.symm β.coe_nonneg).congr_deriv
    simp only [flowV, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  convert hC.mul (scaled_power hZ n) using 1
  ring

/-- Intensity differentiation is right-sided at zero and converted to time by timeDeriv. -/
theorem normalized_volume_moment_evolution_of_inputs
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (hk : 1 ≤ k) :
  let Site := Fin 6 → ℤ
  let z := fun (b : ℝ≥0) k =>
    (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
  let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
    rootBracket L b (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
  let moment := fun b i j =>
    E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
      (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
  (∀ i : ℕ, i ∈ Finset.Icc 1 k → moment β (i - 1) (k - i) < ⊤) ∧
  DifferentiableWithinAt ℝ (fun b : ℝ => z b.toNNReal k) (Set.Ici 0) (β : ℝ) ∧
  timeDeriv L (fun b : ℝ => z b.toNNReal k) β +
      (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L β) * z β k =
    (∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (moment β (i - 1) (k - i)).toReal) / 2 := by
  obtain ⟨gen, hmean, _, _, hv, _⟩ := h_moment_generator L hL β hβ
  have hr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := flow_positive hβ hmean
  have hC := chiReal_pos hr
  have hZ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hr)
  let D := flowG L β * chiReal L β ^ 2
  let m (i : ℕ) := pair L β (weight L β k i) / ENNReal.ofReal D
  let S := ∑ i ∈ Finset.Icc 1 k, ((k + 1).choose i : ℝ) * (m i).toReal
  let z (b : ℝ≥0) := (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
  have hD : 0 < D := mul_pos hG (sq_pos_of_pos hC)
  obtain ⟨hfin, hreal⟩ := generator_real hβ hZ D hD k (gen k hk).1
  change (pair L β (raw L k)).toReal = D * zetaReal L β ^ (k - 1) * S at hreal
  have hc : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β := by
    by_contra h
    simp [flowG, derivWithin_zero_of_not_differentiableWithinAt h] at hG
  have hden := scale_derivative hr hG hc hv (k - 1)
  have hnum : HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
      ((pair L β (raw L k)).toReal / 2) (Ici 0) β := (gen k hk).2
  let d := chiReal L β * zetaReal L β ^ (k - 1)
  let T := flowG L β * chiReal L β
  let r := 1 + ((k - 1 : ℕ) : ℝ) * (vRate L β + 2)
  have hd : 0 < d := mul_pos hC (pow_pos hZ _)
  have ht : 0 < T := mul_pos hG hC
  have hq : HasDerivWithinAt (fun b : ℝ => z b.toNNReal)
      (((pair L β (raw L k)).toReal / 2 * d - (volumeMoment L β k).toReal * (d * (r * T))) /
        d ^ 2) (Ici 0) β := by
    have hdv := hnum.fun_div hden hd.ne'
    simp only [Real.toNNReal_coe] at hdv
    apply hdv.congr_of_mem _ β.coe_nonneg
    intro b hb
    simp only [z, Real.coe_toNNReal b hb]
  refine ⟨hfin, hq.differentiableWithinAt, ?_⟩
  change timeDeriv L (fun b : ℝ => z b.toNNReal) β +
    (2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L β) * ((volumeMoment L β k).toReal / d) = S / 2
  rw [timeDeriv_eq _ β.coe_nonneg hr, hq.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
  have he : D * zetaReal L β ^ (k - 1) = d * T := by dsimp [D, d, T]; ring
  have hrate : 2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L β = r := by
    simp only [r, Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [hreal, he, hrate]
  change ((d * T * S / 2 * d - (volumeMoment L β k).toReal * (d * (r * T))) / d ^ 2) / T +
    r * ((volumeMoment L β k).toReal / d) = S / 2
  field_simp
  ring

end Z6
