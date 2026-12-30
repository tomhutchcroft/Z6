module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.SigmaOffEqPivotalWeight
import Z6.Proofs.GhostHittingScoreDerivativeBoundAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! Continuity in the intensity of the lattice open-pivotal mean, as the uniform limit of the
continuous finite-box means. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2420

open Auxiliary838
open Auxiliary78.Domain (cut)

private theorem event_cont (L : ℕ) (hL : 1 ≤ L) (F : Finset Bond) {A : Set (Bond → Bool)}
    (hA : IsUpperSet A)
    (hdep : ∀ ω τ : Bond → Bool, (∀ e ∈ F, ω e = τ e) → (ω ∈ A ↔ τ ∈ A))
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ => (percolationMeasure L s.toNNReal).real A) t := by
  have h : HasDerivAt (fun b : ℝ => (percolationMeasure L b.toNNReal).real A) _
      ((t.toNNReal : ℝ≥0) : ℝ) :=
    Auxiliary110.pivotal_deriv_open hL (Real.toNNReal_pos.mpr ht) F hA hdep
  rw [Real.coe_toNNReal _ ht.le] at h
  exact h.continuousAt

private theorem finite_cont (L : ℕ) (hL : 1 ≤ L) (S : Set Site) (hS : S.Finite) (u v : Site)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ => mean L u v true (cut S) s) t := by
  classical
  let F := (Auxiliary110.internal_bonds_finite hS).toFinset
  let A := (cut S) ⁻¹' connected u v
  have hF (e : Bond) : e ∈ F ↔ ∀ z ∈ e.1, z ∈ S := Set.Finite.mem_toFinset _
  have hupp : IsUpperSet A := by
    intro ω η h hc
    apply cluster_mono (ω := cut S ω) (ω' := cut S η) _ u hc
    intro e
    simp only [cut]
    split_ifs <;> simp [h e]
  have hdep (ω η : Config) (h : ∀ e ∈ F, ω e = η e) : ω ∈ A ↔ η ∈ A := by
    have heq : cut S ω = cut S η := by
      funext e
      simp only [cut]
      split_ifs with he
      · exact h e ((hF e).2 he)
      · rfl
    change cut S ω ∈ connected u v ↔ cut S η ∈ connected u v
    rw [heq]
  have hA := measurableSet_of_dependsOn F hdep
  have hN (ω : Config) :
      obs true u v (cut S ω) =
        ∑ e ∈ F, (PivotalEvent A e ∩ Auxiliary110.coin e).indicator (1 : Config → ℝ) ω := by
    change ((pivotalBonds (cut S ω) u v).ncard : ℝ) = _
    rw [Auxiliary110.ncard_eq_sum_indicator F _ (by
      intro e he
      apply (hF e).2
      by_contra hn
      have hopen := he.1
      simp [cut, hn] at hopen)]
    apply Finset.sum_congr rfl
    intro e he
    have hallowed := (hF e).1 he
    have upd (c : Bool) : cut S (Function.update ω e c) = Function.update (cut S ω) e c := by
      funext f
      by_cases hf : f = e
      · subst f; simp only [cut, ite_eq_left hallowed, Function.update_self]
      · simp [cut, Function.update_of_ne hf]
    have iffmem : e ∈ pivotalBonds (cut S ω) u v ↔ ω ∈ PivotalEvent A e ∩ Auxiliary110.coin e := by
      change (cut S ω e = true ∧ v ∈ cluster (cut S ω) u ∧
        v ∉ cluster (Function.update (cut S ω) e false) u) ↔
        (v ∈ cluster (cut S (Function.update ω e true)) u ∧
          v ∉ cluster (cut S (Function.update ω e false)) u) ∧ ω e = true
      have hop : cut S ω e = ω e := ite_eq_left hallowed
      rw [hop, upd false]
      by_cases hx : ω e = true
      · rw [← hx, Function.update_eq_self]
        tauto
      · tauto
    simp only [Set.indicator_apply, Pi.one_apply, iffmem]
  have hm (e) := (Auxiliary110.measurable_pivotal hA e).inter (Auxiliary110.measurable_coin e)
  have hi (e : Bond) (b : ℝ≥0) : Integrable ((PivotalEvent A e ∩ Auxiliary110.coin e).indicator
      (1 : Config → ℝ)) (percolationMeasure L b) := (integrable_const _).indicator (hm e)
  -- the two upper sets whose difference is the pivotal-and-open event
  let X (c : Bool) (e : Bond) : Set Config :=
    {ω | Function.update ω e c ∈ A} ∩ Auxiliary110.coin e
  have hXup (c : Bool) (e : Bond) : IsUpperSet (X c e) := by
    intro ω η h hω
    refine ⟨hupp (fun f => ?_) hω.1, ?_⟩
    · by_cases hf : f = e
      · subst f; simp
      · simp only [Function.update_of_ne hf]; exact h f
    · have h2 : ω e = true := hω.2
      have h3 := h e
      rw [h2] at h3
      change η e = true
      cases hη : η e
      · rw [hη] at h3; exact absurd h3 (by simp)
      · rfl
  have hXdep (c : Bool) (e : Bond) (he : e ∈ F) (ω τ : Config) (h : ∀ f ∈ F, ω f = τ f) :
      ω ∈ X c e ↔ τ ∈ X c e := by
    have h1 : ω ∈ {ω | Function.update ω e c ∈ A} ↔ τ ∈ {ω | Function.update ω e c ∈ A} := by
      apply hdep
      intro f hf
      by_cases hfe : f = e
      · subst f; simp
      · simp only [Function.update_of_ne hfe]; exact h f hf
    have h2 : ω e = τ e := h e he
    show (ω ∈ {ω | Function.update ω e c ∈ A} ∧ ω e = true) ↔
      (τ ∈ {ω | Function.update ω e c ∈ A} ∧ τ e = true)
    rw [h2]
    exact and_congr_left (fun _ => h1)
  have hXm (c : Bool) (e : Bond) (he : e ∈ F) : MeasurableSet (X c e) :=
    measurableSet_of_dependsOn F (hXdep c e he)
  have hsub (e : Bond) : X false e ⊆ X true e := by
    rintro ω ⟨h1, h2⟩
    refine ⟨hupp (fun f => ?_) h1, h2⟩
    by_cases hf : f = e
    · subst f; simp
    · simp [Function.update_of_ne hf]
  have hmean (s : ℝ) : mean L u v true (cut S) s = ∑ e ∈ F,
      ((percolationMeasure L s.toNNReal).real (X true e) -
        (percolationMeasure L s.toNNReal).real (X false e)) := by
    change ∫ ω, obs true u v (cut S ω) ∂percolationMeasure L s.toNNReal = _
    simp_rw [hN]
    rw [integral_finsetSum _ fun e _ => hi e _]
    apply Finset.sum_congr rfl
    intro e he
    rw [integral_indicator_one (hm e)]
    have hset : PivotalEvent A e ∩ Auxiliary110.coin e = X true e \ X false e := by
      ext ω
      simp only [X, PivotalEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
      tauto
    rw [hset, measureReal_sdiff (hsub e) (hXm false e he)]
  have hfun : (fun s : ℝ => mean L u v true (cut S) s) = fun s : ℝ => ∑ e ∈ F,
      ((percolationMeasure L s.toNNReal).real (X true e) -
        (percolationMeasure L s.toNNReal).real (X false e)) := funext hmean
  rw [hfun]
  refine tendsto_finsetSum F fun e he => ?_
  exact (event_cont L hL F (hXup true e) (hXdep true e he) ht).sub
    (event_cont L hL F (hXup false e) (hXdep false e he) ht)

private theorem deriv_and_cont {L : ℕ} (hL : 1 ≤ L) {β b : ℝ≥0}
    (hβ : 0 < β) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site)
    (hbox : ∀ (m R : ℕ) (η : Config), (∀ i, |u i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster η u, ∀ i, |y i - u i| ≤ (R : ℤ)) →
      cluster (cut (box m) η) u = cluster η u)
    (htail : Tendsto (fun R : ℕ => ⨆ (t : ℝ≥0) (_ : t ≤ b),
      ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
        ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L t) atTop (𝓝 0))
    (hχ : ∀ t ≤ b, susceptibility L t < ⊤) :
    (∀ t ∈ Ioo ((β : ℝ) / 2) (b : ℝ), HasDerivAt (mean L u v false (closeAt U))
      (factor L t * mean L u v true (closeAt U) t) t) ∧
    ContinuousOn (fun t => factor L t * mean L u v true (closeAt U) t)
      (Ioo ((β : ℝ) / 2) (b : ℝ)) := by
  let lo : ℝ := β / 2
  have hlo : 0 < lo := half_pos (NNReal.coe_pos.mpr hβ)
  let D := Ioo lo (b : ℝ)
  let S (n : ℕ) := box (radius L n u) \ (U : Set Site)
  have hc (k : Bool) : TendstoUniformlyOn (fun n => mean L u v k (cut (S n)))
      (mean L u v k (closeAt U)) atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with n hn
    intro t ht
    have hpos := hlo.trans ht.1
    have htb := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
    have he := box_error (n := n) ((ENNReal.coe_le_coe.mpr htb).trans_lt hb)
      (hχ _ htb) U u v k hbox
    rw [Real.coe_toNNReal t hpos.le] at he
    exact edist_lt_ofReal.mp (he.trans_lt ((le_iSup_of_le t.toNNReal
      (le_iSup (fun _ : t.toNNReal ≤ b => _) htb)).trans_lt hn))
  have hfac : ∀ t ∈ D, factor L t ≤ factor L lo := by
    intro t ht
    apply div_le_div_of_nonneg_left (entryJ_pos hL).le
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlo (entryJ_pos hL))))
    exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.1.le
      (entryJ_pos hL).le)) _
  have hn : TendstoUniformlyOn
      (fun n t => factor L t * mean L u v true (cut (S n)) t)
      (fun t => factor L t * mean L u v true (closeAt U) t) atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hC := factor_pos hL hlo
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hc true) (ε / factor L lo)
      (div_pos hε hC)] with n hn
    intro t ht
    have h := hn t ht
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (factor_pos hL (hlo.trans ht.1))]
    rw [Real.dist_eq] at h
    exact (mul_le_mul_of_nonneg_right (hfac t ht) (abs_nonneg _)).trans_lt
      (by simpa [mul_comm] using (lt_div_iff₀ hC).mp h)
  refine ⟨?_, ?_⟩
  · intro t ht
    refine hasDerivAt_of_tendstoUniformlyOn
      (f := fun n => mean L u v false (cut (S n))) isOpen_Ioo hn ?_ ?_ ht
    · refine Eventually.of_forall fun n t ht => ?_
      have hp := hlo.trans ht.1
      have hd := finite_deriv L hL (Real.toNNReal_pos.mpr hp) (S n)
        ((Auxiliary110.box_finite _).subset Set.sdiff_subset) u v
      simpa only [Real.coe_toNNReal t hp.le, mean, Real.toNNReal_coe, factor] using hd
    · exact fun t ht => (hc false).tendsto_at ht
  · have hev : ∀ n : ℕ, ContinuousOn
        (fun t => factor L t * mean L u v true (cut (S n)) t) D := by
      intro n t ht
      have hp := hlo.trans ht.1
      have hfc : ContinuousAt (factor L) t := by
        have hne : Real.exp (t * entryJ L) - 1 ≠ 0 :=
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hp (entryJ_pos hL)))).ne'
        exact continuousAt_const.div (by fun_prop) hne
      exact (hfc.mul (finite_cont L hL (S n)
        ((Auxiliary110.box_finite _).subset Set.sdiff_subset) u v hp)).continuousWithinAt
    exact hn.continuousOn (Eventually.of_forall hev).frequently

/-- Both conclusions of the deleted two-point intensity derivative from the two inputs. -/
theorem hasDerivAt_and_continuousAt
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
        (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
          susceptibility L β ≤ ENNReal.ofReal C ∧
          (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
          (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
                ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
              ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :
    HasDerivAt (fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal)
      (sigmaOff L β U u v * (flowG L β * chiReal L β ^ 2)) (β : ℝ) ∧
    ContinuousAt (fun b : ℝ => sigmaOff L b U u v) (β : ℝ) := by
  classical
  by_cases hu : u ∈ U
  · have h0 : (fun b : ℝ => (twoPointOff L b.toNNReal U u v).toReal) = fun _ => 0 := by
      funext b
      simp [twoPointOff, clusterOff_of_mem hu]
    have h1 : (fun b : ℝ => sigmaOff L b U u v) = fun _ => 0 := by
      funext b
      simp [sigmaOff, twoPointOff, clusterOff_of_mem hu]
    have hs : sigmaOff L β U u v = 0 := congrFun h1 (β : ℝ)
    rw [h0, h1, hs, zero_mul]
    exact ⟨hasDerivAt_const _ _, continuousAt_const⟩
  obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  obtain ⟨_, _, C, hC⟩ := (h_subcritical_uniform_integrability L hL b hb).1
  obtain ⟨hder, hcont⟩ := deriv_and_cont hL hβ0 hb U u v
    (fun m R η hm hin => ((h_box_truncation L).1 m R u η hm).2 hin)
    (by simpa only [pow_one] using (h_box_truncation L).2.2 b hb 1)
    (fun t ht => ((hC t ht).1).trans_lt ENNReal.ofReal_lt_top)
  rw [mean_conn L U hu v] at hder
  have hβ1 : (β : ℝ) ∈ Ioo ((β : ℝ) / 2) (b : ℝ) :=
    ⟨half_lt_self (NNReal.coe_pos.mpr hβ0), ENNReal.coe_lt_coe.mp hβb⟩
  have hβpos : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ0
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hG : 0 < flowG L β * chiReal L β ^ 2 :=
    mul_pos (Auxiliary745.chi_deriv hL β.coe_nonneg hβ').1 (sq_pos_of_pos (chiReal_pos hβ'))
  have hσ (t : ℝ) (ht : t ∈ Ioo ((β : ℝ) / 2) (b : ℝ)) : sigmaOff L t U u v =
      factor L t * mean L u v true (closeAt U) t / (flowG L t * chiReal L t ^ 2) := by
    have h0 : (0 : ℝ) ≤ t := ((half_pos hβpos).trans ht.1).le
    rw [sigmaOff, (hder t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ h0)]
  refine ⟨?_, ?_⟩
  · have h := hder _ hβ1
    rw [hσ _ hβ1, div_mul_cancel₀ _ hG.ne']
    exact h
  · have hU : (β : ℝ) ∈ {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := ⟨hβpos, hβ'⟩
    have hχa := (Auxiliary269.analyticOnNhd_chiReal L) β hU
    have hGc : ContinuousAt (flowG L) β := by
      have h := (((Auxiliary269.analyticOnNhd_chiReal L).deriv β hU).continuousAt.div
        (hχa.continuousAt.pow 2) (pow_ne_zero _ (chiReal_pos hβ').ne'))
      refine h.congr ?_
      filter_upwards [Ioi_mem_nhds hβpos] with y hy
      rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
      rfl
    have hD : ContinuousAt (fun t => factor L t * mean L u v true (closeAt U) t / (flowG L t *
        chiReal L t ^ 2)) β :=
      (hcont.continuousAt (Ioo_mem_nhds hβ1.1 hβ1.2)).div (hGc.mul (hχa.continuousAt.pow 2))
        hG.ne'
    refine hD.congr ?_
    filter_upwards [Ioo_mem_nhds hβ1.1 hβ1.2] with t ht
    exact (hσ t ht).symm

end Auxiliary2420
end Z6
