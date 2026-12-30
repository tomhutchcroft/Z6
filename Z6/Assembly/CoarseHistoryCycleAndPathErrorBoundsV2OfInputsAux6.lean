module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsV2OfInputsAux4
public import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsV2OfInputsAux5
import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsOfInputsWrapSub3
import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsOfInputsWrapSub4
import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsOfInputsWrapSub5
import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsOfInputsWrapSub6
import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsOfInputsWrapSub7
import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsOfInputsWrapSub8
import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux4

/-!
# The assembly

The seven hypotheses used in the proof, uniformized over the finite index sets of the conclusion,
give the conclusion through the six pointwise sub-lemmas.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2725

open Z6.Auxiliary2673

/-- The assembly: the seven hypotheses used in the proof give the conclusion. -/
theorem assembly (h_marked : H_marked) (h_catalogue : H_catalogue) (h_scalar : H_scalar)
    (h_spatial : H_spatial) (h_uniform : H_uniform) (h_phased : H_phased)
    (h_closing : H_closing)
    (K₀ c₀ C₀ A₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hA₀ : 0 < A₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ)
    (Cpiv : ℕ → ℝ) : Target K₀ c₀ C₀ A₀ Cmom Cpair Csmall Cpiv := by
  obtain ⟨d, hd, hcl⟩ := h_closing K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
  choose Clead hClead hclose using hcl
  refine ⟨fun M => max (2 * Clead M * 48) 144, fun M => lt_max_of_lt_right (by norm_num), ?_⟩
  intro N hN hodd
  obtain ⟨ranks, hranks⟩ := exists_finset_of_bounded
    (fun k => 2700 ≤ 2 * k ∧ 2 * k ≤ N + 3) (N + 3) (fun k hk => by have := hk.2; omega)
  obtain ⟨nodd, hnodd⟩ := exists_finset_of_bounded
    (fun n => 2701 ≤ n ∧ n ≤ N + 2 ∧ Odd n) (N + 2) (fun k hk => hk.2.1)
  obtain ⟨nph, hnph⟩ := exists_finset_of_bounded
    (fun n => 1 ≤ n ∧ n ≤ N + 2) (N + 2) (fun k hk => hk.2)
  obtain ⟨rcl, hrcl⟩ := exists_finset_of_bounded
    (fun R => 2700 ≤ R ∧ R ≤ N + 3 ∧ Even R) (N + 3) (fun k hk => hk.2.1)
  have hrk : ∀ k ∈ ranks, 2700 ≤ 2 * k := fun k hk => ((hranks k).1 hk).1
  obtain ⟨γ₀, hγ₀, -, hγ⟩ :=
    h_catalogue ranks hrk K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
  refine ⟨γ₀, hγ₀, fun γ hγ0 hγγ₀ => ?_⟩
  obtain ⟨ccat, hccat, hcatM⟩ := hγ γ hγ0 hγγ₀
  have hsp := fun (k : ℕ) (hk : k ∈ ranks) =>
    haveI : NeZero k := ⟨by have := hrk k hk; omega⟩
    h_spatial K₀ c₀ C₀ A₀ hK₀ hc₀ hC₀ hA₀ Cmom Cpair Csmall Cpiv 2 inferInstance (le_refl 2) (2 * k) inferInstance
      (max_le (by have := hrk k hk; omega) (hrk k hk)) (even_two_mul k)
  choose! c₁ hc₁ c₂ hc₂ hspM using hsp
  have hsc := fun (n : ℕ) (hn : n ∈ nodd) =>
    h_scalar (n + 1) ⟨Nat.succ_ne_zero n⟩ (by have := ((hnodd n).1 hn).1; omega) (n + 1)
      (max_le le_rfl (by have := ((hnodd n).1 hn).1; omega)) (((hnodd n).1 hn).2.2.add_one)
      K₀ c₀ C₀ A₀ hK₀ hc₀ hC₀ hA₀ Cmom Cpair Csmall Cpiv
  choose! csc hcsc hscM using hsc
  obtain ⟨cun, hcun, hunM⟩ :=
    h_uniform (N + 2) K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
  have hph := fun (n : ℕ) (hn : n ∈ nph) =>
    h_phased n ⟨by have := ((hnph n).1 hn).1; omega⟩ K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv
  choose! cph hcph hphM using hph
  obtain ⟨cspL, hcspL, hcspL'⟩ := fin_lb_pos ranks c₂ hc₂
  obtain ⟨cscL, hcscL, hcscL'⟩ := fin_lb_pos nodd csc hcsc
  obtain ⟨cphL, hcphL, hcphL'⟩ := fin_lb_pos nph cph hcph
  obtain ⟨cclL, hcclL, hcclL'⟩ := fin_lb_pos rcl d
    (fun R hR => hd R ((hrcl R).1 hR).1 ((hrcl R).1 hR).2.2)
  obtain ⟨c, hc, hc_cat, hc_mk, hc_sp, hc_sc, hc_un, hc_ph, hc_cl⟩ := pos_le_seven hccat
    (by norm_num : (0 : ℝ) < 2 / 1000000) hcspL hcscL hcun hcphL hcclL
  refine ⟨c, hc, ?_⟩
  intro M order horder
  obtain ⟨dset, hdset⟩ := exists_finset_of_bounded (fun e => 1 ≤ e ∧ e ≤ order) order
    (fun k hk => hk.2)
  have hmk := fun (k : ℕ) (hk : k ∈ ranks) =>
    h_marked k ⟨by have := hrk k hk; omega⟩ K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  choose! Jmk hJmk Kmk hKmk Cmk hCmk jmk hjmk hmkM using hmk
  obtain ⟨Jct, hJct, Kct, hKct, Cct, hCct, jct, hjct, hctM⟩ := hcatM M
  have hsc2 := fun (n : ℕ) (hn : n ∈ nodd) => hscM n hn M
  choose! Jsc hJsc Ksc hKsc Csc hCsc jsc hjsc hscM2 using hsc2
  have hsp2 := fun (k : ℕ) (hk : k ∈ ranks) => (hspM k hk M).2
  choose! Jsp hJsp Ksp hKsp Csp hCsp jsp hjsp hspM2 using hsp2
  obtain ⟨Jun, hJun, Kun, hKun, Cun, hCun, jun, hjun, hunM2⟩ := hunM M
  have hph2 := fun (n : ℕ) (hn : n ∈ nph) (e : ℕ) (he : e ∈ dset) =>
    hphM n hn M e ((hdset e).1 he).1
  choose! Jph hJph Kph hKph Cph hCph jph hjph hphM2 using hph2
  have hcl2 := fun (R : ℕ) (hR : R ∈ rcl) =>
    haveI : NeZero R := ⟨by have := ((hrcl R).1 hR).1; omega⟩
    hclose M R ((hrcl R).1 hR).1 ((hrcl R).1 hR).2.2
  choose! Jcl hJcl Kcl hKcl Ccl hCcl jcl hjcl hclM using hcl2
  -- uniform bounds
  obtain ⟨Bmk, hBmk⟩ := fin_ub_nat ranks Jmk
  obtain ⟨Bsc, hBsc⟩ := fin_ub_nat nodd Jsc
  obtain ⟨Bsp, hBsp⟩ := fin_ub_nat ranks Jsp
  obtain ⟨Bph, hBph⟩ := fin_ub_nat (nph ×ˢ dset) (fun p => Jph p.1 p.2)
  obtain ⟨Bcl, hBcl⟩ := fin_ub_nat rcl Jcl
  obtain ⟨BKmk, hBKmk0, hBKmk⟩ := fin_ub ranks Kmk
  obtain ⟨BKsc, hBKsc0, hBKsc⟩ := fin_ub nodd Ksc
  obtain ⟨BKsp, hBKsp0, hBKsp⟩ := fin_ub ranks Ksp
  obtain ⟨BKph, hBKph0, hBKph⟩ := fin_ub (nph ×ˢ dset) (fun p => Kph p.1 p.2)
  obtain ⟨BKcl, hBKcl0, hBKcl⟩ := fin_ub rcl Kcl
  obtain ⟨BCmk, hBCmk0, hBCmk⟩ := fin_ub ranks Cmk
  obtain ⟨BCsc, hBCsc0, hBCsc⟩ := fin_ub nodd Csc
  obtain ⟨BCsp, hBCsp0, hBCsp⟩ := fin_ub ranks Csp
  obtain ⟨BCph, hBCph0, hBCph⟩ := fin_ub (nph ×ˢ dset) (fun p => Cph p.1 p.2)
  obtain ⟨BCcl, hBCcl0, hBCcl⟩ := fin_ub rcl Ccl
  obtain ⟨Lmk, hLmk, hLmk'⟩ := fin_lb_Ioo ranks jmk hjmk
  obtain ⟨Lsc, hLsc, hLsc'⟩ := fin_lb_Ioo nodd jsc hjsc
  obtain ⟨Lsp, hLsp, hLsp'⟩ := fin_lb_Ioo ranks jsp hjsp
  obtain ⟨Lph, hLph, hLph'⟩ := fin_lb_Ioo (nph ×ˢ dset) (fun p => jph p.1 p.2)
    (fun p hp => hjph p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2)
  obtain ⟨Lcl, hLcl, hLcl'⟩ := fin_lb_Ioo rcl jcl hjcl
  -- the final constants
  obtain ⟨J, hJ1, hJmk', hJct', hJsc', hJsp', hJun', hJph', hJcl'⟩ : ∃ J : ℕ, 1 ≤ J ∧
      (∀ k ∈ ranks, Jmk k ≤ J) ∧ Jct ≤ J ∧ (∀ k ∈ nodd, Jsc k ≤ J) ∧
      (∀ k ∈ ranks, Jsp k ≤ J) ∧ Jun ≤ J ∧
      (∀ n ∈ nph, ∀ e ∈ dset, Jph n e ≤ J) ∧ (∀ k ∈ rcl, Jcl k ≤ J) := by
    refine ⟨Bmk + Jct + Bsc + Bsp + Jun + Bph + Bcl, by omega, fun k hk => ?_, by omega,
      fun k hk => ?_, fun k hk => ?_, by omega, fun n hn e he => ?_, fun k hk => ?_⟩
    · have := hBmk k hk; omega
    · have := hBsc k hk; omega
    · have := hBsp k hk; omega
    · have := hBph (n, e) (Finset.mem_product.2 ⟨hn, he⟩); simp only at this; omega
    · have := hBcl k hk; omega
  obtain ⟨K₁, hK₁, hKmk', hKct', hKsc', hKsp', hKun', hKph', hKcl'⟩ : ∃ K₁ : ℝ, 0 < K₁ ∧
      (∀ k ∈ ranks, Kmk k ≤ K₁) ∧ Kct ≤ K₁ ∧ (∀ k ∈ nodd, Ksc k ≤ K₁) ∧
      (∀ k ∈ ranks, Ksp k ≤ K₁) ∧ Kun ≤ K₁ ∧
      (∀ n ∈ nph, ∀ e ∈ dset, Kph n e ≤ K₁) ∧ (∀ k ∈ rcl, Kcl k ≤ K₁) := by
    refine ⟨BKmk + Kct + BKsc + BKsp + Kun + BKph + BKcl, by linarith, fun k hk => ?_,
      by linarith, fun k hk => ?_, fun k hk => ?_, by linarith, fun n hn e he => ?_,
      fun k hk => ?_⟩
    · have := hBKmk k hk; linarith
    · have := hBKsc k hk; linarith
    · have := hBKsp k hk; linarith
    · have := hBKph (n, e) (Finset.mem_product.2 ⟨hn, he⟩); simp only at this; linarith
    · have := hBKcl k hk; linarith
  obtain ⟨C, hC, hC₀C, hCmk', hCct', hCsc', hCsp', hCun', hCph', hCcl'⟩ : ∃ C : ℝ, 0 < C ∧
      C₀ ≤ C ∧ (∀ k ∈ ranks, Cmk k ≤ C) ∧ Cct ≤ C ∧ (∀ k ∈ nodd, Csc k ≤ C) ∧
      (∀ k ∈ ranks, Csp k ≤ C) ∧ Cun ≤ C ∧
      (∀ n ∈ nph, ∀ e ∈ dset, Cph n e ≤ C) ∧ (∀ k ∈ rcl, Ccl k ≤ C) := by
    refine ⟨C₀ + BCmk + Cct + BCsc + BCsp + Cun + BCph + BCcl, by linarith, by linarith,
      fun k hk => ?_, by linarith, fun k hk => ?_, fun k hk => ?_, by linarith,
      fun n hn e he => ?_, fun k hk => ?_⟩
    · have := hBCmk k hk; linarith
    · have := hBCsc k hk; linarith
    · have := hBCsp k hk; linarith
    · have := hBCph (n, e) (Finset.mem_product.2 ⟨hn, he⟩); simp only at this; linarith
    · have := hBCcl k hk; linarith
  obtain ⟨j₀, hj₀, hjmk0, hjct0, hjsc0, hjsp0, hjun0, hjph0, hjcl0⟩ := ioo_le_seven hLmk hjct
    hLsc hLsp hjun hLph hLcl
  refine ⟨J, hJ1, K₁, hK₁, C, hC, j₀, hj₀, ?_⟩
  intro L hL a b j hab hj hjj hb Site S hhist hsm1 hsm2 βa hβa hta hinit hpath β hβ hβK G χ ξ lam
    maxDrift
  have hj1 : j < 1 := lt_trans hjj hj₀.2
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  have hKb : ∀ K' : ℝ, K' ≤ K₁ → a + K' * Real.log (1 / j) ≤ flowTime L β := fun K' hK' => by
    have := mul_le_mul_of_nonneg_right hK' hlog
    linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hloss, hβ12, -, hrng, -⟩ := hhist β hβ
  have hξ : 0 < corrLength L β := Auxiliary583.corrLength_pos_of_range hL hrng
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sub3_drift L hL a b j C₀ K₁ C hj hj1 hK₁ hC₀C (fun β' hβ' => by
      obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, h12, -⟩ := hhist β' hβ'
      exact ⟨h12, h8⟩) β hβ
  · refine hloss.trans ?_
    exact mul_le_mul_of_nonneg_right hC₀C hj.le
  · intro m _ hm hmN
    have hmr : m ∈ ranks := (hranks m).2 ⟨hm, hmN⟩
    exact sub4_cycle L β m hm j γ (Cmk m) Cct ccat (Csp m) (c₂ m) C c hj hj1 (hCmk m hmr) hCct
      (hCsp m hmr) (hCmk' m hmr) hCct' (hCsp' m hmr) hc hc_mk hc_cat
      (hc_sp.trans (hcspL' m hmr))
      (hmkM m hmr L hL a b j hab hj (lt_of_lt_of_le hjj (hjmk0.trans (hLmk' m hmr))) hb
        (hist_d83 (hJmk' m hmr) hhist) hsm1 βa hβa hta β hβ (hKb _ (hKmk' m hmr)))
      (hctM L hL a b j hab hj (lt_of_lt_of_le hjj hjct0) hb (hist_d83 hJct' hhist) hsm1 βa hβa
        hta β hβ (hKb _ hKct') m hmr)
      (hspM2 m hmr L hL a b j hab hj (lt_of_lt_of_le hjj (hjsp0.trans (hLsp' m hmr))) hb
        (hist_d83 (hJsp' m hmr) hhist) hsm1 βa hβa hta β hβ (hKb _ (hKsp' m hmr)))
  · intro R _ hR hRN hRe
    have hRr : R ∈ rcl := (hrcl R).2 ⟨hR, hRN, hRe⟩
    exact sub5_closing L β R j (Clead M) (Ccl R) (d R) C c hj hj1 (hCcl R hRr) (hCcl' R hRr)
      (hc_cl.trans (hcclL' R hRr))
      (hclM R hRr L hL a b j hab hj (lt_of_lt_of_le hjj (hjcl0.trans (hLcl' R hRr))) hb
        (hist_closing (hJcl' R hRr) hhist) hsm1 βa hβa hta β hβ (hKb _ (hKcl' R hRr)))
  · intro n _ hn
    have hn0 : 0 < n := NeZero.pos n
    have hnp : n ∈ nph := (hnph n).2 ⟨hn0, hn⟩
    have hun := hunM2 L hL a b j hab hj (lt_of_lt_of_le hjj hjun0) hb (hist_uniform hJun' hhist)
      hsm1 βa hβa hta β hβ (hKb _ hKun')
    have h6 := sub6_path_error L hL β hβ.1 hβ12 hξ (N + 2) n order hn horder j Cun cun (cph n) C c
      (Cph n) hj hj1 hCun hCun' hc_un (hc_ph.trans (hcphL' n hnp))
      (fun e h1 h2 => ⟨hCph n hnp e ((hdset e).2 ⟨h1, h2⟩),
        hCph' n hnp e ((hdset e).2 ⟨h1, h2⟩)⟩)
      hun (fun e h1 h2 =>
        hphM2 n hnp e ((hdset e).2 ⟨h1, h2⟩) L hL a b j hab hj
          (lt_of_lt_of_le hjj (hjph0.trans (hLph' (n, e)
            (Finset.mem_product.2 ⟨hnp, (hdset e).2 ⟨h1, h2⟩⟩)))) hb
          (hist_phased (hJph' n hnp e ((hdset e).2 ⟨h1, h2⟩)) hhist) hsm1 βa hβa hta β hβ
          (hKb _ (hKph' n hnp e ((hdset e).2 ⟨h1, h2⟩))))
    have h7 := sub7_marked_second L hL β hβ.1 hβ12 (N + 2) n hn j Cun cun C c hj hj1 hCun hCun'
      hc_un hun
    refine ⟨h6.1, h6.2.1, h6.2.2, fun hbig hodd' i => ?_, h7⟩
    have hnn : n ∈ nodd := (hnodd n).2 ⟨hbig, hn, hodd'⟩
    have hRr : n + 1 ∈ rcl := (hrcl (n + 1)).2 ⟨by omega, by omega, hodd'.add_one⟩
    have hinit' : ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ n + 1 →
        (∀ i : Fin r, i ≠ 0 → cycleSum L βa r (markVector [0, i]) < ⊤ ∧
          |normalizedCycleSum L βa r (markVector [0, i])| ≤ j ^ (-A₀)) ∧
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          cycleSum L βa r (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L βa r (markVector (List.ofFn m))| ≤ j ^ (-A₀) := by
      intro r _ hr2 hrR
      exact ⟨fun i hi => ⟨((hinit r hr2 (by omega)).1 i hi).1,
        le_trans (le_add_of_nonneg_right (abs_nonneg _)) ((hinit r hr2 (by omega)).1 i hi).2⟩,
        (hinit r hr2 (by omega)).2⟩
    exact sub8_boundary L hL β hβ.1 (by linarith) n hbig hodd' j (Clead M) (Ccl (n + 1))
      (d (n + 1)) (Csc n) (csc n) C c hj hj1 (hClead M) (hCcl _ hRr) (hCsc n hnn)
      (hCcl' _ hRr) (hCsc' n hnn) (hc_cl.trans (hcclL' _ hRr)) (hc_sc.trans (hcscL' n hnn))
      (hclM (n + 1) hRr L hL a b j hab hj
        (lt_of_lt_of_le hjj (hjcl0.trans (hLcl' _ hRr))) hb (hist_closing (hJcl' _ hRr) hhist)
        hsm1 βa hβa hta β hβ (hKb _ (hKcl' _ hRr)))
      (hscM2 n hnn L hL a b j hab hj (lt_of_lt_of_le hjj (hjsc0.trans (hLsc' n hnn))) hb
        (hist_d83 (hJsc' n hnn) hhist) hsm1 βa hβa hta hinit' β hβ (hKb _ (hKsc' n hnn))) i

end Auxiliary2725
end Z6
