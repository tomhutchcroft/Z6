module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.EntryStanding
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.PhiBounds
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux

/-!
# Deleted attachment mean for the phased cycle merger

At each possible attachment site the deleted cluster stabilizes in free boxes. Its Fourier volume
is dominated by the full cluster size. The lattice mean is identified by the deleted attachment
formula and symmetry of the Rayleigh quotient.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2971

private abbrev Site := Fin 6 → ℤ
private abbrev Space := EuclideanSpace ℝ (Fin 6)
private abbrev Config := Bond → Bool

-- Partition argument, as in Z6.Proofs.DeletedMeanPhasedAttachmentVolume.
private theorem partition (L : ℕ) (B S : Finset Site) (k : Space) (ω : Bond → Bool) :
    Summable (fun C : clustersOff S ω =>
      ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume k) C) ∧
    (∑' C : clustersOff S ω, ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume k) C) =
      ∑ x ∈ Auxiliary47.attachCandidates L B,
        (attachWeight L B x : ℂ) * finLift (fourierVolume k) (clusterOff S ω x) := by
  let g := fun x : Site =>
    (attachWeight L B x : ℂ) * finLift (fourierVolume k) (clusterOff S ω x)
  have hz (x) (hx : x ∉ Auxiliary47.attachCandidates L B) : g x = 0 := by
    simp [g, Auxiliary47.attachWeight_zero_of_notMem L B x hx]
  have hs : Summable g := summable_of_ne_finset_zero hz
  let site := fun p : Σ C : clustersOff S ω, C.1 => (p.2 : Site)
  have hcluster (p) : clusterOff S ω (site p) = p.1.1 := by
    rcases p with ⟨⟨C, y, hy, rfl⟩, x, hx⟩
    exact (clusterOff_of_notMem (Auxiliary49.not_mem_of_mem_cluster_closeAt hy hx) ω).trans
      (cluster_eq_of_mem hx)
  have hinj : Function.Injective site := by
    rintro ⟨C, x⟩ ⟨D, y⟩ h
    have he : C = D := Subtype.ext
      ((hcluster ⟨C, x⟩).symm.trans ((congrArg (clusterOff S ω) h).trans (hcluster ⟨D, y⟩)))
    subst D
    exact congrArg (Sigma.mk C) (Subtype.ext h : x = y)
  have hr : Function.support g ⊆ Set.range site := by
    intro x hx
    by_cases h : x ∈ S
    · exact (hx (by simp [g, clusterOff_of_mem h, finLift, fourierVolume])).elim
    exact ⟨⟨⟨cluster (closeAt S ω) x, x, h, rfl⟩, x, mem_cluster_self _ _⟩, rfl⟩
  let G := fun p : Σ C : clustersOff S ω, C.1 =>
    (attachWeight L B p.2 : ℂ) * finLift (fourierVolume k) p.1
  have hG : G = g ∘ site := by
    funext p
    simp only [Function.comp_apply, g, hcluster]
    rfl
  have hS : Summable G := hG.symm ▸ hs.comp_injective hinj
  have hfactor (C : clustersOff S ω) :
      (∑' y : C.1, G ⟨C, y⟩) = ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume k) C := by
    simp only [G, tsum_mul_right, ← Complex.ofReal_tsum, Auxiliary49.mergeRate_finite_left]
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (attachWeight_nonneg ..)]
  simp_rw [← hfactor]
  refine ⟨hS.sigma, ?_⟩
  calc
    _ = ∑' p, G p := hS.tsum_sigma.symm
    _ = ∑' x, g x := by rw [hG]; exact hinj.tsum_eq hr
    _ = _ := tsum_eq_sum hz

private theorem stable_off (L : ℕ) (cfg : ℕ → Config → Config)
    (hcomm : ∀ n U ω, closeAt U (cfg n ω) = cfg n (closeAt U ω))
    (htrunc : ∀ (n R : ℕ) (x : Site) (ω : Config),
      (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
      cluster (cfg n ω) x = cluster ω x)
    (U : Finset Site) (x : Site) (ω : Config) (hfin : (cluster ω x).Finite) :
    ∀ᶠ n : ℕ in atTop, clusterOff U (cfg n ω) x = clusterOff U ω x := by
  let radius (y : Site) := Finset.univ.sup fun i : Fin 6 => (y i - x i).natAbs
  let R := hfin.toFinset.sup radius
  have hR (y : Site) (hy : y ∈ cluster ω x) (i : Fin 6) : |y i - x i| ≤ (R : ℤ) := by
    have hi : (y i - x i).natAbs ≤ radius y :=
      Finset.le_sup (f := fun j => (y j - x j).natAbs) (Finset.mem_univ i)
    have hyR : radius y ≤ R := Finset.le_sup (hfin.mem_toFinset.mpr hy)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi.trans hyR
  let M := Finset.univ.sup fun i : Fin 6 => (x i).natAbs
  filter_upwards [eventually_ge_atTop (M + R + L)] with n hn
  have margin (i : Fin 6) : |x i| + R + L ≤ (n : ℤ) := by
    have hi : (x i).natAbs ≤ M := Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right hi R) L).trans hn
  have he := htrunc n R x (closeAt U ω) margin fun y hy =>
    hR y (cluster_mono (Auxiliary13.closeAt_le U ω) x hy)
  simp only [clusterOff, hcomm, he]

/-- Free-box convergence of the signed merger mean. Each possible attachment site
contributes at most its weight times the size of its undeleted lattice cluster. -/
private theorem box_transfer {L : ℕ} {β : ℝ≥0} (hχ : susceptibility L β < ⊤)
    (A U : Finset Site) (v : Space) :
    let cfg : ℕ → Config → Config := fun n ω e =>
      if ∀ a ∈ e.1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    let μ := percolationMeasure L β
    let F := fun ω => ∑' C : clustersOff U ω,
      ((mergeRate L A C).toReal : ℂ) * finLift (fourierVolume v) C
    (∀ (n R : ℕ) (x : Site) (ω : Config),
      (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
      cluster (cfg n ω) x = cluster ω x) →
    Integrable F μ ∧ Tendsto (fun n => ∫ ω, F (cfg n ω) ∂μ) atTop (𝓝 (∫ ω, F ω ∂μ)) := by
  intro cfg μ F htrunc
  have hmeas (n : ℕ) : Measurable (cfg n) := by
    refine measurable_pi_iff.mpr fun e => ?_
    dsimp only [cfg]
    split_ifs
    · exact measurable_pi_apply e
    · exact measurable_const
  have hcomm (n : ℕ) (B : Finset Site) (ω : Config) :
      closeAt B (cfg n ω) = cfg n (closeAt B ω) := by
    funext e
    dsimp only [cfg, closeAt]
    split_ifs <;> rfl
  let D := Auxiliary47.attachCandidates L A
  let size := fun (x : Site) (ω : Config) => ((cluster ω x).encard : ℝ≥0∞)
  have hm (x : Site) : Measurable (size x) :=
    Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)
  have hmass (x : Site) : ∫⁻ ω, size x ω ∂μ ≠ ⊤ := by
    have he := lintegral_cluster_add L β 0 x (fun C => (C.encard : ℝ≥0∞))
    simp only [zero_add, (add_left_injective x).encard_image] at he
    exact ne_of_eq_of_ne he hχ.ne
  have hfin : ∀ᵐ ω ∂μ, ∀ x : Site, size x ω < ⊤ :=
    ae_all_iff.mpr fun x => ae_lt_top' (hm x).aemeasurable (hmass x)
  let bound := fun ω => ∑ x ∈ D, ‖(attachWeight L A x : ℂ)‖ * (size x ω).toReal
  have hb : Integrable bound μ :=
    integrable_finsetSum D fun x _ =>
      (integrable_toReal_of_lintegral_ne_top (hm x).aemeasurable (hmass x)).const_mul _
  have hF : Measurable F := by
    dsimp only [F]
    simp_rw [(partition L A U v _).2]
    exact Finset.measurable_fun_sum _ fun x _ =>
      ((Auxiliary52.meas_finLift (fourierVolume v)).comp (Auxiliary47.measurable_clusterOff' U x)).const_mul _
  have hbound (ω η : Config) (hle : η ≤ ω) (hf : ∀ x, size x ω < ⊤) :
      ‖F η‖ ≤ bound ω := by
    dsimp only [F]
    rw [(partition L A U v η).2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hsub := (Auxiliary47.clusterOff_subset_cluster U η x).trans (cluster_mono hle x)
    have h := (Auxiliary580.four_norm v (clusterOff U η x)).trans
      (ENat.toENNReal_le.mpr (Set.encard_le_encard hsub))
    simpa only [toReal_eNorm] using ENNReal.toReal_mono (hf x).ne h
  refine ⟨hb.mono' hF.aestronglyMeasurable (hfin.mono fun ω hf => hbound ω ω le_rfl hf),
    tendsto_integral_of_dominated_convergence bound
      (fun n => (hF.comp (hmeas n)).aestronglyMeasurable) hb ?_ ?_⟩
  · intro n
    filter_upwards [hfin] with ω hf
    apply hbound ω _ _ hf
    intro e
    dsimp only [cfg]
    split_ifs <;> simp
  · filter_upwards [hfin] with ω hf
    have he : ∀ᶠ n in atTop, ∀ x ∈ D, clusterOff U (cfg n ω) x = clusterOff U ω x :=
      (eventually_all_finset D).mpr fun x _ => stable_off L cfg hcomm htrunc U x ω
        (Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp (hf x)))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    dsimp only [F]
    rw [(partition L A U v ω).2, (partition L A U v (cfg n ω)).2]
    exact Finset.sum_congr rfl fun x hx => by rw [hn x hx]

end Auxiliary2971

set_option linter.unusedVariables false in
theorem phased_cycle_merger_equation_and_error_partA_of_inputs
    (h_phased_attachment_deletion_loss_bound : ∀
        (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (B U : Finset (Fin 6 → ℤ)) (hBU : Disjoint B U) (hB : B.Nonempty),
        let f (k : EuclideanSpace ℝ (Fin 6)) :=
          fun x => (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)
        let unit := flowG L β * chiReal L β * B.card
        let loss := fun k => (∑' x, f k x) / (unit : ℂ)
        let μ := percolationMeasure L β
        (∀ x y, twoPointOff L β (B ∪ U) x y ≤ twoPointOff L β B x y ∧
          twoPointOff L β B x y - twoPointOff L β (B ∪ U) x y =
            μ {ω | y ∈ clusterOff B ω x ∧ y ∉ clusterOff (B ∪ U) ω x}) ∧
        0 < unit ∧ (∀ k, Summable (f k) ∧ ‖loss k‖ ≤ contactLoss L β 1 B U ∧
          (unit : ℂ) * loss k = ∑' x, f k x) ∧
        loss 0 = (contactLoss L β 1 B U : ℂ))
    (_h_marked_cycle_exact_merger_expansion :
        let C := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
          (cycleSum L β r a).toReal
        let remainderWeight := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ)
            (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) =>
          ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
            (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
            (cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ)))).toReal *
              (∏ j, ((A.val j).card : ℝ) ^ a j) *
              (flowG L β * chiReal L β *
                (∑ j,
                  ((a j : ℝ) * contactResidual L β 1 (A.val j) (otherClustersUnion A.val j) +
                  if a j = 2 then
                    zetaReal L β / (A.val j).card *
                      contactResidual L β 2 (A.val j) (otherClustersUnion A.val j)
                  else 0)) -
                ∑ j : Fin r, ∑ l : Fin r, if j < l then (mergeRate L (A.val j) (A.val l)).toReal else 0)
        let E := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
          rootBracketReal L β (remainderWeight L β r a)
        let splitSum := fun (L : ℕ) (β : ℝ≥0) (r d : ℕ) (m : Fin d → Fin r) =>
          ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
            C L β (r + 1) (markVector (List.ofFn fun v =>
              if m v < j then (m v).castSucc
              else if j < m v then (m v).succ
              else if v ∈ S then j.succ else j.castSucc))
        let squaredVolume := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
          if ∃ j, a j = 2 then
            flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
              C L β r (fun j => if 0 < a j then 1 else 0)
          else 0
        let integrable := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
          Integrable (fun ω =>
            remainderWeight L β r a ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β)
        (      ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          ∀ (r : ℕ) [NeZero r], 2 ≤ r →
          (∀ i : Fin r, i ≠ 0 →
            let a := markVector [0, i]
            (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
            HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
              (2 * flowG L β * chiReal L β * C L β r a +
                ((i.val : ℝ) + 1) * C L β (r + 1) (markVector [0, i.succ]) +
                ((r : ℝ) - i.val + 1) * C L β (r + 1) (markVector [0, i.castSucc]) +
                E L β r a) (Ici 0) (β : ℝ)) ∧
          (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            let a := markVector (List.ofFn m)
            (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
            HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
              (3 * flowG L β * chiReal L β * C L β r a +
                splitSum L β r 3 m + squaredVolume L β r a + E L β r a) (Ici 0) (β : ℝ))))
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
        (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    (_h_attachment_row_marginal_and_loss_bounds :
        ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
              attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
            (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
              volumeBiased L β (attachmentRow L β f) = pair f) ∧
            ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
              attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (R : ℕ) :
    ∃ c > (0 : ℝ),
    ∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let Site := Fin 6 → ℤ
      let Space := EuclideanSpace ℝ (Fin 6)
      let μ := percolationMeasure L β
      let lam := flowLambda L β
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let θ (w : Space) : UnitAddTorus (Fin 6) :=
        fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
      let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) (w : Space) =>
        phasedCycleSum L b.toNNReal r i w
      let rs := fun (w : Space) => markRayleigh L β (θ w)
      let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        (2 * G * χ : ℝ) * rs w * phase β r i w +
          ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
          ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
      let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
      (∀ w : Space, ‖w‖ * ξ ≤ 1 →
        0 < phi L β (θ w) ∧
        ∀ v : Space, (v = w ∨ v = -w) →
        ∀ A S : Finset Site, Disjoint A S → A.Nonempty →
          let unit := G * χ * A.card
          let delTerm := fun x : Site =>
            (attachWeight L A x : ℂ) * phasedDeletionIncrement L β A S x v
          let loss := (∑' x, delTerm x) / (unit : ℂ)
          let terms (ω : Bond → Bool) := fun H : clustersOff (S ∪ A) ω =>
            ((mergeRate L A H).toReal : ℂ) * finLift (fourierVolume v) H
          0 < unit ∧ Summable delTerm ∧ ‖loss‖ ≤ contactLoss L β 1 A S ∧
          (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' H, terms ω H) μ ∧
          (∫ ω, ∑' H, terms ω H ∂μ) =
            (G * χ : ℝ) * (rs w * fourierVolume v A +
              (A.card : ℂ) * (markResidual L β (θ v) A - loss))) := by
  refine ⟨1, one_pos, ?_⟩
  intro δ c₀ K K' _ _ _ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth M
  refine ⟨1, one_pos, ?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨1, one_pos, 1, le_rfl, ?_⟩
  intro L hL T _ β hβ _ _ Site Space μ lam G χ ξ θ phase rs main err w _
  have hp := phi_bounds hL hβ (θ w)
  refine ⟨hp.2.2.1.trans_le hp.2.2.2, ?_⟩
  intro v hv A S hAS hA unit delTerm loss terms
  have hd := h_phased_attachment_deletion_loss_bound L hL β hβ A S hAS hA
  have hl := hd.2.2.1 (-v)
  simp only [neg_neg] at hl
  refine ⟨hd.2.1, hl.1, hl.2.1, ?_⟩
  have hr : markRayleigh L β (θ (-v)) = rs w := by
    rcases hv with rfl | rfl
    · exact Auxiliary580.ray_even hβ v
    · rw [neg_neg]
  have hm := deleted_mean_phased_attachment_volume_of_inputs
    (@contactOperator_self_adjoint) (@cluster_conditioning_indep)
    (@exterior_deletion_loss_nonneg) h_phased_attachment_deletion_loss_bound
    L hL β hβ A S hAS hA (-v)
  dsimp only at hm
  simp only [neg_neg] at hm
  dsimp only [θ] at hr
  rw [hr] at hm
  obtain ⟨_, _, _, hχ⟩ := (h_subcritical_uniform_integrability L hL β hβ).1
  have hmass := (hχ β le_rfl).1.trans_lt ENNReal.ofReal_lt_top
  have htransfer := Auxiliary2971.box_transfer hmass A (S ∪ A) v
    (fun n R x ω h => ((h_box_truncation L).1 n R x ω h).2)
  exact ⟨hm.1, htransfer.1, hm.2.2⟩

end Z6
