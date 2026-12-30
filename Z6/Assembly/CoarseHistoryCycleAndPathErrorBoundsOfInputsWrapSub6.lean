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
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import all Z6.Proofs.NormalizedScalarPathDeficitEquationsAux
import Z6.Assembly.ExactPositiveDeficitPathHierarchy

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2673

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def ruleK (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (i : Fin n)
    (k : EuclideanSpace ℝ (Fin 6)) (take : ℂ → ℂ) (chord : Bool)
    (A : Fin n → Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) : ℂ × ℂ × ℂ :=
  let Site := Fin 6 → ℤ
  let Space := EuclideanSpace ℝ (Fin 6)
  let G := flowG L β
  let χ := chiReal L β
  let gx := G * χ
  let ζ := zetaReal L β
  let μ := percolationMeasure L β
  let θ (k : Space) : UnitAddTorus (Fin 6) := fun e =>
    ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
  let d (k : Space) (U : Finset Site) (u v : Site) :=
    ∑' z : Site, ∑' y : Site, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
  let q (m : ℕ+) (U : Finset Site) (u v : Site) := (offDeficit L β U 1 m u v : ℂ)
  let rH (k : Space) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
    finLift (fun B =>
      let del := (∑' x : Site, (attachWeight L B x : ℂ) *
        phasedDeletionIncrement L β B U x (-k)) / (gx * B.card : ℝ)
      (B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
        phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
  let r (p m : ℕ+) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
    finLift (fun B => (((B.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 B U *
      momentDeletionIncrement L β U B m v : ℝ) : ℂ)) (clusterOff U ω u)
  let r₂ (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
    finLift (fun B => ((ζ * B.card * contactResidual L β 2 B U *
      momentDeletionIncrement L β U B 1 v : ℝ) : ℂ)) (clusterOff U ω u)
  let change (take : ℂ → ℂ) (U : Finset Site) (f : Finset Site → ℂ)
      (rate : Set Site → ℝ) :=
    ∫ ω, ∑' Y : clustersOff U ω, (rate Y.val : ℂ) *
      finLift (fun B => take (f (U ∪ B) - f U)) Y ∂μ
  let U := pathUnion A
  let a := (A i).card
  let W (Y : Set Site) := (mergeRate L U Y).toReal
  let Wmk (Y : Set Site) := (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal
  let cut := if chord then
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    else 0
  let first := (gx : ℂ) * (∫ η, take (rH k U u v η) + take (rH (-k) U v u η) ∂μ) +
    change take U (fun D => d k D u v) W - (cut : ℂ) * d k U u v
  let marked := (a : ℂ) * ((gx : ℂ) *
    (∫ η, take (r 1 1 U u v η) + take (r 1 1 U v u η) ∂μ) +
    change take U (fun D => q 1 D u v) W - (cut : ℂ) * q 1 U u v) +
    (gx * a : ℝ) * take ((contactResidual L β 1 (A i) (otherClustersUnion A i) : ℂ) * q 1 U u v) +
    change take U (fun D => q 1 D u v) Wmk
  let second := (gx : ℂ) * (∫ η, take (r 1 2 U u v η) + 2 * take (r 2 1 U v u η) +
    take (r₂ U v u η) ∂μ) + change take U (fun D => q 2 D u v) W -
    (cut : ℂ) * q 2 U u v
  (first, marked, second)

private noncomputable def kerK (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (i : Fin n)
    (k : EuclideanSpace ℝ (Fin 6)) (take : ℂ → ℂ) (chord : Bool)
    (w : (Bond → Bool) → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) →
      (Fin 6 → ℤ) → ℝ≥0) :
    (Bond → Bool) → (Fin n → Finset (Fin 6 → ℤ)) → ℂ × ℂ × ℂ :=
  fun ω A =>
    let U := pathUnion A
    let internal (U : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) := fun e : Bond =>
      if ∀ x ∈ e.val, x ∈ U then ω e else false
    ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0),
    ∑' u : {x : Fin 6 → ℤ // x ∉ U}, ∑' v : {x : Fin 6 → ℤ // x ∉ U},
      (interaction L (u.val - b) * interaction L (v.val - c) *
        (w (internal U ω) U b c u v : ℝ)) • ruleK L β n i k take chord A u v

private theorem contract_vol (L : ℕ) (β : ℝ≥0) (U A D V : Finset (Fin 6 → ℤ)) (h : U ⊆ V)
    (k : EuclideanSpace ℝ (Fin 6)) :
    Auxiliary564.contract L U A D (fun u v => Auxiliary580.vol L β V u v k) =
      phasedPathEndDeficit L β A D V k := by
  rw [Auxiliary564.contract_eq]
  exact Auxiliary580.pair_vol L β A D U V h k

private theorem chg_contract (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U A D W : Finset (Fin 6 → ℤ)) (k0 : ℕ) {R : Set (Fin 6 → ℤ) → ℝ}
    (hr : ∀ Y, R Y = (mergeRate L W Y * (Y.encard : ℝ≥0∞) ^ k0).toReal)
    (k : EuclideanSpace ℝ (Fin 6)) :
    Auxiliary564.contract L U A D (fun u v => Auxiliary564.change L β U R (fun V => Auxiliary580.vol L β V u v k)) =
      Auxiliary564.change L β U R (fun V => phasedPathEndDeficit L β A D V k) := by
  let F (p : Auxiliary564.Out U × Auxiliary564.Out U) (V : Finset (Fin 6 → ℤ)) : ℂ := Auxiliary580.vol L β V p.1 p.2 k
  let d (p : Auxiliary564.Out U × Auxiliary564.Out U) (Y : Finset (Fin 6 → ℤ)) := F p (U ∪ Y) - F p U
  let C := (susceptibility L β * susceptibility L β).toReal
  have hs : susceptibility L β * susceptibility L β ≠ ⊤ :=
    ENNReal.mul_ne_top (susceptibility_lt_top hb).ne (susceptibility_lt_top hb).ne
  have hf (p) (V) : ‖F p V‖ ≤ C := by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hs (Auxiliary580.vol_norm hb V p.1 p.2 k)
  have hc : 0 ≤ C := ENNReal.toReal_nonneg
  have h (p) := Auxiliary564.row_int hL hb U W k0 hr (d p) (add_nonneg hc hc)
    (fun Y => (norm_sub_le ..).trans (add_le_add (hf p _) (hf p _)))
  let s := Auxiliary564.pair L U A D
  let w (p : Auxiliary564.Out U × Auxiliary564.Out U) := (Auxiliary564.wt L A D p : ℂ)
  change (∑ p ∈ s, w p * ∫ ω, Auxiliary564.row U R (d p) ω ∂percolationMeasure L β) = _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s (fun p _ => (h p).1.const_mul (w p))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun p => (h p).2)] with ω hω
  have hs := hasSum_sum (s := s) (fun p _ => (hω p).hasSum.mul_left (w p))
  refine hs.tsum_eq.symm.trans (tsum_congr fun Y => ?_)
  unfold finLift
  split
  · rename_i hY
    dsimp only
    rw [← contract_vol L β U A D _ Finset.subset_union_left k,
      ← contract_vol L β U A D U le_rfl k]
    unfold Auxiliary564.contract
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [d, F, w]; ring
  simp

private noncomputable def resF (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6))
    (A : Fin n → Finset (Fin 6 → ℤ)) : ℂ :=
  let Site := Fin 6 → ℤ
  let Space := EuclideanSpace ℝ (Fin 6)
  let μ := percolationMeasure L β
  let gx := flowG L β * chiReal L β
  let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
  let del (k : Space) (B U : Finset Site) :=
    (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
      (gx * B.card : ℝ)
  let rh (k : Space) (U : Finset Site) (u v : Site) := fun ω =>
    finLift (fun B => (B.card : ℂ) * (markResidual L β (θ (-k)) B - del k B U) *
      phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
  let U := pathUnion A
  (gx : ℂ) * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
    (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
      (∫ ω, rh k U u v ω + rh (-k) U v u ω ∂μ)

private noncomputable def cycF (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6))
    (A : Fin n → Finset (Fin 6 → ℤ)) : ℂ :=
  phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) k *
    ((∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal : ℝ) : ℂ)

private noncomputable def domF (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6))
    (A : Fin n → Finset (Fin 6 → ℤ)) : ℂ :=
  let U := pathUnion A
  ∫ ω, ∑' Y : clustersOff U ω, ((mergeRate L U Y).toReal : ℂ) *
    finLift (fun Y' => phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (U ∪ Y') k -
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k) Y ∂percolationMeasure L β

private noncomputable def rhK (L : ℕ) (β : ℝ≥0) (k : EuclideanSpace ℝ (Fin 6))
    (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (ω : Bond → Bool) : ℂ :=
  finLift (fun B =>
    let del := (∑' x : Fin 6 → ℤ, (attachWeight L B x : ℂ) *
      phasedDeletionIncrement L β B U x (-k)) / ((flowG L β * chiReal L β) * B.card : ℝ)
    (B.card : ℂ) * (markResidual L β (fun e => ((((-k) e) / (2 * Real.pi) : ℝ) : UnitAddCircle)) B
        - del) * phasedDeletionIncrement L β U B v k) (clusterOff U ω u)

private theorem kerK_fst (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n]
    (i : Fin n) (k : EuclideanSpace ℝ (Fin 6)) (ω : Bond → Bool) (a : Fin n → Finset (Fin 6 → ℤ)) :
    (kerK L β n i k id true (fun _ _ _ _ _ _ => 1) ω a).1 =
      resF L β n k a - cycF L β n k a + domF L β n k a := by
  dsimp only [kerK]
  rw [Auxiliary564.packed (f := fun u v => ruleK L β n i k id true a u v)]
  dsimp only
  have e1 : (fun u v => (ruleK L β n i k id true a u v).1) = fun u v =>
      (((flowG L β * chiReal L β : ℝ) : ℂ) *
        (∫ η, rhK L β k (pathUnion a) u v η + rhK L β (-k) (pathUnion a) v u η
          ∂percolationMeasure L β) +
        Auxiliary564.change L β (pathUnion a) (fun Y => (mergeRate L (pathUnion a) Y).toReal)
          (fun V => Auxiliary580.vol L β V u v k)) -
      ((∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (a j) (a l)).toReal : ℝ) : ℂ) *
        Auxiliary580.vol L β (pathUnion a) u v k := rfl
  rw [e1, Auxiliary564.contract_sub, Auxiliary564.contract_add, Auxiliary564.contract_mul, Auxiliary564.contract_mul,
    chg_contract hL hb _ _ _ (pathUnion a) 0 (fun Y => by simp) k,
    contract_vol L β _ _ _ _ le_rfl k, Auxiliary564.contract_eq]
  have hres : resF L β n k a = ((flowG L β * chiReal L β : ℝ) : ℂ) *
      ∑' (u : Auxiliary564.Out (pathUnion a)) (v : Auxiliary564.Out (pathUnion a)),
        ((attachWeight L (a 0) u * attachWeight L (a (Fin.rev 0)) v : ℝ) : ℂ) *
          ∫ η, rhK L β k (pathUnion a) u v η + rhK L β (-k) (pathUnion a) v u η
            ∂percolationMeasure L β := rfl
  rw [hres]
  have hcyc : cycF L β n k a = ((∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·),
      (mergeRate L (a j) (a l)).toReal : ℝ) : ℂ) *
      phasedPathEndDeficit L β (a 0) (a (Fin.rev 0)) (pathUnion a) k := by
    rw [cycF, mul_comm]
  rw [hcyc]
  have hdom : domF L β n k a = Auxiliary564.change L β (pathUnion a)
      (fun Y => (mergeRate L (pathUnion a) Y).toReal)
      (fun V => phasedPathEndDeficit L β (a 0) (a (Fin.rev 0)) V k) := rfl
  rw [hdom]
  ring

private theorem obs_fst {n : ℕ} [NeZero n] {ω : Bond → Bool} {r : ℕ} (hg : Auxiliary877.good L n r ω)
    (hf : (cluster ω 0).Finite) (f : (Bond → Bool) → Auxiliary564.Path n → ℂ × ℂ × ℂ)
    (R C D : Auxiliary564.Path n → ℂ) (he : ∀ a, (f ω a).1 = R a - C a + D a) :
    (Auxiliary564.obsE L f ω).1 = Auxiliary564.obsC L R ω - Auxiliary564.obsC L C ω + Auxiliary564.obsC L D ω := by
  have hs := (((Auxiliary564.summed hg hf R).sub (Auxiliary564.summed hg hf C)).add (Auxiliary564.summed hg hf D))
  have hsum := Auxiliary564.summed hg hf (f ω)
  have h1 := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).hasSum hsum
  simp only [ContinuousLinearMap.coe_fst', Prod.smul_fst] at h1
  have h2 := hs.congr_fun (g := fun a : Auxiliary564.Paths n ω => (pathWeight L a.val).toReal • (f ω a.val).1)
    (fun a => by simp [he, smul_add, smul_sub])
  have hu := h1.unique h2
  unfold Auxiliary564.obsE Auxiliary564.obsC
  rw [Prod.smul_fst, hsum.tsum_eq, hu]
  simp [Complex.real_smul, div_eq_inv_mul, mul_sub]

private theorem fst_integral (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {n : ℕ}
    [NeZero n] {R C D : Auxiliary564.Path n → ℂ} {f : (Bond → Bool) → Auxiliary564.Path n → ℂ × ℂ × ℂ}
    (hR : Integrable (Auxiliary564.obsC L R) (percolationMeasure L β))
    (hC : Integrable (Auxiliary564.obsC L C) (percolationMeasure L β))
    (hD : Integrable (Auxiliary564.obsC L D) (percolationMeasure L β))
    (hi : Integrable (Auxiliary564.obsE L f) (percolationMeasure L β))
    (he : ∀ ω a, (f ω a).1 = R a - C a + D a) :
    (∫ ω, Auxiliary564.obsE L f ω ∂percolationMeasure L β).1 =
      rootBracketComplex L β (F16.pathSum L n R) - rootBracketComplex L β (F16.pathSum L n C) +
        rootBracketComplex L β (F16.pathSum L n D) := by
  have eq : (fun ω => (Auxiliary564.obsE L f ω).1) =ᵐ[percolationMeasure L β] (fun ω =>
      Auxiliary564.obsC L R ω - Auxiliary564.obsC L C ω + Auxiliary564.obsC L D ω) := by
    filter_upwards [(Auxiliary877.card_bound_integral hL hb n 0).1, Auxiliary45.ae_all_clusters_finite hb]
      with ω hw hf
    obtain ⟨r, hr⟩ := hw
    exact obs_fst hr (hf 0) f R C D (he ω)
  calc (∫ ω, Auxiliary564.obsE L f ω ∂percolationMeasure L β).1
      = ∫ ω, (Auxiliary564.obsE L f ω).1 ∂percolationMeasure L β :=
        ((ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).integral_comp_comm hi).symm
    _ = ∫ ω, (Auxiliary564.obsC L R ω - Auxiliary564.obsC L C ω + Auxiliary564.obsC L D ω) ∂percolationMeasure L β :=
        integral_congr_ae eq
    _ = _ := (integral_add (hR.sub hC) hD).trans (congrArg (· + _) (integral_sub hR hC))

private theorem norm_core (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n]
    (k : EuclideanSpace ℝ (Fin 6)) (i : Fin n) {bound : ℝ}
    (hu : 0 < flowG L β * chiReal L β * cycleUnitU L β (n + 1)) (hζ : 0 < zetaReal L β)
    (hi : Integrable (Auxiliary564.obsE L (kerK L β n i k id true (fun _ _ _ _ _ _ => 1)))
      (percolationMeasure L β))
    (he : let u := flowG L β * chiReal L β * cycleUnitU L β (n + 1)
      let e := ∫ ω, Auxiliary564.obsE L (kerK L β n i k id true (fun _ _ _ _ _ _ => 1)) ω
        ∂percolationMeasure L β
      ‖e.1‖ / u + ‖e.2.1‖ / (u * zetaReal L β) + ‖e.2.2‖ / (u * zetaReal L β) ≤ bound) :
    ‖Auxiliary565.remainder L β n k‖ / (flowG L β * chiReal L β * cycleUnitU L β (n + 1)) ≤ bound := by
  obtain ⟨hh, -⟩ := exact_positive_deficit_path_hierarchy L hL β hb n
  obtain ⟨hiR, hiC, hiD, -⟩ := hh k
  have h := fst_integral hL hb (R := resF L β n k) (C := cycF L β n k) (D := domF L β n k)
    hiR hiC hiD hi (fun ω a => kerK_fst hL hb n i k ω a)
  have h2 : ‖Auxiliary565.remainder L β n k‖ = ‖(∫ ω, Auxiliary564.obsE L
      (kerK L β n i k id true (fun _ _ _ _ _ _ => 1)) ω ∂percolationMeasure L β).1‖ := by
    rw [h]; rfl
  rw [h2]
  have hz : 0 ≤ ‖(∫ ω, Auxiliary564.obsE L (kerK L β n i k id true (fun _ _ _ _ _ _ => 1)) ω
      ∂percolationMeasure L β).2.1‖ / ((flowG L β * chiReal L β * cycleUnitU L β (n + 1)) *
        zetaReal L β) := by positivity
  have hz' : 0 ≤ ‖(∫ ω, Auxiliary564.obsE L (kerK L β n i k id true (fun _ _ _ _ _ _ => 1)) ω
      ∂percolationMeasure L β).2.2‖ / ((flowG L β * chiReal L β * cycleUnitU L β (n + 1)) *
        zetaReal L β) := by positivity
  simp only at he
  linarith

theorem sub6_path_error (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβ0 : 1 / 2 ≤ (β : ℝ)) (hξ : 0 < corrLength L β)
    (rankMax n order : ℕ) [NeZero n] (hn : n ≤ rankMax) (horder : 1 ≤ order)
    (j Cun cun cph C c : ℝ) (Cph : ℕ → ℝ) (hj : 0 < j) (hj1 : j < 1)
    (hCun : 0 < Cun) (hCunC : Cun ≤ C) (hcun : c ≤ cun) (hcph : c ≤ cph)
    (hCph : ∀ d : ℕ, 1 ≤ d → d ≤ order → 0 < Cph d ∧ Cph d ≤ C)
    (hun :
      let Site := Fin 6 → ℤ
      let Space := EuclideanSpace ℝ (Fin 6)
      let G := flowG L β
      let χ := chiReal L β
      let gx := G * χ
      let ζ := zetaReal L β
      let μ := percolationMeasure L β
      let θ (k : Space) : UnitAddTorus (Fin 6) := fun e =>
        ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
      let d (k : Space) (U : Finset Site) (u v : Site) :=
        ∑' z : Site, ∑' y : Site, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
      let q (m : ℕ+) (U : Finset Site) (u v : Site) := (offDeficit L β U 1 m u v : ℂ)
      let rH (k : Space) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
        finLift (fun B =>
          let del := (∑' x : Site, (attachWeight L B x : ℂ) *
            phasedDeletionIncrement L β B U x (-k)) / (gx * B.card : ℝ)
          (B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
            phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
      let r (p m : ℕ+) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
        finLift (fun B => (((B.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 B U *
          momentDeletionIncrement L β U B m v : ℝ) : ℂ)) (clusterOff U ω u)
      let r₂ (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
        finLift (fun B => ((ζ * B.card * contactResidual L β 2 B U *
          momentDeletionIncrement L β U B 1 v : ℝ) : ℂ)) (clusterOff U ω u)
      let change (take : ℂ → ℂ) (U : Finset Site) (f : Finset Site → ℂ)
          (rate : Set Site → ℝ) :=
        ∫ ω, ∑' Y : clustersOff U ω, (rate Y.val : ℂ) *
          finLift (fun B => take (f (U ∪ B) - f U)) Y ∂μ
      let normTerm : ℂ → ℂ := fun z => (‖z‖ : ℂ)
      let bound := Cun * j ^ cun
      0 < gx ∧ 0 < ζ ∧
      clockRhoH L β / (gx * cycleUnitU L β 2) +
        clockRhoM L β / (gx * cycleUnitU L β 2 * ζ) ≤ bound ∧
      ∀ (n : ℕ) [NeZero n], n ≤ rankMax →
        let internal (U : Finset Site) (ω : Bond → Bool) := fun e : Bond =>
          if ∀ x ∈ e.val, x ∈ U then ω e else false
        let kernel (i : Fin n) (k : Space) (take : ℂ → ℂ) (chord : Bool)
            (w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0)
            (ω : Bond → Bool) (A : Fin n → Finset Site) : ℂ × ℂ × ℂ :=
          let U := pathUnion A
          let a := (A i).card
          let W (Y : Set Site) := (mergeRate L U Y).toReal
          let Wmk (Y : Set Site) := (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal
          let cut := if chord then
              ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
            else 0
          let rule (u v : Site) : ℂ × ℂ × ℂ :=
            let first := (gx : ℂ) * (∫ η, take (rH k U u v η) + take (rH (-k) U v u η) ∂μ) +
              change take U (fun D => d k D u v) W - (cut : ℂ) * d k U u v
            let marked := (a : ℂ) * ((gx : ℂ) *
              (∫ η, take (r 1 1 U u v η) + take (r 1 1 U v u η) ∂μ) +
              change take U (fun D => q 1 D u v) W - (cut : ℂ) * q 1 U u v) +
              (gx * a : ℝ) * take ((contactResidual L β 1 (A i) (otherClustersUnion A i) : ℂ) * q 1 U u v) +
              change take U (fun D => q 1 D u v) Wmk
            let second := (gx : ℂ) * (∫ η, take (r 1 2 U u v η) + 2 * take (r 2 1 U v u η) +
              take (r₂ U v u η) ∂μ) + change take U (fun D => q 2 D u v) W -
              (cut : ℂ) * q 2 U u v
            (first, marked, second)
          ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0),
          ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
            (interaction L (u.val - b) * interaction L (v.val - c) * (w (internal U ω) U b c u v : ℝ)) •
              rule u v
        let terms (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) (ω : Bond → Bool) :=
          fun A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)} =>
            (pathWeight L A.val).toReal • kern ω A.val
        let integrand (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
          fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ • ∑' A, terms kern ω A
        let normalized (e : ℂ × ℂ × ℂ) :=
          let unit := gx * cycleUnitU L β (n + 1)
          ‖e.1‖ / unit + ‖e.2.1‖ / (unit * ζ) + ‖e.2.2‖ / (unit * ζ)
        let estimate (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
          (∀ᵐ ω ∂μ, Summable (terms kern ω)) ∧ Integrable (integrand kern) μ ∧
            normalized (∫ ω, integrand kern ω ∂μ) ≤ bound
        0 < cycleUnitU L β (n + 1) ∧
        ∀ (k : Space) (i : Fin n), ‖k‖ * corrLength L β ≤ 1 →
          estimate (kernel i k id true (fun _ _ _ _ _ _ => 1)) ∧
          estimate (kernel i k normTerm false (fun _ _ _ _ _ _ => 1)) ∧
          (n = 1 →
            ∀ w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0,
              (∀ F b c u v, Measurable fun ω => w ω F b c u v) →
              (∀ ω F b c u v, w ω F b c u v ≤ 1) →
              estimate (kernel i k id false w) ∧ estimate (kernel i k normTerm false w))
      )
    (hph :
      ∀ d : ℕ, 1 ≤ d → d ≤ order →
      let Site := Fin 6 → ℤ
      let Shape := Finset Site
      let Tuple := Fin n → Shape
      let Test := Site → ℂ
      let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
      let one : LabelWeight := fun _ _ _ _ => 1
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let U := fun A : Tuple => pathUnion A
      let path := fun (w : LabelWeight)
          (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
        rootBracketComplex L β fun η => finLift fun F =>
          ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
            ((pathWeight L A.val).toReal : ℂ) *
            ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
              (w η A.val b c : ℂ) *
              ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
      let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
      let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
        markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
      let D := fun (f : Test) (U : Shape) (u v : Site) =>
        ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
      let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
      let X := fun (w : LabelWeight) (f : Test) =>
        path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
      let Y := fun (w : LabelWeight) (f : Test) =>
        path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
          (fun z => f (-z)) ∂percolationMeasure L β
      let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
        D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          ((mergeRate L (A i) (A j)).toReal : ℂ))
      let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
        ∫ η, ∑' C : clustersOff (U A) η,
          ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
            ∑' z, ∑' y, f (y - z) *
              ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
            C.val ∂percolationMeasure L β
      let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
        X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
          Ch w (phased k) - DD w (phased k)
      let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
        k + z • EuclideanSpace.single e (1 : ℝ)
      ∀ w : LabelWeight, (∀ η A b c, w η A b c ≤ 1) →
        (∀ A b c, Measurable (fun η => w η A b c)) → (n ≠ 1 → w = one) →
        ContDiffAt ℝ 2 (E w) 0 ∧
        ‖Laplacian.laplacian (E w) 0‖ / (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) ≤ Cph d * j ^ cph ∧
        ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
          ContDiffAt ℝ (2 * d : ℕ) (E w) k ∧
          ∀ e : Fin 6, ‖iteratedDeriv (2 * d) (fun z => E w (line k e z)) 0‖ ≤
            Cph d * G * χ * cycleUnitU L β (n + 1) * ξ ^ (2 * d) * j ^ (-(2 : ℤ))
      ) :
    let G := flowG L β
    let χ := chiReal L β
    let ξ := corrLength L β
    let unit := G * χ * cycleUnitU L β (n + 1)
    let H := fun (x : ℝ) (m : ℕ) [NeZero m] => phasedPathDeficit L x.toNNReal m
    let E := fun k : EuclideanSpace ℝ (Fin 6) =>
      let r := markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
      deriv (fun x => H x n k) (β : ℝ) - (2 * G * χ : ℝ) * r * H β n k -
        (n + 2 : ℕ) * H β (n + 1) k - phasedCycleSum L β (n + 2) 1 k
    ContDiffAt ℝ 2 E 0 ∧ ‖Laplacian.laplacian E 0‖ ≤ C * j ^ c * unit * ξ ^ 2 ∧
    (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
      DifferentiableAt ℝ (fun x => H x n k) (β : ℝ) ∧ ‖E k‖ ≤ C * j ^ c * unit ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ order →
        ContDiffAt ℝ (2 * d : ℕ) E k ∧
        ∀ e : Fin 6, ‖iteratedDeriv (2 * d)
          (fun z : ℝ => E (k + z • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
            C * unit * ξ ^ (2 * d) * j ^ (-(2 : ℤ))) := by
  intro G χ ξ unit H E
  have hn0 : 0 < n := NeZero.pos n
  obtain ⟨hgx, hζ, -, hrank⟩ := hun
  obtain ⟨hU, hk⟩ := hrank n hn
  have hx : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num) hβ0
  have hrem : ∀ k, DifferentiableAt ℝ (fun x => H x n k) (β : ℝ) ∧
      E k = Auxiliary565.remainder L β n k := by
    intro k
    open Auxiliary565 Auxiliary580 in
    have hd : HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
        (((2 * gx L β : ℝ) : ℂ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
          ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) k + phasedCycleSum L β (n + 2) 1 k +
          br L β (fun A : T n => (gx L β : ℂ) * pair L (A 0) (A (Fin.rev 0))
            (fun u v : Out (pathUnion A) => ∫ ω, rh L β k u v ω + rh L β (-k) v u ω ∂μ L β)) -
          br L β (fun A : T n => ep L β k A * (rates L A : ℂ)) +
          br L β (changeDom L β k : T n → ℂ)) (Set.Ici 0) (β : ℝ) :=
      ((exact_positive_deficit_path_hierarchy L hL β hβ n).1 k).2.2.2
    have hd' := hd.hasDerivAt (Ici_mem_nhds hx)
    refine ⟨hd'.differentiableAt, ?_⟩
    simp only [E, H, G, χ]
    rw [hd'.deriv, Auxiliary565.remainder, show ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 2 by push_cast; rfl,
      mul_assoc 2]
    simp only [Real.toNNReal_coe]
    have e : ((2 * Auxiliary580.gx L β : ℝ) : ℂ) = ((2 * (flowG L β * chiReal L β) : ℝ) : ℂ) := rfl
    have e2 : markRayleigh L β (Auxiliary580.θ k) =
        markRayleigh L β fun i => ((k.ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle) := rfl
    rw [e, e2]
    abel
  have hER : E = Auxiliary565.remainder L β n := funext fun k => (hrem k).2
  have he := Auxiliary565.error_eq (L := L) (β := β) hL hβ n
  have hw : ∀ d : ℕ, 1 ≤ d → d ≤ order →
      ContDiffAt ℝ 2 (Auxiliary565.remainder L β n) 0 ∧
      ‖Laplacian.laplacian (Auxiliary565.remainder L β n) 0‖ /
        (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) ≤ Cph d * j ^ cph ∧
      ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
        ContDiffAt ℝ (2 * d : ℕ) (Auxiliary565.remainder L β n) k ∧
        ∀ e : Fin 6, ‖iteratedDeriv (2 * d)
          (fun z : ℝ => Auxiliary565.remainder L β n (k + z • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
            Cph d * G * χ * cycleUnitU L β (n + 1) * ξ ^ (2 * d) * j ^ (-(2 : ℤ)) := by
    intro d h1 h2
    have h := hph d h1 h2 (fun _ _ _ _ => 1) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ => measurable_const) (fun _ => rfl)
    rw [← he]
    exact h
  have hnorm : ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
      ‖Auxiliary565.remainder L β n k‖ ≤ C * j ^ c * unit := by
    intro k hkξ
    have hu0 : 0 < G * χ * cycleUnitU L β (n + 1) := mul_pos hgx hU
    have h := (hk k ⟨0, hn0⟩ hkξ).1
    have h2 := norm_core hL hβ n k ⟨0, hn0⟩ hu0 hζ h.2.1 h.2.2
    have h3 := (div_le_iff₀ hu0).1 h2
    have hjc' : j ^ cun ≤ j ^ c := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hcun
    have hm : Cun * j ^ cun ≤ C * j ^ c :=
      mul_le_mul hCunC hjc' (Real.rpow_nonneg hj.le _) (hCun.le.trans hCunC)
    exact h3.trans (mul_le_mul_of_nonneg_right hm hu0.le)
  have hjc : j ^ cph ≤ j ^ c := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hcph
  have hj0 : 0 ≤ j ^ c := Real.rpow_nonneg hj.le _
  have hu : unit = G * χ * cycleUnitU L β (n + 1) := rfl
  have hGχ : 0 < G * χ := hgx
  have hpos : 0 < G * χ * cycleUnitU L β (n + 1) := mul_pos hGχ hU
  rw [hER]
  refine ⟨(hw 1 le_rfl horder).1, ?_, fun k hk => ⟨(hrem k).1, ?_, fun d h1 h2 => ?_⟩⟩
  · have h := ((div_le_iff₀ (mul_pos hpos (pow_pos hξ 2))).1 (hw 1 le_rfl horder).2.1)
    have hC1 := hCph 1 le_rfl horder
    calc ‖Laplacian.laplacian (Auxiliary565.remainder L β n) 0‖
        ≤ Cph 1 * j ^ cph * (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) := h
      _ ≤ C * j ^ c * (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hC1.2 hjc (Real.rpow_nonneg hj.le _) (hC1.1.le.trans hC1.2))
          (mul_pos hpos (pow_pos hξ 2)).le
      _ = C * j ^ c * unit * ξ ^ 2 := by rw [hu]; ring
  · exact hnorm k hk
  · refine ⟨((hw d h1 h2).2.2 k hk).1, fun e => ?_⟩
    refine (((hw d h1 h2).2.2 k hk).2 e).trans ?_
    have hC1 := hCph d h1 h2
    have hz : 0 ≤ ξ ^ (2 * d) * j ^ (-(2 : ℤ)) := by positivity
    calc Cph d * G * χ * cycleUnitU L β (n + 1) * ξ ^ (2 * d) * j ^ (-(2 : ℤ))
        = Cph d * (G * χ * cycleUnitU L β (n + 1)) * (ξ ^ (2 * d) * j ^ (-(2 : ℤ))) := by ring
      _ ≤ C * (G * χ * cycleUnitU L β (n + 1)) * (ξ ^ (2 * d) * j ^ (-(2 : ℤ))) := by
        gcongr
        exact hC1.2
      _ = C * unit * ξ ^ (2 * d) * j ^ (-(2 : ℤ)) := by rw [hu]; ring

end Z6.Auxiliary2673
