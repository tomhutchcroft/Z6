module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The mixed kernel decomposition

Conditional proof of `mixed_attachment_kernel_decomposition`: the three bounds come from the three
input statements, and the domination of the kernels by their zero-frequency parts is proved here:
the sprinkled good event is contained in the connection event of the superposed configuration, so
the positive part is dominated by the mixed contact kernel termwise.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary384

open Auxiliary77 (Site Shape shift)

private theorem contact_eq (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    markedContactKernel L β (fun _ _ _ _ => 1) A.1 C.1 = (Auxiliary77.contact L β A C : ℂ) := by
  rw [Auxiliary257.markedContactKernel_one, Auxiliary77.contact, ENNReal.tsum_toReal_eq]
  · congr 1
    apply tsum_congr
    intro u
    rw [ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun v => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..),
          ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..)]
    · intro v
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((prob_le_one : twoPointOff L β (A.1 ∪ C.1) u v ≤ 1).trans_lt ENNReal.one_lt_top).ne)
        ENNReal.ofReal_ne_top
  · intro u
    have hsum : (∑' v, ENNReal.ofReal (attachWeight L C.1 v)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (Auxiliary257.attachWeight_nonneg L C.1)
        (Auxiliary257.summable_attachWeight L C.1)]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r :=
      attachWeight L A.1 u)) hsum) ?_
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro v
    have hp : twoPointOff L β (A.1 ∪ C.1) u v ≤ 1 := prob_le_one
    simpa only [mul_one] using mul_le_mul_left (mul_le_mul_right hp _) _

/-! ### Connectivity in the superposed configuration -/

private theorem avoid_of_mem {U : Finset Site} {ω : Bond → Bool} {x y : Site}
    (hx : x ∉ U) (hy : y ∈ cluster (closeAt U ω) x) : y ∉ U := by
  change Relation.ReflTransGen _ x y at hy
  induction hy with
  | refl => exact hx
  | @tail b c _ hbc _ =>
    intro hcU
    obtain ⟨hne, hopen⟩ := hbc
    have hex : ∃ a ∈ U, a ∈ (⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond).1 :=
      ⟨c, hcU, by simp⟩
    have : closeAt U ω ⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ = false := by
      classical
      simp only [closeAt]
      split_ifs
      · rfl
      · exact absurd hex ‹_›
    rw [this] at hopen
    exact absurd hopen (by simp)

private theorem open_closeAt {U : Finset Site} {ω : Bond → Bool} {x y : Site} (hx : x ∉ U)
    (hy : y ∉ U) (hxy : x ≠ y)
    (h : ω ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true) :
    closeAt U ω ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true := by
  classical
  simp only [closeAt]
  split_ifs with hc
  · obtain ⟨a, haU, ha⟩ := hc
    rcases Sym2.mem_iff.1 ha with rfl | rfl
    · exact absurd haU hx
    · exact absurd haU hy
  · exact h

private theorem le_or {p1 p2 : Bond → Bool} : p1 ≤ fun e => p1 e || p2 e := by
  intro e
  simp only [Bool.le_iff_imp, Bool.or_eq_true]
  exact fun h => Or.inl h

private theorem same_cluster {U : Finset Site} {p1 p2 : Bond → Bool} {S : Set Site}
    (hS : S ∈ clustersOff U p1) {u v : Site} (hu : u ∈ S) (hv : v ∈ S) :
    u ∉ U ∧ v ∈ cluster (closeAt U (fun e => p1 e || p2 e)) u := by
  obtain ⟨x, hxU, rfl⟩ := hS
  have hcl : cluster (closeAt U p1) u = cluster (closeAt U p1) x := cluster_eq_of_mem hu
  refine ⟨avoid_of_mem hxU hu, ?_⟩
  have hv' : v ∈ cluster (closeAt U p1) u := by rw [hcl]; exact hv
  exact cluster_mono (monotone_closeAt U (le_or (p2 := p2))) u hv'

private theorem chain_reach (U : Finset Site) (p1 p2 : Bond → Bool) (live : Shape → Prop)
    (hlive : ∀ B, live B → (B.1 : Set Site) ∈ clustersOff U p1) (B E : Shape)
    (h : Relation.ReflTransGen (fun B E : Shape => live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1,
      ∃ hxy : x ≠ y, p2 ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true) B E)
    (hB : live B) (u : Site) (hu : u ∈ B.1) (v : Site) (hv : v ∈ E.1) :
    u ∉ U ∧ v ∈ cluster (closeAt U (fun e => p1 e || p2 e)) u := by
  induction h generalizing v with
  | refl => exact same_cluster (hlive B hB) (by exact_mod_cast hu) (by exact_mod_cast hv)
  | @tail M E' _ hME ih =>
    obtain ⟨_, hlE, x, hx, y, hy, hxy, hbond⟩ := hME
    obtain ⟨huU, hxreach⟩ := ih x hx
    have hxU : x ∉ U := avoid_of_mem huU hxreach
    have hyU : y ∉ U := (same_cluster (p2 := p2) (hlive E' hlE) (u := y) (v := y)
      (by exact_mod_cast hy) (by exact_mod_cast hy)).1
    have hopen : closeAt U (fun e => p1 e || p2 e) ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩
        = true :=
      open_closeAt hxU hyU hxy (by simp [hbond])
    have hyreach : y ∈ cluster (closeAt U (fun e => p1 e || p2 e)) u := hxreach.tail ⟨hxy, hopen⟩
    refine ⟨huU, ?_⟩
    have := (same_cluster (p2 := p2) (hlive E' hlE) (u := y) (v := v)
      (by exact_mod_cast hy) (by exact_mod_cast hv)).2
    exact hyreach.trans this

/-! ### Domination of the good event by the connection event -/

private theorem good_le (L : ℕ) (βs β : ℝ≥0) (hst : βs < β) (U : Finset Site)
    (live : (Bond → Bool) × (Bond → Bool) → Shape → Prop)
    (hlive : ∀ p B, live p B → (B.1 : Set Site) ∈ clustersOff U p.1)
    (X : (Bond → Bool) × (Bond → Bool) → Shape → Prop) (u v : Site) :
    ((percolationMeasure L βs).prod (percolationMeasure L (β - βs)))
      {p | ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live p B ∧ live p E ∧ X p E ∧
        Relation.ReflTransGen (fun B E : Shape => live p B ∧ live p E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1,
          ∃ hxy : x ≠ y, p.2 ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true) B E}
      ≤ twoPointOff L β U u v := by
  have hsub : {p : (Bond → Bool) × (Bond → Bool) | ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧
      live p B ∧ live p E ∧ X p E ∧
        Relation.ReflTransGen (fun B E : Shape => live p B ∧ live p E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1,
          ∃ hxy : x ≠ y, p.2 ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true) B E} ⊆
      (fun q : (Bond → Bool) × (Bond → Bool) => fun e => q.1 e || q.2 e) ⁻¹'
        {ω | v ∈ clusterOff U ω u} := by
    rintro p ⟨B, E, hu, hv, hB, hE, -, hch⟩
    obtain ⟨huU, hreach⟩ := chain_reach U p.1 p.2 (live p) (hlive p) B E hch hB u hu v hv
    exact ⟨huU, hreach⟩
  refine (measure_mono hsub).trans ?_
  have hmeas : AEMeasurable (fun q : (Bond → Bool) × (Bond → Bool) => fun e => q.1 e || q.2 e)
      ((percolationMeasure L βs).prod (percolationMeasure L (β - βs))) :=
    (measurable_pi_iff.mpr fun e => by fun_prop).aemeasurable
  refine (Measure.le_map_apply hmeas _).trans ?_
  rw [Auxiliary59.superposition_law L βs β hst.le]
  exact le_rfl

private theorem tsum2_le (a c : Site → ℝ) (ha : ∀ x, 0 ≤ a x) (hc : ∀ x, 0 ≤ c x)
    (sa : Summable a) (sc : Summable c) (g₁ g₂ : Site → Site → ℝ) (h₁ : ∀ u v, 0 ≤ g₁ u v)
    (h : ∀ u v, g₁ u v ≤ g₂ u v) (h₂ : ∀ u v, g₂ u v ≤ 1) :
    ∑' u, ∑' v, a u * g₁ u v * c v ≤ ∑' u, ∑' v, a u * g₂ u v * c v := by
  have hin : ∀ g : Site → Site → ℝ, (∀ u v, 0 ≤ g u v) → (∀ u v, g u v ≤ 1) →
      ∀ u, Summable (fun v => a u * g u v * c v) := fun g g0 g1 u =>
    Summable.of_nonneg_of_le (fun v => mul_nonneg (mul_nonneg (ha u) (g0 u v)) (hc v))
      (fun v => by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g1 u v) (ha u)) (hc v)
        simpa [mul_one] using this) (sc.mul_left (a u))
  have hout : ∀ g : Site → Site → ℝ, (∀ u v, 0 ≤ g u v) → (∀ u v, g u v ≤ 1) →
      Summable (fun u => ∑' v, a u * g u v * c v) := fun g g0 g1 =>
    Summable.of_nonneg_of_le (fun u => tsum_nonneg fun v =>
      mul_nonneg (mul_nonneg (ha u) (g0 u v)) (hc v))
      (fun u => by
        calc ∑' v, a u * g u v * c v ≤ ∑' v, a u * c v := by
              refine (hin g g0 g1 u).tsum_le_tsum (fun v => ?_) (sc.mul_left (a u))
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g1 u v) (ha u))
                (hc v)
              simpa [mul_one] using this
          _ = a u * ∑' v, c v := tsum_mul_left)
      (sa.mul_right (∑' v, c v))
  have g₂0 : ∀ u v, 0 ≤ g₂ u v := fun u v => (h₁ u v).trans (h u v)
  refine (hout g₁ h₁ (fun u v => (h u v).trans (h₂ u v))).tsum_le_tsum (fun u => ?_)
    (hout g₂ g₂0 h₂)
  exact (hin g₁ h₁ (fun u v => (h u v).trans (h₂ u v)) u).tsum_le_tsum
    (fun v => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h u v) (ha u)) (hc v))
    (hin g₂ g₂0 h₂ u)

/-! ### Fourier sums with nonnegative coefficients -/

private theorem fourier_zero (z : Site) : mFourier z 0 = 1 := by
  simp [mFourier]

private theorem fourier_summable (c : Site → ℝ) (hc : ∀ z, 0 ≤ c z) (hs : Summable c)
    (k : UnitAddTorus (Fin 6)) : Summable (fun z => mFourier z k * (c z : ℂ)) := by
  refine Summable.of_norm (hs.congr fun z => ?_)
  rw [norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hc z)]

private theorem fourier_core (c : Site → ℝ) (hc : ∀ z, 0 ≤ c z) (hs : Summable c)
    (k : UnitAddTorus (Fin 6)) {D : ℝ} (hD : 0 < D) :
    ‖(∑' z, mFourier z k * (c z : ℂ)) / (D : ℂ)‖ ≤
      ((∑' z, mFourier z 0 * (c z : ℂ)) / (D : ℂ)).re := by
  simp_rw [fourier_zero, one_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_div,
    Complex.ofReal_re]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
  apply div_le_div_of_nonneg_right _ hD.le
  have hnorm (z : Site) : ‖mFourier z k * (c z : ℂ)‖ = c z := by
    rw [norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hc z)]
  exact (norm_tsum_le_tsum_norm (hs.congr fun z => (hnorm z).symm)).trans_eq
    (tsum_congr hnorm)

private theorem plus_minus_bounds {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (pc : Shape → Shape → ℝ)
    (h0 : ∀ A C, 0 ≤ pc A C) (hle : ∀ A C, pc A C ≤ Auxiliary77.contact L β A C)
    (k : UnitAddTorus (Fin 6)) (A C : Shape) :
    let D : ℝ := chiReal L β * A.1.card * C.1.card
    let plus (k : UnitAddTorus (Fin 6)) :=
      (∑' z : Site, mFourier z k * (pc A (shift C z) : ℂ)) / (D : ℂ)
    let mixed (k : UnitAddTorus (Fin 6)) :=
      (∑' z : Site, mFourier z k * (Auxiliary77.contact L β A (shift C z) : ℂ)) / (D : ℂ)
    ‖plus k‖ ≤ (plus 0).re ∧ ‖mixed k - plus k‖ ≤ (mixed 0 - plus 0).re := by
  intro D plus mixed
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hA : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  have hC : 0 < (C.1.card : ℝ) := Nat.cast_pos.mpr C.2.card_pos
  have hD : 0 < D := mul_pos (mul_pos hχ hA) hC
  have hm : Summable (fun z => Auxiliary77.contact L β A (shift C z)) :=
    (Auxiliary77.majorant_summable hβ A C).of_nonneg_of_le
      (fun z => Auxiliary77.contact_nonneg L β A (shift C z)) (Auxiliary77.contact_shift_le L β A C)
  have hp0 : ∀ z, 0 ≤ pc A (shift C z) := fun z => h0 _ _
  have hp : Summable (fun z => pc A (shift C z)) :=
    hm.of_nonneg_of_le hp0 (fun z => hle _ _)
  have hd0 : ∀ z, 0 ≤ Auxiliary77.contact L β A (shift C z) - pc A (shift C z) :=
    fun z => sub_nonneg.2 (hle _ _)
  have hd : Summable (fun z => Auxiliary77.contact L β A (shift C z) - pc A (shift C z)) := hm.sub hp
  have hsub (θ : UnitAddTorus (Fin 6)) : mixed θ - plus θ =
      (∑' z, mFourier z θ * ((Auxiliary77.contact L β A (shift C z) - pc A (shift C z) : ℝ) : ℂ)) /
        (D : ℂ) := by
    simp only [mixed, plus]
    rw [← sub_div, ← (fourier_summable _ (fun z => Auxiliary77.contact_nonneg L β A (shift C z)) hm
      θ).tsum_sub (fourier_summable _ hp0 hp θ)]
    congr 1
    refine tsum_congr fun z => ?_
    push_cast
    ring
  refine ⟨fourier_core _ hp0 hp k hD, ?_⟩
  rw [hsub k, hsub 0]
  exact fourier_core _ hd0 hd k hD

end Auxiliary384

set_option linter.unusedVariables false in
theorem mixed_attachment_kernel_decomposition_of_inputs
    (h_admissible_kernel_schur_bounds : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let ϑ := Real.exp (-h)
    let Gs := flowG L βs
    let G := flowG L β
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    let r := ((β : ℝ) - βs) * Gs * chiReal L βs
    let Gbar := (1 - ϑ) / (((β : ℝ) - βs) * chiReal L βs)
    let nrm (b : ℝ≥0) (f : Shape →₀ ℂ) := Real.sqrt (f.sum fun A z => w b A * ‖z‖ ^ 2)
    let op (s t : ℝ≥0) (J : Shape → Shape → ℂ) : ℝ≥0∞ := ⨆ f : Shape →₀ ℂ, ⨆ g : Shape →₀ ℂ,
      ‖f.sum (fun A z => g.sum fun B y => (w s A * w t B : ℝ) • (conj z * J A B * y))‖ₑ /
        ENNReal.ofReal (nrm s f * nrm t g)
    (∀ A, 0 < w βs A → (∑' C, ENNReal.ofReal (w β C * (plus 0 A C).re)) ≤
      ENNReal.ofReal (2 * Gs * Gbar * ϑ * D A / (1 - r * q))) ∧
    (∀ C, 0 < w β C → (∑' A, ENNReal.ofReal (w βs A * (plus 0 A C).re)) ≤
      ENNReal.ofReal (ϑ * Gs * q * (Gs * D C) / (1 - r * q))) ∧
    ∀ k, (∀ A B, ‖plus k A B‖ ≤ 2 * G) ∧
      op βs β (plus k) ≤ ENNReal.ofReal (C * G ^ 2) ∧
      ∀ A, 0 < w βs A → (∑' B, ENNReal.ofReal (w β B) * ‖plus k A B‖ₑ ^ 2) ≤
        ENNReal.ofReal ((C * G ^ (3 / 2 : ℝ)) ^ 2))
    (h_exceptional_mixed_kernel_hilbert_schmidt : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let ϑ := Real.exp (-h)
    let G := flowG L β
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (test : Bool) (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ (test = false ∨ U E ≤ 2) ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good true A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
      ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
    let bad (A C : Shape) := 2 < D A ∨ 2 < D C ∨ 2 < attachRate L β 1 C.1
    let lost (failedPrefix : Bool) (A C : Shape) (u v : Site) :=
      let adm := law {p | good false A C u v p}
      if failedPrefix then twoPointOff L β (A.1 ∪ C.1) u v - adm else adm - law {p | good true A C u v p}
    let cost (failedPrefix : Bool) := ∑' A : Shape, ∑' C : Shape, ENNReal.ofReal (w βs A * w β C) *
      (∑' z : Site, ∑' u : Site, ∑' v : Site, ENNReal.ofReal (attachWeight L A.1 u) *
        lost failedPrefix A (shift C z) u v * ENNReal.ofReal (attachWeight L (shift C z).1 v)) /
      ENNReal.ofReal (chiReal L β * A.1.card * C.1.card)
    cost true ≤ ENNReal.ofReal (C * (G * d / ϑ ^ 3 + h * Real.sqrt G * d / ϑ ^ 2)) ∧
    cost false ≤ ENNReal.ofReal (C * (1 + h) ^ 2 / ϑ * G * d) ∧
    (∑' A, ENNReal.ofReal (w βs A * (U A - 1) ^ 2)) ≤ ENNReal.ofReal (C * (1 + h) ^ 2 * d / G) ∧
    (∑' A, ENNReal.ofReal (w βs A) * (if 2 < D A then 1 else 0)) ≤ ENNReal.ofReal (C * d) ∧
    (∑' A, ENNReal.ofReal (w β A) * (if 2 < attachRate L β 1 A.1 then 1 else 0)) ≤ ENNReal.ofReal (C * d) ∧
    ∀ k, hsSq βs β (fun A B => if bad A B then mixed β k A B else 0) ≤
      ENNReal.ofReal (C * (1 + h) ^ 2 * G * d) ∧
      hsSq βs β (fun A B => mixed β k A B - plus k A B) ≤ ENNReal.ofReal (C * Real.exp (4*h) * G * d))
    (h_mixed_contact_mass_increment : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
    let ϑ := Real.exp (-h)
    let G := flowG L β
    S βs β < ⊤ ∧ S β β < ⊤ ∧ boundaryMass L β < ⊤ ∧
    max ((S βs β).toReal - (S β β).toReal) 0 / G ^ 3 ≤
      C * ((boundaryMass L β).toReal / G + (1 + h) * Real.sqrt d / (G * ϑ) +
        d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let ϑ := Real.exp (-h)
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    let minus k (A B : Shape) := mixed β k A B - plus k A B
    let nrm (b : ℝ≥0) (f : Shape →₀ ℂ) := Real.sqrt (f.sum fun A z => w b A * ‖z‖ ^ 2)
    let op (s t : ℝ≥0) (J : Shape → Shape → ℂ) : ℝ≥0∞ := ⨆ f : Shape →₀ ℂ, ⨆ g : Shape →₀ ℂ,
      ‖f.sum (fun A z => g.sum fun B y => (w s A * w t B : ℝ) • (conj z * J A B * y))‖ₑ /
        ENNReal.ofReal (nrm s f * nrm t g)
    let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
      ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
    let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
    (∀ k, (∀ A B, mixed β k A B = plus k A B + minus k A B ∧
             ‖plus k A B‖ ≤ (plus 0 A B).re ∧ ‖minus k A B‖ ≤ (minus 0 A B).re) ∧
       op βs β (plus k) ≤ ENNReal.ofReal (C * flowG L β ^ 2) ∧
       (∀ A, 0 < w βs A → (∑' B, ENNReal.ofReal (w β B) * ‖plus k A B‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * flowG L β ^ (3 / 2 : ℝ)) ^ 2)) ∧
       hsSq βs β (minus k) ≤ ENNReal.ofReal (C * Real.exp (4 * h) * flowG L β * d)) ∧
    let G := flowG L β
    S βs β < ⊤ ∧ S β β < ⊤ ∧ boundaryMass L β < ⊤ ∧
    max ((S βs β).toReal - (S β β).toReal) 0 / G ^ 3 ≤
      C * ((boundaryMass L β).toReal / G + (1 + h) * Real.sqrt d / (G * ϑ) +
        d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2)) := by
  obtain ⟨C₁, hC₁, L₁, h1⟩ := h_admissible_kernel_schur_bounds δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨C₂, hC₂, L₂, h2⟩ := h_exceptional_mixed_kernel_hilbert_schmidt δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨C₃, hC₃, L₃, h3⟩ := h_mixed_contact_mass_increment δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max C₁ (max C₂ C₃), lt_max_of_lt_left hC₁, max L₁ (max L₂ (max L₃ 1)), ?_⟩
  intro L hL T hist βs β hst hβ hS0 hT h d hhd
  have hL1 : L ≥ L₁ := le_trans (le_max_left _ _) hL
  have hL2 : L ≥ L₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL3 : L ≥ L₃ := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) hL
  have hL0 : 1 ≤ L := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) hL
  have H1 := h1 L hL1 T hist βs β hst hβ hS0 hT hhd
  have H2 := h2 L hL2 T hist βs β hst hβ hS0 hT hhd
  have H3 := h3 L hL3 T hist βs β hst hβ hS0 hT hhd
  intro Site Shape shift term mixed anchor hanchor
  have H1' := H1 anchor hanchor
  have H2' := H2 anchor hanchor
  have H3' := H3 anchor hanchor
  dsimp only at H1' H2' H3'
  simp only [Bool.true_eq_false, false_or] at H2'
  intro w ϑ D U q law good plusContact plus minus nrm op hsSq S
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL0 hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hpc0 : ∀ A C, 0 ≤ plusContact A C := by
    intro A C
    simp only [plusContact]
    split_ifs
    · exact tsum_nonneg fun u => tsum_nonneg fun v => mul_nonneg (mul_nonneg
        (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg) (Auxiliary257.attachWeight_nonneg ..)
    · exact le_rfl
  have hpcle : ∀ A C, plusContact A C ≤ Auxiliary77.contact L β A C := by
    intro A C
    simp only [plusContact]
    split_ifs
    · refine Auxiliary384.tsum2_le _ _ (Auxiliary257.attachWeight_nonneg L A.1) (Auxiliary257.attachWeight_nonneg L C.1)
        (Auxiliary257.summable_attachWeight L A.1) (Auxiliary257.summable_attachWeight L C.1) _ _
        (fun u v => ENNReal.toReal_nonneg) (fun u v => ?_) (fun u v => ?_)
      · refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
        exact Auxiliary384.good_le L βs β hst (A.1 ∪ C.1)
          (fun p B => (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q)
          (fun p B h => h.1) (fun p E => U E ≤ 2) u v
      · have : twoPointOff L β (A.1 ∪ C.1) u v ≤ 1 := prob_le_one
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
    · exact Auxiliary77.contact_nonneg L β A C
  have key := fun k A B => Auxiliary384.plus_minus_bounds hβ plusContact hpc0 hpcle k A B
  have hmix : ∀ k A B, mixed β k A B =
      (∑' z : Site, mFourier z k * (Auxiliary77.contact L β A (shift B z) : ℂ)) /
        ((chiReal L β * A.1.card * B.1.card : ℝ) : ℂ) := by
    intro k A B
    simp only [mixed, term]
    simp_rw [Auxiliary384.contact_eq]
  obtain ⟨-, -, H1k⟩ := H1'
  refine ⟨fun k => ⟨fun A B => ⟨?_, (key k A B).1, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · simp only [minus]; ring
  · have := (key k A B).2
    simp only [minus]
    rw [hmix k A B, hmix 0 A B]
    exact this
  · exact (H1k k).2.1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · intro A hA
    refine ((H1k k).2.2 A hA).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₁.le (le_max_left _ _) 2) (sq_nonneg _)
  · have hd : 0 ≤ flowLambda L β := Auxiliary274.flowLambda_nonneg L β hχ
    have hnn : 0 ≤ Real.exp (4 * h) * flowG L β * flowLambda L β :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le hG.le) hd
    refine ((H2'.2.2.2.2.2 k).2).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₂ * Real.exp (4 * h) * flowG L β * flowLambda L β
        = C₂ * (Real.exp (4 * h) * flowG L β * flowLambda L β) := by ring
      _ ≤ max C₁ (max C₂ C₃) * (Real.exp (4 * h) * flowG L β * flowLambda L β) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hnn
      _ = _ := by ring
  · intro G
    obtain ⟨hS1, hS2, hS3, hS4⟩ := H3'
    refine ⟨hS1, hS2, hS3, ?_⟩
    have h0 : 0 ≤ max ((S βs β).toReal - (S β β).toReal) 0 / flowG L β ^ 3 :=
      div_nonneg (le_max_right _ _) (pow_nonneg hG.le 3)
    have hX := (mul_nonneg_iff_of_pos_left hC₃).1 (h0.trans hS4)
    exact hS4.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _)) hX)

end Z6

end
