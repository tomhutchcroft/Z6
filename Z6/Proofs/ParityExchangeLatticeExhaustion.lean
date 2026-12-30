module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.BoxTruncation
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-! # Exhaustion for parity exchange -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private abbrev ParitySite := Fin 6 → ℤ
private abbrev ParityConfig := Bond → Bool

private def parityBox (n : ℕ) : Set ParitySite :=
  {x | ∀ i, |x i| ≤ (n : ℤ)}

private noncomputable def parityRestrict (D : Set ParitySite) (ω : ParityConfig) : ParityConfig :=
  fun e => if ∀ x ∈ e.1, x ∈ D then ω e else false

private def parityFiniteRange (L : ℕ) (ω : ParityConfig) : Prop :=
  ∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)

private noncomputable def parityAtom (D : Set ParitySite) (ω : ParityConfig) (x : ParitySite)
    (A : Finset ParitySite) (B : Finset Bond) : Prop :=
  x ∈ D ∧ cluster (parityRestrict D ω) x = (A : Set ParitySite) ∧
    ∀ e, e ∈ B ↔ (∀ y ∈ e.1, y ∈ A) ∧ parityRestrict D ω e = true

private theorem parityBox_finite (n : ℕ) : (parityBox n).Finite := by
  refine (Finset.finite_toSet
    (Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ))).subset ?_
  intro x hx
  exact Finset.mem_Icc.mpr ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩

private theorem eventually_parityBox_subset (V : ℕ → Finset ParitySite) (hV : Monotone V)
    (hex : ∀ y, ∃ n, y ∈ V n) (N : ℕ) :
    ∀ᶠ n in atTop, parityBox N ⊆ (V n : Set ParitySite) := by
  refine (parityBox_finite N).eventually_all.mpr ?_
  intro y _
  obtain ⟨j, hj⟩ := hex y
  filter_upwards [eventually_ge_atTop j] with n hn
  exact hV hn hj

private theorem eventually_parity_natCast_ge (a : ℤ) :
    ∀ᶠ n : ℕ in atTop, a ≤ (n : ℤ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge a
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.trans (by exact_mod_cast hm)

private theorem parity_ae_finiteRange (L : ℕ) (β : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L β, parityFiniteRange L ω := by
  unfold parityFiniteRange
  refine ae_all_iff.mpr fun e => ?_
  by_cases he : ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)
  · exact Eventually.of_forall fun _ _ => he
  · have hz : bondRate L e = 0 := by
      rw [bondRate_eq]
      obtain ⟨e, he'⟩ := e
      induction e using Sym2.ind with
      | _ a b =>
        change interaction L (b - a) = 0
        have hout : ¬ (∀ i, |(b - a) i| ≤ (L : ℤ)) := by
          intro h
          apply he
          intro u hu v hv i
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl
          · simp
          · rw [abs_sub_comm]
            exact h i
          · exact h i
          · simp
        unfold interaction
        split_ifs with hin
        · exact (hout hin.2).elim
        · rfl
    have hnull : percolationMeasure L β {ω | ω e = true} = 0 := by
      rw [Auxiliary218.percolation_eval_true, hz]
      simp
    exact (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun _ h ho => (h ho).elim

private theorem parityFiniteRange_restrict {L : ℕ} {ω : ParityConfig} (hω : parityFiniteRange L ω)
    (D : Set ParitySite) : parityFiniteRange L (parityRestrict D ω) := by
  intro e he
  by_cases h : ∀ x ∈ e.1, x ∈ D
  · exact hω e (by simpa only [parityRestrict, ite_eq_left h] using he)
  · simp [parityRestrict, h] at he

private theorem parityRestrict_eq_at (ω : ParityConfig) (e : Bond) {D E : Set ParitySite}
    (h : ∀ y ∈ e.1, y ∈ D ↔ y ∈ E) : parityRestrict D ω e = parityRestrict E ω e := by
  have h' : (∀ y ∈ e.1, y ∈ D) ↔ ∀ y ∈ e.1, y ∈ E :=
    ⟨fun hD y hy => (h y hy).mp (hD y hy), fun hE y hy => (h y hy).mpr (hE y hy)⟩
  simp only [parityRestrict, h']

private theorem parity_cluster_atom_iff_box {R : ℕ} {x : ParitySite} {ω τ : ParityConfig}
    {A : Finset ParitySite} (hA : ∀ y ∈ A, ∀ i, |y i - x i| ≤ (R : ℤ))
    (hexit : (∃ y ∈ cluster τ x, ∃ i, (R : ℤ) < |y i - x i|) ↔
      (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))
    (hinside : (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
      cluster τ x = cluster ω x) :
    cluster τ x = (A : Set ParitySite) ↔ cluster ω x = (A : Set ParitySite) := by
  constructor
  · intro hτ
    have hbounded : ∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ) := by
      intro y hy i
      apply le_of_not_gt
      intro hi
      obtain ⟨z, hz, j, hj⟩ := hexit.mpr ⟨y, hy, i, hi⟩
      rw [hτ] at hz
      exact (not_lt_of_ge (hA z hz j)) hj
    exact (hinside hbounded).symm.trans hτ
  · intro hω
    refine (hinside ?_).trans hω
    rw [hω]
    exact hA

private theorem parity_box_to_lattice_on_atoms (L : ℕ) (β : ℝ≥0)
    (hExit : ∀ (N R : ℕ) (x : ParitySite) (ω : ParityConfig),
      (∀ i, |x i| + R + L ≤ (N : ℤ)) → parityFiniteRange L ω →
        ((∃ y ∈ cluster (parityRestrict (parityBox N) ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|)))
    (hInside : ∀ (N R : ℕ) (x : ParitySite) (ω : ParityConfig),
      (∀ i, |x i| + R + L ≤ (N : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (parityRestrict (parityBox N) ω) x = cluster ω x)
    (V : ℕ → Finset ParitySite) (hV : Monotone V) (hex : ∀ y, ∃ n, y ∈ V n)
    (x : ParitySite) (A : Finset ParitySite) (B : Finset Bond) :
    ∀ᶠ n in atTop, ∀ᵐ ω ∂percolationMeasure L β, ∀ U : Set ParitySite,
      parityAtom ((V n : Set ParitySite) \ U) ω x A B ↔ parityAtom (Set.univ \ U) ω x A B := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ y ∈ A, ∀ i, |y i - x i| ≤ (R : ℤ) :=
    ((eventually_all_finset A).mpr fun y _ =>
      eventually_all.mpr fun i => eventually_parity_natCast_ge |y i - x i|).exists
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, |x i| + R + L ≤ (N : ℤ) :=
    (eventually_all.mpr fun i => eventually_parity_natCast_ge (|x i| + R + L)).exists
  have hxBox : x ∈ parityBox N := by
    intro i
    have hi := hN i
    omega
  have hABox (y : ParitySite) (hy : y ∈ A) : y ∈ parityBox N := by
    intro i
    have hyi := hR y hy i
    have hxi := hN i
    calc
      |y i| = |(y i - x i) + x i| := by rw [sub_add_cancel]
      _ ≤ |y i - x i| + |x i| := abs_add_le _ _
      _ ≤ (N : ℤ) := by omega
  filter_upwards [eventually_parityBox_subset V hV hex N] with n hn
  filter_upwards [parity_ae_finiteRange L β] with ω hω
  intro U
  let D : Set ParitySite := (V n : Set ParitySite) \ U
  let E : Set ParitySite := Set.univ \ U
  have hdomain (y : ParitySite) (hy : y ∈ parityBox N) : y ∈ D ↔ y ∈ E :=
    ⟨fun h => ⟨Set.mem_univ _, h.2⟩, fun h => ⟨hn hy, h.2⟩⟩
  have hsame : parityRestrict (parityBox N) (parityRestrict D ω) =
      parityRestrict (parityBox N) (parityRestrict E ω) := by
    funext e
    by_cases he : ∀ y ∈ e.1, y ∈ parityBox N
    · simp only [parityRestrict, ite_eq_left he]
      exact parityRestrict_eq_at ω e fun y hy => hdomain y (he y hy)
    · simp only [parityRestrict, ite_eq_right he]
  have hcluster (S : Set ParitySite) :
      cluster (parityRestrict (parityBox N) (parityRestrict S ω)) x = (A : Set ParitySite) ↔
        cluster (parityRestrict S ω) x = (A : Set ParitySite) :=
    parity_cluster_atom_iff_box hR
      (hExit N R x _ hN (parityFiniteRange_restrict hω S)) (hInside N R x _ hN)
  have hclusterDE : cluster (parityRestrict D ω) x = (A : Set ParitySite) ↔
      cluster (parityRestrict E ω) x = (A : Set ParitySite) := by
    rw [← hcluster D, ← hcluster E, hsame]
  have hbonds (e : Bond) :
      ((∀ y ∈ e.1, y ∈ A) ∧ parityRestrict D ω e = true) ↔
        ((∀ y ∈ e.1, y ∈ A) ∧ parityRestrict E ω e = true) := by
    by_cases he : ∀ y ∈ e.1, y ∈ A
    · rw [parityRestrict_eq_at ω e fun y hy => hdomain y (hABox y (he y hy))]
    · simp [he]
  change parityAtom D ω x A B ↔ parityAtom E ω x A B
  simp only [parityAtom, hdomain x hxBox, hclusterDE, hbonds]

set_option linter.unusedVariables false in
/-- Exhaust the *labelled measure* on finite cluster atoms. For a fixed finite collection the
finite-volume weights stabilize. Positive or absolutely summable test weights are then recovered
by finite partial sums. -/
theorem parity_exchange_lattice_exhaustion_of_inputs
    (h_finite_volume_parity_exchange :
      ∀ (L : ℕ) (β : ℝ≥0) (V : Finset (Fin 6 → ℤ))
        (g : ContactGraph) (r : Fin g.n → Fin 6 → ℤ),
        let Tuple := Fin g.n → Finset (Fin 6 → ℤ) × Finset Bond
        let μ := percolationMeasure L β
        let event := fun (D : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (q : Tuple) (i : Fin g.n) =>
          let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
          r i ∈ D ∧ cluster σ (r i) = ((q i).1 : Set (Fin 6 → ℤ)) ∧
            ∀ e, e ∈ (q i).2 ↔ (∀ x ∈ e.1, x ∈ (q i).1) ∧ σ e = true
        let joint := fun D (q : Tuple) p => μ {ω |
          Set.InjOn (fun i => (q i).1) (g.parityClass p : Set (Fin g.n)) ∧
            ∀ i ∈ g.parityClass p, event D ω q i}
        let I := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
          (∏ i ∈ g.parityClass false, μ {ω | event D ω q i}) *
            joint (D \ g.evenUnion (fun i => (q i).1)) q true
        let J := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
          joint D q true * ∏ i ∈ g.parityClass false,
            μ {ω | event (D \ g.oddUnion (fun j => (q j).1)) ω q i}
        let tilt := fun q : Tuple => ENNReal.ofReal
          (Real.exp (-(β : ℝ) * sharedBoundary L g (fun i => (q i).1)))
        ∀ q, I V q = J V q * tilt q ∧
          ((∃ i j, g.odd i ≠ g.odd j ∧ ¬ Disjoint (q i).1 (q j).1) → I V q = 0 ∧ J V q = 0))
    (h_box_truncation :
      ∀ (L : ℕ),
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
      ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : ContactGraph) (r : Fin g.n → Fin 6 → ℤ)
    (V : ℕ → Finset (Fin 6 → ℤ)) (hV : Monotone V) (hex : ∀ v, ∃ n, v ∈ V n) :
    let Tuple := Fin g.n → Finset (Fin 6 → ℤ) × Finset Bond
    let μ := percolationMeasure L β
    let event := fun (D : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (q : Tuple) (i : Fin g.n) =>
      let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
      r i ∈ D ∧ cluster σ (r i) = ((q i).1 : Set (Fin 6 → ℤ)) ∧
        ∀ e, e ∈ (q i).2 ↔ (∀ x ∈ e.1, x ∈ (q i).1) ∧ σ e = true
    let joint := fun D (q : Tuple) p => μ {ω |
      Set.InjOn (fun i => (q i).1) (g.parityClass p : Set (Fin g.n)) ∧
        ∀ i ∈ g.parityClass p, event D ω q i}
    let I := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
      (∏ i ∈ g.parityClass false, μ {ω | event D ω q i}) *
        joint (D \ g.evenUnion (fun i => (q i).1)) q true
    let J := fun (D : Set (Fin 6 → ℤ)) (q : Tuple) =>
      joint D q true * ∏ i ∈ g.parityClass false,
        μ {ω | event (D \ g.oddUnion (fun j => (q j).1)) ω q i}
    let tilt := fun q : Tuple => ENNReal.ofReal
      (Real.exp (-(β : ℝ) * sharedBoundary L g (fun i => (q i).1)))
    let mass := I Set.univ
    let tilted := fun q => J Set.univ q * tilt q
    (∀ s : Finset Tuple, ∀ᶠ n in atTop, ∀ q ∈ s,
      I (V n) q = mass q ∧ J (V n) q = J Set.univ q) ∧
    (∀ F : Tuple → ℝ≥0∞, (∑' q, F q * mass q) = ∑' q, F q * tilted q) ∧
    (∀ F : Tuple → ℂ, Summable (fun q => F q * ((mass q).toReal : ℂ)) →
      Summable (fun q => F q * ((tilted q).toReal : ℂ)) ∧
      (∑' q, F q * ((mass q).toReal : ℂ)) = ∑' q, F q * ((tilted q).toReal : ℂ)) := by
  intro Tuple μ event joint I J tilt mass tilted
  have hAtoms (q : Tuple) : ∀ᶠ n in atTop, ∀ i : Fin g.n, ∀ᵐ ω ∂μ, ∀ U : Set ParitySite,
      event ((V n : Set ParitySite) \ U) ω q i ↔ event (Set.univ \ U) ω q i := by
    refine eventually_all.mpr fun i => ?_
    refine parity_box_to_lattice_on_atoms L β ?_ ?_ V hV hex (r i) (q i).1 (q i).2
    · intro N R x ω hmargin hrange
      exact ((h_box_truncation L).1 N R x ω hmargin).1 hrange
    · intro N R x ω hmargin hinside
      exact ((box_truncation_of_inputs h_subcritical_uniform_integrability L).1
        N R x ω hmargin).2 hinside
  have hStab (q : Tuple) : ∀ᶠ n in atTop, I (V n) q = mass q ∧ J (V n) q = J Set.univ q := by
    filter_upwards [hAtoms q] with n hn
    have hSingle (U : Set ParitySite) (i : Fin g.n) :
        μ {ω | event ((V n : Set ParitySite) \ U) ω q i} =
          μ {ω | event (Set.univ \ U) ω q i} := by
      apply measure_congr
      filter_upwards [hn i] with ω hω
      exact hω U
    have hJoint (U : Set ParitySite) (p : Bool) :
        joint ((V n : Set ParitySite) \ U) q p = joint (Set.univ \ U) q p := by
      dsimp only [joint]
      apply measure_congr
      filter_upwards [ae_all_iff.mpr hn] with ω hω
      simp only [hω]
    have hSingleFull (i : Fin g.n) : μ {ω | event (V n) ω q i} = μ {ω | event Set.univ ω q i} := by
      simpa only [Set.sdiff_empty] using hSingle ∅ i
    have hJointFull (p : Bool) : joint (V n) q p = joint Set.univ q p := by
      simpa only [Set.sdiff_empty] using hJoint ∅ p
    simp only [I, J, mass, hJoint, hJointFull, hSingle, hSingleFull, and_self]
  have hPoint (q : Tuple) : mass q = tilted q := by
    obtain ⟨n, hI, hJ⟩ := (hStab q).exists
    calc
      mass q = I (V n) q := hI.symm
      _ = J (V n) q * tilt q := (h_finite_volume_parity_exchange L β (V n) g r q).1
      _ = tilted q := congrArg (· * tilt q) hJ
  refine ⟨fun s => (eventually_all_finset s).mpr fun q _ => hStab q, ?_, ?_⟩
  · intro F
    exact tsum_congr fun q => by rw [hPoint q]
  · intro F hF
    have hTerms : (fun q => F q * ((mass q).toReal : ℂ)) =
        (fun q => F q * ((tilted q).toReal : ℂ)) :=
      funext fun q => by rw [hPoint q]
    rw [← hTerms]
    exact ⟨hF, rfl⟩

end Z6
