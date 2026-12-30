module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Pivotal path switching

A finite product-measure calculation switches the contacts of a chain. Summing over the switched
chains counts the subsets of open pivotal bonds.
-/

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

open Auxiliary107 TreeWitnesses

open ProbabilityTheory

private theorem pattern_mass (p : Bond → unitInterval) (R : Finset Bond) (b : Bool) :
    bernoulliPi p {ω | ∀ e ∈ R, ω e = b} =
      ∏ e ∈ R, (unitInterval.toNNReal (if b then p e else unitInterval.symm (p e)) : ℝ≥0∞) := by
  have hset : {ω : Config | ∀ e ∈ R, ω e = b} = Set.pi (R : Set Bond) (fun _ => {b}) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, bernoulliPi, Measure.infinitePi_pi]
  · apply Finset.prod_congr rfl
    intro e _
    cases b <;> simp
  · intro _ _
    exact measurableSet_singleton _

private theorem pattern_factor (p : Bond → unitInterval) (R : Finset Bond) (b : Bool)
    {A : Set Config} (hA : MeasurableSet A) :
    bernoulliPi p ({ω | ∀ e ∈ R, ω e = b} ∩ setBonds R true ⁻¹' A) =
      bernoulliPi p {ω | ∀ e ∈ R, ω e = b} * bernoulliPi p (setBonds R true ⁻¹' A) := by
  let S : Set Bond := (R : Set Bond)ᶜ
  let T : Set Bond := R
  let f : Config → (S → Bool) := fun ω e => ω e
  let g : Config → (T → Bool) := fun ω e => ω e
  let extend : (S → Bool) → Config := fun ξ e => if he : e ∈ R then true else ξ ⟨e, he⟩
  have hextend : Measurable extend := by
    apply measurable_pi_iff.mpr
    intro e
    by_cases he : e ∈ R
    · simpa only [extend, he, dite_true] using (measurable_const : Measurable (fun _ : S → Bool => true))
    · simpa only [extend, he, dite_false] using (measurable_pi_apply (⟨e, he⟩ : S))
  have hind : IndepFun g f (bernoulliPi p) :=
    (iIndepFun_infinitePi (P := fun e => bernoulliMeasure true false (p e))
      (X := fun _ (v : Bool) => v) (by fun_prop)).indepFun_set T S disjoint_compl_right
        (by fun_prop)
  have hpattern : g ⁻¹' {fun _ => b} = {ω | ∀ e ∈ R, ω e = b} := by
    ext ω
    simp [g, T, funext_iff]
  have hpre : f ⁻¹' (extend ⁻¹' A) = setBonds R true ⁻¹' A := by
    ext ω
    have eq : extend (f ω) = setBonds R true ω := by
      funext e
      by_cases he : e ∈ R <;> simp [extend, f, setBonds, he]
    simp [eq]
  simpa only [hpattern, hpre] using hind.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton (fun _ : T => b)) (hA.preimage hextend)

private theorem rate_contact (L : ℕ) {a b : Site} (h : a ≠ b) :
    bondRate L (contact a b) = interaction L (b - a) := by
  rw [bondRate_eq, contact_val h]
  rfl

private theorem interaction_cases (L : ℕ) (z : Site) :
    interaction L z = 0 ∨ interaction L z = entryJ L := by
  unfold interaction
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem rate_cases (L : ℕ) (e : Bond) :
    bondRate L e = 0 ∨ bondRate L e = entryJ L := by
  rw [bondRate_eq]
  induction e.1 using Sym2.ind with
  | _ a b => exact interaction_cases L (b - a)

private theorem ae_open_rate (L : ℕ) (β : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ e : Bond, ω e = true → bondRate L e = entryJ L := by
  apply ae_all_iff.2
  intro e
  rcases rate_cases L e with he | he
  · have hp : percolationProfile L β e = 0 := by
      apply Subtype.ext
      simp [coe_percolationProfile, he]
    have hn : percolationMeasure L β {ω | ω e = true} = 0 := by
      rw [percolationMeasure_eq_bernoulliPi]
      have hset : {ω : Config | ω e = true} = {ω | ∀ i ∈ ({e} : Finset Bond), ω i = true} := by
        ext ω
        simp
      rw [hset, pattern_mass]
      simp [hp]
    exact (measure_eq_zero_iff_ae_notMem.1 hn).mono fun _ h ho => (h ho).elim
  · exact Filter.Eventually.of_forall fun _ _ => he

private theorem switch_factor_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
  sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos (NNReal.coe_pos.2 hβ) (entryJ_pos hL)))

private theorem homogeneous_patterns {L : ℕ} {β : ℝ≥0} (R : Finset Bond)
    (hR : ∀ e ∈ R, bondRate L e = entryJ L) (b : Bool) :
    percolationMeasure L β {ω | ∀ e ∈ R, ω e = b} =
      (ENNReal.ofReal (if b then 1 - Real.exp (-((β : ℝ) * entryJ L))
        else Real.exp (-((β : ℝ) * entryJ L)))) ^ R.card := by
  rw [percolationMeasure_eq_bernoulliPi, pattern_mass]
  apply Finset.prod_eq_pow_card
  intro e he
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  cases b <;> simp [unitInterval.coe_symm_eq, coe_percolationProfile, hR e he]

private theorem switch_chain {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : 0 < β)
    (U : Finset Site) (u v : Site) {j : ℕ} (x y : Fin j → Site)
    (hR : ∀ e ∈ contacts x y, bondRate L e = entryJ L) :
    ENNReal.ofReal (entryJ L ^ (contacts x y).card) * percolationMeasure L β (chainEvent U u v x y) =
      ENNReal.ofReal ((entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) ^ (contacts x y).card) *
        percolationMeasure L β (openChainEvent U u v x y) := by
  let R := contacts x y
  let A := openChainEvent U u v x y
  let μ := percolationMeasure L β
  have hclosed : chainEvent U u v x y = {ω | ∀ e ∈ R, ω e = false} ∩ setBonds R true ⁻¹' A :=
    Set.ext fun _ => closedChain_iff
  have hopen : A = {ω | ∀ e ∈ R, ω e = true} ∩ setBonds R true ⁻¹' A := by
    ext ω
    have hfix (ho : ∀ e ∈ R, ω e = true) : setBonds R true ω = ω := by
      funext e
      by_cases he : e ∈ R <;> simp [setBonds, he, ho]
    exact ⟨fun h => ⟨h.1, by rwa [Set.mem_preimage, hfix h.1]⟩,
      fun ⟨ho, h⟩ => by rwa [Set.mem_preimage, hfix ho] at h⟩
  have hμ (b : Bool) :
      μ ({ω | ∀ e ∈ R, ω e = b} ∩ setBonds R true ⁻¹' A) =
        μ {ω | ∀ e ∈ R, ω e = b} * μ (setBonds R true ⁻¹' A) := by
    simpa only [μ, percolationMeasure_eq_bernoulliPi] using
      pattern_factor (percolationProfile L β) R b (measurable_openChainEvent U u v x y)
  let t : ℝ := (β : ℝ) * entryJ L
  let a : ℝ := entryJ L / (Real.exp t - 1)
  have ha : 0 ≤ a := div_nonneg (entryJ_pos hL).le (switch_factor_pos hL hβ).le
  have hj : 0 ≤ entryJ L := (entryJ_pos hL).le
  have hweight : entryJ L * Real.exp (-t) = a * (1 - Real.exp (-t)) := by
    dsimp [a]
    rw [Real.exp_neg]
    have hden : Real.exp t - 1 ≠ 0 := (switch_factor_pos hL hβ).ne'
    field_simp [Real.exp_ne_zero t]
  change ENNReal.ofReal (entryJ L ^ R.card) * μ (chainEvent U u v x y) =
    ENNReal.ofReal (a ^ R.card) * μ A
  rw [hclosed, hμ false]
  conv_rhs => rw [hopen, hμ true]
  change ENNReal.ofReal (entryJ L ^ R.card) *
      (percolationMeasure L β {ω | ∀ e ∈ R, ω e = false} * μ (setBonds R true ⁻¹' A)) =
    ENNReal.ofReal (a ^ R.card) *
      (percolationMeasure L β {ω | ∀ e ∈ R, ω e = true} * μ (setBonds R true ⁻¹' A))
  rw [homogeneous_patterns R hR false, homogeneous_patterns R hR true]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [ENNReal.ofReal_pow hj, ENNReal.ofReal_pow ha, ← mul_assoc, ← mul_assoc,
    ← mul_pow, ← mul_pow, ← ENNReal.ofReal_mul hj, ← ENNReal.ofReal_mul ha, hweight]

private theorem chain_weight {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : 0 < β)
    (U : Finset Site) (u v : Site) {j : ℕ} (x y : Fin j → Site) :
    ENNReal.ofReal (∏ i, interaction L (y i - x i)) * percolationMeasure L β (chainEvent U u v x y) =
      ENNReal.ofReal ((entryJ L / (Real.exp (β * entryJ L) - 1)) ^ j) *
        percolationMeasure L β (openChainEvent U u v x y) := by
  by_cases hC : (chainEvent U u v x y).Nonempty
  · obtain ⟨ω, hω⟩ := hC
    obtain ⟨hcard, hne⟩ := chainEvent_contacts hω
    by_cases h : ∀ i, interaction L (y i - x i) = entryJ L
    · have hprod : (∏ i, interaction L (y i - x i)) = entryJ L ^ j := by
        rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hR (e) (he : e ∈ contacts x y) : bondRate L e = entryJ L := by
        obtain ⟨i, rfl⟩ := mem_contacts.1 he
        rw [rate_contact L (hne i), h i]
      rw [hprod]
      simpa only [hcard] using switch_chain hL hβ U u v x y hR
    · obtain ⟨i, hi⟩ := not_forall.1 h
      have hzero := (interaction_cases L (y i - x i)).resolve_right hi
      have hprod : (∏ i, interaction L (y i - x i)) = 0 :=
        Finset.prod_eq_zero (f := fun k => interaction L (y k - x k)) (Finset.mem_univ i) hzero
      have hnull : percolationMeasure L β (openChainEvent U u v x y) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [ae_open_rate L β] with ω hw hwO
        exact hi ((rate_contact L (hne i)).symm.trans
          (hw _ (hwO.1 _ (mem_contacts.2 ⟨i, rfl⟩))))
      simp [hprod, hnull]
  · have hC' : chainEvent U u v x y = ∅ := Set.not_nonempty_iff_eq_empty.1 hC
    have hO : openChainEvent U u v x y = ∅ := Set.not_nonempty_iff_eq_empty.1
      (fun ⟨_, h⟩ => hC ⟨_, h.2⟩)
    simp [hC', hO]

private theorem chain_sum {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : 0 < β)
    (U : Finset Site) (u v : Site) (j : ℕ)
    (hPaths : ∀ ω : Config, v ∈ clusterOff U ω u →
      ∀ p : (openGraph (closeAt U ω)).Walk u v, p.IsPath →
        ∀ e ∈ pivotalBonds (closeAt U ω) u v, e.1 ∈ p.edges) :
    (∑' (x : Fin j → Site) (y : Fin j → Site),
      ENNReal.ofReal (∏ i, interaction L (y i - x i)) *
        percolationMeasure L β (chainEvent U u v x y)) =
      ENNReal.ofReal ((entryJ L / (Real.exp (β * entryJ L) - 1)) ^ j) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
          ((pivotalDist (closeAt U ω) u v).choose j : ℝ≥0∞) ∂percolationMeasure L β := by
  classical
  simp_rw [chain_weight hL hβ, ENNReal.tsum_mul_left]
  congr 1
  rw [← tsum_prod]
  let μ := percolationMeasure L β
  let B (p : (Fin j → Site) × (Fin j → Site)) := openChainEvent U u v p.1 p.2
  have hB (p) : MeasurableSet (B p) := measurable_openChainEvent U u v p.1 p.2
  change (∑' p, μ (B p)) = _
  simp_rw [← lintegral_indicator_one (hB _)]
  rw [← lintegral_tsum (fun p => (measurable_one.indicator (hB p)).aemeasurable)]
  rw [← lintegral_indicator (measurable_connectionOff U u v)]
  apply lintegral_congr
  intro ω
  simpa only [B, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq] using
    chain_count U u v j ω (hPaths ω)

private theorem pivotal_lintegral_sum (L : ℕ) (β : ℝ≥0) :
    (∑' v : Site, ∫⁻ ω in {ω | v ∈ cluster ω 0}, (pivotalDist ω 0 v : ℝ≥0∞)
      ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' v : cluster ω 0, (pivotalDist ω 0 v : ℝ≥0∞) ∂percolationMeasure L β := by
  classical
  let f (v : Site) (ω : Config) :=
    {η | v ∈ cluster η 0}.indicator (fun η => (pivotalDist η 0 v : ℝ≥0∞)) ω
  have hf (v : Site) : Measurable (f v) :=
    ((Measurable.of_discrete : Measurable fun n : ℕ => (n : ℝ≥0∞)).comp
      (pivotalDist_measurable 0 v)).indicator (measurableSet_mem_cluster v)
  calc
    _ = ∑' v : Site, ∫⁻ ω, f v ω ∂percolationMeasure L β :=
      tsum_congr fun v => (lintegral_indicator (measurableSet_mem_cluster v) _).symm
    _ = ∫⁻ ω, ∑' v : Site, f v ω ∂percolationMeasure L β :=
      (lintegral_tsum fun v => (hf v).aemeasurable).symm
    _ = _ := lintegral_congr fun ω =>
      (tsum_subtype (cluster ω 0) (fun v : Site => (pivotalDist ω 0 v : ℝ≥0∞))).symm

set_option linter.unusedVariables false in
/-- The chain sum equals the binomial pivotal moment times the switching factor to the chosen power.
The subcritical first moment is the susceptibility times the normalized pivotal expectation. -/
theorem pivotal_path_switching_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let j : ℝ := entryJ L
      let aβ : ℝ := j / (Real.exp (β * j) - 1)
      (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
        ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β ∧
            ENNReal.ofReal (j ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (aβ ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
      (∀ x : Fin 6 → ℤ,
        ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
          (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
            ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
      ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
          chiReal L β = flowG L β * chiReal L β / aβ)
    (h_pivotal_path_order : ∀ (ω : Bond → Bool) (u v : Fin 6 → ℤ) (huv : v ∈ cluster ω u),
      (∀ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath →
        ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
      (∀ p q : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath → q.IsPath →
        ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
          p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β) :
    (∀ (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (j : ℕ),
      ∑' (x : Fin j → Fin 6 → ℤ) (y : Fin j → Fin 6 → ℤ),
          ENNReal.ofReal (∏ i, interaction L (y i - x i)) *
            percolationMeasure L β {ω |
              (∀ i : Fin (j + 1), (Fin.snoc x v : Fin (j + 1) → Fin 6 → ℤ) i ∈ clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i)) ∧
              ∀ i i' : Fin (j + 1), i ≠ i' →
                clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i) ≠ clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i')} =
        ENNReal.ofReal ((entryJ L / (Real.exp (β * entryJ L) - 1)) ^ j) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
            ((pivotalDist (closeAt U ω) u v).choose j : ℝ≥0∞) ∂percolationMeasure L β) ∧
    ((β : ℝ≥0∞) < criticalIntensity L →
      ∑' v : Fin 6 → ℤ, ∫⁻ ω in {ω | v ∈ cluster ω 0}, (pivotalDist ω 0 v : ℝ≥0∞)
          ∂percolationMeasure L β =
        ENNReal.ofReal (chiReal L β * (flowG L β * chiReal L β / (entryJ L / (Real.exp (β * entryJ L) - 1))))) := by
  refine ⟨fun U u v j => ?_, fun hβ => ?_⟩
  · exact chain_sum hL hβ0 U u v j (fun ω huv => (h_pivotal_path_order (closeAt U ω) u v huv.2).1)
  · have h := h_switching_lemma L hL β hβ0 hβ
    dsimp only at h
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
    have hfinite := h.2.2.1
    have heq := (div_eq_iff hχ.ne').1 h.2.2.2
    rw [pivotal_lintegral_sum, mul_comm (chiReal L β), ← heq, ENNReal.ofReal_toReal hfinite.ne]

end Z6
