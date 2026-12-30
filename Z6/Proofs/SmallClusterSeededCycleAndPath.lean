module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.SmallClusterSeededCycleAndPathAux
import Z6.Proofs.TripleContactPairMoments

/-!
# Small pieces in seeded cycles and endpoint-marked paths

Apply the two cut estimates to each of two possible retained seeds. For paths the residual mark,
if present, may be at either endpoint.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary1028

private theorem add_rates {x A B p q e : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hp : e ≤ p) (hq : e ≤ q) :
    ENNReal.ofReal (A * x ^ p) + ENNReal.ofReal (B * x ^ q) ≤
      ENNReal.ofReal ((A+B) * x ^ e) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx₁ hp) hA.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx₁ hq) hB.le))

private theorem cycle_case {L r : ℕ} [NeZero r] {β : ℝ≥0} {γ A B C : ℝ} {m : ℕ}
    (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hr : 3 ≤ r)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hx : 0 < flowLambda L β) (hx₁ : flowLambda L β ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 2*(A+B) ≤ C)
    (hs₀ : mass L β (r-2) (flowLambda L β ^ γ) (· < m) 0 ≤
      ENNReal.ofReal (A * flowLambda L β ^ (3 * γ / 32)))
    (hs₁ : mass L β (r-2) (flowLambda L β ^ γ) (· < m) 1 ≤
      ENNReal.ofReal (A * flowLambda L β ^ (γ / 16)))
    (hl : ∀ k : ℕ, k ≤ 1 → mass L β (r-2) (flowLambda L β ^ γ) (m ≤ ·) k ≤
      ENNReal.ofReal (B * flowLambda L β ^ (1 : ℝ)))
    (a : Fin r → ℕ) (ha : ∑ j, a j = 2 ∨ ∑ j, a j = 3)
    (hij : ∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) :
    smallSum L β (flowLambda L β ^ γ) a /
      ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2)) ≤
      ENNReal.ofReal (C * flowLambda L β ^ (γ / (if ∑ j, a j = 2 then 16 else 32))) := by
  obtain ⟨i,j,hij,hi,hj⟩ := hij
  obtain ⟨l,k,hk,rfl⟩ := classify a i j hij hi hj ha
  rw [sum_seeds,show ((↑(2+k : ℕ) : ℤ) - 2) = k by omega,zpow_natCast]
  let e := γ / (if 2+k = 2 then 16 else 32)
  let z := flowLambda L β ^ e
  have hz : 0 < z := Real.rpow_pos_of_pos hx _
  have hcut : mass L β (r-2) (flowLambda L β ^ γ) (· < m) k +
      mass L β (r-2) (flowLambda L β ^ γ) (m ≤ ·) k ≤ ENNReal.ofReal ((A+B) * z) := by
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact (add_le_add hs₀ (hl 0 (by decide))).trans
        (add_rates hx hx₁ hA hB (by dsimp [e]; linarith) (by dsimp [e]; linarith))
    · exact (add_le_add hs₁ (hl 1 le_rfl)).trans
        (add_rates hx hx₁ hA hB (by norm_num [e]; linarith) (by norm_num [e]; linarith))
  refine (cycle_bound hL hp hb (by omega) i j l hij k m _ hcut).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hz.le)

private theorem path_case {n : ℕ} (hn : 1 ≤ n) {γ x D C : ℝ} (hx : 0 < x) (hD : D ≤ C)
    (raw path : (Fin (n+1) → ℕ) → ℝ≥0∞) :
    let a := fun j : Fin (n+1) => if j = 0 ∨ j = Fin.last n then 1 else 0
    raw a < ⊤ → (∀ i, raw (fun j => a j + (if j = i then 1 else 0)) < ⊤) →
    path a ≤ ENNReal.ofReal (D * x ^ (γ / 16)) →
    (∀ i, path (fun j => a j + (if j = i then 1 else 0)) ≤ ENNReal.ofReal (D * x ^ (γ / 32))) →
    ∀ f : Fin (n+1) → ℕ, (∑ j, f j = 2 ∨ ∑ j, f j = 3) → 0 < f 0 → 0 < f (Fin.last n) →
      raw f < ⊤ ∧ path f ≤ ENNReal.ofReal (C * x ^ (γ / (if ∑ j, f j = 2 then 16 else 32))) := by
  intro a hr hr' hp hp' f hf h₀ hn'
  have hne : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  obtain ⟨l,k,hk,rfl⟩ := classify f 0 (Fin.last n) hne h₀ hn' hf
  have he : seeds 0 (Fin.last n) l k = fun j => a j + (if j = l then k else 0) := by
    funext j
    dsimp only [a,seeds]
    by_cases h : j = 0
    · subst j; simp [hne]
    · simp [h]
  rw [sum_seeds,he]
  have mono (e : ℝ) : ENNReal.ofReal (D * x ^ e) ≤ ENNReal.ofReal (C * x ^ e) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD (Real.rpow_pos_of_pos hx _).le)
  rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
  · simpa using And.intro hr (hp.trans (mono _))
  · exact ⟨hr' l,(hp' l).trans (mono _)⟩

end Auxiliary1028

set_option linter.unusedVariables false in
/-- Both path endpoints are marked. The optional third mark may coincide with either of them. Units
include one additional ζ for a third mark.
δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem small_cluster_seeded_cycle_and_path_of_inputs
    (h_cycle_short_pivotal_cut_count : ∀ (r : ℕ) (hr : 3 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
          {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
          {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
        let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
          {b ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
            normalizedVolume L β (piece ω b x) < lam ^ γ ∧
              length ω u v (piece ω b x) < 4 * m + 8}.ncard
        let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
          (count ω (y 0) (y 1) : ℝ≥0∞) *
            ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
          ENNReal.ofReal (lam * nχ ^ (r - 2))
        (∀ ω u v, v ∈ cluster ω u →
          (count ω u v : ℝ) ≤ C * (m + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3)) ∧
        mass 0 ≤ ENNReal.ofReal (C * lam ^ (3 * γ / 32)) ∧
        mass 1 ≤ ENNReal.ofReal (C * lam ^ (γ / 16)))
    (h_cycle_long_stretch_small_piece_mass : ∀ (r : ℕ) (hr : 3 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P) (δ c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d ≥ (0 : ℝ), ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
          {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
          {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
        let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
          {b ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
            normalizedVolume L β (piece ω b x) < lam ^ γ ∧
              4 * m + 8 ≤ length ω u v (piece ω b x)}.ncard
        let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
          (count ω (y 0) (y 1) : ℝ≥0∞) *
            ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
          ENNReal.ofReal (lam * nχ ^ (r - 2))
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let taper := Real.exp (-c * aβ * m / Real.sqrt (lam ^ γ * zetaReal L β))
        taper ≤ Real.exp (-c' * M⁻¹ * lam ^ (-3 * γ / 8)) ∧
        ∀ k : ℕ, k ≤ 1 →
          mass k ≤ ENNReal.ofReal (C * lam ^ (-d) * taper) ∧
          mass k ≤ ENNReal.ofReal (C * lam ^ P))
    (h_endpoint_marked_path_pivotal_cuts : ∀ (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun j => A j)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let short := fun N : ℕ =>
          (((Finset.Icc 1 N).powersetCard n).filter fun b =>
            let a := insert 0 (insert (N + 1) b)
            ∃ i ∈ a, ∃ j ∈ a, i < j ∧ j - i ≤ m + 8 ∧ ∀ k ∈ a, k ≤ i ∨ j ≤ k).card
        let bullet := fun (f : (Bond → Bool) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (∫⁻ ω, ∑' z : cluster ω 0, f ω z ∂percolationMeasure L β) /
            (susceptibility L β * ENNReal.ofReal (nχ ^ n))
        let cuts := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          {b : Finset Bond | b.card = n ∧ (b : Set Bond) ⊆ pivotalBonds ω 0 z}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let shortPiece := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) (b : Finset Bond) =>
          ∃ x ∈ cluster ω 0, ({e ∈ pivotalBonds ω 0 z |
            ∀ u ∈ e.1, u ∈ piece ω b x} : Set Bond).ncard < m + 8
        let stretch := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph ω).Walk 0 z, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω 0 z ∧ e₂ ∈ pivotalBonds ω 0 z ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω 0 z | p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) 0 ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal (lam ^ γ * zetaReal L β)
        let a := fun j : Fin (n + 1) => if j = 0 ∨ j = Fin.last n then 1 else 0
        rawPath a < ⊤ ∧ (∀ i, rawPath (fun j => a j + (if j = i then 1 else 0)) < ⊤) ∧
        path n a (fun _ => 1) = bullet (fun ω z => (pivotalDist ω 0 z).choose n) ∧
        (∀ N : ℕ, short N ≤ (n + 1) * (m + 8) * (N + 1) ^ (n - 1)) ∧
        (∀ ω z, z ∈ cluster ω 0 → (cluster ω 0).Finite →
          {b ∈ cuts ω z | shortPiece ω z b}.ncard = short (pivotalDist ω 0 z) ∧
          ∀ b ∈ cuts ω z, ¬ shortPiece ω z b →
            (∃ x ∈ cluster ω 0, normalizedVolume L β (piece ω b x) < lam ^ γ) →
            stretch ω z) ∧
        bullet (fun ω z => short (pivotalDist ω 0 z)) ≤ ENNReal.ofReal (C * lam ^ (γ / 8)) ∧
        bullet (fun ω z => if lam ^ (-γ / 32) < normalizedVolume L β (cluster ω 0) then
          (pivotalDist ω 0 z).choose n * ENNReal.ofReal (normalizedVolume L β (cluster ω 0))
          else 0) ≤ ENNReal.ofReal (C * lam ^ P) ∧
        (let small := fun q : Fin (n + 1) → Set (Fin 6 → ℤ) =>
           if ∃ j, normalizedVolume L β (q j) < lam ^ γ then (1 : ℝ≥0∞) else 0
         path n a small ≤ ENNReal.ofReal (C * lam ^ (γ / 16)) ∧
         ∀ i, path n (fun j => a j + (if j = i then 1 else 0)) small ≤
           ENNReal.ofReal (C * lam ^ (γ / 32))))
    (r n : ℕ) [NeZero r] (hr : 3 ≤ r) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun j => A j)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let lam := flowLambda L β
        let small {m : ℕ} (q : Fin m → Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
          if ∃ i, normalizedVolume L β (q i) < lam ^ γ then 1 else 0
        let bound (d : ℕ) := ENNReal.ofReal (C * lam ^ (γ / (if d = 2 then 16 else 32)))
        (∀ a : Fin r → ℕ, let d := ∑ j, a j
          (d = 2 ∨ d = 3) → (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
            cycle a small ≤ bound d) ∧
        (∀ a : Fin (n + 1) → ℕ, let d := ∑ j, a j
          (d = 2 ∨ d = 3) → 0 < a 0 → 0 < a (Fin.last n) →
          rawPath a < ⊤ ∧ path n a small ≤ bound d) := by
  obtain ⟨A,hA,LA,hs⟩ := h_cycle_short_pivotal_cut_count r hr γ hγ hγ₁ δ M c₀ K K' hδ hc₀ hc₁
  obtain ⟨_,_,_,_,_,_,hl⟩ := h_cycle_long_stretch_small_piece_mass r hr γ hγ hγ₁
    1 zero_lt_one δ c₀ K K' hδ hc₀ hc₁
  obtain ⟨B,hB,LB,hl⟩ := hl M
  obtain ⟨D,hD,LD,hd⟩ := h_endpoint_marked_path_pivotal_cuts n hn γ hγ hγ₁
    1 zero_lt_one δ M c₀ K K' hδ hc₀ hc₁
  let C := 2*(A+B)+D
  refine ⟨C,by unfold C; positivity,max (max LA LB) (max LD (max 1 ⌈c₀⁻¹⌉₊)),?_⟩
  intro L hL T H β hb hs₀ hT
  obtain ⟨hab,hrest⟩ := max_le_iff.mp hL
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hab
  obtain ⟨hd',hh⟩ := max_le_iff.mp hrest
  obtain ⟨h₁,hc⟩ := max_le_iff.mp hh
  have hp : 0 < β := NNReal.coe_pos.mp (by
    have := (Auxiliary269.lambda_le_of_stopped h₁ H hb hs₀ hT).1
    linarith)
  obtain ⟨hx,hx₁⟩ := Auxiliary242.lambda_le_one h₁ hc H hb hs₀ hT
  intro cycle path rawPath lam small bound
  constructor
  · obtain ⟨_,h₂,h₃⟩ := hs L ha T H β hb hs₀ hT
    have hlong := (hl L hb' T H β hb hs₀ hT).2
    let m := 4 * ⌊Auxiliary1028.nChi L β * lam ^ (γ / 8)⌋₊ + 8
    exact Auxiliary1028.cycle_case (m := m) h₁ hp hb hr hγ hγ₁ hx hx₁ hA hB
      (show 2*(A+B) ≤ C by unfold C; linarith) h₂ h₃ (fun k hk => (hlong k hk).2)
  · obtain ⟨hf,hf',_,_,_,_,_,he,he'⟩ := hd L hd' T H β hb hs₀ hT
    exact Auxiliary1028.path_case (γ := γ) hn hx (show D ≤ C by unfold C; linarith)
      rawPath (fun a => path n a small) hf hf' he he'

end Z6
