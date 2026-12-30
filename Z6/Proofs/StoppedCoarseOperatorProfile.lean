module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import PercLib.Percolation.Bond.Intensity

/-!
# The stopped coarse operator profile

The bootstrap closure: the three improvement statements (operator stops, square stop, continuity
and strict entry) give a first-exit argument in the time variable `t = log χ`.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary432

/-- First-exit argument in the time variable. If the three coarse stops improve strictly whenever
they hold on the whole earlier history, and hold strictly at entry, they hold throughout. -/
private theorem bootstrap {d : ℝ≥0∞} {t r : ℝ≥0 → ℝ} {p f : ℝ≥0 → ℝ≥0∞}
    {a s tβ τ : ℝ} {c₁ c₂ : ℝ≥0∞} (has : a < s)
    (hmono : StrictMonoOn t {b | 0 < b ∧ (b : ℝ≥0∞) < d})
    (hpos : ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → a ≤ t b → 0 < b)
    (hlow : ∃ e : ℝ≥0, 0 < e ∧ ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → b ≤ e → t b < s)
    (ht : ∀ b : ℝ≥0, 0 < b → (b : ℝ≥0∞) < d → ContinuousAt t b)
    (hr : ∀ b : ℝ≥0, 0 < b → (b : ℝ≥0∞) < d → ContinuousAt r b)
    (hp : ∀ b : ℝ≥0, 0 < b → (b : ℝ≥0∞) < d → ContinuousAt p b)
    (hf : ∀ b : ℝ≥0, 0 < b → (b : ℝ≥0∞) < d → a < t b → ContinuousAt f b)
    (hE : ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → a ≤ t b → t b ≤ s →
      |r b - 1| < τ ∧ p b < c₁ ∧ f b < c₂)
    (hI : ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → s ≤ t b → t b ≤ tβ →
      (∀ b' : ℝ≥0, (b' : ℝ≥0∞) < d → a ≤ t b' → t b' ≤ t b →
        |r b' - 1| ≤ τ ∧ p b' ≤ c₁ ∧ f b' ≤ c₂) →
      |r b - 1| < τ ∧ p b < c₁ ∧ f b < c₂) :
    ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → a ≤ t b → t b ≤ tβ →
      |r b - 1| ≤ τ ∧ p b ≤ c₁ ∧ f b ≤ c₂ := by
  by_contra hcon
  simp only [not_forall] at hcon
  obtain ⟨b₁, hb₁d, hb₁a, hb₁t, hb₁bad⟩ := hcon
  let Bad : Set ℝ≥0 := {b | (b : ℝ≥0∞) < d ∧ a ≤ t b ∧ t b ≤ tβ ∧
    ¬ (|r b - 1| ≤ τ ∧ p b ≤ c₁ ∧ f b ≤ c₂)}
  have hne : Bad.Nonempty := ⟨b₁, hb₁d, hb₁a, hb₁t, hb₁bad⟩
  have hbdd : BddBelow Bad := OrderBot.bddBelow Bad
  obtain ⟨e, he0, he⟩ := hlow
  have F1 : ∀ b ∈ Bad, s < t b := by
    intro b hb
    by_contra h
    obtain ⟨h1, h2, h3⟩ := hE b hb.1 hb.2.1 (not_lt.mp h)
    exact hb.2.2.2 ⟨h1.le, h2.le, h3.le⟩
  have F2 : ∀ b ∈ Bad, e < b := by
    intro b hb
    by_contra h
    exact absurd (he b hb.1 (not_lt.mp h)) (not_lt.mpr (F1 b hb).le)
  set b₀ := sInf Bad with hb₀
  have F3 : e ≤ b₀ := le_csInf hne fun b hb => (F2 b hb).le
  have hb₀le : ∀ b ∈ Bad, b₀ ≤ b := fun b hb => csInf_le hbdd hb
  obtain ⟨b₂, hb₂⟩ := hne
  have hb₀pos : 0 < b₀ := lt_of_lt_of_le he0 F3
  have hb₀d : (b₀ : ℝ≥0∞) < d := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (hb₀le b₂ hb₂)) hb₂.1
  have hclos : ∀ U ∈ 𝓝 b₀, ∃ b ∈ Bad, b ∈ U := by
    intro U hU
    have hcl : b₀ ∈ closure Bad := csInf_mem_closure ⟨b₂, hb₂⟩ hbdd
    obtain ⟨b, hbU, hbB⟩ := mem_closure_iff_nhds.mp hcl U hU
    exact ⟨b, hbB, hbU⟩
  have hmono' : ∀ x y : ℝ≥0, 0 < x → (x : ℝ≥0∞) < d → 0 < y → (y : ℝ≥0∞) < d →
      x ≤ y → t x ≤ t y := fun x y hx hxd hy hyd hxy =>
    hmono.monotoneOn ⟨hx, hxd⟩ ⟨hy, hyd⟩ hxy
  have htb₀ : ContinuousAt t b₀ := ht b₀ hb₀pos hb₀d
  have F6 : s ≤ t b₀ := by
    by_contra h
    obtain ⟨b, hbB, hbU⟩ := hclos {x | t x < s} (htb₀.eventually (gt_mem_nhds (not_le.mp h)))
    exact absurd (F1 b hbB) (not_lt.mpr (le_of_lt hbU))
  have F6' : t b₀ ≤ tβ :=
    (hmono' b₀ b₂ hb₀pos hb₀d (hpos b₂ hb₂.1 hb₂.2.1) hb₂.1 (hb₀le b₂ hb₂)).trans hb₂.2.2.1
  have hat : a < t b₀ := has.trans_le F6
  -- the three quantities are continuous at b₀
  have hrb := hr b₀ hb₀pos hb₀d
  have hpb := hp b₀ hb₀pos hb₀d
  have hfb := hf b₀ hb₀pos hb₀d hat
  -- b₀ is not bad
  have F8 : b₀ ∉ Bad := by
    intro hbad
    obtain ⟨-, -, -, hns⟩ := hbad
    have hev : ∀ᶠ x in 𝓝 b₀, ¬ (|r x - 1| ≤ τ ∧ p x ≤ c₁ ∧ f x ≤ c₂) ∧ a ≤ t x := by
      by_cases h1 : τ < |r b₀ - 1|
      · filter_upwards [(continuous_abs.continuousAt.comp (hrb.sub continuousAt_const)).eventually
          (lt_mem_nhds h1), htb₀.eventually (lt_mem_nhds hat)] with x hx hxa
        exact ⟨fun h => absurd h.1 (not_le.mpr hx), hxa.le⟩
      by_cases h2 : c₁ < p b₀
      · filter_upwards [hpb.eventually (lt_mem_nhds h2), htb₀.eventually (lt_mem_nhds hat)]
          with x hx hxa
        exact ⟨fun h => absurd h.2.1 (not_le.mpr hx), hxa.le⟩
      have h3 : c₂ < f b₀ := by
        by_contra h3
        exact hns ⟨not_lt.mp h1, not_lt.mp h2, not_lt.mp h3⟩
      filter_upwards [hfb.eventually (lt_mem_nhds h3), htb₀.eventually (lt_mem_nhds hat)]
        with x hx hxa
      exact ⟨fun h => absurd h.2.2 (not_le.mpr hx), hxa.le⟩
    have hsub : ∀ᶠ x : ℝ≥0 in 𝓝 b₀, (x : ℝ≥0∞) < d :=
      (ENNReal.continuous_coe.tendsto b₀).eventually (gt_mem_nhds hb₀d)
    have hnb : (𝓝[<] b₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hb₀pos⟩
    have hall : ∀ᶠ x in 𝓝[<] b₀, ((¬ (|r x - 1| ≤ τ ∧ p x ≤ c₁ ∧ f x ≤ c₂) ∧ a ≤ t x) ∧
        (x : ℝ≥0∞) < d) ∧ x < b₀ :=
      ((hev.and hsub).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨x, ⟨⟨hxns, hxa⟩, hxd⟩, hxlt⟩ := hall.exists
    have hxpos : 0 < x := hpos x hxd hxa
    have hxt : t x ≤ tβ :=
      (hmono' x b₀ hxpos hxd hb₀pos hb₀d (le_of_lt hxlt)).trans F6'
    exact absurd (hb₀le x ⟨hxd, hxa, hxt, hxns⟩) (not_le.mpr hxlt)
  have hstop₀ : |r b₀ - 1| ≤ τ ∧ p b₀ ≤ c₁ ∧ f b₀ ≤ c₂ := by
    by_contra h
    exact F8 ⟨hb₀d, hat.le, F6', h⟩
  have hstrict := hI b₀ hb₀d F6 F6' (by
    intro b' hb'd hb'a hb'le
    have hb'pos := hpos b' hb'd hb'a
    rcases lt_trichotomy b' b₀ with hlt | heq | hgt
    · by_contra hns
      exact absurd (hb₀le b' ⟨hb'd, hb'a, hb'le.trans F6', hns⟩) (not_le.mpr hlt)
    · exact heq ▸ hstop₀
    · exact absurd (hmono ⟨hb₀pos, hb₀d⟩ ⟨hb'pos, hb'd⟩ hgt) (not_lt.mpr hb'le))
  obtain ⟨hs1, hs2, hs3⟩ := hstrict
  have hev : ∀ᶠ x in 𝓝 b₀, |r x - 1| ≤ τ ∧ p x ≤ c₁ ∧ f x ≤ c₂ := by
    filter_upwards [(continuous_abs.continuousAt.comp (hrb.sub continuousAt_const)).eventually
      (gt_mem_nhds hs1), hpb.eventually (gt_mem_nhds hs2), hfb.eventually (gt_mem_nhds hs3)]
      with x h1 h2 h3
    exact ⟨h1.le, h2.le, h3.le⟩
  obtain ⟨b, hbB, hbU⟩ := hclos _ hev
  exact hbB.2.2.2 hbU

private theorem chi_strictMono {L : ℕ} (hL : 1 ≤ L) :
    StrictMonoOn (chiReal L) {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  have hdiag : ∀ x, Bridge.boxKernel L s(x, x) = 0 := by
    intro x
    simp [Bridge.boxKernel_mk, interaction]
  have hnonzero : Bridge.boxKernel L ≠ 0 := by
    intro hz
    have he := congrArg (fun k => k s((0 : Fin 6 → ℤ), Pi.single 0 1)) hz
    rw [Bridge.boxKernel_mk, sub_zero] at he
    exact (Real.toNNReal_pos.mpr (Foundations.interaction_single_pos hL)).ne' he
  have hder := (PercLib.Percolation.Bond.strictMonoOn_and_deriv_pos_toReal_chi_of_transitive
    (Bridge.boxKernel L) hdiag hnonzero (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ)).1
  have heq : chiReal L = fun b : ℝ => (PercLib.Percolation.Bond.chi
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0).toReal := by
    funext b
    rw [chiReal, Bridge.susceptibility_eq_chi]
  rw [heq]
  refine hder.mono fun b hb => ⟨hb.1, ?_⟩
  rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  exact hb.2

private theorem flowTime_zero (L : ℕ) : flowTime L ((0 : ℝ≥0) : ℝ) = 0 := by
  simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
    PercLib.Percolation.Bond.chi_intensity_zero]

private theorem flowTime_lt_one {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : b ≤ 1 / 2) :
    flowTime L b < 1 := by
  have hfin : susceptibility L (1 / 2 : ℝ≥0) ≠ ⊤ := by
    have h := PercLib.Percolation.Bond.chi_intensity_lt_top (Bridge.boxKernel L) 1
      (Auxiliary269.rowSum_boxKernel_le hL) (1 / 2 : ℝ≥0) (by
        rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
        simp [ENNReal.inv_lt_one]) 0
    rw [Bridge.susceptibility_eq_chi]
    exact h.ne
  have hc : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
  have := Auxiliary269.time_mono hb hfin
  rw [hc] at this
  exact this.trans_lt (Auxiliary269.flowTime_half_lt hL)

private theorem flowTime_continuousAt {L : ℕ} {b : ℝ≥0} (hb0 : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : ContinuousAt (fun x : ℝ≥0 => flowTime L x) b := by
  have hbc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have h := (Auxiliary269.analyticOnNhd_chiReal L (b : ℝ) ⟨NNReal.coe_pos.2 hb0, hbc⟩).continuousAt.log
    (chiReal_pos hbc).ne'
  exact h.comp NNReal.continuous_coe.continuousAt

end Auxiliary432

set_option linter.unusedVariables false in
theorem stopped_coarse_operator_profile_of_inputs
    (h_coarse_operator_stops_strict : ∀ (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    pstop β < 1 / 16 ∧ fstop β < 1 / 100 ∧ ∀ k, err β k ≤ ENNReal.ofReal τ)
    (h_coarse_square_stop_strict : ∀ (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    |ratio β - 1| < τ)
    (h_continuity_and_nonattainment_of_coarse_stops : ∀ (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  open Classical in
  let quantities (L : ℕ) :=
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    (ratio, pstop, fstop)
  (∀ L : ℕ, 1 ≤ L →
    let z := quantities L
    let subcritical := {b : ℝ≥0 | 0 < b ∧ (b : ℝ≥0∞) < criticalIntensity L}
    ContinuousOn z.1 subcritical ∧ ContinuousOn z.2.1 subcritical) ∧
  ∃ L₀ : ℕ, ∀ L ≥ L₀,
    let z := quantities L
    ContinuousOn z.2.2 {b : ℝ≥0 | 0 < b ∧ (b : ℝ≥0∞) < criticalIntensity L ∧
      entryS0 L / 2 ≤ flowTime L b} ∧
    ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    |z.1 β - 1| < τ ∧ z.2.1 β < 1 / 16 ∧ z.2.2 β < 1 / 100)
    (τ : ℝ) (hτ : 0 < τ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let err := F22.operatorProfileError L
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
    |ratio β - 1| ≤ τ ∧ ∀ k, err β k ≤ ENNReal.ofReal τ := by
  classical
  have hτ' : 0 < min τ (1 / 2) := lt_min hτ (by norm_num)
  have hR₀ : (0 : ℝ) < 20 := by norm_num
  have hcut : (1 / (1 + (20 : ℝ) ^ 2 / 12)) ^ 2 < 1 / 1000 := by norm_num
  obtain ⟨L₁, h1⟩ := h_coarse_operator_stops_strict (min τ (1 / 2)) 20 hτ' hR₀ hcut
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨L₂, h2⟩ := h_coarse_square_stop_strict (min τ (1 / 2)) 20 hτ' hR₀ hcut
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  have h3 := h_continuity_and_nonattainment_of_coarse_stops (min τ (1 / 2)) 20 hτ' hR₀ hcut
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform
  obtain ⟨hcont, L₃, h3⟩ := h3
  refine ⟨max (max L₁ L₂) (max L₃ 1), fun L hL T hist hprof hcyc β hβ ht1 ht2 => ?_⟩
  have hL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL₂ : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL₃ : L₃ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL₀ : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨hc1, hc2⟩ := hcont L hL₀
  obtain ⟨hc3, hmain⟩ := h3 L hL₃
  have hop := h1 L hL₁ T hist hprof
  have hsq := h2 L hL₂ T hist hprof
  have hs0 : 1 ≤ entryS0 L := Auxiliary269.one_le_entryS0 hL₀
  let d : ℝ≥0∞ := criticalIntensity L
  let Mark := Set (Fin 6 → ℤ) → ℂ
  let op := F22.clusterOperatorNorm L
  let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
  let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
  let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
  let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
  let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
    twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
  let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
  let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
  let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : (20 : ℝ) ≤ torusFreqNorm k * corrLength L b), op b k (B b)
  have hsubnhds : ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → ∀ᶠ x : ℝ≥0 in 𝓝 b, (x : ℝ≥0∞) < d :=
    fun b hb => (ENNReal.continuous_coe.tendsto b).eventually (gt_mem_nhds hb)
  have hopen : IsOpen {b : ℝ≥0 | 0 < b ∧ (b : ℝ≥0∞) < d} :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_coe continuous_const)
  have hmono : StrictMonoOn (fun b : ℝ≥0 => flowTime L b) {b | 0 < b ∧ (b : ℝ≥0∞) < d} := by
    intro a ha b hb hab
    have ha' : ENNReal.ofReal (a : ℝ) < d := by rw [ENNReal.ofReal_coe_nnreal]; exact ha.2
    have hb' : ENNReal.ofReal (b : ℝ) < d := by rw [ENNReal.ofReal_coe_nnreal]; exact hb.2
    exact Real.log_lt_log (chiReal_pos ha') (Auxiliary432.chi_strictMono hL₀
      ⟨NNReal.coe_pos.2 ha.1, ha'⟩ ⟨NNReal.coe_pos.2 hb.1, hb'⟩ (NNReal.coe_lt_coe.2 hab))
  have hkey : ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → entryS0 L / 2 ≤ flowTime L b →
      flowTime L b ≤ flowTime L β →
      |ratio b - 1| ≤ min τ (1 / 2) ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100 := by
    refine Auxiliary432.bootstrap (d := d) (t := fun b : ℝ≥0 => flowTime L b) (r := ratio)
      (p := pstop) (f := fstop) (a := entryS0 L / 2) (s := entryS0 L) (tβ := flowTime L β)
      (τ := min τ (1 / 2)) (c₁ := 1 / 16) (c₂ := 1 / 100) (by linarith) hmono ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_
    · intro b hb hab
      by_contra h0
      have hb0 : b = 0 := le_antisymm (not_lt.mp h0) bot_le
      subst hb0
      have := Auxiliary432.flowTime_zero L
      have h' : entryS0 L / 2 ≤ 0 := by simpa only [this] using hab
      linarith
    · exact ⟨1 / 2, by norm_num, fun b _ hle => (Auxiliary432.flowTime_lt_one hL₀ hle).trans_le hs0⟩
    · exact fun b hb0 hb => Auxiliary432.flowTime_continuousAt hb0 hb
    · exact fun b hb0 hb => hc1.continuousAt (hopen.mem_nhds ⟨hb0, hb⟩)
    · exact fun b hb0 hb => hc2.continuousAt (hopen.mem_nhds ⟨hb0, hb⟩)
    · intro b hb0 hb hat
      refine hc3.continuousAt ?_
      have hev : ∀ᶠ x : ℝ≥0 in 𝓝 b, (0 < x ∧ (x : ℝ≥0∞) < d) ∧ entryS0 L / 2 < flowTime L x :=
        (show ∀ᶠ x : ℝ≥0 in 𝓝 b, 0 < x ∧ (x : ℝ≥0∞) < d from
          hopen.mem_nhds ⟨hb0, hb⟩).and
          ((Auxiliary432.flowTime_continuousAt hb0 hb).eventually (lt_mem_nhds hat))
      filter_upwards [hev] with x hx
      exact ⟨hx.1.1, hx.1.2, hx.2.le⟩
    · exact fun b hb ha hs => hmain T hist hprof hcyc b hb ha hs
    · intro b hb hs htb hyp
      have hT : flowTime L b ≤ T := htb.trans ht2
      obtain ⟨hp1, hf1, -⟩ := hop b hb hs hT hyp
      exact ⟨hsq b hb hs hT hyp, hp1, hf1⟩
  obtain ⟨hp1, hf1, herr⟩ := hop β hβ ht1 ht2 hkey
  have hβq : |ratio β - 1| < min τ (1 / 2) := hsq β hβ ht1 ht2 hkey
  show square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
    |ratio β - 1| ≤ τ ∧ ∀ k, F22.operatorProfileError L β k ≤ ENNReal.ofReal τ
  refine ⟨?_, ?_, (hβq.trans_le (min_le_left _ _)).le, fun k => (herr k).trans
    (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  · refine lt_top_iff_ne_top.mpr fun htop => ?_
    have h0 : ratio β = 0 := by simp [ratio, htop]
    have := hβq.trans_le (min_le_right τ (1 / 2))
    rw [h0] at this
    norm_num at this
  · exact ((Auxiliary215.continuous_phi hβ).pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end Z6

end
