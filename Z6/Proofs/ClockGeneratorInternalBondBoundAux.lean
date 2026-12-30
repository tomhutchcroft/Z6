module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.TwoPoint
import Z6.Foundations.Rerooting

/-!
# Internal-bond opening bound: auxiliary lemmas

Re-rooting of a per-site sum by translation invariance.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary631

theorem measurableSet_mem_cluster_at (b x : Site) :
    MeasurableSet {ω : Bond → Bool | b ∈ cluster ω x} :=
  Bridge.measurable_cluster x (measurableSet_mem b)

open Classical in
/-- Re-rooting by translation: `⟨(1/|K_0|) ∑_(b ∈ K_0) Z(ω,b)⟩ = 𝔼 Z(ω, 0)` for covariant `Z`. -/
theorem reroot_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Z : (Bond → Bool) → Site → ℝ≥0∞) (hZ : ∀ b, Measurable fun ω => Z ω b)
    (hcov : ∀ a ω b, Z (shiftConfig a ω) (b + a) = Z ω b) :
    ∫⁻ ω, (∑' b, if b ∈ cluster ω 0 then Z ω b else 0) / ((cluster ω 0).encard : ℝ≥0∞)
        ∂percolationMeasure L β = ∫⁻ ω, Z ω 0 ∂percolationMeasure L β := by
  classical
  set μ := percolationMeasure L β
  have hm1 : ∀ b, Measurable fun ω : Bond → Bool =>
      (if b ∈ cluster ω 0 then Z ω b else 0) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹ := fun b =>
    (Measurable.ite (measurableSet_mem_cluster_at b 0) (hZ b) measurable_const).mul
      measurable_encard_cluster.inv
  have hm2 : ∀ b, Measurable fun ω : Bond → Bool =>
      (if -b ∈ cluster ω 0 then Z ω 0 else 0) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹ := fun b =>
    (Measurable.ite (measurableSet_mem_cluster_at (-b) 0) (hZ 0) measurable_const).mul
      measurable_encard_cluster.inv
  have step1 : ∫⁻ ω, (∑' b, if b ∈ cluster ω 0 then Z ω b else 0) /
        ((cluster ω 0).encard : ℝ≥0∞) ∂μ =
      ∑' b, ∫⁻ ω, (if b ∈ cluster ω 0 then Z ω b else 0) *
        ((cluster ω 0).encard : ℝ≥0∞)⁻¹ ∂μ := by
    rw [← lintegral_tsum fun b => (hm1 b).aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
  have step3 : ∀ b, ∫⁻ ω, (if b ∈ cluster ω 0 then Z ω b else 0) *
        ((cluster ω 0).encard : ℝ≥0∞)⁻¹ ∂μ =
      ∫⁻ ω, (if -b ∈ cluster ω 0 then Z ω 0 else 0) *
        ((cluster ω 0).encard : ℝ≥0∞)⁻¹ ∂μ := by
    intro b
    rw [← (measurePreserving_shiftConfig L β b).lintegral_comp_emb
      (shiftConfig b).measurableEmbedding]
    refine lintegral_congr fun ω => ?_
    have h0 : cluster (shiftConfig b ω) 0 = (· + b) '' cluster ω (-b) := by
      simpa using cluster_shiftConfig b ω (-b)
    have hZb : Z (shiftConfig b ω) b = Z ω 0 := by simpa using hcov b ω 0
    have hmem : b ∈ cluster (shiftConfig b ω) 0 ↔ -b ∈ cluster ω 0 := by
      rw [h0]
      constructor
      · rintro ⟨y, hy, hyb⟩
        have : y = 0 := by simpa using hyb
        rw [mem_cluster_comm]
        simpa [this] using hy
      · intro h
        refine ⟨0, ?_, by simp⟩
        rw [mem_cluster_comm]
        exact h
    by_cases h : -b ∈ cluster ω 0
    · have h' := hmem.2 h
      simp only [h', h, ↓reduceIte, hZb]
      rw [h0, (add_left_injective b).encard_image, cluster_eq_of_mem h]
    · have h' : b ∉ cluster (shiftConfig b ω) 0 := fun hh => h (hmem.1 hh)
      simp only [h', h, ↓reduceIte, zero_mul]
  have step4 : ∑' b, ∫⁻ ω, (if -b ∈ cluster ω 0 then Z ω 0 else 0) *
        ((cluster ω 0).encard : ℝ≥0∞)⁻¹ ∂μ = ∫⁻ ω, Z ω 0 ∂μ := by
    rw [← lintegral_tsum fun b => (hm2 b).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hne : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    rw [ENNReal.tsum_mul_right]
    have : ∑' b : Site, (if -b ∈ cluster ω 0 then Z ω 0 else 0) =
        ((cluster ω 0).encard : ℝ≥0∞) * Z ω 0 := by
      rw [← ENNReal.tsum_set_const, tsum_subtype (cluster ω 0) fun _ => Z ω 0,
        ← (Equiv.neg Site).tsum_eq]
      refine tsum_congr fun w => ?_
      simp [Set.indicator_apply]
    rw [this]
    calc ((cluster ω 0).encard : ℝ≥0∞) * Z ω 0 * ((cluster ω 0).encard : ℝ≥0∞)⁻¹
        = Z ω 0 * (((cluster ω 0).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹) := by ring
      _ = Z ω 0 := by rw [ENNReal.mul_inv_cancel hne hω, mul_one]
  rw [step1, tsum_congr step3, step4]

open Classical in
/-- The rates of the bonds between two disjoint sets are bounded by the merge rate. -/
theorem sum_bonds_between_le (L : ℕ) (A B : Set Site) (hAB : Disjoint A B) :
    ∑' e : Bond, (if ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ A ∧ v ∈ B then
      ENNReal.ofReal (bondRate L e) else 0) ≤ mergeRate L A B := by
  set P : Bond → Prop := fun e => ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ A ∧ v ∈ B with hP
  have hex : ∀ e : {e : Bond // P e}, ∃ p : A × B, e.1.val = s((p.1 : Site), (p.2 : Site)) := by
    rintro ⟨e, u, hu, v, hv, huA, hvB⟩
    have hne : u ≠ v := fun h => Set.disjoint_left.1 hAB huA (h ▸ hvB)
    exact ⟨(⟨u, huA⟩, ⟨v, hvB⟩), Sym2.eq_of_ne_mem hne hu hv (Sym2.mem_mk_left u v)
      (Sym2.mem_mk_right u v)⟩
  choose ι hι using hex
  have hinj : Function.Injective ι := by
    intro e e' h
    apply Subtype.ext
    apply Subtype.ext
    rw [hι e, hι e', h]
  set G : A × B → ℝ≥0∞ := fun p => ENNReal.ofReal (interaction L ((p.2 : Site) - (p.1 : Site)))
  have hG : ∀ e : {e : Bond // P e}, ENNReal.ofReal (bondRate L e.1) = G (ι e) := by
    intro e
    rw [bondRate_eq, hι e]
    simp [G]
  calc ∑' e : Bond, (if P e then ENNReal.ofReal (bondRate L e) else 0)
      = ∑' e : {e : Bond // P e}, ENNReal.ofReal (bondRate L e.1) := by
        refine Eq.trans ?_ (tsum_subtype {e : Bond | P e} (fun e => ENNReal.ofReal (bondRate L e))).symm
        refine tsum_congr fun e => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ = ∑' e : {e : Bond // P e}, G (ι e) := tsum_congr hG
    _ ≤ ∑' p : A × B, G p := tsum_comp_le_tsum_of_injective hinj G
    _ = mergeRate L A B := by
        unfold mergeRate
        exact tsum_prod (f := fun (a : A) (b : B) => ENNReal.ofReal (interaction L ((b : Site) - (a : Site))))

theorem lip_lt_top (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    clockDiscreteLip φ < ⊤ := by
  obtain ⟨M, hM⟩ := hφ
  have hb : ∀ N, |φ N| ≤ M := fun N => hM ⟨N, rfl⟩
  refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := 2 * M))
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.norm_eq_abs]
  calc |φ (N + 1) - φ N| ≤ |φ (N + 1)| + |φ N| := abs_sub _ _
    _ ≤ 2 * M := by linarith [hb N, hb (N + 1)]

theorem abs_sub_le_lip (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) (m k : ℕ) :
    |φ (m + k) - φ m| ≤ (clockDiscreteLip φ).toReal * k := by
  have hlt := lip_lt_top φ hφ
  have h1 : ∀ N, |φ (N + 1) - φ N| ≤ (clockDiscreteLip φ).toReal := by
    intro N
    have : ‖φ (N + 1) - φ N‖ₑ ≤ clockDiscreteLip φ := le_iSup (fun N => ‖φ (N + 1) - φ N‖ₑ) N
    rw [← ofReal_norm] at this
    have := (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1 this
    simpa [Real.norm_eq_abs] using this
  induction k with
  | zero => simp
  | succ k ih =>
    calc |φ (m + (k + 1)) - φ m|
        = |(φ (m + k + 1) - φ (m + k)) + (φ (m + k) - φ m)| := by
          rw [← add_assoc]; ring_nf
      _ ≤ |φ (m + k + 1) - φ (m + k)| + |φ (m + k) - φ m| := abs_add_le _ _
      _ ≤ (clockDiscreteLip φ).toReal + (clockDiscreteLip φ).toReal * k := add_le_add (h1 _) ih
      _ = (clockDiscreteLip φ).toReal * ((k + 1 : ℕ) : ℝ) := by push_cast; ring

section Bridge

open TreeWitnesses

theorem adj_update_cases {ω : Bond → Bool} {e : Bond} {a b : Site}
    (h : adj (Function.update ω e true) a b) : adj ω a b ∨ s(a, b) = e.val := by
  obtain ⟨hne, hb⟩ := h
  by_cases he : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = e
  · exact Or.inr (congrArg Subtype.val he)
  · exact Or.inl ⟨hne, by simpa [Function.update_of_ne he] using hb⟩

theorem adj_update_of_ne {ω : Bond → Bool} {e : Bond} {t : Bool} {a b : Site}
    (hs : s(a, b) ≠ e.val) (h : adj ω a b) : adj (Function.update ω e t) a b := by
  obtain ⟨hne, hb⟩ := h
  have he : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e := fun h => hs (congrArg Subtype.val h)
  exact ⟨hne, by simpa [Function.update_of_ne he] using hb⟩

theorem le_update_true (ω : Bond → Bool) (e : Bond) : ω ≤ Function.update ω e true := by
  intro x
  by_cases hx : x = e
  · subst hx; simp
  · simp [Function.update_of_ne hx]

theorem cluster_update_true_subset {ω : Bond → Bool} {e : Bond} {x : Site}
    (h : (∀ u ∈ e.val, u ∈ cluster ω x) ∨ (∀ u ∈ e.val, u ∉ cluster ω x)) :
    cluster (Function.update ω e true) x ⊆ cluster ω x := by
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    rcases adj_update_cases hab with h1 | h1
    · exact ih.tail h1
    · have ha : a ∈ e.val := by rw [← h1]; exact Sym2.mem_mk_left a b
      have hb : b ∈ e.val := by rw [← h1]; exact Sym2.mem_mk_right a b
      rcases h with h | h
      · exact h b hb
      · exact absurd ih (h a ha)

theorem cluster_remove_cases {ω : Bond → Bool} {d : Bond} {y z : Site} (hd : d.val = s(y, z))
    (x : Site) {w : Site} (hw : w ∈ cluster ω x) :
    w ∈ cluster (Function.update ω d false) x ∨
      ((y ∈ cluster (Function.update ω d false) x ∨ z ∈ cluster (Function.update ω d false) x) ∧
        (w ∈ cluster (Function.update ω d false) y ∨ w ∈ cluster (Function.update ω d false) z)) := by
  induction hw with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    by_cases hs : s(a, b) = d.val
    · rw [hd] at hs
      have hb : b = y ∨ b = z := by
        rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr h2
        · exact Or.inl h2
      have hb' : b ∈ cluster (Function.update ω d false) y ∨ b ∈ cluster (Function.update ω d false) z := by
        rcases hb with rfl | rfl
        · exact Or.inl Relation.ReflTransGen.refl
        · exact Or.inr Relation.ReflTransGen.refl
      rcases ih with ih | ih
      · refine Or.inr ⟨?_, hb'⟩
        have ha : a = y ∨ a = z := by
          rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr h1
        rcases ha with rfl | rfl
        · exact Or.inl ih
        · exact Or.inr ih
      · exact Or.inr ⟨ih.1, hb'⟩
    · have hab' : adj (Function.update ω d false) a b := by
        obtain ⟨hne, hb⟩ := hab
        have he : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ d :=
          fun h => hs (congrArg Subtype.val h)
        exact ⟨hne, by simpa [Function.update_of_ne he] using hb⟩
      rcases ih with ih | ih
      · exact Or.inl (ih.tail hab')
      · exact Or.inr ⟨ih.1, ih.2.imp (fun h => h.tail hab') (fun h => h.tail hab')⟩

theorem same_side {ω₀ : Bond → Bool} {b c v p q : Site} (hp : p ∈ cluster ω₀ b)
    (hc : c ∉ cluster ω₀ b) (hv : v ∉ cluster ω₀ b)
    (hc' : c ∈ cluster ω₀ p ∨ c ∈ cluster ω₀ q) (hv' : v ∈ cluster ω₀ p ∨ v ∈ cluster ω₀ q) :
    c ∈ cluster ω₀ q ∧ v ∈ cluster ω₀ q := by
  have hpb : cluster ω₀ p = cluster ω₀ b := cluster_eq_of_mem hp
  refine ⟨hc'.resolve_left fun h => hc (hpb ▸ h), hv'.resolve_left fun h => hv (hpb ▸ h)⟩

theorem connect_of_joined {ω : Bond → Bool} {b c : Site} {d e : Bond}
    (hcb : c ∈ cluster ω b)
    (hcd : c ∉ cluster (Function.update ω d false) b)
    (hin : ∀ u ∈ e.val, u ∈ cluster ω b) {u v : Site} (hu : u ∈ e.val) (hv : v ∈ e.val)
    (huC : u ∈ cluster (Function.update ω d false) b)
    (hvC : v ∉ cluster (Function.update ω d false) b) :
    c ∈ cluster (Function.update (Function.update ω d false) e true) b := by
  set ω₀ := Function.update ω d false with hω₀
  obtain ⟨⟨y, z⟩, hyz⟩ := Quot.exists_rep d.val
  have hdv : d.val = s(y, z) := hyz.symm
  have hc1 := cluster_remove_cases hdv b hcb
  have hv1 := cluster_remove_cases hdv b (hin v hv)
  have hc2 := hc1.resolve_left hcd
  have hv2 := hv1.resolve_left hvC
  have hcv : c ∈ cluster ω₀ v := by
    rcases hc2.1 with hy | hz
    · obtain ⟨h1, h2⟩ := same_side hy hcd hvC hc2.2 hv2.2
      rw [cluster_eq_of_mem h2]; exact h1
    · obtain ⟨h1, h2⟩ := same_side hz hcd hvC hc2.2.symm hv2.2.symm
      rw [cluster_eq_of_mem h2]; exact h1
  have hne : u ≠ v := fun h => hvC (h ▸ huC)
  have hev : e.val = s(u, v) := Sym2.eq_of_ne_mem hne hu hv (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v)
  have hle : ω₀ ≤ Function.update ω₀ e true := le_update_true ω₀ e
  have hadj : adj (Function.update ω₀ e true) u v := by
    refine ⟨hne, ?_⟩
    have : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = e := Subtype.ext hev.symm
    rw [this]; simp
  exact (((cluster_mono hle b huC).tail hadj).trans (cluster_mono hle v hcv))

theorem pivotal_iff {ω : Bond → Bool} {b c : Site} {e d : Bond} (he : ω e = false)
    (hin : ∀ u ∈ e.val, u ∈ cluster ω b) (hdp : d ∈ pivotalBonds ω b c) :
    d ∈ pivotalBonds (Function.update ω e true) b c ↔
      ¬ ∃ u ∈ e.val, ∃ v ∈ e.val, u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b := by
  obtain ⟨hd, hcb, hcd⟩ := hdp
  have hde : d ≠ e := fun h => by rw [h, he] at hd; exact absurd hd (by simp)
  have hcomm : Function.update (Function.update ω e true) d false =
      Function.update (Function.update ω d false) e true := Function.update_comm hde.symm _ _ _
  have h1 : Function.update ω e true d = true := by simpa [Function.update_of_ne hde] using hd
  have h2 : c ∈ cluster (Function.update ω e true) b := cluster_mono (le_update_true ω e) b hcb
  show (_ ∧ _ ∧ _) ↔ _
  rw [hcomm]
  constructor
  · rintro ⟨-, -, hc⟩ ⟨u, hu, v, hv, huC, hvC⟩
    exact hc (connect_of_joined hcb hcd hin hu hv huC hvC)
  · intro hJ
    refine ⟨h1, h2, fun hc => hcd ?_⟩
    refine cluster_update_true_subset ?_ hc
    by_cases hex : ∃ u ∈ e.val, u ∈ cluster (Function.update ω d false) b
    · left
      intro v hv
      by_contra hvC
      obtain ⟨u, hu, huC⟩ := hex
      exact hJ ⟨u, hu, v, hv, huC, hvC⟩
    · right
      intro u hu huC
      exact hex ⟨u, hu, huC⟩

open Classical in
theorem pivotalDist_bridge {ω : Bond → Bool} {b c : Site} {e : Bond} (hcb : c ∈ cluster ω b)
    (he : ω e = false) (hin : ∀ u ∈ e.val, u ∈ cluster ω b) :
    let joined : Set Bond :=
      {d ∈ pivotalBonds ω b c |
        ∃ u ∈ e.val, ∃ v ∈ e.val,
          u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b}
    pivotalDist ω b c = pivotalDist (Function.update ω e true) b c + joined.ncard := by
  intro joined
  have hsub : joined ⊆ pivotalBonds ω b c := fun d hd => hd.1
  have heq : pivotalBonds (Function.update ω e true) b c = pivotalBonds ω b c \ joined := by
    ext d
    constructor
    · intro hd
      have hdp : d ∈ pivotalBonds ω b c := pivotalBonds_antitone (le_update_true ω e) hcb hd
      refine ⟨hdp, fun hj => ?_⟩
      exact (pivotal_iff he hin hdp).1 hd hj.2
    · rintro ⟨hdp, hj⟩
      exact (pivotal_iff he hin hdp).2 fun h => hj ⟨hdp, h⟩
  have := Set.ncard_sdiff_add_ncard_of_subset hsub (pivotalBonds_finite hcb)
  unfold pivotalDist
  rw [heq]
  omega

open Classical in
/-- The first conjunct of the target: the pointwise pivotal-count bridge and Lipschitz bound. -/
theorem first_conjunct (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let joined (ω : Bond → Bool) (b c : Site) (e : Bond) : Set Bond :=
      {d ∈ pivotalBonds ω b c |
        ∃ u ∈ e.val, ∃ v ∈ e.val,
          u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b}
    ∀ (ω : Bond → Bool) (b c : Site) (e : Bond), c ∈ cluster ω b →
      ω e = false → (∀ u ∈ e.val, u ∈ cluster ω b) →
      pivotalDist ω b c =
        pivotalDist (Function.update ω e true) b c + (joined ω b c e).ncard ∧
      |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)| ≤
        (clockDiscreteLip φ).toReal * (joined ω b c e).ncard := by
  intro joined ω b c e hcb he hin
  have h := pivotalDist_bridge hcb he hin
  refine ⟨h, ?_⟩
  have h2 := abs_sub_le_lip φ hφ (pivotalDist (Function.update ω e true) b c) (joined ω b c e).ncard
  rw [← h, abs_sub_comm] at h2
  exact h2

end Bridge

end Auxiliary631
end Z6
