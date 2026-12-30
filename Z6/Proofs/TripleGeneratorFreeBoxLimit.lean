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
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Foundations.Rerooting
import Z6.Evolution.ContactoperatorSelfAdjointAux
import all Z6.Proofs.MixedWindowEarlierRateExceptionAux
public import Z6.Proofs.TripleGeneratorFreeBoxLimitAux

/-! # Triple generator in free boxes -/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary839

private abbrev Row := Set Site → Config → Config → Site → ℝ≥0∞
private noncomputable def rooted (L : ℕ) (y b : ℝ≥0) (r : Row) (D : Set Site) (x : Site) :=
  ∫⁻ p, r D (cut D p.1) (cut D (late p)) x ∂joint L y b

private theorem rooted_recenter (L : ℕ) (y b : ℝ≥0) (r : Row)
    (hr : ∀ z D ω σ x, r (moved z D) (shiftConfig z ω) (shiftConfig z σ) (x+z) = r D ω σ x)
    (D : Finset Site) (x : Site) :
    rooted L y b r D x = rooted L y b r (D.image (· - x)) 0 := by
  let S : Set Site := D.image (· - x)
  have hD : moved x S = (D : Set Site) := by
    change (·+x) '' (↑(D.image (· - x)) : Set Site) = _
    rw [Finset.coe_image,Set.image_image]
    simp
  let e := (shiftConfig x).prodCongr (shiftConfig x)
  have hμ : MeasurePreserving e (joint L y b) (joint L y b) :=
    (measurePreserving_shiftConfig L y x).prod (measurePreserving_shiftConfig L (b-y) x)
  unfold rooted
  rw [← hμ.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun p => ?_
  have he : late (e p) = shiftConfig x (late p) := by
    funext a
    obtain ⟨a,rfl⟩ := (bondTranslate x).surjective a
    change ((shiftConfig x p.1 _ || shiftConfig x p.2 _) = _)
    simp only [shiftConfig_apply_bondTranslate,late]
  change r (↑D) (cut _ (shiftConfig x p.1)) (cut _ (late (e p))) x = r S _ _ 0
  rw [← hD,he,cut_shift,cut_shift]
  simpa only [zero_add] using hr x S (cut S p.1) (cut S (late p)) 0

private def face (L : ℕ) :=
  ∀ R : ℕ, Tendsto (fun n : ℕ => (((cube n).filter fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
    ((cube n).card : ℝ)) atTop (𝓝 0)

private noncomputable def boxAverage (L : ℕ) (y b : ℝ≥0) (r : Row) (N : Option ℕ) : ℝ≥0∞ :=
  match N with
  | none => rooted L y b r univ 0
  | some n => (∑ x ∈ cube n, rooted L y b r (cube n) x) / ((cube n).card : ℝ≥0∞)

private theorem cut_univ (ω : Config) : cut univ ω = ω := by funext e; simp [cut]

private abbrev Converges (q : Option ℕ → ℝ≥0∞) :=
  q none < ⊤ ∧ Tendsto (fun n => q (some n)) atTop (𝓝 (q none))
private abbrev Transfers (L : ℕ) (y b : ℝ≥0) (r : Row) := Converges (boxAverage L y b r) ∧
  Tendsto (fun D : Finset Site => (rooted L y b r D 0).toReal) atTop (𝓝 (rooted L y b r univ 0).toReal)

private theorem row_transfer {L : ℕ} {y b : ℝ≥0} (hyb : y ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hface : face L) (r : Row) (g : Config → ℝ≥0∞) (hgm : Measurable g)
    (hg : ∫⁻ σ, g σ ∂percolationMeasure L b < ⊤)
    (hbound : ∀ D : Set Site, ∀ ω σ, ω ≤ σ → (∀ z, (cluster σ z).Finite) →
      r D (cut D ω) (cut D σ) 0 ≤ g σ)
    (hloc : ∀ ω σ, ω ≤ σ → (∀ z, (cluster σ z).Finite) → ∀ D : Finset Site,
      explored L σ 0 ⊆ (D : Set Site) → r D (cut D ω) (cut D σ) 0 = r univ ω σ 0)
    (hshift : ∀ z D ω σ x, r (moved z D) (shiftConfig z ω) (shiftConfig z σ) (x+z) = r D ω σ x) :
    Transfers L y b r := by
  let f (D : Set Site) := rooted L y b r D 0
  let C := ∫⁻ σ, g σ ∂percolationMeasure L b
  have hm : Measurable late := Auxiliary243.measurable_late
  have hmap : (joint L y b).map late = percolationMeasure L b := Auxiliary59.superposition_law L y b hyb
  have hC (D : Set Site) : f D ≤ C := by
    rw [show C = ∫⁻ p, g (late p) ∂joint L y b by rw [← lintegral_map hgm hm,hmap]]
    refine lintegral_mono_ae ?_
    have ha := ae_of_ae_map (p := fun σ => ∀ z, (cluster σ z).Finite) hm.aemeasurable
      (by rw [hmap]; exact Auxiliary2965.ae_finite_clusters hb)
    filter_upwards [ha] with p hp
    exact hbound D _ _ (fun e => by dsimp only [late]; cases p.1 e <;> simp) hp
  have hfin (D : Set Site) := (hC D).trans_lt hg
  have ht := local_integral_limit hyb hb (fun D ω σ => r D ω σ 0) g hgm hg
    (fun D => hbound D) hloc
  have hl : Tendsto (fun D : Finset Site => f D) atTop (𝓝 (f univ)) := by
    simpa only [f,rooted,cut_univ] using ht
  have htR := box_mean_transfer L (fun D => (f D).toReal) (f univ).toReal C.toReal
    ((ENNReal.tendsto_toReal (hfin univ).ne).comp hl) (fun D => by
      have h1 := ENNReal.toReal_mono hg.ne (hC D)
      have h2 := ENNReal.toReal_mono hg.ne (hC univ)
      exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := f D)],by linarith [ENNReal.toReal_nonneg (a := f univ)]⟩) hface
  have hc (n) : (cube n).Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨fun _ => by simp, fun _ => by simp⟩⟩
  have hav (n) : boxAverage L y b r (some n) =
      (∑ x ∈ cube n, f ((cube n).image (·-x))) / ((cube n).card : ℝ≥0∞) := by
    simp only [boxAverage,f,rooted_recenter L y b r hshift (cube n)]
  refine ⟨⟨hfin univ, (ENNReal.tendsto_toReal_iff (fun n => ?_) (hfin univ).ne).mp ?_⟩,(ENNReal.tendsto_toReal (hfin univ).ne).comp hl⟩
  · rw [hav]
    exact (ENNReal.div_lt_top (ENNReal.sum_ne_top.mpr fun x _ => (hfin _).ne)
      (by exact_mod_cast (hc n).card_pos.ne')).ne
  · simpa only [hav, ENNReal.toReal_div, ENNReal.toReal_sum (fun x _ => (hfin _).ne),
      ENNReal.toReal_natCast] using htR

private abbrev Tuple := Fin 3 → Site
private abbrev Weights := Tuple → Tuple → ℝ≥0∞
private noncomputable abbrev marks (A B : Set Site) (w : Weights) : ℝ≥0∞ :=
  ∑' u : Fin 3 → A, ∑' v : Fin 3 → B, w (fun i => u i) (fun i => v i)

private theorem marks_shift (A B : Set Site) (z : Site) (w w' : Weights)
    (h : ∀ u v, w' (fun i => u i + z) (fun i => v i + z) = w u v) :
    marks (moved z A) (moved z B) w' = marks A B w := by
  let e (X : Set Site) : (Fin 3 → X) ≃ (Fin 3 → moved z X) := (Equiv.refl (Fin 3)).arrowCongr ((Equiv.addRight z).image X)
  unfold marks
  rw [← (e A).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← (e B).tsum_eq]
  exact tsum_congr fun v => h _ _

private abbrev sep (ω : Config) (u : Tuple) := Function.Injective (fun i => cluster ω (u i))
private noncomputable abbrev weight (L : ℕ) (u v : Tuple) :=
  ∏ i, ENNReal.ofReal (interaction L (v i - u i))
private noncomputable abbrev contacts (L : ℕ) (ω : Config) (u v : Tuple) : ℝ≥0∞ :=
  if sep ω u ∧ sep ω v then weight L u v else 0
private noncomputable abbrev hhK (L : ℕ) (m : ℝ) (ω : Config) (A B : Set Site) :=
  cap m A * cap m B * marks A B (contacts L ω)
private noncomputable abbrev volK (L : ℕ) (m : ℝ) (ω : Config) (A B C : Set Site) :=
  mergeRate L A C * (cap m (A ∪ C) - cap m A) * cap m B * marks A B (contacts L ω)
private noncomputable abbrev testedSource (test : Site → Site → Prop) (L : ℕ) (m : ℝ) (ω : Config) (A B C : Set Site) :=
  cap m (A ∪ C) * cap m B * marks (A ∪ C) B (fun u v =>
    ∑' s : C, if u 0 ∈ A ∧ u 1 ∈ A ∧ u 2 ∈ C ∧ sep ω u ∧ sep ω v ∧ test (u 2) s then
      (∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))) * weight L u v else 0)
private noncomputable abbrev sourceK := testedSource (fun _ _ => True)

private theorem sep_congr {ω η : Config} {u : Tuple} (h : ∀ i, cluster ω (u i) = cluster η (u i)) :
    sep ω u ↔ sep η u := by simp only [sep,h]

private theorem contact_congr {L : ℕ} {ω η : Config} {A B : Set Site}
    (h : ∀ z ∈ A ∪ B, cluster ω z = cluster η z) :
    marks A B (contacts L ω) = marks A B (contacts L η) := by
  refine tsum_congr fun u => tsum_congr fun v => ?_
  simp only [contacts,sep_congr (u := fun i => (u i).1) (fun i => h _ (.inl (u i).2)),
    sep_congr (u := fun i => (v i).1) (fun i => h _ (.inr (v i).2))]

private theorem src_congr {L : ℕ} {m : ℝ} {ω η : Config} {A B C : Set Site}
    (h : ∀ z ∈ A ∪ B ∪ C, cluster ω z = cluster η z) :
    sourceK L m ω A B C = sourceK L m η A B C := by
  apply congrArg (cap m (A ∪ C) * cap m B * ·)
  refine tsum_congr fun u => tsum_congr fun v => tsum_congr fun s => ?_
  have hu (i : Fin 3) := h (u i) (show (u i).1 ∈ A ∪ B ∪ C from
    (u i).2.elim (fun ha => Or.inl (Or.inl ha)) Or.inr)
  simp only [sep_congr (u := fun i => (u i).1) hu, sep_congr (u := fun i => (v i).1)
    (fun i => h _ (.inl (.inr (v i).2)))]; split_ifs <;> rfl

private theorem sep_shift (z : Site) (ω : Config) (u : Tuple) :
    sep (shiftConfig z ω) (fun i => u i+z) ↔ sep ω u := by
  simp only [sep,cluster_shiftConfig]
  exact (moved z).injective.of_comp_iff _

private theorem weight_shift (L : ℕ) (z : Site) (u v : Tuple) :
    weight L (fun i => u i+z) (fun i => v i+z) = weight L u v := by simp only [weight,add_sub_add_right_eq_sub]

private theorem contacts_shift (L : ℕ) (z : Site) (ω : Config) (A B : Set Site) :
    marks (moved z A) (moved z B) (contacts L (shiftConfig z ω)) = marks A B (contacts L ω) := by
  apply marks_shift
  intro u v
  simp only [contacts,sep_shift,weight_shift]

private theorem cap_shift (m : ℝ) (z : Site) (A : Set Site) : cap m (moved z A) = cap m A := by
  simp only [cap,moved,Equiv.setCongr_apply,Equiv.coe_addRight,(add_left_injective z).encard_image]

private theorem source_shift (L : ℕ) (m : ℝ) (z : Site) (ω : Config) (A B C : Set Site) :
    sourceK L m (shiftConfig z ω) (moved z A) (moved z B) (moved z C) = sourceK L m ω A B C := by
  have hun : moved z A ∪ moved z C = moved z (A ∪ C) := (Set.image_union ..).symm
  dsimp only [sourceK,testedSource]
  rw [hun,cap_shift,cap_shift]
  congr 1
  apply marks_shift
  intro u v
  let e (X : Set Site) : X ≃ moved z X := (Equiv.addRight z).image X
  rw [← (e C).tsum_eq]
  refine tsum_congr fun s => ?_
  have hmem (x : Site) (X : Set Site) : x+z ∈ moved z X ↔ x ∈ X :=
    (Equiv.addRight z).injective.mem_set_image
  simp only [hmem,sep_shift,weight_shift]
  congr 1
  congr 1
  rw [← (e A).tsum_eq]
  refine tsum_congr fun t => ?_
  change ENNReal.ofReal (interaction L ((s.1 + z) - (t.1 + z))) = _
  rw [add_sub_add_right_eq_sub]

private theorem source_bound_K (L : ℕ) (m : ℝ) (hm : 0 ≤ m) (ω : Config) (A B C : Set Site) :
    sourceK L m ω A B C ≤ (ENNReal.ofReal m * ENNReal.ofReal m) *
      (mergeRate L A C * (mergeRate L A B ^ 2 * mergeRate L C B)) := by
  apply mul_le_mul' (mul_le_mul' (cap_le m hm _) (cap_le m hm _))
  convert source_marks_bound L A B C (fun u v _ => sep ω (fun i => u i) ∧ sep ω (fun i => v i) ∧ True) using 1
  apply tsum_congr; intro u; apply tsum_congr; intro v; apply tsum_congr; intro s
  split_ifs <;> rfl

private noncomputable abbrev pairR (L : ℕ) (m : ℝ) : Row := fun D ω σ x => pairSum D ω σ x (hhK L m)
private noncomputable abbrev volR (L : ℕ) (m : ℝ) : Row := fun D ω σ x => threeSum D ω σ x (volK L m)
private noncomputable abbrev srcR (L : ℕ) (m : ℝ) : Row := fun D ω σ x => threeSum D ω σ x (sourceK L m)

private theorem pairR_shift (L : ℕ) (m : ℝ) (z : Site) (D : Set Site) (ω σ : Config) (x : Site) :
    pairR L m (moved z D) (shiftConfig z ω) (shiftConfig z σ) (x+z) = pairR L m D ω σ x :=
  pair_shift z x D ω σ _ fun A B => by simp only [hhK,cap_shift,contacts_shift]

private theorem contacts_zero (L : ℕ) (ω : Config) (A B : Set Site) (h : mergeRate L A B = 0) :
    marks A B (contacts L ω) = 0 := by
  apply nonpos_iff_eq_zero.mp
  exact (Auxiliary243.tri_le L ω A B).trans (by simp [h])

private theorem pairR_local (L : ℕ) (m : ℝ) (ω σ : Config) (hle : ω ≤ σ) (x : Site)
    (hf : (cluster σ x).Finite) (D : Set Site) (hD : explored L σ x ⊆ D) :
    pairR L m D (cut D ω) (cut D σ) x = pairR L m univ ω σ x :=
  pair_local L ω σ hle x hf D hD (hhK L m)
    (fun η A B h => by simp only [hhK,contacts_zero L η A B h,mul_zero])
    (fun _ _ _ _ h => congrArg (_ * ·) (contact_congr h))

private theorem pairR_majorant {L : ℕ} (hL : 1 ≤ L) (m : ℝ) (hm : 0 ≤ m) (D : Set Site)
    (ω σ : Config) (hf : (cluster σ 0).Finite) :
    pairR L m D ω σ 0 ≤ (ENNReal.ofReal m)^2 * (Auxiliary2965.size (cluster σ 0))^3 := by
  apply pair_bound hL D ω σ hf
  intro A B
  rw [pow_two]
  exact mul_le_mul' (mul_le_mul' (cap_le m hm A) (cap_le m hm B)) (Auxiliary243.tri_le L ω A B)

private theorem moment_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (m : ℝ) (k : ℕ) :
    ∫⁻ σ, (ENNReal.ofReal m)^2 * (Auxiliary2965.size (cluster σ 0))^k ∂percolationMeasure L b < ⊤ := by
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (volumeMoment_lt_top hb k)

private theorem concrete_limits {L : ℕ} (hL : 1 ≤ L) {y b : ℝ≥0} (hyb : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (m : ℝ) (hm : 0 ≤ m) (hface : face L) :
    Transfers L y b (pairR L m) ∧ Transfers L y b (volR L m) ∧ Transfers L y b (srcR L m) := by
  let c := ENNReal.ofReal m ^ 2
  have hsize (σ : Config) (D : Set Site) :
      Auxiliary2965.size (cluster (cut D σ) 0) ≤ Auxiliary2965.size (cluster σ 0) :=
    ENat.toENNReal_le.mpr (Set.encard_le_encard (cluster_mono (cut_le D σ) 0))
  have hfin (σ : Config) (D : Set Site) (hf : ∀ x, (cluster σ x).Finite) :
      (cluster (cut D σ) 0).Finite := (hf 0).subset (cluster_mono (cut_le D σ) 0)
  refine ⟨row_transfer hyb hb hface (pairR L m) _ (measurable_const.mul ((Auxiliary2965.measurable_size 0).pow_const 3))
    (moment_bound hb m 3) ?_ (fun ω σ h hf D hD => pairR_local L m ω σ h 0 (hf 0) D hD)
    (pairR_shift L m), ?_, ?_⟩
  · intro D ω σ _ hf
    exact (pairR_majorant hL m hm D _ _ (hfin σ D hf)).trans
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hsize σ D) _))
  · apply row_transfer hyb hb hface (volR L m) _ (measurable_const.mul ((Auxiliary2965.measurable_size 0).pow_const 4))
      (moment_bound hb m 4)
    · intro D ω σ _ hf
      apply le_trans (volume_bound hL D _ _ (hfin σ D hf) _ c ?_)
        (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hsize σ D) _))
      intro A B C
      calc _ ≤ mergeRate L A C * ENNReal.ofReal m * ENNReal.ofReal m * mergeRate L A B^3 :=
                mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (tsub_le_self.trans (cap_le m hm _)))
                  (cap_le m hm _)) (Auxiliary243.tri_le L _ _ _)
           _ = _ := by dsimp [c]; ring
    · intro ω σ h hf D hD
      apply three_local L ω σ h 0 (hf 0) _ hD (volK L m)
      · intro η A B C ho
        obtain h|h := ho
        · simp only [volK,contacts_zero L η A B h,mul_zero]
        · simp only [volK,h,zero_mul]
      · intro η η' A B C he
        exact congrArg (_ * ·) (contact_congr (fun z hz => he z (.inl hz)))
    · intro z D ω σ x
      apply three_shift z x D ω σ
      intro A B C
      have hu : moved z A ∪ moved z C = moved z (A ∪ C) := (Set.image_union ..).symm
      simp only [volK,hu,cap_shift,contacts_shift]
      rw [show mergeRate L (moved z A) (moved z C) = mergeRate L A C from Auxiliary45.mergeRate_shift L A C z]
  · let k := c * ((cube L).card : ℝ≥0∞)^5
    have hk : k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (by finiteness)
    apply row_transfer hyb hb hface (srcR L m) (fun σ => k * nearMoment L σ)
      (measurable_const.mul (nearMoment_meas L))
    · rw [lintegral_const_mul' _ _ hk]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hk) (nearMoment_fin hb)
    · intro D ω σ _ hf
      let U := (explored_finite L σ 0 hf).toFinset
      have hu : (U : Set Site) = explored L σ 0 := (explored_finite L σ 0 hf).coe_toFinset
      have he : explored L (cut D σ) 0 ⊆ (U : Set Site) := hu ▸ explored_mono L (cut_le D σ) 0
      refine (source_bound hL D _ _ he _ c (fun A B C => ?_)).trans ?_
      · simpa only [c,pow_two] using source_bound_K L m hm (cut D ω) A B C
      · have h := explored_card (L := L) hf
        rw [← hu,Auxiliary2965.size,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe] at h
        exact (mul_le_mul' le_rfl h).trans_eq (mul_assoc ..).symm
    · intro ω σ h hf D hD
      apply three_local L ω σ h 0 (hf 0) _ hD (sourceK L m) _ (fun _ _ _ _ _ h => src_congr h)
      intro η A B C ho
      apply nonpos_iff_eq_zero.mp
      refine (source_bound_K L m hm η A B C).trans ?_
      obtain h|h := ho <;> simp [h]
    · intro z D ω σ x
      exact three_shift z x D ω σ _ (source_shift L m z ω)

private noncomputable abbrev maskedK (L : ℕ) (m : ℝ) (D : Set Site) (ω : Config) (A B : Set Site) :=
  if B ⊆ D then hhK L m ω A B else 0

private theorem mask_pair (L : ℕ) (m : ℝ) (D : Set Site) (ω σ : Config) :
    pairR L m D ω σ 0 = pairSum univ ω σ 0 (maskedK L m D) := by
  apply congrArg (· / Auxiliary2965.size (cluster σ 0))
  refine (tsum_subtype {B | B ∈ clusters σ ∧ B ≠ cluster σ 0 ∧ B ⊆ D} (hhK L m ω (cluster σ 0))).trans (Eq.trans ?_
    (tsum_subtype {B | B ∈ clusters σ ∧ B ≠ cluster σ 0 ∧ B ⊆ univ} (maskedK L m D ω (cluster σ 0))).symm)
  refine tsum_congr fun B => ?_
  by_cases h₁ : B ∈ clusters σ <;> by_cases h₂ : B = cluster σ 0 <;> by_cases h₃ : B ⊆ D <;>
    simp [Set.indicator,maskedK,h₁,h₂,h₃]

private noncomputable abbrev thScore (L : ℕ) (m : ℝ) (D : Set Site) (p : ClockPair) (v : Set Bond) :=
  (pairR L m D (cut D p.1) (cut D (late (p.1,thin p.2 v))) 0).toReal

private theorem thin_cut {V : Finset Site} (D : Set Site) (p : ClockPair) (v : Set Bond) :
    cut V (cut D (late (p.1,thin p.2 (v ∩ ↑(edges V))))) = cut V (cut D (late (p.1,thin p.2 v))) := by
  funext e
  by_cases h : ∀ a ∈ e.1, a ∈ V
  · have he : e ∈ edges V := mem_edges.mpr h
    have eq : thin p.2 (v ∩ ↑(edges V)) e = thin p.2 v e := by
      apply Bool.eq_iff_iff.mpr
      simp only [← mem_openSetEquiv,thin,MeasurableEquiv.apply_symm_apply,Set.mem_inter_iff,Finset.mem_coe,he,and_true]
    simp only [cut,late,eq]
  · simp [cut,h]

private theorem thScore_dep (L : ℕ) (m : ℝ) (D : Set Site) (p : ClockPair) (v : Set Bond) (U : Finset Site)
    (h : explored L (late p) 0 ⊆ U) :
    thScore L m D p (v ∩ ↑(edges U)) = thScore L m D p v := by
  let η (v : Set Bond) := cut D (late (p.1,thin p.2 v))
  have loc (w : Set Bond) : pairR L m D (cut D p.1) (η w) 0 =
      pairSum U (cut U (cut D p.1)) (cut U (η w)) 0 (maskedK L m D) := by
    have hs : η w ≤ late p := (cut_le _ _).trans (fun e => by
      dsimp only [late]; cases p.1 e <;> simp [thin_le p.2 w e])
    have he := (explored_mono L hs 0).trans h
    rw [mask_pair]
    symm
    apply pair_local L _ _ _ 0 (U.finite_toSet.subset ((root_subset_explored L (η w) 0).trans he)) _ he
    · intro ω A B h0
      simp [maskedK,hhK,contacts_zero L ω A B h0]
    · intro ω ω' A B h'
      simp only [maskedK,hhK,contact_congr h']
    · intro e
      simp only [η,cut,late]
      split <;> cases p.1 e <;> simp
  exact congrArg ENNReal.toReal ((loc _).trans ((congrArg (fun σ =>
    pairSum U (cut U (cut D p.1)) σ 0 (maskedK L m D)) (thin_cut D p v)).trans (loc v).symm))

private theorem cut_root (D : Finset Site) (σ : Config) : cluster (cut D σ) 0 ⊆ (insert 0 D : Finset Site) := by
  intro v h
  change Relation.ReflTransGen _ 0 v at h
  induction h with
  | refl => simp
  | @tail a b _ hab _ =>
    obtain ⟨hne,ho⟩ := hab
    simp only [cut] at ho
    split at ho
    case isTrue h => exact Finset.mem_insert_of_mem (h b (Sym2.mem_mk_right ..))
    case isFalse => contradiction

private theorem finite_pair_bound {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) {D : Set Site}
    {ω σ : Config} {U : Finset Site} (h : cluster σ 0 ⊆ ↑U) :
    pairR L m D ω σ 0 ≤ ENNReal.ofReal m ^ 2 * (U.card : ℝ≥0∞)^3 := by
  apply (pairR_majorant hL m hm D ω σ (U.finite_toSet.subset h)).trans
  apply mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le _ 3)
  simpa only [Auxiliary2965.size,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe] using
    ENat.toENNReal_le.mpr (Set.encard_le_encard h)

private theorem score_le {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) {D : Set Site}
    {p : ClockPair} {v : Set Bond} {U : Finset Site} (h : cluster (cut D (late (p.1, thin p.2 v))) 0 ⊆ ↑U) :
    |thScore L m D p v| ≤ m^2 * U.card^3 := by
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  convert ENNReal.toReal_mono (by finiteness) (finite_pair_bound (ω := cut D p.1) hL hm h) using 1
  simp [ENNReal.toReal_mul,ENNReal.toReal_pow,hm]

private theorem thinD (D : Finset Site) (p : ClockPair) (v : Set Bond) :
    cut D (late (p.1,thin p.2 (v ∩ ↑(edges D)))) = cut D (late (p.1,thin p.2 v)) := by
  simpa only [cut_univ] using thin_cut (V := D) univ p v

private theorem hsm (L : ℕ) (m : ℝ) (D : Finset Site) (v : Set Bond) : Measurable (fun p => thScore L m D p v) :=
  (measurable_cut_eval D (fun ω σ => pairR L m D ω σ 0)).ennreal_toReal.comp
    (measurable_fst.prodMk (thin_measurable.comp (measurable_snd.prodMk measurable_const)))

open PercLib.Probability FiniteProfile

private theorem poly_diff (E : Finset Bond) (f : Set Bond → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (polynomial E f) t := (expectation_homogeneous_hasDerivAt t _).differentiableAt

private theorem poly_cont (E : Finset Bond) (f : Set Bond → ℝ) : Continuous (deriv (polynomial E f)) := by
  simp only [funext (fun t => (expectation_homogeneous_hasDerivAt t (fun v : E → Bool =>
    f (Subtype.val '' toSet v))).deriv),expectation,FiniteProfile.weight]
  apply continuous_finsetSum; intro e _; apply continuous_finsetSum; intro v _
  apply continuous_const.mul; apply continuous_finsetProd; intro j _; split <;> fun_prop

private theorem poly_integrals {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Finset Bond) (f : α → Set Bond → ℝ) (hf : ∀ v, Integrable (fun p => f p v) μ) (t : ℝ) :
    polynomial E (fun v => ∫ p, f p v ∂μ) t = (∫ p, polynomial E (f p) t ∂μ) ∧
    deriv (polynomial E (fun v => ∫ p, f p v ∂μ)) t = ∫ p, deriv (polynomial E (f p)) t ∂μ := by
  have hp (g : α → (E → Bool) → ℝ) (hg : ∀ v, Integrable (fun p => g p v) μ) :
      expectation (fun _ => t) (fun v => ∫ p, g p v ∂μ) = ∫ p, expectation (fun _ => t) (g p) ∂μ := by
    simp only [expectation,integral_finsetSum _ (fun v _ => (hg v).mul_const (FiniteProfile.weight (fun _ => t) v)),
      integral_mul_const]
  refine ⟨hp _ (fun v => hf _),?_⟩
  simp only [(expectation_homogeneous_hasDerivAt t _).deriv]
  let F (p : α) (v : E → Bool) := f p (Subtype.val '' toSet v)
  have hg (e : E) (v) : Integrable (fun p => difference e (F p) v) μ := (hf _).sub (hf _)
  have hi (e : E) : Integrable (fun p => expectation (fun _ => t) (difference e (F p))) μ :=
    integrable_finsetSum _ fun v _ => (hg e v).mul_const _
  rw [integral_finsetSum _ (fun e _ => hi e)]
  apply Finset.sum_congr rfl
  intro e _
  rw [← hp _ (hg e)]
  exact congrArg (expectation _) (funext fun v => (integral_sub (hf _) (hf _)).symm)

local instance (L : ℕ) (y t : ℝ≥0) : IsProbabilityMeasure (joint L y t) := by unfold joint; infer_instance

private theorem root_finite {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) (y t : ℝ≥0) (D : Finset Site) :
    rooted L y t (pairR L m) D 0 < ⊤ := by
  apply (lintegral_mono fun p => finite_pair_bound (D := (D : Set Site)) (ω := cut D p.1) hL hm
    (cut_root D (late p))).trans_lt
  rw [lintegral_const,measure_univ,mul_one]; finiteness

private theorem thin_integral {L : ℕ} {y c t : ℝ≥0} {q : unitInterval}
    (hq : thresh L (↑(c-y : ℝ≥0)) * q = thresh L (↑(t-y : ℝ≥0))) (f : ClockPair → ℝ)
    (hi : Integrable f (joint L y t)) :
    ∫ p, f p ∂joint L y t = ∫ p, ∫ v, f (p.1,thin p.2 v) ∂prodBernoulli (fun _ : Bond => q) ∂joint L y c := by
  have h := thin_joint L y c t q hq
  calc _ = ∫ z, f (z.1.1,thin z.1.2 z.2) ∂(joint L y c).prod (prodBernoulli fun _ : Bond => q) := by
         rw [← h.map_eq] at hi ⊢; exact integral_map h.measurable.aemeasurable hi.aestronglyMeasurable
       _ = _ := integral_prod _ (h.integrable_comp_of_integrable hi)

private theorem integrable_score {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) (y c : ℝ≥0) (D : Finset Site) (v : Set Bond) :
    Integrable (fun p => thScore L m D p v) (joint L y c) :=
  (integrable_const _).mono' (hsm L m D v).aestronglyMeasurable (ae_of_all _ fun _ => score_le hL hm (cut_root D _))

private theorem root_poly {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) (y c t : ℝ≥0) (q : unitInterval)
    (hq : thresh L (↑(c-y : ℝ≥0)) * q = thresh L (↑(t-y : ℝ≥0))) (D : Finset Site) :
    (rooted L y t (pairR L m) D 0).toReal =
      polynomial (edges D) (fun v => ∫ p, thScore L m D p v ∂joint L y c) q := by
  let f (p : ClockPair) := pairR L m D (cut D p.1) (cut D (late p)) 0
  have hf : Measurable f := measurable_cut_eval D (fun ω σ => pairR L m D ω σ 0)
  have hf' : ∫⁻ p, f p ∂joint L y t < ⊤ := root_finite hL hm y t D
  calc _ = ∫ p, (f p).toReal ∂joint L y t := (integral_toReal hf.aemeasurable (ae_lt_top hf hf'.ne)).symm
       _ = _ := ?_
  rw [thin_integral hq _ (integrable_toReal_of_lintegral_ne_top hf.aemeasurable hf'.ne),
    (poly_integrals _ _ _ (integrable_score hL hm y c D) _).1]
  apply integral_congr_ae
  filter_upwards with p
  exact (polynomial_eq _ _ q fun v => congrArg (fun σ => (pairR L m D (cut D p.1) σ 0).toReal) (thinD D p v)).symm

private theorem congr_deriv {E V : Finset Bond} {f g : Set Bond → ℝ}
    (h : EqOn (polynomial E f) (polynomial V g) unitInterval) {t : ℝ} (ht : t ∈ unitInterval) :
    deriv (polynomial E f) t = deriv (polynomial V g) t := by
  have hs := uniqueDiffOn_Icc_zero_one t ht
  rw [← (poly_diff E f t).derivWithin hs, ← (poly_diff V g t).derivWithin hs]
  exact derivWithin_congr h (h ht)
private noncomputable abbrev polyMean (L : ℕ) (y c : ℝ≥0) (m : ℝ) (D : Finset Site) :=
  polynomial (edges D) (fun v => ∫ p, thScore L m D p v ∂joint L y c)

private theorem master_limit {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) {y c : ℝ≥0}
    (hyc : y ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L) (q : unitInterval) :
    ∃ d M : ℝ, (∀ D, |deriv (polyMean L y c m D) q - d| ≤ M) ∧
      Tendsto (fun z : Finset Site × ℝ => deriv (polyMean L y c m z.1) z.2)
        (atTop ×ˢ 𝓝[unitInterval] (q : ℝ)) (𝓝 d) := by
  let μ := joint L y c
  let W (p : ClockPair) := 2*m^2 * (cube L).card^5 * (nearMoment L (late p)).toReal
  let P (D : Finset Site) (p : ClockPair) := polynomial (edges D) (thScore L m D p)
  let U (p : ClockPair) : Finset Site := if h : (explored L (late p) 0).Finite then h.toFinset else ∅
  let Q (p : ClockPair) := polynomial (edges (U p)) (thScore L m univ p)
  have hmp : MeasurePreserving late μ (percolationMeasure L c) :=
    ⟨Auxiliary243.measurable_late,Auxiliary59.superposition_law L y c hyc⟩
  have hi : Integrable W μ := (hmp.integrable_comp_of_integrable
    (integrable_toReal_of_lintegral_ne_top (nearMoment_meas L).aemeasurable (nearMoment_fin hc).ne)).const_mul _
  have good : ∀ᵐ p ∂μ, (∀ x, (cluster (late p) x).Finite) ∧ nearMoment L (late p) < ⊤ :=
    hmp.quasiMeasurePreserving.ae ((Auxiliary2965.ae_finite_clusters hc).and (ae_lt_top (nearMoment_meas L) (nearMoment_fin hc).ne))
  have hU {p : ClockPair} (h : ∀ x, (cluster (late p) x).Finite) : (U p : Set Site) = explored L (late p) 0 := by
    simp [U,explored_finite L (late p) 0 h]
  have cutDep (D : Finset Site) (p : ClockPair) (v : Set Bond) : thScore L m D p (v ∩ (edges D : Set Bond)) = thScore L m D p v :=
    congrArg (fun σ => (pairR L m D (cut D p.1) σ 0).toReal) (thinD D p v)
  have hpoly (p : ClockPair) (V : Finset Site) (D : Finset Site)
      (hV : explored L (late p) 0 ⊆ V) (t : unitInterval) :
      P D p t = polynomial (edges V) (thScore L m D p) t :=
    (polynomial_eq _ _ t (cutDep D p)).trans (polynomial_eq _ _ t (fun v => thScore_dep L m D p v V hV)).symm
  have sub (p : ClockPair) (v : Set Bond) : late (p.1,thin p.2 v) ≤ late p := fun e => by
    dsimp only [late]; cases p.1 e <;> simp [thin_le p.2 v e]
  have hbd (D : Finset Site) (t : unitInterval) : ∀ᵐ p ∂μ, |deriv (P D p) t| ≤ W p := by
    filter_upwards [good] with p hp
    have he := (hU hp.1).ge
    rw [congr_deriv (fun s hs => hpoly p (U p) D he ⟨s,hs⟩) t.2]
    have hcard : ((U p).card : ℝ)^5 ≤ (cube L).card^5 * (nearMoment L (late p)).toReal := by
      have hh := ENNReal.toReal_mono (b := ((cube L).card : ℝ≥0∞)^5 * nearMoment L (late p))
        (ENNReal.mul_ne_top (by finiteness) hp.2.ne) (explored_card hp.1)
      rw [← hU hp.1] at hh
      simpa only [Auxiliary2965.size,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
        ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast] using hh
    calc _ ≤ (edges (U p)).card * (2*(m^2 * (U p).card^3)) := polynomial_bound _ _ t _ (fun v =>
            score_le hL hm ((cluster_mono ((cut_le _ _).trans (sub p v)) 0).trans
              ((root_subset_explored L (late p) 0).trans he)))
         _ ≤ ((U p).card : ℝ)^2 * (2*(m^2 * (U p).card^3)) := by
           apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)))
           simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr (card_edges (U p))
         _ = 2*m^2 * ((U p).card : ℝ)^5 := by ring
         _ ≤ W p := (mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 2*m^2)).trans_eq (mul_assoc ..).symm
  have hid (D : Finset Site) (t : ℝ) : deriv (polyMean L y c m D) t = ∫ p, deriv (P D p) t ∂μ :=
    (poly_integrals _ _ _ (integrable_score hL hm y c D) t).2
  let d := ∫ p, deriv (Q p) q ∂μ
  refine ⟨d,(∫ p, W p ∂μ)+|d|,fun D => ?_,?_⟩
  · rw [hid]; exact (abs_sub _ _).trans (add_le_add (norm_integral_le_of_norm_le (f := fun p => deriv (P D p) q) hi (hbd D q)) le_rfl)
  simp only [hid]
  refine tendsto_integral_filter_of_dominated_convergence W ?_ ?_ hi ?_
  · exact Eventually.of_forall fun z => by
      simp only [P,(expectation_homogeneous_hasDerivAt _ _).deriv,expectation,difference]
      exact (Finset.measurable_fun_sum _ fun e _ => Finset.measurable_fun_sum _ fun v _ =>
        ((hsm L m z.1 _).sub (hsm L m z.1 _)).mul_const _).aestronglyMeasurable
  · filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with z hz using hbd z.1 ⟨z.2,hz⟩
  · filter_upwards [good] with p hp
    have he := (hU hp.1).ge
    apply ((poly_cont (edges (U p)) (thScore L m univ p)).continuousAt.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds)).congr'
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (U p)),tendsto_snd.eventually self_mem_nhdsWithin] with z hz ht
    apply congr_deriv _ ht
    intro s hs
    change polynomial (edges (U p)) (thScore L m univ p) s = P z.1 p s
    refine Eq.trans ?_ (hpoly p (U p) z.1 he ⟨s,hs⟩).symm
    apply congrArg (fun f => polynomial (edges (U p)) f s)
    funext v
    simp only [thScore,cut_univ]
    symm
    apply congrArg ENNReal.toReal
    apply pairR_local
    · intro e; dsimp only [late]; cases p.1 e <;> simp
    · exact (hp.1 0).subset (cluster_mono (sub p v) 0)
    · exact ((explored_mono L (sub p v) 0).trans he).trans hz

private abbrev Grad (f : Option ℕ → ℝ → ℝ) (y b : ℝ≥0) :=
  DifferentiableWithinAt ℝ (f none) (Ici (y : ℝ)) b ∧
  Tendsto (fun n => derivWithin (f (some n)) (Ici (y : ℝ)) b) atTop
    (𝓝 (derivWithin (f none) (Ici (y : ℝ)) b))

private theorem average_grad {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) {y b : ℝ≥0}
    (hyb : y ≤ b) (hf : face L) (g : Finset Site → ℝ) (d M : ℝ) (hlim : Tendsto g atTop (𝓝 d))
    (hM : ∀ D, |g D - d| ≤ M) (hg : ∀ D : Finset Site,
      HasDerivWithinAt (fun t : ℝ => (rooted L y t.toNNReal (pairR L m) D 0).toReal) (g D) (Ici (y : ℝ)) b)
    (hroot : HasDerivWithinAt (fun t : ℝ => (rooted L y t.toNNReal (pairR L m) univ 0).toReal) d (Ici (y : ℝ)) b) :
    Grad (fun N t => (boxAverage L y t.toNNReal (pairR L m) N).toReal) y b := by
  let D (n : ℕ) (x : Site) := (cube n).image (· - x)
  let r (A : Finset Site) (t : ℝ) := (rooted L y t.toNNReal (pairR L m) A 0).toReal
  have hav (n : ℕ) (t : ℝ) : (boxAverage L y t.toNNReal (pairR L m) (some n)).toReal =
      (∑ x ∈ cube n, r (D n x) t) / (cube n).card := by
    simp only [boxAverage,rooted_recenter L y t.toNNReal (pairR L m) (pairR_shift L m) (cube n),
      ENNReal.toReal_div,ENNReal.toReal_natCast]
    exact congrArg (· / ((cube n).card : ℝ)) (ENNReal.toReal_sum (fun x _ => (root_finite hL hm y t.toNNReal (D n x)).ne))
  have hu := uniqueDiffOn_Ici (y : ℝ) (b : ℝ) (show (y : ℝ) ≤ b from hyb)
  have hbox (n : ℕ) : derivWithin (fun t : ℝ => (boxAverage L y t.toNNReal (pairR L m) (some n)).toReal) (Ici (y : ℝ)) b =
      (∑ x ∈ cube n, g (D n x)) / (cube n).card :=
    (((HasDerivWithinAt.fun_sum (A := fun x => r (D n x)) (u := cube n) (fun x _ =>
      hg (D n x))).div_const ((cube n).card : ℝ)).congr (fun t _ => hav n t) (hav n b)).derivWithin hu
  refine ⟨hroot.differentiableWithinAt,?_⟩
  change Tendsto _ _ (𝓝 (derivWithin (fun t : ℝ => (rooted L y t.toNNReal (pairR L m) univ 0).toReal) _ _))
  simpa only [hbox,hroot.derivWithin hu] using box_mean_transfer L g d M hlim hM hf

private theorem rooted_gradient_transfer {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m)
    {y b c : ℝ≥0} (hyb : y ≤ b) (hc : (c : ℝ≥0∞) < criticalIntensity L) (hf : face L)
    (g : Finset Site → ℝ → ℝ) (v M : ℝ) (hM : ∀ D, |g D b - v| ≤ M) :
    let S := Icc (y : ℝ) c
    let r (D : Set Site) (t : ℝ) := (rooted L y t.toNNReal (pairR L m) D 0).toReal
    (b : ℝ) ∈ S → S ∈ 𝓝[Ici (y : ℝ)] (b : ℝ) →
    (∀ (D : Finset Site) t, t ∈ S → HasDerivWithinAt (r D) (g D t) S t) →
    Tendsto (fun z : Finset Site × ℝ => g z.1 z.2) (atTop ×ˢ 𝓝[S] (b : ℝ)) (𝓝 v) →
    Grad (fun N t => (boxAverage L y t.toNNReal (pairR L m) N).toReal) y b := by
  intro S r hbS hS hg hprod
  have hroot : HasDerivWithinAt (r univ) v (Ici (y : ℝ)) b := by
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ hS
    apply Auxiliary836.derivative_limit S (convex_Icc ..) _ hbS (fun D : Finset Site => r D) g _ _ hg _ hprod
    intro t ht
    have h0 := Real.coe_toNNReal _ (y.coe_nonneg.trans ht.1)
    have hyt : y ≤ t.toNNReal := by change (y : ℝ) ≤ (t.toNNReal : ℝ); rw [h0]; exact ht.1
    have htc : t.toNNReal ≤ c := by change (t.toNNReal : ℝ) ≤ c; rw [h0]; exact ht.2
    exact (concrete_limits hL hyt ((ENNReal.coe_le_coe.mpr htc).trans_lt hc) m hm hf).1.2
  refine average_grad hL hm hyb hf (fun A => g A b) v M ?_ hM (fun D => (hg D b hbS).mono_of_mem_nhdsWithin hS) hroot
  · have hh : Tendsto (fun D : Finset Site => (D,(b : ℝ))) atTop (atTop ×ˢ 𝓝[S] (b : ℝ)) :=
      tendsto_id.prodMk (tendsto_const_nhdsWithin hbS)
    exact hprod.comp hh
private theorem gradient {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) {y b : ℝ≥0} (hyb : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hf : face L) :
    Grad (fun N t => (boxAverage L y t.toNNReal (pairR L m) N).toReal) y b := by
  obtain ⟨c,hbc,hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hyb' : (y : ℝ) ≤ b := hyb
  let S := Icc (y : ℝ) c
  have hbS : (b : ℝ) ∈ S := ⟨hyb',hbc'.le⟩
  have hS : S ∈ 𝓝[Ici (y : ℝ)] (b : ℝ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hbc'))
  obtain ⟨q,w,hq,hw,hqS⟩ := parameter_curve hL y c (hyb'.trans_lt hbc')
  let r (D : Set Site) (t : ℝ) := (rooted L y t.toNNReal (pairR L m) D 0).toReal
  let g (D : Finset Site) (t : ℝ) := deriv (polyMean L y c m D) (q t) * w t
  have hg (D : Finset Site) (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt (r D) (g D t) S t := by
    have eq (s : ℝ) (hs : s ∈ S) : r D s = polyMean L y c m D (q s) :=
      root_poly hL hm y c s.toNNReal ⟨q s,(hqS s hs).1⟩ (hqS s hs).2 D
    exact (((poly_diff _ _ _).hasDerivAt.comp t (hq t)).hasDerivWithinAt).congr eq (eq t ht)
  obtain ⟨d,M,hM,hl⟩ := master_limit hL hm (y := y) (c := c) (hyb.trans (by exact_mod_cast hbc'.le)) hc ⟨q b,(hqS b hbS).1⟩
  have hprod : Tendsto (fun z : Finset Site × ℝ => g z.1 z.2)
      (atTop ×ˢ 𝓝[S] (b : ℝ)) (𝓝 (d*w b)) := by
    have hQt : Tendsto q (𝓝[S] (b : ℝ)) (𝓝[unitInterval] (q b)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hq b).continuousAt.continuousWithinAt,(Filter.Eventually.mono self_mem_nhdsWithin fun t ht => (hqS t ht).1)⟩
    exact (hl.comp (tendsto_fst.prodMk (hQt.comp tendsto_snd))).mul (hw.continuousAt.continuousWithinAt.tendsto.comp tendsto_snd)
  apply rooted_gradient_transfer hL hm hyb hc hf g (d*w b) (M*|w b|) _ hbS hS hg hprod
  intro A
  simpa only [g,← sub_mul,abs_mul] using mul_le_mul_of_nonneg_right (hM A) (abs_nonneg (w b))

end Z6.Auxiliary839

namespace Z6
open Auxiliary839

/-- The three positive generator terms and the derivative pass to their corresponding lattice values. -/
theorem triple_generator_free_box_limit_of_inputs
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_ : 1 ≤ L) (β₂ : ℝ≥0) (_ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let box (n : ℕ) := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))
          let restrictCfg (N : Option ℕ) (ω : Bond → Bool) (e : Bond) :=
            match N with
            | none => ω e
            | some n => if ∀ a ∈ e.1, a ∈ box n then ω e else false
          let present (N : Option ℕ) (A : Set (Fin 6 → ℤ)) :=
            ∀ n, N = some n → A ⊆ (box n : Set (Fin 6 → ℤ))
          let bracket (N : Option ℕ) (b : ℝ≥0)
              (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            let atRoot (x : Fin 6 → ℤ) :=
              ∫⁻ p, let ω := restrictCfg N p.1
                    let σ := restrictCfg N (late p)
                    let A := cluster σ x
                    (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters σ ∧ B ≠ A ∧ present N B},
                      F ω σ A B) / (A.encard : ℝ≥0∞) ∂joint b
            match N with
            | none => atRoot 0
            | some n => (∑ x ∈ box n, atRoot x) / ((box n).card : ℝ≥0∞)
          let cap (A : Set (Fin 6 → ℤ)) := ENNReal.ofReal
            (M₀ * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / M₀)))
          let HH (N : Option ℕ) (b : ℝ≥0) := bracket N b (fun ω _ A B => cap A * cap B * triples ω A B)
          let volTerm (N : Option ℕ) (b : ℝ≥0) := bracket N b (fun ω σ A B =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧ present N C},
              mergeRate L A C * (cap (A ∪ C.1) - cap A) * cap B * triples ω A B)
          let sourceTerm (N : Option ℕ) (b : ℝ≥0) (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop) :=
            open Classical in
            6 * bracket N b (fun ω σ A B =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧ present N C},
                cap (A ∪ C.1) * cap B *
                  ∑' u : Fin 3 → (A ∪ C.1 : Set (Fin 6 → ℤ)),
                  ∑' v : Fin 3 → B, ∑' s : C.1,
                    if (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C.1 ∧
                        Function.Injective (fun i => cluster ω (u i)) ∧
                        Function.Injective (fun i => cluster ω (v i)) ∧ test σ (u 2) s then
                      (∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))) *
                        ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1))
                    else 0)
          ∀ b ∈ Set.Icc βy β,
            let J := Set.Ici (βy : ℝ)
            let H (N : Option ℕ) (t : ℝ) := (HH N t.toNNReal).toReal
            let S (N : Option ℕ) := sourceTerm N b (fun _ _ _ => True)
            HH none b < ⊤ ∧ volTerm none b < ⊤ ∧ S none < ⊤ ∧
            Tendsto (fun n => HH (some n) b) atTop (𝓝 (HH none b)) ∧
            Tendsto (fun n => volTerm (some n) b) atTop (𝓝 (volTerm none b)) ∧
            Tendsto (fun n => S (some n)) atTop (𝓝 (S none)) ∧
            DifferentiableWithinAt ℝ (H none) J b ∧
            Tendsto (fun n => derivWithin (H (some n)) J b) atTop
              (𝓝 (derivWithin (H none) J b)) ∧
            ((∀ n : ℕ, derivWithin (H (some n)) J b ≤
                2 * (volTerm (some n) b).toReal + (S (some n)).toReal) →
              derivWithin (H none) J b ≤ 2 * (volTerm none b).toReal + (S none).toReal) := by
  have _ := hδ -- The transfer is local on the subcritical interval.
  obtain ⟨_,_,L₁,hstop⟩ := h_stopped_normalized_volume_moments 2 δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max 1 L₁,?_⟩
  intro L hLL T hhist β hβ ht₀ ht d κ ι₀ κM x y M₀ βy _ _ law join triples box restrictCfg present bracket cap HH volTerm sourceTerm b hwin J H S
  have hL := (le_max_left 1 L₁).trans hLL
  have h₂ := (hstop L ((le_max_right 1 L₁).trans hLL) T hhist β hβ ht₀ ht 2 (by decide) le_rfl).1
  rw [volumeMoment_two] at h₂
  obtain ⟨_,_,C,hC⟩ := (h_subcritical_uniform_integrability L hL β hβ).1
  have hχ := ((hC β le_rfl).1.trans_lt (ENNReal.ofReal_lt_top (r := C))).ne
  have hpos := zero_lt_one.trans_le (one_le_susceptibility L β)
  have hz : 0 < zetaReal L β := by
    rw [zetaReal,Real.toNNReal_coe,chiReal_coe]
    exact div_pos (ENNReal.toReal_pos (hpos.trans_le (susceptibility_le_volumeSecondMoment L β)).ne' h₂.ne)
      (ENNReal.toReal_pos hpos.ne' hχ)
  have hb := (ENNReal.coe_le_coe.mpr hwin.2).trans_lt hβ
  have hf : face L := (h_box_truncation L).2.1
  have hm : 0 ≤ M₀ := by
    apply mul_nonneg hz.le (Real.rpow_nonneg _ _)
    dsimp only [d,flowLambda,continuumC4,flowS,xiSqReal,chiReal]; positivity
  let dom : Option ℕ → Set Site := fun N => N.elim univ (fun n => ↑(cube n))
  have er : restrictCfg = fun N => cut (dom N) := by
    funext N ω
    cases N with
    | none => exact (cut_univ ω).symm
    | some n => rfl
  have ep : present = fun N B => B ⊆ dom N := by
    funext N B
    cases N <;> simp [present,dom,box,cube]
  have hH (N : Option ℕ) (t : ℝ≥0) : HH N t = boxAverage L βy t (pairR L M₀) N := by
    dsimp only [HH,bracket]
    rw [er,ep]
    cases N <;> rfl
  have hV (N : Option ℕ) : volTerm N b = boxAverage L βy b (volR L M₀) N := by
    dsimp only [volTerm,bracket]
    rw [er,ep]
    cases N <;> rfl
  have hS (N : Option ℕ) : S N = 6 * boxAverage L βy b (srcR L M₀) N := by
    dsimp only [S,sourceTerm,bracket]
    rw [er,ep]
    cases N <;> rfl
  obtain ⟨⟨ha,_⟩,⟨hv,_⟩,⟨hs,_⟩⟩ := concrete_limits hL hwin.1 hb M₀ hm hf
  have hvc : Converges (fun N => volTerm N b) := by
    simpa only [Converges,hV] using hv
  have hsc : Converges S := by
    constructor
    · exact (hS none).symm ▸ ENNReal.mul_lt_top (by norm_num) hs.1
    · simp only [hS]; exact ENNReal.Tendsto.const_mul hs.2 (Or.inr (by norm_num))
  have hd : DifferentiableWithinAt ℝ (H none) J b ∧
      Tendsto (fun n => derivWithin (H (some n)) J b) atTop (𝓝 (derivWithin (H none) J b)) := by
    simpa only [Grad,H,J,hH] using gradient hL hm hwin.1 hb hf
  exact ⟨hH none b ▸ ha.1,hvc.1,hsc.1,by simpa only [hH] using ha.2,hvc.2,hsc.2,hd.1,hd.2,
    pass_generator_inequality (D := fun N => derivWithin (H N) J b) (V := fun N => volTerm N b) hvc.1 hsc.1 hd.2 hvc.2 hsc.2⟩

end Z6
