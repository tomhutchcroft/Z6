module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux5

/-!
# The opening sum of the box bracket

Opening a closed bond of the box bracket either changes only the clock of an internal bond (`ℐ`),
switches a bridge between the two contacts (`a_β μ(Nφ)`, by `P(ω) J_e = a_β P(ω^e)`), or appends a
cluster to one side of the seed (`-𝒟₊`, re-indexed by the independence of the bonds touching the
seed and the others).
-/

open MeasureTheory
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open Z6.TreeWitnesses (Site)
open PercLib.Probability.FiniteProfile

/-! ### Pair form and the three opening types -/

open Classical in
/-- The connected-pair term of the labelled observable. -/
def Qt (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ)
    (ω : Bond → Bool) (b c : Site) : ℂ :=
  if c ∈ cluster ω b then ψ (pivotalDist ω b c) * gF L box Pf (boxCl box ω b) f b c else 0

theorem sum_rootObs_labObs (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ)
    (f : Site → ℂ) (ψ : ℕ → ℂ) (η : boxBonds box → Bool) :
    ∑ r ∈ box, rootObs (labObs L box Pf f ψ) r (ext box η) =
      ∑ b ∈ box, ∑ c ∈ box, Qt L box Pf f ψ (ext box η) b c :=
  sum_rootObs_pair box η (fun ω F b c => ψ (pivotalDist ω b c) * gF L box Pf F f b c)

open Classical in
/-- Opening an internal bond: only the clock changes. -/
def Tint (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (ω : Bond → Bool) (e : Bond) (b c : Site) : ℂ :=
  if c ∈ cluster ω b ∧ (∀ z ∈ e.1, z ∈ cluster ω b) then
    (ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c)) *
      gF L box Pf (boxCl box ω b) f b c else 0

open Classical in
/-- Opening a bond on one side: the seed is enlarged. -/
def Tdl (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (ω : Bond → Bool) (e : Bond) (b c : Site) : ℂ :=
  if c ∈ cluster ω b ∧ ¬ (∀ z ∈ e.1, z ∈ cluster ω b) then
    ψ (pivotalDist ω b c) * (gF L box Pf (boxCl box (Function.update ω e true) b) f b c -
      gF L box Pf (boxCl box ω b) f b c) else 0

open Classical in
/-- Opening a bond between the two contacts: a new connected pair. -/
def Tcr (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (ω : Bond → Bool) (e : Bond) (b c : Site) : ℂ :=
  if c ∉ cluster ω b ∧ c ∈ cluster (Function.update ω e true) b then
    ψ (pivotalDist (Function.update ω e true) b c) *
      gF L box Pf (boxCl box (Function.update ω e true) b) f b c else 0

/-- The change of a connected-pair term under one opening splits into the three types. -/
theorem Qt_diff (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (ω : Bond → Bool) (e : Bond) (b c : Site) :
    Qt L box Pf f ψ (Function.update ω e true) b c - Qt L box Pf f ψ ω b c =
      Tint L box Pf f ψ ω e b c + Tdl L box Pf f ψ ω e b c + Tcr L box Pf f ψ ω e b c := by
  have hle := le_update_true ω e
  unfold Qt Tint Tdl Tcr
  by_cases hc : c ∈ cluster ω b
  · have hc' : c ∈ cluster (Function.update ω e true) b := cluster_mono hle b hc
    have hcr : ¬ (c ∉ cluster ω b ∧ c ∈ cluster (Function.update ω e true) b) :=
      fun h => h.1 hc
    by_cases hint : ∀ z ∈ e.1, z ∈ cluster ω b
    · have hCl := boxCl_congr (box := box) (cluster_update_of_mem hint b)
      have hdl : ¬ (c ∈ cluster ω b ∧ ¬ ∀ z ∈ e.1, z ∈ cluster ω b) := fun h => h.2 hint
      have hin : c ∈ cluster ω b ∧ ∀ z ∈ e.1, z ∈ cluster ω b := ⟨hc, hint⟩
      rw [itT hc', itT hc, itT hin, itF hdl, itF hcr, hCl]
      ring
    · have hin : ¬ (c ∈ cluster ω b ∧ ∀ z ∈ e.1, z ∈ cluster ω b) := fun h => hint h.2
      have hdl : c ∈ cluster ω b ∧ ¬ ∀ z ∈ e.1, z ∈ cluster ω b := ⟨hc, hint⟩
      by_cases he : ω e = true
      · have hω : Function.update ω e true = ω := by
          rw [← he]
          exact Function.update_eq_self e ω
        rw [itT hc', itT hc, itF hin, itT hdl, itF hcr, hω]
        ring
      · have he' : ω e = false := by simpa using he
        obtain ⟨u, v, huv⟩ := exists_mk e
        have hint' : ¬ (u ∈ cluster ω b ∧ v ∈ cluster ω b) := by
          rintro ⟨hu, hv⟩
          apply hint
          intro z hz
          rw [huv] at hz
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hu
          · exact hv
        have hpd : pivotalDist (Function.update ω e true) b c = pivotalDist ω b c := by
          unfold pivotalDist
          rw [pivotalBonds_update_eq huv he' hc hint']
        rw [itT hc', itT hc, itF hin, itT hdl, itF hcr, hpd]
        ring
  · have hin : ¬ (c ∈ cluster ω b ∧ ∀ z ∈ e.1, z ∈ cluster ω b) := fun h => hc h.1
    have hdl : ¬ (c ∈ cluster ω b ∧ ¬ ∀ z ∈ e.1, z ∈ cluster ω b) := fun h => hc h.1
    rw [itF hc, itF hin, itF hdl]
    by_cases hc2 : c ∈ cluster (Function.update ω e true) b
    · have hcr : c ∉ cluster ω b ∧ c ∈ cluster (Function.update ω e true) b := ⟨hc, hc2⟩
      rw [itT hc2, itT hcr]
      ring
    · have hcr : ¬ (c ∉ cluster ω b ∧ c ∈ cluster (Function.update ω e true) b) :=
        fun h => hc2 h.2
      rw [itF hc2, itF hcr]
      ring

open Classical in
/-- Internal openings give the clock term `ℐ`. -/
theorem sum_Tint (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (η : boxBonds box → Bool) {b : Site} (hb : b ∈ box) (c : Site) :
    ∑ e : boxBonds box, (bondRate L e.1 : ℂ) * Tint L box Pf f ψ (ext box η) e.1 b c =
      if c ∈ cluster (ext box η) b then
        (∑ e ∈ (TreeWitnesses.toBonds (boxCl box (ext box η) b).sym2).filter
            (fun e => ext box η e = false),
          (bondRate L e : ℂ) * (ψ (pivotalDist (Function.update (ext box η) e true) b c) -
            ψ (pivotalDist (ext box η) b c))) *
          gF L box Pf (boxCl box (ext box η) b) f b c
      else 0 := by
  classical
  set ω := ext box η
  refine (Finset.sum_coe_sort (boxBonds box)
    (fun e : Bond => (bondRate L e : ℂ) * Tint L box Pf f ψ ω e b c)).trans ?_
  by_cases hc : c ∈ cluster ω b
  · rw [itT hc]
    set K := boxCl box ω b
    have hK : (K : Set Site) = cluster ω b := coe_boxCl η hb
    have hmem : ∀ e : Bond, (∀ z ∈ e.1, z ∈ cluster ω b) ↔
        e ∈ TreeWitnesses.toBonds K.sym2 := by
      intro e
      rw [TreeWitnesses.mem_toBonds, Finset.mem_sym2_iff]
      simp only [← hK, Finset.mem_coe]
    have hsub : TreeWitnesses.toBonds K.sym2 ⊆ boxBonds box := by
      intro e he
      rw [mem_boxBonds]
      intro u hu
      have := (hmem e).2 he u hu
      exact cluster_ext_subset η hb this
    rw [← Finset.sum_subset hsub (fun e _ heT => by
      simp [Tint, hc, (hmem e).not.2 heT])]
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e heT => ?_
    have hint := (hmem e).2 heT
    rw [Tint, itT (⟨hc, hint⟩ : c ∈ cluster ω b ∧ ∀ z ∈ e.1, z ∈ cluster ω b)]
    by_cases he : ω e = false
    · rw [itT he]
      ring
    · have he' : ω e = true := by simpa using he
      have hω : Function.update ω e true = ω := by
        rw [← he']
        exact Function.update_eq_self e ω
      simp [he, hω]
  · rw [itF hc]
    exact Finset.sum_eq_zero fun e _ => by simp [Tint, hc]

open Classical in
/-- Bridge openings, switched: `∑_η P(η) J_e T_cr = a_β ∑_η P(η) 1⟨e pivotal⟩ ψ(N) g`. -/
theorem sum_Tcr (L : ℕ) (box : Finset Site) {β : ℝ≥0} (hβ : 0 < β)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) (e : boxBonds box) (b c : Site) :
    ∑ η, (weight (prof L box β) η : ℂ) *
        ((bondRate L e.1 : ℂ) * Tcr L box Pf f ψ (ext box η) e.1 b c) =
      (switchingFactor L β : ℂ) * ∑ η, (weight (prof L box β) η : ℂ) *
        (if e.1 ∈ pivotalBonds (ext box η) b c then
          ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) b) f b c
        else 0) := by
  classical
  set Z : (boxBonds box → Bool) → ℂ := fun η =>
    if e.1 ∈ pivotalBonds (ext box η) b c then
      ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) b) f b c
    else 0 with hZ
  have h1 : ∀ η, Tcr L box Pf f ψ (ext box η) e.1 b c =
      if η e = false then Z (force e true η) else 0 := by
    intro η
    rw [hZ]
    dsimp only
    rw [ext_force_true]
    cases hη : η e
    · have hω : ext box η e.1 = false := by rw [ext_val, hη]
      simp only [Tcr, pivotalBonds, Set.mem_ofPred_eq, update_update_self_false hω,
        Function.update_self, true_and, ite_true]
      congr 1
      exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    · have hω : Function.update (ext box η) e.1 true = ext box η := by
        have h' : ext box η e.1 = true := by rw [ext_val, hη]
        rw [← h']
        exact Function.update_eq_self _ _
      simp [Tcr, hω]
  have h2 : ∀ η, Z η = if η e = true then Z η else 0 := by
    intro η
    cases hη : η e
    · simp only [hZ, Bool.false_eq_true, ite_false]
      rw [itF ?_]
      intro h
      have := h.1
      rw [ext_val, hη] at this
      exact Bool.false_ne_true this
    · simp
  simp_rw [h1]
  rw [switch_sum L box hβ e Z]
  congr 1
  exact Finset.sum_congr rfl fun η _ => by rw [← h2]

open Classical in
/-- Summing the pivotal indicator over the box bonds gives the clock. -/
theorem sum_pivotal_Qt (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ)
    (f : Site → ℂ) (ψ : ℕ → ℂ) (η : boxBonds box → Bool) (b c : Site) :
    ∑ e : boxBonds box, (if e.1 ∈ pivotalBonds (ext box η) b c then
        ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) b) f b c else 0) =
      Qt L box Pf f (fun N => (N : ℂ) * ψ N) (ext box η) b c := by
  classical
  have h1 : ∀ e : boxBonds box, (if e.1 ∈ pivotalBonds (ext box η) b c then
      ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) b) f b c else 0) =
      (if e.1 ∈ pivotalBonds (ext box η) b c then (1 : ℂ) else 0) *
        (ψ (pivotalDist (ext box η) b c) * gF L box Pf (boxCl box (ext box η) b) f b c) :=
    fun e => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.sum_mul, ← pivotalDist_eq_sum]
  unfold Qt
  split_ifs with hc
  · ring
  · have h0 : pivotalBonds (ext box η) b c = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he => hc he.2.1
    simp [pivotalDist, h0]

/-! ### Appending a cluster to one side -/

/-- The appended-cluster sum of the seed `K`. -/
def Yd (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ω : Bond → Bool) (K : Finset Site) (b c : Site) : ℂ :=
  ∑ a ∈ K, ∑ a' ∈ box \ K, (interaction L (a' - a) : ℂ) *
    (gF L box Pf (K ∪ boxCl box ω a') f b c - gF L box Pf K f b c)

open Classical in
/-- Bonds leaving the seed, as ordered pairs (inside, outside). -/
theorem sum_bonds_cross (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ)
    (f : Site → ℂ) (η : boxBonds box → Bool) {b : Site} (hb : b ∈ box) (c : Site) :
    ∑ e ∈ boxBonds box, (bondRate L e : ℂ) *
        (if ¬ ∀ z ∈ e.1, z ∈ cluster (ext box η) b then
          gF L box Pf (boxCl box (Function.update (ext box η) e true) b) f b c -
            gF L box Pf (boxCl box (ext box η) b) f b c else 0) =
      Yd L box Pf f (ext box η) (boxCl box (ext box η) b) b c := by
  set ω := ext box η
  set K := boxCl box ω b with hKdef
  have hK : (K : Set Site) = cluster ω b := coe_boxCl η hb
  have hmK : ∀ z, z ∈ K ↔ z ∈ cluster ω b := fun z => by
    rw [← hK, Finset.mem_coe]
  have hKbox : K ⊆ box := Finset.filter_subset _ _
  have hne : ∀ p ∈ K ×ˢ (box \ K), p.1 ≠ p.2 := by
    intro p hp h
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact (Finset.mem_sdiff.1 h2).2 (h ▸ h1)
  have hval : ∀ p (hp : p ∈ K ×ˢ (box \ K)),
      (interaction L (p.2 - p.1) : ℂ) *
          (gF L box Pf (K ∪ boxCl box ω p.2) f b c - gF L box Pf K f b c) =
        (bondRate L ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (hne p hp)⟩ : ℂ) *
          (if ¬ ∀ z ∈ s(p.1, p.2), z ∈ cluster ω b then
            gF L box Pf (boxCl box (Function.update ω
              ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (hne p hp)⟩ true) b) f b c -
              gF L box Pf K f b c else 0) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have hp2 : p.2 ∉ cluster ω b := fun h => (Finset.mem_sdiff.1 h2).2 ((hmK _).2 h)
    have hp1 : p.1 ∈ cluster ω b := (hmK _).1 h1
    have hnint : ¬ ∀ z ∈ s(p.1, p.2), z ∈ cluster ω b :=
      fun h => hp2 (h _ (Sym2.mem_mk_right _ _))
    have hcl := cluster_update_true
      (e := ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (hne p hp)⟩) (ω := ω) (u := p.1)
      (v := p.2) (x := b) rfl hp1
    have hCl := boxCl_union (box := box) hcl
    rw [itT hnint, hCl]
    rfl
  rw [Yd, ← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero
    (fun p hp _ => (⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (hne p hp)⟩ : Bond)) ?_ ?_ ?_ ?_
  · intro p hp _
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [mem_boxBonds]
    intro u hu
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    · exact hKbox h1
    · exact (Finset.mem_sdiff.1 h2).1
  · intro p hp _ q hq _ hpq
    have hs : s(p.1, p.2) = s(q.1, q.2) := congrArg Subtype.val hpq
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp1) (Finset.mem_sdiff.1 hq2).2
  · intro e he hne'
    obtain ⟨u, v, huv⟩ := exists_mk e
    have hbox := mem_boxBonds.1 he
    have hu : u ∈ box := hbox u (huv ▸ Sym2.mem_mk_left u v)
    have hv : v ∈ box := hbox v (huv ▸ Sym2.mem_mk_right u v)
    have found : ∀ p (hp : p ∈ K ×ˢ (box \ K)), e.1 = s(p.1, p.2) →
        ∃ a, ∃ (h₁ : a ∈ K ×ˢ (box \ K)), ∃ _ : (interaction L (a.2 - a.1) : ℂ) *
          (gF L box Pf (K ∪ boxCl box ω a.2) f b c - gF L box Pf K f b c) ≠ 0,
          (⟨s(a.1, a.2), Sym2.mk_isDiag_iff.not.mpr (hne a h₁)⟩ : Bond) = e := by
      intro p hp hpe
      have hb' : (⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr (hne p hp)⟩ : Bond) = e :=
        Subtype.ext hpe.symm
      refine ⟨p, hp, ?_, hb'⟩
      rw [hval p hp, hb', ← hpe]
      exact hne'
    by_cases hu' : u ∈ cluster ω b
    · by_cases hv' : v ∈ cluster ω b
      · exfalso
        apply hne'
        have hint : ∀ z ∈ e.1, z ∈ cluster ω b := by
          intro z hz
          rw [huv] at hz
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hu'
          · exact hv'
        rw [itF (not_not.2 hint), mul_zero]
      · exact found (u, v) (Finset.mem_product.2 ⟨(hmK u).2 hu',
          Finset.mem_sdiff.2 ⟨hv, fun h => hv' ((hmK v).1 h)⟩⟩) huv
    · by_cases hv' : v ∈ cluster ω b
      · exact found (v, u) (Finset.mem_product.2 ⟨(hmK v).2 hv',
          Finset.mem_sdiff.2 ⟨hu, fun h => hu' ((hmK u).1 h)⟩⟩) (huv.trans Sym2.eq_swap)
      · exfalso
        apply hne'
        have hCl := boxCl_congr (box := box) (cluster_update_true_of_not huv hu' hv')
        rw [hCl, sub_self]
        simp
  · intro p hp _
    exact hval p hp

open Classical in
/-- One-side openings: the seed is enlarged by the cluster across a leaving bond. -/
theorem sum_Tdl (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (η : boxBonds box → Bool) {b : Site} (hb : b ∈ box) (c : Site) :
    ∑ e : boxBonds box, (bondRate L e.1 : ℂ) * Tdl L box Pf f ψ (ext box η) e.1 b c =
      if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) *
          Yd L box Pf f (ext box η) (boxCl box (ext box η) b) b c
      else 0 := by
  refine (Finset.sum_coe_sort (boxBonds box)
    (fun e : Bond => (bondRate L e : ℂ) * Tdl L box Pf f ψ (ext box η) e b c)).trans ?_
  by_cases hc : c ∈ cluster (ext box η) b
  · rw [itT hc, ← sum_bonds_cross L box Pf f η hb c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold Tdl
    by_cases h : ∀ z ∈ e.1, z ∈ cluster (ext box η) b
    · rw [itF (show ¬ (c ∈ cluster (ext box η) b ∧ ¬ ∀ z ∈ e.1, z ∈ cluster (ext box η) b) from
        fun h' => h'.2 h), itF (not_not.2 h)]
      ring
    · rw [itT (show c ∈ cluster (ext box η) b ∧ ¬ ∀ z ∈ e.1, z ∈ cluster (ext box η) b from
        ⟨hc, h⟩), itT h]
      ring
  · rw [itF hc]
    refine Finset.sum_eq_zero fun e _ => ?_
    unfold Tdl
    rw [itF (show ¬ (c ∈ cluster (ext box η) b ∧ ¬ ∀ z ∈ e.1, z ∈ cluster (ext box η) b) from
      fun h' => hc h'.1), mul_zero]

open Classical in
/-- Off the seed `K`, the appended-cluster sum is minus the domain loss of `K`. -/
theorem Yd_closeAt (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (η' : boxBonds box → Bool) (K : Finset Site) (b c : Site) :
    Yd L box Pf f (closeAt K (ext box η')) K b c =
      -∑ C ∈ box.powerset.filter
          (fun C : Finset Site => (C : Set Site) ∈ clustersOff K (ext box η')),
        ((mergeRate L (K : Set Site) (C : Set Site)).toReal : ℂ) *
          (gF L box Pf K f b c - gF L box Pf (K ∪ C) f b c) := by
  have hsubbox : ∀ x ∈ box, cluster (closeAt K (ext box η')) x ⊆ box := fun x hx =>
    (cluster_mono (closeAt_le K _) x).trans (cluster_ext_subset η' hx)
  have hcoe : ∀ x ∈ box, (boxCl box (closeAt K (ext box η')) x : Set Site) =
      cluster (closeAt K (ext box η')) x := fun x hx => coe_boxCl_of_subset (hsubbox x hx)
  have himg : (box \ K).image (boxCl box (closeAt K (ext box η'))) = box.powerset.filter
      (fun C : Finset Site => (C : Set Site) ∈ clustersOff K (ext box η')) := by
    ext C
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    simp only [Finset.mem_sdiff, clustersOff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, hxK⟩, rfl⟩
      exact ⟨Finset.filter_subset _ _, x, hxK, hcoe x hx⟩
    · rintro ⟨hCb, x, hxK, hCx⟩
      have hxC : x ∈ C := by
        rw [← Finset.mem_coe, hCx]
        exact mem_cluster_self _ x
      have hx : x ∈ box := hCb hxC
      exact ⟨x, ⟨hx, hxK⟩, Finset.coe_injective ((hcoe x hx).trans hCx.symm)⟩
  have hfib : ∀ x ∈ box \ K, (box \ K).filter (fun a' =>
      boxCl box (closeAt K (ext box η')) a' = boxCl box (closeAt K (ext box η')) x) =
        boxCl box (closeAt K (ext box η')) x := by
    intro x hx
    obtain ⟨_, hxK⟩ := Finset.mem_sdiff.1 hx
    ext a'
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨ha', _⟩, h⟩
      exact (boxCl_eq_iff _ ha').1 h
    · intro h
      have h' := h
      unfold boxCl at h'
      have ha' : a' ∈ box := (Finset.mem_filter.1 h').1
      have hcl : a' ∈ cluster (closeAt K (ext box η')) x := (Finset.mem_filter.1 h').2
      exact ⟨⟨ha', cluster_closeAt_subset hxK hcl⟩, (boxCl_eq_iff _ ha').2 h⟩
  unfold Yd
  rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to
    (g := boxCl box (closeAt K (ext box η')))
    (t := (box \ K).image (boxCl box (closeAt K (ext box η'))))
    (fun x hx => Finset.mem_image_of_mem _ hx), ← himg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
  rw [Finset.sum_congr rfl (fun a' ha' => by rw [(Finset.mem_filter.1 ha').2]), hfib x hx,
    mergeRate_toReal]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

open Classical in
/-- The domain-loss deficit of the seed `F`. -/
def Dl (L : ℕ) (box : Finset Site) (Ef : ((Bond → Bool) → ℂ) → ℂ)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (F : Finset Site) (b c : Site) : ℂ :=
  Ef fun ω' => ∑ C ∈ box.powerset.filter
      (fun C : Finset Site => (C : Set Site) ∈ clustersOff F ω'),
    ((mergeRate L (F : Set Site) (C : Set Site)).toReal : ℂ) *
      (gF L box Pf F f b c - gF L box Pf (F ∪ C) f b c)

/-- Box configurations agreeing on the bonds touching `K` agree there as configurations. -/
theorem ext_agree {box : Finset Site} {η1 η2 : boxBonds box → Bool} {K : Finset Site}
    (h : ∀ e : boxBonds box, (∃ z ∈ K, z ∈ e.1.1) → η1 e = η2 e) :
    ∀ e : Bond, (∃ z ∈ (K : Set Site), z ∈ e.1) → ext box η1 e = ext box η2 e := by
  intro e he
  by_cases hb : e ∈ boxBonds box
  · simp only [ext, hb, ↓reduceDIte]
    exact h ⟨e, hb⟩ he
  · simp [ext, hb]

theorem cl_agree {box : Finset Site} {η1 η2 : boxBonds box → Bool} {K : Finset Site} {b : Site}
    (hb : b ∈ box)
    (hag : ∀ e : Bond, (∃ z ∈ (K : Set Site), z ∈ e.1) → ext box η1 e = ext box η2 e)
    (h1 : boxCl box (ext box η1) b = K) :
    boxCl box (ext box η2) b = K ∧ cluster (ext box η2) b = cluster (ext box η1) b ∧
      ∀ c, pivotalDist (ext box η2) b c = pivotalDist (ext box η1) b c := by
  have hsub : cluster (ext box η1) b ⊆ (K : Set Site) := by
    rw [← h1, coe_boxCl η1 hb]
  have hcl := cluster_eq_of_agree hag hsub
  exact ⟨(boxCl_congr hcl).trans h1, hcl, fun c => pivotalDist_eq_of_agree hag hsub⟩

open Classical in
/-- The pivotal weight of the event that the seed is `K`. -/
def Fk (box : Finset Site) (ψ : ℕ → ℂ) (K : Finset Site) (b c : Site)
    (η : boxBonds box → Bool) : ℂ :=
  if boxCl box (ext box η) b = K ∧ c ∈ cluster (ext box η) b then
    ψ (pivotalDist (ext box η) b c) else 0

open Classical in
theorem ite_eq_sum_Fk (box : Finset Site) (ψ : ℕ → ℂ) (b c : Site) (η : boxBonds box → Bool)
    (X : Finset Site → ℂ) :
    (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) * X (boxCl box (ext box η) b) else 0) =
      ∑ K ∈ box.powerset, Fk box ψ K b c η * X K := by
  have hmem : boxCl box (ext box η) b ∈ box.powerset :=
    Finset.mem_powerset.2 (Finset.filter_subset _ _)
  rw [Finset.sum_eq_single_of_mem _ hmem (fun K _ hK => by
    unfold Fk
    rw [itF (show ¬ (boxCl box (ext box η) b = K ∧ c ∈ cluster (ext box η) b) from
      fun h => hK h.1.symm), zero_mul])]
  unfold Fk
  by_cases hc : c ∈ cluster (ext box η) b
  · rw [itT hc, itT (show boxCl box (ext box η) b = boxCl box (ext box η) b ∧
      c ∈ cluster (ext box η) b from ⟨rfl, hc⟩)]
  · rw [itF hc, itF (show ¬ (boxCl box (ext box η) b = boxCl box (ext box η) b ∧
      c ∈ cluster (ext box η) b) from fun h => hc h.2), zero_mul]

open Classical in
theorem Fk_Yd (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) {b : Site} (hb : b ∈ box) (c : Site) (K : Finset Site)
    (η : boxBonds box → Bool) :
    Fk box ψ K b c η * Yd L box Pf f (ext box η) K b c =
      Fk box ψ K b c η * Yd L box Pf f (closeAt K (ext box η)) K b c := by
  by_cases h : boxCl box (ext box η) b = K ∧ c ∈ cluster (ext box η) b
  · have hK : cluster (ext box η) b = (K : Set Site) := by
      rw [← h.1, coe_boxCl η hb]
    have hY : Yd L box Pf f (ext box η) K b c = Yd L box Pf f (closeAt K (ext box η)) K b c := by
      unfold Yd
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' ha' => ?_
      rw [boxCl_congr (cluster_closeAt_eq hK (Finset.mem_sdiff.1 ha').2)]
    rw [hY]
  · have h0 : Fk box ψ K b c η = 0 := by
      unfold Fk
      exact itF h _ _
    rw [h0, zero_mul, zero_mul]

open Classical in
theorem Fk_agree (box : Finset Site) (ψ : ℕ → ℂ) {b : Site} (hb : b ∈ box) (c : Site)
    (K : Finset Site) (η1 η2 : boxBonds box → Bool)
    (hη : ∀ e : boxBonds box, (∃ z ∈ K, z ∈ e.1.1) → η1 e = η2 e) :
    Fk box ψ K b c η1 = Fk box ψ K b c η2 := by
  have hag := ext_agree hη
  unfold Fk
  by_cases h1 : boxCl box (ext box η1) b = K
  · obtain ⟨h2, hcl, hpd⟩ := cl_agree hb hag h1
    rw [h1, h2, hcl, hpd c]
  · have h2 : boxCl box (ext box η2) b ≠ K := fun h2 =>
      h1 (cl_agree hb (fun e he => (hag e he).symm) h2).1
    rw [itF (show ¬ (boxCl box (ext box η1) b = K ∧ c ∈ cluster (ext box η1) b) from
      fun h => h1 h.1), itF (show ¬ (boxCl box (ext box η2) b = K ∧
      c ∈ cluster (ext box η2) b) from fun h => h2 h.1)]

theorem closeAt_ext_agree (box : Finset Site) (K : Finset Site) (η1 η2 : boxBonds box → Bool)
    (hη : ∀ e : boxBonds box, ¬ (∃ z ∈ K, z ∈ e.1.1) → η1 e = η2 e) :
    closeAt K (ext box η1) = closeAt K (ext box η2) := by
  funext e
  by_cases ht : ∃ a ∈ K, a ∈ e.1
  · rw [closeAt_of_touch ht, closeAt_of_touch ht]
  · rw [closeAt_of_not ht, closeAt_of_not ht]
    by_cases hb' : e ∈ boxBonds box
    · simp only [ext, hb', ↓reduceDIte]
      exact hη ⟨e, hb'⟩ ht
    · simp [ext, hb']

open Classical in
theorem sum_Fk_Yd (L : ℕ) (box : Finset Site) (t : ℝ) (Pf : Set (Bond → Bool) → ℝ)
    (f : Site → ℂ) (ψ : ℕ → ℂ) {b : Site} (hb : b ∈ box) (c : Site) (K : Finset Site) :
    ∑ η, (weight (prof L box t) η : ℂ) * (Fk box ψ K b c η * Yd L box Pf f (ext box η) K b c) =
      ∑ η, (weight (prof L box t) η : ℂ) *
        (Fk box ψ K b c η * -Dl L box (Ex L box t) Pf f K b c) := by
  rw [Finset.sum_congr rfl (fun η _ => by rw [Fk_Yd L box Pf f ψ hb c K η]),
    sum_indepC (fun e : boxBonds box => ∃ z ∈ K, z ∈ e.1.1) (prof L box t)
      (Fk box ψ K b c) (fun η => Yd L box Pf f (closeAt K (ext box η)) K b c)
      (Fk_agree box ψ hb c K)
      (fun η1 η2 hη => by rw [closeAt_ext_agree box K η1 η2 hη])]
  have hD : ∑ η, (weight (prof L box t) η : ℂ) * Yd L box Pf f (closeAt K (ext box η)) K b c =
      -Dl L box (Ex L box t) Pf f K b c := by
    unfold Dl Ex
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Yd_closeAt, mul_neg]
  rw [hD, Finset.sum_mul]
  exact Finset.sum_congr rfl fun η _ => by ring

open Classical in
/-- Re-indexing the appended clusters by the independence of the bonds touching the seed. -/
theorem markov_Yd (L : ℕ) (box : Finset Site) (t : ℝ) (Pf : Set (Bond → Bool) → ℝ)
    (f : Site → ℂ) (ψ : ℕ → ℂ) {b : Site} (hb : b ∈ box) (c : Site) :
    ∑ η, (weight (prof L box t) η : ℂ) * (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) *
          Yd L box Pf f (ext box η) (boxCl box (ext box η) b) b c else 0) =
      ∑ η, (weight (prof L box t) η : ℂ) * (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) *
          -Dl L box (Ex L box t) Pf f (boxCl box (ext box η) b) b c else 0) := by
  have h1 : ∀ η : boxBonds box → Bool, (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) *
          Yd L box Pf f (ext box η) (boxCl box (ext box η) b) b c else 0) =
      ∑ K ∈ box.powerset, Fk box ψ K b c η * Yd L box Pf f (ext box η) K b c :=
    fun η => ite_eq_sum_Fk box ψ b c η (fun K => Yd L box Pf f (ext box η) K b c)
  have h2 : ∀ η : boxBonds box → Bool, (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) *
          -Dl L box (Ex L box t) Pf f (boxCl box (ext box η) b) b c else 0) =
      ∑ K ∈ box.powerset, Fk box ψ K b c η * -Dl L box (Ex L box t) Pf f K b c :=
    fun η => ite_eq_sum_Fk box ψ b c η (fun K => -Dl L box (Ex L box t) Pf f K b c)
  calc _ = ∑ η, ∑ K ∈ box.powerset, (weight (prof L box t) η : ℂ) *
          (Fk box ψ K b c η * Yd L box Pf f (ext box η) K b c) :=
        Finset.sum_congr rfl fun η _ => by rw [h1 η, Finset.mul_sum]
    _ = ∑ K ∈ box.powerset, ∑ η, (weight (prof L box t) η : ℂ) *
          (Fk box ψ K b c η * Yd L box Pf f (ext box η) K b c) := Finset.sum_comm
    _ = ∑ K ∈ box.powerset, ∑ η, (weight (prof L box t) η : ℂ) *
          (Fk box ψ K b c η * -Dl L box (Ex L box t) Pf f K b c) :=
        Finset.sum_congr rfl fun K _ => sum_Fk_Yd L box t Pf f ψ hb c K
    _ = ∑ η, ∑ K ∈ box.powerset, (weight (prof L box t) η : ℂ) *
          (Fk box ψ K b c η * -Dl L box (Ex L box t) Pf f K b c) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun η _ => by rw [h2 η, Finset.mul_sum]

/-- The opening sum of the outer average (first summand of `dmu`). -/
def openSum (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
  (box.card : ℂ)⁻¹ * ∑ r ∈ box, ∑ η, (weight (prof L box t) η : ℂ) *
    ∑ e, (bondRate L e.1 : ℂ) *
      (rootObs (labObs L box (PR L box t) f ψ) r (ext box (force e true η)) -
        rootObs (labObs L box (PR L box t) f ψ) r (ext box η))

theorem dmu_eq (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) :
    dmu L box t f ψ = openSum L box t f ψ + (box.card : ℂ)⁻¹ * ∑ r ∈ box, ∑ η,
      (weight (prof L box t) η : ℂ) *
        rootObs (labObs' L box (PR L box t) (PR' L box t) f ψ) r (ext box η) := by
  unfold dmu openSum
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun η _ => by ring

/-- The internal-opening term `ℐ` with an abstract law. -/
def internalF (L : ℕ) (box : Finset Site) (Ef : ((Bond → Bool) → ℂ) → ℂ)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
  bracketF box Ef fun ω F => ∑ b ∈ F, ∑ c ∈ F,
    (∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
      (bondRate L e : ℂ) *
        (ψ (pivotalDist (Function.update ω e true) b c) - ψ (pivotalDist ω b c))) *
      gF L box Pf F f b c

/-- The domain-loss term `𝒟₊` with an abstract law. -/
def domainLossF (L : ℕ) (box : Finset Site) (Ef : ((Bond → Bool) → ℂ) → ℂ)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) : ℂ :=
  bracketF box Ef fun ω F => ∑ b ∈ F, ∑ c ∈ F, ψ (pivotalDist ω b c) * Dl L box Ef Pf f F b c

theorem swap3 (box : Finset Site) (w : (boxBonds box → Bool) → ℂ)
    (X : (boxBonds box → Bool) → Site → Site → ℂ) :
    ∑ η, w η * ∑ b ∈ box, ∑ c ∈ box, X η b c = ∑ b ∈ box, ∑ c ∈ box, ∑ η, w η * X η b c := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

open Classical in
theorem bracket_pair (L : ℕ) (box : Finset Site) (t : ℝ)
    (X : (Bond → Bool) → Finset Site → Site → Site → ℂ) :
    bracketF box (Ex L box t) (fun ω F => ∑ b ∈ F, ∑ c ∈ F, X ω F b c) =
      (box.card : ℂ)⁻¹ * ∑ b ∈ box, ∑ c ∈ box, ∑ η, (weight (prof L box t) η : ℂ) *
        (if c ∈ cluster (ext box η) b then X (ext box η) (boxCl box (ext box η) b) b c
          else 0) := by
  unfold bracketF Ex
  rw [Finset.sum_comm, ← swap3]
  congr 1
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.mul_sum, sum_rootObs_pair]

theorem open_eta (L : ℕ) (box : Finset Site) (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ)
    (ψ : ℕ → ℂ) (η : boxBonds box → Bool) :
    ∑ r ∈ box, ∑ e, (bondRate L e.1 : ℂ) *
      (rootObs (labObs L box Pf f ψ) r (ext box (force e true η)) -
        rootObs (labObs L box Pf f ψ) r (ext box η)) =
      ∑ b ∈ box, ∑ c ∈ box, ∑ e : boxBonds box, (bondRate L e.1 : ℂ) *
        (Tint L box Pf f ψ (ext box η) e.1 b c + Tdl L box Pf f ψ (ext box η) e.1 b c +
          Tcr L box Pf f ψ (ext box η) e.1 b c) := by
  rw [Finset.sum_comm]
  have h : ∀ e : boxBonds box, ∑ r ∈ box, (bondRate L e.1 : ℂ) *
      (rootObs (labObs L box Pf f ψ) r (ext box (force e true η)) -
        rootObs (labObs L box Pf f ψ) r (ext box η)) =
      ∑ b ∈ box, ∑ c ∈ box, (bondRate L e.1 : ℂ) *
        (Tint L box Pf f ψ (ext box η) e.1 b c + Tdl L box Pf f ψ (ext box η) e.1 b c +
          Tcr L box Pf f ψ (ext box η) e.1 b c) := by
    intro e
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_rootObs_labObs, sum_rootObs_labObs,
      ext_force_true, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [Qt_diff]
  rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

open Classical in
theorem neg_ite_Dl (L : ℕ) (box : Finset Site) (Ef : ((Bond → Bool) → ℂ) → ℂ)
    (Pf : Set (Bond → Bool) → ℝ) (f : Site → ℂ) (ψ : ℕ → ℂ) (b c : Site)
    (η : boxBonds box → Bool) :
    (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) * -Dl L box Ef Pf f (boxCl box (ext box η) b) b c
        else 0) =
      -(if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) * Dl L box Ef Pf f (boxCl box (ext box η) b) b c
        else 0) := by
  by_cases hc : c ∈ cluster (ext box η) b
  · rw [itT hc, itT hc, mul_neg]
  · rw [itF hc, itF hc, neg_zero]

open Classical in
/-- The opening sum is the internal opening, plus `a_β μ(Nψ)`, minus the domain loss. -/
theorem open_sum_identity (L : ℕ) (box : Finset Site) {β : ℝ≥0} (hβ : 0 < β) (f : Site → ℂ)
    (ψ : ℕ → ℂ) :
    openSum L box β f ψ =
      internalF L box (Ex L box β) (PR L box β) f ψ +
        (switchingFactor L β : ℂ) *
          bracketF box (Ex L box β) (labObs L box (PR L box β) f (fun N => (N : ℂ) * ψ N)) -
        domainLossF L box (Ex L box β) (PR L box β) f ψ := by
  set Pf := PR L box β with hPf
  have hL : openSum L box β f ψ = (box.card : ℂ)⁻¹ * ∑ b ∈ box, ∑ c ∈ box, ∑ η,
      (weight (prof L box β) η : ℂ) * ∑ e : boxBonds box, (bondRate L e.1 : ℂ) *
        (Tint L box Pf f ψ (ext box η) e.1 b c + Tdl L box Pf f ψ (ext box η) e.1 b c +
          Tcr L box Pf f ψ (ext box η) e.1 b c) := by
    unfold openSum
    rw [Finset.sum_comm, ← swap3]
    congr 1
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← Finset.mul_sum, open_eta]
  have hM : bracketF box (Ex L box β) (labObs L box Pf f (fun N => (N : ℂ) * ψ N)) =
      (box.card : ℂ)⁻¹ * ∑ b ∈ box, ∑ c ∈ box, ∑ η, (weight (prof L box β) η : ℂ) *
        Qt L box Pf f (fun N => (N : ℂ) * ψ N) (ext box η) b c := by
    unfold bracketF Ex
    rw [Finset.sum_comm, ← swap3]
    congr 1
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← Finset.mul_sum, sum_rootObs_labObs]
  unfold internalF domainLossF
  rw [hL, hM, bracket_pair, bracket_pair, mul_left_comm (switchingFactor L β : ℂ), ← mul_add,
    ← mul_sub]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsplit : ∀ η : boxBonds box → Bool, (weight (prof L box β) η : ℂ) *
      ∑ e : boxBonds box, (bondRate L e.1 : ℂ) *
        (Tint L box Pf f ψ (ext box η) e.1 b c + Tdl L box Pf f ψ (ext box η) e.1 b c +
          Tcr L box Pf f ψ (ext box η) e.1 b c) =
      (weight (prof L box β) η : ℂ) * (if c ∈ cluster (ext box η) b then
        (∑ e ∈ (TreeWitnesses.toBonds (boxCl box (ext box η) b).sym2).filter
            (fun e => ext box η e = false),
          (bondRate L e : ℂ) * (ψ (pivotalDist (Function.update (ext box η) e true) b c) -
            ψ (pivotalDist (ext box η) b c))) *
          gF L box Pf (boxCl box (ext box η) b) f b c else 0) +
      (weight (prof L box β) η : ℂ) * (if c ∈ cluster (ext box η) b then
        ψ (pivotalDist (ext box η) b c) *
          Yd L box Pf f (ext box η) (boxCl box (ext box η) b) b c else 0) +
      ∑ e : boxBonds box, (weight (prof L box β) η : ℂ) *
        ((bondRate L e.1 : ℂ) * Tcr L box Pf f ψ (ext box η) e.1 b c) := by
    intro η
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← sum_Tint L box Pf f ψ η hb c, ← sum_Tdl L box Pf f ψ η hb c, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun η _ => hsplit η, Finset.sum_add_distrib,
    Finset.sum_add_distrib, markov_Yd L box β Pf f ψ hb c, Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ)]
  rw [Finset.sum_congr rfl fun e _ => sum_Tcr L box hβ Pf f ψ e b c, ← Finset.mul_sum,
    Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pivotal_Qt, neg_ite_Dl, mul_neg, Finset.sum_neg_distrib]
  ring

end Auxiliary2576
end Z6
