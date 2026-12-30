module

public import Mathlib
public import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux6
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.ClockPairBridgeRemainderSeedSwitchAux

/-!
# The forward map is injective

Given the cluster at position zero, the two outer contacts and the chosen cut subset, the seed
pieces, the chosen interior bonds and the interior contact labels are unique, by the pivotal
subset bijection.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

open Auxiliary2986.SeedSwitch

section inj

variable {L k : ℕ} {hk : 1 ≤ k} {cfg : Bond → Bool} {A : Fin (2 * k) → Finset Site}
  {ℓ : Fin (2 * k) → Site × Site} {R : b1b_Ins k ↪ Bond}

theorem b1b_cut (hP : b1b_PL L k hk cfg A ℓ R) :
    Auxiliary556.cut cfg (pathUnion (b1b_tail hk A)) (ℓ ⟨0, by omega⟩).2 (ℓ ⟨2 * k - 1, by omega⟩).1
      (2 * k - 2) (Finset.univ.image (b1b_pOf R)) (b1b_tail hk A) (b1b_pOf R) := by
  have cA := b1b_chain hP
  exact ⟨rfl, cA.valid.1, cA.valid.2, b1b_first hP, b1b_last hP, rfl, b1b_rigid cA,
    fun j => ⟨cA.open_ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), cA.fits j⟩⟩

theorem b1b_R_eq {R R' : b1b_Ins k ↪ Bond} (h : b1b_pOf R = b1b_pOf R') : R = R' := by
  refine DFunLike.ext R R' fun e => ?_
  obtain ⟨⟨v, hv⟩, h1, h2⟩ := e
  have := congrFun h ⟨v - 1, by simp only at h1 h2; omega⟩
  unfold b1b_pOf at this
  have e1 : (⟨⟨v - 1 + 1, by simp only at h1 h2; omega⟩, by simp only at h1 h2 ⊢; omega⟩ :
      b1b_Ins k) = ⟨⟨v, hv⟩, h1, h2⟩ := Subtype.ext (Fin.ext (by simp only at h1 ⊢; omega))
  rw [e1] at this
  exact this

end inj

theorem b1b_fwd_inj {L k : ℕ} {hk : 1 ≤ k} {cfg : Bond → Bool}
    {A A' : Fin (2 * k) → Finset Site} {ℓ ℓ' : Fin (2 * k) → Site × Site}
    {R R' : b1b_Ins k ↪ Bond}
    (hfin : ∀ x : Site, (cluster cfg x).Finite)
    (hP : b1b_PL L k hk cfg A ℓ R) (hP' : b1b_PL L k hk cfg A' ℓ' R')
    (hA : b1b_fwdA hk A = b1b_fwdA hk A') (hl : b1b_fwdl hk ℓ = b1b_fwdl hk ℓ')
    (hS : b1b_fwdS hk cfg ℓ R = b1b_fwdS hk cfg ℓ' R') : A = A' ∧ ℓ = ℓ' ∧ R = R' := by
  have hA0 : A ⟨0, by omega⟩ = A' ⟨0, by omega⟩ := by
    have := congrFun hA ⟨0, show 0 < 2 * 1 by norm_num⟩
    rwa [b1b_fwdA0, b1b_fwdA0] at this
  have hA1 : pathUnion (b1b_tail hk A) = pathUnion (b1b_tail hk A') := by
    have := congrFun hA ⟨1, show 1 < 2 * 1 by norm_num⟩
    rwa [b1b_fwdA1, b1b_fwdA1] at this
  have hl0 : ℓ ⟨0, by omega⟩ = ℓ' ⟨0, by omega⟩ := by
    have := congrFun hl ⟨0, show 0 < 2 * 1 by norm_num⟩
    rwa [b1b_fwdl0, b1b_fwdl0] at this
  have hl1 : ℓ ⟨2 * k - 1, by omega⟩ = ℓ' ⟨2 * k - 1, by omega⟩ := by
    have := congrFun hl ⟨1, show 1 < 2 * 1 by norm_num⟩
    rwa [b1b_fwdl1, b1b_fwdl1] at this
  have hEP := b1b_EP hP
  have hEP' := b1b_EP hP'
  have hEP'' : Finset.univ.image (b1b_pOf R') ⊆ (pivotalBonds_finite (b1b_ccmem hP)).toFinset := by
    intro e he
    have := (Set.Finite.mem_toFinset _).mp (hEP' he)
    rw [← hl0, ← hl1] at this
    exact (Set.Finite.mem_toFinset _).mpr this
  obtain ⟨hinjK, -⟩ := b1b_key_range (b1b_ccmem hP) (hfin _)
    (pivotalBonds_finite (b1b_ccmem hP)).toFinset (fun e => Set.Finite.mem_toFinset _)
  have hE : Finset.univ.image (b1b_pOf R) = Finset.univ.image (b1b_pOf R') := by
    refine image_inj_of_injOn hinjK hEP hEP'' ?_
    have := hS
    unfold b1b_fwdS at this
    rw [← hl0, ← hl1] at this
    exact this
  have hcut := b1b_cut hP
  have hcut' := b1b_cut hP'
  rw [← hA1, ← hl0, ← hl1, ← hE] at hcut'
  have hF := b1b_cc hP
  have hcF : (ℓ ⟨2 * k - 1, by omega⟩).1 ∈ pathUnion (b1b_tail hk A) :=
    Auxiliary556.included _ _ (b1b_last hP)
  obtain ⟨-, bw⟩ := b1b_bij cfg _ _ _ hF hcF (2 * k - 2)
  obtain ⟨hcard, hsub⟩ := (b1b_bij cfg _ _ _ hF hcF (2 * k - 2)).1 _ _ _ hcut
  have hq := (bw _ hcard hsub).unique (y₁ := (b1b_tail hk A, b1b_pOf R))
    (y₂ := (b1b_tail hk A', b1b_pOf R')) hcut hcut'
  have hT : b1b_tail hk A = b1b_tail hk A' := congrArg Prod.fst hq
  have hp : b1b_pOf R = b1b_pOf R' := congrArg Prod.snd hq
  have hAA : A = A' := by
    funext l
    by_cases h0 : l.val = 0
    · have : l = ⟨0, by omega⟩ := Fin.ext h0
      rw [this, hA0]
    · have := congrFun hT ⟨l.val - 1, by have := l.isLt; omega⟩
      unfold b1b_tail at this
      have e1 : (⟨l.val - 1 + 1, by have := l.isLt; omega⟩ : Fin (2 * k)) = l :=
        Fin.ext (by simp only; omega)
      rwa [e1] at this
  refine ⟨hAA, ?_, b1b_R_eq hp⟩
  funext e
  by_cases h0 : e.val = 0
  · have : e = ⟨0, by omega⟩ := Fin.ext h0
    rw [this, hl0]
  by_cases hlast : e.val = 2 * k - 1
  · have : e = ⟨2 * k - 1, by omega⟩ := Fin.ext hlast
    rw [this, hl1]
  have he := e.isLt
  let s : Fin (2 * k - 2) := ⟨e.val - 1, by omega⟩
  obtain ⟨h1, h2, h3⟩ := b1b_inner hP s
  obtain ⟨h1', h2', h3'⟩ := b1b_inner hP' s
  have e1 : (⟨s.val + 1, by have := s.isLt; omega⟩ : Fin (2 * k)) = e :=
    Fin.ext (by simp only [s]; omega)
  rw [e1] at h1 h2 h3 h1' h2' h3'
  rw [← hT] at h1' h2'
  rw [← hp, h3] at h3'
  have cA := b1b_chain hP
  rcases Sym2.eq_iff.mp h3' with ⟨ha, hb⟩ | ⟨ha, _⟩
  · exact Prod.ext ha hb
  · exfalso
    have := congrArg Fin.val (b1b_same cA h1 (ha ▸ h2'))
    simp at this

end
end ClockClosureCutCycleIdentification
end Z6
