module

public import Mathlib
public import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux8

/-!
# The support bijection

The switched integrand summed over cluster tuples, contact labels and interior bonds equals the seed
integrand summed over cluster pairs, outer contact labels and cut subsets.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

theorem b1b_fwd_surj {L k : ℕ} (hk : 1 ≤ k) {cfg : Bond → Bool}
    (hfin : ∀ x : Site, (cluster cfg x).Finite)
    (hrate : ∀ e : Bond, cfg e = true → bondRate L e = entryJ L)
    {A₂ : Fin (ContactGraph.cycle 1).n → Finset Site}
    {ℓ₂ : Fin (ContactGraph.cycle 1).m → Site × Site} {S : Finset ℕ}
    (hy : b1b_PR k cfg A₂ ℓ₂ S) :
    ∃ (A : Fin (2 * k) → Finset Site) (ℓ : Fin (2 * k) → Site × Site) (R : b1b_Ins k ↪ Bond),
      b1b_PL L k hk cfg A ℓ R ∧ b1b_fwdA hk A = A₂ ∧ b1b_fwdl hk ℓ = ℓ₂ ∧
        b1b_fwdS hk cfg ℓ R = S := by
  obtain ⟨⟨⟨hcl2, hinj2⟩, h0⟩, ⟨hx0, hb1⟩, ⟨hc1, hy0⟩, hS⟩ := hy
  have hFc := (Auxiliary556.component (hcl2 _) hb1).symm
  have hne : ∀ z ∈ A₂ ⟨0, show 0 < 2 * 1 by norm_num⟩,
      z ∉ A₂ ⟨1, show 1 < 2 * 1 by norm_num⟩ := by
    intro z hz hz'
    have := hinj2 (Finset.coe_injective ((Auxiliary556.component (hcl2 _) hz).trans
      (Auxiliary556.component (hcl2 _) hz').symm))
    exact absurd (congrArg Fin.val this) (by simp)
  obtain ⟨A, ℓ, R, hP, hA0, hAU, hl0, hl1, hSS⟩ :=
    b1b_build (L := L) hk hfin hrate (hcl2 _) hFc hne h0 hx0 hc1 hy0 hS
  refine ⟨A, ℓ, R, hP, ?_, ?_, ?_⟩
  · funext l
    have hv : l.val = 0 ∨ l.val = 1 := by have : l.val < 2 := l.isLt; omega
    rcases hv with h | h
    · rw [show l = (⟨0, show 0 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).n) from
        Fin.ext h, b1b_fwdA0, hA0]
    · rw [show l = (⟨1, show 1 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).n) from
        Fin.ext h, b1b_fwdA1, hAU]
  · funext e
    have hv : e.val = 0 ∨ e.val = 1 := by have : e.val < 2 := e.isLt; omega
    rcases hv with h | h
    · rw [show e = (⟨0, show 0 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).m) from
        Fin.ext h, b1b_fwdl0, hl0]
    · rw [show e = (⟨1, show 1 < 2 * 1 by norm_num⟩ : Fin (ContactGraph.cycle 1).m) from
        Fin.ext h, b1b_fwdl1, hl1]
  · unfold b1b_fwdS
    rw [hl0, hl1]
    exact hSS

theorem b1b_flat {α β γ : Type*} (P : α → β → γ → Prop) (v : α → β → γ → ℝ≥0∞) :
    (∑' a, ∑' b, ∑' c, if P a b c then v a b c else 0) =
      ∑' x : {x : α × β × γ // P x.1 x.2.1 x.2.2}, v x.1.1 x.1.2.1 x.1.2.2 := by
  symm
  refine (tsum_subtype {x : α × β × γ | P x.1 x.2.1 x.2.2} (fun x => v x.1 x.2.1 x.2.2)).trans ?_
  symm
  rw [tsum_prod']
  refine tsum_congr fun a => ?_
  rw [tsum_prod']
  refine tsum_congr fun b => tsum_congr fun c => ?_
  rw [Set.indicator_apply]
  by_cases h : P a b c
  · rw [b1b_ite_pos h, b1b_ite_pos (show (a, b, c) ∈ {x : α × β × γ | P x.1 x.2.1 x.2.2} from h)]
  · rw [b1b_ite_neg h, b1b_ite_neg (show (a, b, c) ∉ {x : α × β × γ | P x.1 x.2.1 x.2.2} from h)]

theorem b1b_mid (L k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (cfg : Bond → Bool)
    (hfin : ∀ x : Site, (cluster cfg x).Finite)
    (hrate : ∀ e : Bond, cfg e = true → bondRate L e = entryJ L) :
    (∑' A : Fin (2 * k) → Finset Site, ∑' ℓ : Fin (2 * k) → Site × Site,
      ∑' R : b1b_Ins k ↪ Bond,
        if b1b_PL L k hk cfg A ℓ R then b1b_valL L k hk i Φ cfg A ℓ R else 0) =
      ∑' A : Fin (ContactGraph.cycle 1).n → Finset Site,
        ∑' ℓ : Fin (ContactGraph.cycle 1).m → Site × Site, ∑' S : Finset ℕ,
          if b1b_PR k cfg A ℓ S then b1b_valR L k hk i Φ cfg A ℓ S else 0 := by
  rw [b1b_flat, b1b_flat]
  let F : {x : (Fin (2 * k) → Finset Site) × (Fin (2 * k) → Site × Site) × (b1b_Ins k ↪ Bond) //
      b1b_PL L k hk cfg x.1 x.2.1 x.2.2} →
      {y : (Fin (ContactGraph.cycle 1).n → Finset Site) ×
        (Fin (ContactGraph.cycle 1).m → Site × Site) × Finset ℕ //
        b1b_PR k cfg y.1 y.2.1 y.2.2} := fun x =>
    ⟨(b1b_fwdA hk x.1.1, b1b_fwdl hk x.1.2.1, b1b_fwdS hk cfg x.1.2.1 x.1.2.2),
      b1b_fwd_PR x.2⟩
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨⟨A, ℓ, R⟩, hP⟩ ⟨⟨A', ℓ', R'⟩, hP'⟩ h
      have h' := congrArg Subtype.val h
      simp only [F, Prod.mk.injEq] at h'
      obtain ⟨hA, hl, hS⟩ := h'
      obtain ⟨rfl, rfl, rfl⟩ := b1b_fwd_inj hfin hP hP' hA hl hS
      rfl
    · rintro ⟨⟨A₂, ℓ₂, S⟩, hy⟩
      obtain ⟨A, ℓ, R, hP, hA, hl, hS⟩ := b1b_fwd_surj (L := L) hk hfin hrate hy
      refine ⟨⟨(A, ℓ, R), hP⟩, Subtype.ext ?_⟩
      simp only [F, hA, hl, hS]
  rw [← (Equiv.ofBijective F hbij).tsum_eq]
  refine tsum_congr fun x => ?_
  exact (b1b_fwd_val i Φ hfin x.2).symm

end
end ClockClosureCutCycleIdentification
end Z6
