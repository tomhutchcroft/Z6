module

public import Mathlib

/-!
# First upward crossing

Real-variable lemmas for the first-crossing argument of the stopped marked-energy barrier.
-/

public section

open Filter Set Topology

namespace Z6
namespace StoppedMarkedEnergyBarrierAuxAlt

/-- A first upward crossing of the level `A` on `[a, b]`. -/
theorem aux26_first_crossing {a b A : ℝ} {I : ℝ → ℝ} (hI : ContinuousOn I (Icc a b))
    (ha : I a < A) (hb : A ≤ I b) (hab : a ≤ b) :
    ∃ c, a < c ∧ c ≤ b ∧ I c = A ∧ ∀ x ∈ Ico a c, I x < A := by
  set S : Set ℝ := Icc a b ∩ I ⁻¹' Ici A with hS
  have hSc : IsClosed S := hI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hSbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  have hcS : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  set c := sInf S with hc
  have hcab : c ∈ Icc a b := hcS.1
  have hAc : A ≤ I c := hcS.2
  have hac : a < c := by
    rcases hcab.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hAc
      linarith
  have hlt : ∀ x ∈ Ico a c, I x < A := by
    intro x hx
    by_contra hcon
    rw [not_lt] at hcon
    have hxS : x ∈ S := ⟨⟨hx.1, hx.2.le.trans hcab.2⟩, hcon⟩
    have := csInf_le hSbdd hxS
    linarith [hx.2]
  refine ⟨c, hac, hcab.2, le_antisymm ?_ hAc, hlt⟩
  have hcont : ContinuousWithinAt I (Ico a c) c :=
    (hI c hcab).mono (fun x hx => ⟨hx.1, hx.2.le.trans hcab.2⟩)
  have : (𝓝[Ico a c] c).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hac]
    infer_instance
  exact le_of_tendsto hcont.tendsto
    (eventually_nhdsWithin_of_forall fun x hx => (hlt x hx).le)

/-- At a first upward crossing, the derivative is nonnegative. -/
theorem aux26_deriv_nonneg_crossing {a c A : ℝ} {I : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableAt ℝ I c) (hc : I c = A) (hlt : ∀ x ∈ Ico a c, I x < A) :
    0 ≤ deriv I c := by
  have hs : Tendsto (slope I c) (𝓝[<] c) (𝓝 (deriv I c)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsLT hac] with x hx
  rw [slope_def_field]
  have h1 : I x < I c := hc ▸ hlt x ⟨hx.1.le, hx.2⟩
  exact div_nonneg_of_nonpos (by linarith) (by linarith [hx.2])

end StoppedMarkedEnergyBarrierAuxAlt
end Z6
