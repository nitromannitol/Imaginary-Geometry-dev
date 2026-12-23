import IGBlueprint.Lib.N72_8FinHelAll
import IGBlueprint.Lib.N72_8FinHelGra

/-!
# Node 72.8: the assembly with `Held'`

`local'_of`: the third clause from `GoStep'` and `AllHeld`. `allHeld_wide`: `AllHeld` for `avoid K ≤ c`, from G1. `n72_8_of'`: **72.8** from the ground inputs and `GoStep'`, G1, `SeamStep'`,
`InnerStep'`, `MirStep'`, `InnerVisit` and the three parts of 72.7. `n72_8_of_parts'`: the same from the parts of `N72_8FinHeldDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_6Fin.Lcl (arm_of)

variable {C : Set Sample} {p : ConeProfile}

/-- **The third clause of 72.8.** (ADAPTED COPY of `local_of`.) -/
theorem local'_of (hg : GoStep') (hC : Rig (dual p.K) C) (hp : p.good) (hr : p.a₀ ≤ p.r) (hs : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (h1 : AllHeld C p)
    (h2 : ∀ᵐ x ∂markedLaw p, Starts p x (banks p x)) : LocalClause p := by
  obtain ⟨S, hS, A, hA, hgo⟩ := hg p hp hr C hC
  obtain ⟨c, -, hc⟩ := read_ae hp hr
  refine ⟨{x | x ∈ A ∧ shape p x (banks p x) ∧ (∀ s, Held' C p S x s (banks p x s)) ∧ Starts p x (banks p x) ∧ Read p c x}, ?_, ?_⟩
  · filter_upwards [hA, hs, h1 S hS, h2, hc] with x a b c d e using ⟨a, b, c, d, e⟩
  · rintro U s x ⟨a1, a2, a3, a4, a5⟩ y ⟨b1, b2, b3, b4, b5⟩ e
    exact code_eq (arm_of a2 s) (arm_of b2 s) (fun h => common a5 b5 a4 b4 h e s) fun t ht v hv e1 h =>
      hgo x a1 y b1 s _ _ (a3 s) (b3 s) U e t ht v hv e1 (mem_univ _) h

section Inputs

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **For `avoid K ≤ c` the banks are held**, from the ground inputs and G1. -/
theorem allHeld_wide (g1 : RidOfSeen) (hC : Rig (dual p.K) C) (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : AllHeld C p := fun S hS => by
  obtain ⟨S₁, hS₁, hR⟩ := g1 p hp C hC
  filter_upwards [allSeen_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr hc _ (full_inter hS hS₁)] with x hx s
  have h := hx s
  exact ⟨h.simple, h.half, fun t ht => hR x s _ h.simple t ht ((SeenP.of_seen (h.seen t ht)).mono fun _ _ => inter_subset_right),
    fun t ht _ _ => (SeenP.of_seen (h.seen t ht)).mono fun _ _ => inter_subset_left⟩

/-- **The banks are held**, in both cases of `c`. -/
theorem allHeld (g1 : RidOfSeen) (s1 : SeamStep') (s2 : InnerStep') (s3 : MirStep') (hC : Rig (dual p.K) C) (hp : p.good) (hr : p.a₀ ≤ p.r) : AllHeld C p := by
  by_cases hc : p.c < avoid p.K
  · have h72 := N72_2Fin.n72_2_of h42
    have hu := N72_3Fin.used_of h72
    exact allHeld_of (N72_2Fin.legal_of_42 h42)
      (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
      (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) g1 s1 s2 s3 ⟨hp, hr, hc⟩ hC
  · exact allHeld_wide hs h2 h3 h4 h25 h35 h42 h46 g1 hC hp hr (not_lt.1 hc)

/-- **The third clause of 72.8**, from the parts. -/
theorem localClause'_of (g1 : RidOfSeen) (s0 : GoStep') (s1 : SeamStep') (s2 : InnerStep') (s3 : MirStep') (hp : p.good) (hr : p.a₀ ≤ p.r) : LocalClause p := by
  obtain ⟨C, hC⟩ := exists_rig (N47_2Fin.dual_flowing hp.1)
  exact local'_of s0 hC hp hr (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (allHeld hs h2 h3 h4 h25 h35 h42 h46 g1 s1 s2 s3 hC hp hr)
    (starts hs h2 h3 h4 h25 h35 h42 h46 (startStep hs h2 h3 h4 h25 h35 h42 h46) hp hr)

/-- **The fourth clause of 72.8**, from the parts. -/
theorem exitClause'_of (g1 : RidOfSeen) (s0 : GoStep') (s1 : SeamStep') (s2 : InnerStep') (s3 : MirStep') (hp : p.good) (hr : p.a₀ ≤ p.r) : ExitClause p :=
  exit_of hp (low hp hr) (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (localClause'_of hs h2 h3 h4 h25 h35 h42 h46 g1 s0 s1 s2 s3 hp hr)

/-- **72.8** from the ground inputs and the steps with `Held'`. -/
theorem n72_8_of' (g1 : RidOfSeen) (s0 : GoStep') (s1 : SeamStep') (s2 : InnerStep') (s3 : MirStep') (s4 : InnerVisit)
    (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep) (f3 : N72_7Fin.CriticalStep) : Statement :=
  statement_of_clauses (fun _ hp hr => graphClause'_of hs h2 h3 h4 h25 h35 h42 h46 f1 f2 f3 s4 hp hr)
    (fun _ hp hr => known_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp hr)
    (fun _ hp hr => localClause'_of hs h2 h3 h4 h25 h35 h42 h46 g1 s0 s1 s2 s3 hp hr)
    (fun _ hp hr => exitClause'_of hs h2 h3 h4 h25 h35 h42 h46 g1 s0 s1 s2 s3 hp hr)

/-- **72.8** from the ground inputs and the single parts: G1, G2, `GoReal'`, `MirStep'`, before the seam B0, B0', B1, B3, `LandReal`, at the seam B1, B2, B3, and the parts of 72.7. -/
theorem n72_8_of_parts' (g1 : RidOfSeen) (g2 : GoOfRid) (g3 : GoReal') (m : MirStep') (b0 : InnerOpen) (b0' : InnerVisit) (b1 : LandRid) (b1' : StartRid) (b2 : FootRid)
    (b3 : CopyRid) (b3' : CritReal) (b4 : LandReal) (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep) (f3 : N72_7Fin.CriticalStep) : Statement :=
  n72_8_of' hs h2 h3 h4 h25 h35 h42 h46 g1 (goStep'_of g2 g3) (seamStep'_of (N72_2Fin.legal_of_42 h42) g1 b1' b2 b3')
    (innerStep'_of (N72_2Fin.legal_of_42 h42) g1 b0 b1 b3 b4) m b0' f1 f2 f3

end Inputs

end IGBlueprint.Lib.N72_8Fin
