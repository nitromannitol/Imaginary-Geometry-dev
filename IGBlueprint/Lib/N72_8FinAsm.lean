import IGBlueprint.Lib.N72_8FinExt
import IGBlueprint.Lib.N72_8FinNar
import IGBlueprint.Lib.N72_8FinStb

/-!
# Node 72.8: the assembly

`FootSeen`, `AboveSeen`, `CriticalSeen`: the three passages of 72.7 with clear walks; together they are `SeamStep` (`seamStep_of`).
`exitClause_wide`, `localClause_wide`: for `avoid K ≤ c` the exit clauses from `GoStep` alone; `graphClause_wide` and `allSeen_wide` from the ground inputs.
`exitClause_of`, `localClause_of`, `graphClause_of`: both cases. `statement_of_parts`: **72.8** from the ground inputs and the parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_7Fin (Cur seam)

/-! ### The seam -/

/-- `N72_7Fin.FootStep` with a clear walk. -/
def FootSeen : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → Seen p S x .right (banks p x .right) t

/-- `N72_7Fin.AboveStep` with a clear walk. -/
def AboveSeen : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Seen p S x .left (banks p x .left) t

/-- `N72_7Fin.CriticalStep` with a clear walk. -/
def CriticalSeen : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Seen p S x .left (banks p x .left) t

/-- **`SeamStep`** from the three passages. -/
theorem seamStep_of (h1 : FootSeen) (h2 : AboveSeen) (h3 : CriticalSeen) : SeamStep := by
  intro p hp S hS
  have hL : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Seen p S x .left (banks p x .left) t := by
    rcases (N72_3Fin.crit_le hp).lt_or_eq with h | h
    · exact h2 p hp h S hS
    · exact h3 p hp h.symm S hS
  filter_upwards [h1 p hp S hS, hL] with x a b hf hs d hd s
  cases s with
  | left => exact b hf hs d hd
  | right => exact a hf hs d hd

/-! ### The clauses -/

section Inputs

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

variable {p : ConeProfile}

/-- **For `avoid K ≤ c` each bank is seen at all inner times.** -/
theorem allSeen_wide (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : AllSeen p := fun S hS => by
  have h72 := N72_2Fin.n72_2_of h42
  have hsh := shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr
  filter_upwards [wide_clear (N72_2Fin.legal_of_42 h42) hp hc hsh ((N72_0Fin.Bas.base h72 hp hc).mono fun x h => h.nofuse) hS, hsh] with x h h' s
  obtain ⟨a, b⟩ := bank_half h' s
  exact ⟨a, b, fun t ht => seen_of_follows le_rfl (h s) ht⟩

/-- **The starts for `avoid K ≤ c`** from the ground inputs. -/
theorem starts_wide (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : ∀ᵐ x ∂markedLaw p, Starts p x (banks p x) :=
  wide_starts (N72_2Fin.n72_2_of h42) (fun _ _ hq => N72_0Fin.Vis.one_mark h2 (N53_1Fin.n53_1_corrected_end hs h2 h3 h4 h35).1
    (N53_3Fin.n53_3_all hs h2 h3 h4 h35) (N44_3Fin.n44_3_of h25 (N44_2Fin.n44_2_of h25 h35)) hs h46 hq) hp hr hc

/-- **The first clause of 72.8 for `avoid K ≤ c`**, from the ground inputs alone. -/
theorem graphClause_wide (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : GraphClause p :=
  graph_of (allSeen_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr hc) (N72_0Fin.germs_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp hr hc)

/-- **`ClearAt` of 72.6 for `avoid K ≤ c`**, from the ground inputs alone. -/
theorem clearAt_wide (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : N72_6Fin.ClearAt p :=
  clearAt_of (allSeen_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr hc)

section Parts

variable (s2 : SeamStep) (s3 : InnerStep) (s4 : MirStep)
include s2 s3 s4

/-- **Each bank is seen at all inner times**, in both cases of `c`. -/
theorem allSeen (hp : p.good) (hr : p.a₀ ≤ p.r) : AllSeen p := by
  by_cases hc : p.c < avoid p.K
  · have h72 := N72_2Fin.n72_2_of h42
    have hu := N72_3Fin.used_of h72
    exact allSeen_of (N72_2Fin.legal_of_42 h42)
      (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
      (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) s2 s3 s4 ⟨hp, hr, hc⟩
  · exact allSeen_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr (not_lt.1 hc)

end Parts

section Starts

variable (s1 : StartStep)
include s1

theorem starts (hp : p.good) (hr : p.a₀ ≤ p.r) : ∀ᵐ x ∂markedLaw p, Starts p x (banks p x) := by
  by_cases hc : p.c < avoid p.K
  · exact s1 p ⟨hp, hr, hc⟩
  · exact starts_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr (not_lt.1 hc)

end Starts

/-- **The third clause of 72.8 for `avoid K ≤ c`**, from `GoStep`. -/
theorem localClause_wide (s0 : GoStep) (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : LocalClause p :=
  local_of s0 hp hr (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (allSeen_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr hc) (starts_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr hc)

/-- **The fourth clause of 72.8 for `avoid K ≤ c`**, from `GoStep`. -/
theorem exitClause_wide (s0 : GoStep) (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : ExitClause p :=
  exit_of hp (low hp hr) (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (localClause_wide hs h2 h3 h4 h25 h35 h42 h46 s0 hp hr hc)

/-- **The first clause of 72.8.** -/
theorem graphClause_of (s1 : StartStep) (s2 : SeamStep) (s3 : InnerStep) (s4 : MirStep) (hp : p.good) (hr : p.a₀ ≤ p.r) : GraphClause p := by
  refine graph_of (allSeen hs h2 h3 h4 h25 h35 h42 h46 s2 s3 s4 hp hr) ?_
  obtain ⟨c, hc, hc'⟩ := read_ae hp hr
  filter_upwards [starts hs h2 h3 h4 h25 h35 h42 h46 s1 hp hr, hc'] with x a b
  exact germs_of_starts hc b a

/-- **The third clause of 72.8.** -/
theorem localClause_of (s0 : GoStep) (s1 : StartStep) (s2 : SeamStep) (s3 : InnerStep) (s4 : MirStep) (hp : p.good) (hr : p.a₀ ≤ p.r) : LocalClause p :=
  local_of s0 hp hr (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (allSeen hs h2 h3 h4 h25 h35 h42 h46 s2 s3 s4 hp hr) (starts hs h2 h3 h4 h25 h35 h42 h46 s1 hp hr)

/-- **The fourth clause of 72.8.** This is the hypothesis of `localStep` of 72.6. -/
theorem exitClause_of (s0 : GoStep) (s1 : StartStep) (s2 : SeamStep) (s3 : InnerStep) (s4 : MirStep) (hp : p.good) (hr : p.a₀ ≤ p.r) : ExitClause p :=
  exit_of hp (low hp hr) (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) (localClause_of hs h2 h3 h4 h25 h35 h42 h46 s0 s1 s2 s3 s4 hp hr)

/-- **72.8 from the ground inputs and the parts.** -/
theorem statement_of_parts (s0 : GoStep) (s1 : StartStep) (f1 : FootSeen) (f2 : AboveSeen) (f3 : CriticalSeen) (s3 : InnerStep) (s4 : MirStep) : Statement :=
  statement_of_clauses (fun _ hp hr => graphClause_of hs h2 h3 h4 h25 h35 h42 h46 s1 (seamStep_of f1 f2 f3) s3 s4 hp hr)
    (fun _ hp hr => known_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp hr)
    (fun _ hp hr => localClause_of hs h2 h3 h4 h25 h35 h42 h46 s0 s1 (seamStep_of f1 f2 f3) s3 s4 hp hr)
    (fun _ hp hr => exitClause_of hs h2 h3 h4 h25 h35 h42 h46 s0 s1 (seamStep_of f1 f2 f3) s3 s4 hp hr)

end Inputs

end IGBlueprint.Lib.N72_8Fin
