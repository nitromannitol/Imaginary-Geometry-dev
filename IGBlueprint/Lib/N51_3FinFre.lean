import IGBlueprint.Lib.N51_3FinTal

/-!
# Node 51.3: the branch to an interior point grows at each time

`grow_ex`: in each time interval the branch enters the component of its target. `grow_cl`: after the time `σ` the branch is in the closure of the
component of its target at the time `σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past past_mono)
open IGBlueprint.Lib.N49_1Fin (Ur sv_cr)
open IGBlueprint.Lib.N49_2Fin (branch_clock Ur_time)

local notation "I" => unitInterval

theorem sv_anti {P Q : Set Sph} (hP : IsClosed P) (hQ : IsClosed Q) (h : P ⊆ Q) {x : Sph} (hx : x ∈ half) (hn : x ∉ Q) : Sv Q x ⊆ Sv P x := by
  rw [sv_half hQ hx hn, sv_half hP hx fun h' => hn (h h')]
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right h)

/-- The component does not change if it is not entered. -/
theorem sv_keep {P Q : Set Sph} (hP : IsClosed P) (hQ : IsClosed Q) (h : P ⊆ Q) {x : Sph} (hx : x ∈ half) (hn : x ∉ Q) (hd : Disjoint (Sv P x) Q) :
    Sv Q x = Sv P x := by
  refine Subset.antisymm (sv_anti hP hQ h hx hn) ?_
  have hnP : x ∉ P := fun h' => hn (h h')
  rw [sv_half hP hx hnP] at hd ⊢
  rw [sv_half hQ hx hn]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn ⟨hx, hnP⟩) fun y hy =>
    ⟨(connectedComponentIn_subset _ _ hy).1, disjoint_left.1 hd hy⟩

section
variable {q : ℂ} {r : Radial} (h : Whole r) (hq : q ∈ H) {b : Curve} (hb : b = r.path.map (diskToHalf q))
include h hq hb

/-- The component determines the time. -/
theorem sv_inj {σ σ' : ℝ} (hσ : σ ∈ Ico (0:ℝ) 1) (hσ' : σ' ∈ Ico (0:ℝ) 1) (e : Sv (Past b σ) (pt q) = Sv (Past b σ') (pt q)) : σ = σ' := by
  subst hb
  obtain ⟨Φ, -, -, -, ΦP, Φs, -⟩ := branch_clock h hq
  obtain ⟨t, rfl⟩ := Φs σ hσ
  obtain ⟨t', rfl⟩ := Φs σ' hσ'
  rw [ΦP, ΦP, (sv_cr h hq t).2.1, (sv_cr h hq t').2.1] at e
  have e2 : t = t' := Ur_time h hq e
  rw [e2]

theorem free' {σ : ℝ} (hσ : σ ∈ Ico (0:ℝ) 1) : pt q ∉ Past b σ := by subst hb; exact (branch_free h hq hσ).1

/-- **The branch enters the component of its target in each time interval.** -/
theorem grow_ex {σ σ' : ℝ} (hσ : 0 ≤ σ) (hlt : σ < σ') (hσ' : σ' < 1) : ∃ u ∈ Ioc σ σ', b.run u ∈ Sv (Past b σ) (pt q) := by
  by_contra! hcon
  have hn := free' h hq hb ⟨hσ.trans hlt.le, hσ'⟩
  have hx : pt q ∈ half := ⟨q, hq, rfl⟩
  have hnσ : pt q ∉ Past b σ := fun h' => hn (past_mono b hlt.le h')
  refine hlt.ne (sv_inj h hq hb ⟨hσ, hlt.trans hσ'⟩ ⟨hσ.trans hlt.le, hσ'⟩
    (sv_keep (isClosed_past b σ) (isClosed_past b σ') (past_mono b hlt.le) hx hn ?_).symm)
  rw [disjoint_right]
  rintro _ ⟨u, hu, rfl⟩ hu'
  rcases le_or_gt u σ with h1 | h1
  · rw [sv_half (isClosed_past b σ) hx hnσ] at hu'
    exact (connectedComponentIn_subset _ _ hu').2 ⟨u, ⟨hu.1, h1⟩, rfl⟩
  · exact hcon u ⟨h1, hu.2⟩ hu'

/-- **The branch stays in the closure of the component of its target.** -/
theorem grow_cl {σ ρ : ℝ} (hσ : 0 ≤ σ) (hle : σ ≤ ρ) (hρ : ρ < 1) : b.run ρ ∈ closure (Sv (Past b σ) (pt q)) := by
  by_contra hcon
  have hO : IsOpen (b.run ⁻¹' (closure (Sv (Past b σ) (pt q)))ᶜ) := isClosed_closure.isOpen_compl.preimage (N17_2Window.continuous_run b)
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 hO ρ hcon
  have h1 : ρ < min (ρ + δ/2) ((ρ + 1)/2) := lt_min (by linarith) (by linarith)
  have h2 : min (ρ + δ/2) ((ρ + 1)/2) < 1 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨u, hu, hu'⟩ := grow_ex h hq hb (hσ.trans hle) h1 h2
  have hun := free' h hq hb ⟨hσ.trans hle, hρ⟩
  refine hd (?_ : u ∈ _) (subset_closure (sv_anti (isClosed_past b σ) (isClosed_past b ρ) (past_mono b hle) ⟨q, hq, rfl⟩ hun hu'))
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hu.1, hu.2.trans (min_le_left _ _)]

end

end IGBlueprint.Lib.N51_3Fin
