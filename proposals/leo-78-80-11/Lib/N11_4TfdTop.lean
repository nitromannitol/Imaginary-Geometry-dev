import IGBlueprint.Lib.N11_4TfaRoot
import IGBlueprint.Lib.N11_4TchRed
import IGBlueprint.Lib.N11_4JnsDefs
import IGBlueprint.Lib.S2_N11_4FreeModel

/-! # Node 11.4, the Borel choice of the third gate (1): two tools

`meas_all`: a condition which is closed in a point of a separable space is read off on a countable dense set.
`meas_comp`: whether a point lies in the component of a relatively open set `U a` of the closed half plane is measurable in `a`, as soon as
`C ⊆ U a` is measurable for each compact `C`. A component is reached by a finite chain of small discs. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfd
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry IGBlueprint.Lib.N11_4BorelChart

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

variable {α : Type} [MeasurableSpace α]

theorem meas_all {K : Type} [TopologicalSpace K] [TopologicalSpace.SeparableSpace K] {P : α → K → Prop} (hc : ∀ a, IsClosed {k | P a k})
    (hm : ∀ k, MeasurableSet {a | P a k}) : MeasurableSet {a | ∀ k, P a k} := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense K
  have e : {a | ∀ k, P a k} = ⋂ k ∈ S, {a | P a k} := by
    ext a
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h k _ => h k, fun h k => ?_⟩
    have h1 : closure S ⊆ {k | P a k} := closure_minimal h (hc a)
    exact h1 (hd k)
  rw [e]
  exact .biInter hS fun k _ => hm k

/-! ## Small discs of the closed half plane -/

/-- The part of the disc about `q` of radius `r` in the closed unit disc, seen in the half plane. -/
def bo (q : ℂ) (r : ℝ) : Set Sph := (fun ζ => T.symm (pt ζ)) '' (ball q r ∩ closedBall 0 1)
def kb (q : ℂ) (r : ℝ) : Set Sph := (fun ζ => T.symm (pt ζ)) '' (closedBall q r ∩ closedBall 0 1)
def ob (q : ℂ) (r : ℝ) : Set Sph := T.symm '' (pt '' ball q r)

theorem sy_cont : Continuous fun ζ : ℂ => T.symm (pt ζ) := T.symm.continuous.comp OnePoint.continuous_coe

theorem kb_cpt (q : ℂ) (r : ℝ) : IsCompact (kb q r) := ((isCompact_closedBall q r).inter_right isClosed_closedBall).image sy_cont

theorem bo_sub (q : ℂ) (r : ℝ) : bo q r ⊆ kb q r := image_mono (inter_subset_inter_left _ ball_subset_closedBall)

theorem kb_cl (q : ℂ) (r : ℝ) : kb q r ⊆ closure half := by
  rintro _ ⟨ζ, hζ, rfl⟩
  exact symm_mem_closure (mem_closedBall_zero_iff.1 hζ.2)

theorem bo_pre (q : ℂ) (r : ℝ) : IsPreconnected (bo q r) :=
  ((convex_ball q r).inter (convex_closedBall 0 1)).isPreconnected.image _ sy_cont.continuousOn

theorem ob_open (q : ℂ) (r : ℝ) : IsOpen (ob q r) := T.symm.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)

theorem bo_ob (q : ℂ) (r : ℝ) : bo q r = ob q r ∩ closure half := by
  ext p
  constructor
  · intro h
    refine ⟨?_, kb_cl q r (bo_sub q r h)⟩
    obtain ⟨ζ, hζ, rfl⟩ := h
    exact ⟨_, ⟨ζ, hζ.1, rfl⟩, rfl⟩
  · rintro ⟨⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩, h⟩
    obtain ⟨ξ, hξ, e⟩ := T_of_closure h
    rw [T.apply_symm_apply] at e
    obtain rfl : ζ = ξ := OnePoint.coe_injective e
    exact ⟨ζ, ⟨hζ, mem_closedBall_zero_iff.2 hξ⟩, rfl⟩

/-- The countable family of discs. -/
def ce (n : ℕ × ℕ) : ℂ := TopologicalSpace.denseSeq ℂ n.1
def ra (n : ℕ × ℕ) : ℝ := 1 / ((n.2 : ℝ) + 1)

theorem small {O : Set Sph} (hO : IsOpen O) {x : Sph} (hx : x ∈ O) (hxc : x ∈ closure half) :
    ∃ n : ℕ × ℕ, x ∈ bo (ce n) (ra n) ∧ kb (ce n) (ra n) ⊆ O := by
  obtain ⟨ζ, hζ, e⟩ := T_of_closure hxc
  have hs : T.symm (pt ζ) = x := symm_T e
  have hU : IsOpen ((fun ζ : ℂ => T.symm (pt ζ)) ⁻¹' O) := hO.preimage sy_cont
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU ζ (by show T.symm (pt ζ) ∈ O; rwa [hs])
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt ζ hp |>.elim fun n h => (⟨_, ⟨n, rfl⟩, h⟩ : ∃ y ∈ range (TopologicalSpace.denseSeq ℂ), dist ζ y < 1 / ((m : ℝ) + 1))
  refine ⟨(n, m), ⟨ζ, ⟨hn, mem_closedBall_zero_iff.2 hζ⟩, hs⟩, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  refine hb (mem_ball.2 ?_)
  have h1 : dist ξ (TopologicalSpace.denseSeq ℂ n) ≤ 1 / ((m : ℝ) + 1) := hξ.1
  have h2 := dist_triangle_right ξ ζ (TopologicalSpace.denseSeq ℂ n)
  linarith

/-! ## Chains -/

/-- The disc `n` is joined to `x₀` in `U` by a chain of `k` discs. -/
def Rch (x₀ : Sph) (U : Set Sph) : ℕ → ℕ × ℕ → Prop
  | 0, n => x₀ ∈ bo (ce n) (ra n) ∧ kb (ce n) (ra n) ⊆ U
  | k + 1, n => kb (ce n) (ra n) ⊆ U ∧ ∃ m, Rch x₀ U k m ∧ (bo (ce m) (ra m) ∩ bo (ce n) (ra n)).Nonempty

theorem Rch.sub {x₀ : Sph} {U : Set Sph} {k : ℕ} {n : ℕ × ℕ} (h : Rch x₀ U k n) : kb (ce n) (ra n) ⊆ U := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.1

theorem Rch.comp {x₀ : Sph} {U : Set Sph} : ∀ {k : ℕ} {n : ℕ × ℕ}, Rch x₀ U k n → bo (ce n) (ra n) ⊆ connectedComponentIn U x₀
  | 0, n, h => (bo_pre _ _).subset_connectedComponentIn h.1 ((bo_sub _ _).trans h.2)
  | k + 1, n, h => by
    obtain ⟨h1, m, hm, x, hx, hxn⟩ := h
    have h2 : x ∈ connectedComponentIn U x₀ := hm.comp hx
    rw [connectedComponentIn_eq h2]
    exact (bo_pre _ _).subset_connectedComponentIn hxn ((bo_sub _ _).trans h1)

theorem mem_comp {x₀ x : Sph} {O : Set Sph} (hO : IsOpen O) :
    x ∈ connectedComponentIn (closure half ∩ O) x₀ ↔ ∃ k n, Rch x₀ (closure half ∩ O) k n ∧ x ∈ bo (ce n) (ra n) := by
  set U := closure half ∩ O with hU
  refine ⟨fun h => ?_, fun ⟨k, n, h, hx⟩ => h.comp hx⟩
  have hx₀ : x₀ ∈ U := by
    by_contra h0
    rw [connectedComponentIn_eq_empty h0] at h
    exact h
  have sm : ∀ y ∈ U, ∃ n, y ∈ bo (ce n) (ra n) ∧ kb (ce n) (ra n) ⊆ U := fun y hy => by
    obtain ⟨n, h1, h2⟩ := small hO hy.2 hy.1
    exact ⟨n, h1, subset_inter (kb_cl _ _) h2⟩
  set A : Set (ℕ × ℕ) := {n | ∃ k, Rch x₀ U k n}
  set B : Set (ℕ × ℕ) := {n | kb (ce n) (ra n) ⊆ U ∧ n ∉ A}
  have hsub : connectedComponentIn U x₀ ⊆ U := connectedComponentIn_subset _ _
  have key := isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn (F := U) (x := x₀))
    (⋃ n ∈ A, ob (ce n) (ra n)) (⋃ n ∈ B, ob (ce n) (ra n)) (isOpen_biUnion fun n _ => ob_open _ _) (isOpen_biUnion fun n _ => ob_open _ _)
    (fun y hy => by
      obtain ⟨n, h1, h2⟩ := sm y (hsub hy)
      rw [bo_ob] at h1
      by_cases hn : n ∈ A
      · exact Or.inl (mem_biUnion hn h1.1)
      · exact Or.inr (mem_biUnion (show n ∈ B from ⟨h2, hn⟩) h1.1))
    (by
      refine eq_empty_of_forall_notMem fun y ⟨hy, h1, h2⟩ => ?_
      obtain ⟨n, ⟨k, hn⟩, hyn⟩ := mem_iUnion₂.1 h1
      obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 h2
      have hc := (hsub hy).1
      exact hm.2 ⟨k + 1, hm.1, n, hn, y, by rw [bo_ob]; exact ⟨hyn, hc⟩, by rw [bo_ob]; exact ⟨hym, hc⟩⟩)
  have h1 : connectedComponentIn U x₀ ⊆ ⋃ n ∈ A, ob (ce n) (ra n) := by
    refine key.resolve_right fun h2 => ?_
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 (h2 (mem_connectedComponentIn hx₀))
    exact hm.2 ⟨0, by rw [bo_ob]; exact ⟨hym, hx₀.1⟩, hm.1⟩
  obtain ⟨n, ⟨k, hn⟩, hxn⟩ := mem_iUnion₂.1 (h1 h)
  exact ⟨k, n, hn, by rw [bo_ob]; exact ⟨hxn, (hsub h).1⟩⟩

/-- **To lie in the component of `x₀` is a measurable event.** -/
theorem meas_comp {O : α → Set Sph} (hO : ∀ a, ∃ V, IsOpen V ∧ closure half ∩ O a = closure half ∩ V)
    (hm : ∀ C : Set Sph, IsCompact C → C ⊆ closure half → MeasurableSet {a | C ⊆ O a}) (x₀ x : Sph) :
    MeasurableSet {a | x ∈ connectedComponentIn (closure half ∩ O a) x₀} := by
  have hk : ∀ n : ℕ × ℕ, MeasurableSet {a | kb (ce n) (ra n) ⊆ closure half ∩ O a} := fun n => by
    simpa only [subset_inter_iff, kb_cl, true_and] using hm _ (kb_cpt (ce n) (ra n)) (kb_cl _ _)
  have hr : ∀ k n, MeasurableSet {a | Rch x₀ (closure half ∩ O a) k n} := by
    intro k
    induction k with
    | zero => exact fun n => (MeasurableSet.const _).inter (hk n)
    | succ k ih =>
      intro n
      have e : {a | Rch x₀ (closure half ∩ O a) (k + 1) n} = {a | kb (ce n) (ra n) ⊆ closure half ∩ O a} ∩
          ⋃ m, {a | Rch x₀ (closure half ∩ O a) k m} ∩ {_a | (bo (ce m) (ra m) ∩ bo (ce n) (ra n)).Nonempty} := by
        ext a
        simp only [Rch, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      rw [e]
      exact (hk n).inter (.iUnion fun m => (ih m).inter (.const _))
  have e : {a | x ∈ connectedComponentIn (closure half ∩ O a) x₀} =
      ⋃ k, ⋃ n, {a | Rch x₀ (closure half ∩ O a) k n} ∩ {_a | x ∈ bo (ce n) (ra n)} := by
    ext a
    obtain ⟨V, hV, eV⟩ := hO a
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, eV, mem_comp hV]
  rw [e]
  exact .iUnion fun k => .iUnion fun n => (hr k n).inter (.const _)

/-- The component of a relatively open set is relatively open. -/
theorem comp_open {O : Set Sph} (hO : IsOpen O) (x₀ : Sph) :
    ∃ V, IsOpen V ∧ connectedComponentIn (closure half ∩ O) x₀ = closure half ∩ V := by
  refine ⟨⋃ n ∈ {n | ∃ k, Rch x₀ (closure half ∩ O) k n}, ob (ce n) (ra n), isOpen_biUnion fun n _ => ob_open _ _, ?_⟩
  ext x
  rw [mem_comp hO]
  simp only [bo_ob, mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨k, n, h, h1, h2⟩ => ⟨h2, n, ⟨k, h⟩, h1⟩, fun ⟨h2, n, ⟨k, h⟩, h1⟩ => ⟨k, n, h, h1, h2⟩⟩

end IGBlueprint.Lib.N11_4Tfd
