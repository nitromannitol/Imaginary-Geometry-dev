import IGBlueprint.Lib.N4_1TargetInterval
import IGBlueprint.Lib.N4_1TargetEndpoint
import IGBlueprint.Lib.N4_1IntervalClearance

/-! Uniform reflection clearance along the entire normalized real collar. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_target_interval_flow {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r)
    (hL : N.middle.l ≤ L) (hLi : L < N.inner.l) (hRi : N.inner.r < R) (hRx : R < x)
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {T : ℝ} (hT : 0 ≤ T)
    (hfill : fwdHull V T = Sec7.targetChange (A.wall x) '' fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace) :
    let l := Sec7.targetChangeReal (A.wall x) (A.wall L)
    let r := Sec7.targetChangeReal (A.wall x) (A.wall R)
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    l < 0 ∧ 0 < r ∧ (∃ u, IsForwardSol V (l : ℂ) T u) ∧ (∃ v, IsForwardSol V (r : ℂ) T v) ∧
      ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (fwdMap V t l).re (fwdMap V t r).re,
        ∀ z ∈ closure (fwdMap V t '' K), δ ≤ ‖z-(y : ℂ)‖ := by
  intro l r K
  have hLR : L < R := hLi.trans (hN.1.1.trans (hN.1.2.1.trans hRi))
  obtain ⟨hl,hr,hreal⟩ := target_wall_interval_clear hN hA hx hL hLi hRi hRx
  have hLm : L ∈ N.middle.flat := ⟨hL,(hLR.trans (hRx.trans hx.2)).le⟩
  have hRm : R ∈ N.middle.flat := ⟨hL.trans hLR.le,(hRx.trans hx.2).le⟩
  have hlc : (l : ℂ) ∉ closure (fwdHull V T) := by
    rw [hfill]
    exact target_wall_off_filled_prefix hN hA hx hLm (fun h => hLi.not_ge h.1) (hLR.trans hRx) h0 hc
  have hrc : (r : ℂ) ∉ closure (fwdHull V T) := by
    rw [hfill]
    exact target_wall_off_filled_prefix hN hA hx hRm (fun h => hRi.not_ge h.2) hRx h0 hc
  have alive : ∀ a : ℝ, a ≠ V 0 → (a : ℂ) ∉ closure (fwdHull V T) → ∃ u, IsForwardSol V (a : ℂ) T u := by
    intro a ha hcl
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hcl
    exact ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hV ha hT hε
      (Set.disjoint_left.2 fun z hz h => hball hz (subset_closure h))
  have hlive := alive l (by rw [hV0];exact hl.ne) hlc
  have hrive := alive r (by rw [hV0];exact hr.ne') hrc
  obtain ⟨hK,hd⟩ := launch_target_hull_data hN hA hx h0 hc
  rw [← hfill] at hd
  have hKc : IsCompact (closure K) := hK.2.1.isCompact_closure
  have hKH : closure K ⊆ Hbar := closure_minimal (fun z hz => QuantumZipper.H_subset_Hbar (hK.1 hz)) QuantumZipper.isClosed_Hbar
  have hKreal : ∀ y : ℝ, (y : ℂ) ∈ closure K → y < l ∨ r < y := by
    intro y hy
    by_contra! hn
    exact hreal y ⟨hn.1,hn.2⟩ hy
  refine ⟨hl,hr,hlive,hrive,?_⟩
  by_cases hne : (closure K).Nonempty
  · obtain ⟨δ,hδ,hclear⟩ := real_interval_clearance hV hT hKc hKH (hd.mono_right (subset_insert _ _))
      (by rwa [hV0]) (by rwa [hV0]) hlive hrive hKreal hne
    exact ⟨δ,hδ,fun t ht y hy z hz => hclear t ht y hy z (closure_mono (image_mono subset_closure) hz)⟩
  · have he : K = ∅ := Set.not_nonempty_iff_eq_empty.1 (fun h => hne (h.mono subset_closure))
    refine ⟨1,zero_lt_one,?_⟩
    intro t ht y hy z hz
    rw [he,image_empty,closure_empty] at hz
    exact hz.elim

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_target_interval_flow
