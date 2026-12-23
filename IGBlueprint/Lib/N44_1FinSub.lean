import IGBlueprint.Lib.N44_1FinCod

/-!
# Node 44.1: another dense family of seeds of the same curve

`between`: a curve which fills the half-plane visits a seed of every dense list in every interval of time. Indeed it visits in this
interval a seed `v` of its first list, and only then; so a neighbourhood of `v` is not met at the other times. `strict_visits`: the
order of the visits is a strict dense order without ends. `subStep`: the arms are only read from the first list.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N44_1Fin

namespace Cod

open IGBlueprint

variable {z y : SeedList} {c : Curve}

theorem time_between {T : ℕ → ℝ} (h : unitInterval ⊆ closure (range T)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ i, a < T i ∧ T i < b := by
  have hm : (a + b) / 2 ∈ unitInterval := ⟨by linarith, by linarith⟩
  obtain ⟨_, h1, i, rfl⟩ := mem_closure_iff.1 (h hm) (Ioo a b) isOpen_Ioo ⟨by linarith, by linarith⟩
  exact ⟨i, h1⟩

theorem dense_of_between {T : ℕ → ℝ} (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ i, a < T i ∧ T i < b) :
    unitInterval ⊆ closure (range T) := by
  show Icc (0 : ℝ) 1 ⊆ _
  rw [← closure_Ioo (zero_ne_one (α := ℝ))]
  refine closure_minimal (fun x hx => mem_closure_iff_nhds.2 fun N hN => ?_) isClosed_closure
  obtain ⟨a, b, ⟨h1, h2⟩, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hN (isOpen_Ioo.mem_nhds hx))
  obtain ⟨h4, h5⟩ := (Ioo_subset_Ioo_iff (h1.trans h2)).1 (h3.trans inter_subset_right)
  obtain ⟨i, h6⟩ := h a b h4 (h1.trans h2) h5
  exact ⟨T i, (h3 h6).1, i, rfl⟩

/-- **Every interval of time contains a visit to a seed of the second list.** -/
theorem between (hc : c.denseVisits z) (hz : inHalf z) (hy : inHalf y) (hyc : ∀ i, pt (y i) ∈ c.trace) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : ∃ i, a < c.firstTime {pt (y i)} ∧ c.firstTime {pt (y i)} < b := by
  obtain ⟨m, h1, h2⟩ := time_between hc.2 ha hab hb
  have hK : IsClosed (c.run '' (Icc 0 a ∪ Icc b 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run c)).isClosed
  have hO : IsOpen ((pt ⁻¹' (c.run '' (Icc 0 a ∪ Icc b 1))ᶜ) ∩ H) :=
    (hK.isOpen_compl.preimage OnePoint.continuous_coe).inter N1_2.isOpen_H
  have hzm : z m ∈ (pt ⁻¹' (c.run '' (Icc 0 a ∪ Icc b 1))ᶜ) ∩ H := by
    refine ⟨?_, hz.1.1 ⟨m, rfl⟩⟩
    rintro ⟨s, hs, he⟩
    have h3 : s ∈ unitInterval := by
      rcases hs with hs | hs
      exacts [⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], hs.2⟩]
    have h4 := visit_only hc h3 he
    rcases hs with hs | hs
    · linarith [hs.2]
    · linarith [hs.1]
  obtain ⟨_, ⟨h3, -⟩, i, rfl⟩ := mem_closure_iff.1 (hy.1.2 (hz.1.1 ⟨m, rfl⟩)) _ hO hzm
  obtain ⟨s, hs, hsy⟩ := hyc i
  obtain ⟨u, hu, h4⟩ := N2_9.exists_first (isClosed_singleton (x := pt (y i))) c
    ⟨⟨s, hs⟩, by rw [← N17_2Chart.run_coe]; exact hsy⟩
  have h5 : c.run (c.firstTime {pt (y i)}) = pt (y i) := by rw [← hu, N17_2Chart.run_coe]; exact h4
  refine ⟨i, not_le.1 fun h => h3 ⟨_, Or.inl ⟨(visit_mem c _).1, h⟩, h5⟩, not_le.1 fun h => h3 ⟨_, Or.inr ⟨h, (visit_mem c _).2⟩, h5⟩⟩

theorem ne_zero_of_H {v : ℂ} (hv : v ∈ H) : v ≠ 0 := fun h => by
  subst h; exact lt_irrefl _ (show 0 < (0 : ℂ).im from hv)

/-- Different seeds are visited at different times. -/
theorem time_inj (hc : c.denseVisits z) (hz : inHalf z) {i j : ℕ} (h : c.firstTime {pt (z i)} = c.firstTime {pt (z j)}) :
    i = j := by
  have h1 := visit_run hc i
  rw [h, visit_run hc j] at h1
  exact (hz.2 (OnePoint.coe_injective h1)).symm

theorem time_pos (hr : Crosses c) (hc : c.denseVisits z) (hz : inHalf z) (i : ℕ) :
    0 < c.firstTime {pt (z i)} ∧ c.firstTime {pt (z i)} < 1 := by
  refine ⟨(visit_mem c _).1.lt_of_ne fun h => ?_, (visit_mem c _).2.lt_of_ne fun h => ?_⟩
  · have h1 := visit_run hc i
    rw [← h, show c.run 0 = pt 0 from hr.1] at h1
    exact ne_zero_of_H (hz.1.1 ⟨i, rfl⟩) (OnePoint.coe_injective h1).symm
  · have h1 := visit_run hc i
    rw [h, show c.run 1 = pole from hr.2.1] at h1
    exact OnePoint.infty_ne_coe _ h1

/-- **The order of the visits** is a strict dense order without ends. -/
theorem strict_visits (hr : Crosses c) (hc : c.denseVisits z) (hz : inHalf z) : strictDense (c.visitOrder z) := by
  refine ⟨fun i h => lt_irrefl _ h, fun i j l h h' => lt_trans h h', fun i j h => ?_, fun i j h => ?_, fun i => ?_⟩
  · exact lt_or_gt_of_ne fun h' => h (time_inj hc hz h')
  · exact time_between hc.2 (visit_mem c _).1 h (visit_mem c _).2
  · obtain ⟨h1, h2⟩ := time_pos hr hc hz i
    obtain ⟨j, -, hj⟩ := time_between hc.2 le_rfl h1 h2.le
    obtain ⟨l, hl, -⟩ := time_between hc.2 h1.le h2 le_rfl
    exact ⟨j, l, hj, hl⟩

end Cod

open Cod

/-- **Another dense family of seeds of the same curve.** -/
theorem subStep : SubStep := by
  intro z a c L F σ hσ
  have hv : c.denseVisits (z ∘ σ) := by
    refine ⟨fun i => F.visits.1 (σ i), dense_of_between fun p q hp hpq hq => ?_⟩
    exact between F.visits L.seeds hσ (fun i => ⟨_, visit_mem c _, visit_run F.visits (σ i)⟩) hp hpq hq
  have ho : c.visitOrder (z ∘ σ) = before (z ∘ σ) fun s => a s ∘ σ :=
    funext fun i => funext fun j => congrFun (congrFun F.order (σ i)) (σ j)
  exact ⟨F.cross, ho ▸ strict_visits F.cross hv hσ, hv, ho, fun i => F.past (σ i)⟩

end IGBlueprint.Lib.N44_1Fin
