import IGBlueprint.Lib.N14_1Det
import IGBlueprint.Lib.N1_1Access

/-!
# Node 14.1: a path meeting the left pocket stays in it

* `ball_sub_pocket`: near a point of the left ray, the upper half-plane lies in the left pocket of
  a good chord missing the left ray.
* **`trace_in_pocket`**: a good chord `L` missing the right ray, whose open trace misses `R` and
  meets the left pocket of `R` or the left ray, lies in the closed left pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

theorem isClosed_finiteTrace (c : Curve) : IsClosed c.finiteTrace :=
  (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe

theorem isPreconnected_openTrace (c : Curve) : IsPreconnected c.openTrace :=
  isPreconnected_Ioo.image _ (N17_2Window.continuous_run c).continuousOn

theorem isOpen_H' : IsOpen (H : Set ℂ) := N1_1.isOpen_H

theorem dom_eq {R : Curve} {q : Pocket} (hq : q.ofChord R) :
    ∃ z0 ∈ H \ R.finiteTrace, points q.dom = connectedComponentIn (H \ R.finiteTrace) z0 :=
  hq.2.2.2.1

theorem isOpen_dom {R : Curve} {q : Pocket} (hq : q.ofChord R) : IsOpen (points q.dom) := by
  obtain ⟨z0, -, he⟩ := dom_eq hq
  rw [he]
  exact (isOpen_H'.sdiff (isClosed_finiteTrace R)).connectedComponentIn

/-- A preconnected subset of `H` off the chord meeting the pocket lies in it. -/
theorem sub_dom {R : Curve} {q : Pocket} (hq : q.ofChord R) {S : Set ℂ} (hS : IsPreconnected S)
    (hSH : S ⊆ H \ R.finiteTrace) (hmeet : (S ∩ points q.dom).Nonempty) : S ⊆ points q.dom := by
  obtain ⟨z0, -, he⟩ := dom_eq hq
  obtain ⟨z, hzS, hzq⟩ := hmeet
  rw [he] at hzq ⊢
  rw [connectedComponentIn_eq hzq]
  exact hS.subset_connectedComponentIn hzS hSH

/-- A point of `H` off the chord and off the pocket is off its closure. -/
theorem not_mem_closure_dom {R : Curve} {q : Pocket} (hq : q.ofChord R) {z : ℂ}
    (hz : z ∈ H \ R.finiteTrace) (hzq : z ∉ points q.dom) : z ∉ closure (points q.dom) := by
  have hopen : IsOpen (connectedComponentIn (H \ R.finiteTrace) z) :=
    (isOpen_H'.sdiff (isClosed_finiteTrace R)).connectedComponentIn
  intro hcl
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hcl _ hopen (mem_connectedComponentIn hz)
  refine hzq (sub_dom hq isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) ⟨y, hy1, hy2⟩ (mem_connectedComponentIn hz))

/-- **Near a point of the left ray the upper half-plane lies in the left pocket.** -/
theorem ball_sub_pocket {R : Curve} (hR : N4_5I.Good R) (hRl : Disjoint R.realTrace Side.left.ray)
    {q : Pocket} (hq : q.ofChord R) (hqs : q.side = .left) {x ε : ℝ} (hx : x < 0)
    (hε : Disjoint (ball (x : ℂ) ε) R.finiteTrace) : ball (x : ℂ) ε ∩ H ⊆ points q.dom := by
  have hbase := base_eq hR hRl hq hqs
  have hsc := hq.2.2.2.2.1
  -- `x` is in the closure of the pocket
  have hxl : realPt x ∈ Side.left.physicalRay := ⟨x, by show 0 < -1 * x; linarith, rfl⟩
  have hcl : (x : ℂ) ∈ closure (points q.dom) := by
    rw [← hbase] at hxl
    obtain ⟨y, hy, hye⟩ := hxl
    rw [hqs] at hy
    have hyK : y ∈ closure half := by
      obtain ⟨t, -, rfl⟩ := hy; exact N9_8.realPt_mem_closure_half t
    have h1 : q.chart y ∈ closure (q.chart '' half) :=
      ((hsc.1.1.2 y hyK).mono subset_closure).mem_closure_image hyK
    rw [hsc.1.1.1.2.2.1.image_eq, hye] at h1
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    exact h1
  intro z hz
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact absurd hz.1 (by rw [ball_eq_empty.2 hε0]; exact Set.notMem_empty z)
  obtain ⟨b, hb, hbx⟩ := Metric.mem_closure_iff.1 hcl ε hε0
  have hdomH : points q.dom ⊆ H := by
    obtain ⟨z0, -, he⟩ := dom_eq hq
    rw [he]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  refine sub_dom hq ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    (fun w hw => ⟨hw.2, Set.disjoint_left.1 hε hw.1⟩) ⟨b, ⟨?_, hdomH hb⟩, hb⟩ hz
  rw [mem_ball, dist_comm]; exact hbx

/-- **A path meeting the left pocket or the left ray, off the chord, stays in the closed pocket.** -/
theorem trace_in_pocket {L R : Curve} (hL : N4_5I.Good L) (hLr : Disjoint L.realTrace Side.right.ray)
    (hR : N4_5I.Good R) (hRl : Disjoint R.realTrace Side.left.ray)
    {q : Pocket} (hq : q.ofChord R) (hqs : q.side = .left)
    (hdis : Disjoint L.openTrace R.trace)
    (hmeet : (L.openTrace ∩ (onSphere q.dom ∪ Side.left.physicalRay)).Nonempty) :
    L.trace ⊆ q.chart '' closure half := by
  set F := R.finiteTrace with hFdef
  set Ω := points q.dom with hΩ
  have hR0 := hR.2.1
  have hR1 := hR.2.2.1
  have hF0 : (0 : ℂ) ∈ F := show pt 0 ∈ R.trace from ⟨0, ⟨le_rfl, zero_le_one⟩, hR0⟩
  have hpoleR : pole ∈ R.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hR1⟩
  have hball : ∀ x : ℝ, x < 0 → ∃ ε > 0, Disjoint (ball (x : ℂ) ε) F := by
    intro x hx
    have hxF : (x : ℂ) ∉ F := fun h => Set.disjoint_left.1 hRl (show x ∈ R.realTrace from h)
      (show 0 < -1 * x by linarith)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isClosed_finiteTrace R).isOpen_compl _ hxF
    exact ⟨ε, hε, Set.disjoint_left.2 fun z hz hzF => hsub hz hzF⟩
  set W : Set ℂ := {z | ∃ x : ℝ, x < 0 ∧ ∃ ε > 0, Disjoint (ball (x : ℂ) ε) F ∧ z ∈ ball (x : ℂ) ε}
    with hW
  have hWo : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨x, hx, ε, hε, hd, hz⟩
    exact ⟨ball (x : ℂ) ε, fun w hw => ⟨x, hx, ε, hε, hd, hw⟩, isOpen_ball, hz⟩
  have hWH : W ∩ H ⊆ Ω := by
    rintro z ⟨⟨x, hx, ε, -, hd, hz⟩, hzH⟩
    exact ball_sub_pocket hR hRl hq hqs hx hd ⟨hz, hzH⟩
  have huo : IsOpen (pt '' (Ω ∪ W)) := OnePoint.isOpenMap_coe _ ((isOpen_dom hq).union hWo)
  have hvo : IsOpen (pt '' ((H \ F) \ closure Ω)) := OnePoint.isOpenMap_coe _
    ((isOpen_H'.sdiff (isClosed_finiteTrace R)).sdiff isClosed_closure)
  have huv : Disjoint (pt '' (Ω ∪ W)) (pt '' ((H \ F) \ closure Ω)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    have : z' = z := OnePoint.coe_injective he
    subst this
    rcases hz with h | h
    · exact hz'.2 (subset_closure h)
    · exact hz'.2 (subset_closure (hWH ⟨h, hz'.1.1⟩))
  have hLh := hL.2.2.2.1
  have hcover : L.openTrace ⊆ pt '' (Ω ∪ W) ∪ pt '' ((H \ F) \ closure Ω) := by
    intro y hy
    have hyR : y ∉ R.trace := Set.disjoint_left.1 hdis hy
    rcases N1_1.mem_cl_cases (hLh (openTrace_subset_trace L hy)) with h | ⟨z, hz, rfl⟩
    · exact absurd (h ▸ hpoleR) hyR
    have hzF : z ∉ F := hyR
    rcases hz.lt_or_eq with hz | hz
    · by_cases hzΩ : z ∈ Ω
      · exact Or.inl ⟨z, Or.inl hzΩ, rfl⟩
      · exact Or.inr ⟨z, ⟨⟨hz, hzF⟩, not_mem_closure_dom hq ⟨hz, hzF⟩ hzΩ⟩, rfl⟩
    · have hze : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.symm])
      have hre : z.re < 0 := by
        rcases lt_trichotomy z.re 0 with h | h | h
        · exact h
        · exfalso; apply hzF; rw [hze, h]; simpa using hF0
        · exfalso
          refine Set.disjoint_left.1 hLr (show z.re ∈ L.realTrace from ?_) (show 0 < 1 * z.re by linarith)
          show pt (z.re : ℂ) ∈ L.trace
          rw [← hze]
          exact openTrace_subset_trace L hy
      obtain ⟨ε, hε, hd⟩ := hball _ hre
      have hdz : dist z (z.re : ℂ) = 0 := by rw [dist_eq_zero]; exact hze
      exact Or.inl ⟨z, Or.inr ⟨z.re, hre, ε, hε, hd, by rw [mem_ball, hdz]; exact hε⟩, rfl⟩
  have hnon : (L.openTrace ∩ pt '' (Ω ∪ W)).Nonempty := by
    obtain ⟨y, hy, hy2⟩ := hmeet
    rcases hy2 with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨_, hy, z, Or.inl hz, rfl⟩
    · have hx' : x < 0 := by have : 0 < -1 * x := hx; linarith
      obtain ⟨ε, hε, hd⟩ := hball x hx'
      exact ⟨_, hy, (x : ℂ), Or.inr ⟨x, hx', ε, hε, hd, mem_ball_self hε⟩, rfl⟩
  have hsub := (isPreconnected_openTrace L).subset_left_of_subset_union huo hvo huv hcover hnon
  have hfl := first_last hR.1 hR0 hR1 hq (hqs ▸ hRl)
  have hsc := hq.2.2.2.2.1
  have himg : q.chart '' half = onSphere q.dom := hsc.1.1.1.2.2.1.image_eq
  have hopen : L.openTrace ⊆ q.chart '' closure half := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hsub hy
    have hyh := hLh (openTrace_subset_trace L hy)
    rcases hz with hz | hz
    · have : pt z ∈ q.chart '' half := by rw [himg]; exact ⟨z, hz, rfl⟩
      exact image_mono subset_closure this
    · have him : 0 ≤ z.im := N1_1.mem_closure_half hyh
      rcases him.lt_or_eq with h | h
      · have : pt z ∈ q.chart '' half := by rw [himg]; exact ⟨z, hWH ⟨hz, h⟩, rfl⟩
        exact image_mono subset_closure this
      · obtain ⟨x, hx, ε, -, hd, hzb⟩ := hz
        have hze : z = (z.re : ℂ) := Complex.ext rfl (by simp [h.symm])
        have h0 : ¬ dist (0 : ℂ) x < ε := fun h0 => Set.disjoint_left.1 hd (mem_ball.2 h0) hF0
        rw [mem_ball] at hzb
        have h1 : |z.re - x| ≤ dist z x := by
          rw [Complex.dist_eq]
          have := Complex.abs_re_le_norm (z - (x : ℂ))
          simpa using this
        have h2 : dist (0 : ℂ) x = |x| := by rw [Complex.dist_eq]; simp
        rw [h2, abs_of_neg hx] at h0
        have hneg : z.re < 0 := by
          have := (le_abs_self (z.re - x)).trans h1
          linarith
        have hray : pt z ∈ Side.left.physicalRay := by
          refine ⟨z.re, show 0 < -1 * z.re by linarith, ?_⟩
          show pt (z.re : ℂ) = pt z
          rw [← hze]
        rw [← base_eq hR hRl hq hqs] at hray
        obtain ⟨w, hw, hwe⟩ := hray
        rw [hqs] at hw
        obtain ⟨t, -, rfl⟩ := hw
        exact ⟨_, N9_8.realPt_mem_closure_half t, hwe⟩
  intro y hy
  rcases N6_3.trace_sub L hy with h | h
  · exact hopen h
  · rcases h with h | h
    · refine ⟨pt 0, N17_2Chart.pt_zero_mem, ?_⟩
      rw [h, hsc.1.2.1, hfl.1, hR0]
      exact hL.2.1.symm
    · refine ⟨pole, N17_2Chart.pole_mem, ?_⟩
      rw [mem_singleton_iff.1 h, hsc.1.2.2, hfl.2, hR1]
      exact hL.2.2.1.symm

end IGBlueprint.Lib.N14_1
