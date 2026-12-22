import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N27_3ShoreTests
import IGBlueprint.Lib.N27_4_ThroughEarlier
import IGBlueprint.Lib.N37_3Cross

/-!
# Node 27.3, piece `slitTransfer`: reading through a second nest

A valid launch on `N` whose chart maps the closed outer cap of `N` into the closed inner cap of `M`
reads the same segment and the same field from the identity experiment on `M` as from the original
curve and field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- **A point of the edge of a cap is a limit of points outside the closed cap.** -/
theorem edge_closure_outside {A : Cap} (hA : A.valid) {p : ℂ} (hp : pt p ∈ A.edge.trace) :
    p ∈ closure {z : ℂ | pt z ∉ closure (onSphere A.inside)} := by
  obtain ⟨γ, hγc, hγi, hγ0, hγ1, hγH, htr⟩ := N37_3Cr.cap_arc hA
  have hlr : A.l < A.r := hA.1.trans hA.2.1
  set a : unitInterval → ℂ := fun u => γ u with ha
  set b : unitInterval → ℂ := fun u => ((A.l + (u : ℝ) * (A.r - A.l) : ℝ) : ℂ) with hb
  have hac : Continuous a := hγc.comp_continuous continuous_subtype_val Subtype.prop
  have hbc : Continuous b := by fun_prop
  have hai : Function.Injective a := fun u v h => Subtype.ext (hγi u.2 v.2 h)
  have hbi : Function.Injective b := fun u v h => by
    have h' := Complex.ofReal_injective h
    have : (u : ℝ) * (A.r - A.l) = (v : ℝ) * (A.r - A.l) := by linarith
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hlr.ne') this)
  have hb_re : ∀ u, b u = (((b u).re : ℝ) : ℂ) := fun u => by simp [hb]
  have hareal : ∀ u : unitInterval, (a u).im = 0 → a u = A.l ∨ a u = A.r := by
    intro u hu
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · left; show γ u = A.l; rw [← h0]; exact hγ0
    rcases eq_or_lt_of_le u.2.2 with h1 | h1
    · right; show γ u = A.r; rw [h1]; exact hγ1
    · exact absurd hu (hγH u ⟨h0, h1⟩).ne'
  have hb0 : b 0 = A.l := by simp [hb]
  have hb1 : b 1 = A.r := by simp [hb]
  have ha0 : a 0 = A.l := hγ0
  have ha1 : a 1 = A.r := hγ1
  have hab : range a ∩ range b = {a 0, a 1} := by
    ext z
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      have him : (a u).im = 0 := by rw [← hv, hb_re v]; simp
      rcases hareal u him with h | h
      · left; rw [h, ha0]
      · right; rw [h, ha1]; rfl
    · rintro (h | h)
      · exact ⟨⟨0, h.symm⟩, ⟨0, by rw [h, hb0, ha0]⟩⟩
      · exact ⟨⟨1, h.symm⟩, ⟨1, by rw [h, hb1, ha1]⟩⟩
  set Γ := range a ∪ range b with hΓ
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ :=
    InteractingSLE.Supp7.ArcUnion.jordanCurve_union_of_arcs hac hai hbc hbi
      (by rw [ha0, hb0]) (by rw [ha1, hb1]) hab
  obtain ⟨x₁, -, x₀, -, -, hOb, -, -, -, hfrO⟩ := InteractingSLE.jordan_curve_components hJ
  set O := connectedComponentIn Γᶜ x₀ with hOdef
  have hOΓ : O ⊆ Γᶜ := connectedComponentIn_subset _ _
  set U : Set ℂ := (A.inside : Set ℂ) with hU
  have hsph : onSphere A.inside = pt '' U := rfl
  have hfr : frontier (onSphere A.inside) = A.edge.trace ∪ realPt '' A.flat :=
    N4_1.frontier_of_valid hA
  have hopen : IsOpen (onSphere A.inside) := N4_1.isOpen_onSphere _
  set W : Set ℂ := {z : ℂ | pt z ∉ closure (onSphere A.inside)} with hW
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hWo : IsOpen W := (isClosed_closure.preimage hptc).isOpen_compl
  have hptinj : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h
  have hfrΓ : ∀ z : ℂ, pt z ∈ frontier (onSphere A.inside) → z ∈ Γ := by
    intro z hz
    rw [hfr] at hz
    rcases hz with hz | ⟨x, hx, hxz⟩
    · rw [htr] at hz
      obtain ⟨u, hu, huz⟩ := hz
      exact Or.inl ⟨⟨u, hu⟩, hptinj huz⟩
    · have hxz' : (x : ℂ) = z := hptinj hxz
      refine Or.inr ⟨⟨(x - A.l) / (A.r - A.l), ⟨div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.2])⟩⟩, ?_⟩
      show ((A.l + (x - A.l) / (A.r - A.l) * (A.r - A.l) : ℝ) : ℂ) = z
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hlr.ne'), ← hxz']
      congr 1
      ring
  have hOsub : O ⊆ U ∪ W := by
    intro z hz
    by_cases h : pt z ∈ closure (onSphere A.inside)
    · rw [closure_eq_self_union_frontier] at h
      rcases h with h | h
      · obtain ⟨w, hw, hwz⟩ := (hsph ▸ h : pt z ∈ pt '' U)
        exact Or.inl (hptinj hwz ▸ hw)
      · exact absurd (hfrΓ z h) (hOΓ hz)
    · exact Or.inr h
  have hdis : Disjoint U W := by
    refine disjoint_left.2 fun z hz hzW => hzW (subset_closure ?_)
    exact ⟨z, hz, rfl⟩
  have hUb : Bornology.IsBounded U := by
    have hpole : pole ∉ closure (onSphere A.inside) := hA.2.2.2.2.2.2.2
    have hk := (OnePoint.isOpen_iff_of_mem (s := (closure (onSphere A.inside))ᶜ) hpole).1
      isClosed_closure.isOpen_compl
    refine hk.2.isBounded.subset fun z hz => ?_
    show ¬ pt z ∉ closure (onSphere A.inside)
    exact not_not.2 (subset_closure ⟨z, hz, rfl⟩)
  have hOW : O ⊆ W := by
    rcases isPreconnected_connectedComponentIn.subset_or_subset A.inside.isOpen hWo hdis hOsub
      with h | h
    · exact absurd (hUb.subset h) hOb
    · exact h
  have hpΓ : p ∈ Γ := by
    rw [htr] at hp
    obtain ⟨u, hu, huz⟩ := hp
    exact Or.inl ⟨⟨u, hu⟩, hptinj huz⟩
  rw [← hfrO] at hpΓ
  exact closure_mono hOW (frontier_subset_closure hpΓ)

/-- An open set inside the closed cap misses the edge. -/
theorem open_misses_edge {A : Cap} (hA : A.valid) {V : Set ℂ} (hV : IsOpen V)
    (h : ∀ z ∈ V, pt z ∈ closure (onSphere A.inside)) {z : ℂ} (hz : z ∈ V) :
    pt z ∉ A.edge.trace := by
  intro he
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 (edge_closure_outside hA he) V hV hz
  exact hy (h y hyV)

/-- A point of `H` in the closed inner cap lies in the middle cap. -/
theorem mem_middle_of_closure_inner {N : Nest} (hN : N.valid) {w : ℂ}
    (hs : pt w ∈ closure (onSphere N.inner.inside)) (hw : 0 < w.im) :
    w ∈ points N.middle.inside := by
  have hptinj : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h
  have h1 : pt w ∈ closure (onSphere N.middle.inside) := closure_mono hN.2.2.2.1.2.2.1 hs
  rw [closure_eq_self_union_frontier, N4_1.frontier_of_valid hN.2.1] at h1
  rcases h1 with h1 | h1 | ⟨x, -, hxw⟩
  · obtain ⟨y, hy, hyw⟩ := h1
    exact hptinj hyw ▸ hy
  · exact absurd h1 (disjoint_left.1 hN.2.2.2.1.2.2.2 hs)
  · have : (x : ℂ) = w := hptinj hxw
    rw [← this] at hw
    exact absurd hw (by simp)

/-- **The chart carries the closed inner cap of its nest off the inner edge of the outer
nest.** -/
theorem inner_misses_edge {N M : Nest} (hN : N.valid) (hM : M.valid) {X : Launch}
    (hX : X.valid N)
    (hmap : MapsTo (localCoord X.embed) (closure (points N.outer.inside))
      (closure (points M.inner.inside))) :
    Disjoint (X.embed '' closure (onSphere N.inner.inside)) M.inner.edge.trace := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ hmem
  have hsO : s ∈ closure (onSphere N.outer.inside) := N4_1.closure_inner_subset hN hs
  have hpt : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
  have hptinj : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h
  have hcl : ∀ (U : Set ℂ) (w : ℂ), pt w ∈ closure (pt '' U) → w ∈ closure U := by
    intro U w h
    rw [hpt.closure_eq_preimage_closure_image U]
    exact h
  obtain ⟨w, rfl⟩ : ∃ w, s = pt w := by
    rcases s with _ | w
    · exact absurd hs hN.1.2.2.2.2.2.2.2
    · exact ⟨w, rfl⟩
  have hwi : w ∈ closure (points N.inner.inside) := hcl _ _ hs
  have hwO : w ∈ closure (points N.outer.inside) := hcl _ _ hsO
  have hemb : ∀ z ∈ closure (points N.outer.inside),
      X.embed (pt z) = pt (localCoord X.embed z) := fun z hz =>
    N4_1.embed_eq_pt_value hX (map_mem_closure OnePoint.continuous_coe hz (mapsTo_image _ _))
  rw [hemb w hwO] at hmem
  have hfrI : ∀ (C : Cap), C.valid → ∀ z : ℂ, pt z ∈ closure (onSphere C.inside) → z.im = 0 →
      z.re ∈ C.flat := by
    intro C hC z hz him
    rw [closure_eq_self_union_frontier, N4_1.frontier_of_valid hC] at hz
    have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    rcases hz with hz | hz | ⟨x, hx, hxz⟩
    · obtain ⟨y, hy, hyz⟩ := hz
      have hyH : y ∈ IGBlueprint.H := N4_1.inside_le_hWin hC hy
      rw [hptinj hyz] at hyH
      exact absurd (show (0 : ℝ) < z.im from hyH) (by rw [him]; exact lt_irrefl _)
    · obtain ⟨γ, -, -, hγ0, hγ1, hγH, htr⟩ := N37_3Cr.cap_arc hC
      rw [htr] at hz
      obtain ⟨u, hu, huz⟩ := hz
      have huz' : γ u = z := hptinj huz
      have hlr : C.l ≤ C.r := (hC.1.trans hC.2.1).le
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, hγ0] at huz'
        rw [← huz']
        exact ⟨le_rfl, hlr⟩
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · rw [h1, hγ1] at huz'
        rw [← huz']
        exact ⟨hlr, le_rfl⟩
      exact absurd (hγH u ⟨h0, h1⟩) (by rw [huz', him]; exact lt_irrefl _)
    · have : (x : ℂ) = z := hptinj hxz
      rw [← this]
      exact hx
  have him : 0 ≤ w.im := by
    have hsub : points N.outer.inside ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz =>
      le_of_lt (show (0 : ℝ) < z.im from N4_1.inside_le_hWin hN.2.2.1 hz)
    exact closure_minimal hsub (isClosed_le continuous_const Complex.continuous_im) hwO
  rcases lt_or_eq_of_le him with hwH | hw0
  · -- an interior point: the chart is open there
    have hwm : w ∈ points N.middle.inside := mem_middle_of_closure_inner hN hs hwH
    have hwo : w ∈ points N.outer.inside := N4_1.middle_subset_outer hN hwm
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 N.outer.inside.isOpen w hwo
    have hd : DifferentiableOn ℂ (localCoord X.embed) (ball w r) :=
      hX.2.2.2.2.2.2.1.mono hball
    have han : AnalyticOnNhd ℂ (localCoord X.embed) (ball w r) := hd.analyticOnNhd isOpen_ball
    have hinj := (N4_1.injOn_localCoord hX).mono hball
    have hopen : IsOpen (localCoord X.embed '' ball w r) := by
      rcases han.is_constant_or_isOpen (convex_ball w r).isPreconnected with ⟨c, hc⟩ | h
      · exfalso
        have h2 : w + (r / 2 : ℝ) ∈ ball w r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith)]
          linarith
        have := hinj h2 (mem_ball_self hr) (by rw [hc _ h2, hc _ (mem_ball_self hr)])
        have h3 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination this
        have h4 := Complex.ofReal_eq_zero.1 h3
        linarith
      · exact h _ Subset.rfl isOpen_ball
    refine open_misses_edge hM.1 hopen ?_ (mem_image_of_mem _ (mem_ball_self hr)) hmem
    rintro _ ⟨z, hz, rfl⟩
    exact map_mem_closure OnePoint.continuous_coe (hmap (subset_closure (hball hz)))
      (mapsTo_image _ _)
  · -- a real point: the calibrated wall map is strictly increasing
    have hwr : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [← hw0])
    have hx : w.re ∈ N.inner.flat := hfrI _ hN.1 w hs hw0.symm
    have hxo := N4_1.flat_mem_outer hN hx
    have hmono : StrictMonoOn X.wall N.outer.flat := hX.2.2.2.2.2.2.2.2.1
    have hwall : ∀ x ∈ N.outer.flat, X.embed (realPt x) = realPt (X.wall x) :=
      hX.2.2.2.2.2.2.2.2.2
    set wall := X.wall with hwalldef
    have hlrO : N.outer.l ≤ N.outer.r := (hN.2.2.1.1.trans hN.2.2.1.2.1).le
    have hval : ∀ x ∈ N.outer.flat, wall x ∈ M.inner.flat := by
      intro x hxf
      have hxc : (x : ℂ) ∈ closure (points N.outer.inside) :=
        hcl _ _ (N4_1.realPt_mem_closure hN.2.2.1 hxf)
      have h1 := hmap hxc
      have h2 : localCoord X.embed x = (wall x : ℂ) := by
        show value (X.embed (realPt x)) = _
        rw [hwall x hxf]
        rfl
      rw [h2] at h1
      have := hfrI _ hM.1 (wall x : ℂ)
        (map_mem_closure OnePoint.continuous_coe h1 (mapsTo_image _ _)) (by simp)
      simpa using this
    have hxf : w.re ∈ N.outer.flat := ⟨hxo.1.le, hxo.2.le⟩
    have hl : N.outer.l ∈ N.outer.flat := ⟨le_rfl, hlrO⟩
    have hr : N.outer.r ∈ N.outer.flat := ⟨hlrO, le_rfl⟩
    have h1 : M.inner.l < wall w.re := (hval _ hl).1.trans_lt (hmono hl hxf hxo.1)
    have h2 : wall w.re < M.inner.r := (hmono hxf hr hxo.2).trans_le (hval _ hr).2
    have h3 : localCoord X.embed w = (wall w.re : ℂ) := by
      rw [← hwr]
      show value (X.embed (realPt w.re)) = _
      rw [hwall _ hxf]
      rfl
    rw [h3] at hmem
    obtain ⟨γ, -, -, hγ0, hγ1, hγH, htr⟩ := N37_3Cr.cap_arc hM.1
    rw [htr] at hmem
    obtain ⟨u, hu, huz⟩ := hmem
    have huz' : γ u = (wall w.re : ℂ) := hptinj huz
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0, hγ0] at huz'
      exact h1.ne (Complex.ofReal_injective huz')
    rcases eq_or_lt_of_le hu.2 with h4 | h4
    · rw [h4, hγ1] at huz'
      exact h2.ne' (Complex.ofReal_injective huz')
    exact absurd (hγH u ⟨h0, h4⟩) (by rw [huz']; simp)

/-- **Segment and field read through the identity experiment of a second nest.** -/
theorem read_through {N M : Nest} (hN : N.valid) (hM : M.valid) {X : Launch} (hX : X.valid N)
    (hmap : MapsTo (localCoord X.embed) (closure (points N.outer.inside))
      (closure (points M.inner.inside))) {w : Word} (hw : w.ready) (k : ℝ) :
    (∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      X.segment N ((N4_6.idLaunch w).segment M c) = X.segment N c) ∧
    ∀ f : HField, coordField N.middle.inside (localCoord X.embed) X.arg (chi k)
      ((N4_6.idLaunch w).localField M k f) = X.localField N k f := by
  have hY : (N4_6.idLaunch w).valid M := N4_6.idLaunch_valid hM hw
  constructor
  · intro c h0 hc
    set E := X.embed '' N.inner.edge.trace with hE
    set F := M.inner.edge.trace with hF
    have hseg : (N4_6.idLaunch w).segment M c = c.through F := by
      have h1 := N4_1.launchRecordMap_segment hM hY h0 hc
      have h2 : ∀ z : Curve, N4_1.launchRecordMap M (N4_6.idLaunch w) z = z := by
        intro z
        unfold N4_1.launchRecordMap
        split
        · exact N1_1.map_id z
        · rfl
      rw [h2] at h1
      rw [h1, show (N4_6.idLaunch w).embed = id from rfl, image_id]
    have hd : Disjoint (c.through E).trace F :=
      (inner_misses_edge hN hM hX hmap).mono_left
        (N4_1.segment_trace_subset (N := N) hN hX h0 hc)
    have hthr : (c.through F).through E = c.through E :=
      N27_4.through_earlier (N4_1.isClosed_E hN hX) hd
    rw [hseg]
    exact congrArg (fun d : Curve => d.map (InverseOn X.embed
      (closure (onSphere N.outer.inside)))) hthr
  · intro f
    have hid : localCoord (id : SphereMap) = fun z => z := N27_3.localCoord_id
    have h1 : (N4_6.idLaunch w).localField M k f = coordField M.middle.inside
        (localCoord (id : SphereMap)) (fun _ => 0) (chi k) f := by
      rw [N27_3.idLaunch_localField hM]
      symm
      rw [N27_3.localCoord_id]
      exact N4_6.pullAdd_id (N4_1.inside_le_hWin hM.2.1) _ (fun _ => by simp) f
    rw [h1]
    have hmo := N4_1.middle_subset_outer hN
    have hX' := id hX
    obtain ⟨-, -, -, -, -, -, hd, hlift, -⟩ := hX'
    refine N14_1.coordField_comp_on (U := hWin) (V := M.middle.inside) (W := N.middle.inside)
      (j := localCoord X.embed) (c := X.arg) (chi k) ?_ ?_ ?_ continuousOn_const
      (hd.mono hmo) ((N4_1.injOn_localCoord hX).mono hmo) ?_ (hlift.1.mono hmo) ?_ ?_ f
    · rw [hid]; exact differentiableOn_id
    · rw [hid]; exact injOn_id _
    · rw [hid]; exact N4_1.inside_le_hWin hM.2.1
    · intro z hz
      have h2 := hmap (subset_closure (hmo hz))
      exact mem_middle_of_closure_inner hM
        (map_mem_closure OnePoint.continuous_coe h2 (mapsTo_image _ _))
        (N4_1.embed_pt hX (hmo hz)).2
    · intro z _; rw [hid]; rfl
    · intro z _
      show (0 : ℝ) + X.arg z = X.arg z
      ring

end IGBlueprint.Lib.N27_3
