import IGBlueprint.Lib.N11_4SdjEnd

/-!
# Node 11.4, `JoinPart` of the walks: a walk between its two gates, and the reading down

`Cut2 Va Za Vb Zb F σ β`: the last visit `σ` of the gate `Va` at the first end and the first visit `β` of the gate `Vb` at the other
end; before `σ` and after `β` the walk is in the neighbourhoods `Za`, `Zb`. The record is the part between `σ` and `β`.
`flat_down`, `real_down`, `sev_down`, `fits_down`: a condition of the test at an end passes to a walk with the same record,
if the part of this walk beyond the gate satisfies the condition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj

local notation "I" => unitInterval

structure Cut2 (Va Za Vb Zb : Set Sph) (F : ℝ → Sph) (σ β : ℝ) : Prop where
  memσ : σ ∈ I
  memβ : β ∈ I
  lt : σ < β
  at_a : F σ ∈ Va
  at_b : F β ∈ Vb
  off_a : ∀ u ∈ I, σ < u → F u ∉ Va
  off_b : ∀ u ∈ I, u < β → F u ∉ Vb
  near_a : ∀ u ∈ Icc 0 σ, F u ∈ Za
  near_b : ∀ u ∈ Icc β 1, F u ∈ Zb
  disj : Disjoint Za Zb

variable {Va Wa Za Vb Wb Zb Vb' Zb' : Set Sph} {F F' G G' : ℝ → Sph} {σ τ β σ' β' ρ κ ρ' κ' θ ω : ℝ}

/-- The two times at one end lie before those at the other. -/
theorem cut2_of (h : EndAt Va Wa Za F σ τ) (h' : EndAt Vb Wb Zb (fun u => F (1 - u)) θ ω) (hd : Disjoint Za Zb) :
    Cut2 Va Za Vb Zb F σ (1 - θ) ∧ τ < 1 - ω := by
  have h1 : τ < 1 - ω := by
    by_contra hn
    have h2 := h'.near (1 - τ) ⟨by linarith [h.mem.2], by linarith [not_lt.1 hn]⟩
    rw [sub_sub_cancel] at h2
    exact disjoint_left.1 hd (h.near τ ⟨h.mem.1, le_rfl⟩) h2
  refine ⟨⟨h.memθ, flip_mem h'.memθ, by linarith [h.le.2, h'.le.2], h.at_v, h'.at_v, h.v_off, fun u hu hlt => ?_,
    fun u hu => h.near u ⟨hu.1, hu.2.trans h.le.2⟩, fun u hu => ?_, hd⟩, h1⟩
  · have := h'.v_off (1 - u) (flip_mem hu) (by linarith)
    rwa [sub_sub_cancel] at this
  · have := h'.near (1 - u) ⟨by linarith [hu.2], by linarith [hu.1, h'.le.2]⟩
    rwa [sub_sub_cancel] at this

theorem Cut2.flip (h : Cut2 Va Za Vb Zb F σ β) : Cut2 Vb Zb Va Za (fun u => F (1 - u)) (1 - β) (1 - σ) := by
  have e : ∀ x : ℝ, F (1 - (1 - x)) = F x := fun x => by rw [sub_sub_cancel]
  exact ⟨flip_mem h.memβ, flip_mem h.memσ, by linarith [h.lt], (e β).symm ▸ h.at_b, (e σ).symm ▸ h.at_a,
    fun u hu hlt => h.off_b _ (flip_mem hu) (by linarith), fun u hu hlt => h.off_a _ (flip_mem hu) (by linarith),
    fun u hu => h.near_b _ ⟨by linarith [hu.2], by linarith [hu.1]⟩, fun u hu => h.near_a _ ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    h.disj.symm⟩

theorem Cut2.away (h : Cut2 Va Za Vb Zb F σ β) {u : ℝ} (hu : u ∈ Icc β 1) : F u ∉ Za := fun hz =>
  disjoint_left.1 h.disj hz (h.near_b u hu)

/-- The first time is determined. -/
theorem Cut2.uniq (h : Cut2 Va Za Vb Zb F σ β) (h' : EndAt Va Wa Za F θ ω) : θ = σ :=
  le_antisymm (not_lt.1 fun h1 => h.off_a θ h'.memθ h1 h'.at_v) (not_lt.1 fun h1 => h'.v_off σ h.memσ h1 h.at_a)

theorem flat_down (hF : ContinuousOn F I) (hF' : ContinuousOn F' I) (h : Cut2 Va Za Vb Zb F σ β) (h' : Cut2 Va Za Vb Zb F' σ' β')
    (e : seg F σ β = seg F' σ' β') {R : Set Sph} (hR : ∀ u ∈ I, F' u ∈ Za → F' u ∈ R) (ho : ∀ u ∈ Icc 0 σ, F u ∈ R) :
    ∀ u ∈ I, F u ∈ Za → F u ∈ R := by
  intro u hu hz
  rcases le_total u σ with h1 | h1
  · exact ho u ⟨hu.1, h1⟩
  rcases le_total u β with h2 | h2
  · obtain ⟨u', hu', e1, -⟩ := seg_move hF hF' h.memσ h.memβ h'.memσ h'.memβ h'.lt.le e ⟨h1, h2⟩
    rw [e1] at hz ⊢
    exact hR u' (mem_I h'.memσ h'.memβ hu') hz
  · exact absurd hz (h.away ⟨h2, hu.2⟩)

/-- After a time of the record the walk is away from the end, if the other one is. -/
theorem off_down (hF : ContinuousOn F I) (hF' : ContinuousOn F' I) (h : Cut2 Va Za Vb Zb F σ β) (h' : Cut2 Va Za Vb Zb F' σ' β')
    {x u : ℝ} (hx : x ∈ Icc σ β) (hu : u ∈ Icc σ' β') (e : seg F x β = seg F' u β') (ho : ∀ t ∈ Icc u 1, F' t ∉ Za) :
    ∀ t ∈ Icc x 1, F t ∉ Za := by
  intro t ht
  rcases le_total t β with h1 | h1
  · obtain ⟨t', ht', e1, -⟩ := seg_move hF hF' (mem_I h.memσ h.memβ hx) h.memβ (mem_I h'.memσ h'.memβ hu) h'.memβ hu.2 e ⟨ht.1, h1⟩
    rw [e1]; exact ho t' ⟨ht'.1, ht'.2.trans h'.memβ.2⟩
  · exact h.away ⟨h1, ht.2⟩

theorem noReal_union {c d d' : Curve} {s : Side} (h : c.trace ⊆ d.trace ∪ d'.trace) (hd : noRealInterval d s)
    (hd' : noRealInterval d' s) : noRealInterval c s := by
  unfold noRealInterval at *
  by_contra hn
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hn
  have cl : IsClosed d'.realTrace := by
    have h1 : IsClosed d'.trace := (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont d')).isClosed
    exact h1.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  set U := interior (c.realTrace ∩ s.ray) with hU
  have sub : ∀ y ∈ U, (y ∈ d.realTrace ∨ y ∈ d'.realTrace) ∧ y ∈ s.ray := fun y hy => by
    have h1 := interior_subset hy
    exact ⟨h h1.1, h1.2⟩
  have h1 : U \ d'.realTrace = ∅ := by
    have h2 : U \ d'.realTrace ⊆ interior (d.realTrace ∩ s.ray) :=
      interior_maximal (fun y hy => ⟨((sub y hy.1).1.resolve_right hy.2), (sub y hy.1).2⟩) (isOpen_interior.sdiff cl)
    rw [hd] at h2
    exact subset_empty_iff.1 h2
  have h3 : U ⊆ interior (d'.realTrace ∩ s.ray) := interior_maximal (fun y hy => ⟨by
    by_contra h4
    have : y ∈ U \ d'.realTrace := ⟨hy, h4⟩
    rw [h1] at this; exact this, (sub y hy).2⟩) isOpen_interior
  rw [hd'] at h3
  exact h3 hx

theorem real_down {s : Side} (hF : ContinuousOn F I) (hF' : ContinuousOn F' I) (h : Cut2 Va Za Vb Zb F σ β)
    (h' : Cut2 Va Za Vb Zb F' σ' β') (e : seg F σ β = seg F' σ' β') (hR : noRealInterval (seg F 0 σ) s)
    (hn : ∃ u ∈ I, noRealInterval (seg F' 0 u) s ∧ ∀ t ∈ Icc u 1, F' t ∉ Za) :
    ∃ u ∈ I, noRealInterval (seg F 0 u) s ∧ ∀ t ∈ Icc u 1, F t ∉ Za := by
  obtain ⟨u₀, hu₀, n₀, o₀⟩ := hn
  have h1 : σ' < u₀ := not_le.1 fun h1 => o₀ σ' ⟨h1, h'.memσ.2⟩ (h'.near_a _ ⟨h'.memσ.1, le_rfl⟩)
  obtain ⟨u, hu, n, o⟩ : ∃ u ∈ Icc σ' β', noRealInterval (seg F' 0 u) s ∧ ∀ t ∈ Icc u 1, F' t ∉ Za := by
    rcases le_total u₀ β' with h2 | h2
    · exact ⟨u₀, ⟨h1.le, h2⟩, n₀, o₀⟩
    · refine ⟨β', ⟨h'.lt.le, le_rfl⟩, N11_4.noRealInterval_mono (fun q hq => ?_) n₀, fun t ht => h'.away ht⟩
      obtain ⟨t, ht, rfl⟩ := (seg_mem hF' I0 h'.memβ h'.memβ.1).1 hq
      exact (seg_mem hF' I0 hu₀ hu₀.1).2 ⟨t, ⟨ht.1, ht.2.trans h2⟩, rfl⟩
  have huI := mem_I h'.memσ h'.memβ hu
  obtain ⟨x, hx, -, e2, e3⟩ := seg_move hF' hF h'.memσ h'.memβ h.memσ h.memβ h.lt.le e.symm hu
  have hxI := mem_I h.memσ h.memβ hx
  refine ⟨x, hxI, noReal_union (d := seg F 0 σ) (d' := seg F' 0 u) (fun q hq => ?_) hR n, off_down hF hF' h h' hx hu e3.symm o⟩
  obtain ⟨t, ht, rfl⟩ := (seg_mem hF I0 hxI hxI.1).1 hq
  rcases le_total t σ with h2 | h2
  · exact Or.inl ((seg_mem hF I0 h.memσ h.memσ.1).2 ⟨t, ⟨ht.1, h2⟩, rfl⟩)
  · obtain ⟨t', ht', e4, -⟩ := seg_move hF hF' h.memσ hxI h'.memσ huI hu.1 e2.symm ⟨h2, ht.2⟩
    exact Or.inr ((seg_mem hF' I0 huI huI.1).2 ⟨t', ⟨h'.memσ.1.trans ht'.1, ht'.2⟩, e4.symm⟩)

/-- A common part can be taken to end before the other end. -/
theorem sev_short (hF : ContinuousOn F I) (hG : ContinuousOn G I) (h : Cut2 Va Za Vb Zb F σ β) (h' : Cut2 Va Za Vb' Zb' G ρ κ)
    {u v : ℝ} (hs : Sev Za F G u v) : ∃ u v, Sev Za F G u v ∧ u ≤ β ∧ v ≤ κ := by
  have one : ∃ u v, Sev Za F G u v ∧ u ≤ β := by
    rcases le_total u β with h1 | h1
    · exact ⟨u, v, hs, h1⟩
    · obtain ⟨v', -, h2⟩ := hs.cut hF hG (w := β) ⟨h.memβ.1, h1⟩ fun t ht => h.away ⟨ht.1, ht.2.trans hs.1.2⟩
      exact ⟨β, v', h2, le_rfl⟩
  obtain ⟨u, v, hs, h1⟩ := one
  rcases le_total v κ with h2 | h2
  · exact ⟨u, v, hs, h1, h2⟩
  · obtain ⟨u', h3, h4⟩ := hs.symm.cut hG hF (w := κ) ⟨h'.memβ.1, h2⟩ fun t ht => h'.away ⟨ht.1, ht.2.trans hs.2.1.2⟩
    exact ⟨u', κ, h4.symm, h3.2.trans h1, le_rfl⟩

/-- **Common visits near an end pass to walks with the same records and the same part beyond the gate.** -/
theorem sev_down (hF : ContinuousOn F I) (hF' : ContinuousOn F' I) (hG : ContinuousOn G I) (hG' : ContinuousOn G' I) (iG' : InjOn G' I)
    (h : Cut2 Va Za Vb Zb F σ β) (h' : Cut2 Va Za Vb Zb F' σ' β') (g : Cut2 Va Za Vb' Zb' G ρ κ) (g' : Cut2 Va Za Vb' Zb' G' ρ' κ')
    (e : seg F σ β = seg F' σ' β') (e' : seg G ρ κ = seg G' ρ' κ') (eo : seg F 0 σ = seg G 0 ρ)
    (hs : ∃ u v, Sev Za F' G' u v) : ∃ u v, Sev Za F G u v := by
  obtain ⟨u₀, v₀, hs₀⟩ := hs
  obtain ⟨u, v, hs, hu, hv⟩ := sev_short hF' hG' h' g' hs₀
  have h1 : σ' < u := hs.le h'.memσ (h'.near_a _ ⟨h'.memσ.1, le_rfl⟩)
  have h2 : ρ' < v := hs.symm.le g'.memσ (g'.near_a _ ⟨g'.memσ.1, le_rfl⟩)
  obtain ⟨uI, vI, es, o1, o2⟩ := hs
  -- the gate is left at the same time
  obtain ⟨v1, hv1, e1, -, e2⟩ := seg_move hF' hG' I0 uI I0 vI vI.1 es ⟨h'.memσ.1, h1.le⟩
  have hv1I := mem_I I0 vI hv1
  have h3 : v1 ≤ ρ' := not_lt.1 fun h3 => g'.off_a v1 hv1I h3 (e1 ▸ h'.at_a)
  have h4 : v1 = ρ' := by
    obtain ⟨u1, hu1, e3, -⟩ := seg_move hG' hF' hv1I vI h'.memσ uI h1.le e2.symm ⟨h3, h2.le⟩
    have h5 : u1 = σ' := le_antisymm (not_lt.1 fun h5 => h'.off_a u1 (mem_I h'.memσ uI hu1) h5 (e3 ▸ g'.at_a)) hu1.1
    exact iG' hv1I g'.memσ (by rw [e3, h5, e1])
  rw [h4] at e2
  -- the times on the other two walks
  obtain ⟨x, hx, -, e5, e6⟩ := seg_move hF' hF h'.memσ h'.memβ h.memσ h.memβ h.lt.le e.symm ⟨h1.le, hu⟩
  obtain ⟨z, hz, -, e7, e8⟩ := seg_move hG' hG g'.memσ g'.memβ g.memσ g.memβ g.lt.le e'.symm ⟨h2.le, hv⟩
  have hxI := mem_I h.memσ h.memβ hx
  have hzI := mem_I g.memσ g.memβ hz
  exact ⟨x, z, hxI, hzI, seg_glue hF hG I0 hxI ⟨h.memσ.1, hx.1⟩ I0 hzI ⟨g.memσ.1, hz.1⟩ eo (e5.symm.trans (e2.trans e7)),
    off_down hF hF' h h' hx ⟨h1.le, hu⟩ e6.symm o1, off_down hG hG' g g' hz ⟨h2.le, hv⟩ e8.symm o2⟩

/-- **The test of a label passes to a walk with the same record, if its part beyond the gate runs in the tube.** -/
theorem fits_down {A : ArcLabel} {e : End} {L h₀ : ℝ} (O : TubeOK (wide A) e L) {c c' : Curve} (hh : halfChord c) (sc : c.Simple)
    (hh' : halfChord c') (hF : ContinuousOn F I) (iF : InjOn F I) (hF' : ContinuousOn F' I) (iF' : InjOn F' I)
    (hc : e.outward c = seg F 0 1) (hc' : e.outward c' = seg F' 0 1)
    (h : Cut2 (A.gate e h₀) (e.near (h₀ - 40 * L)) Vb Zb F σ β) (h' : Cut2 (A.gate e h₀) (e.near (h₀ - 40 * L)) Vb Zb F' σ' β')
    (er : seg F σ β = seg F' σ' β') (hf : A.broad.follows (seg (fun u => zm e h₀ (F u)) σ 0)) (hu : A.fits e h₀ false c') :
    A.fits e h₀ false c := by
  obtain ⟨θ, ω, E, -⟩ := endAt_box O hh' hF' hc' hu
  have e1 := h'.uniq E
  subst e1
  have B : BoxAt A.B (fun u => zm e h₀ (F' u)) θ ω := ⟨E.le, E.mem, mem_gate.1 E.at_v, mem_gateW.1 E.at_w,
    fun u hu h1 h2 => E.w_off u hu h1 (mem_gateW.2 h2), fun u hu h1 h2 => E.v_off u hu h1 (mem_gate.2 h2)⟩
  have far : ∀ q, q ∉ e.near (h₀ - 40 * L) → zm e h₀ q ∉ e.near (-40 * L) := fun q hq h1 => hq (by
    have := (zoom_mem_near e h₀ _ _).1 h1
    rwa [neg_mul, ← sub_eq_add_neg] at this)
  have hm : seg (fun u => zm e h₀ (F u)) σ β = seg (fun u => zm e h₀ (F' u)) θ β' := by
    rw [← zoom_seg e h₀ hF h.memσ h.memβ, ← zoom_seg e h₀ hF' h'.memσ h'.memβ, er]
  exact (wide_fits A e h₀ true c).1 (uses_splice' O (zcont e h₀ hF) (zinj e h₀ iF) (zcont e h₀ hF') (zinj e h₀ iF')
    (cF := zoomEnd e h₀ c) (cG := zoomEnd e h₀ c') (N6_5.halfChord_map_dilation hh (Real.exp_pos _))
    (N11_4ProtectedStroke.simple_zoom _ _ sc) (N6_5.halfChord_map_dilation hh' (Real.exp_pos _)) (out_zoom hF hc) (out_zoom hF' hc') hu
    h.memσ.1 h.lt.le h.memβ.2 B h'.lt.le h'.memβ.2 hm (mem_gate.1 h.at_a) hf
    (tube_near O (zcont e h₀ hF) (half_zoom hh hF hc) h.memσ hf) (fun u hu => far _ (h.away hu)) fun u hu => far _ (h'.away hu))

end IGBlueprint.Lib.N11_4Sdj

end
