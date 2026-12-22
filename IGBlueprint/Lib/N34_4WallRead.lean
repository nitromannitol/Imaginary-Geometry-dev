import IGBlueprint.Lib.N34_4ChordHits
import IGBlueprint.Lib.N34_4CofinalGeom
import IGBlueprint.Lib.N29_5Crosses

/-! Wall contacts of node 34.4, the deterministic part: in a lens of the first wall from the far
past to the far future, hits of the two boundary rays near both ends by the traversal of a line
are contacts of that line with both sheets, arbitrarily far back and ahead. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5

/-- A based, scaled lens of the slit of the first wall, from the far past to the far future. -/
def SlitLens (p : Seed) (u : ℝ) (a : Ray) (j : Lens) : Prop :=
  j.based p u a ∧ j.scaled ∧ j.entry = pt (-1) ∧ j.exit = pt 1

/-- A point of the packed line near its first end has an early time. -/
theorem contacts_of_closure {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (e : ℝ)
    (he : e = 0 ∨ e = 1)
    (H : packedPath f e ∈
      closure (packedPath f '' Icc 0 1 ∩ packedPath g '' Ioo 0 1)) (τ : Set ℝ)
    (hτ : IsCompact τ) (hτ1 : τ ⊆ Icc 0 1) (heτ : e ∉ τ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, t ∉ τ ∧ f (logit t) ∈ range g := by
  have hF := line_facts hf
  have hG := line_facts hg
  have he1 : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl <;> simp
  have hclosed : IsClosed (packedPath f '' τ) :=
    (hτ.image_of_continuousOn (hF.1.mono hτ1)).isClosed
  have hnot : packedPath f e ∉ packedPath f '' τ := by
    rintro ⟨t, ht, h⟩
    exact heτ (hF.2 (hτ1 ht) he1 h ▸ ht)
  obtain ⟨y, hyU, ⟨t, ht, rfl⟩, ⟨r, hr, hrt⟩⟩ :=
    mem_closure_iff.1 H _ hclosed.isOpen_compl hnot
  have hend : ∀ w : ℝ, w = 0 ∨ w = 1 → packedPath f w = packedPath g w := by
    rintro w (rfl | rfl) <;> simp [packedPath, phi_zero, phi_one]
  have hne : ∀ w : ℝ, w = 0 ∨ w = 1 → t ≠ w := by
    intro w hw h
    have hw1 : w ∈ Icc (0 : ℝ) 1 := by rcases hw with rfl | rfl <;> simp
    have h' : packedPath g r = packedPath g w := by rw [hrt, h, hend w hw]
    have := hG.2 ⟨hr.1.le, hr.2.le⟩ hw1 h'
    rcases hw with rfl | rfl
    · exact hr.1.ne' this
    · exact hr.2.ne this
  have ht' : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (hne 0 (Or.inl rfl)).symm, lt_of_le_of_ne ht.2 (hne 1 (Or.inr rfl))⟩
  refine ⟨t, ht', fun h => hyU ⟨t, h, rfl⟩, logit r, ?_⟩
  have h : phi g r = phi f t := OnePoint.coe_injective hrt
  rw [phi_of_mem g hr, phi_of_mem f ht'] at h
  exact dia_injective h

/-- Points of the packed line accumulating at both ends give contacts cofinal both ways. -/
theorem cof_of_closure {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (H0 : pt (-1) ∈ closure (packedPath f '' Icc 0 1 ∩ packedPath g '' Ioo 0 1))
    (H1 : pt 1 ∈ closure (packedPath f '' Icc 0 1 ∩ packedPath g '' Ioo 0 1)) :
    Cof f g := by
  have e0 : packedPath f 0 = pt (-1) := by simp [packedPath, phi_zero]
  have e1 : packedPath f 1 = pt 1 := by simp [packedPath, phi_one]
  intro T
  have hT := logistic_mem T
  constructor
  · obtain ⟨t, ht, htτ, hm⟩ := contacts_of_closure hf hg 0 (Or.inl rfl) (e0 ▸ H0)
      (Icc (logistic T) 1) isCompact_Icc (Icc_subset_Icc_left hT.1.le)
      (fun h => (not_le.2 hT.1) h.1)
    have htl : t < logistic T := by
      by_contra h
      exact htτ ⟨not_lt.1 h, ht.2.le⟩
    refine ⟨logit t, ?_, hm⟩
    have := logit_lt_logit ht hT htl
    rwa [logit_logistic] at this
  · obtain ⟨t, ht, htτ, hm⟩ := contacts_of_closure hf hg 1 (Or.inr rfl) (e1 ▸ H1)
      (Icc 0 (logistic T)) isCompact_Icc (Icc_subset_Icc_right hT.2.le)
      (fun h => (not_le.2 hT.2) h.2)
    have htl : logistic T < t := by
      by_contra h
      exact htτ ⟨ht.1.le, not_lt.1 h⟩
    refine ⟨logit t, ?_, hm⟩
    have := logit_lt_logit hT ht htl
    rwa [logit_logistic] at this

theorem readBack (p : Seed) (u v : ℝ) (a b : Ray) (j : Lens) (hj : SlitLens p u a j)
    (hin : (sheets p v b 0).packedLine.trace ⊆ closure j.room)
    (ha0 : (sheets p u a 0).line) (ha1 : (sheets p u a 1).line) (hb : (sheets p v b 0).line)
    (hh : HitsEnds (j.transit p v b)) :
    Cof (sheets p u a 0).pos (sheets p v b 0).pos ∧
      Cof (sheets p u a 1).pos (sheets p v b 0).pos := by
  obtain ⟨⟨⟨hvalid, -, hwalls⟩, -⟩, -, hen, hex⟩ := hj
  obtain ⟨-, -, hcont, hbij, -⟩ := hvalid
  have hfa0 := properLine_of_line ha0
  have hfa1 := properLine_of_line ha1
  have hfb := properLine_of_line hb
  set F := packedPath (sheets p v b 0).pos with hF
  have hFf := line_facts hfb
  have hcb := curve_facts hFf.1 hFf.2
  have F0 : F 0 = pt (-1) := by simp [hF, packedPath, phi_zero]
  have F1 : F 1 = pt 1 := by simp [hF, packedPath, phi_one]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have htrb : (sheets p v b 0).packedLine.trace = F '' Icc 0 1 := by
    rw [packedLine_eq]
    exact hcb.2.1
  have hbtw : ((sheets p v b 0).packedLine.between j.entry j.exit).trace = F '' Icc 0 1 := by
    rw [hen, hex, ← F0, ← F1, packedLine_eq]
    exact hcb.2.2.2.1 0 h01 1 h11 zero_le_one
  have hsub : F '' Icc 0 1 ⊆ j.chart '' closure half := by
    rw [hbij.image_eq, ← htrb]
    exact hin
  set G := InverseOn j.chart (closure half) with hG
  have hinv : ∀ y ∈ j.chart '' closure half, G y ∈ closure half ∧ j.chart (G y) = y := by
    rintro y ⟨x, hx, rfl⟩
    exact Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ j.chart z = j.chart x)
      ⟨x, hx, rfl⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hGc : ContinuousOn G (F '' Icc 0 1) := by
    refine ContinuousOn.mono ?_ hsub
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨j.chart '' (C ∩ closure half),
      ((hK.inter_left hC).image_of_continuousOn (hcont.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨G y, ⟨hy, (hinv y hy').1⟩, (hinv y hy').2⟩, hy'⟩
    · rintro ⟨⟨x, ⟨hxC, hx⟩, rfl⟩, hy'⟩
      have hGx : G (j.chart x) = x := hbij.injOn (hinv _ hy').1 hx (hinv _ hy').2
      exact ⟨show G (j.chart x) ∈ C from hGx.symm ▸ hxC, hy'⟩
  have htr : (j.transit p v b).trace = G '' (F '' Icc 0 1) := by
    have htc : (j.transit p v b) =
        (((sheets p v b 0).packedLine.between j.entry j.exit).map G) := rfl
    set c := (sheets p v b 0).packedLine.between j.entry j.exit with hc
    have hcont' : ContinuousOn G c.trace := by rw [hbtw]; exact hGc
    have h : (c.map G).trace = G '' c.trace := by
      show (Curve.ofFun (G ∘ c.run)).trace = _
      rw [N30_2Trace.trace_ofFun (hcont'.comp (N1_2.continuousOn_run c) (mapsTo_image _ _)),
        image_comp]
      rfl
    rw [htc, h, hbtw]
  have key : ∀ s : Side, ∀ z : Sph, z ∈ closure half →
      z ∈ closure ((j.transit p v b).trace ∩ s.physicalRay) →
      j.chart z ∈ closure (F '' Icc 0 1 ∩ bank j.chart s) := by
    intro s z hz h
    have hsubT : (j.transit p v b).trace ∩ s.physicalRay ⊆ closure half := by
      rintro w ⟨hw, -⟩
      rw [htr] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      exact (hinv y (hsub hy)).1
    have hc := (hcont z hz).mono hsubT
    refine closure_mono ?_ (hc.mem_closure_image h)
    rintro _ ⟨w, ⟨hw, hws⟩, rfl⟩
    refine ⟨?_, w, hws, rfl⟩
    rw [htr] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    rw [(hinv y (hsub hy)).2]
    exact hy
  have h0H : (pt 0 : Sph) ∈ closure half := by
    have h : (0 : ℂ) ∈ closure H := by
      show (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOf_lt_im]
      simp
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨0, h, rfl⟩
  have hpH : pole ∈ closure half := N17_2Chart.pole_mem
  have bankEq : ∀ d : Passage, ProperLine d.pos →
      d.packedLine.precedes j.entry j.exit →
      (d.packedLine.between j.entry j.exit).openTrace = packedPath d.pos '' Ioo 0 1 := by
    intro d hd _
    have hdf := line_facts hd
    have e0 : packedPath d.pos 0 = pt (-1) := by simp [packedPath, phi_zero]
    have e1 : packedPath d.pos 1 = pt 1 := by simp [packedPath, phi_one]
    rw [hen, hex, ← e0, ← e1, packedLine_eq]
    exact (curve_facts hdf.1 hdf.2).2.2.2.2 0 h01 1 h11 zero_lt_one
  obtain ⟨hp0, hp1, hR, hL⟩ := hwalls
  rw [bankEq _ hfa0 hp0] at hR
  rw [bankEq _ hfa1 hp1] at hL
  have side : ∀ (s : Side) (d : Passage), ProperLine d.pos →
      packedPath d.pos '' Ioo 0 1 = bank j.chart s → Cof d.pos (sheets p v b 0).pos := by
    intro s d hd hbank
    refine Cof.symm hfb hd (cof_of_closure hfb hd ?_ ?_)
    · have h := key s _ h0H (hh s).1
      rw [show j.chart (pt 0) = j.entry from rfl, hen, ← hbank] at h
      exact h
    · have h := key s _ hpH (hh s).2
      rw [show j.chart pole = j.exit from rfl, hex, ← hbank] at h
      exact h
  exact ⟨side .right _ hfa0 hR, side .left _ hfa1 hL⟩

end IGBlueprint.Lib.N34_4
