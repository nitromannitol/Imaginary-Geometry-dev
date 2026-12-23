import IGBlueprint.Lib.N63_3FinAPre

/-!
# Node 63.3: the wall of the lower disk after the switch

`old_or`: a point of the line which goes to the open upper disk is on an old shore. `wall_out`: behind the switch the wall of the lower disk is not in
the open upper disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_1Fin (Phi olS ft pos olS_ok fr_iff ft_eq pos_ray fr)

variable {d : Host} {s : Side}

theorem vside_of {x : ℝ} (hx : x ≠ 0) : ∃ e : Side, 0 < e.sign * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨.left, by show 0 < (-1 : ℝ) * x; linarith⟩
  · exact ⟨.right, by show 0 < (1 : ℝ) * x; linarith⟩

/-- **A point of the line is on an old shore or on a fresh shore.** -/
theorem old_or (C : Ctx d) (x : ℝ) : ∃ e : Side, realPt x ∈ (olS (depth d) e).trace ∨ realPt x ∈ fr (depth d) e := by
  have he := C.dep
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨.left, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
    rw [N7_3Fin.realPt_zero]; exact (olS_ok he .left).2.1
  obtain ⟨e, h0⟩ := vside_of hx
  refine ⟨e, ?_⟩
  by_cases hs : ft (depth d) e = pole
  · left
    have h1 : olS (depth d) e = alongRay e := by unfold olS; rw [hs, N63_1Fin.through_pole]
    rw [h1, N7_3Fin.alongRay_trace]
    exact Or.inr ⟨x, h0.le, rfl⟩
  · rcases le_or_gt (e.sign * x) (e.sign * pos (depth d) e) with h | h
    · left
      have h1 : olS (depth d) e = (alongRay e).through {realPt (pos (depth d) e)} := by unfold olS; rw [ft_eq hs]
      rw [h1, (N63_1Fin.old_facts (pos_ray he hs)).2.2.2]
      exact ⟨x, ⟨h0.le, h⟩, rfl⟩
    · exact Or.inr ((fr_iff he).2 ⟨hs, h⟩)

/-- **Behind the switch the wall of the lower disk is not in the open upper disk.** -/
theorem wall_out (C : Ctx d) (hEd : Edg d) {φ q : ℝ} (hφ : Phi d (foot d s) = realPt φ) (h0 : φ ∈ s.ray) (hq : s.sign * φ < s.sign * q) :
    d.V.chartAt d.u (realPt q) ∉ onSphere (d.C.window d.z) := by
  intro hin
  have hI := N63_1Fin.phi_inc C.S C.R
  have hV := C.X.extV
  have hqs : 0 < s.sign * q := lt_trans h0 hq
  have hopen : IsOpen (onSphere (d.C.window d.z)) := N4_1.isOpen_onSphere _
  have h1 : realPt q ∈ closure (Phi d '' half) := by
    have h2 : ∀ᶠ w in 𝓝[closure half] (realPt q), d.V.chartAt d.u w ∈ onSphere (d.C.window d.z) :=
      (hV.2 _ (N7_3Fin.realPt_mem q)).eventually (hopen.mem_nhds hin)
    have h3 : ∀ᶠ w in 𝓝[half] (realPt q), w ∈ Phi d '' half := by
      filter_upwards [h2.filter_mono (nhdsWithin_mono _ subset_closure), self_mem_nhdsWithin] with w hw hw'
      have h4 : d.V.chartAt d.u w ∈ d.D := ⟨hw, hV.1.2.2.1.mapsTo hw'⟩
      obtain ⟨p, hp, e⟩ := C.R.2.2.2.2.1.1.1.2.2.1.surjOn h4
      have hp' := N63_1Fin.exch_up hp
      have e' : d.V.chartAt d.u (Phi d (exchange p)) = d.V.chartAt d.u w := by
        rw [← e]; show N63_1Fin.inD d (exchange (exchange p)) = _; rw [N63_1Fin.exch_exch]
      exact ⟨exchange p, hp', hV.1.2.2.1.injOn (hI.up hp') hw' e'⟩
    have hne : (𝓝[half] (realPt q)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N7_3Fin.realPt_mem q)
    exact mem_closure_iff_frequently.2 ((h3.frequently).filter_mono nhdsWithin_le_nhds)
  have hcl : IsClosed (Phi d '' closure half) := (N63_1Fin.compact_cl.image_of_continuousOn hI.cont).isClosed
  obtain ⟨p, hp, e⟩ := closure_minimal (image_mono subset_closure) hcl h1
  have h5 : common d p ∈ half := by
    obtain ⟨g1, g2⟩ := N63_1Fin.com_spec C.X C.R hp
    refine N63_1Fin.outC_of C.X C.hc g1 ?_
    rw [g2]; show d.V.chartAt d.u (Phi d p) ∈ _; rw [e]; exact hin
  rcases N7_3Fin.closed_cases hp with h6 | rfl | ⟨x, rfl⟩
  · exact N7_3Fin.realPt_not_half q (e ▸ hI.up h6)
  · rw [N63_1Fin.com_pole C.X C.hc C.R] at h5
    exact absurd h5 (by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e)
  obtain ⟨e', h7 | h7⟩ := old_or C x
  · obtain ⟨r, hr, h8⟩ := h7
    obtain ⟨g, -, g2, g3, g4⟩ := old_par C hEd e'
    have h9 : g r = q := N7_3Fin.realPt_inj (by rw [← g4 r hr, h8, e])
    have g5 : 0 ≤ e'.sign * g r := by
      have := g2.monotoneOn ⟨le_rfl, zero_le_one⟩ hr hr.1
      simp only [g3, mul_zero] at this; exact this
    have g6 := g2.monotoneOn hr ⟨zero_le_one, le_rfl⟩ hr.2
    rw [h9] at g5
    simp only [h9] at g6
    have h10 : e' = s := by
      cases e' <;> cases s <;> first | rfl | (simp only [Side.sign] at g5 hqs; linarith)
    subst h10
    have h11 : g 1 = φ := N7_3Fin.realPt_inj (by
      rw [← g4 1 ⟨zero_le_one, le_rfl⟩, ← hφ]; exact congrArg _ (olS_ok C.dep e').2.2.1)
    rw [h11] at g6
    exact absurd hq (not_lt.2 g6)
  · exact N63_1Fin.com_off C.X C.hc C.R C.S h7 h5

end IGBlueprint.Lib.N63_3Fin
