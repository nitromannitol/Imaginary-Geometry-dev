import IGBlueprint.Lib.N72_4FinFstFol
import IGBlueprint.Lib.N6_3FinReach

/-!
# Node 72.4, part 5: the time change of the second line

`exists_rides`: up to its first contact with the first line, the second line runs along the image of the chord of the pocket, in a strictly increasing time `ω`, and at the contact the chord
lands on the line left of `-ρ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (koe sym_koe koe_mem openSide pocket_finite Follows)
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd)
open IGBlueprint.Lib.N65_1Fin (MarkSet)

variable {k b r μ ρ : ℝ} {q : Pocket} {c : Curve}

/-- **The second line follows the chord of the pocket up to its first contact with the first line.** -/
theorem exists_rides {U : Set (Word × (Curve × HField))} (hU : MarkSet k U) (hS : Sees r μ c q ρ) {e d : Curve} {h : HField} {w v : Word}
    (h1 : (w, e, frd k q ρ b h) ∈ U) (h2 : (v, d, snf k r b h) ∈ U) (hpole : e.run 1 = pole) {t₀ : ℝ} (ht : t₀ ∈ Ioo (0:ℝ) 1)
    (hhit : translate (r:ℂ) (d.run t₀) ∈ c.trace) (hhalf : translate (r:ℂ) (d.run t₀) ∈ half) (hbef : ∀ s ∈ Ico 0 t₀, translate (r:ℂ) (d.run s) ∉ c.trace) :
    ∃ ω, Rides r ρ q e d t₀ ω := by
  have hρ : 0 < ρ := one_pos.trans_le hS.one
  have e1 : q.side.sign = 1 := by rw [hS.side]; rfl
  have e2 : (q.side.sign * ρ : ℝ) = ρ := by rw [e1, one_mul]
  obtain ⟨hcont, hinj, hmaps, -, hreal⟩ := N5_2L.pocket_chart hS.pock
  obtain ⟨he, hes⟩ : e.trace ⊆ closure half ∧ e.Simple := ⟨(hU.good _ h1).1.upper, (hU.good _ h1).1.simple⟩
  have he0 : e.run 0 = pt 0 := (hU.good _ h1).1.start
  have hd0 : d.run 0 = pt 0 := (hU.good _ h2).1.start
  have hds : d.Simple := (hU.good _ h2).1.simple
  have hec := (N17_2Window.continuous_run e).continuousOn (s := unitInterval)
  have hdc := (N17_2Window.continuous_run d)
  have hI : Icc (0:ℝ) 1 = unitInterval := rfl
  -- the first time on the closed ray
  obtain ⟨t₁, ht₁, hon, hbefe⟩ : ∃ t₁ ∈ Icc (0:ℝ) 1, e.run t₁ ∈ N5_2Fin.flk .left ρ ∧ ∀ t ∈ Ico 0 t₁, e.run t ∉ N5_2Fin.flk .left ρ := by
    have hcl : IsClosed (Icc (0:ℝ) 1 ∩ e.run ⁻¹' N5_2Fin.flk .left ρ) := isClosed_Icc.inter ((N5_2Fin.isClosed_flk _ _).preimage (N17_2Window.continuous_run e))
    have hne : (Icc (0:ℝ) 1 ∩ e.run ⁻¹' N5_2Fin.flk .left ρ).Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl hpole⟩
    have hbd : BddBelow (Icc (0:ℝ) 1 ∩ e.run ⁻¹' N5_2Fin.flk .left ρ) := ⟨0, fun x hx => hx.1.1⟩
    have hm := hcl.csInf_mem hne hbd
    exact ⟨_, hm.1, hm.2, fun t ht hmem => (csInf_le hbd ⟨⟨ht.1, ht.2.le.trans hm.1.2⟩, hmem⟩).not_gt ht.2⟩
  have ht₁0 : 0 < t₁ := by
    refine ht₁.1.lt_of_ne fun h0 => ?_
    rw [← h0, he0] at hon
    have h3 : (pt 0 : Sph) = realPt 0 := by simp [realPt]
    rw [h3] at hon
    have := N5_2Fin.realPt_mem_flk.1 hon
    simp only [mul_zero] at this; linarith
  have hoff := fun t (ht : t ∈ Ico 0 t₁) => off_ray hS (he ⟨t, ⟨ht.1, ht.2.le.trans ht₁.2⟩, rfl⟩) (hbefe t ht)
  -- the followed part
  obtain ⟨F, θ, θ', hθ, hθ', hrel, hfld⟩ := fst_fields (k := k) (b := b) hS
  have hfol : ∀ s ∈ Ioo (0:ℝ) 1, Follow (koe 1 ρ) F e d s := by
    refine (hU.same _ h1 _ h2 (koe 1 ρ) θ F θ' 0 hθ hθ' ?_).2 rfl
    rw [N25_2Pin.shift_zero]; exact hfld h
  obtain ⟨s, hs, hsP, hsb⟩ := N6_3Fin.reach_point hS.pock (y₀ := r) hρ (rad := N5_2Fin.rad 1) (N5_2Fin.rad_mono one_pos)
    (fun x hx => N5_2Fin.rad_exists hx) (e := e) (d := d) he ht₁0 ht₁ (fun t ht => (hoff t ht).1)
    (fun m => follows_of hS hθ hθ' hrel he ⟨N5_2Fin.rad_pos le_rfl m, N5_2Fin.rad_lt_one one_pos m⟩ (hfol _ ⟨N5_2Fin.rad_pos le_rfl m, N5_2Fin.rad_lt_one one_pos m⟩))
  rw [e2] at hsP hsb
  -- the end of the followed part is on the first line
  have hends := ends_real hS
  have hplus : q.chart (translate (ρ:ℂ) (e.run t₁)) ∈ c.trace ∧ (q.chart (translate (ρ:ℂ) (e.run t₁)) ∈ half → ∃ y < -ρ, e.run t₁ = realPt y) := by
    have hfst : q.first ∈ unitInterval := ⟨hS.pock.1, hS.pock.2.1.le.trans hS.pock.2.2.1⟩
    have hlst : q.last ∈ unitInterval := ⟨hS.pock.1.trans hS.pock.2.1.le, hS.pock.2.2.1⟩
    rcases hon with h3 | ⟨y, hy, h3⟩
    · rw [h3]
      have e3 : translate (ρ:ℂ) pole = pole := rfl
      rw [e3, N5_3Fin.chart_pole hS.pock]
      exact ⟨⟨_, hlst, rfl⟩, fun h4 => absurd h4 (notMem_half hends.2)⟩
    · have hy' : y ≤ -ρ := by
        have : ρ ≤ -1 * y := hy
        linarith
      rw [← h3, N5_2Fin.translate_realPt]
      rcases hy'.lt_or_eq with h4 | h4
      · refine ⟨?_, fun _ => ⟨y, h4, rfl⟩⟩
        have h5 : q.chart (realPt (y + ρ)) ∈ bank q.chart q.side.opp := by
          refine ⟨_, ⟨y + ρ, ?_, rfl⟩, rfl⟩
          rw [hS.side]
          show 0 < (-1:ℝ) * (y + ρ)
          linarith
        rw [hS.pock.2.2.2.2.2.2.2.1] at h5
        obtain ⟨u, hu, h6⟩ := h5
        have h7 : q.chart (realPt (y + ρ)) ∈ (q.arc c).trace := ⟨u, ⟨hu.1.le, hu.2.le⟩, h6⟩
        have h8 : (q.arc c).trace = c.run '' Icc q.first q.last := N15_1.trace_part c hS.pock.1 hS.pock.2.1.le hS.pock.2.2.1
        rw [h8] at h7
        obtain ⟨u', hu', h9⟩ := h7
        exact ⟨u', ⟨hS.pock.1.trans hu'.1, hu'.2.trans hS.pock.2.2.1⟩, h9⟩
      · have e3 : realPt (y + ρ) = pt 0 := by rw [h4]; simp [realPt]
        rw [e3, N5_3Fin.chart_zero hS.pock]
        exact ⟨⟨_, hfst, rfl⟩, fun h4 => absurd h4 (notMem_half hends.1)⟩
  have hst : s = t₀ := by
    refine le_antisymm (not_lt.1 fun h3 => ?_) (not_lt.1 fun h3 => ?_)
    · obtain ⟨u', hu', h4⟩ := hsb t₀ ⟨ht.1.le, h3⟩
      exact (hoff u' hu').2.1 (h4 ▸ hhit)
    · exact hbef s ⟨hs.1, h3⟩ (hsP ▸ hplus.1)
  subst hst
  obtain ⟨y, hy, hyt⟩ := hplus.2 (hsP ▸ hhalf)
  -- the time change
  set G : ℝ → Sph := fun t => q.chart (translate (ρ:ℂ) (e.run t)) with hG
  have htr : MapsTo (translate (ρ:ℂ)) (closure half) (closure half) := N5_2L.translate_closure (Complex.ofReal_im _)
  have hsub1 : Icc 0 t₁ ⊆ unitInterval := Icc_subset_Icc_right ht₁.2
  have hGc : ContinuousOn G (Icc 0 t₁) := hcont.comp ((N5_2.continuous_translate _).comp_continuousOn (hec.mono hsub1)) fun t ht => htr (he ⟨t, hsub1 ht, rfl⟩)
  have hGi : InjOn G (Icc 0 t₁) := fun u hu u' hu' h3 =>
    hes (hsub1 hu) (hsub1 hu') (N5_2L.translate_injective _ (hinj (htr (he ⟨u, hsub1 hu, rfl⟩)) (htr (he ⟨u', hsub1 hu', rfl⟩)) h3))
  have hrange : ∀ u ∈ Icc 0 s, ∃ u' ∈ Icc 0 t₁, G u' = translate (r:ℂ) (d.run u) := fun u hu => by
    rcases hu.2.lt_or_eq with h3 | h3
    · obtain ⟨u', hu', h4⟩ := hsb u ⟨hu.1, h3⟩; exact ⟨u', ⟨hu'.1, hu'.2.le⟩, h4.symm⟩
    · exact ⟨t₁, ⟨ht₁0.le, le_rfl⟩, by rw [h3]; exact hsP.symm⟩
  choose! ω hω hωG using hrange
  have hωc : ContinuousOn ω (Icc 0 s) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨(fun u => translate (r:ℂ) (d.run u)) ⁻¹' (G '' (C ∩ Icc 0 t₁)), ?_, ?_⟩
    · refine IsClosed.preimage ((N5_2.continuous_translate _).comp hdc) ?_
      exact ((isCompact_Icc.inter_left hC).image_of_continuousOn (hGc.mono inter_subset_right)).isClosed
    · ext u; constructor
      · rintro ⟨h3, h4⟩; exact ⟨⟨ω u, ⟨h3, hω u h4⟩, hωG u h4⟩, h4⟩
      · rintro ⟨⟨u', ⟨h3, h5⟩, h6⟩, h4⟩
        have : u' = ω u := hGi h5 (hω u h4) (h6.trans (hωG u h4).symm)
        exact ⟨by show ω u ∈ C; rw [← this]; exact h3, h4⟩
  have hωi : InjOn ω (Icc 0 s) := fun u hu u' hu' h3 => by
    refine hds ⟨hu.1, hu.2.trans hs.2⟩ ⟨hu'.1, hu'.2.trans hs.2⟩ (N5_2L.translate_injective (r:ℂ) ?_)
    rw [← hωG u hu, ← hωG u' hu', h3]
  have h0s : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl, ht.1.le⟩
  have hss : s ∈ Icc 0 s := ⟨ht.1.le, le_rfl⟩
  have hω0 : ω 0 = 0 := by
    refine hGi (hω 0 h0s) ⟨le_rfl, ht₁0.le⟩ ?_
    rw [hωG 0 h0s, hG]
    show translate (r:ℂ) (d.run 0) = q.chart (translate (ρ:ℂ) (e.run 0))
    have e3 : ∀ x : ℝ, translate (x:ℂ) (pt 0) = realPt x := fun x => by show pt (0 + (x:ℂ)) = _; rw [zero_add]; rfl
    rw [he0, hd0, e3, e3, hreal ρ (hS.ray hρ), hS.root]
  have hω1 : ω s = t₁ := hGi (hω s hss) ⟨ht₁0.le, le_rfl⟩ ((hωG s hss).trans hsP)
  refine ⟨ω, hωc, ContinuousOn.strictMonoOn_of_injOn_Icc ht.1.le (by rw [hω0, hω1]; exact ht₁0.le) hωc hωi, hω0, ?_, fun u hu => (hωG u hu).symm, fun u hu h3 => ?_, ⟨y, hy, by rw [hω1]; exact hyt⟩⟩
  · rw [hω1]
    refine ht₁.2.lt_of_ne fun h3 => ?_
    rw [h3, hpole] at hyt
    exact OnePoint.coe_ne_infty _ hyt.symm
  · obtain ⟨u', hu', h4⟩ := hsb u hu
    have h5 : ω u = u' := hGi (hω u ⟨hu.1, hu.2.le⟩) ⟨hu'.1, hu'.2.le⟩ ((hωG u ⟨hu.1, hu.2.le⟩).trans h4)
    rw [h5]
    exact (hoff u' hu').2.2.resolve_right fun h6 => h6 (h4 ▸ h3)

end IGBlueprint.Lib.N72_4Fin.Mg
