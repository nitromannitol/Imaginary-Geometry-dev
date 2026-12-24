import IGBlueprint.Lib.N11_4RokArr
import IGBlueprint.Lib.N11_4RdlStep
import IGBlueprint.Lib.N11_4RdlMid
import IGBlueprint.Lib.N11_4RdrDefs

/-!
# Node 11.4: what the departure and the arc give at the top box

* `dep_facts`: after a departure (`Rdm.Departed`) the domain lies in the region between the shields, the path lies in the closed half plane, and
  the chart sends only `0` to the tip.
* `tip_off`: the end of a middle arc is on no shield: near it the shield lies in `hold`, which the central arcs of the middle miss.
* `box_far`, `area_high`: the levels of the path and of the box.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.StrongMarkov
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rdm IGBlueprint.Lib.N13_1Fin

theorem dep_facts {J₀ : Junction} {S : Shields} (hS : usable S) {k : ℝ} {p : Profile} {D₀ : ℝ} {u : Curve} {d : ChordData}
    (h : Departed J₀ (redrawData k p S) D₀ u d) :
    d.region ⊆ (redrawData k p S).region ∧ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace ⊆ closure half ∧
      ∀ q ∈ closure half, d.f q = d.launch → q = pt 0 := by
  obtain ⟨-, -, dl, -, -, c, t, hc, -, ht, hst, hde, hPt, hPf⟩ := h
  have B := btw_of_usable hS
  set f := betweenChart S.1 S.2 with hf
  have hfc : ContinuousOn f (closure half) := B.emb.cont
  have hfi : InjOn f (closure half) := B.emb.inj
  have hfm : MapsTo f half half := B.emb.up
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  have him : segChart (c.segment t) '' half = half \ (c.segment t).trace :=
    hch.1.1.2.2.1.image_eq.trans (N11_4Pok.comp_all hst hU)
  have hψm : MapsTo (segChart (c.segment t)) half half := fun q hq => (him ▸ mem_image_of_mem _ hq : _ ∈ half \ (c.segment t).trace).1
  have hψc : MapsTo (segChart (c.segment t)) (closure half) (closure half) := hψm.closure_of_continuousOn hch.1.2
  have hdf : ∀ q, d.f q = f (segChart (c.segment t) q) := fun q => by rw [hde]; rfl
  refine ⟨?_, ?_, fun q hq h => tip_only hc ht hst hq ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [hdf]
    exact mem_image_of_mem f (hψm hq)
  · rw [hPt]
    rintro _ ⟨q, hq, rfl⟩
    exact hfm.closure_of_continuousOn hfc (N11_4Pok.stub_closure hst hq)
  · rw [dl, hPf, hdf] at h
    exact hfi (hψc hq) (N11_4Pok.stub_closure hst ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) h

/-- The points of the box are not low. -/
theorem area_high {J : Junction} (hJ : J.OK) {q : Sph} (hq : q ∈ (box₁ J).box.area) : q ∈ half ∧ ¬ low (-(J.L/2)) q := by
  have hbox : (box₁ J).box = (J.A.mid J.i).B := (hJ.models.midBox J.i).box
  have hv : N11_4R.boxValid (box₁ J) J.N J.H := (hJ.models.midBox J.i).valid
  refine ⟨hv.1.2.2 hq, fun h => ?_⟩
  rw [hbox] at hq
  exact ((hJ.valid.1 J.i).2.1 hq).2 (by rwa [zero_sub])

/-- A bounded path is far below the box. -/
theorem box_far {R h ℓ : ℝ} (hfar : R < Real.exp (h - ℓ)) {z : ℂ} (hz : ‖z‖ ≤ R) :
    low (-ℓ) (dilation (Real.exp (-h)) (pt z)) := by
  have e : dilation (Real.exp (-h)) (pt z) = pt (((Real.exp (-h) : ℝ) : ℂ) * z) := by
    rfl
  rw [e]
  rcases eq_or_ne z 0 with rfl | hw0
  · rw [mul_zero]; exact Or.inl rfl
  refine Or.inr ⟨N15_1.pt_ne_pole _, ?_⟩
  show Real.log ‖((Real.exp (-h) : ℝ) : ℂ) * z‖ < -ℓ
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hw0
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp]
  have := (Real.log_lt_iff_lt_exp hn).2 (hz.trans_lt hfar)
  linarith

/-- **The end of a middle arc is on no shield.** -/
theorem tip_off {J : Junction} (hJ : J.OK) (htop : J.e = .top) {D : ℝ} {c m : Curve} {t : Side}
    (hf : J.flankOK (J.flank .redraw t) t D (D + J.a * J.L) c)
    (hv : (zoomEnd J.e (D + J.a * J.L) m).finish ∈ (box₁ J).box.v)
    (hK : startIn (J.midK J.i) J.e (20 * J.L) (15 * J.L) (zoomEnd J.e (D + J.a * J.L) m).rev) : m.finish ∉ c.trace := by
  intro hz
  have hL := hJ.pos
  have e : (zoomEnd J.e (D + J.a * J.L) m).finish = N11_4Rdl.zm J.e (D + J.a * J.L) m.finish :=
    N62_6Fin.finish_map' (cont_zoom J.e (D + J.a * J.L)).continuousOn
  obtain ⟨hh, hl⟩ := area_high hJ (image_mono (fun _ h => h.1) hv : (zoomEnd J.e (D + J.a * J.L) m).finish ∈ (box₁ J).box.area)
  have hn : N11_4Rdl.zm J.e (D + J.a * J.L) m.finish ∈ J.e.near (-(14 * J.L)) := by
    rw [← e, htop, N11_4.near_top]
    rw [htop] at hh hl
    refine Or.inr ⟨fun h0 => N15_1.pt_notMem_half (z := 0) rfl (h0 ▸ hh), ?_⟩
    by_contra hn
    refine hl (Or.inr ⟨fun h0 => N15_1.pole_notMem_half (h0 ▸ hh), ?_⟩)
    linarith [not_lt.1 hn]
  have h1 := N11_4Rdl.shield_hold hJ hf hz hn
  obtain ⟨s, hs, hk, -⟩ := hK
  refine disjoint_left.1 (N11_4Rfl.hold_mid hJ _ hk) h1 ?_
  rw [← e]
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, (N1_1J.part_start _ 0 s).trans (N1_1J.part_start _ 1 0)⟩

end IGBlueprint.Lib.N11_4Rok

end
