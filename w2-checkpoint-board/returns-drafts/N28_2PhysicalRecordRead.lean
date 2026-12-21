import IGBlueprint.Lib.N28_2RecordPhysicalChart
import IGBlueprint.Lib.N28_2InverseFieldRead
import IGBlueprint.Lib.N28_2RecordDeck

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1 N21_2 N21_3 PlaneTurn

/-- Read the physical field from the normalized cap. The residual
integer is exactly the actual driver's source period, and this
identity is valid also for a clipped proper path and its retained
field. An actual generated extension certifies the physical chart. -/
theorem exists_physical_record_read {p : Seed} (s : ℝ)
    (Z : ExteriorRecord→ℂ) (hZ : Measurable Z) (hZim : ∀ a,8<(Z a).im) (x : ℝ) (W : Window) :
    ∃ T : ExteriorRecord×Fld (hCap (2*1))→Fld W,Measurable T ∧
      ∀ e : PlaneRay, (∃ g : PlaneRay,g.generated ∧ e.record p.ρ s=g.record p.ρ s) →
        let a := e.record p.ρ s
        let o := before a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x
        let O := before (-e.U s) (-e.V s) p.ρ (Z a) 1 x
        points W⊆(localCoord (e.inv s)∘o.f) '' points (hCap (2*1)) →
        ∀ {U : Window} (hWU : W≤U) (hmap : MapsTo (localCoord (e.inv s)∘O.f) (points (hCap (2*1))) (points U))
          (H : Fld U),T (a,recordCapRead p e s O H)=shift (restrictField W H) (-(e.index s:ℝ)*p.r) := by
  obtain ⟨F,b,hF,hb,hEq⟩ := exists_record_physical_chart s Z hZ hZim x
  obtain ⟨T,hT,hRead⟩ := exists_inverse_field_read (V:=hCap (2*1)) (W:=W) F b hF hb
  refine ⟨T,hT,?_⟩
  intro e he a o O hW U hWU hmap H
  obtain ⟨g,hg,hRec⟩ := he
  have hη : EqOn e.η g.η (Iic s) := by
    intro t ht
    have h := congrArg (fun r : ExteriorRecord=>(r.2.1 t).2.2) hRec
    simpa [PlaneRay.record,PlaneRay.past,min_eq_left ht] using h
  have ht : e.trace s=g.trace s := by unfold PlaneRay.trace;rw [hη.image_eq]
  have hI : e.inv s=g.inv s := by unfold PlaneRay.inv;rw [ht]
  have hD : e.exterior s=g.exterior s := by unfold PlaneRay.exterior PlaneRay.domain;rw [ht]
  have hJ : e.jCoord s=g.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hI]
  have hL : e.extLog s=g.extLog s := by unfold PlaneRay.extLog;rw [hD]
  have hC : e.chartTerm p s=g.chartTerm p s := by funext u;simp [PlaneRay.chartTerm,hJ,hL]
  have hfg := (N24_5Ray.atTip_of_generated hg s).1
  have hf : reciprocalDisk (e.trace s) s (e.inv s) := by rwa [ht,hI]
  obtain ⟨hFe,hBe⟩ := hEq g hg
  rw [←hRec,←hI,←hC] at hFe hBe
  let f := localCoord (e.inv s)∘o.f
  let d := fun u=>o.correction p.q p.b u-e.chartTerm p s (f u)
  have hFo : EqOn (F a) f (points (hCap (2*1))) := hFe
  have hbo : EqOn (b a) d (points (hCap (2*1))) := hBe
  have hGeom := N21_3.isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by rw [points_punctured];exact hGeom.1
  have hfi : InjOn (localCoord (e.inv s)) (points punctured) := by rw [points_punctured];exact hGeom.2.injOn
  obtain ⟨ho,hoi,hom⟩ := opening_chart a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x one_pos (by simpa using hZim a)
  have hd : DifferentiableOn ℂ f (points (hCap (2*1))) := hfd.comp ho hom
  have hi : InjOn f (points (hCap (2*1))) := hfi.comp hoi hom
  have hfm : MapsTo f (points (hCap (2*1))) (e.exterior s) := by
    have h : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
      rw [points_punctured,←exterior_eq hf];exact fun u hu=>⟨u,hu,rfl⟩
    exact h.comp hom
  have hdc : ContinuousOn d (points (hCap (2*1))) :=
    ((continuousOn_correction a.2.2.w (RMk.headV a.2.2) p.ρ (Z a) 1 x one_pos (by simpa using hZim a) p.q p.b).mono
      (fun u hu=>Metric.mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by norm_num)))).sub
      ((continuousOn_chartTerm hf p).comp hd.continuousOn hfm)
  have hidx := index_spec e s
  have hw : -e.U s=e.w s-2*Real.pi*(e.index s:ℝ) := by unfold PlaneRay.w fullTurn at *;linarith
  have hv : -e.V s=e.v s-2*Real.pi*(e.index s:ℝ) := by unfold PlaneRay.V PlaneRay.v;linarith
  have hOF : O.f=o.f := by
    dsimp only [O]
    rw [hw,hv]
    exact (opening_deck (p:=p) (e.w s) (e.v s) (Z a) 1 x (e.index s) one_pos (by simpa using hZim a)).1
  rw [hOF] at hmap
  have hmap' : MapsTo (F a) (points (hCap (2*1))) (points U) := hmap.congr hFo.symm
  have hW' : points W⊆F a '' points (hCap (2*1)) := by rwa [hFo.image_eq]
  have hDeck := recordCapRead_deck_window hf one_pos (by simpa using hZim a) H hmap
  change recordCapRead p e s O H=recordCapRead p e s o (shift H (-(e.index s:ℝ)*p.r)) at hDeck
  rw [hDeck]
  unfold recordCapRead
  rw [←N4_6FieldRead.pullAdd_congr_on _ hFo hbo]
  rw [hRead a (hd.congr hFo) (hi.congr hFo.symm) hW' (hdc.congr hbo) hWU hmap']
  exact restrict_shift hWU H _

end IGBlueprint.Lib.N28_2
