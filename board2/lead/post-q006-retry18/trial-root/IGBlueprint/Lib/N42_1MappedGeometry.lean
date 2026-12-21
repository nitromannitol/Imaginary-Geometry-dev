import IGBlueprint.Lib.N42_1RayProfile
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N6_4Sup

/-! A fresh simple strand or connector in the old chart preserves
physical real-record order under the actual continuous chart and the
strictly ordered free-real-ray profile. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1MappedGeometry

open N42_1RayProfile N42_1JoinGeometry

/-- The old chart can send a point of a new piece to a finite real ray
only through the root or a free point on that same ray. -/
theorem real_read {c : Cursor} (hc : N42_1RayProfile.Profile c) (hpole : c.chart pole=pole)
    {p : Sph} (hp : p∈closure half) {s : Side} {y : ℝ} (hy : y∈s.ray)
    (he : c.chart p=realPt y) (hfree : p≠realPt 0 → c.chart p∉c.past.trace) :
    p=realPt 0 ∨ ∃ x∈s.ray,p=realPt x ∧ c.chart (realPt x)=realPt y ∧
      realPt y∉c.past.trace := by
  by_cases h0 : p=realPt 0
  · exact Or.inl h0
  have hn := hfree h0
  rcases N1_1.mem_cl_cases hp with h|⟨z,hz,hz'⟩
  · rw [h,hpole] at he
    exact False.elim (OnePoint.infty_ne_coe _ he)
  have him : z.im=0 := by
    by_contra h
    have hH : z∈H := lt_of_le_of_ne hz (Ne.symm h)
    have hh := hc.1 (show p∈half from ⟨z,hH,hz'.symm⟩)
    rw [he] at hh
    exact N15_6P.realPt_not_half y hh
  have hzreal : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [him])
  have hpr : p=realPt z.re := by rw [hz',hzreal];rfl
  have hz0 : z.re≠0 := fun h=>h0 (hpr.trans (congrArg realPt h))
  have hs : ∃ t : Side,z.re∈t.ray := by
    rcases lt_or_gt_of_ne hz0 with h|h
    · exact ⟨.left,by simpa [Side.ray,Side.sign] using h⟩
    · exact ⟨.right,by simpa [Side.ray,Side.sign] using h⟩
  obtain ⟨t,ht⟩ := hs
  obtain ⟨u,hu,heq,hord⟩ := hc.2.2.1 t z.re ht (by rw [←hpr];exact hn)
  have hread : c.chart (realPt z.re)=realPt y := by rw [←hpr,he]
  have huy : u=y := N61_1.realPt_injective (heq.symm.trans hread)
  have hts : t=s := by
    rw [huy] at hu
    cases t <;> cases s <;> simp [Side.ray,Side.sign] at hu hy ⊢ <;> linarith
  rw [hts] at ht
  exact Or.inr ⟨z.re,ht,hpr,hread,he ▸ hn⟩

/-- All noninitial new physical ray contacts lie strictly beyond every
prior physical contact on their ray. -/
theorem new_real_beyond {c : Cursor} (hc : N42_1RayProfile.Profile c) (hpole : c.chart pole=pole)
    {p : Sph} (hp : p∈closure half) (h0 : p≠realPt 0)
    (hfree : c.chart p∉c.past.trace) {s : Side} {x y : ℝ} (hx : x∈s.ray) (hy : y∈s.ray)
    (hxOld : realPt x∈c.past.trace) (he : c.chart p=realPt y) : |x| < |y| := by
  obtain hp0|⟨u,hu,hpu,hcu,hyfree⟩ := real_read hc hpole hp hy he (fun _=>hfree)
  · exact False.elim (h0 hp0)
  obtain ⟨z,hz,hzEq,hzOrder⟩ := hc.2.2.1 s u hu (by rw [hcu];exact hyfree)
  have hzy : z=y := N61_1.realPt_injective (hzEq.symm.trans hcu)
  exact hzy ▸ hzOrder x hx hxOld

/-- A local real-record path, mapped by the exact chart along a fresh
piece, has the physical record order. The old endpoint is allowed at
time zero and is controlled by the same prior-contact inequality. -/
theorem mapped_records {c : Cursor} (hc : N42_1RayProfile.Profile c) (hpole : c.chart pole=pole)
    {a : Curve} (ha : a.Simple) (htr : a.trace⊆closure half) (hst : a.start=realPt 0)
    (hcont : ContinuousOn c.chart (closure half)) (hi : InjOn c.chart a.trace)
    (hfresh : ∀ p∈a.trace,p≠realPt 0 → c.chart p∉c.past.trace)
    (hA : Outward.recordsOnly a) : Outward.recordsOnly (a.map c.chart) := by
  have hne : ¬a.trace.Subsingleton := by
    intro h
    have he := h (N9_8.run_mem_trace a (0:unitInterval)) (N9_8.run_mem_trace a (1:unitInterval))
    have hz := ha unitInterval.zero_mem unitInterval.one_mem he
    norm_num at hz
  obtain ⟨hmono,hcontinuous,hsurj,hφ0,hφ1,hrun,hprefix⟩ := N5_4.mapped_prefix_clock
    (N4_1.isCompact_trace a) (subset_rfl : a.trace⊆a.trace) (hcont.mono htr) hi hne
  let p := N17_2Chart.comp c.chart a.rep (hcont.mono htr) (fun u=>N17_2Chart.rep_mem_trace a u)
  let φ := N4_3Rep.Phi p
  change StrictMono φ at hmono
  change Function.Surjective φ at hsurj
  change ∀ u : unitInterval,(a.map c.chart).run (φ u)=c.chart (a.run u) at hrun
  intro s t ht t' ht' htt x hx y hy htx hty
  obtain ⟨u,hu⟩ := hsurj ⟨t,ht⟩
  obtain ⟨v,hv⟩ := hsurj ⟨t',ht'⟩
  have huv : u<v := hmono.lt_iff_lt.mp (by rw [hu,hv];exact htt)
  have huvReal : (u:ℝ)<v := huv
  have hxu : c.chart (a.run u)=realPt x := by rw [←hrun u,hu];exact htx
  have hyv : c.chart (a.run v)=realPt y := by rw [←hrun v,hv];exact hty
  have huTr := N9_8.run_mem_trace a u
  have hvTr := N9_8.run_mem_trace a v
  have hvr : a.run v≠realPt 0 := by
    intro he
    have hzero : a.run v=a.run 0 := he.trans hst.symm
    have hv0 := ha v.2 unitInterval.zero_mem hzero
    have hvpos : (0:ℝ)<v := lt_of_le_of_lt u.2.1 huvReal
    exact hvpos.ne' hv0
  obtain hu0|⟨X,hX,hXu,hXread,hXfree⟩ := real_read hc hpole (htr huTr) hx hxu (hfresh _ huTr)
  · have hxOld : realPt x∈c.past.trace := hxu ▸ (hu0 ▸ hc.2.1)
    exact new_real_beyond hc hpole (htr hvTr) hvr (hfresh _ hvTr hvr) hx hy hxOld hyv
  · obtain hv0|⟨Y,hY,hYv,hYread,hYfree⟩ := real_read hc hpole (htr hvTr) hy hyv (hfresh _ hvTr)
    · exact False.elim (hvr hv0)
    · have hlocal := hA s u u.2 v v.2 huvReal X hX Y hY hXu hYv
      have hphys := (hc.2.2.2 s X Y hX hY hlocal (by rw [hXread];exact hXfree)).2
      change |(value (c.chart (realPt X))).re|<|(value (c.chart (realPt Y))).re| at hphys
      rw [hXread,hYread] at hphys
      simpa [realPt,pt,value] using hphys

end IGBlueprint.Lib.N42_1MappedGeometry

#print axioms IGBlueprint.Lib.N42_1MappedGeometry.real_read
#print axioms IGBlueprint.Lib.N42_1MappedGeometry.new_real_beyond
#print axioms IGBlueprint.Lib.N42_1MappedGeometry.mapped_records
