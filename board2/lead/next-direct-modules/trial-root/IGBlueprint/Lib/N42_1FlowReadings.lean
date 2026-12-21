import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1ClosedBoundary
import IGBlueprint.Lib.N42_1NewBank
import IGBlueprint.Lib.N42_1SurvivingRead
import IGBlueprint.Lib.N42_1SurvivingMarks
import IGBlueprint.Lib.N42_1HeightInvariant
import IGBlueprint.Lib.N4_6PrefixGeom

/-! At a finite actual flow stop, every unmarked current real chart
coordinate either displays a newly explored bank or is the surviving
real image of an unmarked coordinate of the preceding chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1FlowReadings

open InteractingSLE QuantumZipper N42_1HeightInvariant

/-- The actual closed trace in the old chart is encoded by its nonnegative
real-time image. -/
theorem track_eq_real_image (a : Stage) (t : ℝ≥0) :
    (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (t:ℝ) = a.track t := by
  ext z
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hr.2⟩,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨(r:ℝ),⟨r.coe_nonneg,NNReal.coe_le_coe.2 hr.2⟩,by simp⟩

/-- The closed chart and the exact stopped word give the finite-flow
boundary reading alternative. The only extra geometry is the literal
transport of the newly disclosed trace into the accumulated curve and
that a surviving real point can belong to the accumulated trace only
when its physical image was already on the old trace. -/
theorem flow_readings {k θ : ℝ} (hk : flowing k) {c d : SwitchState} {a : Stage} {β : ℝ≥0 → ℝ}
    (hw : c.w.ordered) (hg : a.generated)
    (hf : a.toDrive.frozen (c.turn k θ))
    (hp : IsIntegratedSLEPath k (c.turn k θ).xL (c.turn k θ).xR (c.turn k θ).ρL (c.turn k θ).ρR
      a.W (fun i => a.toDrive.left (c.turn k θ) i) (fun j => a.toDrive.right (c.turn k θ) j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life)
    (hdw : d.w=a.reword (c.turn k θ) T) (hdchart : d.chart=c.chart ∘ a.zipChart T)
    (hnew : ∀ z∈a.track T, c.chart (pt z)∈d.past.trace)
    (hprior : ∀ y : ℝ, (y:ℂ)∉a.track T → c.chart (realPt y)∈d.past.trace →
      c.chart (realPt y)∈c.past.trace) : Readings k c d θ := by
  let w := c.turn k θ
  let W := a.toDrive.realDriver
  have hW : Continuous W := hf.1.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using hp.1
  have hword : w.ordered := N42_1Angle.turn_ordered hw _
  have hord : d.w.ordered := hdw ▸ (N4_1.terminal_force_order hf hp hT hTl).1
  have hζ := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := W) fun _ _ _ => rfl
  have hη : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hchart := N42_1ClosedChart.zipChart_closed hg hf.1 hp.1 hT hTl
  have hzL : ∃ i, w.xL i=0 := ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
  have hzR : ∃ i, w.xR i=0 := ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
  intro s x hx hm
  let z := extendFrom H (a.unzip T) (x:ℂ)
  have hxK : realPt x ∈ closure half := N1_1.pt_mem_cl (by simp)
  have hmap : a.zipChart T (realPt x) = pt z := by
    rw [hchart.2.2.2.2.2 hxK,N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (x:ℂ)∈Hbar)]
    rfl
  have hphysical : d.chart (realPt x)=c.chart (pt z) := by rw [hdchart,Function.comp_apply,hmap]
  have hnot : x ∉ (a.reword w T).marks := by rwa [←hdw]
  have hsites : x ∉ (a.reword w T).sites s := by
    rw [←hdw]
    intro h
    apply hm
    obtain ⟨m,hm'⟩ := h
    obtain ⟨j,hj⟩ := List.mem_iff_get.1 hm'
    unfold Word.marks forceJumpSet
    cases s with
    | left => exact Or.inr (Or.inl ⟨j,congrArg Prod.fst hj⟩)
    | right => exact Or.inr (Or.inr ⟨j,congrArg Prod.fst hj⟩)
  have hc := N42_1ClosedBoundary.inverse_real_cases hW hz (NNReal.coe_pos.2 hT) hζ hη x
  change z ∈ (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (T:ℝ) ∨ _ at hc
  rw [track_eq_real_image] at hc
  rcases hc with ht|⟨hz0,hzn,u,hu,he⟩
  · refine Or.inl ⟨hphysical.symm ▸ hnew z ht,?_⟩
    rw [hdw,N42_1NewBank.new_bank_zero hword hg hf hp hzL hzR hT hTl hx hsites ht]
  · have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hz0])
    have hztrack : (z.re:ℂ)∉a.track T := by
      -- The second alternative is the un-swallowed real point. Its forward
      -- solution gives a point outside the closed hull and hence off-track.
      exact N42_1NewBank.alive_off_track hg hf.1 hp.1 hTl (Complex.ofReal_ne_zero.2 hzn) hu
    have hzm : z.re∉w.marks := by
      intro hzmark
      apply hnot
      rw [←show (u T).re=x by rw [he]; simp]
      exact N42_1SurvivingMarks.marked_image hword hf hp hT hTl hzmark hu
    obtain ⟨_,_,hsg⟩ := N42_1SurvivingRead.surviving_read hf hp hT hTl hzm hu
    have hxre : (u T).re=x := by rw [he]; simp
    rw [hxre] at hsg
    have hzs : z.re ∈ s.ray := by
      cases s with
      | left =>
        have hn : x<0 := by simpa [Side.ray,Side.sign] using hx
        simpa [Side.ray,Side.sign] using hsg.1 hn
      | right =>
        have hn : 0<x := by simpa [Side.ray,Side.sign] using hx
        have hn' : ¬z.re<0 := mt hsg.2 (not_lt.2 hn.le)
        simpa [Side.ray,Side.sign] using lt_of_le_of_ne (le_of_not_gt hn') hzn.symm
    have hcum := (N42_1SurvivingRead.surviving_cum hk.1 hword hf hp hT hTl hzm hzs hu).2.2
    rw [hxre] at hcum
    have hzm' : z.re∉c.w.marks := by rwa [turn_marks_eq c k θ] at hzm
    rw [heq] at hphysical
    refine Or.inr ⟨z.re,hzs,hzm',hphysical,?_,fun htr => hprior z.re hztrack (hphysical ▸ htr)⟩
    rwa [hdw]

end IGBlueprint.Lib.N42_1FlowReadings

#print axioms IGBlueprint.Lib.N42_1FlowReadings.flow_readings
