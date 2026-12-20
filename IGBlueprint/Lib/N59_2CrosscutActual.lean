import IGBlueprint.Lib.N59_2CrosscutDirection
import IGBlueprint.Lib.N30_1Disk
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N17_2Window

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open QuantumZipper.CA (cayley bijOn_cayley_H)
namespace IGBlueprint.Lib.N59_2

/-- The first real landing fixes the outgoing side, and every disjoint
continuation to the pole stays in that face. -/
theorem crosscut_direction_actual {C : Curve} {x : ℝ}
    (hc : Crosscut half C) (h0 : C.start=realPt 0) (h1 : C.finish=realPt x) :
    (∀ s : Side, (∃ V, IsComp (half\C.trace) V ∧ pole∈closure V ∧
      ∃ ε>0,∀ t∈Ioo 0 ε,realPt (x+s.sign*t)∈closure V) ↔ x∈s.ray) ∧
    ∀ Y : Curve,Y.Simple → Y.start=C.finish → Y.finish=pole →
        Y.trace⊆closure half → C.trace∩Y.trace={C.finish} →
        ∃ V, IsComp (half\C.trace) V ∧ pole∈closure V ∧ Y.trace⊆closure V := by
  have hx : x≠0 := by
    intro he
    subst x
    have he : (0:ℝ)=1 := hc.1 (by simp [unitInterval]) (by simp [unitInterval]) (h0.trans h1.symm)
    exact zero_ne_one he
  have hC : C.trace⊆closure half := by
    rintro _ ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · rw [←ht0,show C.run 0=C.start from rfl]
      exact frontier_subset_closure hc.2.2.1
    rcases eq_or_lt_of_le ht.2 with ht1|ht1
    · rw [ht1,show C.run 1=C.finish from rfl]
      exact frontier_subset_closure hc.2.2.2
    exact subset_closure (hc.2.1 ⟨t,⟨ht0,ht1⟩,rfl⟩)
  have hp : pole∉C.trace := by
    rintro ⟨t,ht,he⟩
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · rw [←ht0,show C.run 0=C.start from rfl,h0] at he
      exact OnePoint.coe_ne_infty _ he
    rcases eq_or_lt_of_le ht.2 with ht1|ht1
    · rw [ht1,show C.run 1=C.finish from rfl,h1] at he
      exact OnePoint.coe_ne_infty _ he
    have hhalf := hc.2.1 ⟨t,⟨ht0,ht1⟩,he⟩
    obtain ⟨z,hz,h⟩ := hhalf
    exact OnePoint.coe_ne_infty _ h
  let F := N4_5.cS 0
  have hF := N4_5.continuousOn_cS 0
  have hi := N4_5.cS_injOn 0
  have hFcl := N4_5.cS_image_closure 0
  have hFfront := N4_5.cS_image_frontier 0
  have hFhalf : F '' half=ball (0:ℂ) 1 := by
    have he : F ∘ pt = cayley := by funext z; simp [F,N4_5.cS,pt]
    rw [half, image_image]
    change (F ∘ pt) '' H = ball 0 1
    rw [he]
    exact bijOn_cayley_H.image_eq
  let a := F (realPt 0)
  let b := F (realPt x)
  have ha0 : realPt 0∈closure half\half := by rw [real_half_boundary]; exact Or.inr ⟨0,rfl⟩
  have hb0 : realPt x∈closure half\half := by rw [real_half_boundary]; exact Or.inr ⟨x,rfl⟩
  have ha : a∈sphere (0:ℂ) 1 := hFfront ▸ mem_image_of_mem F ha0
  have hb : b∈sphere (0:ℂ) 1 := hFfront ▸ mem_image_of_mem F hb0
  have hab : a≠b := fun he => hx (Complex.ofReal_injective (OnePoint.coe_injective (hi ha0.1 hb0.1 he))).symm
  let w := F ∘ C.run
  have hMaps : MapsTo C.run (Icc 0 1) (closure half) := fun t ht => hC ⟨t,ht,rfl⟩
  have hw : IsArcFrom w a b := ⟨hF.comp (N17_2Window.continuous_run C).continuousOn hMaps,
    hi.comp hc.1 hMaps,congrArg F h0,congrArg F h1⟩
  have hin : arcInt w⊆ball 0 1 := by
    rintro _ ⟨t,ht,rfl⟩
    rw [←hFhalf]
    exact ⟨C.run t,hc.2.1 ⟨t,ht,rfl⟩,rfl⟩
  have hFC : F '' C.trace=arc w := by rw [Curve.trace,image_image] <;> rfl
  obtain ⟨u,v,hu,hv,huv,hcov,hdec⟩ := N30_1Disk.disk_crosscut ha hb hab
  obtain ⟨hE,hdis,hU,hV,hcomp⟩ := hdec w hw hin
  obtain ⟨hdir,hcont⟩ := crosscut_direction_of_chart hx hC hp hF hi hFcl hFhalf hFfront rfl rfl ha hb
    hu hv hw huv hcov hin hFC hE hdis hU hV hcomp
  exact ⟨hdir,fun Y => hcont Y (N17_2Window.continuous_run Y)⟩

end IGBlueprint.Lib.N59_2
