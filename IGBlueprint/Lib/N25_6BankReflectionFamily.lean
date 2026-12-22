import IGBlueprint.Lib.N25_6AimedReciprocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3

/-- Any interval in the interior of the actual old-bank collar
has nonzero reflected reciprocal coordinates at every point. -/
theorem reciprocal_bank_reflections {e : PlaneRay} {s : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    {f : ℂ→ℂ} (hfd : DifferentiableOn ℂ f H)
    (hExt : MapsTo f H (e.exterior s))
    {l r : ℝ} (hBank : ∀ u∈Ioo l r,∃ y∈pt '' e.trace s,
      Tendsto (pt∘f) (𝓝[H] (u:ℂ)) (𝓝 y)) :
    ∀ a∈Ioo l r,∃ d>0,∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball (a:ℂ) d)∧
      EqOn G (e.jCoord s∘f) (ball (a:ℂ) d∩H)∧
      (∀ w∈ball (a:ℂ) d,w.im=0→‖G w‖=1) := by
  intro a ha
  let d:=min (a-l) (r-a)/2
  have hd : 0<d:=half_pos (lt_min (sub_pos.2 ha.1) (sub_pos.2 ha.2))
  let g:=e.jCoord s∘f
  have hgd : DifferentiableOn ℂ g H:=(differentiableOn_jCoord he).comp hfd hExt
  have hgm : MapsTo g H puncDisc:=fun w hw=>jCoord_mem he (hExt hw)
  have hNorm (u:ℝ) (hu:(u:ℂ)∈ball (a:ℂ) d) :
      Tendsto (fun w=>‖g w‖) (𝓝[H] (u:ℂ)) (𝓝 1) := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt] at hu
    have hU : u∈Ioo l r := by
      dsimp [d] at hu
      constructor <;> linarith [min_le_left (a-l) (r-a),min_le_right (a-l) (r-a),hu.1,hu.2]
    obtain ⟨y,hy,hyL⟩ := hBank u hU
    exact reciprocal_norm_limit he hy (eventually_mem_nhdsWithin.mono hExt) hyL
  obtain ⟨G,hG,hGe,hGr⟩:=N4_1BVReflect.disk_extension_of_norm_limit hd
    (hgd.mono inter_subset_right) (fun w hw=>(hgm hw.2).2) hNorm
  exact ⟨d,hd,G,hG,hGe,hGr⟩

/-- The centered physical coordinate of an extended chart has the
literal boundary limit asserted by its sphere image. -/
theorem physical_bank_limit {F : SphereMap} {z : ℂ}
    (hFc : ContinuousOn F (closure half)) (hFin : ∀ w∈H,F (pt w)≠pole)
    {u : ℝ} {y : ℂ} (hFy : F (realPt u)=pt (y+z)) :
    Tendsto (fun w=>pt (localCoord F w-z)) (𝓝[H] (u:ℂ)) (𝓝 (pt y)) := by
  have hT : Tendsto (F∘pt) (𝓝[H] (u:ℂ)) (𝓝 (F (pt u))) :=
    (hFc _ (N1_1.pt_mem_cl (by simp [Hbar]))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.tendsto _ |>.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun w hw=>subset_closure (N1_1.pt_mem_half_iff.2 hw)⟩)
  have h := (N5_2.continuous_translate (-z)).tendsto (F (pt u)) |>.comp hT
  rw [show F (pt u)=pt (y+z) from hFy] at h
  have hEq : translate (-z) (pt (y+z))=pt y := by
    change pt (y+z+(-z))=pt y
    congr 1
    ring
  rw [hEq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  change translate (-z) (F (pt w))=pt (localCoord F w-z)
  change translate (-z) _=_
  rw [←N4_5.pt_value' (hFin w hw)]
  rfl

end IGBlueprint.Lib.N25_6
