import IGBlueprint.Lib.N24_3ProperOldTrack
import IGBlueprint.Lib.N24_3OldPointLimit
import IGBlueprint.Lib.N24_3CircleOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- If genuine interior radial solutions converge to a continuous
boundary track avoiding the tip, that track is an actual oldPoint in
the original absolute mark convention. This is the converse needed
for the physical chart transport after identifying interior solutions. -/
theorem oldPoint_of_radial_limits {e : PlaneRay} {s t : ℝ} (hst : s< t)
    {g : ℝ→ℝ} (hgc : ContinuousOn g (Icc s t))
    (hU : ContinuousOn e.U (Icc s t))
    (hgap : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn)
    {z : ℕ→ℂ} {Y : ℕ→ℝ→ℂ}
    (hsol : ∀ n,DiskSol (e.inward s).W (t-s).toNNReal (z n) (Y n))
    (hlim : ∀ u∈Icc 0 (t-s),Tendsto (fun n=>Y n u) atTop
      (𝓝 (cis (g (s+u)+e.U s-fracTurn (e.U s)))))
    (hbound : ∃ M : ℝ,∀ n u,u∈Icc 0 (t-s)→‖radField (e.inward s).W u (Y n u)‖≤M) :
    e.oldPoint s t (g s+e.U s) (g t+e.U t) := by
  let T := (t-s).toNNReal
  let W := (e.inward s).W
  let c := e.U s-fracTurn (e.U s)
  let θ := fun u : ℝ=>g (s+u)+c
  have hT : (T:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hmaps : MapsTo (fun u : ℝ=>s+u) (Icc 0 (T:ℝ)) (Icc s t) := by
    intro u hu;rw [hT] at hu;exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hWeq (u : ℝ) (hu : 0≤ u) : W u.toNNReal=c-e.U (s+u) := by
    change -fracTurn (e.U s)-(e.U (s+(u.toNNReal:ℝ))-e.U s)=_
    rw [Real.coe_toNNReal _ hu];dsimp [c];ring
  have hθc : ContinuousOn θ (Icc 0 (T:ℝ)) :=
    (hgc.comp (continuous_const.add continuous_id).continuousOn hmaps).add continuousOn_const
  have hWc : ContinuousOn (fun u : ℝ=>W u.toNNReal) (Icc 0 (T:ℝ)) :=
    (continuousOn_const.sub (hU.comp (continuous_const.add continuous_id).continuousOn hmaps)).congr
      (fun u hu=>hWeq u hu.1)
  have hsine (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) : Real.sin ((θ u-W u.toNNReal)/2)≠0 := by
    rw [hWeq u hu.1]
    have he : (θ u-(c-e.U (s+u)))/2=(g (s+u)+e.U (s+u))/2 := by dsimp [θ];ring
    rw [he]
    have hh := hgap _ (hmaps hu)
    unfold fullTurn at hh
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.1]) (by linarith [hh.2])).ne'
  have hθlim (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) : Tendsto (fun n=>Y n u) atTop (𝓝 (cis (θ u))) := by
    rw [hT] at hu
    simpa [θ,c,sub_eq_add_neg,add_assoc] using hlim u hu
  have hθder := old_circle_ode_of_interior_limits hθc hsine hsol hWc hθlim (by simpa [hT] using hbound)
  refine ⟨g,rfl,rfl,fun u hu=>⟨hgap u hu,?_⟩⟩
  have hmaps' : MapsTo (fun v : ℝ=>v-s) (Icc s t) (Icc 0 (T:ℝ)) := by
    intro v hv;rw [hT];exact ⟨sub_nonneg.2 hv.1,sub_le_sub_right hv.2 _⟩
  have hd := ((hθder (u-s) (hmaps' hu)).scomp u
    ((hasDerivAt_id u).sub_const s).hasDerivWithinAt hmaps').sub_const c
  have he : (fun v=>θ (v-s)-c)=g := by funext v;dsimp [θ];rw [show s+(v-s)=v by ring];ring
  change HasDerivWithinAt (fun v=>θ (v-s)-c) _ (Icc s t) u at hd
  rw [he] at hd
  try simp only [mul_one] at hd
  rw [hWeq (u-s) (sub_nonneg.2 hu.1)] at hd
  have harg : (c-e.U (s+(u-s))-θ (u-s))/2= -((g u+e.U u)/2) := by
    dsimp [θ];rw [show s+(u-s)=u by ring];ring
  rw [harg,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg,neg_neg,←Real.cot_eq_cos_div_sin] at hd
  simpa only [one_smul] using hd

end IGBlueprint.Lib.N24_3
