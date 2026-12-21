import IGBlueprint.Lib.N6_3OpeningMobius
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.N6_3Arg

/-! Translation of the terminal opening preserves null germ events by
applying the exact local comparison to a half-disk launch. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N6_3OpeningLaunch

open N6_3Nest N6_3OpeningMobius

def launch (u v y : ℝ) : Launch := ⟨Word.adjacent u v,ψ (-y),argument y⟩

theorem real_positive {y R x : ℝ} (hR : |y| * R<1) (hx : x∈Icc (-R) R) : 0<1+y*x := by
  have h := denom_re_positive hR (z:=(x:ℂ)) (by simpa [Complex.norm_real,Real.norm_eq_abs] using abs_le.2 hx)
  simpa [denom] using h

theorem wall_eq {u v y x : ℝ} (h : 0<1+y*x) :
    (launch u v y).wall x=x/(1+y*x) := by
  change (value (ψ (-y) (realPt x))).re=_
  rw [real_formula h]
  change ((x/(1+y*x):ℝ):ℂ).re=x/(1+y*x)
  exact Complex.ofReal_re _

theorem valid_launch {u v y ρ : ℝ} (hu : -2<u) (hv : -2<v) (hρ : 0<ρ)
    (hR : |y| * (3*ρ)<1) : (launch u v y).valid (semiNest ρ) := by
  have hN := semiNest_valid hρ
  have hflat (x : ℝ) (hx : x∈(semiNest ρ).outer.flat) : 0<1+y*x := real_positive hR hx
  have hpoints : points (semiNest ρ).outer.inside=halfDisk (3*ρ) := N6_3Arg.points_hCap _
  have hSphere : onSphere (semiNest ρ).outer.inside=pt '' halfDisk (3*ρ) := onSphere_hCap _
  have hclosure : closure (onSphere (semiNest ρ).outer.inside)=pt '' cdisk (3*ρ) := by
    rw [hSphere,closure_semi (by positivity : 0<3*ρ)]
  have hpos (z : ℂ) (hz : z∈points (semiNest ρ).outer.inside) : 0<(denom y z).re := by
    rw [hpoints] at hz
    exact denom_re_positive hR (by
      have hn : ‖z‖ < 3*ρ := by simpa [Metric.mem_ball,dist_zero_right] using hz.2
      exact hn.le)
  refine ⟨N37_3.adjacent_ready hu hv,ψ_zero _, (continuous_ψ _).continuousOn,
    (injective_ψ _).injOn,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    apply ψ_half
    rw [hSphere] at hz
    exact image_mono (inter_subset_left : halfDisk (3*ρ)⊆H) hz
  · rintro ⟨z,hz,he⟩
    rw [hclosure] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rw [show (launch u v y).embed=ψ (-y) from rfl,
      ψ_neg_pt (denom_pos_ne (denom_re_positive hR hw.2))] at he
    exact OnePoint.coe_ne_infty _ he
  · intro z hz
    exact (hasDerivAt_localCoord (denom_pos_ne (hpos z hz))).differentiableAt.differentiableWithinAt
  · exact ⟨fun z hz=>(continuousAt_argument (hpos z hz)).continuousWithinAt,
      fun z hz=>argOf_deriv (hpos z hz)⟩
  · intro x hx z hz hxz
    rw [wall_eq (hflat x hx),wall_eq (hflat z hz),div_lt_div_iff₀ (hflat x hx) (hflat z hz)]
    nlinarith
  · intro x hx
    rw [wall_eq (hflat x hx)]
    exact real_formula (hflat x hx)

theorem semi_launch {k u v : ℝ} (hk : 0<k) (hu : -2<u) (hv : -2<v) (y : ℝ) :
    SemiLaunch k u v (translate (y:ℂ)) := by
  let ρ : ℝ := 1/(6*(|y| + 1))
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hR : |y| * (3*ρ)<1 := by
    dsimp [ρ]
    have hD : 0<6*(|y| + 1) := by positivity
    rw [show |y| * (3*(1/(6*(|y| + 1))))=(3*|y|)/(6*(|y| + 1)) by ring,div_lt_iff₀ hD,one_mul]
    nlinarith [abs_nonneg y]
  let B := launch u v y
  have hB : B.valid (semiNest ρ) := valid_launch hu hv hρ hR
  have hN := semiNest_valid hρ
  refine ⟨ρ,hρ,B,rfl,hB,?_,?_,?_,?_⟩
  · intro x hx
    have hx' : 0<1+y*x := real_positive hR ⟨hx.1.le,hx.2.le⟩
    change (x<0 ↔ (launch u v y).wall x<0) ∧ (x=0 ↔ (launch u v y).wall x=0)
    rw [wall_eq hx']
    constructor
    · rw [div_lt_iff₀ hx',zero_mul]
    · exact ⟨fun h=>by simp [h],fun h=>(div_eq_zero_iff.mp h).resolve_right hx'.ne'⟩
  · intro x hx
    have hp := real_positive hR ⟨hx.1.le,hx.2.le⟩
    have hz : 0<(denom y (x:ℂ)).re := by simpa [denom] using hp
    have ht := (continuousAt_argument hz).continuousWithinAt (s:=points (hCap (3*ρ)))
    change Tendsto (argument y) _ _
    simpa only [real_argument hp] using ht.tendsto
  · exact N4_1.experiment_aemeasurable hN hB hk
  · have hGF : Function.LeftInverse (ψ y) B.embed := by
      intro p
      have h := ψ_cancel (-y) p
      simpa [B,launch,neg_neg] using h
    have hFG : Function.RightInverse (ψ y) B.embed := ψ_cancel y
    exact N6_3OpeningSegment.segment_stubs hN hB (continuous_ψ y) (continuous_ψ (-y))
      hGF hFG (ψ_zero y) (ψ_closure y)

theorem opening_null {k u v : ℝ} (hk : 0<k) (hu : -2<u) (hv : -2<v) :
    ∀ (y : ℝ) (G : Set Curve), N6_3.Germ N6_3.stubSeq G → N6_3.termRef k u v G = 0 →
      N6_3.termRef k u v ((fun c : Curve => c.map (translate (y:ℂ))) ⁻¹' G)=0 := by
  intro y G hG h0
  exact N6_3.null_of_open hk hu hv (N5_2.continuous_translate _)
    (N6_3.openLaunch_of_seg (segLaunch_of_semi (semi_launch hk hu hv y))) G hG h0

end IGBlueprint.Lib.N6_3OpeningLaunch

#print axioms IGBlueprint.Lib.N6_3OpeningLaunch.real_positive
#print axioms IGBlueprint.Lib.N6_3OpeningLaunch.wall_eq
#print axioms IGBlueprint.Lib.N6_3OpeningLaunch.valid_launch
#print axioms IGBlueprint.Lib.N6_3OpeningLaunch.semi_launch
#print axioms IGBlueprint.Lib.N6_3OpeningLaunch.opening_null
