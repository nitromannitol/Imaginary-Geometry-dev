import IGBlueprint.Lib.N28_2RecordPhysicalChart
import IGBlueprint.Lib.N21_3Mode
import IGBlueprint.Lib.N4_1CorrA

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InnerProductSpace

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 PlaneTurn

/-- The actual opening correction is harmonic through the full
radius-three coordinate ball. The normalized logarithms are the
same ones used by its field read. -/
theorem opening_correction_harmonic (w v ρ : ℝ) (z : ℂ) (R x q b : ℝ)
    (hR : 0<R) (hz : 8*R<z.im) :
    Harmonic (ball (0:ℂ) (3*R)) ((before w v ρ z R x).correction q b) := by
  obtain ⟨⟨g,hg⟩,⟨d,hd⟩⟩ := logsExist w v ρ z R x hR hz
  let o := before w v ρ z R x
  let A := ball (0:ℂ) (3*R)
  have hB : IsPreconnected A := (convex_ball _ _).isPreconnected
  have h0 : (0:ℂ)∈A := mem_ball_self (by positivity)
  have hl : EqOn o.lift g A := logAt_unique hB h0 hg
  have hdl : EqOn o.dlift d A := logAt_unique hB h0 hd
  have hgi := harmonicOnNhd_im_of_differentiableOn isOpen_ball hg.1
  have hgr := harmonicOnNhd_re_of_differentiableOn isOpen_ball hg.1
  have hdi := harmonicOnNhd_im_of_differentiableOn isOpen_ball hd.1
  intro u hu
  have h := (((hgi u hu).const_smul (c:=o.a.strength q)).add
    ((hgr u hu).const_smul (c:=b))).sub ((hdi u hu).const_smul (c:=chi q))
  apply (harmonicAt_congr_nhds (f₁:=o.correction q b)
    (f₂:=fun t=>o.a.strength q*(g t).im+b*(g t).re-chi q*(d t).im) ?_).2
    (by simpa only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply] using h)
  filter_upwards [isOpen_ball.mem_nhds hu] with t ht
  unfold Opening.correction
  rw [hl ht,hdl ht]

/-- The physical exterior correction remains harmonic after any
actual holomorphic interior rechart into the exposed exterior. -/
theorem exterior_correction_harmonic {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    {V : Window} {f : ℂ→ℂ} (hfd : DifferentiableOn ℂ f (points V))
    (hfm : MapsTo f (points V) (e.exterior s)) :
    Harmonic (points V) (fun z=>e.chartTerm p s (f z)) := by
  have hQ := (N21_3.extLog_Q_spec hf).1.comp hfd hfm
  have hL := (N21_3.extLog_L_spec hf).1.comp hfd hfm
  have hQi := harmonicOnNhd_im_of_differentiableOn V.isOpen hQ
  have hQr := harmonicOnNhd_re_of_differentiableOn V.isOpen hQ
  have hLi := harmonicOnNhd_im_of_differentiableOn V.isOpen hL
  intro u hu
  have h := (((((hQi u hu).const_smul (c:=p.a)).sub
    ((hLi u hu).const_smul (c:=p.σ))).add ((hQr u hu).const_smul (c:=p.b))).add
    (harmonicAt_const (p.b*s))).sub (harmonicAt_const (Real.pi*p.σ))
  simpa only [PlaneRay.chartTerm,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,Pi.add_apply] using h

/-- The actual record correction is harmonic on every interior
point of the normalized middle cap. Inverting it therefore gives
a proper harmonic field mean on each interior physical trial
window, even for a conic receiver with a different parameter. -/
theorem record_correction_harmonic {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (w v : ℝ) (z : ℂ) (hz : 8<z.im) (x : ℝ) :
    let o := before w v p.ρ z 1 x
    let F := localCoord (e.inv s)∘o.f
    Harmonic (points (hCap (2*1))) (fun u=>o.correction p.q p.b u-e.chartTerm p s (F u)) := by
  intro o F
  obtain ⟨ho,hoi,hom⟩ := opening_chart w v p.ρ z 1 x one_pos (by simpa using hz)
  have hGeom := N21_3.isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by
    rw [points_punctured];exact hGeom.1
  have hfm : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
    rw [points_punctured,←exterior_eq hf]
    exact fun u hu=>⟨u,hu,rfl⟩
  have hE := exterior_correction_harmonic hf p (hfd.comp ho hom) (hfm.comp hom)
  have hO := opening_correction_harmonic w v p.ρ z 1 x p.q p.b one_pos (by simpa using hz)
  exact (hO.mono fun u hu=>mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by norm_num))).sub hE

end IGBlueprint.Lib.N28_2
