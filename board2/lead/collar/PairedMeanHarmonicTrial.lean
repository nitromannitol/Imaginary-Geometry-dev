import IGBlueprint.Lib.N4_1LaunchPhysicalTransition
import IGBlueprint.Lib.N4_1ActiveImageBuffer
import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Restart
import InteractingSLE.Foundations.Complex.DerivLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand

/-- The restarted mean including both the actual Loewner winding and the
launch derivative lift, on the physical active part of the outer cap. -/
def closedLaunchMean (q : ℝ) (A : Launch) (a : Stage) (s : ℝ≥0) (z : ℂ) : ℝ :=
  let W := fun r : ℝ => a.W r.toNNReal
  let f := localCoord A.embed
  (a.reword A.word s).mean q (fwdMap W s (f z))-
    chi q*((logDerivFwd W s (f z)).im+A.arg z)

theorem closed_launch_mean_harmonic {N : Nest} {A : Launch} (hA : A.valid N)
    (q : ℝ) (a : Stage) (s : ℝ≥0) (haw : Continuous a.W) :
    let W := fun r : ℝ => a.W r.toNNReal
    let f := localCoord A.embed
    let D := points N.outer.inside∩f ⁻¹' (H\fwdHull W s)
    InnerProductSpace.HarmonicOnNhd (closedLaunchMean q A a s) D := by
  intro W f D
  have hW : Continuous W := haw.comp continuous_real_toNNReal
  have hDo : IsOpen (H\fwdHull W s) := (isHPHull_fwdHull hW s.coe_nonneg).isOpen
  have hfd : DifferentiableOn ℂ f (points N.outer.inside) := hA.2.2.2.2.2.2.1
  have hO : IsOpen D := hfd.continuousOn.isOpen_inter_preimage N.outer.inside.isOpen hDo
  have hg := (FwdHolo.differentiableOn_fwdMap hW s.coe_nonneg).comp
    (hfd.mono (show D⊆points N.outer.inside from inter_subset_left)) (fun z hz => hz.2)
  have hlog := (isDerivLog_fwdMap hW s.coe_nonneg).1.comp
    (hfd.mono (show D⊆points N.outer.inside from inter_subset_left)) (fun z hz => hz.2)
  intro z hz
  have hmean := harmonicAt_comp (f:=fwdMap W s ∘ f) ((mean_ext (a.reword A.word s) q).1 _
    (FwdHolo.mapsTo_fwdMap hW s.coe_nonneg hz.2)) (hg.analyticAt (hO.mem_nhds hz))
  have hl := (hlog.analyticAt (hO.mem_nhds hz)).harmonicAt_im
  have ha := harmonicOnNhd_lift N.outer.inside.isOpen hfd hA.2.2.2.2.2.2.2.1 z hz.1
  exact hmean.sub ((hl.add ha).const_smul (c:=chi q))

/-- The actual physical restarted-mean difference, restricted to the
common active part, is harmonic in the centered coordinate. -/
theorem paired_mean_profile_harmonic {N : Nest} {A B : Launch} (hn : N.valid) (ha : A.valid N) (hb : B.valid N)
    {a b : Stage} (haw : Continuous a.W) (hbw : Continuous b.W) (ha0 : a.W 0=0)
    {s t : ℝ≥0}
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈fwdHull (fun r : ℝ => a.W r.toNNReal) s ↔
      localCoord B.embed z∈fwdHull (fun r : ℝ => b.W r.toNNReal) t)
    (q : ℝ) {δ : ℂ → ℝ}
    (hδ : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\fwdHull (fun r : ℝ => a.W r.toNNReal) s →
      δ z=closedLaunchMean q A a s z-closedLaunchMean q B b t z) :
    let f := localCoord A.embed
    let W := fun r : ℝ => a.W r.toNNReal
    let F := fwdMapInv W s
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let P := H∩F ⁻¹' (f '' points N.outer.inside)
    InnerProductSpace.HarmonicOnNhd (δ ∘ i ∘ F) P := by
  intro f W F i P
  let U := points N.outer.inside
  let K := closure U
  let W₂ := fun r : ℝ => b.W r.toNNReal
  let D₁ := U∩f ⁻¹' (H\fwdHull W s)
  let D₂ := U∩(localCoord B.embed) ⁻¹' (H\fwdHull W₂ t)
  have hW : Continuous W := haw.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W] using ha0
  obtain ⟨hfc,hfi⟩ := launch_closed_outer_coordinate ha
  obtain ⟨hBij,hUo,_,_,_,_,_,_,_,_,_,_⟩ := launch_coordinate_buffers hn ha
  have hi₀ := isConformalBijection_invFunOn N.outer.inside.isOpen hBij
  have hEq : EqOn i (Function.invFunOn f U) (f '' U) := by
    rintro _ ⟨z,hz,rfl⟩
    change Function.invFunOn f K (f z)=Function.invFunOn f U (f z)
    rw [hfi.leftInvOn_invFunOn (subset_closure hz),hBij.2.injOn.leftInvOn_invFunOn hz]
  have hid : DifferentiableOn ℂ i (f '' U) := hi₀.1.congr hEq
  have hF := isConformalBijection_fwdMapInv hW hW0 s.coe_nonneg
  have hPo : IsOpen P := hF.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hUo
  have hiF : DifferentiableOn ℂ (i ∘ F) P := hid.comp
    (hF.1.mono inter_subset_left) (fun z hz => hz.2)
  have hmap (y : ℂ) (hy : y∈P) : i (F y)∈D₁ ∧ i (F y)∈D₂ := by
    obtain ⟨v,hv,he⟩ := hy.2
    have hleft : i (F y)=v := by rw [←he]; exact hfi.leftInvOn_invFunOn (subset_closure hv)
    have hvA : f v∈H\fwdHull W s := by rw [he]; exact hF.2.mapsTo hy.1
    rw [hleft]
    exact ⟨⟨hv,hvA⟩,⟨hv,(embed_pt hb hv).2,fun h => hvA.2 ((hfill v (subset_closure hv)).2 h)⟩⟩
  have h₁ := closed_launch_mean_harmonic ha q a s haw
  have h₂ := closed_launch_mean_harmonic hb q b t hbw
  have hdiff : InnerProductSpace.HarmonicOnNhd
      (fun z => closedLaunchMean q A a s (i (F z))-closedLaunchMean q B b t (i (F z))) P := by
    intro z hz
    exact (harmonicAt_comp (f:=i ∘ F) (h₁ _ (hmap z hz).1) (hiF.analyticAt (hPo.mem_nhds hz))).sub
      (harmonicAt_comp (f:=i ∘ F) (h₂ _ (hmap z hz).2) (hiF.analyticAt (hPo.mem_nhds hz)))
  intro z hz
  have he : (fun z => closedLaunchMean q A a s (i (F z))-closedLaunchMean q B b t (i (F z))) =ᶠ[𝓝 z]
      δ ∘ i ∘ F := by
    filter_upwards [hPo.mem_nhds hz] with v hv
    exact (hδ _ (hmap v hv).1.1 (hmap v hv).1.2).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds he).1 (hdiff z hz)

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.closed_launch_mean_harmonic
#print axioms IGBlueprint.Lib.N4_1.paired_mean_profile_harmonic
