import IGBlueprint.Lib.N25_6TubeCalibrations
import IGBlueprint.Lib.N25_6FiniteTubeReceiver

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3

/-- Analytic extensions over two disjoint endpoint neighborhoods
glue to the same holomorphic upper-half-plane map. -/
theorem glue_two_end_collars {g g₀ g₁ : ℂ→ℂ} {r₀ r₁ : ℝ}
    (hr₀ : 0<r₀) (hr₁ : 0<r₁) (hsep : r₀+r₁<1)
    (hg : DifferentiableOn ℂ g H)
    (hg₀ : DifferentiableOn ℂ g₀ (ball 0 r₀))
    (hg₁ : DifferentiableOn ℂ g₁ (ball 1 r₁))
    (he₀ : EqOn g₀ g (ball 0 r₀∩H))
    (he₁ : EqOn g₁ g (ball 1 r₁∩H)) :
    let U := H∪ball (0:ℂ) r₀∪ball 1 r₁
    ∃ G : ℂ→ℂ,DifferentiableOn ℂ G U∧EqOn G g H∧
      EqOn G g₀ (ball 0 r₀)∧EqOn G g₁ (ball 1 r₁) := by
  intro U
  classical
  let G (z:ℂ):=if z∈H then g z else if z∈ball 0 r₀ then g₀ z else g₁ z
  have heH : EqOn G g H:=fun z hz=>if_pos hz
  have heL : EqOn G g₀ (ball 0 r₀):=by
    intro z hz
    by_cases h:z∈H
    · dsimp only [G];rw [if_pos h];exact (he₀ ⟨hz,h⟩).symm
    · dsimp only [G];rw [if_neg h,if_pos hz]
  have heR : EqOn G g₁ (ball 1 r₁):=by
    intro z hz
    by_cases h:z∈H
    · dsimp only [G];rw [if_pos h];exact (he₁ ⟨hz,h⟩).symm
    · have hn : z∉ball (0:ℂ) r₀:=by
        intro h'
        have htri:=dist_triangle (0:ℂ) z 1
        rw [dist_comm (0:ℂ) 1,dist_zero_right,norm_one,dist_comm (0:ℂ) z] at htri
        have h0:=mem_ball.1 h'
        have h1:=mem_ball.1 hz
        linarith [dist_comm (0:ℂ) z]
      dsimp only [G];rw [if_neg h,if_neg hn]
  refine ⟨G,?_,heH,heL,heR⟩
  rintro z ((hz|hz)|hz)
  · exact (((hg.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_H.mem_nhds hz) heH)).differentiableAt.differentiableWithinAt
  · exact (((hg₀.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heL)).differentiableAt.differentiableWithinAt
  · exact (((hg₁.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heR)).differentiableAt.differentiableWithinAt

/-- The finite reciprocal chart has one analytic neighborhood of the
entire crossing, with nonzero derivatives along the genuine endpoints. -/
theorem tube_reciprocal_endpoint_extension {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s)) (T : TerminalTube e s z x)
    (hxExt : (x:ℂ)-z∈e.exterior s)
    {R₀ : ℝ} (hR₀ : 0<R₀) {Gd : ℂ→ℂ}
    (hGd : DifferentiableOn ℂ Gd (ball 0 R₀))
    (hGde : EqOn Gd (tubeFiniteDisk T) (ball 0 R₀∩H))
    (hGdr : ∀ w∈ball 0 R₀,w.im=0→‖Gd w‖=1)
    (hGd₀ : Gd 0=cis (-e.U s))
    (hgd : DifferentiableOn ℂ (tubeFiniteDisk T) H)
    (hgi : InjOn (tubeFiniteDisk T) H)
    (hgm : MapsTo (tubeFiniteDisk T) H puncDisc)
    (hge : EqOn (tubeFiniteDisk T) (e.jCoord s∘tubeFinitePhys T) H)
    {R₁ : ℝ} (hR₁ : 0<R₁) {P : ℂ→ℂ} (hP : DifferentiableOn ℂ P (ball 1 R₁))
    (hPe : EqOn P (localCoord (T.F∘ψ 1)) (ball 1 R₁∩Hbar))
    (hP₁ : P 1=(x:ℂ)) (hPpos : 0<(deriv P 1).re) :
    ∃ U : Set ℂ,IsOpen U∧H⊆U∧(0:ℂ)∈U∧(1:ℂ)∈U∧
      ∃ G : ℂ→ℂ,DifferentiableOn ℂ G U∧EqOn G (tubeFiniteDisk T) H∧
      G 0=cis (-e.U s)∧G 1=e.jCoord s ((x:ℂ)-z)∧
      ArgOf (-(e.U s)+π/2) (deriv G 0)∧deriv G 1≠0 := by
  have hMap₀ : MapsTo Gd (ball 0 R₀∩H) D := fun w hw=>
    (hGde hw).symm ▸ (hgm hw.2).1
  have hInj₀ : InjOn Gd (ball 0 R₀∩H) := by
    intro v hv w hw h;rw [hGde hv,hGde hw] at h;exact hgi hv.2 hw.2 h
  obtain ⟨d,hd,hDer⟩:=disk_angular_derivative_at_zero hR₀ hGd hGdr hMap₀ hInj₀
  have hLaunchArg : ArgOf (-(e.U s)+π/2) (deriv Gd 0) := by
    rw [hDer,hGd₀]
    have h := N4_5X.argOf_mul (N4_5X.argOf_mul (N4_5X.argOf_pos hd)
      (show ArgOf (π/2) I from by refine ⟨I_ne_zero,?_⟩;simp [cis,Complex.exp_pi_div_two_mul_I])) (show ArgOf (-(e.U s)) (cis (-e.U s)) from by simpa [cis,Complex.mul_im] using N4_5X.argOf_exp ((-(e.U s):ℝ) * Complex.I))
    convert h using 1 <;> ring
  have hOpen : IsOpen (e.exterior s):=he.1.1.2.1.1.preimage OnePoint.continuous_coe
  have hnear : ∀ᶠ v in 𝓝 (1:ℂ),P v-z∈e.exterior s:=
    ((hP.continuousOn.continuousAt (ball_mem_nhds _ hR₁)).sub continuousAt_const).eventually
      (by change e.exterior s∈𝓝 (P 1-z);rw [hP₁];exact hOpen.mem_nhds hxExt)
  obtain ⟨r₁,hr₁,hN⟩:=Metric.eventually_nhds_iff.1 hnear
  let r:=min r₁ (min R₁ (1/4))
  let l:=min R₀ (1/4)
  have hr : 0<r:=lt_min hr₁ (lt_min hR₁ (by norm_num))
  have hl : 0<l:=lt_min hR₀ (by norm_num)
  have hrR : r≤R₁:=(min_le_right _ _).trans (min_le_left _ _)
  have hsep : l+r<1:=by
    have h1 : l≤1/4:=min_le_right _ _
    have h2 : r≤1/4:=(min_le_right _ _).trans (min_le_right _ _)
    linarith
  let Gr (v:ℂ):=e.jCoord s (P v-z)
  have hGr : DifferentiableOn ℂ Gr (ball 1 r) :=
    (differentiableOn_jCoord he).comp ((hP.mono (ball_subset_ball hrR)).sub_const z)
      (fun v hv=>hN (ball_subset_ball (min_le_left _ _) hv))
  have hGre : EqOn Gr (tubeFiniteDisk T) (ball 1 r∩H) := by
    intro v hv
    rw [hge hv.2]
    change e.jCoord s (P v-z)=e.jCoord s (localCoord (T.F∘ψ 1) v-z)
    rw [hPe ⟨ball_subset_ball hrR hv.1,le_of_lt (show 0<v.im from hv.2)⟩]
  have hGr₁ : Gr 1=e.jCoord s ((x:ℂ)-z):=by dsimp [Gr];rw [hP₁]
  have hGrn : deriv Gr 1≠0 := by
    have hpExt : P 1-z∈e.exterior s:=by rw [hP₁];exact hxExt
    have hd₁ := hasDerivAt_jCoord he hpExt
    have hd₂ := ((hP.differentiableAt (ball_mem_nhds _ hR₁)).hasDerivAt.sub_const z)
    have hder:=(hd₁.comp 1 hd₂).deriv
    change deriv Gr 1=_ at hder
    rw [hder]
    exact mul_ne_zero (inv_ne_zero (QuantumZipper.CA.deriv_ne_zero_of_injOn puncDisc.isOpen
      (isConformalBijection_chart he).1 (isConformalBijection_chart he).2.injOn (jCoord_mem he hpExt)))
      (fun h=>by rw [h] at hPpos;simp at hPpos)
  let U:=H∪ball (0:ℂ) l∪ball 1 r
  have hU : IsOpen U:=(isOpen_H.union isOpen_ball).union isOpen_ball
  obtain ⟨G,hG,hGe,hG₀,hG₁⟩:=glue_two_end_collars hl hr hsep hgd
    (hGd.mono (ball_subset_ball (min_le_left _ _))) hGr
    (hGde.mono (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _)))) hGre
  refine ⟨U,hU,fun _ h=>Or.inl (Or.inl h),Or.inl (Or.inr (mem_ball_self hl)),
    Or.inr (mem_ball_self hr),G,hG,hGe,?_,?_,?_,?_⟩
  · rw [hG₀ (mem_ball_self hl),hGd₀]
  · rw [hG₁ (mem_ball_self hr),hGr₁]
  · rw [(eventuallyEq_of_mem (ball_mem_nhds _ hl) hG₀).deriv_eq]
    exact hLaunchArg
  · rw [(eventuallyEq_of_mem (ball_mem_nhds _ hr) hG₁).deriv_eq]
    exact hGrn

end IGBlueprint.Lib.N25_6
