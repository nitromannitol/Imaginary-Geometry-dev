import IGBlueprint.Lib.N25_6TubeAnalyticPath

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3

/-- The finite reciprocal chart has one analytic neighborhood of the
entire crossing, with nonzero derivatives along the genuine endpoints. -/
theorem aimed_reciprocal_endpoint_extension {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s)) {g f : ℂ→ℂ}
    (hxExt : (x:ℂ)-z∈e.exterior s)
    {R₀ : ℝ} (hR₀ : 0<R₀) {Gd : ℂ→ℂ}
    (hGd : DifferentiableOn ℂ Gd (ball 0 R₀))
    (hGde : EqOn Gd g (ball 0 R₀∩H))
    (hGdr : ∀ w∈ball 0 R₀,w.im=0→‖Gd w‖=1)
    (hGd₀ : Gd 0=cis (-e.U s))
    (hgd : DifferentiableOn ℂ g H)
    (hgi : InjOn g H)
    (hgm : MapsTo g H puncDisc)
    (hge : EqOn g (fun v=>e.jCoord s (f v-z)) H)
    {R₁ : ℝ} (hR₁ : 0<R₁) {P : ℂ→ℂ} (hP : DifferentiableOn ℂ P (ball 1 R₁))
    (hPe : EqOn P f (ball 1 R₁∩H))
    (hP₁ : P 1=(x:ℂ)) (hPpos : 0<(deriv P 1).re) :
    ∃ U : Set ℂ,IsOpen U∧H⊆U∧(0:ℂ)∈U∧(1:ℂ)∈U∧
      ∃ G : ℂ→ℂ,DifferentiableOn ℂ G U∧EqOn G g H∧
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
      (by change ∀ᶠ y in 𝓝 (P 1-z),y∈e.exterior s;rw [hP₁];exact hOpen.mem_nhds hxExt)
  obtain ⟨r₁,hr₁,hN⟩:=Metric.eventually_nhds_iff.1 hnear
  let r:=min r₁ (min R₁ (1/4))
  let l:=min R₀ (1/4)
  have hr : 0<r:=lt_min hr₁ (lt_min hR₁ (by norm_num))
  have hl : 0<l:=lt_min hR₀ (by norm_num)
  have hrR : r≤R₁:=(min_le_right _ _).trans (min_le_left _ _)
  have hsep : l+r<1:=by dsimp [l,r];linarith [min_le_right R₀ (1/4),min_le_right r₁ (min R₁ (1/4)),min_le_right R₁ (1/4)]
  let Gr (v:ℂ):=e.jCoord s (P v-z)
  have hGr : DifferentiableOn ℂ Gr (ball 1 r) :=
    (differentiableOn_jCoord he).comp ((hP.mono (ball_subset_ball hrR)).sub_const z)
      (fun v hv=>hN (ball_subset_ball (min_le_left _ _) hv))
  have hGre : EqOn Gr g (ball 1 r∩H) := by
    intro v hv
    rw [hge hv.2]
    change e.jCoord s (P v-z)=e.jCoord s (f v-z)
    rw [hPe ⟨ball_subset_ball hrR hv.1,hv.2⟩]
  have hGr₁ : Gr 1=e.jCoord s ((x:ℂ)-z):=by dsimp [Gr];rw [hP₁]
  have hGrn : deriv Gr 1≠0 := by
    have hpExt : P 1-z∈e.exterior s:=by rw [hP₁];exact hxExt
    have hd₁ := hasDerivAt_jCoord he hpExt
    have hd₂ := ((hP.differentiableAt (ball_mem_nhds _ hR₁)).hasDerivAt.sub_const z)
    change deriv (e.jCoord s∘fun v=>P v-z) 1≠0
    rw [(hd₁.comp 1 hd₂).deriv]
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
