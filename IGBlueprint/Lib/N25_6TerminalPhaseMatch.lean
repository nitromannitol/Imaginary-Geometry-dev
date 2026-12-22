import IGBlueprint.Lib.N25_6OpeningAbsoluteField
import IGBlueprint.Lib.N25_6RealCollarLift
import IGBlueprint.Lib.N25_6OpeningBranches

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_3LiftDivide N5_3LiftBase

/-- On a connected domain, equal approach values at one accessible
boundary point fix two argument lifts of the same function exactly. -/
theorem arg_lifts_eq_at_boundary {E : Type*} [TopologicalSpace E] {D : Set E} (hD : IsPreconnected D)
    {z₀ : E} (hz₀ : z₀∈closure D)
    {g : E→ℂ} {a b : E→ℝ} (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (ha' : ∀ z∈D,ArgOf (a z) (g z)) (hb' : ∀ z∈D,ArgOf (b z) (g z))
    {c : ℝ} (hLa : Tendsto a (𝓝[D] z₀) (𝓝 c))
    (hLb : Tendsto b (𝓝[D] z₀) (𝓝 c)) : EqOn a b D := by
  haveI : NeBot (𝓝[D] z₀) := mem_closure_iff_nhdsWithin_neBot.1 hz₀
  have hm : MapsTo (fun z=>a z-b z) D N4_5.TT := by
    intro z hz
    have hh := argOf_quotient (ha' z hz) (hb' z hz)
    rw [div_self (hb' z hz).1] at hh
    simpa using N4_5X.argOf_sub_mem_TT hh
  intro z hz
  have he : (fun w=>a w-b w) =ᶠ[𝓝[D] z₀] fun _=>a z-b z := by
    filter_upwards [self_mem_nhdsWithin (s:=D) (a:=z₀)] with w hw
    exact hD.constant_of_mapsTo N4_5.isDiscrete_TT (ha.sub hb) hm hw hz
  have hh := hLa.sub hLb
  rw [sub_self] at hh
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) hh)

/-- The absolute disk argument and derivative normalization telescope
through the two actual launch coordinates, including the real turn
at the launch. -/
theorem terminal_opening_phase_calibration {o : Opening} {N : Nest} (hu : o.usable N)
    {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D) (hD0 : (0:ℂ)∈closure D)
    {q f g : ℂ→ℂ} {a b δ θ : ℂ→ℝ}
    (hqd : DifferentiableOn ℂ q D) (hfd : DifferentiableOn ℂ f D)
    (hqm : MapsTo q D (points N.outer.inside)) (hfm : MapsTo f D H)
    (hg : DifferentiableOn ℂ g H) (hEq : EqOn (g∘f) (o.f∘q) D)
    (ha : Lift D q a) (hb : Lift D f b)
    (hδ : ContinuousOn δ H) (hδarg : ∀ z∈H,ArgOf (δ z) (g z))
    (hθ : Lift H g θ)
    (hq0 : Tendsto q (𝓝[D] (0:ℂ)) (𝓝 0))
    (hf0 : Tendsto f (𝓝[D] (0:ℂ)) (𝓝 0))
    (ha0 : Tendsto a (𝓝[D] (0:ℂ)) (𝓝 0))
    (hb0 : Tendsto b (𝓝[D] (0:ℂ)) (𝓝 0))
    (hδ0 : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 o.a.w))
    (hθ0 : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (o.a.w+π/2))) :
    ∀ z∈D,
      δ (f z)=Opening.sameBranch N o.f o.a.w (q z) ∧
      θ (f z)+b z=Opening.sameBranch N (deriv o.f) (o.a.w+π/2) (q z)+a z := by
  let K:=closure (points N.outer.inside)
  let δo:=Opening.sameBranch N o.f o.a.w
  let θo:=Opening.sameBranch N (deriv o.f) (o.a.w+π/2)
  obtain ⟨⟨hδoc,hδo0,hδoa⟩,⟨hθoc,hθo0,hθoa⟩⟩:=opening_sameBranch_specs o N hu
  have hqK : MapsTo q D K:=hqm.mono_right subset_closure
  have h0K : (0:ℂ)∈K:=by
    simpa using N4_1.cap_real_mem_closure hu.2.1.2.2.1
      (show (0:ℝ)∈N.outer.flat from ⟨hu.2.1.2.2.1.1.le,hu.2.1.2.2.1.2.1.le⟩)
  have hqL : Tendsto q (𝓝[D] (0:ℂ)) (𝓝[K] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hq0,(eventually_mem_nhdsWithin (s:=D) (a:=(0:ℂ))).mono hqK⟩
  have hfL : Tendsto f (𝓝[D] (0:ℂ)) (𝓝[H] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hf0,(eventually_mem_nhdsWithin (s:=D) (a:=(0:ℂ))).mono hfm⟩
  have hδoL := (hδoc 0 h0K).tendsto.comp hqL
  have hθoL := (hθoc 0 h0K).tendsto.comp hqL
  have hδe : EqOn (δ∘f) (δo∘q) D := by
    apply arg_lifts_eq_at_boundary hDc hD0
      (hδ.comp hfd.continuousOn hfm) (hδoc.comp hqd.continuousOn hqK)
      (g:=g∘f)
    · exact fun z hz=>hδarg _ (hfm hz)
    · intro z hz
      rw [hEq hz]
      exact hδoa _ (hqK hz)
    · exact hδ0.comp hfL
    · simpa [δo,hδo0] using hδoL
  have hz : 0<o.z.im:=by linarith [hu.1.2.1,hu.1.2.2.1]
  have hoDiff := (N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz).1
  have hθe : EqOn (fun z=>θ (f z)+b z) (fun z=>θo (q z)+a z) D := by
    apply arg_lifts_eq_at_boundary hDc hD0
      ((hθ.1.comp hfd.continuousOn hfm).add hb.1)
      ((hθoc.comp hqd.continuousOn hqK).add ha.1)
      (g:=deriv (g∘f))
    · intro z hz
      have hd := ((hg.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hfm hz))).hasDerivAt.comp z
        (hfd.differentiableAt (hD.mem_nhds hz)).hasDerivAt).deriv
      rw [hd]
      exact N4_5X.argOf_mul (hθ.2 _ (hfm hz)) (hb.2 z hz)
    · intro z hz
      have hd := ((hoDiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (N4_1.inside_le_hWin hu.2.1.2.2.1 (hqm hz)))).hasDerivAt.comp z
        (hqd.differentiableAt (hD.mem_nhds hz)).hasDerivAt).deriv
      rw [(eventuallyEq_of_mem (hD.mem_nhds hz) hEq).deriv_eq,show deriv (o.f∘q) z=deriv o.f (q z)*deriv q z from hd]
      exact N4_5X.argOf_mul (hθoa _ (hqK hz)) (ha.2 z hz)
    · exact (hθ0.comp hfL).add hb0
    · have h := hθoL.add ha0
      simp only [θo,hθo0] at h
      exact h
  exact fun z hz=>⟨hδe hz,hθe hz⟩

end IGBlueprint.Lib.N25_6
