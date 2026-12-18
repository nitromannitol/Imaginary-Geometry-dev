import IGBlueprint.Lib.N4_1DriverCorrection

/-! Local reflected disks suffice for the correction. The chart domain
can move with time and need not contain the entire segment between
two distinct marks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Metric Topology
namespace IGBlueprint.Lib.N4_1

variable {X : Type} [TopologicalSpace X] {U : Set (X × ℂ)} {w v : X → ℂ}
    {f : X → ℂ → ℂ}

theorem continuousOn_chart_restrict {g : X → ℂ → ℂ}
    (hg : ContinuousOn (fun p : X × ℂ => g p.1 p.2) U)
    {A : Set X} {D : Set ℂ} (h : A ×ˢ D ⊆ U) :
    ContinuousOn (fun p : A × ℂ => g p.1 p.2) (univ ×ˢ D) := by
  have hm : MapsTo (fun p : A × ℂ => ((p.1 : X),p.2)) (univ ×ˢ D) U :=
    fun p hp => h ⟨p.1.property,hp.2⟩
  exact hg.comp (by fun_prop) hm

theorem continuous_correction_moving
    (ho : IsOpen U) (hw : Continuous w) (hv : Continuous v)
    (hwU : ∀ x, (x,w x) ∈ U) (hvU : ∀ x, (x,v x) ∈ U)
    (hf : ∀ x, DifferentiableOn ℂ (f x) {z | (x,z) ∈ U})
    (hi : ∀ x, InjOn (f x) {z | (x,z) ∈ U}) (ha : ∀ x, deriv (f x) (w x) ≠ 0)
    (h₀ : ContinuousOn (fun p : X × ℂ => f p.1 p.2) U)
    (h₁ : ContinuousOn (fun p : X × ℂ => deriv (f p.1) p.2) U)
    (h₂ : ContinuousOn (fun p : X × ℂ => deriv (deriv (f p.1)) p.2) U) :
    Continuous fun x => driverCorrection (f x) (w x) (v x) := by
  apply continuous_iff_continuousAt.2
  intro x
  by_cases he : w x = v x
  · obtain ⟨A,V,hAo,hx,hVo,hwV,hAV⟩ := mem_nhds_prod_iff'.1 (ho.mem_nhds (hwU x))
    obtain ⟨r,hr,hV⟩ := Metric.isOpen_iff.1 hVo _ hwV
    let D := ball (w x) r
    let B := A ∩ w ⁻¹' D ∩ v ⁻¹' D
    have hxB : B ∈ 𝓝 x := by
      have h : D ∈ 𝓝 (w x) := ball_mem_nhds _ hr
      exact inter_mem (inter_mem (hAo.mem_nhds hx) (hw.continuousAt h))
        (hv.continuousAt (he ▸ h))
    have hB : B ×ˢ D ⊆ U := fun p hp => hAV ⟨hp.1.1.1,hV hp.2⟩
    have hsub (t : B) : D ⊆ {z | ((t : X),z) ∈ U} := fun _ hz => hB ⟨t.property,hz⟩
    have hcont : ContinuousOn (fun t => driverCorrection (f t) (w t) (v t)) B := by
      apply continuousOn_iff_continuous_domRestrict.2
      exact continuous_correction (X := B) (O := D) (f := fun t : B => f t.val)
        (w := fun t => w t.val) (v := fun t => v t.val)
        isOpen_ball (convex_ball (w x) r) (hw.comp continuous_subtype_val) (hv.comp continuous_subtype_val)
        (fun t => t.property.1.2) (fun t => t.property.2)
        (fun t => (hf t).mono (hsub t)) (fun t => (hi t).mono (hsub t)) (fun t => ha t)
        (continuousOn_chart_restrict (g := fun t => deriv (f t)) h₁ hB) (continuousOn_chart_restrict (g := fun t => deriv (deriv (f t))) h₂ hB)
    exact hcont.continuousAt hxB
  · have ne (y) (h : w y ≠ v y) : f y (w y) ≠ f y (v y) :=
      fun e => h (hi y (hwU y) (hvU y) e)
    have hw' : Continuous (fun y => f y (w y)) :=
      h₀.comp_continuous (continuous_id.prodMk hw) hwU
    have hv' : Continuous (fun y => f y (v y)) :=
      h₀.comp_continuous (continuous_id.prodMk hv) hvU
    have ha' : Continuous (fun y => deriv (f y) (w y)) :=
      h₁.comp_continuous (continuous_id.prodMk hw) hwU
    have H : ContinuousAt (fun y => deriv (f y) (w y) / (f y (w y) - f y (v y)) -
        1 / (w y - v y)) x :=
      (ha'.continuousAt.div (hw'.sub hv').continuousAt (sub_ne_zero.2 (ne x he))).sub
        (continuousAt_const.div (hw.sub hv).continuousAt (sub_ne_zero.2 he))
    apply H.congr
    filter_upwards [(hw.sub hv).continuousAt.eventually_ne (sub_ne_zero.2 he)] with y hy
    exact (correction_off (sub_ne_zero.1 hy) (ne y (sub_ne_zero.1 hy))).symm

end IGBlueprint.Lib.N4_1
