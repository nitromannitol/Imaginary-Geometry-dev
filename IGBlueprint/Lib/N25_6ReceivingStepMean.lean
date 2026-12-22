import IGBlueprint.Lib.N25_6ReceivingBankAngle
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N5_2BoundaryLimits

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.PiecewiseConstantBoundaryData

/-- Reflection at reception identifies the original piecewise-constant
bank heights on the two genuine neighboring real intervals. -/
theorem receiving_step_mean {d : Steps} (hd : d.valid) {k x a : ℝ}
    {f : ℂ→ℂ} {α : ℂ→ℝ} {r : ℝ} (hr : 0<r)
    (hmap : MapsTo f H H)
    (hreal : ∀ t∈Ioo (1-r) (1+r),(f t).im=0)
    (hfc : ∀ t∈Ioo (1-r) (1+r), Tendsto f (𝓝[H] (t:ℂ)) (𝓝 (f t)))
    (hmc : ContinuousOn (fun t : ℝ=>(f t).re) (Ioo (1-r) (1+r)))
    (hmono : StrictMonoOn (fun t : ℝ=>(f t).re) (Ioo (1-r) (1+r)))
    (h₁ : f 1=(x:ℂ))
    (hα : ∀ t∈Ioo (1-r) (1+r), Tendsto α (𝓝[H] (t:ℂ)) (𝓝 a)) :
    let hL:=limUnder (𝓝[<] x) d.value
    let hR:=limUnder (𝓝[>] x) d.value
    ∃ ε>0,ε≤r∧
      (∀ t∈Ioo (1-ε) 1,Tendsto (fun z=>d.mean (f z)-chi k*α z)
        (𝓝[H] (t:ℂ)) (𝓝 (hL-chi k*a)))∧
      (∀ t∈Ioo 1 (1+ε),Tendsto (fun z=>d.mean (f z)-chi k*α z)
        (𝓝[H] (t:ℂ)) (𝓝 (hR-chi k*a)))∧
      ∃ M : ℝ,∀ᶠ z in 𝓝[H] (1:ℂ),|d.mean (f z)-chi k*α z|≤M := by
  intro hL hR
  have hI : (1:ℝ)∈Ioo (1-r) (1+r) := ⟨by linarith,by linarith⟩
  obtain ⟨δ,hδ,hlim⟩:=Supp7.exists_pos_eq_lims hd x
  have hNear : ∀ᶠ t in 𝓝 (1:ℝ),t∈Ioo (1-r) (1+r)∧ dist (f t).re x<δ := by
    have hval : (f (1:ℝ)).re=x:=by rw [Complex.ofReal_one,h₁];simp
    have hh := (hmc.continuousAt (isOpen_Ioo.mem_nhds hI)).tendsto
    rw [hval] at hh
    filter_upwards [isOpen_Ioo.mem_nhds hI,hh (ball_mem_nhds _ hδ)] with t ht hz
    exact ⟨ht,hz⟩
  obtain ⟨ε,hε,hN⟩:=Metric.eventually_nhds_iff.1 hNear
  let e:=min r ε/2
  have he : 0<e:=by dsimp [e];positivity
  have her : e≤r:=by dsimp [e];linarith [min_le_left r ε]
  have heε : e≤ε:=by dsimp [e];linarith [min_le_right r ε]
  have hN' (t:ℝ) (ht:t∈Ioo (1-e) (1+e)) :=
    hN (show dist t 1<ε by rw [Real.dist_eq,abs_lt];constructor <;> linarith [ht.1,ht.2])
  have hstep (t:ℝ) (ht:t∈Ioo (1-e) (1+e)) (hne:t≠1) :
      (f t).re∉d.changes ∧
      d.value (f t).re = if t<1 then hL else hR := by
    have hNt:=hN' t ht
    have hF1 : (f (1:ℝ)).re=x:=by rw [Complex.ofReal_one,h₁];simp
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hlt' : (f t).re<(f (1:ℝ)).re := hmono hNt.1 hI hlt
      rw [hF1] at hlt'
      have hd' : x-(f t).re<δ:=by
        have hh:=hNt.2
        rw [Real.dist_eq,abs_of_neg (sub_neg.2 hlt')] at hh
        linarith
      obtain ⟨_,hJ,_,hV⟩:=hlim (x-(f t).re) (sub_pos.2 hlt') hd'
      rw [sub_sub_cancel] at hJ hV
      exact ⟨hJ,by simpa [if_pos hlt,hL,leftLim] using hV⟩
    · have hgt' : (f (1:ℝ)).re<(f t).re := hmono hI hNt.1 hgt
      rw [hF1] at hgt'
      have hd' : (f t).re-x<δ:=by
        simpa [Real.dist_eq,abs_of_pos (sub_pos.2 hgt')] using hNt.2
      obtain ⟨hJ,_,hV,_⟩:=hlim ((f t).re-x) (sub_pos.2 hgt') hd'
      rw [add_sub_cancel] at hJ hV
      exact ⟨hJ,by simpa [if_neg hgt.not_gt,hR,rightLim] using hV⟩
  have hread (t:ℝ) (ht:t∈Ioo (1-e) (1+e)) (hne:t≠1) :
      Tendsto (fun z=>d.mean (f z)-chi k*α z) (𝓝[H] (t:ℂ))
        (𝓝 ((if t<1 then hL else hR)-chi k*a)) := by
    have htN:=(hN' t ht).1
    have hreal' : f t=((f t).re:ℂ):=Complex.ext rfl (by simp [hreal t htN])
    have hf := tendsto_nhdsWithin_iff.2 ⟨hfc t htN,
      (eventually_mem_nhdsWithin (s:=H) (a:=(t:ℂ))).mono hmap⟩
    rw [hreal'] at hf
    obtain ⟨hJ,hval⟩:=hstep t ht hne
    have hh := ((N42_1WordField.steps_mean_spec hd).2.2 _ hJ).comp hf
    rw [hval] at hh
    exact hh.sub ((hα t htN).const_mul (chi k))
  refine ⟨e,he,her,?_,?_,?_⟩
  · intro t ht
    simpa [if_pos ht.2] using hread t ⟨ht.1,by linarith [ht.2]⟩ ht.2.ne
  · intro t ht
    simpa [if_neg ht.1.not_gt] using hread t ⟨by linarith [ht.1],ht.2⟩ ht.1.ne'
  · obtain ⟨M,hM⟩:=(N42_1WordField.steps_mean_spec hd).2.1
    have ha:=(hα 1 hI).abs.eventually (gt_mem_nhds (by linarith : |a| < |a|+1))
    refine ⟨M + |chi k| * (|a| + 1),?_⟩
    filter_upwards [ha,self_mem_nhdsWithin (s:=H) (a:=(1:ℂ))] with z hz hHz
    exact (abs_sub _ _).trans (add_le_add (hM _ (hmap hHz))
      (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hz.le (abs_nonneg _)))

end IGBlueprint.Lib.N25_6
