import IGBlueprint.Lib.N28_2FlatteningRealNeighborhood
import IGBlueprint.Lib.N28_2SectorHalfplaneSide

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2

/-- A closed conformal sector that misses the receiver's local
history and outgoing arc on its interior and late boundary has
the strict incoming side dictated by its early real arm. This
uses the full real pair orientation, not a presumed geometric
sign of the flattening. -/
theorem flattened_closure_side {a b : Passage} {u s : ℝ} {F : Flattening}
    (ha : a.localArc u) (hF : F.straight a u) {R : ℝ} (hR : 0<R)
    {f : ℂ→ℂ} {L : ℂ→ℂ→ℝ}
    (hfc : ContinuousOn f (closure (halfDisk R))) (hfi : InjOn f (closure (halfDisk R)))
    (hL : PairLift (closure (halfDisk R)) f L) (h0 : f 0=a.pos u)
    (e : Side) {ε : ℝ} (hε : 0<ε)
    (hAvoid : ∀ z∈closure (halfDisk R),
      (0<z.im ∨ (z.im=0 ∧ z.re∈e.opp.ray))→
      f z∉a.pos '' Icc (u-ε) (u+ε))
    (hEarly : ∀ r∈Ioo 0 R,∃ q δ : ℝ,0<δ ∧ |q|+δ<r ∧
      (∀ t∈Icc (q-δ) (q+δ),(F.F (f t)).im=0) ∧
      StrictMonoOn (fun t=>e.sign*(F.F (f t)).re) (Icc (q-δ) (q+δ)))
    {y : ℝ→ℝ} (hy : Tendsto y (𝓝[<] s) (𝓝 0))
    (hRead : ∀ᶠ v in 𝓝[<] s,y v∈e.opp.ray ∧ f (y v)=b.pos v) :
    ∀ᶠ v in 𝓝[<] s,0<F.height e.opp b v := by
  let G := F.F∘f
  obtain ⟨d,hd,hdε,_,_,r₀,hr₀,hReal⟩ := flattening_real_neighborhood ha hF hε
  have hK0 : (0:ℂ)∈closure (halfDisk R) := N27_2.mem_sector (by simpa using hR)
  have hGc : ContinuousOn G (closure (halfDisk R)) := F.F.continuous.comp_continuousOn hfc
  have hG0 : G 0=0 := by rw [G,Function.comp_apply,h0,hF.2.1]
  have hSmall : ∀ᶠ z in 𝓝[closure (halfDisk R)] 0,‖G z‖<r₀ := by
    have h := Metric.tendsto_nhds.1 (hGc 0 hK0).tendsto r₀ hr₀
    simpa [hG0,dist_zero_right] using h
  obtain ⟨η,hη,hηB⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hSmall)
  let r := min (R/2) (η/2)
  have hr : 0<r := lt_min (half_pos hR) (half_pos hη)
  have hrR : r<R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrη : r<η := (min_le_right _ _).trans_lt (half_lt_self hη)
  let K := closure (halfDisk r)
  have hSub : K⊆closure (halfDisk R) := closure_mono (inter_subset_inter_right _ (ball_subset_ball hrR.le))
  have hNorm : K⊆closedBall 0 r :=
    closure_minimal (fun _ hz=>ball_subset_closedBall hz.2) isClosed_closedBall
  have hOff (z : ℂ) (hz : z∈K) (hSide : 0<z.im ∨ (z.im=0 ∧ z.re∈e.opp.ray)) : (G z).im≠0 := by
    intro he
    have hSmall' : ‖G z‖<r₀ := hηB z
      (by rw [dist_zero_right];exact (mem_closedBall_zero_iff.1 (hNorm hz)).trans_lt hrη)
      (hSub hz)
    have h := hReal (f z) hSmall' he
    exact hAvoid z (hSub hz) hSide
      (image_mono (Icc_subset_Icc (by linarith) (by linarith)) h)
  have hGpair : PairLift K G (fun z w=>L z w+F.L (f z) (f w)) := by
    have h := flattened_sector_pair hfc hfi hL hF.1
    exact ⟨h.1.mono (fun q hq=>⟨hSub hq.1,hSub hq.2.1,hq.2.2⟩),
      fun z hz w hw hn=>h.2 z (hSub hz) w (hSub hw) hn⟩
  have hGi : InjOn G K := F.F.injective.injOn.comp (hfi.mono hSub) (fun _ _=>mem_univ _)
  obtain ⟨q,δ,hδ,hBound,hEarlyReal,hMono⟩ := hEarly r ⟨hr,hrR⟩
  have hRealE (t : ℝ) (ht : t∈Icc (q-δ) (q+δ)) : G t=(((G t).re):ℂ) :=
    Complex.ext (by simp) (by simp [G,hEarlyReal t ht])
  obtain ⟨_,hClosed⟩ := sector_halfplane_side hr (hGc.mono hSub) hGi hGpair
    (fun z hz=>hOff z (subset_closure hz) (Or.inl hz.1)) hδ hBound hRealE e hMono
  filter_upwards [hRead,Metric.tendsto_nhds.1 hy r hr] with v hv hn
  have hz : (y v:ℂ)∈K := N27_2.mem_sector (by simpa [Real.dist_eq] using hn)
  have hIm := hOff (y v) hz (Or.inr ⟨by simp,by simpa using hv.1⟩)
  have hp : 0<e.sign*(G (y v)).im := by
    refine lt_of_le_of_ne (hClosed _ hz) ?_
    intro he
    cases e <;> simp [Side.sign,hIm] at he
  have he : -e.opp.sign=e.sign := by cases e <;> norm_num [Side.opp,Side.sign]
  change 0< -e.opp.sign*(F.F (b.pos v)).im
  rw [he,←hv.2]
  exact hp

end IGBlueprint.Lib.N28_2
