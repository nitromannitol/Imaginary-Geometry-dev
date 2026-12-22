import IGBlueprint.Lib.N25_6SlitProtection
import IGBlueprint.Lib.N25_6LaterCutAnchorCompare
import InteractingSLE.Spec.Supplement.BHMeanReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE ConformalImage

/-- At a protected real point the centered Loewner transition has the
reflected real limit, and its canonical derivative phase vanishes. -/
theorem hydro_anchor_limit {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T : ℝ} (hT : 0≤T) {R r c : ℝ} (hr : 0<r)
    (hD : Disjoint (ball (R:ℂ) r) (fwdHull W T)) :
    let h := fun w=>fwdMap W T w+(c:ℂ)
    let a := (reflectMapOut (mapOut (fwdHull W T)) (R:ℂ)).re+c-W T
    (H\fwdHull W T)∈𝓝[H] (R:ℂ) ∧
      Tendsto h (𝓝[H] (R:ℂ)) (𝓝[H] (a:ℂ)) ∧
      Tendsto (fun w=>(logDerivFwd W T w).im) (𝓝[H] (R:ℂ)) (𝓝 0) := by
  intro h a
  let E := fwdHull W T
  let k := mapOut E
  have hE := isHPHull_fwdHull hW hT
  have hk := ConformalImage.isMapOut_mapOut hE
  have hRef := N4_1.reflectMapOut_protected hE hk hr hD
  have hs : Eᶜ∈𝓝 (R:ℂ) := Filter.mem_of_superset (ball_mem_nhds _ hr)
    (fun w hw=>fun he=>Set.disjoint_left.1 hD hw he)
  have hAlive : (H\E)∈𝓝[H] (R:ℂ) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hs] with w hw he
    exact ⟨hw,he⟩
  have hReal : reflectMapOut k (R:ℂ)=((reflectMapOut k (R:ℂ)).re:ℂ) :=
    Complex.ext rfl (by simpa using hRef.2.2.2.2 _ (mem_ball_self (half_pos hr)) (by simp))
  have hcAt : ContinuousAt (reflectMapOut k) (R:ℂ) :=
    hRef.1.continuousOn.continuousAt (ball_mem_nhds _ (half_pos hr))
  have ht : Tendsto (fun w=>reflectMapOut k w+((c:ℂ)-(W T:ℂ))) (𝓝[H] (R:ℂ))
      (𝓝 (reflectMapOut k (R:ℂ)+((c:ℂ)-(W T:ℂ)))) :=
    (hcAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=H))).add_const _
  have hta : reflectMapOut k (R:ℂ)+((c:ℂ)-(W T:ℂ))=(a:ℂ) := by
    rw [hReal]
    push_cast
    dsimp [a,k,E]
    push_cast
    ring
  rw [hta] at ht
  have hLim : Tendsto h (𝓝[H] (R:ℂ)) (𝓝 (a:ℂ)) := by
    refine ht.congr' ?_
    filter_upwards [hAlive] with w hw
    rw [reflectMapOut_of_pos k hw.1]
    have he := hk.eqOn hE (isMapOut_fwdMap hW hW0 hT) hw
    change k w = _ at he
    rw [he]
    dsimp [h]
    ring
  refine ⟨hAlive,tendsto_nhdsWithin_iff.2 ⟨hLim,?_⟩,?_⟩
  · filter_upwards [hAlive] with w hw
    change 0<(fwdMap W T w+(c:ℂ)).im
    simpa using Ito.im_fwdMap_pos hW hT hw ⟨hT,le_rfl⟩
  · apply Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure hW hW0 hT
    have hsub : fwdHull W T⊆(ball (R:ℂ) r)ᶜ :=
      fun w hw hwB=>Set.disjoint_left.1 hD hwB hw
    exact fun hm=>closure_minimal hsub isOpen_ball.isClosed_compl hm (mem_ball_self hr)

end IGBlueprint.Lib.N25_6
