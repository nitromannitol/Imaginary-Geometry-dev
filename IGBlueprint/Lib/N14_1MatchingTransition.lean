import IGBlueprint.Lib.N14_1TransitionWall
import IGBlueprint.Lib.N14_1PocketInitialWord
import IGBlueprint.Lib.N14_1TransitionLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- In two normalized pocket coordinates with the same opening readings,
a calibrated common-cap transition supplies precisely the legal matching
launches of the frozen local graph theorem on a smaller nested half-disk. -/
theorem exists_matching_transition_launch {u v : Word} (hu : u.legal) (hv : v.legal)
    (he : ∀ s, u.cum s 0 = v.cum s 0) (k : ℝ) {F : SphereMap} {a : ℂ → ℝ}
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hFcont : ContinuousOn F (closure (pt '' halfDisk ρ)))
    (hFinj : InjOn F (closure (pt '' halfDisk ρ)))
    (hFm : MapsTo F (pt '' halfDisk ρ) half) (hF0 : F (pt 0) = pt 0)
    (hFpole : pole ∉ F '' closure (pt '' halfDisk ρ))
    (hFd : DifferentiableOn ℂ (localCoord F) (halfDisk ρ))
    (hray : ∀ side : Side, ∀ x ∈ Icc (-ρ) ρ, x ∈ side.ray →
      ∃ y ∈ side.ray, F (realPt x) = realPt y)
    (ha : Lift (halfDisk δ) (localCoord F) a)
    (halim : ∀ t ∈ Ioo (-δ) δ, Tendsto a (𝓝[halfDisk δ] (t : ℂ)) (𝓝 0)) :
    ∃ η > 0, 3*η < δ ∧ let N := N6_3Nest.semiNest η
      N.valid ∧ (N37_3.idLaunch u).valid N ∧ (⟨v,F,a⟩ : Launch).valid N ∧
        (N37_3.idLaunch u).matchesOn N k ⟨v,F,a⟩ := by
  let W := fun x : ℝ => (value (F (realPt x))).re
  let I := Icc (-ρ) ρ
  obtain ⟨hWcont,hWmono,hW0,hWreal⟩ := transition_wall_data hρ hFcont hFinj hF0 hray
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith,hρ.le⟩
  obtain ⟨εu,hεu,huMatch⟩ := exists_initial_word_match hu.1 k
  obtain ⟨εv,hεv,hvMatch⟩ := exists_initial_word_match hv.1 k
  let w := Word.adjacent (u.cum .left 0) (u.cum .right 0)
  have hw : Word.adjacent (v.cum .left 0) (v.cum .right 0) = w := by dsimp [w]; rw [← he .left,← he .right]
  rw [hw] at hvMatch
  have huMatch' (x : ℝ) (hx : x ∈ Ioo (-εu) εu) :
      (x ∈ u.marks ↔ x ∈ w.marks) ∧ (x ∉ u.marks → u.heights k x = w.heights k x) := huMatch x hx
  have hvMatch' (x : ℝ) (hx : x ∈ Ioo (-εv) εv) :
      (x ∈ v.marks ↔ x ∈ w.marks) ∧ (x ∉ v.marks → v.heights k x = w.heights k x) := hvMatch x hx
  have hc : ContinuousWithinAt W I 0 := hWcont 0 h0I
  obtain ⟨ε,hε,hWsmall⟩ := Metric.continuousWithinAt_iff.1 hc εv hεv
  let η := min δ (min εu ε) / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have h3δ : 3*η < δ := by dsimp [η]; linarith [min_le_left δ (min εu ε)]
  have h3u : 3*η < εu := by dsimp [η]; linarith [min_le_right δ (min εu ε),min_le_left εu ε]
  have h3ε : 3*η < ε := by dsimp [η]; linarith [min_le_right δ (min εu ε),min_le_right εu ε]
  have h3ρ : 3*η ≤ ρ := h3δ.le.trans hδρ
  let N := N6_3Nest.semiNest η
  have hN := N6_3Nest.semiNest_valid hη
  have hO : points N.outer.inside = halfDisk (3*η) := by
    change interior (halfDisk (3*η)) = _
    exact (N26_2.isOpen_halfDisk _).interior_eq
  have hOS : onSphere N.outer.inside = pt '' halfDisk (3*η) := by rw [onSphere,hO]
  have hOD : points N.outer.inside ⊆ halfDisk δ := by
    rw [hO]; exact fun z hz => ⟨hz.1,ball_subset_ball h3δ.le hz.2⟩
  have hOR : points N.outer.inside ⊆ halfDisk ρ := by
    rw [hO]; exact fun z hz => ⟨hz.1,ball_subset_ball h3ρ hz.2⟩
  have hOK : closure (onSphere N.outer.inside) ⊆ closure (pt '' halfDisk ρ) :=
    closure_mono (image_mono hOR)
  have hflat : N.outer.flat ⊆ I := by
    intro x hx
    change x ∈ Icc (-(3*η)) (3*η) at hx
    exact ⟨by linarith [hx.1],hx.2.trans h3ρ⟩
  have hB : (⟨v,F,a⟩ : Launch).valid N := by
    refine ⟨N5_2.ready_of_legal hv,hF0,hFcont.mono hOK,hFinj.mono hOK,
      ?_,fun h => hFpole (image_mono hOK h),hFd.mono hOR,⟨ha.1.mono hOD,fun z hz => ha.2 z (hOD hz)⟩,
      hWmono.mono hflat,fun x hx => hWreal x (hflat hx)⟩
    exact fun z hz => hFm ((image_mono hOR) hz)
  refine ⟨η,hη,h3δ,hN,N37_3.idLaunch_valid hN (N5_2.ready_of_legal hu),hB,?_⟩
  intro x hx
  change x ∈ Ioo (-(3*η)) (3*η) at hx
  have hxI : x ∈ I := ⟨by linarith [hx.1],hx.2.le.trans h3ρ⟩
  have hxU : x ∈ Ioo (-εu) εu := ⟨by linarith [hx.1],hx.2.trans h3u⟩
  have hxD : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1],hx.2.trans h3δ⟩
  have hxε : dist x 0 < ε := by rw [Real.dist_eq,sub_zero,abs_lt]; exact ⟨by linarith [hx.1],hx.2.trans h3ε⟩
  have hWsmall' := hWsmall hxI hxε
  change dist (W x) (W 0) < εv at hWsmall'
  rw [show W 0 = 0 from hW0,Real.dist_eq,sub_zero,abs_lt] at hWsmall'
  obtain ⟨huMark,huHeight⟩ := huMatch' x hxU
  obtain ⟨hvMark,hvHeight⟩ := hvMatch' (W x) hWsmall'
  have hWzero : W x = 0 ↔ x = 0 := by
    constructor
    · intro h; apply hWmono.injOn hxI h0I; exact h.trans hW0.symm
    · rintro rfl; exact hW0
  have hmarks : x ∈ w.marks ↔ W x ∈ w.marks := by
    rw [show w.marks = {0} from N6_3Nest.adj_marks _ _,mem_singleton_iff,mem_singleton_iff,hWzero]
  have hsign : W x < 0 ↔ x < 0 := by
    have h := hWmono.lt_iff_lt hxI h0I
    change W x < W 0 ↔ x < 0 at h
    rw [show W 0 = 0 from hW0] at h
    exact h
  have hwh : w.heights k x = w.heights k (W x) := by
    rw [show w.heights k x = _ from N6_3Nest.adj_heights _ _ _ _,
      show w.heights k (W x) = _ from N6_3Nest.adj_heights _ _ _ _]
    exact if_congr hsign.symm rfl rfl
  change (x ∈ u.marks ↔ W x ∈ v.marks) ∧
    (∃ l, Tendsto (fun _ : ℂ => 0) (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 l) ∧
      Tendsto a (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 l)) ∧
    (x ∉ u.marks → u.heights k x = v.heights k (W x))
  refine ⟨huMark.trans (hmarks.trans hvMark.symm),⟨0,tendsto_const_nhds,(halim x hxD).mono_left (nhdsWithin_mono _ hOD)⟩,?_⟩
  intro hnot
  have hnot' : W x ∉ v.marks := fun h => hnot (huMark.2 (hmarks.2 (hvMark.1 h)))
  exact (huHeight hnot).trans (hwh.trans (hvHeight hnot').symm)

end IGBlueprint.Lib.N14_1
