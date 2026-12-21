import IGBlueprint.Lib.N28_2OutgoingIntervalAnchors
import IGBlueprint.Lib.N28_2LocalClock

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The complete original agreesOn is recovered from the actual
matched fresh interval and the conull local matched-out rule at
all common interior cuts. -/
theorem weighted_fresh_prefix {a b : Passage} {k r t u v : ℝ}
    (hrt : r<t) (ha : ContinuousOn a.pos (Icc r t)) (hai : InjOn a.pos (Icc r t))
    (hFresh : b.freshInterval u v) (hEq : a.piece r t=b.piece u v)
    (haArc : ∀ s∈Icc r t,a.localArc s)
    (hOut : ∀ s∈Ioo r t,∀ q∈Ioo u v,a.pos s=b.pos q→a.matchedOut b k s q) :
    a.agreesOn b k r t u v := by
  obtain ⟨F,hFc,hFm,hFs,hF0,hF1,hF,hFstrict⟩ := matching_interval_clock_of_piece hrt ha hFresh hEq
  let R := intervalTime u v ∘ F ∘ intervalCoord r t
  have hRc : Continuous R := (intervalTime_continuous u v).comp (hFc.comp (intervalCoord_continuous r t))
  have hRI (s : ℝ) : R s∈Icc u v := intervalTime_mem hFresh.1.le _
  have hPos (s : ℝ) (hs : s∈Icc r t) : b.pos (R s)=a.pos s := by
    rw [show R s=intervalTime u v (F (intervalCoord r t s)) from rfl,hF,intervalTime_coord hrt hs]
  have hRm : StrictMonoOn R (Icc r t) := by
    intro s hs z hz hsz
    have hsz' : intervalCoord r t s<intervalCoord r t z := by
      apply lt_of_not_ge
      intro h
      have h' := (intervalTime_strictMono hrt).monotone h
      rw [intervalTime_coord hrt hz,intervalTime_coord hrt hs] at h'
      exact hsz.not_ge h'
    apply intervalTime_strictMono hFresh.1
    refine lt_of_le_of_ne (hFm hsz'.le) (fun h=>?_)
    have he : R s=R z := congrArg (intervalTime u v) h
    exact hsz.ne (hai hs hz (by rw [←hPos s hs,←hPos z hz,he]))
  have hRr : R r=u := by simp [R,intervalCoord,hF0,intervalTime,hrt.ne']
  have hRt : R t=v := by
    have he : intervalCoord r t t=1 := by
      apply (intervalTime_strictMono hrt).injective
      rw [intervalTime_coord hrt ⟨hrt.le,le_rfl⟩]
      simp [intervalTime]
    simp [R,he,hF1,intervalTime]
  have hOut' (s : ℝ) (hs : s∈Ioo r t) : a.matchedOut b k s (R s) := by
    have hsI := Ioo_subset_Icc_self hs
    have hRu := hRm ⟨le_rfl,hrt.le⟩ hsI hs.1
    have hRv := hRm hsI ⟨hrt.le,le_rfl⟩ hs.2
    rw [hRr] at hRu
    rw [hRt] at hRv
    exact hOut s hs (R s) ⟨hRu,hRv⟩ (hPos s hsI).symm
  exact agreement_of_local_anchors hrt hRc.continuousOn hRm (fun s _=>hRI s)
    (freshInterval_injective hFresh) hPos hEq haArc (fun q hq=>(hFresh.2.2 q hq).1)
    (local_anchors_of_matched_out hrt hRc.continuousOn hRm hPos hOut')

end IGBlueprint.Lib.N28_2
