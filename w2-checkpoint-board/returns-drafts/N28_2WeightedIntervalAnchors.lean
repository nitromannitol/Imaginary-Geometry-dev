import IGBlueprint.Lib.N28_2AgreementLocal
import IGBlueprint.Lib.N28_2FreshPrefixThroughCut

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A matched interval with an actual weighted pair arbitrarily
near each visit has the full frozen local weighted agreement.
The anchor fixes the integer throughout a small two-sided
secant neighborhood, including pairs crossing a cut. -/
theorem agreement_of_local_anchors {a b : Passage} {k r t u v : ℝ} {R : ℝ→ℝ}
    (hrt : r<t) (hR : ContinuousOn R (Icc r t)) (hRm : StrictMonoOn R (Icc r t))
    (hRI : MapsTo R (Icc r t) (Icc u v)) (hbi : InjOn b.pos (Icc u v))
    (hPos : ∀ x∈Icc r t,b.pos (R x)=a.pos x)
    (hEq : a.piece r t=b.piece u v)
    (hArcA : ∀ x∈Icc r t,a.localArc x) (hArcB : ∀ y∈Icc u v,b.localArc y)
    (hAnchor : ∀ x∈Icc r t,∀ δ>0,∃ z∈Icc r t,∃ w∈Icc r t,z∈ball x δ ∧ w∈ball x δ ∧ z<w ∧
      a.offset+chi k*a.arg z w=b.offset+chi k*b.arg (R z) (R w)) :
    a.agreesOn b k r t u v := by
  apply agreesOn_of_local_banks hRI hbi hPos hEq
  intro x hx
  obtain ⟨d,hd,_,_,_,haLift⟩ := hArcA x hx
  obtain ⟨e,he,_,_,_,hbLift⟩ := hArcB (R x) (hRI hx)
  have hNear : ∀ᶠ z in 𝓝[Icc r t] x,R z∈ball (R x) e :=
    (hR x hx).tendsto.eventually (ball_mem_nhds _ he)
  obtain ⟨N,hN,hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hNear
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.1 hN
  let δ := min d ε/2
  have hδ : 0<δ := half_pos (lt_min hd hε)
  let l := max r (x-δ)
  let q := min t (x+δ)
  have hJ : Icc l q⊆Icc r t := fun z hz=>⟨(le_max_left _ _).trans hz.1,hz.2.trans (min_le_left _ _)⟩
  have hJA : Icc l q⊆Icc (x-d) (x+d) := by
    intro z hz
    have h₁ := (le_max_right r (x-δ)).trans hz.1
    have h₂ := hz.2.trans (min_le_right t (x+δ))
    refine ⟨?_,?_⟩ <;> dsimp [δ] at * <;> linarith [min_le_left d ε]
  have hJB : MapsTo R (Icc l q) (Icc (R x-e) (R x+e)) := by
    intro z hz
    have h₁ := (le_max_right r (x-δ)).trans hz.1
    have h₂ := hz.2.trans (min_le_right t (x+δ))
    have hzB : z∈ball x ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [δ] at h₁ h₂
      constructor <;> linarith [min_le_right d ε]
    have h := hNsub ⟨hεsub hzB,hJ hz⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h
    constructor <;> linarith [h.1,h.2]
  have hLocal : ∀ z∈Icc r t,z∈ball x δ→z∈Icc l q := by
    intro z hz hzB
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hzB
    exact ⟨max_le hz.1 (by linarith [hzB.1]),le_min hz.2 (by linarith [hzB.2])⟩
  obtain ⟨z,hz,w,hw,hzB,hwB,hzw,hbank⟩ := hAnchor x hx δ hδ
  have hSecA : liftedSecants (Icc l q) a.pos a.arg :=
    ⟨haLift.1.mono (fun p hp=>⟨hJA hp.1,hJA hp.2.1,hp.2.2⟩),
      fun p hp=>haLift.2 p ⟨hJA hp.1,hJA hp.2.1,hp.2.2⟩⟩
  have hAll := weighted_secants_persist (hR.mono hJ) (hRm.mono hJ) hJB
    (fun t ht=>hPos t (hJ ht)) hSecA hbLift (hLocal z hz hzB) (hLocal w hw hwB) hzw hbank
  exact ⟨δ,hδ,fun s hs t ht hsB htB hst=>hAll s (hLocal s hs hsB) t (hLocal t ht htB) hst⟩

end IGBlueprint.Lib.N28_2
