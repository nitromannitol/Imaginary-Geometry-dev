import IGBlueprint.Lib.N28_2LocalArcOpen

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

namespace LocalClockMatch

/-- A neighborhood without any common outgoing piece transfers to
the original local visits, using recentered actual clock matches. -/
theorem noCommonNear {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hA : ContinuousOn A.pos A.I) (hB : ContinuousOn B.pos B.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hiA : OrdConnected A.I) (hiB : OrdConnected B.I)
    (hsa : a.localArc s) (htb : b.localArc t) (h : A.noCommonNear B u v) :
    a.noCommonNear b s t := by
  obtain ⟨J,hJ,K,hK,hno⟩ := h
  have hM : Tendsto M.R (𝓝 s) (𝓝 u) := by
    rw [← M.center]; exact (M.cont s (mem_of_mem_nhds M.nhds)).continuousAt M.nhds
  have hN : Tendsto N.R (𝓝 t) (𝓝 v) := by
    rw [← N.center]; exact (N.cont t (mem_of_mem_nhds N.nhds)).continuousAt N.nhds
  let J' := interior M.J ∩ {x | a.localArc x} ∩ M.R ⁻¹' J
  let K' := interior N.J ∩ {x | b.localArc x} ∩ N.R ⁻¹' K
  have hJ' : J' ∈ 𝓝 s := inter_mem (inter_mem (interior_mem_nhds.2 M.nhds)
    ((localArc_open a).mem_nhds hsa)) (hM hJ)
  have hK' : K' ∈ 𝓝 t := inter_mem (inter_mem (interior_mem_nhds.2 N.nhds)
    ((localArc_open b).mem_nhds htb)) (hN hK)
  refine ⟨J',hJ',K',hK',?_⟩
  intro x hx y hy hxy
  have M' := M.recenter (mem_interior_iff_mem_nhds.1 hx.1.1)
  have N' := N.recenter (mem_interior_iff_mem_nhds.1 hy.1.1)
  exact hno (M.R x) hx.2 (N.R y) hy.2
    (M'.sameOut N' ha hb hA hB hia hib hiA hiB hx.1.2 hy.1.2 hxy)

/-- A reversed common segment would remain a reversed common segment
of the actual helpers, so its exclusion transfers to both original
traversals. -/
theorem no_reverse_piece {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hA : ContinuousOn A.pos A.I) (hB : ContinuousOn B.pos B.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hiA : OrdConnected A.I) (hiB : OrdConnected B.I)
    (hsa : a.localArc s) (htb : b.localArc t)
    (h : ¬ ∃ x ∈ A.I, ∃ y ∈ B.I, u < x ∧ y < v ∧ A.piece u x = B.piece v y) :
    ¬ ∃ x ∈ a.I, ∃ y ∈ b.I, s < x ∧ y < t ∧ a.piece s x = b.piece t y := by
  rintro ⟨x,hx,y,hy,hsx,hyt,he⟩
  have hrev : a.sameOut (reverseTime b) s (-t) := by
    refine ⟨x,hx,-y,by simpa [reverseTime] using hy,hsx,neg_lt_neg hyt,?_⟩
    rwa [reverseTime_piece,neg_neg,neg_neg]
  obtain ⟨X,hX,Y,hY,huX,hvY,heq⟩ := M.sameOut N.reverse ha (reverseTime_continuous hb)
    hA (reverseTime_continuous hB) hia (reverseTime_ordConnected hib)
    hiA (reverseTime_ordConnected hiB) hsa (reverseTime_localArc htb) hrev
  apply h
  change -Y ∈ B.I at hY
  rw [reverseTime_piece,neg_neg] at heq
  exact ⟨X,hX,-Y,hY,huX,by linarith,heq⟩

end LocalClockMatch

end IGBlueprint.Lib.N28_2
