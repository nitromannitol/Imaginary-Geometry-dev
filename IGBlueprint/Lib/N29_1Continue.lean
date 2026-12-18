import IGBlueprint.Lib.N29_1LocalMatch

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The incoming-arc continuation assertion at all common lifted points extends
an initial shared directed projected piece through the entire forward lifted ray.
The time correspondence remains strictly increasing. -/
theorem forward_common_lift_of_sameOut {a b : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ) (hIb : b.I = univ)
    {s t : ℝ} (hst : a.pos s = b.pos t)
    (hinit : (a.project 0).sameOut (b.project 0) s t)
    (hcontinue : ∀ u v, a.pos u = b.pos v → (a.project 0).sameIn (b.project 0) u v →
      (a.project 0).sameOut (b.project 0) u v) :
    let R := Function.invFun b.pos ∘ a.pos
    ContinuousOn R (Ici s) ∧ StrictMonoOn R (Ici s) ∧ R s = t ∧
      ∀ r ∈ Ici s, b.pos (R r) = a.pos r := by
  intro R
  obtain ⟨v₀, hv₀, hinit⟩ := initial_arc_of_sameOut ha hb hst hinit
  let S := a.pos ⁻¹' range b.pos
  have hclosed : IsClosed S := by
    have hc : IsClosed (range b.pos) := by
      obtain ⟨hU, hD, -, hcov, -⟩ := hb.sides
      rw [← isOpen_compl_iff, ← hcov]
      exact hU.union hD
    exact hc.preimage ha.cont
  have hs : s ∈ S := ⟨t, hst.symm⟩
  have hR (r : ℝ) (hr : r ∈ S) : b.pos (R r) = a.pos r := Function.invFun_eq hr
  have hRs : R s = t := hb.inj ((hR s hs).trans hst)
  have hRmono (u : ℝ) (hsu : s < u) (hsub : Icc s u ⊆ S) : StrictMonoOn R (Icc s u) := by
    have hc : ContinuousOn R (Icc s u) := (continuousOn_time hb).comp ha.cont.continuousOn hsub
    have hi : InjOn R (Icc s u) := by
      intro r hr q hq he
      apply ha.inj
      rw [← hR r (hsub hr), ← hR q (hsub hq), he]
    rcases hc.strictMonoOn_of_injOn_Icc' hsu.le hi with h | h
    · exact h
    · let r := min u v₀
      have hsr : s < r := lt_min hsu hv₀
      have hru : r ≤ u := min_le_left _ _
      have hrv : r ≤ v₀ := min_le_right _ _
      obtain ⟨v, hvt, he⟩ := hinit ⟨r, ⟨hsr.le, hrv⟩, rfl⟩
      have hRv : R r = v := hb.inj ((hR r (hsub ⟨hsr.le, hru⟩)).trans he.symm)
      have ht' : R r < R s := h ⟨le_rfl, hsu.le⟩ ⟨hsr.le, hru⟩ hsr
      rw [hRv, hRs] at ht'
      exact (not_lt_of_ge hvt ht').elim
  have hlocal (r v : ℝ) (hrv : r < v) (hsub : a.pos '' Icc r v ⊆ b.pos '' Ici (R r)) :
      S ∈ 𝓝[>] r := by
    filter_upwards [Ioo_mem_nhdsGT hrv] with u hu
    obtain ⟨q, -, hq⟩ := hsub ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
    exact ⟨q, hq⟩
  have hS : Ici s ⊆ S := by
    intro u hu
    refine (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (a := s) (b := u) hs (fun r hr hsub => ?_) ⟨hu, le_rfl⟩
    rcases hr.1.lt_or_eq with hsr | hsr
    · have hrS : r ∈ S := hsub ⟨hsr.le, le_rfl⟩
      have hmono := hRmono r hsr hsub
      have hrt : t < R r := by
        rw [← hRs]
        exact hmono ⟨le_rfl, hsr.le⟩ ⟨hsr.le, le_rfl⟩ hsr
      have hsub' : a.pos '' Icc s r ⊆ range b.pos := image_subset_iff.2 hsub
      have hpiece := piece_eq_of_closed_arc (z := 0) ha hb hsr hsub'
      change (a.project 0).piece s r = (b.project 0).piece (R s) (R r) at hpiece
      rw [hRs] at hpiece
      have hIn : (a.project 0).sameIn (b.project 0) r (R r) :=
        ⟨s, by simp [Passage.project, hIa], t, by simp [Passage.project, hIb],
          hsr, hrt, hpiece⟩
      have hOut := hcontinue r (R r) (hR r hrS).symm hIn
      obtain ⟨v, hrv, he⟩ := initial_arc_of_sameOut ha hb (hR r hrS).symm hOut
      exact hlocal r v hrv he
    · subst r
      exact hlocal s v₀ hv₀ (by simpa only [hRs] using hinit)
  refine ⟨(continuousOn_time hb).comp ha.cont.continuousOn hS, ?_, hRs, fun r hr => hR r (hS hr)⟩
  intro u hu v hv huv
  exact hRmono v (hu.trans_lt huv) (Icc_subset_Ici_self.trans hS)
    ⟨hu, huv.le⟩ ⟨hv, le_rfl⟩ huv

end IGBlueprint.Lib.N29_1
