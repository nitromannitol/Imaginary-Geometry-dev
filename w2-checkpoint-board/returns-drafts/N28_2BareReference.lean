import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_6Restart
import IGBlueprint.S27Order

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N6_3Nest

/-- For a half-plane path beginning at zero, the semicircle and
complement-of-open-disk clocks agree exactly. The possible pole
cannot be the first exit, by continuity and compactness. -/
theorem through_semicircle_outerCircle {c : Curve} (hc : c.start=pt 0)
    (htrace : c.trace⊆closure half) {r : ℝ} (hr : 0<r) :
    c.through (semiCap r).edge.trace=c.through (outerCircle r) := by
  classical
  let A := (semiCap r).edge.trace
  let B := outerCircle r
  have hA : IsClosed A := (N37_3.isCompact_trace _).isClosed
  have hB : IsClosed B := (isOpen_pt_image isOpen_ball).isClosed_compl
  have hAB : A⊆B := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_arc_trace hz
    intro h
    obtain ⟨v,hv,he⟩ := h
    have hEq := OnePoint.coe_injective he
    rw [hEq,mem_ball_zero_iff,norm_arcF hr.le] at hv
    exact (lt_irrefl r) hv
  have hle : c.firstTime B≤c.firstTime A := by
    apply (N37_3.firstTime_le_iff hB c _).2
    rcases (N37_3.firstTime_le_iff hA c _).1 le_rfl with h|⟨u,hu,hmem⟩
    · exact Or.inl h
    · exact Or.inr ⟨u,hu,hAB hmem⟩
  have hge : c.firstTime A≤c.firstTime B := by
    by_cases h1 : 1≤c.firstTime B
    · exact (N6_1C.firstTime_le_one c A).trans h1
    let τ := c.firstTime B
    have hτI : τ∈unitInterval := ⟨N6_1C.firstTime_nonneg c B,N6_1C.firstTime_le_one c B⟩
    obtain ⟨u,hu,huB⟩ := (N37_3.firstTime_le_iff hB c τ).1 le_rfl |>.resolve_left h1
    have hτle : τ≤(u:ℝ) := (N37_3.firstTime_le_iff hB c _).2 (Or.inr ⟨u,le_rfl,huB⟩)
    have hU : (u:ℝ)=τ := le_antisymm hu hτle
    have hτB : c.run τ∈B := by rw [←hU,N1_2.run_eq_rep];exact huB
    have hτpos : 0<τ := lt_of_le_of_ne hτI.1 (by
      intro he
      rw [←he] at hτB
      change c.start∈B at hτB
      rw [hc] at hτB
      exact hτB ⟨0,by simpa using hr,rfl⟩)
    let K := pt '' closedBall (0:ℂ) r
    have hK : IsClosed K := (isCompact_closedBall.image OnePoint.continuous_coe).isClosed
    have hBefore : Ico 0 τ⊆c.run ⁻¹' K := by
      intro t ht
      have htI : t∈unitInterval := ⟨ht.1,ht.2.le.trans hτI.2⟩
      have hnot : c.run t∉B := by
        intro h
        have h' : c.firstTime B≤t := (N37_3.firstTime_le_iff hB c _).2
          (Or.inr ⟨⟨t,htI⟩,le_rfl,by rwa [←N1_2.run_eq_rep]⟩)
        exact ht.2.not_ge h'
      have hm : c.run t∈pt '' ball (0:ℂ) r := not_not.mp hnot
      exact image_mono ball_subset_closedBall hm
    have hτK : c.run τ∈K := by
      have hcl := closure_minimal hBefore (hK.preimage (N17_2Window.continuous_run c))
      rw [closure_Ico hτpos.ne] at hcl
      exact hcl ⟨hτpos.le,le_rfl⟩
    obtain ⟨z,hz,he⟩ := hτK
    have hnorm : ‖z‖=r := le_antisymm (mem_closedBall_zero_iff.1 hz) (by
      by_contra! h;exact hτB ⟨z,mem_ball_zero_iff.2 h,he⟩)
    have him : 0≤z.im := N1_1.mem_closure_half (he.symm ▸ htrace ⟨τ,hτI,rfl⟩)
    have hτA : c.run τ∈A := he ▸ pt_mem_arc_trace hnorm him
    exact (N37_3.firstTime_le_iff hA c τ).2 (Or.inr ⟨⟨τ,hτI⟩,le_rfl,by rwa [←N1_2.run_eq_rep]⟩)
  unfold Curve.through
  rw [le_antisymm hge hle]

/-- The reference read with the radius-one opening's literal middle
window. Keeping the multiplication in its type avoids dependent
field casts between the frozen opening and launch expressions. -/
def unitRecordReference (k : ℝ) (w : Word) :=
  (paired k w).map (fun y=>(y.1.through (outerCircle 1),restrictField (hCap (2*1)) y.2))

/-- A separated mark outside the outer buffered cap leaves the
joint inner curve and middle field experiment equivalent to the
bare reference, by the original matched-launch clause of 4.1. -/
theorem bare_reference_equiv {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k)
    {w : Word} (hw : w.ready) (hu : unobstructed (semiNest 1) w)
    (hc : ∀ s,w.cum s 0=0) : Equivalent (unitRecordReference k w) (unitRecordReference k .bare) := by
  let N := semiNest 1
  have hN : N.valid := semiNest_valid one_pos
  have hmatch := N4_6.matches_of_flat hN k hw.1 N4_6.ready_bare.1 hu (N4_6.unobstructed_bare N)
    (fun s=>(hc s).trans (N4_6.cum_bare s).symm)
  have hE := (h41 N (N4_6.idLaunch w) (N4_6.idLaunch .bare) hN
    (N4_6.idLaunch_valid hN hw) (N4_6.idLaunch_valid hN N4_6.ready_bare) hmatch).1
  have hEq (v : Word) (hv : v.ready) : (N4_6.idLaunch v).experiment N k=unitRecordReference k v := by
    unfold Launch.experiment unitRecordReference
    apply Measure.map_congr
    filter_upwards [N4_1.ae_paired_geom hk.1 hv.1] with y hy
    rw [N4_6.segment_id hN hv hy.1 hy.2,N4_6.localField_id hN]
    rw [show N.inner=semiCap 1 from rfl,through_semicircle_outerCircle hy.1 hy.2 one_pos]
    rfl
  rwa [hEq w hw,hEq .bare N4_6.ready_bare] at hE

/-- The rational singleton labels actually used in separated
normalized records have no force in the buffered launch window. -/
theorem bare_reference_one_equiv {k a ρ : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k)
    {s : Side} (hw : (Word.one s a ρ).ready) (ha : 3<|a|) :
    Equivalent (unitRecordReference k (Word.one s a ρ)) (unitRecordReference k .bare) := by
  have hclear : a∉Icc (-3:ℝ) 3 := fun h=>ha.not_ge (abs_le.2 h)
  have ha0 : ¬|a|≤0 := by linarith
  apply bare_reference_equiv hk h41 hw
  · intro t b hb hflat
    have hsite : b=a := by
      cases s <;> cases t <;> simp_all [Word.sites,Word.atSide,Word.one,Side.select]
    subst b
    exact False.elim (hclear (by simpa [semiNest,semiCap,Cap.flat] using hflat))
  · intro t
    cases s <;> cases t <;> simp [Word.cum,Word.atSide,Word.one,Side.select,Fin.sum_univ_succ,ha0]

end IGBlueprint.Lib.N28_2
