import IGBlueprint.Lib.N5_2FullSafeTransfer
import IGBlueprint.Lib.N5_2FirstBank
import IGBlueprint.Lib.N6_6Compose

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L

/-- A finite local graph cannot give a first physical contact at the
pocket's closing vertex. Either its first closed-bank contact comes
at a different point, or its entire finite trace is in the safe region. -/
theorem closing_excluded_from_records {Fset : Set {N : Nest // N.valid}}
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    {p : Pocket} {c b l : Curve} (hp : p.ofChord c) {x y : ℝ} (hx : x∈p.side.ray)
    (h0 : p.chart (realPt x)=realPt y) {w v : Word} (hw : w.ready) (hv : v.ready)
    (hb0 : b.start=pt 0) (hb : b.trace⊆closure half) (hbs : b.Simple)
    (hl0 : l.start=pt 0) (hl : l.trace⊆closure half) (hfin : pole∉l.trace)
    (hrec : ∀ N∈Fset,MapsTo (translate (y:ℂ)) (closure (onSphere N.val.outer.inside)) (onSphere p.dom∪p.base) →
      (⟨w,id,fun _=>0⟩ : Launch).segment N.val b =
      (⟨v,embedAt (InverseOn p.chart (closure half)) y x,
        fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+y))⟩ : Launch).segment N.val l) :
    ¬ ∃ s∈unitInterval,translate (y:ℂ) (b.run s)=p.exit ∧
      ∀ r∈Ico 0 s,translate (y:ℂ) (b.run r)∉c.trace := by
  let E := closure p.side.opp.physicalRay
  let T := unitInterval ∩ (translate (x:ℂ) ∘ l.run) ⁻¹' E
  have hEc : IsClosed E := isClosed_closure
  have hTc : IsCompact T := isCompact_Icc.inter_right (hEc.preimage ((N5_2.continuous_translate _).comp (N17_2Window.continuous_run l)))
  have hCdisj : Disjoint (onSphere p.dom∪p.base) c.trace := disjoint_left.2 fun z hz hc=>
    hz.elim (fun h=>(N6_6Region.dom_in hp h).2 hc) (fun h=>disjoint_left.1 hp.2.2.2.2.2.2.1 h hc)
  have hExit : p.exit∈c.trace := by
    rw [Pocket.exit,hp.2.2.2.2.1.1.2.2]
    exact ⟨_,⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩,rfl⟩
  have hsafe (r : ℝ) (hr : r∈unitInterval) (he : r∉T) : translate (x:ℂ) (l.run r)∈half∪p.side.physicalRay := by
    have hcl := translate_closure (by simp : (x:ℂ).im=0) (hl ⟨r,hr,rfl⟩)
    have hn : translate (x:ℂ) (l.run r)∉E := fun h=>he ⟨hr,h⟩
    by_cases hH : translate (x:ℂ) (l.run r)∈half
    · exact Or.inl hH
    · obtain ⟨a,ha⟩ := N4_5B.frontier_real ⟨hcl,hH⟩ (fun h=>hfin ⟨r,hr,translate_eq_pole h⟩)
      have ha0 : a≠0 := fun h=>hn (ha.symm ▸ h ▸ N14_1.zero_mem_closure_ray _)
      rcases N4_5H.ray_cases p.side ha0 with h|h
      · exact Or.inr ⟨a,h,ha.symm⟩
      · exact (hn (ha.symm ▸ subset_closure ⟨a,h,rfl⟩)).elim
  rintro ⟨s,hs,hsExit,hsFirst⟩
  by_cases hT : T.Nonempty
  · obtain ⟨t,ht,hmin⟩ := hTc.exists_isMinOn hT continuous_id.continuousOn
    have ht0 : 0<t := by
      refine lt_of_le_of_ne ht.1.1 ?_
      intro he
      have hh := ht.2
      change translate (x:ℂ) (l.run t)∈E at hh
      rw [←he,show l.run 0=l.start from rfl,hl0] at hh
      have hz : translate (x:ℂ) (pt 0)=realPt x := by change pt (0+(x:ℂ))=pt (x:ℂ); rw [zero_add]
      rw [hz] at hh
      rcases N14_1.closure_physicalRay p.side.opp hh with h|⟨a,ha,he⟩
      · exact OnePoint.coe_ne_infty _ h
      · have h := Complex.ofReal_injective (OnePoint.coe_injective he)
        subst a
        cases hps : p.side <;> simp_all [Side.opp,Side.sign,Side.ray] <;> linarith
    have hpre (r : ℝ) (hr : r∈Ico 0 t) : translate (x:ℂ) (l.run r)∈half∪p.side.physicalRay :=
      hsafe r ⟨hr.1,hr.2.le.trans ht.1.2⟩ (fun h=>hr.2.not_ge (isMinOn_iff.1 hmin _ h))
    obtain ⟨r,hr,he,hrpre⟩ := prefix_transfer_at_limit hF hp hx h0 hw hv hb0 hb hbs hl0 hl hfin hrec ⟨ht0,ht.1.2⟩ hpre
    have hPoint : translate (y:ℂ) (b.run r)=p.chart (translate (x:ℂ) (l.run t)) := by
      rw [he]
      change translate (y:ℂ) (translate (-(y:ℂ)) (p.chart (translate (x:ℂ) (l.run t))))=_
      have hback (z : Sph) : translate (y:ℂ) (translate (-(y:ℂ)) z)=z := by
        induction z using OnePoint.rec with
        | infty => rfl
        | coe z => change pt (z+ -(y:ℂ)+y)=pt z; rw [neg_add_cancel_right]
      exact hback _
    have hcontact : translate (y:ℂ) (b.run r)∈c.trace := by
      rw [hPoint]
      have hh := ht.2
      change translate (x:ℂ) (l.run t)∈closure p.side.opp.physicalRay at hh
      rcases N14_1.closure_physicalRay p.side.opp hh with hh|⟨a,ha,he⟩
      · exact (hfin ⟨t,ht.1,translate_eq_pole hh⟩).elim
      · rw [←he]
        rcases (show 0≤p.side.opp.sign*a from ha).eq_or_lt with hz|hz
        · have hzero : a=0 := by cases hps : p.side <;> simp_all [Side.opp,Side.sign]
          rw [hzero,show realPt 0=pt 0 by simp [realPt],hp.2.2.2.2.1.1.2.1]
          exact ⟨_,⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩,rfl⟩
        · exact N6_6Compose.opp_mem hp (by rw [N6_6.opp_sign,neg_mul] at hz; linarith)
    have hne : translate (y:ℂ) (b.run r)≠p.exit := by
      rw [hPoint,Pocket.exit]
      intro h
      have hh := hp.2.2.2.2.1.2 (translate_closure (by simp) (hl ⟨t,ht.1,rfl⟩)) N4_5.pole_mem_closure_half h
      exact hfin ⟨t,ht.1,translate_eq_pole hh⟩
    rcases lt_trichotomy r s with h|h|h
    · exact hsFirst r ⟨hr.1,h⟩ hcontact
    · subst s; exact hne hsExit
    · exact disjoint_left.1 hCdisj (hrpre s ⟨hs.1,h⟩) (hsExit.symm ▸ hExit)
  · have hh := full_safe_transfer hF hp hx h0 hw hv hb0 hb hl0 hl hfin hrec (fun r hr=>hsafe r hr (fun h=>hT ⟨r,h⟩))
    exact disjoint_left.1 hCdisj (hh ⟨s,hs,rfl⟩) (hsExit.symm ▸ hExit)

end IGBlueprint.Lib.N5_2
