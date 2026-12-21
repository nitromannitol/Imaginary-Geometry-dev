import IGBlueprint.Lib.N27_5PieceClock

/-! Matched directed marks restrict and compose through actual
continuous increasing clocks. The frozen local-pair condition is
preserved, including at endpoints, so a matched helper can be
removed from a comparison without discarding its real lift. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5AgreesOn
open N27_5PieceClock

/-- Restrict a matching to a smaller compact source interval and its
actual corresponding target interval. -/
theorem agreesOn_restrict {a b : Passage} {k s u t v : ℝ}
    (hsu : s<u) (htv : t<v)
    (ha : ContinuousOn a.pos (Icc s u)) (hb : ContinuousOn b.pos (Icc t v))
    (h : a.agreesOn b k s u t v)
    {R : ℝ→ℝ} (hRc : ContinuousOn R (Icc s u)) (hRm : StrictMonoOn R (Icc s u))
    (hMap : MapsTo R (Icc s u) (Icc t v))
    (hEq : ∀ r∈Icc s u,a.pos r=b.pos (R r))
    {x y : ℝ} (hxy : x<y) (hSub : Icc x y⊆Icc s u) :
    a.agreesOn b k x y (R x) (R y) := by
  have hx : x∈Icc s u := hSub ⟨le_rfl,hxy.le⟩
  have hy : y∈Icc s u := hSub ⟨hxy.le,le_rfl⟩
  have hSub' : Icc (R x) (R y)⊆Icc t v :=
    Icc_subset_Icc (hMap hx).1 (hMap hy).2
  refine ⟨piece_eq_of_clock hsu ha hb hRc hRm hMap hEq hxy hSub,?_⟩
  intro p hp q hq hpq
  filter_upwards [h.2 p (hSub hp) q (hSub' hq) hpq] with z hz
  intro h1 h2 h3 h4 h5 h6 h7 h8
  exact hz (hSub h1) (hSub' h2) (hSub h3) (hSub' h4) h5 h6 h7 h8

/-- The literal local real pair condition is symmetric in the
two directed descriptions. -/
theorem agreesOn_symm {a b : Passage} {k s u t v : ℝ}
    (h : a.agreesOn b k s u t v) : b.agreesOn a k t v s u := by
  refine ⟨h.1.symm,?_⟩
  intro y hy x hx hyx
  let F (p : (ℝ×ℝ)×(ℝ×ℝ)) := ((p.1.2,p.1.1),(p.2.2,p.2.1))
  have hFc : Continuous F := (continuous_fst.snd.prodMk continuous_fst.fst).prodMk
    (continuous_snd.snd.prodMk continuous_snd.fst)
  have hFt : Tendsto F (𝓝 ((y,x),(y,x))) (𝓝 ((x,y),(x,y))) := hFc.continuousAt
  filter_upwards [hFt.eventually (h.2 x hx y hy hyx.symm)] with p hp
  intro h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact (hp h₂ h₁ h₄ h₃ h₆ h₅ h₇.symm h₈.symm).symm

/-- Matching marks of three successive pieces compose, using the
genuine continuous time correspondence of the middle one. -/
theorem agreesOn_trans {a b c : Passage} {k s u t v r w : ℝ}
    (hsu : s<u) (htv : t<v)
    (ha : ContinuousOn a.pos (Icc s u)) (hb : ContinuousOn b.pos (Icc t v))
    (hai : InjOn a.pos (Icc s u)) (hbi : InjOn b.pos (Icc t v))
    (hab : a.agreesOn b k s u t v) (hbc : b.agreesOn c k t v r w) :
    a.agreesOn c k s u r w := by
  obtain ⟨R,hRc,hRm,hMap,hRt,hRw,hEq⟩ := exists_piece_clock hsu htv ha hb hai hbi hab.1
  let R' (x : ℝ) := R (min u (max s x))
  have hReq (x : ℝ) (hx : x∈Icc s u) : R' x=R x := by
    simp [R',max_eq_right hx.1,min_eq_right hx.2]
  have hR'c : Continuous R' := by
    apply continuousOn_univ.1
    exact hRc.comp (continuous_const.min (continuous_const.max continuous_id)).continuousOn
      (fun x _=>⟨le_min hsu.le (le_max_left _ _),min_le_left _ _⟩)
  refine ⟨hab.1.trans hbc.1,?_⟩
  intro x hx z hz hxz
  let y := R x
  have hy : y∈Icc t v := hMap hx
  have hxy : a.pos x=b.pos y := hEq x hx
  have hyz : b.pos y=c.pos z := hxy.symm.trans hxz
  let F (p : (ℝ×ℝ)×(ℝ×ℝ)) := ((p.1.1,R' p.1.1),(p.2.1,R' p.2.1))
  let G (p : (ℝ×ℝ)×(ℝ×ℝ)) := ((R' p.1.1,p.1.2),(R' p.2.1,p.2.2))
  have hFc : Continuous F := by
    exact (continuous_fst.fst.prodMk (hR'c.comp continuous_fst.fst)).prodMk
      (continuous_snd.fst.prodMk (hR'c.comp continuous_snd.fst))
  have hGc : Continuous G := by
    exact ((hR'c.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk
      ((hR'c.comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hFt : Tendsto F (𝓝 ((x,z),(x,z))) (𝓝 ((x,y),(x,y))) := by
    have h : Tendsto F (𝓝 ((x,z),(x,z))) (𝓝 (F ((x,z),(x,z)))) := hFc.continuousAt
    simpa [F,y,hReq x hx] using h
  have hGt : Tendsto G (𝓝 ((x,z),(x,z))) (𝓝 ((y,z),(y,z))) := by
    have h : Tendsto G (𝓝 ((x,z),(x,z))) (𝓝 (G ((x,z),(x,z)))) := hGc.continuousAt
    simpa [G,y,hReq x hx] using h
  filter_upwards [hFt.eventually (hab.2 x hx y hy hxy),
    hGt.eventually (hbc.2 y hy z hz hyz)] with p h1 h2
  intro hp₁ hp₂ hq₁ hq₂ hpq₁ hpq₂ he₁ he₂
  have hm₁ : R' p.1.1∈Icc t v := by rw [hReq _ hp₁];exact hMap hp₁
  have hm₂ : R' p.2.1∈Icc t v := by rw [hReq _ hq₁];exact hMap hq₁
  have hmp : R' p.1.1<R' p.2.1 := by
    rw [hReq _ hp₁,hReq _ hq₁]
    exact hRm hp₁ hq₁ hpq₁
  have he₁' : a.pos p.1.1=b.pos (R' p.1.1) := by rw [hReq _ hp₁];exact hEq _ hp₁
  have he₂' : a.pos p.2.1=b.pos (R' p.2.1) := by rw [hReq _ hq₁];exact hEq _ hq₁
  exact (h1 hp₁ hm₁ hq₁ hm₂ hpq₁ hmp he₁' he₂').trans
    (h2 hm₁ hp₂ hm₂ hq₂ hmp hpq₂ (he₁'.symm.trans he₁) (he₂'.symm.trans he₂))

end IGBlueprint.Lib.N27_5AgreesOn

#print axioms IGBlueprint.Lib.N27_5AgreesOn.agreesOn_restrict
#print axioms IGBlueprint.Lib.N27_5AgreesOn.agreesOn_trans

#print axioms IGBlueprint.Lib.N27_5AgreesOn.agreesOn_symm
