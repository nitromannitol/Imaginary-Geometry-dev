import IGBlueprint.S29BanksData
import IGBlueprint.Lib.N29_6FinBack

/-! The two banks of a tip, from the force to the tip. Each point of a bank
is labelled with the last time at which the trace visits it. This time
increases strictly along each bank. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_6Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin

variable {e : PlaneRay}

theorem trace_mono (e : PlaneRay) {a b : ℝ} (h : a ≤ b) : e.trace a ⊆ e.trace b :=
  insert_subset_insert (image_mono fun _ hx => le_trans hx h)

theorem mem_trace (e : PlaneRay) {a b : ℝ} (h : a ≤ b) : e.η a ∈ e.trace b := mem_insert_of_mem _ ⟨a,h,rfl⟩

theorem inv_mem_trace (hg : e.generated) (t θ : ℝ) : ∃ z ∈ e.trace t, e.inv t (cpt θ) = pt z := by
  have hU : IsComp (pt '' e.trace t)ᶜ (e.domain t) := ⟨pole,fun ⟨_,_,h0⟩ => OnePoint.coe_ne_infty _ h0,rfl⟩
  obtain ⟨z,hz,he⟩ := ArcNonconstancy.mapsTo_of_isComp (isClosed_pt_trace hg t) hU (N24_5Ray.atTip_of_generated hg t).1.1
    (mem_image_of_mem pt (cis_mem_circle θ))
  exact ⟨z,hz,he.symm⟩

/-- The last visit to a point of the trace. -/
theorem exists_last (hg : e.generated) {t : ℝ} {z : ℂ} (hz : z ∈ e.trace t) (h0 : z ≠ 0) :
    ∃ r ≤ t, e.η r = z ∧ ∀ s, r < s → s ≤ t → e.η s ≠ z := by
  obtain ⟨a,ha,hae⟩ := hz.resolve_left h0
  have hηc := N24_5.continuous_η_of_generated hg
  have hS : IsClosed {r | r ≤ t ∧ e.η r = z} := (isClosed_Iic (a := t)).inter (isClosed_eq hηc continuous_const)
  have hb : BddAbove {r | r ≤ t ∧ e.η r = z} := ⟨t,fun r hr => hr.1⟩
  have hm := hS.csSup_mem ⟨a,ha,hae⟩ hb
  exact ⟨_,hm.1,hm.2,fun s hs hst he => not_lt_of_ge (le_csSup hb ⟨hst,he⟩) hs⟩

section Window
variable (h : GoodPlane e) {c t : ℝ} (hct : c ≤ t) {θ : ℝ} {z : ℂ} (hz : e.inv t (cpt θ) = pt z)
    (hzc : z ∈ e.trace c) (hno : ∀ s, c < s → s ≤ t → e.η s ≠ z)
include h hct hz hzc

theorem win_im : ∀ u ∈ Icc (0 : ℝ) (t-c).toNNReal, (coverStep (drv e c) u.toNNReal (t-c).toNNReal θ).im = 0 := by
  intro u hu
  rw [coe_len hct] at hu
  exact bk_real hct h.gen hz hu (trace_mono e (by linarith [hu.1]) hzc)

include hno in
theorem win_ne : ∀ u ∈ Ioc (0 : ℝ) (t-c).toNNReal, ∀ k : ℤ, gapAt (drv e c) (t-c).toNNReal θ u ≠ 2*π*k := by
  intro u hu k hk
  rw [coe_len hct] at hu
  have h1 := (bk_tip hct h hz ⟨hu.1.le,hu.2⟩ (trace_mono e (by linarith [hu.1]) hzc)).1 ⟨k,hk⟩
  exact hno _ (by linarith [hu.1]) (by linarith [hu.2]) h1

omit h hz hzc in
theorem drv_end : drv e c (t-c).toNNReal = -e.U t := by
  simp only [drv,coe_len hct,add_sub_cancel]

omit h hz hzc in
theorem gapOf_end : gapOf e c (t-c).toNNReal = 2*π-e.X t := by
  simp only [gapOf,coe_len hct,add_sub_cancel]

omit h hct hz hzc in
theorem gapOf_start : gapOf e c 0 = 2*π-e.X c := by simp only [gapOf,NNReal.coe_zero,add_zero]

include hno in
theorem hit_upper (hθ : θ+e.U t ∈ Ioo (2*π-e.X t) (2*π)) :
    gapAt (drv e c) (t-c).toNNReal θ 0 ∈ Ioc (2*π-e.X c) (2*π) := by
  have h1 := side_upper (drv_allGen h.gen c) (drv_forceEq (h.passive c)) (win_im h hct hz hzc) (win_ne h hct hz hzc hno)
    (by rw [drv_end hct,gapOf_end hct,sub_neg_eq_add]; exact hθ)
  rwa [gapOf_start] at h1

include hno in
theorem hit_lower (hθ : θ+e.U t ∈ Ioo 0 (2*π-e.X t)) :
    gapAt (drv e c) (t-c).toNNReal θ 0 ∈ Ico 0 (2*π-e.X c) := by
  have h1 := side_lower (drv_allGen h.gen c) (drv_forceEq (h.passive c)) (win_im h hct hz hzc) (win_ne h hct hz hzc hno)
    (by rw [drv_end hct,gapOf_end hct,sub_neg_eq_add]; exact hθ)
  rwa [gapOf_start] at h1

omit hzc in
theorem hit_iff (hzc : z ∈ e.trace c) : (∃ k : ℤ, gapAt (drv e c) (t-c).toNNReal θ 0 = 2*π*k) ↔ e.η c = z := by
  have h1 := bk_tip hct h hz (u := 0) ⟨le_rfl,sub_nonneg.2 hct⟩ (by rwa [add_zero])
  rwa [add_zero] at h1

end Window

/-- Two accesses whose order was exchanged since the time `c` have the same
point. -/
theorem same_of_cross (h : GoodPlane e) {c t : ℝ} (hct : c ≤ t) {θ θ' : ℝ} (hθ : θ < θ') {z z' : ℂ}
    (hz : e.inv t (cpt θ) = pt z) (hzc : z ∈ e.trace c) (hz' : e.inv t (cpt θ') = pt z') (hzc' : z' ∈ e.trace c)
    (h0 : gapAt (drv e c) (t-c).toNNReal θ' 0 ≤ gapAt (drv e c) (t-c).toNNReal θ 0) : z = z' := by
  obtain ⟨u,hu,he⟩ := meet (drv_allGen h.gen c) hθ (win_im h hct hz hzc) (win_im h hct hz' hzc') h0
  rw [coe_len hct] at hu
  have h1 := inv_bk hct h.gen θ hu
  have h2 := inv_bk hct h.gen θ' hu
  unfold bk at h1 h2
  rw [he,←h2,hz,hz'] at h1
  exact OnePoint.coe_injective h1

theorem no_int_between {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) (k : ℤ) : x ≠ 2*π*k := by
  rintro rfl
  have hpi : (0 : ℝ) < 2*π := by positivity
  have h1 : (0 : ℝ) < k := by
    by_contra! hn
    nlinarith [hx.1]
  have h2 : (k : ℝ) < 1 := by
    by_contra! hn
    nlinarith [hx.2]
  have h3 : (0 : ℤ) < k := by exact_mod_cast h1
  have h4 : k < (1 : ℤ) := by exact_mod_cast h2
  omega

theorem X_mem (hg : e.generated) (t : ℝ) : e.X t ∈ Icc 0 (2*π) := ((hg t).2.2.2 t le_rfl).1

/-- Later points of the upper bank were drawn later. -/
theorem order_upper (h : GoodPlane e) {c t : ℝ} (hct : c ≤ t) {θ θ' : ℝ} (hθ : θ < θ') {z' : ℂ}
    (h1 : θ+e.U t ∈ Ioo (2*π-e.X t) (2*π)) (h2 : θ'+e.U t ∈ Ioo (2*π-e.X t) (2*π))
    (hz : e.inv t (cpt θ) = pt (e.η c)) (hno : ∀ s, c < s → s ≤ t → e.η s ≠ e.η c)
    (hz' : e.inv t (cpt θ') = pt z') (hzt : z' ∈ e.trace t) : ∃ s ∈ Icc c t, e.η s = z' := by
  by_contra! hn
  have hzc' : z' ∈ e.trace c := by
    rcases hzt with h3 | ⟨r,hr,h3⟩
    · exact Or.inl h3
    · refine Or.inr ⟨r,?_,h3⟩
      by_contra hrc
      exact hn r ⟨(not_le.1 hrc).le,hr⟩ h3
  have hXc := X_mem h.gen c
  have g1 := hit_upper h hct hz (mem_trace e le_rfl) hno h1
  have g2 := hit_upper h hct hz' hzc' (fun s hs hst => hn s ⟨hs.le,hst⟩) h2
  obtain ⟨k,hk⟩ := (hit_iff h hct hz (mem_trace e le_rfl)).2 rfl
  have g3 : gapAt (drv e c) (t-c).toNNReal θ 0 = 2*π := by
    refine g1.2.eq_of_not_lt fun hlt => no_int_between ⟨by linarith [g1.1,hXc.2],hlt⟩ k hk
  exact hn c ⟨le_rfl,hct⟩ (same_of_cross h hct hθ hz (mem_trace e le_rfl) hz' hzc' (by rw [g3]; exact g2.2))

/-- Later points of the lower bank were drawn later. -/
theorem order_lower (h : GoodPlane e) {c t : ℝ} (hct : c ≤ t) {θ θ' : ℝ} (hθ : θ' < θ) {z' : ℂ}
    (h1 : θ+e.U t ∈ Ioo 0 (2*π-e.X t)) (h2 : θ'+e.U t ∈ Ioo 0 (2*π-e.X t))
    (hz : e.inv t (cpt θ) = pt (e.η c)) (hno : ∀ s, c < s → s ≤ t → e.η s ≠ e.η c)
    (hz' : e.inv t (cpt θ') = pt z') (hzt : z' ∈ e.trace t) : ∃ s ∈ Icc c t, e.η s = z' := by
  by_contra! hn
  have hzc' : z' ∈ e.trace c := by
    rcases hzt with h3 | ⟨r,hr,h3⟩
    · exact Or.inl h3
    · refine Or.inr ⟨r,?_,h3⟩
      by_contra hrc
      exact hn r ⟨(not_le.1 hrc).le,hr⟩ h3
  have hXc := X_mem h.gen c
  have g1 := hit_lower h hct hz (mem_trace e le_rfl) hno h1
  have g2 := hit_lower h hct hz' hzc' (fun s hs hst => hn s ⟨hs.le,hst⟩) h2
  obtain ⟨k,hk⟩ := (hit_iff h hct hz (mem_trace e le_rfl)).2 rfl
  have g3 : gapAt (drv e c) (t-c).toNNReal θ 0 = 0 := by
    refine (g1.1.eq_of_not_lt fun hlt => no_int_between ⟨hlt,by linarith [g1.2,hXc.1]⟩ k hk).symm
  exact hn c ⟨le_rfl,hct⟩ (same_of_cross h hct hθ hz' hzc' hz (mem_trace e le_rfl) (by rw [g3]; exact g2.1)).symm

/-! ### The two banks -/

/-- Position on the bank `s`, from the force at `0` to the tip at `1`. -/
def off (e : PlaneRay) (t : ℝ) (s : Side) (x : ℝ) : ℝ := 2*π-e.X t+x*(e.X t-s.select 0 (2*π))

/-- The boundary point at this position. -/
def face (e : PlaneRay) (t : ℝ) (s : Side) (x : ℝ) : Sph := e.inv t (cpt (off e t s x-e.U t))

theorem cis_add (a b : ℝ) : cis (a+b) = cis a*cis b := by
  unfold cis
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem outerArc_eq (e : PlaneRay) (t : ℝ) (s : Side) : e.outerArc t s = Curve.ofFun (face e t s) := by
  unfold PlaneRay.outerArc face
  congr 1
  funext x
  congr 1
  unfold cpt
  congr 1
  have h1 : e.v t+x*(e.X t-s.select 0 fullTurn) = e.w t+(-e.X t+x*(e.X t-s.select 0 (2*π))) := by
    unfold PlaneRay.v fullTurn; ring
  have h2 : off e t s x-e.U t = -e.U t+(-e.X t+x*(e.X t-s.select 0 (2*π)))+2*π*(1 : ℤ) := by
    unfold off; push_cast; ring
  rw [h1,h2,cis_add_turn,cis_add (e.w t),cis_add (-e.U t),cis_w]

theorem face_zero (e : PlaneRay) (t : ℝ) (s : Side) : face e t s 0 = e.inv t (cpt (e.v t)) := by
  unfold face
  congr 1
  unfold cpt
  congr 1
  rw [show off e t s 0-e.U t = -e.U t+(-e.X t)+2*π*(1 : ℤ) by unfold off; push_cast; ring,cis_add_turn,cis_add,←cis_w,
    ←cis_add]
  rfl

theorem face_one (hg : e.generated) (t : ℝ) (s : Side) : face e t s 1 = pt (e.η t) := by
  rw [←(N24_5Ray.atTip_of_generated hg t).2]
  unfold face
  congr 1
  unfold cpt
  congr 1
  rw [cis_w]
  cases s
  · rw [show off e t .left 1-e.U t = -e.U t+2*π*(1 : ℤ) by simp [off,Side.select]; ring,cis_add_turn]
  · rw [show off e t .right 1-e.U t = -e.U t by simp [off,Side.select]]

theorem continuous_face (hg : e.generated) (t : ℝ) (s : Side) : Continuous (face e t s) := by
  have hf := (N24_5Ray.atTip_of_generated hg t).1.1
  have hc : Continuous fun x : ℝ => cpt (off e t s x-e.U t) := by
    refine ArcNonconstancy.continuous_cpt.comp ?_
    unfold off
    fun_prop
  exact hf.2.comp_continuous hc fun x => ArcNonconstancy.unitCircle_subset (mem_image_of_mem pt (cis_mem_circle _))

/-- The bank has positive length. -/
def Long (e : PlaneRay) (t : ℝ) (s : Side) : Prop := s.select (0 < e.X t) (e.X t < 2*π)

theorem order_face (h : GoodPlane e) {c t : ℝ} (hct : c ≤ t) {s : Side} (hs : Long e t s) {x x' : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1) (hxx : x < x') {z' : ℂ}
    (hz : face e t s x = pt (e.η c)) (hno : ∀ r, c < r → r ≤ t → e.η r ≠ e.η c)
    (hz' : face e t s x' = pt z') : ∃ r ∈ Icc c t, e.η r = z' := by
  have hzt : z' ∈ e.trace t := by
    obtain ⟨w,hw,he⟩ := inv_mem_trace h.gen t (off e t s x'-e.U t)
    rwa [OnePoint.coe_injective (hz'.symm.trans he)]
  have hX := X_mem h.gen t
  cases s
  · have hs' : 0 < e.X t := hs
    have hm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : off e t .left x-e.U t+e.U t ∈ Ioo (2*π-e.X t) (2*π) := by
      simp only [off,Side.select,ite_true]
      constructor <;> nlinarith [hx.1,hx.2]
    refine order_upper h hct ?_ (hm x hx) (hm x' hx') hz hno hz' hzt
    simp only [off,Side.select,ite_true]
    nlinarith
  · have hs' : e.X t < 2*π := hs
    have hm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : off e t .right x-e.U t+e.U t ∈ Ioo 0 (2*π-e.X t) := by
      simp only [off,Side.select,reduceCtorEq,ite_false]
      constructor <;> nlinarith [hx.1,hx.2]
    refine order_lower h hct ?_ (hm x hx) (hm x' hx') hz hno hz' hzt
    simp only [off,Side.select,reduceCtorEq,ite_false]
    nlinarith

theorem face_not_const (hg : e.generated) {t : ℝ} {s : Side} (hs : Long e t s) {a b : ℝ} (hab : a < b) (q : Sph) :
    ¬ ∀ x ∈ Ioo a b, face e t s x = q := by
  intro hc
  have hf := (N24_5Ray.atTip_of_generated hg t).1.1
  have hoff (x : ℝ) : off e t s x = off e t s 0+x*(e.X t-s.select 0 (2*π)) := by unfold off; ring
  have hne : e.X t-s.select 0 (2*π) ≠ 0 := by
    cases s
    · have hs' : 0 < e.X t := hs
      simp only [Side.select,ite_true]; linarith
    · have hs' : e.X t < 2*π := hs
      simp only [Side.select,reduceCtorEq,ite_false]; linarith
  set m := e.X t-s.select 0 (2*π) with hm
  have key (θ : ℝ) (hθ : (θ+e.U t-off e t s 0)/m ∈ Ioo a b) : e.inv t (cpt θ) = q := by
    have h1 := hc _ hθ
    unfold face at h1
    rwa [hoff,div_mul_cancel₀ _ hne,show off e t s 0+(θ+e.U t-off e t s 0)-e.U t = θ by ring] at h1
  rcases lt_or_gt_of_ne hne with hm0 | hm0
  · refine ArcNonconstancy.not_const_on_arc hf (a := b*m+off e t s 0-e.U t) (b := a*m+off e t s 0-e.U t)
      (by nlinarith) q fun θ hθ => key θ ⟨?_,?_⟩
    · rw [lt_div_iff_of_neg hm0]; linarith [hθ.2]
    · rw [div_lt_iff_of_neg hm0]; linarith [hθ.1]
  · refine ArcNonconstancy.not_const_on_arc hf (a := a*m+off e t s 0-e.U t) (b := b*m+off e t s 0-e.U t)
      (by nlinarith) q fun θ hθ => key θ ⟨?_,?_⟩
    · rw [lt_div_iff₀ hm0]; linarith [hθ.1]
    · rw [div_lt_iff₀ hm0]; linarith [hθ.2]

/-- A path along the trace labelled by increasing last visits. -/
structure Bank (e : PlaneRay) (t : ℝ) (φ : ℝ → Sph) (T : ℝ → ℝ) : Prop where
  mono : StrictMonoOn T (Ioo 0 1)
  le : ∀ x ∈ Ioo (0 : ℝ) 1, T x ≤ t
  val : ∀ x ∈ Ioo (0 : ℝ) 1, φ x = pt (e.η (T x))
  last : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ r, T x < r → r ≤ t → e.η r ≠ e.η (T x)

/-- **Times increase from the force to the tip** along both banks. -/
theorem exists_bank (h : GoodPlane e) {t : ℝ} {s : Side} (hs : Long e t s) : ∃ T, Bank e t (face e t s) T := by
  have hval (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ r ≤ t, face e t s x = pt (e.η r) ∧ ∀ s, r < s → s ≤ t → e.η s ≠ e.η r := by
    obtain ⟨z,hz,he⟩ := inv_mem_trace h.gen t (off e t s x-e.U t)
    by_cases h0 : z = 0
    · exfalso
      refine face_not_const h.gen hs hx.1 (pt 0) fun y hy => ?_
      have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1,hy.2.trans hx.2⟩
      obtain ⟨w,hw,hwe⟩ := inv_mem_trace h.gen t (off e t s y-e.U t)
      by_cases hw0 : w = 0
      · rw [←hw0]; exact hwe
      · obtain ⟨r,hr,hrw,hrl⟩ := exists_last h.gen hw hw0
        obtain ⟨q,-,hq⟩ := order_face h hr hs hy1 hx hy.2 (hrw ▸ hwe) (hrw ▸ hrl) (h0 ▸ he)
        exact (h.ne q hq).elim
    · obtain ⟨r,hr,hrz,hrl⟩ := exists_last h.gen hz h0
      exact ⟨r,hr,hrz ▸ he,hrz ▸ hrl⟩
  choose! T hTt hTv hTl using hval
  have hle (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) : T x ≤ T y := by
    obtain ⟨r,hr,hre⟩ := order_face h (hTt x hx) hs hx hy hxy (hTv x hx) (hTl x hx) (hTv y hy)
    by_contra! hlt
    exact hTl y hy r (hlt.trans_le hr.1) hr.2 hre
  refine ⟨T,fun x hx y hy hxy => lt_of_le_of_ne (hle x hx y hy hxy) fun he => ?_,hTt,hTv,hTl⟩
  refine face_not_const h.gen hs hxy (pt (e.η (T x))) fun w hw => ?_
  have hw1 : w ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hw.1,hw.2.trans hy.2⟩
  have h1 : T w = T x := le_antisymm (he ▸ hle w hw1 y hy hw.2) (hle x hx w hw1 hw.1)
  rw [hTv w hw1,h1]

end IGBlueprint.Lib.N29_6Fin
