import IGBlueprint.Lib.N29_6FinEnds
import IGBlueprint.Lib.N29_6FinCurve

/-! The two banks of a fresh tip follow time intervals of the trace. The
statement file `S29Banks` is used for its definitions only. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_6Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin

variable {e : PlaneRay}

theorem fresh_X (h : GoodPlane e) {t : ℝ} (hf : ∀ u < t, e.η u ≠ e.η t) : e.X t ∈ Ioo 0 (2*π) := by
  have hX := X_mem h.gen t
  refine ⟨lt_of_le_of_ne hX.1 fun h0 => ?_,lt_of_le_of_ne hX.2 fun h0 => ?_⟩
  · obtain ⟨u,hu,he⟩ := repeat_of_collision h (Or.inl h0.symm)
    exact hf u hu he
  · obtain ⟨u,hu,he⟩ := repeat_of_collision h (Or.inr h0)
    exact hf u hu he

theorem long_of_mem {t : ℝ} (hX : e.X t ∈ Ioo 0 (2*π)) (s : Side) : Long e t s := by
  cases s
  · exact hX.1
  · exact hX.2

/-- Each boundary point lies on one of the banks. -/
theorem cover {t : ℝ} (hX : e.X t ∈ Ioo 0 (2*π)) (θ : ℝ) :
    ∃ s, ∃ x ∈ Icc (0 : ℝ) 1, e.inv t (cpt θ) = face e t s x := by
  obtain ⟨α,hα,he⟩ := exists_angle (-e.U t) (cis_mem_circle θ)
  have hface (s : Side) (x : ℝ) (h : off e t s x = α+e.U t) : e.inv t (cpt θ) = face e t s x := by
    unfold face cpt
    rw [h,add_sub_cancel_right,he]
  rcases le_total (2*π-e.X t) (α+e.U t) with h | h
  · refine ⟨.left,(α+e.U t-(2*π-e.X t))/e.X t,⟨div_nonneg (by linarith) hX.1.le,
      (div_le_one hX.1).2 (by linarith [hα.2])⟩,hface _ _ ?_⟩
    simp only [off,Side.select,ite_true,sub_zero]
    rw [div_mul_cancel₀ _ hX.1.ne']; ring
  · have h2 : 0 < 2*π-e.X t := by linarith [hX.2]
    refine ⟨.right,(2*π-e.X t-(α+e.U t))/(2*π-e.X t),⟨div_nonneg (by linarith) h2.le,
      (div_le_one h2).2 (by linarith [hα.1])⟩,hface _ _ ?_⟩
    simp only [off,Side.select,reduceCtorEq,ite_false]
    rw [show (2*π-e.X t-(α+e.U t))/(2*π-e.X t)*(e.X t-2*π) = -((2*π-e.X t-(α+e.U t))/(2*π-e.X t)*(2*π-e.X t)) by ring,
      div_mul_cancel₀ _ h2.ne']
    ring

/-- On the side where the force met the driver at `v`, the bank was drawn
after `v`. -/
theorem squeezed (h : GoodPlane e) {t v : ℝ} (hvt : v ≤ t) {s : Side} (hs : Long e t s)
    (hv : e.X v = s.select 0 (2*π)) {T : ℝ → ℝ} (hB : Bank e t (face e t s) T) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : v < T x := by
  by_contra! hle
  have hno : ∀ r, v < r → r ≤ t → e.η r ≠ e.η (T x) := fun r hr => hB.last x hx r (hle.trans_lt hr)
  have hz : e.inv t (cpt (off e t s x-e.U t)) = pt (e.η (T x)) := hB.val x hx
  cases s
  · have hs' : 0 < e.X t := hs
    have h1 := hit_upper h hvt hz (mem_trace e hle) hno (by
      simp only [off,Side.select,ite_true]
      constructor <;> nlinarith [hx.1,hx.2])
    rw [show e.X v = 0 from hv] at h1
    linarith [h1.1,h1.2]
  · have hs' : e.X t < 2*π := hs
    have h1 := hit_lower h hvt hz (mem_trace e hle) hno (by
      simp only [off,Side.select,reduceCtorEq,ite_false]
      constructor <;> nlinarith [hx.1,hx.2])
    rw [show e.X v = 2*π from hv] at h1
    linarith [h1.1,h1.2]

/-- After a loop has closed at `v`, all boundary points were drawn since the
opening `u` of the loop. -/
theorem after_loop (h : GoodPlane e) {t u v : ℝ} (hvt : v ≤ t) (huv : u < v) (he : e.η u = e.η v) {s : Side}
    {T : ℝ → ℝ} (hB : Bank e t (face e t s) T) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : u ≤ T x := by
  by_contra! hlt
  have hz : e.inv t (cpt (off e t s x-e.U t)) = pt (e.η (T x)) := hB.val x hx
  have h0 : (0 : ℝ) ∈ Icc 0 (t-v) := ⟨le_rfl,sub_nonneg.2 hvt⟩
  have hzv : e.η (T x) ∈ e.trace (v+0) := by rw [add_zero]; exact mem_trace e (hlt.trans huv).le
  have him := bk_real hvt h.gen hz h0 hzv
  have h1 := inv_bk hvt h.gen (off e t s x-e.U t) h0
  rw [hz,add_zero] at h1
  have hηc := N24_5.continuous_η_of_generated h.gen
  have hCc : IsClosed (pt '' (e.η '' Icc u v)) := ((isCompact_Icc.image hηc).image OnePoint.continuous_coe).isClosed
  have hU : IsComp (pt '' (e.η '' Icc u v))ᶜ (e.domain v) :=
    ⟨pole,fun ⟨_,_,h0⟩ => OnePoint.coe_ne_infty _ h0,(domain_of_repeat h huv he).2.2⟩
  obtain ⟨z,⟨r,hr,rfl⟩,hzr⟩ := ArcNonconstancy.mapsTo_of_isComp hCc hU (N24_5Ray.atTip_of_generated h.gen v).1.1
    (mem_image_of_mem pt (exp_mem_circle_iff.2 him))
  rw [←h1] at hzr
  exact hB.last x hx r (hlt.trans_le hr.1) (hr.2.trans hvt) (OnePoint.coe_injective hzr)

/-! ### The curves -/

/-- A bank from `a` is the piece of the trace from `a`. -/
theorem portion_eq (h : GoodPlane e) {t a : ℝ} (hat : a < t) {φ : ℝ → Sph} {T : ℝ → ℝ} (hφ : Continuous φ)
    (h1 : φ 1 = pt (e.η t)) (hB : Bank e t φ T) (ha : ∀ x ∈ Ioo (0 : ℝ) 1, a < T x)
    (hinf : ∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, T x < a+ε)
    (hj : ∀ b c, a < b → b < c → c ≤ t → e.η b ≠ e.η c) : Curve.ofFun φ = e.portion a t := by
  have hηc := N24_5.continuous_η_of_generated h.gen
  have hl : 0 < t-a := sub_pos.2 hat
  unfold PlaneRay.portion
  refine curve_eq (g := fun x => (T x-a)/(t-a)) hφ.continuousOn
    (OnePoint.continuous_coe.comp (hηc.comp (by fun_prop))).continuousOn
    (fun x hx y hy hxy => (div_lt_div_iff_of_pos_right hl).2 (by linarith [hB.mono hx hy hxy]))
    (fun x hx => ⟨div_nonneg (by linarith [ha x hx]) hl.le,(div_le_one hl).2 (by linarith [hB.le x hx])⟩)
    (fun x hx => ?_) ?_ (fun ε hε => ?_) fun b c hb hbc hc he => ?_
  · rw [mul_div_cancel₀ _ hl.ne',add_sub_cancel]; exact hB.val x hx
  · rw [mul_one,add_sub_cancel]; exact h1
  · obtain ⟨x,hx,hlt⟩ := hinf (ε*(t-a)) (by positivity)
    exact ⟨x,hx,(div_lt_iff₀ hl).2 (by linarith)⟩
  · exact hj _ _ (by nlinarith) (by nlinarith) (by nlinarith) (OnePoint.coe_injective he)

/-- The function behind the prefix curve. -/
def pre (e : PlaneRay) (t : ℝ) (x : ℝ) : Sph := if x ≤ 0 then pt 0 else pt (e.η (t+Real.log x))

theorem pre_eq (e : PlaneRay) (t x : ℝ) : pre e t x = pt (N24_5Ray.arcFun e t x) := by
  unfold pre N24_5Ray.arcFun
  split_ifs <;> rfl

/-- A bank which goes back to the seed is the whole prefix. -/
theorem prefix_eq (h : GoodPlane e) {t : ℝ} {φ : ℝ → Sph} {T : ℝ → ℝ} (hφ : Continuous φ)
    (h1 : φ 1 = pt (e.η t)) (hB : Bank e t φ T) (hinf : ∀ M, ∃ x ∈ Ioo (0 : ℝ) 1, T x < M)
    (hj : ∀ b c, b < c → c ≤ t → e.η b ≠ e.η c) : Curve.ofFun φ = e.prefixTo t := by
  have hpos (x : ℝ) (hx : 0 < x) : pre e t x = pt (e.η (t+Real.log x)) := by simp only [pre,not_le.2 hx,ite_false]
  change _ = Curve.ofFun (pre e t)
  refine curve_eq (g := fun x => Real.exp (T x-t)) hφ.continuousOn
    ((OnePoint.continuous_coe.comp_continuousOn (N24_5Ray.continuousOn_arcFun h.gen t)).congr fun x _ => pre_eq e t x)
    (fun x hx y hy hxy => Real.exp_lt_exp.2 (by linarith [hB.mono hx hy hxy]))
    (fun x hx => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.2 (by linarith [hB.le x hx])⟩)
    (fun x hx => ?_) ?_ (fun ε hε => ?_) fun b c hb hbc hc he => ?_
  · rw [hpos _ (Real.exp_pos _),Real.log_exp,add_sub_cancel]; exact hB.val x hx
  · rw [hpos _ one_pos,Real.log_one,add_zero]; exact h1
  · obtain ⟨x,hx,hlt⟩ := hinf (t+Real.log ε)
    refine ⟨x,hx,?_⟩
    rw [←Real.exp_log hε]
    exact Real.exp_lt_exp.2 (by linarith)
  · rw [hpos b hb,hpos c (hb.trans hbc)] at he
    exact hj _ _ (by linarith [Real.log_lt_log hb hbc]) (by linarith [Real.log_nonpos (hb.trans hbc).le hc])
      (OnePoint.coe_injective he)

/-! ### Fresh tips -/

/-- Without repeats both banks go back to the seed. -/
theorem banks_simple (h : GoodPlane e) {t : ℝ} (hf : ∀ u < t, e.η u ≠ e.η t) (hR : Reps e t = ∅) (s : Side) :
    e.outerArc t s = e.prefixTo t := by
  have hX := fresh_X h hf
  have hj (b c : ℝ) (hbc : b < c) (hc : c ≤ t) : e.η b ≠ e.η c := by
    intro he
    rcases hc.lt_or_eq with h1 | h1
    · exact (hR ▸ (show c ∈ Reps e t from ⟨h1,b,hbc,he⟩) : c ∈ (∅ : Set ℝ))
    · rw [h1] at he hbc; exact hf b hbc he
  have hx : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  choose T hB using fun s => exists_bank h (long_of_mem hX s)
  have hst (s : Side) := bank_start h (continuous_face h.gen t s) (hB s)
  have h00 (s s' : Side) : face e t s 0 = face e t s' 0 := by rw [face_zero,face_zero]
  have hseed : ∃ s, (∀ M, ∃ x ∈ Ioo (0 : ℝ) 1, T s x < M) ∧ face e t s 0 = pt 0 := by
    by_contra! hn
    have hall (s : Side) : ∃ a, (∀ x ∈ Ioo (0 : ℝ) 1, a < T s x) ∧ face e t s 0 = pt (e.η a) := by
      rcases hst s with h1 | ⟨a,h1,-,h2⟩
      · exact (hn s h1.1 h1.2).elim
      · exact ⟨a,h1,h2⟩
    choose a ha hae using hall
    have hat (s : Side) : a s < t := (ha s _ hx).trans_le ((hB s).le _ hx)
    have hinj : InjOn e.η (Iic t) := by
      intro b hb c hc he
      rcases lt_trichotomy b c with h1 | h1 | h1
      · exact (hj b c h1 hc he).elim
      · exact h1
      · exact (hj c b h1 hb he.symm).elim
    have haa (s : Side) : a s = a .left := hinj (hat s).le (hat _).le (OnePoint.coe_injective
      ((hae s).symm.trans ((h00 s .left).trans (hae .left))))
    obtain ⟨θ,hθ⟩ := exists_outside h (hat .left) (hinj.mono fun x hx => hx.2)
    obtain ⟨s,x,hx,hxe⟩ := cover hX θ
    rw [hxe] at hθ
    apply hθ
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [←h0,hae s,haa s]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨le_rfl,(hat _).le⟩)
    · rcases hx.2.eq_or_lt with h1 | h1
      · rw [h1,face_one h.gen]
        exact mem_image_of_mem _ (mem_image_of_mem _ ⟨(hat _).le,le_rfl⟩)
      · rw [(hB s).val x ⟨h0,h1⟩]
        exact mem_image_of_mem _ (mem_image_of_mem _ ⟨haa s ▸ (ha s x ⟨h0,h1⟩).le,(hB s).le x ⟨h0,h1⟩⟩)
  obtain ⟨s',-,h0⟩ := hseed
  have hinf : ∀ M, ∃ x ∈ Ioo (0 : ℝ) 1, T s x < M := by
    rcases hst s with h1 | ⟨a,-,-,h2⟩
    · exact h1.1
    · rw [h00 s s',h0] at h2
      exact (h.ne a (OnePoint.coe_injective h2).symm).elim
  rw [outerArc_eq]
  exact prefix_eq h (continuous_face h.gen t s) (face_one h.gen t s) (hB s) hinf hj

/-- With a last repeat `v`, one bank follows the time since `v` and the other
the time since the latest previous visit `u`. -/
theorem banks_loop (h : GoodPlane e) {t v u : ℝ} (hf : ∀ u < t, e.η u ≠ e.η t) (hv : IsGreatest (Reps e t) v)
    (hu : IsGreatest {r | r < v ∧ e.η r = e.η v} u) :
    e.inv t (cpt (e.v t)) = pt (e.η u) ∧ ∃ s : Side, e.outerArc t s = e.portion u t ∧ e.outerArc t s.opp = e.portion v t := by
  have hX := fresh_X h hf
  have hvt : v < t := hv.1.1
  have huv : u < v := hu.1.1
  have hrep (b c : ℝ) (hbc : b < c) (hc : c ≤ t) (he : e.η b = e.η c) : c ≤ v := by
    rcases hc.lt_or_eq with h1 | h1
    · exact hv.2 ⟨h1,b,hbc,he⟩
    · rw [h1] at he hbc; exact (hf b hbc he).elim
  have hiv : InjOn e.η (Icc v t) := by
    intro b hb c hc he
    rcases lt_trichotomy b c with h1 | h1 | h1
    · linarith [hrep b c h1 hc.2 he,hb.1]
    · exact h1
    · linarith [hrep c b h1 hb.2 he.symm,hc.1]
  have hx : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  choose T hB using fun s => exists_bank h (long_of_mem hX s)
  have hst (s : Side) := bank_start h (continuous_face h.gen t s) (hB s)
  have h00 (s s' : Side) : face e t s 0 = face e t s' 0 := by rw [face_zero,face_zero]
  obtain ⟨s,hs⟩ : ∃ s : Side, e.X v = s.opp.select 0 (2*π) := by
    rcases collision_of_repeat h huv hu.1.2 with h1 | h1
    · exact ⟨.right,h1⟩
    · exact ⟨.left,h1⟩
  have hsq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : v < T s.opp x :=
    squeezed h hvt.le (long_of_mem hX _) hs (hB s.opp) hx
  have hloop (s : Side) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : u ≤ T s x := after_loop h hvt.le huv hu.1.2 (hB s) hx
  have hbdd (s : Side) : ∃ a, (∀ x ∈ Ioo (0 : ℝ) 1, a < T s x) ∧ (∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, T s x < a+ε) ∧
      face e t s 0 = pt (e.η a) := by
    rcases hst s with ⟨h1,-⟩ | h1
    · obtain ⟨x,hx,hlt⟩ := h1 u
      exact absurd (hloop s x hx) (not_le.2 hlt)
    · exact h1
  obtain ⟨a,ha,hainf,ha0⟩ := hbdd s.opp
  obtain ⟨b,hb,hbinf,hb0⟩ := hbdd s
  have hva : v ≤ a := by
    by_contra! hlt
    obtain ⟨x,hx,hx2⟩ := hainf (v-a) (sub_pos.2 hlt)
    linarith [hsq x hx]
  have hub : u ≤ b := by
    by_contra! hlt
    obtain ⟨x,hx,hx2⟩ := hbinf (u-b) (sub_pos.2 hlt)
    linarith [hloop s x hx]
  have hat : a < t := (ha _ hx).trans_le ((hB _).le _ hx)
  -- the boundary reaches back before the last repeat
  have hbv : b < v := by
    obtain ⟨θ,hθ⟩ := exists_outside h hvt hiv
    obtain ⟨s',x,hx,hxe⟩ := cover hX θ
    rw [hxe] at hθ
    have h0 : 0 < x := by
      refine lt_of_le_of_ne hx.1 fun h0 => hθ ?_
      rw [←h0,h00 s' s.opp,ha0]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hva,hat.le⟩)
    have h1 : x < 1 := by
      refine lt_of_le_of_ne hx.2 fun h1 => hθ ?_
      rw [h1,face_one h.gen]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hvt.le,le_rfl⟩)
    have h2 : T s' x < v := by
      by_contra! h2
      apply hθ
      rw [(hB s').val x ⟨h0,h1⟩]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨h2,(hB s').le x ⟨h0,h1⟩⟩)
    have h3 : s' = s := by
      by_contra hne
      have h4 : s' = s.opp := by cases s <;> cases s' <;> first | rfl | exact (hne rfl).elim
      rw [h4] at h2
      exact absurd (hsq x ⟨h0,h1⟩) (not_lt.2 h2.le)
    rw [h3] at h2
    exact (hb x ⟨h0,h1⟩).trans h2
  have hab : e.η b = e.η a := OnePoint.coe_injective (hb0.symm.trans ((h00 s s.opp).trans ha0))
  have hav : a = v := le_antisymm (hrep b a (hbv.trans_le hva) hat.le hab) hva
  have hbu : b = u := le_antisymm (hu.2 ⟨hbv,hab.trans (by rw [hav])⟩) hub
  subst hav hbu
  refine ⟨by rw [←face_zero e t s,hb0],s,?_,?_⟩
  · rw [outerArc_eq]
    refine portion_eq h (hbv.trans hvt) (continuous_face h.gen t s) (face_one h.gen t s) (hB s) hb hbinf
      fun c d hc hcd hd he => ?_
    have h1 := hrep c d hcd hd he
    rcases h1.lt_or_eq with h2 | h2
    · exact hcd.ne (injOn_loop h hu ⟨hc.le,hcd.trans h2⟩ ⟨(hc.trans hcd).le,h2⟩ he)
    · subst h2
      exact absurd (hu.2 ⟨hcd,he⟩) (not_le.2 hc)
  · rw [outerArc_eq]
    exact portion_eq h hvt (continuous_face h.gen t _) (face_one h.gen t _) (hB _) ha hainf
      fun c d hc hcd hd he => hcd.ne (hiv ⟨hc.le,hcd.le.trans hd⟩ ⟨(hc.trans hcd).le,hd⟩ he)

/-- **Exterior time intervals at a fresh tip**, for one good ray. -/
theorem banksAt_of_good (h : GoodPlane e) {t : ℝ} (hf : e.freshTip t) : e.banksAt t := by
  have hf' : ∀ u < t, e.η u ≠ e.η t := fun u hu he => hf.2 ⟨u,hu,he⟩
  refine ⟨fresh_X h hf',?_⟩
  rcases (Reps e t).eq_empty_or_nonempty with hR | hR
  · exact Or.inl ⟨hR,fun s => banks_simple h hf' hR s⟩
  · obtain ⟨v,hv⟩ := exists_last_repeat h hf' hR
    obtain ⟨u,hu⟩ := exists_last_visit h hv.1.2
    obtain ⟨h1,s,h2,h3⟩ := banks_loop h hf' hv hu
    exact Or.inr ⟨v,u,s,hv,hu,h1,h2,h3⟩

end IGBlueprint.Lib.N29_6Fin
