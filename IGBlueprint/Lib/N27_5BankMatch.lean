import IGBlueprint.Lib.N27_5BankDefs
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N27_5BankTail

/-! 27.5 banks, the matching step. Equal arcs before a fresh contact give a
clock correspondence; two short secants with the same chord then differ by one
constant multiple of a full turn, so one pair of contacts decides them all. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5

theorem argOf_sub_turns {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ n : ℤ, x - y = n * (2 * π) := by
  have h : cis x = cis y :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx.1))
      (hx.2.symm.trans hy.2)
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- A continuous function whose values differ by full turns is constant. -/
theorem const_of_turns {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {E : X → ℝ} (hE : ContinuousOn E S)
    (hint : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, E p - E q = n * (2 * π)) :
    ∀ p ∈ S, ∀ q ∈ S, E p = E q := by
  have key : ∀ p ∈ S, ∀ q ∈ S, ¬ E p < E q := by
    intro p hp q hq h
    obtain ⟨n, hn⟩ := hint q hq p hp
    have hn1 : (1 : ℤ) ≤ n := by
      have : (0 : ℝ) < n := by
        have h2 : (0 : ℝ) < n * (2 * π) := by linarith
        exact pos_of_mul_pos_left h2 (by positivity)
      exact_mod_cast this
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hmem : E p + π ∈ Icc (E p) (E q) := by
      refine ⟨by linarith [Real.pi_pos], ?_⟩
      nlinarith [Real.pi_pos]
    obtain ⟨c, hc, hcE⟩ := hS.intermediate_value hp hq hE hmem
    obtain ⟨m, hm⟩ := hint c hc p hp
    have h1 : ((2 * m : ℤ) : ℝ) * π = 1 * π := by
      push_cast
      linarith
    have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h1
    omega
  intro p hp q hq
  exact le_antisymm (not_lt.1 (key q hq p hp)) (not_lt.1 (key p hp q hq))

/-- Short secants of one compact time interval have a continuous angle. -/
theorem LocalLift.short {w : Passage} (hw : LocalLift w) {a b : ℝ} (hab : Icc a b ⊆ w.I) :
    ∃ δ > 0, ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p < q → q - p < δ →
      ContinuousWithinAt (Function.uncurry w.arg) (secantDomain w.I) (p, q) := by
  choose ε hε hc using fun x : Icc a b => hw.2 x (hab x.2)
  have hK : IsCompact ((fun x : ℝ => (x, x)) '' Icc a b) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun x : Icc a b =>
      ball ((x : ℝ), (x : ℝ)) (ε x)) hK (fun _ => isOpen_ball) (by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hε _)⟩)
  refine ⟨δ, hδ, fun p hp q _ hpq hd => ?_⟩
  obtain ⟨x, hx⟩ := h (p, p) ⟨p, hp, rfl⟩
  have hmem : (p, q) ∈ ball ((x : ℝ), (x : ℝ)) (ε x) := by
    apply hx
    rw [mem_ball, Prod.dist_eq]
    refine max_lt (by simpa using hδ) ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hpq)]
    exact hd
  have hq : q ∈ w.I ∧ p ∈ w.I := by
    refine ⟨hab ?_, hab hp⟩
    assumption
  exact (continuousWithinAt_inter (isOpen_ball.mem_nhds hmem)).1
    (hc x (p, q) ⟨⟨hq.2, hq.1, hpq⟩, hmem⟩)

theorem continuousOn_piece {u : Passage} {a b : ℝ} (hab : a < b)
    (hu : ContinuousOn u.pos (Icc a b)) :
    ContinuousOn (fun r : ℝ => pt (u.pos (a + (b - a) * r))) unitInterval :=
  OnePoint.continuous_coe.comp_continuousOn (hu.comp (by fun_prop) fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩)

theorem finish_ofFun' {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) :
    (Curve.ofFun f).finish = f 1 := by
  change (Curve.ofRaw _).finish = f 1
  rw [N4_3Rep.finish_ofRaw]
  exact N1_2.ofFun_spec hf 1

theorem matched_of_tails (u v : Passage) (k s t u0 v0 : ℝ)
    (hu : ContinuousOn u.pos u.I) (hv : ContinuousOn v.pos v.I)
    (hul : LocalLift u) (hvl : LocalLift v)
    (hu0 : u0 ∈ u.I) (hv0 : v0 ∈ v.I) (hus : u0 < s) (hvt : v0 < t)
    (htI : t ∈ v.I) (hsubu : Icc u0 s ⊆ u.I) (hsubv : Icc v0 t ⊆ v.I)
    (uinj : InjOn u.pos (Icc u0 s)) (vinj : InjOn v.pos (Icc v0 t))
    (he' : u.piece u0 s = v.piece v0 t)
    (hc : ∀ u0 v0 : ℝ, u0 < s → v0 < t → u0 ∈ u.I → v0 ∈ v.I →
      u.piece u0 s = v.piece v0 t → ∀ δ > 0,
      ∃ p1 ∈ Ioo u0 s, ∃ p2 ∈ Ioo u0 s, ∃ r1 ∈ Ioo v0 t, ∃ r2 ∈ Ioo v0 t,
        p1 < p2 ∧ p2 - p1 < δ ∧ u.pos p1 = v.pos r1 ∧ u.pos p2 = v.pos r2 ∧
        u.offset + chi k * u.arg p1 p2 = v.offset + chi k * v.arg r1 r2) :
    u.matchedIn v k s t := by
  have fc := continuousOn_piece hus (hu.mono hsubu)
  have gc := continuousOn_piece hvt (hv.mono hsubv)
  have htr : (fun r : ℝ => pt (u.pos (u0 + (s - u0) * r))) '' unitInterval =
      (fun r : ℝ => pt (v.pos (v0 + (t - v0) * r))) '' unitInterval := by
    have h := congrArg Curve.trace he'
    unfold Passage.piece at h
    rwa [N30_2Trace.trace_ofFun fc, N30_2Trace.trace_ofFun gc] at h
  have h0 : u.pos u0 = v.pos v0 := by
    have h := congrArg Curve.start he'
    unfold Passage.piece at h
    rw [N4_3Rep.start_ofFun fc, N4_3Rep.start_ofFun gc] at h
    have h' := OnePoint.coe_injective h
    simpa using h'
  have h1 : u.pos s = v.pos t := by
    have h := congrArg Curve.finish he'
    unfold Passage.piece at h
    rw [finish_ofFun' fc, finish_ofFun' gc] at h
    have h' := OnePoint.coe_injective h
    simpa using h'
  have hex : ∀ x ∈ Icc u0 s, ∃ y ∈ Icc v0 t, v.pos y = u.pos x := by
    intro x hx
    have hr : (x - u0) / (s - u0) ∈ unitInterval :=
      ⟨div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.2])⟩
    have hxr : u0 + (s - u0) * ((x - u0) / (s - u0)) = x := by
      rw [mul_div_cancel₀ _ (sub_pos.2 hus).ne']
      ring
    obtain ⟨r, hr', h⟩ := htr ▸ mem_image_of_mem
      (fun r : ℝ => pt (u.pos (u0 + (s - u0) * r))) hr
    refine ⟨v0 + (t - v0) * r, ⟨by nlinarith [hr'.1], by nlinarith [hr'.2]⟩, ?_⟩
    have h' := OnePoint.coe_injective h
    rwa [hxr] at h'
  let R : ℝ → ℝ := fun x => Function.invFunOn v.pos (Icc v0 t) (u.pos x)
  have hR : ∀ x ∈ Icc u0 s, R x ∈ Icc v0 t ∧ v.pos (R x) = u.pos x := fun x hx =>
    ⟨Function.invFunOn_mem (hex x hx), Function.invFunOn_eq (hex x hx)⟩
  have Rc : ContinuousOn R (Icc u0 s) := by
    let R' : Icc u0 s → Icc v0 t := fun x => ⟨R x, (hR x x.2).1⟩
    have hg : Continuous (fun y : Icc v0 t => v.pos y) := (hv.mono hsubv).restrict
    haveI : CompactSpace (Icc v0 t) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hge : IsEmbedding (fun y : Icc v0 t => v.pos y) :=
      (hg.isClosedEmbedding fun a b hab =>
        Subtype.ext (vinj a.2 b.2 hab)).isEmbedding
    have hR' : Continuous R' := by
      refine hge.continuous_iff.2 ?_
      have : (fun y : Icc v0 t => v.pos y) ∘ R' = fun x : Icc u0 s => u.pos x :=
        funext fun x => (hR x x.2).2
      rw [this]
      exact (hu.mono hsubu).restrict
    exact continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hR')
  have hRv : ∀ x ∈ Icc u0 s, ∀ y ∈ Icc v0 t, v.pos y = u.pos x → y = R x := fun x hx y hy h =>
    vinj hy (hR x hx).1 (h.trans (hR x hx).2.symm)
  have hR0 : R u0 = v0 := (hRv u0 (left_mem_Icc.2 hus.le) v0 (left_mem_Icc.2 hvt.le) h0.symm).symm
  have hR1 : R s = t := (hRv s (right_mem_Icc.2 hus.le) t (right_mem_Icc.2 hvt.le) h1.symm).symm
  have Ri : InjOn R (Icc u0 s) := by
    intro a ha b hb hab
    apply uinj ha hb
    rw [← (hR a ha).2, ← (hR b hb).2, hab]
  have Rm : StrictMonoOn R (Icc u0 s) :=
    Rc.strictMonoOn_of_injOn_Icc hus.le (by rw [hR0, hR1]; exact hvt.le) Ri
  obtain ⟨d1, hd1, c1⟩ := hul.short hsubu
  obtain ⟨d2, hd2, c2⟩ := hvl.short hsubv
  obtain ⟨η, hη, hηR⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous Rc) d2 hd2
  have hRsmall : ∀ p ∈ Icc u0 s, ∀ q ∈ Icc u0 s, p < q → q - p < η → R q - R p < d2 := by
    intro p hp q hq hpq hd
    have h := hηR q hq p hp (by rwa [Real.dist_eq, abs_of_pos (sub_pos.2 hpq)])
    rw [Real.dist_eq] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  set δ := min d1 η with hδ
  have hδ0 : 0 < δ := lt_min hd1 hη
  set W : Set (ℝ × ℝ) := {p | p.1 ∈ Icc u0 s ∧ p.2 ∈ Icc u0 s ∧ p.1 < p.2 ∧ p.2 - p.1 < δ}
    with hW
  let E : ℝ × ℝ → ℝ := fun p => u.arg p.1 p.2 - v.arg (R p.1) (R p.2)
  have Wc : Convex ℝ W := by
    have hlin : IsLinearMap ℝ (fun p : ℝ × ℝ => p.2 - p.1) :=
      (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear
    have e : W = (Icc u0 s ×ˢ Icc u0 s) ∩ {p | 0 < p.2 - p.1} ∩ {p | p.2 - p.1 < δ} := by
      ext p
      simp only [hW, mem_setOf_eq, mem_inter_iff, mem_prod, sub_pos, and_assoc]
    rw [e]
    exact (((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_halfSpace_gt hlin 0)).inter
      (convex_halfSpace_lt hlin δ)
  have Ec : ContinuousOn E W := by
    intro p hp
    obtain ⟨hp1, hp2, hlt, hd⟩ := hp
    refine ContinuousWithinAt.sub ?_ ?_
    · exact (c1 p.1 hp1 p.2 hp2 hlt (lt_of_lt_of_le hd (min_le_left _ _))).mono
        fun q hq => ⟨hsubu hq.1, hsubu hq.2.1, hq.2.2.1⟩
    · have hv' := c2 (R p.1) (hR _ hp1).1 (R p.2) (hR _ hp2).1 (Rm hp1 hp2 hlt)
        (hRsmall _ hp1 _ hp2 hlt (lt_of_lt_of_le hd (min_le_right _ _)))
      have hm : ContinuousWithinAt (fun q : ℝ × ℝ => (R q.1, R q.2)) W p :=
        ((Rc p.1 hp1).comp continuousWithinAt_fst fun q hq => hq.1).prodMk
          ((Rc p.2 hp2).comp continuousWithinAt_snd fun q hq => hq.2.1)
      exact hv'.comp (f := fun q : ℝ × ℝ => (R q.1, R q.2)) hm fun q hq =>
        ⟨hsubv (hR _ hq.1).1, hsubv (hR _ hq.2.1).1, Rm hq.1 hq.2.1 hq.2.2.1⟩
  have Ei : ∀ p ∈ W, ∃ n : ℤ, E p = n * (2 * π) := by
    intro p hp
    obtain ⟨hp1, hp2, hlt, -⟩ := hp
    have a1 := hul.1 p.1 (hsubu hp1) p.2 (hsubu hp2) hlt
      (fun h => hlt.ne (uinj hp1 hp2 h))
    have a2 := hvl.1 (R p.1) (hsubv (hR _ hp1).1) (R p.2) (hsubv (hR _ hp2).1) (Rm hp1 hp2 hlt)
      (fun h => (Rm hp1 hp2 hlt).ne (vinj (hR _ hp1).1 (hR _ hp2).1 h))
    rw [(hR _ hp1).2, (hR _ hp2).2] at a2
    exact argOf_sub_turns a1 a2
  have Econst := const_of_turns Wc.isPreconnected Ec (fun p hp q hq => by
    obtain ⟨n, hn⟩ := Ei p hp
    obtain ⟨m, hm⟩ := Ei q hq
    exact ⟨n - m, by rw [hn, hm]; push_cast; ring⟩)
  obtain ⟨p1, hp1, p2, hp2, r1, hr1, r2, hr2, hlt, hsm, e1, e2, hoff⟩ :=
    hc u0 v0 hus hvt hu0 hv0 he' δ hδ0
  have m1 := Ioo_subset_Icc_self hp1
  have m2 := Ioo_subset_Icc_self hp2
  have q1 : r1 = R p1 := hRv p1 m1 r1 (Ioo_subset_Icc_self hr1) e1.symm
  have q2 : r2 = R p2 := hRv p2 m2 r2 (Ioo_subset_Icc_self hr2) e2.symm
  have h12 : (p1, p2) ∈ W := ⟨m1, m2, hlt, hsm⟩
  have hall : ∀ p ∈ W, u.offset + chi k * u.arg p.1 p.2 =
      v.offset + chi k * v.arg (R p.1) (R p.2) := by
    intro p hp
    have h : u.arg p.1 p.2 - v.arg (R p.1) (R p.2) = u.arg p1 p2 - v.arg (R p1) (R p2) :=
      Econst p hp (p1, p2) h12
    rw [q1, q2] at hoff
    linear_combination hoff + chi k * h
  refine ⟨u0, hu0, v0, hv0, hus, hvt, he', ?_⟩
  intro x _ y _ _
  have hnear : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((x, y), (x, y)), z.2.1 - z.1.1 < δ :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hδ0)
  filter_upwards [hnear] with z hz
  intro p q a1 a2 a3 a4 a5 _ a7 a8
  have b1 : p.2 = R p.1 := hRv _ a1 _ a2 a7.symm
  have b2 : q.2 = R q.1 := hRv _ a3 _ a4 a8.symm
  rw [b1, b2]
  exact hall (p.1, q.1) ⟨a1, a3, a5, hz⟩


theorem matched_of_contact (u v : Passage) (k s t : ℝ) (hf : u.freshAt v s t)
    (hu : ContinuousOn u.pos u.I) (hv : ContinuousOn v.pos v.I)
    (huI : ∀ x ∈ u.I, Iic x ⊆ u.I) (hvI : ∀ x ∈ v.I, Iic x ⊆ v.I)
    (hul : LocalLift u) (hvl : LocalLift v) (he : u.sameIn v s t)
    (hc : ∀ u0 v0 : ℝ, u0 < s → v0 < t → u0 ∈ u.I → v0 ∈ v.I →
      u.piece u0 s = v.piece v0 t → ∀ δ > 0,
      ∃ p1 ∈ Ioo u0 s, ∃ p2 ∈ Ioo u0 s, ∃ r1 ∈ Ioo v0 t, ∃ r2 ∈ Ioo v0 t,
        p1 < p2 ∧ p2 - p1 < δ ∧ u.pos p1 = v.pos r1 ∧ u.pos p2 = v.pos r2 ∧
        u.offset + chi k * u.arg p1 p2 = v.offset + chi k * v.arg r1 r2) :
    u.matchedIn v k s t := by
  obtain ⟨u0, hu0, v0, hv0, hus, hvt, he'⟩ := he
  obtain ⟨d, hd, hsub, -, hdi, -⟩ := hf.1.1
  obtain ⟨e, he0, hsub', -, hei, -⟩ := hf.2.1.1
  have hsI : s ∈ u.I := hsub ⟨by linarith, by linarith⟩
  have htI : t ∈ v.I := hsub' ⟨by linarith, by linarith⟩
  have hsubu : Icc u0 s ⊆ u.I := fun x hx => huI s hsI hx.2
  have hsubv : Icc v0 t ⊆ v.I := fun x hx => hvI t htI hx.2
  obtain ⟨u1, v1, h01, h1s, hud, h02, h2t, hve, he1⟩ := piece_tail u v hus hvt
    (hu.mono hsubu) (hv.mono hsubv) hd he0
    (hdi.mono (Icc_subset_Icc_right (by linarith)))
    (hei.mono (Icc_subset_Icc_right (by linarith))) he'
  exact matched_of_tails u v k s t u1 v1 hu hv hul hvl (hsubu ⟨h01.le, h1s.le⟩)
    (hsubv ⟨h02.le, h2t.le⟩) h1s h2t htI
    (fun x hx => hsubu ⟨h01.le.trans hx.1, hx.2⟩) (fun x hx => hsubv ⟨h02.le.trans hx.1, hx.2⟩)
    (hdi.mono (Icc_subset_Icc hud.le (by linarith)))
    (hei.mono (Icc_subset_Icc hve.le (by linarith))) he1 hc

end IGBlueprint.Lib.N27_5
