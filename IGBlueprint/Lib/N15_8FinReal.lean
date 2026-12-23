import IGBlueprint.Lib.N15_8FinTimes

/-!
# Node 15.8: the configuration from three paths

`y` is the line from the second seed, `c` the first line in the pocket of `y`, `v` the incoming line in
the pocket of `c`; `x` is the first line and `b` the incoming line in the pocket of `y`. `config`: the
pairs built from them form a configuration, and so does the reflected family.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- The pair from the first seed. -/
def firstPair (y c v x : Curve) : Arms := ((v.map ((up ∘ inn y) ∘ inn c)).rev, x)

/-- The reflected pair from the second seed. -/
def lastPair (y b : Curve) : Arms := exchangeArms ((b.map (incomingChart y)).rev, y)

theorem turnover_invol (z : Sph) : turnover (turnover z) = z := by
  show mirror (down (mirror (down z))) = z
  rcases eq_or_ne z pole with rfl | hz
  · rfl
  · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz
    show mirror (down (mirror (down (pt w)))) = pt w
    have hd : ∀ w : ℂ, down (pt w) = pt (w - 1) := fun w => by
      show pt (w + -((1 : ℝ) : ℂ)) = _
      rw [Complex.ofReal_one, sub_eq_add_neg]
    rw [hd, N1_1.mirror_pt, hd, N1_1.mirror_pt]
    congr 1
    simp

theorem turnover_image (S : Set Sph) : turnover '' (turnover '' S) = S := by
  rw [image_image]; simp only [turnover_invol, image_id']

theorem simple_univ {c : Curve} {f : SphereMap} (hs : c.Simple) (hi : Function.Injective f)
    (hf : Continuous f) : (c.map f).Simple := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hf.continuousOn]
  exact N4_5B.simple_ofRaw fun u v huv => N7_1C.injective_rep hs (hi huv)

/-- The reflected family satisfies the mirrored equalities. -/
theorem Times.symm {t s t' s' : Arms} {c α σ d e c' : ℝ} (h : Times t s t' s' c α σ d e)
    (hc' : c' ∈ Ioo (0 : ℝ) 1) (m : t'.1.run c' = t'.2.run d)
    (off : ∀ w ∈ Ioc d e, t'.2.run w ∉ t'.1.trace)
    (land : out t'.2 s'.1.finish = t'.2.run e)
    (three : t.2.run '' Icc σ 1 = turnover '' (t'.1.run '' Icc c' 1))
    (low : out t.2 '' s.1.trace = turnover '' (t'.1.run '' Icc 0 c')) :
    Times t' s' t s c' d e α σ := by
  refine ⟨hc', h.hd, h.he, h.hα, h.hσ, h.lt', h.lt, land, m, off, ?_, ?_, ?_, ?_, three, low, ?_⟩
  · rw [h.mark', turnover_invol]
  · rw [h.mark, turnover_invol]
  · rw [h.high, turnover_image]
  · rw [h.two, turnover_image]
  · rw [h.one, turnover_image]

/-- **The configuration.** -/
theorem config {y c v x b : Curve} {a a₀ : Arms} (h1 : Fact x a y c) (h2 : Fact b a₀ c v)
    (hy : N15_5Fin.Open .left y) (ox : overOne x) (ob : overOne (lastPair y b).2) :
    Cfg (firstPair y c v x) a (lastPair y b) (reflectArms a₀) ∧
      Cfg (lastPair y b) (reflectArms a₀) (firstPair y c v x) a := by
  obtain ⟨υ, σ, τ, D1⟩ := h1.data
  obtain ⟨υ', σ', τ', D2⟩ := h2.data
  have hK := isClosed_closure (s := half) |>.isCompact
  have i1 := h1.inn
  have i2 := h2.inn
  obtain ⟨n1, n2, n3, n4, n5⟩ := side_facts hy
  set N := side y with hN
  set G := up ∘ inn y with hG
  -- the reflection of the first chart
  have hNG : ∀ z, turnover (G z) = N (up z) := by
    intro z
    show mirror (down (up (inn y z))) = mirror (incomingChart y (up z))
    rw [down_up, inn_eq i1 rfl]; rfl
  have hNG' : ∀ S : Set Sph, turnover '' (G '' S) = N '' (up '' S) := fun S => by
    rw [image_image, image_image]; exact image_congr fun z _ => hNG z
  have hPc : ContinuousOn (incomingChart y) (closure half) := by
    have := continuous_mirror.comp_continuousOn n1
    refine this.congr fun z _ => ?_
    show _ = mirror (mirror (incomingChart y z))
    rw [N1_1.mirror_mirror]
  have hPi : InjOn (incomingChart y) (closure half) := fun a ha b hb e =>
    n2 ha hb (congrArg mirror e)
  -- the reflected path from the second seed
  set R := (lastPair y b).2 with hR
  have hRdef : R = (b.map (incomingChart y)).rev.map mirror := rfl
  have hbP := N6_4Fin.simple_map_on h2.gx.1 h2.gx.2.2.2 hPc hPi
  have hRs : R.Simple := by
    rw [hRdef]
    have h3 := N14_1.simple_rev hbP
    exact simple_univ h3 N15_3S.mirror_injective continuous_mirror
  have hR0 : R.run 0 = N (b.run 1) := by
    show R.start = mirror (incomingChart y b.finish)
    rw [hRdef, N6_3Fin.map_start_of continuous_mirror, N31_6.start_rev,
      N6_4Fin.finish_map_on h2.gx.2.2.2 hPc]
  have hR1 : R.run 1 = N (b.run 0) := by
    show R.finish = mirror (incomingChart y b.start)
    rw [hRdef, N6_3Fin.map_finish_of continuous_mirror, N31_6.finish_rev,
      N6_4Fin.start_map_on h2.gx.2.2.2 hPc]
  have hRt : R.trace = N '' b.trace := by
    rw [hRdef, N6_3Fin.map_trace_of continuous_mirror, N14_1.trace_rev_eq,
      N6_4Fin.trace_map_on hK h2.gx.2.2.2 hPc, image_image]
    rfl
  obtain ⟨gR, oR, hch⟩ := chart_image hy h2.gx h2.x1 hRs
    (by show R.run 0 = _; rw [hR0, show b.run 1 = pole from h2.gx.2.2.1, n4])
    (by show R.run 1 = _; rw [hR1, show b.run 0 = pt 0 from h2.gx.2.1, n3]) hRt
  -- the four charts on their paths
  have oNb : On N b := ⟨h2.gx.1, h2.gx.2.2.2, n1, n2⟩
  have oG : On G c := ⟨h1.gv.1, h1.gv.2.2.2, i1.pcont, i1.pinj⟩
  have oNc : On (N ∘ up) c := ⟨h1.gv.1, h1.gv.2.2.2, n1.comp cont_up.continuousOn fun _ => up_closure,
    fun a ha b hb e => inj_up (n2 (up_closure ha) (up_closure hb) e)⟩
  have oc : On up c := ⟨h1.gv.1, h1.gv.2.2.2, cont_up.continuousOn, inj_up.injOn⟩
  have oV : On (G ∘ inn c) v := ⟨h2.gv.1, h2.gv.2.2.2, i1.pcont.comp i2.cont fun _ => i2.maps,
    fun a ha b hb e => i2.inj ha hb (i1.pinj (i2.maps ha) (i2.maps hb) e)⟩
  have hcup : ∀ S : Set Sph, (N ∘ up) '' S = N '' (up '' S) := fun S => image_comp _ _ _
  -- the meeting point on the path in the pocket of `y`
  obtain ⟨w, hw, w1, w2, w3⟩ := oc.back D2.join.t
  have hvw : c.run w = inn c (v.run υ') := by
    apply inj_up
    rw [← w1, ← D2.join.meet, D2.meet]; rfl
  have hwυ : w ∈ Ioo 0 υ := by
    obtain ⟨t, ht, hte⟩ := D2.cut.hit
    obtain ⟨s, hs, hse⟩ := i2.early D1.cut (show t < -1 from ht)
    have : w = s := h1.gv.1 ⟨hw.1.le, hw.2.le⟩ ⟨hs.1.le, hs.2.le.trans D1.cut.mem.2.le⟩
      (by rw [hvw, ← hte, hse])
    rwa [this]
  have hbtail : b.run '' Icc σ' 1 = up '' (c.run '' Icc w 1) := by
    rw [D2.join.tail_run, w3]
  have hυ := D1.cut.mem
  -- the first line
  obtain ⟨α, hα, a1, a2, a3⟩ := oG.cutAt h1.gx.1 le_rfl hυ.2.le le_rfl D1.join.s.2.le D1.head
    D1.start D1.meet hwυ
  -- the incoming line of the first pair
  set L := (firstPair y c v x).1 with hL
  have hLdef : L = (v.map (G ∘ inn c)).rev := rfl
  have hVs := N6_4Fin.simple_map_on oV.simple oV.sub oV.cont oV.inj
  have hLs : L.Simple := N14_1.simple_rev hVs
  have hLt : L.run '' Icc 0 1 = (G ∘ inn c) '' (v.run '' Icc 0 1) := by
    show L.trace = _
    rw [hLdef, N14_1.trace_rev_eq, N6_4Fin.trace_map_on hK oV.sub oV.cont]
    rfl
  have hL0 : L.run 0 = (G ∘ inn c) (v.run 1) := by
    show L.start = _
    rw [hLdef, N31_6.start_rev, N6_4Fin.finish_map_on oV.sub oV.cont]
    rfl
  have hL1 : L.run 1 = (G ∘ inn c) (v.run 0) := by
    show L.finish = _
    rw [hLdef, N31_6.finish_rev, N6_4Fin.start_map_on oV.sub oV.cont]
    rfl
  obtain ⟨κ, hκ, k1, k2, k3⟩ := oV.cutBack hLs le_rfl le_rfl le_rfl le_rfl hLt hL0 hL1 D2.cut.mem
  -- the path from the second seed
  obtain ⟨e, he, e1, e2, e3⟩ := oNb.cutBack hRs le_rfl le_rfl le_rfl le_rfl hRt hR0 hR1 D2.join.s
  have e2' : R.run '' Icc 0 e = (N ∘ up) '' (c.run '' Icc w 1) := by rw [e2, hbtail, hcup]
  have hb1 : b.run 1 = up (c.run 1) := by
    show b.finish = _
    rw [D2.join.finish, N6_3Fin.map_finish_of cont_up]; rfl
  have e1' : R.run e = (N ∘ up) (c.run w) := by
    rw [e1, D2.join.meet, w1]; rfl
  obtain ⟨d, hd, d1, d2, d3⟩ := oNc.cutBack hRs hw.1.le le_rfl le_rfl he.2.le e2'
    (by rw [hR0, hb1]; rfl) e1' ⟨hwυ.2, hυ.2⟩
  rw [hcup, ← hNG'] at d2 d3
  -- the times of the second line
  have oy : On mirror y := ⟨h1.gy.1, h1.gy.2.2.2, continuous_mirror.continuousOn,
    N15_3S.mirror_injective.injOn⟩
  have oy' : On up y := ⟨h1.gy.1, h1.gy.2.2.2, cont_up.continuousOn, inj_up.injOn⟩
  obtain ⟨r, hr, r1, r2, r3⟩ := oy'.back D1.join.t
  have hLs' : (y.map mirror).Simple := N6_4Fin.simple_map_on oy.simple oy.sub oy.cont oy.inj
  obtain ⟨c', hc', c1, c2, c3⟩ := oy.cutAt hLs' le_rfl le_rfl le_rfl le_rfl
    (N6_4Fin.trace_map_on hK oy.sub oy.cont) (N6_4Fin.start_map_on oy.sub oy.cont)
    (N6_4Fin.finish_map_on oy.sub oy.cont) hr
  have hmu : ∀ S : Set Sph, turnover '' (mirror '' S) = up '' S := by
    intro S
    rw [image_image]
    refine image_congr fun z _ => ?_
    have := congrArg turnover (show turnover (up z) = mirror z by
      show mirror (down (up z)) = _; rw [down_up])
    rw [turnover_invol] at this
    exact this.symm
  have hrl := lands_of h1.land
  have hrl0 := lands_of h2.land
  have hsm : ∀ {l : Curve}, l.trace ⊆ closure half →
      out R '' (l.rev.map stripMirror).trace = N '' (out b '' l.trace) := by
    intro l hl
    rw [N6_3Fin.map_trace_of sm_cont, N14_1.trace_rev_eq, image_image, image_image]
    exact image_congr fun z hz => hch z (hl hz)
  have hsm0 : ∀ l : Curve, (l.rev.map stripMirror).start = stripMirror l.finish := fun l => by
    rw [N6_3Fin.map_start_of sm_cont, N31_6.start_rev]
  have hsm1 : ∀ l : Curve, (l.rev.map stripMirror).finish = stripMirror l.start := fun l => by
    rw [N6_3Fin.map_finish_of sm_cont, N31_6.finish_rev]
  have hT : Times (firstPair y c v x) a (lastPair y b) (reflectArms a₀) κ α σ d e := by
    refine ⟨hκ, ⟨hα.1, hα.2.trans D1.join.s.2⟩, D1.join.s, ⟨hd.1, hd.2.trans he.2⟩, he, hα.2, hd.2,
      D1.land, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show L.run κ = x.run α
      rw [k1, a1, hvw]; rfl
    · intro s hs
      show x.run s ∉ L.trace
      intro hm
      obtain ⟨_, ⟨u, hu, rfl⟩, hue⟩ : x.run s ∈ (G ∘ inn c) '' (v.run '' Icc 0 1) := hLt ▸ hm
      obtain ⟨_, ⟨q, hq, rfl⟩, hqe⟩ : x.run s ∈ G '' (c.run '' Icc w υ) := a3 ▸ ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
      have hqI : q ∈ Icc (0 : ℝ) 1 := ⟨hw.1.le.trans hq.1, hq.2.trans hυ.2.le⟩
      have h3 : c.run q = inn c (v.run u) := i1.pinj (h1.gv.2.2.2 ⟨q, hqI, rfl⟩)
        (i2.maps (h2.gv.2.2.2 ⟨u, hu, rfl⟩)) (hqe.trans hue.symm)
      rcases hq.1.lt_or_eq with h4 | h4
      · exact i2.later h2.y1 h2.gv D2.cut ⟨hw.1.le, hw.2.le⟩ hvw ⟨h4, hq.2⟩ hυ.2.le
          (h3 ▸ ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
      · rw [← h4, ← a1] at hqe
        have := h1.gx.1 ⟨hα.1.le, hα.2.le.trans D1.join.s.2.le⟩
          ⟨hα.1.le.trans hs.1.le, hs.2.trans D1.join.s.2.le⟩ hqe
        exact hs.1.ne this
    · show R.run d = turnover (x.run σ)
      rw [d1, D1.meet, hNG]; rfl
    · show R.run e = turnover (x.run α)
      rw [e1', a1, hNG]; rfl
    · show R.run '' Icc 0 d = turnover '' (out x '' a.2.trace)
      rw [d2, D1.second]
    · show R.run '' Icc d e = turnover '' (x.run '' Icc α σ)
      rw [d3, a3]
    · show R.run '' Icc e 1 = turnover '' (L.run '' Icc κ 1)
      rw [e3, k3, D2.head, image_comp G, hNG', ← image_comp up]
    · show out R '' (a₀.2.rev.map stripMirror).trace = turnover '' (L.run '' Icc 0 κ)
      rw [hsm h2.sub, D2.second, k2, image_comp G, hNG', ← image_comp up]
    · show out R '' (a₀.1.rev.map stripMirror).trace = turnover '' (x.run '' Icc 0 α)
      rw [hsm hrl0.sub, D2.first, w2, a2, hNG']
  have hmk : out R (reflectArms a₀).1.finish = R.run e := by
    show out R (a₀.2.rev.map stripMirror).finish = _
    rw [hsm1, D2.start2, hch _ (hrl0.sub (finish_mem _)), D2.land, e1]
  have hT' : Times (lastPair y b) (reflectArms a₀) (firstPair y c v x) a c' d e α σ := by
    refine hT.symm hc' ?_ ?_ hmk ?_ ?_
    · show (y.map mirror).run c' = R.run d
      rw [c1, d1]
      show _ = N (up (c.run υ))
      rw [← hNG, show G (c.run υ) = x.run σ from D1.meet.symm, D1.join.meet, r1]
      show _ = mirror (down (up (y.run r)))
      rw [down_up]
    · intro s hs
      show R.run s ∉ (y.map mirror).trace
      intro hm
      have h3 : R.run s ∈ turnover '' (x.run '' Icc α σ) := by
        rw [← a3] at d3; exact d3 ▸ ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
      obtain ⟨_, ⟨q, hq, rfl⟩, hqe⟩ := h3
      rw [N6_3Fin.map_trace_of continuous_mirror] at hm
      obtain ⟨z, hz, hze⟩ := hm
      have h4 : x.run q = up z := by
        apply inj_turnover
        rw [hqe, ← hze]
        show mirror z = mirror (down (up z))
        rw [down_up]
      have h5 := D1.join.cross h1.gx.1 (u := q) ⟨hα.1.le.trans hq.1, hq.2⟩ (by
        rw [h4, trace_map_up]; exact ⟨z, hz, rfl⟩)
      rw [h5, D1.meet, hNG] at hqe
      have := hRs ⟨hd.1.le, hd.2.le.trans he.2.le⟩ ⟨hd.1.le.trans hs.1.le, hs.2.trans he.2.le⟩
        (d1.trans hqe)
      exact hs.1.ne this
    · show x.run '' Icc σ 1 = turnover '' ((y.map mirror).run '' Icc c' 1)
      rw [c3, hmu, D1.join.tail_run, r3]
    · show out x '' a.1.trace = turnover '' ((y.map mirror).run '' Icc 0 c')
      rw [c2, hmu, D1.first, r2]
  have hsS : ∀ {l : Curve}, l.Simple → (l.rev.map stripMirror).Simple := fun hl =>
    simple_univ (N14_1.simple_rev hl) sm_inj sm_cont
  have hsT : ∀ {l : Curve}, l.trace ⊆ closure half → (l.rev.map stripMirror).trace ⊆ closure half := by
    intro l hl
    rw [N6_3Fin.map_trace_of sm_cont, N14_1.trace_rev_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact sm_closure (hl hz)
  constructor
  · refine ⟨h1.gx, h1.x1, gR, oR, ob, hLs, hrl.finish, hsS D2.simple, hsT h2.sub, ?_,
      hsS hrl0.simple, hsT hrl0.sub, ?_, κ, α, σ, d, e, hT⟩
    · show (a₀.2.rev.map stripMirror).start = _
      rw [hsm0, D2.finish2, sm_zero]
    · show (a₀.1.rev.map stripMirror).start = (a₀.2.rev.map stripMirror).finish
      rw [hsm0, hsm1, D2.start2]
  · refine ⟨gR, oR, h1.gx, h1.x1, ox, hLs', ?_, hrl.simple, hrl.sub, hrl.start, D1.simple, h1.sub,
      D1.start2, c', d, e, α, σ, hT'⟩
    show (a₀.2.rev.map stripMirror).finish ∈ _
    obtain ⟨z, hz, hze⟩ := hrl0.finish
    have hz' : z < -1 := hz
    rw [hsm1, D2.start2, ← hze, sm_low hz']
    refine ⟨_, ?_, rfl⟩
    show (z + 1)⁻¹ - 1 < -1
    have := inv_lt_zero.2 (show z + 1 < 0 by linarith)
    linarith

end IGBlueprint.Lib.N15_8Fin
