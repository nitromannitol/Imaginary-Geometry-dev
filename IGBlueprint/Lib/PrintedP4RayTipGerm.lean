import IGBlueprint.Lib.PrintedP4DiskGerm
import IGBlueprint.Lib.PrintedP4DiskAgree
import IGBlueprint.Lib.PrintedP4UnionFree
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N4_1ClosedCurveMap

/-!
# Two flow lines from the tip of a line from inside share a first piece

The line `γ` and a second ray `Y` with the same past up to time `s`, both leaving their position at
time `s` as the flow line of the field (`tipGerm`), have equal first pieces after `s`, and such equal
pieces exist below every later time.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_4FinSMe

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The part of a raw curve before the parameter `c`, read on the unit interval. -/
def shorten (p : RawCurve) (c : unitInterval) : RawCurve :=
  p.comp ⟨fun w => c * w, by fun_prop⟩

/-- Curves at distance zero have initial parts at distance zero. -/
theorem split_cost {p q : RawCurve} (h : matchCost p q = 0) (x : unitInterval) (hx : 0 < (x : ℝ)) :
    ∃ y : unitInterval, matchCost (shorten p x) (shorten q y) = 0 := by
  have hn : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval,
      IGBlueprint.Lib.CurveBorel.mc p q e < 1/((n:ℝ)+1) := fun n =>
    IGBlueprint.Lib.CurveBorel.exists_mc_lt (by rw [h]; positivity)
  choose e he using hn
  obtain ⟨y, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n x)
    (fun _ => mem_univ _)
  refine ⟨y, le_antisymm ?_ (IGBlueprint.Lib.CurveBorel.matchCost_nonneg _ _)⟩
  have first : ∀ n, matchCost (shorten p x) (shorten q (e n x)) ≤ 1/((n:ℝ)+1) := by
    intro n
    have hex : 0 < (e n x : ℝ) := by
      have := (e n).strictMono (show (⊥ : unitInterval) < x from hx)
      rw [(e n).map_bot] at this
      exact this
    have le : ∀ w : unitInterval, x * w ≤ x := fun w =>
      show (x:ℝ) * w ≤ x from mul_le_of_le_one_right x.2.1 w.2.2
    set k : unitInterval → unitInterval := fun w => ⟨(e n (x * w) : ℝ) / (e n x : ℝ),
      div_nonneg (e n (x * w)).2.1 hex.le, (div_le_one hex).2 ((e n).monotone (le w))⟩ with hk
    have km : StrictMono k := fun w w' hw => by
      have hww : x * w < x * w' :=
        show (x:ℝ) * w < x * w' from mul_lt_mul_of_pos_left hw hx
      have h1 : (e n (x * w) : ℝ) < e n (x * w') := (e n).strictMono hww
      show (e n (x * w) : ℝ) / (e n x : ℝ) < (e n (x * w') : ℝ) / (e n x : ℝ)
      exact div_lt_div_of_pos_right h1 hex
    have ks : Function.Surjective k := fun z => by
      have hz : (z:ℝ) * (e n x) ∈ unitInterval :=
        ⟨mul_nonneg z.2.1 hex.le, mul_le_one₀ z.2.2 hex.le (e n x).2.2⟩
      set c := (e n).symm ⟨_, hz⟩ with hc
      have hcx : (c:ℝ) ≤ x := by
        have : c ≤ x := by
          rw [hc, OrderIso.symm_apply_le]
          exact show (z:ℝ) * (e n x) ≤ (e n x : ℝ) from mul_le_of_le_one_left hex.le z.2.2
        exact this
      refine ⟨⟨(c:ℝ) / x, div_nonneg c.2.1 hx.le, (div_le_one hx).2 hcx⟩, ?_⟩
      have e1 : x * ⟨(c:ℝ) / x, div_nonneg c.2.1 hx.le, (div_le_one hx).2 hcx⟩ = c :=
        Subtype.ext (mul_div_cancel₀ _ hx.ne')
      apply Subtype.ext
      show (e n (x * ⟨(c:ℝ) / x, _⟩) : ℝ) / (e n x : ℝ) = z
      rw [e1, hc, OrderIso.apply_symm_apply]
      exact mul_div_cancel_right₀ _ hex.ne'
    refine (IGBlueprint.Lib.CurveBorel.matchCost_le_mc _ _ (km.orderIsoOfSurjective k ks)).trans
      (IGBlueprint.Lib.CurveBorel.mc_le _ _ _ fun w => ?_)
    have e2 : e n x * k w = e n (x * w) := Subtype.ext (mul_div_cancel₀ _ hex.ne')
    show sdist (p (x * w)) (q (e n x * k w)) ≤ _
    rw [e2]
    exact (IGBlueprint.Lib.CurveBorel.le_mc p q (e n) (x * w)).trans (he n).le
  set F : C(unitInterval × unitInterval, Sph) := q.comp ⟨fun a => a.1 * a.2, by fun_prop⟩ with hF
  have eF : ∀ c, shorten q c = F.curry c := fun c => ContinuousMap.ext fun w => rfl
  have bound : ∀ n, matchCost (shorten p x) (shorten q y) ≤
      1/((φ n : ℝ)+1) + π/2 * dist (F.curry (e (φ n) x)) (F.curry y) := by
    intro n
    refine (IGBlueprint.Lib.CurveBorel.matchCost_triangle _ (shorten q (e (φ n) x)) _).trans
      (add_le_add (first _) ?_)
    rw [eF, eF]
    exact IGBlueprint.Lib.CurveBorel.matchCost_le_dist _ _
  have l1 : Tendsto (fun n => 1/((φ n : ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have l2 : Tendsto (fun n => dist (F.curry (e (φ n) x)) (F.curry y)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((F.curry.continuous.tendsto y).comp hlim)
  have := l1.add (l2.const_mul (π/2))
  rw [mul_zero, add_zero] at this
  exact ge_of_tendsto' this bound

/-- Two paths with one start which share a first piece, and stay still on no interval near the start,
share arbitrarily small ones. -/
theorem germ_small {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {s t t' m m' : ℝ}
    (hst : s < t) (hst' : s < t') (hm : s < m) (mf : Moves f s m) (hm' : s < m')
    (mg : Moves g s m') (h0 : f s = g s)
    (h : (bare f).piece s t = (bare g).piece s t') {b : ℝ} (hb : s < b) :
    ∃ u v, s < u ∧ u < b ∧ u ≤ t ∧ s < v ∧ v < b ∧ v ≤ t' ∧ (bare f).piece s u = (bare g).piece s v := by
  have c0 : matchCost (rawSeg f hf s t) (rawSeg g hg s t') = 0 := by
    apply cost_of_eq
    rw [← piece_rawSeg, ← piece_rawSeg]
    exact h
  obtain ⟨w, hw, hwne⟩ : ∃ w ∈ Icc s (min b m'), g w ≠ g s := by
    have := mg s (min b m') le_rfl (lt_min hb hm') (min_le_right _ _)
    push Not at this
    exact this
  have near : ∀ᶠ x in 𝓝 s, dist (f x) (f s) < dist (g w) (g s) :=
    (hf.tendsto s).eventually (Metric.ball_mem_nhds _ (dist_pos.2 hwne))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 near
  set u := min (min (s + δ/2) t) (min ((s+b)/2) m) with hu
  have hsu : s < u := lt_min (lt_min (by linarith) hst) (lt_min (by linarith) hm)
  have hud : u ≤ s + δ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hut : u ≤ t := (min_le_left _ _).trans (min_le_right _ _)
  have hub : u < b :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hum : u ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have hts : 0 < t - s := by linarith
  have hx0 : 0 < (u - s) / (t - s) := div_pos (by linarith) hts
  set x : unitInterval := ⟨(u - s) / (t - s), hx0.le, (div_le_one hts).2 (by linarith)⟩ with hx
  obtain ⟨y, hy⟩ := split_cost c0 x hx0
  set v := s + (t' - s) * (y:ℝ) with hv
  have hsv : s ≤ v := le_add_of_nonneg_right (mul_nonneg (by linarith) y.2.1)
  have hvt : v ≤ t' := by
    have := mul_le_of_le_one_right (show 0 ≤ t' - s by linarith) y.2.2
    linarith
  have r1 : rawSeg f hf s u = shorten (rawSeg f hf s t) x := by
    refine ContinuousMap.ext fun a => ?_
    show pt (f (s + (u - s) * (a:ℝ))) = pt (f (s + (t - s) * ((u - s) / (t - s) * (a:ℝ))))
    rw [← mul_assoc, mul_div_cancel₀ _ hts.ne']
  have r2 : rawSeg g hg s v = shorten (rawSeg g hg s t') y := by
    refine ContinuousMap.ext fun a => ?_
    show pt (g (s + (v - s) * (a:ℝ))) = pt (g (s + (t' - s) * ((y:ℝ) * (a:ℝ))))
    rw [hv]
    ring_nf
  have eq : (bare f).piece s u = (bare g).piece s v := by
    rw [piece_rawSeg f hf, piece_rawSeg g hg, r1, r2]
    exact Quot.sound hy
  have cont : ∀ (k : ℝ → ℂ), Continuous k → ∀ c : ℝ,
      Continuous fun a : ℝ => pt (k (s + (c - s) * a)) := fun k hk c =>
    OnePoint.continuous_coe.comp (hk.comp (by fun_prop))
  have tr : (fun a : ℝ => pt (g (s + (v - s) * a))) '' unitInterval =
      (fun a : ℝ => pt (f (s + (u - s) * a))) '' unitInterval := by
    rw [← IGBlueprint.Lib.N4_1.trace_ofFun_closed (cont g hg v).continuousOn,
      ← IGBlueprint.Lib.N4_1.trace_ofFun_closed (cont f hf u).continuousOn]
    exact (congrArg Curve.trace eq).symm
  have inU : ∀ a ∈ unitInterval, s + (u - s) * a ∈ Icc s u := fun a ha => by
    have h1 := mul_nonneg (show 0 ≤ u - s by linarith) ha.1
    have h2 := mul_le_of_le_one_right (show 0 ≤ u - s by linarith) ha.2
    exact ⟨by linarith, by linarith⟩
  have hvw : v < w := by
    by_contra hc
    push Not at hc
    have hsw : s < w := lt_of_le_of_ne hw.1 fun e => hwne (by rw [← e])
    have hsv' : 0 < v - s := by linarith
    have mem : pt (g w) ∈ (fun a : ℝ => pt (g (s + (v - s) * a))) '' unitInterval := by
      refine ⟨(w - s) / (v - s), ⟨div_nonneg (by linarith) hsv'.le,
        (div_le_one hsv').2 (by linarith)⟩, ?_⟩
      show pt (g (s + (v - s) * ((w - s) / (v - s)))) = pt (g w)
      rw [mul_div_cancel₀ _ hsv'.ne']
      congr 2
      ring
    rw [tr] at mem
    obtain ⟨a, ha, hae⟩ := mem
    have hfw : f (s + (u - s) * a) = g w := OnePoint.coe_injective hae
    have hm2 := inU a ha
    have : dist (f (s + (u - s) * a)) (f s) < dist (g w) (g s) := by
      refine hball ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hm2.1])]
      linarith [hm2.2]
    rw [hfw, h0] at this
    exact lt_irrefl _ this
  have hsv' : s < v := by
    refine lt_of_le_of_ne hsv fun e => mf s u le_rfl hsu hum fun z hz => ?_
    have hus : 0 < u - s := by linarith
    have mem : pt (f z) ∈ (fun a : ℝ => pt (f (s + (u - s) * a))) '' unitInterval := by
      refine ⟨(z - s) / (u - s), ⟨div_nonneg (by linarith [hz.1]) hus.le,
        (div_le_one hus).2 (by linarith [hz.2])⟩, ?_⟩
      show pt (f (s + (u - s) * ((z - s) / (u - s)))) = pt (f z)
      rw [mul_div_cancel₀ _ hus.ne']
      congr 2
      ring
    rw [← tr] at mem
    obtain ⟨a, -, hae⟩ := mem
    have : g (s + (v - s) * a) = f z := OnePoint.coe_injective hae
    rw [← this, ← e, sub_self, zero_mul, add_zero, h0]
  exact ⟨u, v, hsu, hub, hut, hsv', lt_of_lt_of_le hvw (hw.2.trans (min_le_left _ _)), hvt, eq⟩

/-- **The line and a second ray from its tip have equal first pieces below every later time.** -/
theorem ray_tip_germ {k θ : ℝ} {z : ℂ} {h : HField} {T Z : Set ℂ} {γ Y : Ray} {s : ℝ}
    (hF : IGBlueprint.Lib.N28_2Fin.Fine (around hWin z) γ)
    (hγ : Rg (.flow k 0 0) (around hWin z) γ) (hY : Rg (.flow k 0 0) (around hWin z) Y)
    (past : ∀ v ≤ s, Ray.atClock (around hWin z) Y v = Ray.atClock (around hWin z) γ v)
    (g : tipGerm z γ k θ h T Z s) (g' : tipGerm z Y k θ h T Z s)
    {m m' : ℝ} (hm : s < m) (mB : Moves (Passage.ray hWin z γ k θ).pos s m)
    (hm' : s < m') (mC : Moves (Passage.ray hWin z Y k θ).pos s m') :
    ∀ b, s < b → ∃ u v, s < u ∧ u < b ∧ s < v ∧ v < b ∧
      (Passage.ray hWin z Y k θ).piece s u = (Passage.ray hWin z γ k θ).piece s v := by
  intro b hb
  set V := around hWin z with hV
  set p : Seed := .flow k 0 0 with hp
  have hR : ∀ j : ℕ, 4 ≤ j → 0 < (1/2 : ℝ)^j ∧ 8*(1/2 : ℝ)^j < 1 := fun j hj => by
    refine ⟨by positivity, ?_⟩
    have : (1/2 : ℝ)^j ≤ (1/2)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    norm_num at this ⊢; linarith
  unfold tipGerm at g g'
  obtain ⟨j, hj, h1, h2⟩ := ((eventually_ge_atTop 4).and (g.and g')).exists
  obtain ⟨hR0, hR1⟩ := hR j hj
  obtain ⟨hov, -, -, -, t', ht's, hfree', htime', hcut'⟩ := h1
  obtain ⟨-, -, -, -, t, hts, hfree, htime, hcut⟩ := h2
  have he : Ray.atClock V Y s = Ray.atClock V γ s := past s le_rfl
  rw [← hV, ← hp] at hov htime' hcut' htime hcut
  rw [he] at htime hcut
  set e := Ray.atClock V γ s with hedef
  have hl' : Ray.live V γ t' := (hfree' t' ⟨ht's.le, le_rfl⟩).1
  have hl : Ray.live V Y t := (hfree t ⟨hts.le, le_rfl⟩).1
  set a := Ray.atClock V γ t' with ha
  set a' := Ray.atClock V Y t with ha'
  obtain ⟨sp, c1, c2, c3⟩ := cap_facts hγ ht's.le hl'
  obtain ⟨sp', d1, d2, d3⟩ := cap_facts hY hts.le hl
  rw [← ha, ← hedef] at sp
  rw [← ha] at c1 c2 c3
  rw [← ha', he] at sp'
  rw [← ha'] at d1 d2 d3
  have hoa : a.tipChart p s ((1/2 : ℝ)^j) = e.tipChart p s ((1/2 : ℝ)^j) := tipChart_congr sp _ _
  have hoa' : a'.tipChart p s ((1/2 : ℝ)^j) = e.tipChart p s ((1/2 : ℝ)^j) := tipChart_congr sp' _ _
  set o := e.tipChart p s ((1/2 : ℝ)^j) with hodef
  have hz : 0 < o.z.im := lt_trans (by positivity) hov.2.2.1
  have hra : Rr a s := rr_clock hγ ht's.le hl'
  have hra' : Rr a' s := rr_clock hY hts.le hl
  have pa := (exit_tip hra p hR0 hR1).2.2.2
  have pa' := (exit_tip hra' p hR0 hR1).2.2.2
  rw [hoa] at pa
  rw [hoa'] at pa'
  have A := portion_of_cap (a := a) (s := s) (t := t') (o := o) hz ht's.le htime' c1 pa
    (IGBlueprint.Lib.N27_1.MapBack.tip_norm_le_one hra.valid rfl) c2 c3
  have A' := portion_of_cap (a := a') (s := s) (t := t) (o := o) hz hts.le htime d1 pa'
    (IGBlueprint.Lib.N27_1.MapBack.tip_norm_le_one hra'.valid rfl) d2 d3
  have hi : a'.inv s = a.inv s := IGBlueprint.Lib.N27_1.TipRead.inv_congr
    (sp'.η.trans sp.η.symm)
  have key : a'.portion s t = a.portion s t' := by
    rw [← A, ← A', hi, hcut, hcut']
  -- the two clocks read whole paths
  have wγ := IGBlueprint.Lib.N28_2Fin.walks_of_rg hγ
  have wY := IGBlueprint.Lib.N28_2Fin.walks_of_rg hY
  have read : ∀ (γ : Ray), Rg p V γ → IGBlueprint.Lib.N25_6Fin.Walks V γ → ∀ t : ℝ, Ray.live V γ t →
      Continuous (Ray.atClock V γ t).η ∧
        ∀ v ≤ t, (Ray.atClock V γ t).η v = IGBlueprint.Lib.N25_6Fin.posAt V γ v := by
    intro γ hr w t ht
    set k₀ := sInf {n | t ≤ Ray.endTime V γ n} with hk
    have htk : t ≤ Ray.endTime V γ k₀ := Rg.clock_le ht
    have e1 : (Ray.atClock V γ t).η = (γ k₀).η ∘ min t := rfl
    refine ⟨?_, fun v hv => ?_⟩
    · rw [e1]
      exact (w.continuous_η k₀).comp (continuous_const.min continuous_id)
    · rw [e1, (w.read (n := k₀) (hv.trans htk)).2]
      show (γ k₀).η (min t v) = (γ k₀).η v
      rw [min_eq_right hv]
  obtain ⟨ac, ar⟩ := read γ hγ wγ t' hl'
  obtain ⟨ac', ar'⟩ := read Y hY wY t hl
  rw [← ha] at ac ar
  rw [← ha'] at ac' ar'
  set f : ℝ → ℂ := fun v => a'.η v + z with hf
  set q : ℝ → ℂ := fun v => a.η v + z with hq
  have fc : Continuous f := ac'.add continuous_const
  have qc : Continuous q := ac.add continuous_const
  have posB : ∀ v ∈ Icc s t', (Passage.ray hWin z γ k θ).pos v = q v := by
    intro v hv
    have hlv : v ∈ IGBlueprint.Lib.N25_6Fin.Alive V γ := (hfree' v hv).1
    have := hF.pos_eq (p := p) (θ := θ) (j := 0) hlv
    refine this.trans ?_
    simp only [hq, ar v hv.2, ← hV]
  have mem : ∀ (b : PlaneRay) (t : ℝ), Continuous b.η → s ≤ t → ∀ x ∈ unitInterval,
      s + (t - s) * x ∈ Icc s t := by
    intro _ t _ hst x hx
    have h1 := mul_nonneg (sub_nonneg.2 hst) hx.1
    have h2 := mul_le_of_le_one_right (sub_nonneg.2 hst) hx.2
    exact ⟨by linarith, by linarith⟩
  have pc : ∀ (b : PlaneRay) (t : ℝ), Continuous b.η →
      Continuous fun u : ℝ => pt (b.η (s + (t - s) * u)) := fun b t h =>
    OnePoint.continuous_coe.comp (h.comp (by fun_prop))
  have posC : ∀ v ∈ Icc s t, (Passage.ray hWin z Y k θ).pos v = f v := by
    intro v hv
    have hlv : Ray.live V Y v := (hfree v hv).1
    have hne : IGBlueprint.Lib.N25_6Fin.posAt V Y v ≠ 0 := by
      have tr : (fun u : ℝ => pt (a'.η (s + (t - s) * u))) '' unitInterval =
          (fun u : ℝ => pt (a.η (s + (t' - s) * u))) '' unitInterval := by
        rw [← IGBlueprint.Lib.N4_1.trace_ofFun_closed (pc a' t ac').continuousOn,
          ← IGBlueprint.Lib.N4_1.trace_ofFun_closed (pc a t' ac).continuousOn]
        exact congrArg Curve.trace key
      have hd : 0 < t - s := by linarith
      have hx : (v - s) / (t - s) ∈ unitInterval :=
        ⟨div_nonneg (by linarith [hv.1]) hd.le, (div_le_one hd).2 (by linarith [hv.2])⟩
      have hv' : s + (t - s) * ((v - s) / (t - s)) = v := by
        rw [mul_div_cancel₀ _ hd.ne']; ring
      have : pt (a'.η v) ∈ (fun u : ℝ => pt (a.η (s + (t' - s) * u))) '' unitInterval := by
        rw [← tr]
        exact ⟨_, hx, by simp only [hv']⟩
      obtain ⟨x, hx', hxe⟩ := this
      have hm := mem a t' ac ht's.le x hx'
      have hxe' : a.η (s + (t' - s) * x) = a'.η v := OnePoint.coe_injective hxe
      rw [← ar' v hv.2, ← hxe', ar _ hm.2]
      exact hF.ne_zero (hfree' _ hm).1
    show Complex.exp (deck 0 (Ray.logPath V Y v)) + z = a'.η v + z
    rw [IGBlueprint.Lib.N29_1.exp_deck, wY.exp_logPath hlv hne, ar' v hv.2]
  have eC : ∀ u ∈ Icc s t, (Passage.ray hWin z Y k θ).piece s u = (bare f).piece s u := by
    intro u hu
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun x hx => ?_
    have h1 := mem a' u ac' hu.1 x hx
    exact congrArg pt (posC _ ⟨h1.1, h1.2.trans hu.2⟩)
  have eB : ∀ u ∈ Icc s t', (Passage.ray hWin z γ k θ).piece s u = (bare q).piece s u := by
    intro u hu
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun x hx => ?_
    have h1 := mem a u ac hu.1 x hx
    exact congrArg pt (posB _ ⟨h1.1, h1.2.trans hu.2⟩)
  have move : ∀ (B : Passage) (g : ℝ → ℂ) (t m : ℝ), (∀ v ∈ Icc s t, B.pos v = g v) →
      Moves B.pos s m → Moves g s (min m t) := by
    intro B g t m e mv x y hx hxy hy hc
    have hym := hy.trans (min_le_left _ _)
    have hyt := hy.trans (min_le_right _ _)
    refine mv x y hx hxy hym fun w hw => ?_
    rw [e w ⟨hx.trans hw.1, hw.2.trans hyt⟩, e x ⟨hx, hxy.le.trans hyt⟩]
    exact hc w hw
  have mf : Moves f s (min m' t) := move _ f t m' posC mC
  have mq : Moves q s (min m t') := move _ q t' m posB mB
  have start : f s = q s := by
    show a'.η s + z = a.η s + z
    rw [show a'.η s = a.η s from (sp'.η.trans sp.η.symm) (le_refl s)]
  have whole : (bare f).piece s t = (bare q).piece s t' := by
    have tr : ∀ (b : PlaneRay) (t : ℝ), Continuous b.η →
        (b.portion s t).map (translate z) = (bare fun v => b.η v + z).piece s t := by
      intro b t h
      refine (IGBlueprint.Lib.N77_4Stubs.map_ofFun (pc b t h).continuousOn
        (IGBlueprint.Lib.N30_2Trace.continuous_translate z).continuousOn).trans ?_
      exact IGBlueprint.Lib.N1_2.ofFun_congr fun x _ => rfl
    rw [← tr a' t ac', ← tr a t' ac, key]
  obtain ⟨u, v, hu, hub, hut, hv, hvb, hvt, e⟩ := germ_small fc qc hts ht's (lt_min hm' hts) mf (lt_min hm ht's) mq
    start whole hb
  refine ⟨u, v, hu, hub, hv, hvb, ?_⟩
  rw [eC u ⟨hu.le, hut⟩, eB v ⟨hv.le, hvt⟩]
  exact e

end IGBlueprint.PrintedIV
