import IGBlueprint.Lib.N11_4SdjThn
import IGBlueprint.Lib.N9_4FinBuf

/-!
# Node 11.4: `WallStep`

`wallStep`: near an end with positive value the first walk contains no interval of the wall, near an end with negative value the second
walk contains none. So `JoinPart` for both walks needs only `ShortStep` (`joinPart_short`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht Rim rim_cases rim_real rim_sub)
open IGBlueprint.Lib.N10_7Fin (sgn abs_sgn Dsk)
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj near_iff)

/-- Beyond the jumps the wall has the value of the end. -/
theorem val_near {P : Profile} (hp : P.valid) {d : ℝ} (hd : P.clearEnds d) {e : End} {s : Side} {t : ℝ} (ht : 0 < t)
    (h : bp s t ∈ e.near d) : (P.wall s).val t = e.wallValue (P.wall s) := by
  have hl : level (bp s t) = Real.log t := by
    show Real.log ‖((s.sign * t : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sgn, abs_of_pos ht]
  have hne : bp s t ≠ pt 0 := fun h1 => by
    rw [← realPt_zero] at h1
    exact ht.ne' ((mul_eq_zero.1 (N7_3Fin.realPt_inj h1)).resolve_left (sign_ne _))
  have hpos := (hp.1 s).2
  have key : d < e.sign * Real.log t := by
    rcases near_iff.1 h with h1 | ⟨-, -, h1⟩
    · cases e
      · exact absurd h1 hne
      · exact absurd h1 (OnePoint.coe_ne_infty _)
    · rwa [hl] at h1
  cases e
  · show _ = (P.wall s).bottom
    unfold Wall.val
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    refine ite_eq_right (not_le.2 ((Real.log_lt_log_iff ht (hpos i)).1 ?_))
    have h1 := (abs_lt.1 (hd.2 s i)).1
    have h2 : d < -1 * Real.log t := key
    linarith
  · show _ = (P.wall s).top
    unfold Wall.val Wall.top
    congr 1
    refine Finset.sum_congr rfl fun i _ => ite_eq_left ((Real.log_le_log_iff (hpos i) ht).1 ?_)
    have h1 := (abs_lt.1 (hd.2 s i)).2
    have h2 : d < 1 * Real.log t := key
    linarith

/-- An interval of the wall near an end, in the image of a set at a bank. -/
theorem wall_part {D : SphereMap} (hD : Cht D) {s : Side} {K : Set Sph} (hK : K ⊆ closure half)
    (ho : Disjoint K s.opp.physicalRay) (hR : ∀ q ∈ Rim s, D q ∈ Rim s) {e : End} {d : ℝ} {c : Curve} (hc : c.trace ⊆ D '' K)
    (hn : ¬ ThinAt e d c) : ∃ x y : ℝ, 0 < x ∧ x < y ∧ ∀ t ∈ Icc x y, bp s t ∈ e.near d ∧ bp s t ∈ c.trace := by
  unfold ThinAt at hn
  push Not at hn
  obtain ⟨x, y, hxy, h1, h2⟩ := hn
  have h3 : ∀ z ∈ Icc x y, 0 ≤ s.sign * z := fun z hz => by
    obtain ⟨q, hq, e⟩ := hc (h2 z hz)
    have hr : q ∈ Rim s := by
      rcases _root_.IGBlueprint.Lib.N11_1FinSta.closed_cases (hK hq) with h4 | h4 | ⟨v, h4⟩
      · exact absurd (e ▸ hD.up h4) (realPt_not_half z)
      · exact Or.inr (Or.inl h4)
      · rw [h4]
        exact rim_real (not_lt.1 fun h5 => disjoint_left.1 ho (h4 ▸ hq) (mem_opp.2 h5))
    rcases rim_cases (e ▸ hR q hr) with h4 | ⟨v, h4, h5⟩
    · exact absurd h4 (OnePoint.coe_ne_infty _)
    · rwa [N7_3Fin.realPt_inj h5]
  have hx := h3 x ⟨le_rfl, hxy.le⟩
  have hy := h3 y ⟨hxy.le, le_rfl⟩
  cases s
  · have hy' : y ≤ 0 := by simpa [Side.sign] using hy
    refine ⟨-((x + y) / 2), -x, by linarith, by linarith, fun t ht => ?_⟩
    have h4 : -t ∈ Icc x y := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e4 : bp .left t = realPt (-t) := by simp [bp, Side.sign]
    rw [e4]
    exact ⟨h1 ⟨_, h4, rfl⟩, h2 _ h4⟩
  · have hx' : 0 ≤ x := by simpa [Side.sign] using hx
    refine ⟨(x + y) / 2, y, by linarith, by linarith, fun t ht => ?_⟩
    have h4 : t ∈ Icc x y := ⟨by linarith [ht.1], ht.2⟩
    have e4 : bp .right t = realPt t := by simp [bp, Side.sign]
    rw [e4]
    exact ⟨h1 ⟨_, h4, rfl⟩, h2 _ h4⟩

/-- **The two paths of a good pass beside a middle.** -/
theorem thin_pair {P : Profile} (hp : P.valid) {d : ℝ} (hd : P.clearEnds d) {s : Side} {x : Curve} (hx : Middle x) {p : Pass}
    (hs : p.side = s) (hu : p.data = (P.wall s).inSide (incident x s.sign)) (hg : p.good) (hd' : p.down.good) (e : End) :
    (0 < e.wallValue (P.wall s) → ThinAt e d (p.arc.map (incident x s.sign).chart)) ∧
    (e.wallValue (P.wall s) < 0 → ThinAt e d (p.downArc.map (incident x s.sign).chart)) := by
  subst hs
  obtain ⟨T, hT, hw⟩ := N10_7Fin.exists_disk hx p.side
  rw [hw _ (hp.1 _)] at hu
  set D := (incident x p.side.sign).chart with hDd
  have hS := side1_of hg
  have hS' := side1_of hd'
  have hR : ∀ q ∈ Rim p.side, D q ∈ Rim p.side := fun q hq => by
    rcases rim_cases hq with rfl | ⟨v, hv, rfl⟩
    · exact Or.inr (Or.inl hT.inf)
    · have h1 := (hT.of hv).2
      rw [sgn] at h1
      rw [h1]
      exact rim_real (by rw [sgn]; exact (hT.of hv).1)
  have T1 : ∀ {a b : ℝ}, 0 < a → a < b → 0 < T a ∧ T a < T b := fun ha hab => ⟨by rw [← hT.t0]; exact T.lt_iff_lt.2 ha, T.lt_iff_lt.2 hab⟩
  -- an interval, moved to the chart of the pass
  have mv : ∀ {c : Curve} {a b : ℝ}, c.trace ⊆ closure half → 0 < a → (∀ t ∈ Icc a b, bp p.side t ∈ (c.map D).trace) →
      ∀ t ∈ Icc (T a) (T b), bp p.side t ∈ c.trace := fun {c a b} hc ha h t ht => by
    have h1 : T.symm t ∈ Icc a b := ⟨T.le_symm_apply.2 ht.1, T.symm_apply_le.2 ht.2⟩
    have h2 := h _ h1
    rw [N19_2.trace_map_eq hc hT.cht.cont] at h2
    obtain ⟨q, hq, e⟩ := h2
    have h3 := hT.bank _ (ha.le.trans h1.1)
    rw [T.apply_symm_apply] at h3
    have e' : q = bp p.side t := hT.cht.inj (hc hq) (realPt_mem _) (e.trans h3.symm)
    exact e' ▸ hq
  have vl : ∀ {a b t : ℝ}, 0 < a → (∀ t ∈ Icc a b, bp p.side t ∈ e.near d) → t ∈ Icc (T a) (T b) →
      p.data.val t = e.wallValue (P.wall p.side) := fun {a b t} ha h ht => by
    have h1 : T.symm t ∈ Icc a b := ⟨T.le_symm_apply.2 ht.1, T.symm_apply_le.2 ht.2⟩
    rw [hu, ← val_near hp hd (ha.trans_le h1.1) (h _ h1), ← N8_1Fin.mvU_val T _ (T.symm t), T.apply_symm_apply]
  have hc1 : p.arc.trace ⊆ closure half := hS.walk.sub
  have hc2 : p.downArc.trace ⊆ closure half := by
    rw [down_trace hg hd']
    exact image_subset_iff.2 fun q hq => (dch_cht hg).maps (hS'.walk.sub hq)
  constructor
  · intro h0
    by_contra hn
    obtain ⟨a, b, ha, hab, h1⟩ := wall_part hT.cht hc1 hS.walk.off hR (N19_2.trace_map_eq hc1 hT.cht.cont).subset hn
    obtain ⟨t, ht, h2⟩ := up_wall hg (T1 ha hab).1 (T1 ha hab).2 (mv hc1 ha fun t ht => (h1 t ht).2)
    rw [vl ha (fun t ht => (h1 t ht).1) ht] at h2
    linarith
  · intro h0
    by_contra hn
    -- the second path is off the middle
    have off : Disjoint p.downArc.trace p.side.opp.physicalRay := by
      refine disjoint_left.2 ?_
      rintro _ h1 ⟨z, hz, rfl⟩
      obtain ⟨q, q1, -, q2⟩ := down_rim hg hd' h1
      refine disjoint_left.1 hS.walk.off ?_ ⟨z, hz, rfl⟩
      rw [← q2, ← N10_7Fin.side_image hS]
      exact ⟨_, N9_3Fin.exchange_rim q1, rfl⟩
    obtain ⟨a, b, ha, hab, h1⟩ := wall_part hT.cht hc2 off hR (N19_2.trace_map_eq hc2 hT.cht.cont).subset hn
    obtain ⟨t, ht, h2⟩ := down_wall hg hd' (T1 ha hab).1 (T1 ha hab).2 (mv hc2 ha fun t ht => (h1 t ht).2)
    rw [vl ha (fun t ht => (h1 t ht).1) ht] at h2
    linarith

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem meas_wmap {D : SphereMap} (h : ContinuousOn D (closure half)) : Measurable (N9_4Fin.wmap D) := (N9_4Fin.wmap_cont h).measurable

end

/-- **`WallStep` holds.** -/
theorem wallStep : WallStep := by
  intro k hk P hp h1 s x hx d hd
  have cE := N11_4.countable_end
  have e1 : P.sideKernel k s x = bufferedWalks k s (P.wall s) x := ite_eq_left (Or.inl h1)
  set D := (incident x s.sign).chart with hD
  set u := (P.wall s).inSide (incident x s.sign) with hu
  have huv : u.valid := N9_4Fin.inSide_valid hx (hp.1 s)
  have hB : N8_1Fin.Base k s u := N8_1Fin.base_of (fun k s u hk hu => N7_3.n7_3_strict k s u hk hu) hk huv
  have hDc : ContinuousOn D (closure half) := (N10_7Fin.exists_disk hx s).elim fun T h => h.1.cht.cont
  have h73 := (N7_3.n7_3_strict k s u hk huv).2.2.1
  set S : Set WalkPair := ⋂ e : End, ({y | 0 < e.wallValue (P.wall s) → ThinAt e d y.1} ∩ {y | e.wallValue (P.wall s) < 0 → ThinAt e d y.2}) with hS
  have mS : MeasurableSet S := MeasurableSet.iInter fun e =>
    (N11_4.measurableSet_imp _ (measurable_fst (meas_thin e d))).inter (N11_4.measurableSet_imp _ (measurable_snd (meas_thin e d)))
  have mw := meas_wmap hDc
  have key : ∀ᵐ y ∂P.sideKernel k s x, y ∈ S := by
    rw [e1, N9_4Fin.buf_eq hB]
    refine (ae_map_iff (p := (· ∈ S)) mw.aemeasurable mS).2 ((ae_map_iff (p := fun ab => N9_4Fin.wmap D ab ∈ S)
      (N8_1Fin.dbl_of hB).meas (mw mS)).2 ?_)
    filter_upwards [h73] with h hh
    have g1 : (upPass k s u h).good := hh.1
    have g2 : (upPass k s u h).down.good := hh.2.1
    have c1 : (upPass k s u h).arc.trace ⊆ closure half := (side1_of g1).walk.sub
    have c2 : (upPass k s u h).downArc.trace ⊆ closure half := by
      rw [down_trace g1 g2]
      exact image_subset_iff.2 fun q hq => (dch_cht g1).maps ((side1_of g2).walk.sub hq)
    have e2 : N9_4Fin.wmap D (bothPasses k s u h) = ((upPass k s u h).arc.map D, (upPass k s u h).downArc.map D) :=
      Prod.ext (N9_4Fin.map_fold c1) (N9_4Fin.map_fold c2)
    rw [e2]
    exact mem_iInter.2 fun e => thin_pair (p := upPass k s u h) hp hd hx rfl rfl g1 g2 e
  filter_upwards [key] with y hy e
  exact ⟨(mem_iInter.1 hy e).1, fun h _ => (mem_iInter.1 hy e).2 h⟩

/-- **`JoinPart` for both walks**, from `ShortStep` alone. -/
theorem joinPart_short (h : ShortStep) (i : Bool) (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) :
    N11_4Sde.JoinPart N11_4Gek.AdmUsedK i k p := joinPart_of h wallStep i k p hk hp hw

end IGBlueprint.Lib.N11_4Sdj

end
