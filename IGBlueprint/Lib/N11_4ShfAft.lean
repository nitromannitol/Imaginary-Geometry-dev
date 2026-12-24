import IGBlueprint.Lib.N11_4ShfStg
import IGBlueprint.Lib.N11_4ShfNic
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N7_4FinAJ
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N11_4RokTip
import IGBlueprint.Lib.N11_3FinMkv

/-! # Node 11.4, `WholeStep`: the rest of a stroke after a given beginning

`Beg v b`: `b` is the simple path of a good stage of the word `v`. `Beg.free`: a point of the line off `b` in the chart after `b` comes from a point on the same side,
with the same value of the word. `cls_after`: the class of words of a pass is kept. `fresh_whole`: **the path of a whole stroke of the word after `b`, put after `b`,
is a nice path up to its first dead point.** -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdg (dead)
open IGBlueprint.Lib.N11_4Sqc (Nice fine_of_nice)
open IGBlueprint.Lib.StrongMarkov (GoodSt wordM segWord segChart)

local notation "I" => unitInterval

variable {v : Word} {b Y : Curve} {t : Side} {k : ℝ}

/-- `b` is the simple path of a good stage of the word. -/
structure Beg (v : Word) (b : Curve) : Prop where
  ord : v.ordered
  simple : b.Simple
  stage : ∃ (a : Stage) (T : ℝ≥0), a ∈ GoodSt ∧ 0 < T ∧ b = a.segment T

namespace Beg

theorem nice (h : Beg v b) : Nice b := by
  obtain ⟨a, T, ha, hT, rfl⟩ := h.stage
  exact nice_good ha hT h.simple

/-- A regular stage with this path; word and chart after `b` are read from it. -/
theorem reg (h : Beg v b) : ∃ (a : Stage) (T : ℝ≥0), N42_1Fin.Reg v a ∧ 0 < T ∧ (T : ℝ≥0∞) ≤ a.life ∧ a.segment T = b ∧ a.reword v T = segWord v b ∧
    EqOn (segChart b) (a.zipChart T) (closure half) := by
  obtain ⟨a₁, T₁, h1, h2, h3, h4⟩ := fine_of_nice h.ord h.nice
  obtain ⟨a, T, -, hR, hT, hle, e⟩ := N11_4Ssn.reg_of h.ord h1 h2 h3.ge (h4 ▸ h.simple)
  rw [← h4] at e
  obtain ⟨c, hc, -, -, e2, e3, e4⟩ := hR.exists_fine hT hle
  have hb : c.segment T = b := e3.trans e
  refine ⟨a, T, hR, hT, hle, e, ?_, ?_⟩
  · rw [← e4, StrongMarkov.reword_eq_segWord v hc.good (N11_3Fin.wordM_of_fine hc) hT, hb]
  · rw [← e2, ← hb]; exact StrongMarkov.segChart_spec hc.good hT

theorem chart (h : Beg v b) : ∃ U, IsComp (half \ b.trace) U ∧ ChordChart (segChart b) U b.finish pole := by
  obtain ⟨a, T, ha, hT, rfl⟩ := h.stage
  exact StrongMarkov.segChart_chord ha hT

/-- **A point of the line off `b`.** -/
theorem free (h : Beg v b) {s : Side} {u : ℝ} (hu : u ∈ s.ray) (hb : segChart b (realPt u) ∉ b.trace) :
    ∃ y ∈ s.ray, segChart b (realPt u) = realPt y ∧ (segWord v b).cum s |u| = v.cum s |y| := by
  obtain ⟨a, T, hR, hT, hle, e, ew, ec⟩ := h.reg
  rw [ec (N7_3Fin.realPt_mem u)] at hb ⊢
  obtain ⟨y, h1, h2, h3, -⟩ := N11_4Ssn.free h.ord hR hT hle hu (e ▸ hb)
  exact ⟨y, h1, h2, ew ▸ h3⟩

/-- At a point of the line on `b` inside the half plane the word is `0`. -/
theorem inner (h : Beg v b) {s : Side} {u : ℝ} (hu : u ∈ s.ray) (hb : segChart b (realPt u) ∈ half) : (segWord v b).cum s |u| = 0 := by
  obtain ⟨a, T, hR, hT, hle, e, ew, ec⟩ := h.reg
  rw [ec (N7_3Fin.realPt_mem u)] at hb
  rw [← ew]
  exact (N11_4Ssn.reads2 h.ord hR hT hle s hu).2 hb

end Beg

theorem abs_ray {s : Side} {u : ℝ} (hu : u ∈ s.ray) : |u| = s.sign * u := by
  have h9 : 0 < s.sign * u := hu
  cases s
  · have e : Side.left.sign = -1 := rfl
    rw [e, neg_one_mul] at h9 ⊢
    exact abs_of_neg (by linarith)
  · have e : Side.right.sign = 1 := rfl
    rw [e, one_mul] at h9 ⊢
    exact abs_of_pos h9

theorem ss (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]

theorem dead_iff {s : Side} {u : ℝ} (hu : u ∈ s.ray) (hc : v.cum s |u| ≤ -2) : realPt u ∈ dead s v :=
  ⟨|u|, abs_pos.2 fun h0 => by subst h0; exact absurd (show 0 < s.sign * 0 from hu) (by simp), hc, by rw [abs_ray hu, ss]⟩

/-- **The words of a pass keep their class** after the beginning of a stroke. -/
theorem cls_after (hk : ordinary k) (h : Beg v b) (hc : Cls k t v) (ho : (segWord v b).ordered) : Cls k t (segWord v b) := by
  refine ⟨ho, fun r hr => ?_⟩
  obtain ⟨U, -, hU⟩ := h.chart
  set s := t.opp with hs
  -- there is a point just beyond which is not on `b`, or is inside
  have h1 := N11_4Rok.cum_right (segWord v b) s r
  obtain ⟨e, he, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have he : r < e := he
  have key : ∃ q ∈ Ioo r e, segChart b (realPt (s.sign * q)) ∉ b.trace ∨ segChart b (realPt (s.sign * q)) ∈ half := by
    by_contra hn
    push Not at hn
    have cont : Continuous fun q : ℝ => segChart b (realPt (s.sign * q)) :=
      hU.1.2.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))) fun q => realPt_mem _
    have h3 : ((fun q : ℝ => segChart b (realPt (s.sign * q))) '' Ioo r e).Subsingleton :=
      N11_4Ssn.no_run h.nice (isPreconnected_Ioo.image _ cont.continuousOn) (by rintro _ ⟨q, hq, rfl⟩; exact (hn q hq).1)
        (disjoint_left.2 (by rintro _ ⟨q, hq, rfl⟩; exact (hn q hq).2))
    obtain ⟨m, m1, m2⟩ := exists_between he
    have h4 : ∀ q ∈ Ioo r e, segChart b (realPt (s.sign * q)) = segChart b (realPt (s.sign * m)) := fun q hq =>
      h3 (mem_image_of_mem _ hq) (mem_image_of_mem _ ⟨m1, m2⟩)
    cases hh : s
    · rw [hh] at h4
      refine N77_3Fin.Sup.ext_const hU.1 (neg_lt_neg he) (segChart b (realPt (Side.left.sign * m))) fun q hq => ?_
      have := h4 (-q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
      simpa [Side.sign] using this
    · rw [hh] at h4
      refine N77_3Fin.Sup.ext_const hU.1 he (segChart b (realPt (Side.right.sign * m))) fun q hq => ?_
      have := h4 q hq
      simpa [Side.sign] using this
  obtain ⟨q, hq, hq'⟩ := key
  have hq0 : 0 < q := hr.trans_lt hq.1
  have hray : s.sign * q ∈ s.ray := by show 0 < s.sign * (s.sign * q); rw [ss]; exact hq0
  have eabs : |s.sign * q| = q := by rw [abs_ray hray, ss]
  have e1 : (segWord v b).cum s r = (segWord v b).cum s |s.sign * q| := by rw [eabs]; exact (h2 hq).symm
  rw [e1]
  rcases hq' with h5 | h5
  · obtain ⟨y, -, -, e3⟩ := h.free hray h5
    rw [e3]; exact hc.2 _ (abs_nonneg _)
  · rw [h.inner hray h5]; exact N7_4Fin.avoid_np hk

/-- **The rest of a whole stroke gives a whole stroke** (with `whole_of_nice`). -/
theorem fresh_whole (h : Beg v b) (hoff : Disjoint b.trace t.opp.physicalRay) (hlive : Disjoint b.trace (dead t v)) (hY : Nice Y)
    (hYo : Disjoint Y.trace t.opp.physicalRay) (hYd : Y.finish ∈ dead t (segWord v b)) (hYf : Y.trace ∩ dead t (segWord v b) ⊆ {Y.finish})
    (hi : InjOn (fun u => segChart b (Y.run u)) I) (hd : ∀ u ∈ I, segChart b (Y.run u) ∈ b.trace → u = 0)
    (hn : ∀ u ∈ I, segChart b (Y.run u) ≠ pole) :
    let Q := b.join (Y.map (segChart b))
    Nice Q ∧ Disjoint Q.trace t.opp.physicalRay ∧ Q.finish ∈ dead t v ∧ Q.trace ∩ dead t v ⊆ {Q.finish} := by
  intro Q
  obtain ⟨U, hU, hC⟩ := h.chart
  have hQ := nice_join h.nice hY hU hC hi hd hn
  have hUh : U ⊆ half := by
    obtain ⟨z, -, rfl⟩ := hU
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hcY : ContinuousOn (fun u => segChart b (Y.run u)) I := hC.1.2.comp (N17_2Window.continuous_run Y).continuousOn (run_half hY)
  have hends := N5_2.trace_ofFun hcY
  have hfs := (N17_3Fin.clocked_fun hcY).choose_spec.ends
  have ej : b.finish = (Y.map (segChart b)).start := by
    rw [show (Y.map (segChart b)).start = segChart b (Y.run 0) from hfs.1, show Y.run 0 = pt 0 from hY.start, hC.2.1]
  have etr : (b.join (Y.map (segChart b))).trace = b.trace ∪ (fun u => segChart b (Y.run u)) '' I := (trace_join ej).trans (congrArg _ hends)
  have ef : (b.join (Y.map (segChart b))).finish = segChart b Y.finish := (N1_1.join_finish _ _ ej).trans hfs.2
  -- a point of `Y` which lies on the line in the chart after `b`
  have key : ∀ u ∈ I, ∀ (s : Side) (x : ℝ), x ∈ s.ray → segChart b (Y.run u) = realPt x → segChart b (Y.run u) ∉ b.trace →
      ∃ q ∈ s.ray, Y.run u = realPt q ∧ (segWord v b).cum s |q| = v.cum s |x| := by
    intro u hu s x hx e hb
    have nh : Y.run u ∉ half := fun hh => realPt_not_half x (e ▸ hUh (hC.1.1.2.2.1.mapsTo hh))
    rcases closed_cases (run_half hY u hu) with h1 | h1 | ⟨q, h1⟩
    · exact absurd h1 nh
    · exact absurd (h1 ▸ hY.fin) (fun hh => hh ⟨u, hu, rfl⟩)
    · have q0 : q ≠ 0 := fun h0 => hb (by
        rw [h1, h0, realPt_zero, hC.2.1]
        exact ⟨1, i1, rfl⟩)
      have hq : ∃ s' : Side, q ∈ s'.ray := by
        rcases lt_or_gt_of_ne q0 with h2 | h2
        · exact ⟨.left, by show 0 < Side.left.sign * q; simp [Side.sign, h2]⟩
        · exact ⟨.right, by show 0 < Side.right.sign * q; simp [Side.sign, h2]⟩
      obtain ⟨s', hs'⟩ := hq
      obtain ⟨y, hy, e2, e3⟩ := h.free hs' (h1 ▸ hb)
      have exy : y = x := Complex.ofReal_injective (OnePoint.coe_injective ((e2.symm.trans (h1 ▸ e))))
      subst exy
      have ess : s' = s := by
        have a1 : 0 < s'.sign * y := hy
        have a2 : 0 < s.sign * y := hx
        cases s' <;> cases s <;> first | rfl | (simp [Side.sign] at a1 a2; linarith)
      subst ess
      exact ⟨q, hs', h1, e3⟩
  have hfin : segChart b Y.finish ∉ b.trace := fun hh => zero_ne_one (hd 1 i1 hh).symm
  have hd1 : (b.join (Y.map (segChart b))).finish ∈ dead t v := by
    rw [ef]
    obtain ⟨r, hr, hc, er⟩ := hYd
    have hray : t.sign * r ∈ t.ray := by show 0 < t.sign * (t.sign * r); rw [ss]; exact hr
    rw [er] at hfin ⊢
    obtain ⟨y, hy, e2, e3⟩ := h.free hray hfin
    rw [abs_ray hray, ss] at e3
    rw [e2]
    exact dead_iff hy (e3 ▸ hc)
  have ho1 : Disjoint (b.join (Y.map (segChart b))).trace t.opp.physicalRay := by
    rw [etr, disjoint_union_left]
    refine ⟨hoff, disjoint_left.2 ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨x, hx, e⟩
    have hb : segChart b (Y.run u) ∉ b.trace := fun hh => disjoint_left.1 hoff hh ⟨x, hx, e⟩
    obtain ⟨q, hq, e2, -⟩ := key u hu _ x hx e.symm hb
    exact disjoint_left.1 hYo ⟨u, hu, rfl⟩ ⟨q, hq, e2.symm⟩
  refine ⟨hQ, ho1, hd1, ?_⟩
  rw [show Q.finish = _ from ef]
  rintro p ⟨hp, hp'⟩
  rw [show Q.trace = _ from etr] at hp
  rcases hp with hp | ⟨u, hu, rfl⟩
  · exact absurd hp' (disjoint_left.1 hlive hp)
  · have hb : segChart b (Y.run u) ∉ b.trace := fun hh => disjoint_left.1 hlive hh hp'
    obtain ⟨r, hr, hc, er⟩ := hp'
    have hray : t.sign * r ∈ t.ray := by show 0 < t.sign * (t.sign * r); rw [ss]; exact hr
    obtain ⟨q, hq, e2, e3⟩ := key u hu t _ hray er hb
    rw [abs_ray hray, ss] at e3
    have h6 : Y.run u ∈ dead t (segWord v b) := e2 ▸ dead_iff hq (e3 ▸ hc)
    have h7 : Y.run u = Y.finish := hYf ⟨⟨u, hu, rfl⟩, h6⟩
    exact congrArg (segChart b) h7

end IGBlueprint.Lib.N11_4Shf
