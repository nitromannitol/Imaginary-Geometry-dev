import IGBlueprint.Lib.N29_1Z
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.N29_1SharedArc

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

local notation "I" => unitInterval

private theorem exists_initial_interval {P : I → Prop} (h : ∀ᶠ u in 𝓝 (0 : I), P u) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ u : I, (u : ℝ) ≤ ε → P u := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  let ε := min (δ/2) (1/2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ε, ⟨hε, hε1⟩, fun u hu => hball ?_⟩
  change dist (u : ℝ) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg u.2.1]
  have hδε : ε ≤ δ/2 := min_le_left _ _
  linarith

/-- Matching cost zero for projected curves and equal initial lifts implies that
a positive initial segment has exact lifted matching points. This argument
allows returns of the projected curves elsewhere in the interval. -/
theorem initial_lift_match {f g : I → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hgi : Function.Injective g) (h0 : f 0 = g 0)
    (hm : matchCost
      ⟨fun u => pt (Complex.exp (f u)), OnePoint.continuous_coe.comp (Complex.continuous_exp.comp hf)⟩
      ⟨fun u => pt (Complex.exp (g u)), OnePoint.continuous_coe.comp (Complex.continuous_exp.comp hg)⟩ = 0) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ u : I, (u : ℝ) ≤ ε → ∃ v : I, f u = g v := by
  let A : RawCurve := ⟨fun u => pt (Complex.exp (f u)),
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp hf)⟩
  let B : RawCurve := ⟨fun u => pt (Complex.exp (g u)),
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp hg)⟩
  let w := f 0
  have hgw : g 0 = w := h0.symm
  have hw : f 0 ∈ Metric.ball w 1 := Metric.mem_ball_self zero_lt_one
  have hgball : ∀ᶠ v in 𝓝 (0 : I), g v ∈ Metric.ball w 1 :=
    hg.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (show g 0 ∈ Metric.ball w 1 by rw [hgw]; exact Metric.mem_ball_self zero_lt_one))
  obtain ⟨δ, hδ, hδg⟩ := exists_initial_interval hgball
  let v₀ : I := ⟨δ, ⟨hδ.1.le, hδ.2.le⟩⟩
  have hg0 : g v₀ ∈ Metric.ball w 1 := hδg v₀ le_rfl
  have hne : A 0 ≠ B v₀ := by
    intro he
    have hfg : f 0 = g v₀ :=
      exp_injOn_ball w hw hg0 (OnePoint.coe_injective he)
    have hv := hgi (h0.symm.trans hfg)
    exact hδ.1.ne (congrArg Subtype.val hv)
  have hAball : ∀ᶠ u in 𝓝 (0 : I), f u ∈ Metric.ball w 1 :=
    hf.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hw)
  have hAne : ∀ᶠ u in 𝓝 (0 : I), A u ≠ B v₀ :=
    (isOpen_compl_singleton.preimage A.continuous).mem_nhds hne
  obtain ⟨ε, hε, hεA⟩ := exists_initial_interval (hAball.and hAne)
  refine ⟨ε, hε, fun u hu => ?_⟩
  obtain ⟨v, hv, hmono⟩ := N61_1.exists_mono_match (show matchCost A B = 0 from hm) u
  have hvlt : (v : ℝ) < δ := by
    by_contra hle
    obtain ⟨u', hu', he⟩ := hmono v₀ (Subtype.coe_le_coe.1 (le_of_not_gt hle))
    exact (hεA u' ((Subtype.coe_le_coe.2 hu').trans hu)).2 he
  exact ⟨v, exp_injOn_ball w (hεA u hu).1 (hδg v hvlt.le) (OnePoint.coe_injective hv.symm)⟩

/-- A directed shared piece beginning at equal lifted positions gives a lifted
arc lying in the forward ray of the other passage. -/
theorem initial_arc_of_sameOut {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    {s t : ℝ} (hst : a.pos s = b.pos t)
    (h : (a.project 0).sameOut (b.project 0) s t) :
    ∃ u > s, a.pos '' Icc s u ⊆ b.pos '' Ici t := by
  obtain ⟨u, _, v, _, hsu, htv, he⟩ := h
  let f : I → ℂ := fun x => a.pos (s+(u-s)*x)
  let g : I → ℂ := fun x => b.pos (t+(v-t)*x)
  have hf : Continuous f := ha.cont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))
  have hg : Continuous g := hb.cont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))
  have hgi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    apply mul_left_cancel₀ (sub_ne_zero.2 htv.ne')
    exact add_left_cancel (hb.inj he)
  have h0 : f 0 = g 0 := by simpa [f,g] using hst
  let A : RawCurve := ⟨fun x => pt (Complex.exp (f x)),
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp hf)⟩
  let B : RawCurve := ⟨fun x => pt (Complex.exp (g x)),
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp hg)⟩
  have eA : (a.project 0).piece s u = Curve.ofRaw A := N17_2Chart.ofFun_eq fun r => by
    change pt (Complex.exp (f r)) = pt (Complex.exp (a.pos (s+(u-s)*r)) + 0)
    simp [f]
  have eB : (b.project 0).piece t v = Curve.ofRaw B := N17_2Chart.ofFun_eq fun r => by
    change pt (Complex.exp (g r)) = pt (Complex.exp (b.pos (t+(v-t)*r)) + 0)
    simp [g]
  have hm : matchCost A B = 0 := CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (eA.symm.trans (he.trans eB)))
  obtain ⟨ε, hε, hm⟩ := initial_lift_match hf hg hgi h0 hm
  have hgap : 0 < u-s := sub_pos.2 hsu
  refine ⟨s+(u-s)*ε, by nlinarith [mul_pos hgap hε.1], ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  let x := (r-s)/(u-s)
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.2 hr.1) hgap.le
  have hxε : x ≤ ε := (div_le_iff₀ hgap).2 (by nlinarith [hr.2])
  let X : I := ⟨x, ⟨hx0, hxε.trans hε.2.le⟩⟩
  obtain ⟨Y, hY⟩ := hm X hxε
  have hX : s+(u-s)*(X : ℝ) = r := by
    change s+(u-s)*((r-s)/(u-s)) = r
    field_simp
    ring
  refine ⟨t+(v-t)*(Y : ℝ), ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 htv.le) Y.2.1)
  · change g Y = a.pos r
    rw [← hY, show f X = a.pos (s+(u-s)*(X : ℝ)) from rfl, hX]

end IGBlueprint.Lib.N29_1
