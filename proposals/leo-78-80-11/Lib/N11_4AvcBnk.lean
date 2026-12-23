import IGBlueprint.Lib.N11_4AvcBas

/-!
# Node 11.4, `ChartStepA`: the marks and the two banks of the slit

`Ctx.marks`: the marks over the corners; beyond them the line of the chart runs along the line, before them it is over the far levels or over
the slit. `Ctx.bank`: before the first far point the slit is run through from the tip without turning back, and after it all is far.
Both follow from `loop_side`: where the chart turns back it takes one value `p` on both sides of the turn, and the slit without `p` would join
the turn to a point outside.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Avc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4FrC (line_cl line_off turn_ne line_turn turn_cl)

variable {J : Junction} {k : Key} {f : SphereMap}

theorem exch_real {t : ℝ} (ht : t ≠ 0) : exchange (realPt t) = realPt (-t⁻¹) := by
  show exchange (pt (t : ℂ)) = pt ((-t⁻¹ : ℝ) : ℂ)
  rw [N33_1Fin.exchange_pt (by exact_mod_cast ht)]
  push_cast
  rfl

/-- The side of the line at the end which the side `s` of the chart shows. -/
theorem phys (e : End) (s : Side) {t : ℝ} (ht : s.sign * t < 0) : e.turn (realPt t) ∈ (arriveSide e s).physicalRay := by
  have h0 : t ≠ 0 := by rintro rfl; simp at ht
  cases e
  · refine ⟨t, ?_, rfl⟩
    show 0 < s.opp.sign * t
    cases s <;> simp only [Side.opp, Side.sign] at ht ⊢ <;> linarith
  · refine ⟨-t⁻¹, ?_, (exch_real h0).symm⟩
    show 0 < s.sign * -t⁻¹
    cases s
    · have h : 0 < t := by simp only [Side.sign] at ht; linarith
      have := inv_pos.2 h
      simp only [Side.sign]; linarith
    · have h : t < 0 := by simp only [Side.sign] at ht; linarith
      have := inv_lt_zero.2 h
      simp only [Side.sign]; linarith

theorem corner_arrive (J : Junction) (s : Side) : corner J (arriveSide J.e s) = J.e.turn (realPt (-(s.sign * Real.exp (20 * J.L)))) := by
  unfold corner
  congr 2
  cases J.e <;> cases s <;> simp [arriveSide, departSide, Side.opp, Side.sign]

/-- **The marks.** -/
theorem Ctx.marks (X : Ctx J k f) : ∃ b : Side → ℝ, ∀ s : Side, 0 < b s ∧ f (realPt (s.sign * b s)) = corner J (arriveSide J.e s) ∧
    (∀ y > b s, f (realPt (s.sign * y)) ∈ (arriveSide J.e s).physicalRay ∧ f (realPt (s.sign * y)) ∉ far J) ∧
    ∀ y ∈ Icc 0 (b s), f (realPt (s.sign * y)) ∈ far J ∨ f (realPt (s.sign * y)) ∈ k.2.trace := by
  obtain ⟨g, g0, gm, gc, ge⟩ := X.line_arc
  set R := Real.exp (20 * J.L) with hRd
  have hR : 0 < R := Real.exp_pos _
  have mR : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  have mR' : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have m0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have p1 : 0 < g R := g0 ▸ gm m0 mR hR
  have p2 : g (-R) < 0 := by have := gm mR' m0 (by linarith); rwa [g0] at this
  -- on each side, in the coordinate `-1/x`
  have key : ∀ s : Side, ∃ b > 0, f (realPt (s.sign * b)) = J.e.turn (realPt (-(s.sign * R))) ∧
      (∀ y > b, ∃ t, |t| < R ∧ s.sign * t < 0 ∧ f (realPt (s.sign * y)) = J.e.turn (realPt t)) ∧
      ∀ y ∈ Icc 0 b, ∀ t, |t| < R → g t ≠ 0 → s.sign * y ≠ -(g t)⁻¹ := by
    intro s
    cases s
    · refine ⟨(g R)⁻¹, inv_pos.2 p1, ?_, fun y hy => ?_, fun y hy t ht hg e => ?_⟩
      · have h := ge R mR
        rw [exch_real p1.ne'] at h
        simpa [Side.sign] using h
      · have hy0 : 0 < y := (inv_pos.2 p1).trans hy
        obtain ⟨t, ht, e⟩ := intermediate_value_Ioo hR.le (gc.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
          (show y⁻¹ ∈ Ioo (g 0) (g R) from ⟨by rw [g0]; exact inv_pos.2 hy0, (inv_lt_comm₀ hy0 p1).2 hy⟩)
        refine ⟨t, abs_lt.2 ⟨by linarith [ht.1], ht.2⟩, by simp only [Side.sign]; linarith [ht.1], ?_⟩
        rw [← ge t ⟨by linarith [ht.1], ht.2.le⟩, e, exch_real (inv_pos.2 hy0).ne', inv_inv]
        simp [Side.sign]
      · have ht' := abs_lt.1 ht
        have e' : y = (g t)⁻¹ := by simp only [Side.sign] at e; linarith
        have h1 : 0 < g t := lt_of_le_of_ne (inv_nonneg.1 (e' ▸ hy.1)) hg.symm
        have h2 := gm ⟨ht'.1.le, ht'.2.le⟩ mR ht'.2
        have h3 := (inv_lt_inv₀ p1 h1).2 h2
        linarith [hy.2]
    · have p2' : 0 < -g (-R) := by linarith
      refine ⟨(-g (-R))⁻¹, inv_pos.2 p2', ?_, fun y hy => ?_, fun y hy t ht hg e => ?_⟩
      · have h := ge (-R) mR'
        rw [exch_real p2.ne] at h
        simpa [Side.sign, inv_neg] using h
      · have hy0 : 0 < y := (inv_pos.2 p2').trans hy
        have h1 := (inv_lt_comm₀ hy0 p2').2 hy
        obtain ⟨t, ht, e⟩ := intermediate_value_Ioo (by linarith : -R ≤ 0) (gc.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
          (show -y⁻¹ ∈ Ioo (g (-R)) (g 0) from ⟨by linarith, by rw [g0]; linarith [inv_pos.2 hy0]⟩)
        refine ⟨t, abs_lt.2 ⟨ht.1, by linarith [ht.2]⟩, by simp only [Side.sign]; linarith [ht.2], ?_⟩
        rw [← ge t ⟨ht.1.le, by linarith [ht.2]⟩, e, exch_real (neg_ne_zero.2 (inv_pos.2 hy0).ne'), inv_neg, inv_inv, neg_neg]
        simp [Side.sign]
      · have ht' := abs_lt.1 ht
        have e' : y = (-g t)⁻¹ := by simp only [Side.sign] at e; rw [inv_neg]; linarith
        have h1 : 0 < -g t := lt_of_le_of_ne (inv_nonneg.1 (e' ▸ hy.1)) (neg_ne_zero.2 hg).symm
        have h2 := gm mR' ⟨ht'.1.le, ht'.2.le⟩ ht'.1
        have h3 := (inv_lt_inv₀ p2' h1).2 (by linarith)
        linarith [hy.2]
  choose b hb b1 b2 b3 using key
  refine ⟨b, fun s => ⟨hb s, by rw [corner_arrive]; exact b1 s, fun y hy => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨t, h1, h2, h3⟩ := b2 s y hy
    rw [h3]
    exact ⟨phys _ _ h2, fun h => not_le.2 h1 (far_iff.1 h)⟩
  · by_contra hn
    push Not at hn
    have hK := X.im_out (line_cl (s.sign * y)) (line_off _)
    have hh : f (realPt (s.sign * y)) ∉ half := fun h => (mem_dom.2 ⟨h, hn.1, hn.2⟩) hK
    obtain ⟨t, ht, e⟩ := line_form (X.im_cl (line_cl _)) hh hn.1
    have h1 := X.once_line ht.le (N3_2.mapsTo_exchange (line_cl (g t))) (line_cl (s.sign * y)) (ge t (abs_le.1 ht.le)) e
    by_cases hg : g t = 0
    · rw [hg, show realPt 0 = pt 0 by simp [realPt], N33_1Fin.exchange_zero] at h1
      exact OnePoint.coe_ne_infty _ h1
    · rw [exch_real hg] at h1
      exact b3 s y hy t ht hg (by exact_mod_cast OnePoint.coe_injective h1)

/-! ### The slit -/

theorem run_far (hk : SlitKey J k) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : k.2.run u ∈ far J) : u = 1 := by
  rcases hu.2.eq_or_lt with e | e
  · exact e
  · exact absurd (hk.before u ⟨hu.1, e⟩) h

/-- **The banks of the slit on the side `s`.** -/
theorem Ctx.bank (X : Ctx J k f) (s : Side) {b : ℝ} (hb : 0 < b) (hbc : f (realPt (s.sign * b)) = corner J (arriveSide J.e s))
    (hin : ∀ y ∈ Icc 0 b, f (realPt (s.sign * y)) ∈ far J ∨ f (realPt (s.sign * y)) ∈ k.2.trace) :
    ∃ ℓ, 0 < ℓ ∧ ℓ < b ∧ (∀ y ∈ Icc ℓ b, f (realPt (s.sign * y)) ∈ far J) ∧
      ∀ y ∈ Ico 0 ℓ, ∃ t ∈ Ico (0 : ℝ) 1, f (realPt (s.sign * y)) = k.2.run t ∧ ∀ y' ∈ Icc 0 y, f (realPt (s.sign * y')) ∈ k.2.run '' Icc 0 t := by
  have hk := X.key
  set F : ℝ → Sph := fun y => f (realPt (s.sign * y)) with hF
  have hFc : Continuous F := by
    rw [← continuousOn_univ]
    exact X.cont.comp (side_line s).continuousOn fun y _ => line_cl _
  have hrun := N17_2Window.continuous_run k.2
  have hsim : InjOn k.2.run (Icc 0 1) := hk.simple
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have F0 : F 0 = k.2.run 0 := by
    show f (realPt (s.sign * 0)) = _
    rw [mul_zero, show realPt 0 = pt 0 by simp [realPt]]; exact X.chart.2.1
  have hst : k.2.run 0 ∉ far J := fun h => zero_ne_one (run_far hk m0 h)
  have hbf : F b ∈ far J := by
    show f _ ∈ _
    rw [hbc, corner_arrive]
    refine far_iff.2 ?_
    rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    cases s <;> simp [Side.sign]
  have hbh : F b ∉ half := by
    show f _ ∉ _
    rw [hbc]; exact line_turn _ _
  have hr1 : k.2.run 1 ∈ half := hk.half (finish_mem k.2)
  -- a far point which is a limit of points of the slit is its end
  have hlim : ∀ S ⊆ Icc 0 b, (∀ y ∈ S, F y ∉ far J) → ∀ c ∈ closure S, F c ∈ far J → F c = k.2.run 1 := by
    intro S hS hSn c hc hcf
    have h1 : S ⊆ F ⁻¹' k.2.trace := fun y hy => (hin y (hS hy)).resolve_left (hSn y hy)
    obtain ⟨u, hu, e⟩ := closure_minimal h1 ((trace_closed k.2).preimage hFc) hc
    have h2 : u = 1 := run_far hk hu (by rw [e]; exact hcf)
    rw [← e, h2]
  -- no connected part of the slit joins a turn to the outside
  have hsep : ∀ (a m c d : ℝ) (t : ℝ) (S : Set ℝ), a < m → m < c → (d < a ∨ c < d) → t ∈ Icc (0 : ℝ) 1 → F a = k.2.run t → F c = k.2.run t →
      S ⊆ Icc 0 1 → IsPreconnected S → t ∉ S → F m ∈ k.2.run '' S → F d ∈ k.2.run '' S → False := by
    intro a m c d t S h1 h2 h3 ht e1 e2 hS hSc htS hm hd
    have hT : k.2.run '' S ⊆ k.2.trace := image_mono hS
    refine loop_side X.chart.1 pole_dom s h1 h2 h3 (p := k.2.run t) (fun e => ?_) e1 e2 (fun h => (mem_dom.1 h).2.2 (mem_image_of_mem _ ht))
      (hSc.image _ hrun.continuousOn) (disjoint_left.2 fun p hp h => (mem_dom.1 h).2.2 (hT hp)) ?_ hm hd
    · exact N11_4FrC.pole_off (e ▸ hk.half (mem_image_of_mem _ ht))
    · rintro ⟨u, hu, e⟩
      exact htS (hsim (hS hu) ht e ▸ hu)
  -- the first far point
  obtain ⟨ℓ, ⟨hℓI, hℓf⟩, hℓm⟩ := (isCompact_Icc.inter_right ((far_closed J).preimage hFc) : IsCompact (Icc 0 b ∩ F ⁻¹' far J)).exists_isLeast
    ⟨b, ⟨hb.le, le_rfl⟩, hbf⟩
  have hℓn : ∀ y, 0 ≤ y → y < ℓ → F y ∉ far J := fun y h0 h1 h => not_le.2 h1 (hℓm ⟨⟨h0, h1.le.trans hℓI.2⟩, h⟩)
  have hℓ0 : 0 < ℓ := lt_of_le_of_ne hℓI.1 fun e => hst (by rw [← F0, e]; exact hℓf)
  have hℓ1 : F ℓ = k.2.run 1 := by
    refine hlim (Ico 0 ℓ) (fun y hy => ⟨hy.1, hy.2.le.trans hℓI.2⟩) (fun y hy => hℓn y hy.1 hy.2) ℓ ?_ hℓf
    rw [closure_Ico hℓ0.ne]; exact ⟨hℓ0.le, le_rfl⟩
  have hℓb : ℓ < b := lt_of_le_of_ne hℓI.2 fun e => hbh (by rw [← e, hℓ1]; exact hr1)
  refine ⟨ℓ, hℓ0, hℓb, fun m hm => ?_, fun y hy => ?_⟩
  · -- after `ℓ` all is far
    by_contra hmf
    have hmf' : F m ∉ far J := hmf
    obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ := (isCompact_Icc.inter_right ((far_closed J).preimage hFc) : IsCompact (Icc ℓ m ∩ F ⁻¹' far J)).exists_isGreatest
      ⟨ℓ, ⟨le_rfl, hm.1⟩, hℓf⟩
    obtain ⟨d, ⟨hd1, hd2⟩, hd3⟩ := (isCompact_Icc.inter_right ((far_closed J).preimage hFc) : IsCompact (Icc m b ∩ F ⁻¹' far J)).exists_isLeast
      ⟨b, ⟨hm.2, le_rfl⟩, hbf⟩
    have hcm : c < m := lt_of_le_of_ne hc1.2 fun e => hmf' (e ▸ hc2)
    have hmd : m < d := lt_of_le_of_ne hd1.1 fun e => hmf' (e ▸ hd2)
    have e1 : F c = k.2.run 1 := by
      refine hlim (Ioc c m) (fun y hy => ⟨by linarith [hy.1, hc1.1], hy.2.trans hm.2⟩)
        (fun y hy h => not_le.2 hy.1 (hc3 ⟨⟨hc1.1.trans hy.1.le, hy.2⟩, h⟩)) c ?_ hc2
      rw [closure_Ioc hcm.ne]; exact ⟨le_rfl, hcm.le⟩
    have e2 : F d = k.2.run 1 := by
      refine hlim (Ico m d) (fun y hy => ⟨by linarith [hy.1, hm.1], hy.2.le.trans hd1.2⟩)
        (fun y hy h => not_le.2 hy.2 (hd3 ⟨⟨hy.1, hy.2.le.trans hd1.2⟩, h⟩)) d ?_ hd2
      rw [closure_Ico hmd.ne]; exact ⟨hmd.le, le_rfl⟩
    obtain ⟨u, hu, e⟩ := (hin m ⟨by linarith [hm.1], hm.2⟩).resolve_left hmf'
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h => hmf' (by
      show f _ ∈ _
      rw [← e, h]; exact hk.finish)
    exact hsep c m d 0 1 (Ico 0 1) hcm hmd (Or.inl (by linarith [hc1.1])) m1 e1 e2 Ico_subset_Icc_self isPreconnected_Ico (fun h => lt_irrefl _ h.2)
      ⟨u, ⟨hu.1, hu1⟩, e⟩ ⟨0, ⟨le_rfl, one_pos⟩, F0.symm⟩
  · -- before `ℓ` the slit is run through in order
    have htr : ∀ y ∈ Icc 0 ℓ, F y ∈ k.2.trace := fun y hy => by
      rcases hy.2.eq_or_lt with h | h
      · rw [h, hℓ1]; exact finish_mem k.2
      · exact (hin y ⟨hy.1, hy.2.trans hℓI.2⟩).resolve_left (hℓn y hy.1 h)
    set T : ℝ → ℝ := fun y => Function.invFunOn k.2.run (Icc 0 1) (F y) with hT
    have hT1 : ∀ y ∈ Icc 0 ℓ, T y ∈ Icc (0 : ℝ) 1 ∧ k.2.run (T y) = F y := fun y hy =>
      ⟨Function.invFunOn_mem (htr y hy), Function.invFunOn_eq (htr y hy)⟩
    have hTc : ContinuousOn T (Icc 0 ℓ) := by
      have h1 : ContinuousOn (Function.invFunOn k.2.run (Icc 0 1)) (k.2.run '' Icc 0 1) := by
        rw [continuousOn_iff_isClosed]
        intro C hC
        refine ⟨k.2.run '' (Icc 0 1 ∩ C), ((isCompact_Icc.inter_right hC).image hrun).isClosed, ?_⟩
        ext p
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨_, ⟨Function.invFunOn_mem h2, h1⟩, Function.invFunOn_eq h2⟩, h2⟩
        · rintro ⟨⟨u, ⟨h1, h2⟩, rfl⟩, h3⟩
          refine ⟨?_, h3⟩
          show Function.invFunOn k.2.run (Icc 0 1) (k.2.run u) ∈ C
          rwa [hsim.leftInvOn_invFunOn h1]
      exact h1.comp hFc.continuousOn htr
    have hyI : y ∈ Icc 0 ℓ := ⟨hy.1, hy.2.le⟩
    obtain ⟨t1, t2⟩ := hT1 y hyI
    have t3 : T y < 1 := lt_of_le_of_ne t1.2 fun h => hℓn y hy.1 hy.2 (by rw [← t2, h]; exact hk.finish)
    refine ⟨T y, ⟨t1.1, t3⟩, t2.symm, fun m hm => ?_⟩
    have hmI : m ∈ Icc 0 ℓ := ⟨hm.1, hm.2.trans hyI.2⟩
    obtain ⟨u1, u2⟩ := hT1 m hmI
    refine ⟨T m, ⟨u1.1, ?_⟩, u2⟩
    by_contra hlt
    have hlt' : T y < T m := not_le.1 hlt
    have hmy : m < y := lt_of_le_of_ne hm.2 fun h => (h ▸ hlt').ne rfl
    have hT0 : T 0 = 0 := hsim (hT1 0 ⟨le_rfl, hℓ0.le⟩).1 m0 ((hT1 0 ⟨le_rfl, hℓ0.le⟩).2.trans F0)
    obtain ⟨a, ha, ea⟩ := intermediate_value_Icc hm.1 (hTc.mono (Icc_subset_Icc le_rfl hmI.2)) (show T y ∈ Icc (T 0) (T m) from ⟨by rw [hT0]; exact t1.1, hlt'.le⟩)
    have ham : a < m := lt_of_le_of_ne ha.2 fun h => hlt'.ne (by rw [← ea, h])
    have haI : a ∈ Icc 0 ℓ := ⟨ha.1, ha.2.trans hmI.2⟩
    exact hsep a m y ℓ (T y) (Ioc (T y) 1) ham hmy (Or.inr hy.2) t1 (by rw [← ea]; exact (hT1 a haI).2.symm) t2.symm
      (fun u hu => ⟨t1.1.trans hu.1.le, hu.2⟩) isPreconnected_Ioc (fun h => lt_irrefl _ h.1) ⟨T m, ⟨hlt', u1.2⟩, u2⟩ ⟨1, ⟨t3, le_rfl⟩, hℓ1.symm⟩

end Lib.N11_4Avc
end IGBlueprint
