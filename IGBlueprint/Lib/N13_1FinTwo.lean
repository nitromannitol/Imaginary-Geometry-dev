import IGBlueprint.Lib.N13_1FinFine
import IGBlueprint.Lib.N13_1FinExp

/-!
# Node 13.1: the two cut charts

For a pair of end segments `e` inside a region with frame `F`, `Two` describes the two charts of the node: the
first segment is the image of a stub `a` with slit chart `h₁`, and the first chart is `F ∘ h₁`; the second
segment is the image of a stub `b` under `F ∘ h₁ ∘ exchange`, with slit chart `h₂`, and the second chart is
`F ∘ h₁ ∘ exchange ∘ h₂`. `preA`, `preB`, `prePole`: the marks in the two charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- A dilated slit chart is a slit chart. -/
theorem Slit.scale {a : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (hs : Slit a h r) {c : ℝ} (hc : 0 < c) :
    Slit a (h ∘ aff c 0) fun s m => c⁻¹ * r s m := by
  have e := Emb.aff hc 0
  have e0 := aff_zero c
  have hci := inv_pos.2 hc
  have hreal : ∀ (s : Side) (x : ℝ), (h ∘ aff c 0) (realPt (s.sign * x)) = h (realPt (s.sign * (c * x))) :=
    fun s x => by rw [Function.comp_apply, aff_real]; congr 2; ring
  have hsem := hs.sem.dil hc
  refine ⟨⟨⟨⟨N1_2.isRegion_half, hs.chart.1.1.2.1, ?_, hsem.cont.mono subset_closure, fun z hz _ => ?_⟩, hsem.cont⟩,
    ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hs.chart.1.1.2.2.1.comp ⟨e.up, e.inj.mono subset_closure, fun p hp => ?_⟩
    obtain ⟨q, hq, h1⟩ : p ∈ aff c 0 '' half := by
      obtain ⟨z, hz, rfl⟩ := hp
      refine ⟨pt ((c⁻¹ : ℝ) * z), ⟨_, ?_, rfl⟩, ?_⟩
      · show 0 < (((c⁻¹ : ℝ) : ℂ) * z).im
        rw [Complex.im_ofReal_mul]; exact mul_pos hci hz
      · rw [aff_pt]; congr 1
        have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
        push_cast; field_simp; simp
    exact ⟨q, hq, h1⟩
  · exact (hsem.diff z (mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hz))
  · rw [Function.comp_apply, e0]; exact hs.chart.2.1
  · exact hs.chart.2.2
  · intro p hp h1
    exact e.inj hp pole_mem ((hs.pol _ (e.maps hp) h1).trans e.inf.symm)
  · intro p hp h1
    exact e.inj hp pt_zero_mem ((hs.tip _ (e.maps hp) h1).trans e0.symm)
  · intro s m hm; exact mul_pos hci (hs.pos s m hm)
  · intro s _ h1 _ h2 hlt; exact mul_lt_mul_of_pos_left (hs.mono s h1 h2 hlt) hci
  · intro s m hm
    rw [hreal, mul_inv_cancel_left₀ hc.ne']; exact hs.val s m hm
  · intro s x hx hx'
    rw [hreal]
    refine hs.bank s _ (mul_pos hc hx) ?_
    have := mul_lt_mul_of_pos_left hx' hc
    rwa [mul_inv_cancel_left₀ hc.ne'] at this
  · intro s x hx
    have := mul_le_mul_of_nonneg_left hx hc.le
    rw [mul_inv_cancel_left₀ hc.ne'] at this
    obtain ⟨m, hm, e1⟩ := hs.all s _ this
    exact ⟨m, hm, by rw [← e1, inv_mul_cancel_left₀ hc.ne']⟩

/-- The only point of an open bank over a point of the real line. -/
theorem Slit.real_inv {a : Curve} (ha : Stub a) {h : SphereMap} {r : Side → ℝ → ℝ} (hs : Slit a h r) {s : Side}
    {x m : ℝ} (hx : 0 < x) (_ : 0 ≤ m) (e : h (realPt (s.sign * x)) = realPt (s.sign * m)) : x = r s m := by
  rcases lt_or_ge x (r s 0) with h1 | h1
  · obtain ⟨u, hu, e'⟩ := hs.bank s x hx h1
    have h2 := ha.sub ⟨u, ⟨hu.1, hu.2.le⟩, e'⟩
    rw [e] at h2
    have := mem_half.1 h2
    simp at this
  · obtain ⟨m', hm', rfl⟩ := hs.all s x h1
    rw [hs.val s m' hm'] at e
    rw [mul_left_cancel₀ (sign_ne s) (realPt_inj e)]

theorem ray_abs {s : Side} {x : ℝ} (hx : 0 ≤ s.sign * x) : s.sign * |x| = x ∧ |x| = s.sign * x := by
  have h1 : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have h2 : |x| = s.sign * x := by rw [← abs_sign_mul s, abs_of_nonneg hx]
  exact ⟨by rw [h2, ← mul_assoc, h1, one_mul], h2⟩

theorem exch_sign {s : Side} {x : ℝ} (hx : x ≠ 0) : exchange (realPt (s.sign * x)) = realPt (s.opp.sign * x⁻¹) := by
  have h : s.sign * x ≠ 0 := mul_ne_zero (sign_ne s) hx
  rw [DefectA03.exchange_realPt h]
  congr 1
  cases s <;> simp [Side.sign, Side.opp]

theorem exch_exch (p : Sph) : exchange (exchange p) = p := N3_2.exchange_exchange p

/-- `x` is the only point of the open bank `s` over `z`. -/
structure IsPre (f : SphereMap) (s : Side) (z : Sph) (x : ℝ) : Prop where
  mem : x ∈ s.ray
  val : f (realPt x) = z
  uniq : ∀ y ∈ s.ray, f (realPt y) = z → y = x

theorem IsPre.eq {f : SphereMap} {s : Side} {z : Sph} {x : ℝ} (h : IsPre f s z x) : preMark f s z = x := by
  have h1 := Classical.epsilon_spec (p := fun x => x ∈ s.ray ∧ f (realPt x) = z) ⟨x, h.mem, h.val⟩
  exact h.uniq _ h1.1 h1.2

/-- The data of the two charts. -/
structure Two (F : SphereMap) (e : StubPair) (A B : SphereMap) (a b : Curve) (h₁ h₂ : SphereMap)
    (r₁ r₂ : Side → ℝ → ℝ) : Prop where
  emb : Emb F
  zero : F (pt 0) = pt 0
  sa : Stub a
  sb : Stub b
  ea : a.map F = e.1
  eb : b.map (F ∘ h₁ ∘ exchange) = e.2
  s₁ : Slit a h₁ r₁
  s₂ : Slit b h₂ r₂
  hA : EqOn A (F ∘ h₁) (closure half)
  hB : EqOn B (F ∘ h₁ ∘ exchange ∘ h₂) (closure half)

namespace Two

variable {F A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}

theorem fF (h : Two F e A B a b h₁ h₂ r₁ r₂) : Fine F := Fine.of_emb h.emb h.zero
theorem fA₀ (h : Two F e A B a b h₁ h₂ r₁ r₂) : Fine (F ∘ h₁) := h.fF.comp (h.s₁.fine h.sa)
theorem fA (h : Two F e A B a b h₁ h₂ r₁ r₂) : Fine A := h.fA₀.congr h.hA
theorem fM (h : Two F e A B a b h₁ h₂ r₁ r₂) : Fine (F ∘ h₁ ∘ exchange) :=
  h.fF.comp ((h.s₁.fine h.sa).comp Fine.exch)
theorem fB₀ (h : Two F e A B a b h₁ h₂ r₁ r₂) : Fine (F ∘ h₁ ∘ exchange ∘ h₂) :=
  h.fF.comp ((h.s₁.fine h.sa).comp (Fine.exch.comp (h.s₂.fine h.sb)))
theorem fB (h : Two F e A B a b h₁ h₂ r₁ r₂) : Fine B := h.fB₀.congr h.hB

/-- **The marks in the first chart.** -/
theorem preA (h : Two F e A B a b h₁ h₂ r₁ r₂) {s : Side} {m : ℝ} (hm : 0 ≤ s.sign * m) :
    IsPre A s (F (realPt m)) (s.sign * r₁ s |m|) := by
  obtain ⟨e1, e2⟩ := ray_abs hm
  have hm0 := abs_nonneg m
  refine ⟨?_, ?_, fun y hy hy' => ?_⟩
  · show 0 < s.sign * (s.sign * r₁ s |m|)
    rw [← mul_assoc, sign_sq, one_mul]; exact h.s₁.pos s _ hm0
  · rw [h.hA (realPt_mem _), Function.comp_apply, h.s₁.val s _ hm0, e1]
  · obtain ⟨e3, e4⟩ := ray_abs (show 0 < s.sign * y from hy).le
    rw [h.hA (realPt_mem _), Function.comp_apply] at hy'
    have h1 := h.emb.inj ((h.s₁.fine h.sa).maps (realPt_mem _)) (realPt_mem _) hy'
    rw [← e3, ← e1] at h1
    rw [← e3, h.s₁.real_inv h.sa (by rw [e4]; exact hy) hm0 h1]

/-- **The marks in the second chart.** -/
theorem preB (h : Two F e A B a b h₁ h₂ r₁ r₂) {s : Side} {m : ℝ} (hm : 0 ≤ s.opp.sign * m) :
    IsPre B s (F (realPt m)) (s.sign * r₂ s (r₁ s.opp |m|)⁻¹) := by
  obtain ⟨e1, e2⟩ := ray_abs hm
  have hm0 := abs_nonneg m
  have hp := h.s₁.pos s.opp _ hm0
  have hq := inv_pos.2 hp
  have oo : s.opp.opp = s := by cases s <;> rfl
  have h0 : h₁ (exchange (realPt (s.sign * (r₁ s.opp |m|)⁻¹))) = realPt m := by
    rw [exch_sign hq.ne', inv_inv, h.s₁.val s.opp _ hm0, e1]
  refine ⟨?_, ?_, fun y hy hy' => ?_⟩
  · show 0 < s.sign * (s.sign * _)
    rw [← mul_assoc, sign_sq, one_mul]; exact h.s₂.pos s _ hq.le
  · rw [h.hB (realPt_mem _)]
    show F (h₁ (exchange (h₂ _))) = _
    rw [h.s₂.val s _ hq.le, h0]
  · obtain ⟨e3, e4⟩ := ray_abs (show 0 < s.sign * y from hy).le
    rw [h.hB (realPt_mem _)] at hy'
    have hc := (h.s₂.fine h.sb).maps (realPt_mem y)
    have hc' := Fine.exch.maps hc
    have h1 : h₁ (exchange (h₂ (realPt y))) = realPt m :=
      h.emb.inj ((h.s₁.fine h.sa).maps hc') (realPt_mem _) hy'
    rw [← e3]
    congr 1
    refine h.s₂.real_inv h.sb (by rw [e4]; exact hy) hq.le ?_
    rw [e3]
    -- the point is not in the slit, so it is the only one over the mark
    rcases shut_cases hc' with h2 | h2 | h2 | ⟨t, x, hx, h2⟩
    · rw [h2, h.s₁.chart.2.2] at h1; exact absurd h1.symm (OnePoint.coe_ne_infty _)
    · have := mem_half.1 (h1 ▸ (h.s₁.fine h.sa).up h2)
      simp at this
    · rw [h2, h.s₁.chart.2.1] at h1
      have := mem_half.1 (h1 ▸ h.sa.finish_mem)
      simp at this
    · have hy2 : h₂ (realPt y) = realPt (t.opp.sign * x⁻¹) := by
        rw [← exch_sign hx.ne', ← h2, exch_exch]
      rw [h2, ← e1] at h1
      have h5 : t = s.opp ∧ x = r₁ s.opp |m| := by
        rcases lt_or_ge x (r₁ t 0) with h3 | h3
        · obtain ⟨u, hu, e'⟩ := h.s₁.bank t x hx h3
          have h4 := h.sa.sub ⟨u, ⟨hu.1, hu.2.le⟩, e'⟩
          rw [h1] at h4
          have := mem_half.1 h4
          simp at this
        · obtain ⟨m', hm', rfl⟩ := h.s₁.all t x h3
          rw [h.s₁.val t m' hm'] at h1
          have h4 := realPt_inj h1
          by_cases ht : t = s.opp
          · subst ht
            rw [mul_left_cancel₀ (sign_ne _) h4]; exact ⟨rfl, rfl⟩
          · -- both marks vanish: the point `h₂ y` lies on the wrong side
            exfalso
            have ht' : t = s := by revert ht; cases t <;> cases s <;> simp [Side.opp]
            subst ht'
            -- `h₂` keeps the side of the real points
            rcases lt_or_ge |y| (r₂ t 0) with h6 | h6
            · obtain ⟨u, hu, e'⟩ := h.s₂.bank t _ (by rw [e4]; exact hy) h6
              have h7 := h.sb.sub ⟨u, ⟨hu.1, hu.2.le⟩, e'⟩
              rw [e3, hy2] at h7
              have := mem_half.1 h7
              simp at this
            · obtain ⟨m₂, hm₂, e5⟩ := h.s₂.all t _ h6
              have h8 := h.s₂.val t m₂ hm₂
              rw [← e5, e3, hy2] at h8
              have h9 := realPt_inj h8
              have h10 := inv_pos.2 hx
              cases t <;> simp only [Side.opp, Side.sign] at h9 <;> linarith
      obtain ⟨rfl, rfl⟩ := h5
      rw [hy2, oo]

/-- **The opening in the second chart.** -/
theorem prePole (h : Two F e A B a b h₁ h₂ r₁ r₂) (s : Side) :
    IsPre B s pole (s.sign * r₂ s 0) := by
  have hr := h.s₂.pos s 0 le_rfl
  have hz : realPt (s.sign * 0) = pt 0 := by rw [mul_zero]; rfl
  refine ⟨?_, ?_, fun y hy hy' => ?_⟩
  · show 0 < s.sign * (s.sign * _)
    rw [← mul_assoc, sign_sq, one_mul]; exact hr
  · rw [h.hB (realPt_mem _)]
    show F (h₁ (exchange (h₂ _))) = _
    rw [h.s₂.val s 0 le_rfl, hz, N7_1C.exchange_zero, h.s₁.chart.2.2, h.emb.inf]
  · obtain ⟨e3, e4⟩ := ray_abs (show 0 < s.sign * y from hy).le
    rw [h.hB (realPt_mem _)] at hy'
    have hc' := Fine.exch.maps ((h.s₂.fine h.sb).maps (realPt_mem y))
    have h1 : h₁ (exchange (h₂ (realPt y))) = pole :=
      h.emb.inj ((h.s₁.fine h.sa).maps hc') pole_mem (hy'.trans h.emb.inf.symm)
    have h2 := congrArg exchange (h.s₁.pol _ hc' h1)
    rw [exch_exch, N17_2Ends.exchange_pole] at h2
    rw [← e3]
    congr 1
    refine h.s₂.real_inv h.sb (by rw [e4]; exact hy) le_rfl ?_
    rw [e3, h2, hz]

end Two

end IGBlueprint.Lib.N13_1Fin
