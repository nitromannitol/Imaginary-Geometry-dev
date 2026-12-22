import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: carry the angle of the exterior map to the base of the past. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ExteriorCarry {v : ℝ → ℂ} {s : ℝ} {ψ : ℂ → ℂ} {R : ℝ}
    (hp : ContinuousOn v (Iic s)) (hlo : Tendsto (Complex.re ∘ v) atBot atBot)
    (hc : ContinuousOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    (havoid : ∀ b ≤ s, ∀ w : ℂ, 0 < w.re → ψ w ≠ v b)
    (h0 : ψ 0 = v s) (hR : 0 < R) (hfar : ∀ b ≤ s, (v b).re < (ψ R).re)
    {A : ℂ × ℂ → ℝ} (ha : ContinuousOn A ((insert (0 : ℂ) {w : ℂ | 0 < w.re}) ×ˢ {w : ℂ | 0 < w.re}) ∧
      ∀ z ∈ (insert (0 : ℂ) {w : ℂ | 0 < w.re}), ∀ w ∈ {w : ℂ | 0 < w.re}, ArgOf (A (z,w)) (dd ψ z w))
    (ha0 : A (0,R) = (ψ R - ψ 0).arg)
    {w : ℂ} (hw : 0 < w.re) {a : ℝ → ℝ}
    (hca : ContinuousOn a (Iic s)) (hra : ∀ b ≤ s, ArgOf (a b) (ψ w - v b))
    (hna : ∀ᶠ b in atBot, a b = (ψ w - v b).arg) :
    a s = w.arg + A (0,w) := by
  have hDc : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_re_gt 0
  have hRD : (R : ℂ) ∈ {w : ℂ | 0 < w.re} := by simpa using hR
  have hcf : ContinuousOn (fun p : ℝ × ℂ => ψ p.2 - v p.1) (Iic s ×ˢ {w : ℂ | 0 < w.re}) :=
    ((hc.mono (subset_insert _ _)).comp continuousOn_snd fun p hp => hp.2).sub
      (hp.comp continuousOn_fst fun p hp => hp.1)
  have hnf : ∀ p ∈ Iic s ×ˢ {w : ℂ | 0 < w.re}, ψ p.2 - v p.1 ≠ 0 := fun p hp' =>
    sub_ne_zero.2 (havoid p.1 hp'.1 p.2 hp'.2)
  have hsmem : ((s, (R : ℂ)) : ℝ × ℂ) ∈ Iic s ×ˢ {w : ℂ | 0 < w.re} := ⟨self_mem_Iic, hRD⟩
  obtain ⟨J, hJc, hJ0, hJ⟩ := N5_3LiftBase.exists_arg_lift_convex ((convex_Iic s).prod hDc) hcf
    hnf (z₀ := (s, (R : ℂ))) hsmem (argOf_arg (hnf _ hsmem))
  have hm1 : MapsTo (fun b : ℝ => (b, (R : ℂ))) (Iic s) (Iic s ×ˢ {w : ℂ | 0 < w.re}) :=
    fun b hb => ⟨hb, hRD⟩
  have hfarRe : ∀ b ∈ Iic s, 0 < (ψ R - v b).re := fun b hb => by
    rw [Complex.sub_re]
    exact sub_pos.2 (hfar b hb)
  have hR1 : ContinuousOn (fun b : ℝ => J (b, (R : ℂ))) (Iic s) :=
    hJc.comp (continuousOn_id.prodMk continuousOn_const) hm1
  have hR2 : ContinuousOn (fun b : ℝ => (ψ R - v b).arg) (Iic s) := by
    intro b hb
    have h1 : ContinuousWithinAt (fun b : ℝ => ψ R - v b) (Iic s) b :=
      continuousWithinAt_const.sub (hp b hb)
    exact (Complex.continuousAt_arg (Or.inl (hfarRe b hb))).tendsto.comp h1
  have hfarEq := N5_3LiftBase.arg_lifts_eqOn (f := fun b : ℝ => ψ R - v b) isPreconnected_Iic
    hR1 hR2 (fun b hb => hJ _ (hm1 hb)) (fun b hb => argOf_arg (hnf _ (hm1 hb)))
    (z₀ := s) self_mem_Iic hJ0
  set γ : ℝ → ℂ := fun t => (1 - t) • (R : ℂ) + t • w with hγ
  have hγc : Continuous γ := by
    unfold γ
    fun_prop
  have hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ {w : ℂ | 0 < w.re} := fun t ht =>
    hDc hRD hw (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hγ0 : γ 0 = R := by simp [γ]
  have hγ1 : γ 1 = w := by simp [γ]
  have hψγ : ContinuousOn (fun t => ψ (γ t)) (Icc 0 1) :=
    hc.comp hγc.continuousOn fun t ht => Or.inr (hγD t ht)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
    (Complex.continuous_re.comp_continuousOn hψγ)).bddBelow
  obtain ⟨b, hab, hvb, hbs⟩ := (hna.and ((hlo.eventually (eventually_lt_atBot B)).and
    (eventually_le_atBot s))).exists
  have hbI : b ∈ Iic s := hbs
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (ψ (γ t) - v b).re := by
    intro t ht
    rw [Complex.sub_re]
    have h1 : B ≤ (ψ (γ t)).re := hB ⟨t, ht, rfl⟩
    have h2 : (v b).re < B := hvb
    linarith
  have hm2 : MapsTo (fun t : ℝ => (b, γ t)) (Icc 0 1) (Iic s ×ˢ {w : ℂ | 0 < w.re}) :=
    fun t ht => ⟨hbI, hγD t ht⟩
  have hS1 : ContinuousOn (fun t : ℝ => J (b, γ t)) (Icc 0 1) :=
    hJc.comp (continuousOn_const.prodMk hγc.continuousOn) hm2
  have hS2 : ContinuousOn (fun t : ℝ => (ψ (γ t) - v b).arg) (Icc 0 1) := by
    intro t ht
    have h1 : ContinuousWithinAt (fun t : ℝ => ψ (γ t) - v b) (Icc 0 1) t :=
      (hψγ t ht).sub continuousWithinAt_const
    exact (Complex.continuousAt_arg (Or.inl (hpos t ht))).tendsto.comp h1
  have hsegEq := N5_3LiftBase.arg_lifts_eqOn (f := fun t : ℝ => ψ (γ t) - v b) isPreconnected_Icc
    hS1 hS2 (fun t ht => hJ _ (hm2 ht)) (fun t ht => argOf_arg (hnf _ (hm2 ht)))
    (z₀ := 0) (left_mem_Icc.2 zero_le_one) (by
      have h := hfarEq hbI
      dsimp only at h
      rw [hγ0]
      exact h)
  have hJbw : J (b, w) = a b := by
    have h := hsegEq (right_mem_Icc.2 (zero_le_one' ℝ))
    dsimp only at h
    rw [hγ1] at h
    rw [h, hab]
  have hm3 : MapsTo (fun b : ℝ => (b, w)) (Iic s) (Iic s ×ˢ {w : ℂ | 0 < w.re}) :=
    fun b hb => ⟨hb, hw⟩
  have hwEq := N5_3LiftBase.arg_lifts_eqOn (f := fun b : ℝ => ψ w - v b) isPreconnected_Iic
    (a := fun b : ℝ => J (b, w)) (b := a)
    (hJc.comp (continuousOn_id.prodMk continuousOn_const) hm3) hca (fun b hb => hJ _ (hm3 hb))
    hra (z₀ := b) hbI hJbw
  have hm4 : MapsTo (fun z : ℂ => (s, z)) {w : ℂ | 0 < w.re} (Iic s ×ˢ {w : ℂ | 0 < w.re}) :=
    fun z hz => ⟨self_mem_Iic, hz⟩
  have hD0 : ∀ z ∈ {w : ℂ | 0 < w.re}, z ≠ 0 := by
    intro z hz e
    have : 0 < z.re := hz
    rw [e] at this
    simp at this
  have hT1 : ContinuousOn (fun z : ℂ => J (s, z)) {w : ℂ | 0 < w.re} :=
    hJc.comp (continuousOn_const.prodMk continuousOn_id) hm4
  have hT2 : ContinuousOn (fun z : ℂ => z.arg + A (0, z)) {w : ℂ | 0 < w.re} := by
    refine ContinuousOn.add (fun z hz => ?_) (ha.1.comp
      (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨Or.inl rfl, hz⟩)
    exact (Complex.continuousAt_arg (Or.inl hz)).continuousWithinAt
  have hT3 : ∀ z ∈ {w : ℂ | 0 < w.re}, ArgOf (z.arg + A (0, z)) (ψ z - v s) := by
    intro z hz
    have h := N4_5X.argOf_mul (argOf_arg (hD0 z hz)) (ha.2 0 (Or.inl rfl) z hz)
    have e : z * dd ψ 0 z = ψ z - v s := by
      rw [show dd ψ 0 z = (ψ 0 - ψ z) / (0 - z) from if_neg (hD0 z hz).symm, zero_sub, ← neg_div_neg_eq,
        neg_neg, neg_sub, h0]
      exact mul_div_cancel₀ _ (hD0 z hz)
    rwa [e] at h
  have hsEq := N5_3LiftBase.arg_lifts_eqOn (f := fun z : ℂ => ψ z - v s) hDc.isPreconnected
    hT1 hT2 (fun z hz => hJ _ (hm4 hz)) hT3 (z₀ := (R : ℂ)) hRD (by
      rw [hJ0, Complex.arg_ofReal_of_nonneg hR.le, zero_add, ha0, h0])
  have h1 := hwEq (self_mem_Iic (a := s))
  have h2 := hsEq hw
  dsimp only at h1 h2
  rw [← h1, h2]

end IGBlueprint.Lib.N27_1
