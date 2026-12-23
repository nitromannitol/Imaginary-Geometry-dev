import IGBlueprint.Lib.N17_1FinTrav
import IGBlueprint.Lib.N17_1FinCut

/-!
# Node 17.1: pieces of a join and of an image

`piece_left`, `piece_right`: the piece of a join between two points is a piece of one of the two curves.
`between_map`: pieces of the image under a chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- The piece of a part of a curve. -/
theorem part_between {c : Curve} {a b s t : ℝ} (_ha : 0 ≤ a) (_hb : b ≤ 1) {x y : Sph} (hs : a ≤ s) (hst : s < t)
    (ht : t ≤ b) (hx : c.run s = x) (hx' : ∀ u ∈ Icc a b, c.run u = x → s ≤ u) (hy : c.run t = y)
    (hy' : ∀ u ∈ Icc a b, c.run u = y → t ≤ u) : (c.part a b).between x y = c.part s t := by
  have hab : 0 < b - a := by linarith
  have hc := N17_2Window.continuous_run c
  let p : RawCurve := ⟨fun u => c.run (a + (b - a) * u), by fun_prop⟩
  let q : RawCurve := ⟨fun u => c.run (s + (t - s) * u), by fun_prop⟩
  have hp : c.part a b = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (q := p) fun u => rfl
  have hq : c.part s t = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw (q := q) fun u => rfl
  have hmem : ∀ u : I, (s + (t - s) * u - a) / (b - a) ∈ I := fun u => by
    have h0 : 0 ≤ (t - s) * (u : ℝ) := mul_nonneg (by linarith) u.2.1
    have h1 : (t - s) * (u : ℝ) ≤ t - s := mul_le_of_le_one_right (by linarith) u.2.2
    exact ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩
  let ψ : I → I := fun u => ⟨_, hmem u⟩
  have hval : ∀ u : I, a + (b - a) * (ψ u : ℝ) = s + (t - s) * u := fun u => by
    show a + (b - a) * ((s + (t - s) * u - a) / (b - a)) = _
    rw [mul_div_cancel₀ _ hab.ne']; ring
  have hpψ : ∀ u, p (ψ u) = q u := fun u => by
    show c.run (a + (b - a) * (ψ u : ℝ)) = c.run (s + (t - s) * u)
    rw [hval]
  have e0 : p (ψ 0) = x := by
    rw [hpψ, ← hx]; show c.run (s + (t - s) * 0) = _; rw [mul_zero, add_zero]
  have e1 : p (ψ 1) = y := by
    rw [hpψ, ← hy]; show c.run (s + (t - s) * 1) = _; congr 1; ring
  have hne : x ≠ y := fun h => by
    have := hy' s ⟨hs, by linarith⟩ (hx.trans h)
    linarith
  have hin : ∀ u : I, a + (b - a) * (u : ℝ) ∈ Icc a b := fun u => by
    have h0 := mul_nonneg hab.le u.2.1
    have h1 := mul_le_of_le_one_right hab.le u.2.2
    exact ⟨by linarith, by linarith⟩
  have hlow : ∀ {r v : ℝ} {u : I}, r ≤ a + (b - a) * u → a + (b - a) * v = r → v ≤ u := by
    intro r v u h1 h2
    have : (b - a) * v ≤ (b - a) * u := by linarith
    exact le_of_mul_le_mul_left this hab
  rw [hp, hq]
  refine between_ofRaw (N5_2.clock_pos_of_ne p (a := ψ 0) (b := ψ 1) (by rw [e0, e1]; exact hne)) ?_ ?_ ?_
    (fun u => (hpψ u).symm) e0 (fun u hu => ?_) e1 (fun u hu => ?_)
  · exact Continuous.subtype_mk (by fun_prop) _
  · intro u v huv
    refine Subtype.coe_le_coe.1 (div_le_div_of_nonneg_right ?_ hab.le)
    have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 huv) (sub_nonneg.2 hst.le)
    linarith
  · refine Subtype.coe_lt_coe.1 (div_lt_div_of_pos_right ?_ hab)
    show s + (t - s) * (0 : ℝ) - a < s + (t - s) * (1 : ℝ) - a
    linarith
  · exact Subtype.coe_le_coe.1 (hlow (hx' _ (hin u) hu) (by rw [hval]; simp))
  · exact Subtype.coe_le_coe.1 (hlow (hy' _ (hin u) hu) (by rw [hval]; simp))

section Join

variable {p q : Curve} (h : Meet p q) {x y : Sph}
include h

/-- **A piece of the first curve.** -/
theorem Meet.left (hx : x ∈ p.trace) (hy : y ∈ p.trace) (hlt : p.firstTime {x} < p.firstTime {y}) :
    (p.join q).between x y = p.between x y := by
  obtain ⟨θ, h1, h2, -, h4, -⟩ := join_cut h.finish h.start h.once h.ne.1 h.ne.2.1
  have hθ : θ ∈ I := ⟨h1.le, h2.le⟩
  have key : ∀ z ∈ p.trace, (p.join q).firstTime {z} = θ * p.firstTime {z} ∧ p.firstTime {z} ∈ I ∧
      (p.join q).run (θ * p.firstTime {z}) = z ∧
      ∀ u ∈ Icc 0 θ, (p.join q).run u = z → θ * p.firstTime {z} ≤ u := by
    intro z hz
    obtain ⟨h5, h6⟩ := N17_2Step.firstTime_spec hz
    have h7 : (p.join q).run (θ * p.firstTime {z}) = z := by rw [← part_run _ hθ h5, h4]; exact h6
    have h8 : ∀ u ∈ Icc 0 θ, (p.join q).run u = z → θ * p.firstTime {z} ≤ u := by
      intro u hu he
      have h9 : u / θ ∈ I := ⟨div_nonneg hu.1 h1.le, (div_le_one h1).2 hu.2⟩
      have h10 := N16_1Fin.firstTime_le (c := p) h9 (r := z)
        (by rw [← h4, part_run _ hθ h9, mul_div_cancel₀ _ h1.ne']; exact he)
      calc θ * p.firstTime {z} ≤ θ * (u / θ) := mul_le_mul_of_nonneg_left h10 h1.le
        _ = u := mul_div_cancel₀ _ h1.ne'
    have h11 : θ * p.firstTime {z} ≤ θ := mul_le_of_le_one_right h1.le h5.2
    refine ⟨le_antisymm (N16_1Fin.firstTime_le (unitInterval.mul_mem hθ h5) h7)
      (N16_1Fin.le_firstTime (unitInterval.mul_mem hθ h5) fun u hu he => ?_), h5, h7, h8⟩
    rcases le_or_gt u θ with h12 | h12
    · exact h8 u ⟨hu.1, h12⟩ he
    · exact h11.trans h12.le
  obtain ⟨a1, a2, a3, a4⟩ := key x hx
  obtain ⟨b1, b2, b3, b4⟩ := key y hy
  have e := part_between (c := p.join q) (a := 0) (b := θ) le_rfl h2.le (mul_nonneg h1.le a2.1)
    (mul_lt_mul_of_pos_left hlt h1) (mul_le_of_le_one_right h1.le b2.2) a3 a4 b3 b4
  rw [h4] at e
  rw [e]
  unfold Curve.between
  rw [a1, b1]

/-- **A piece of the second curve.** -/
theorem Meet.right (hx : x ∈ q.trace) (hy : y ∈ q.trace) (hx' : Once p x) (hy' : Once p y)
    (hlt : q.firstTime {x} < q.firstTime {y}) : (p.join q).between x y = q.between x y := by
  obtain ⟨θ, h1, h2, -, h4, h5⟩ := join_cut h.finish h.start h.once h.ne.1 h.ne.2.1
  have hθ : θ ∈ I := ⟨h1.le, h2.le⟩
  set c := p.join q with hc
  have hct : q.trace ⊆ c.trace := by
    rw [hc, N7_3Fin.trace_join (h.finish.trans h.start.symm)]; exact subset_union_right
  have key : ∀ z ∈ q.trace, Once p z → θ ≤ c.firstTime {z} ∧ c.firstTime {z} ∈ I ∧ c.run (c.firstTime {z}) = z := by
    intro z hz ho
    obtain ⟨h6, h7⟩ := N17_2Step.firstTime_spec (hct hz)
    refine ⟨?_, h6, h7⟩
    by_contra hn
    have h9 : c.firstTime {z} / θ ∈ I := ⟨div_nonneg h6.1 h1.le, (div_le_one h1).2 (not_le.1 hn).le⟩
    have h10 := ho _ h9 (by rw [← h4, part_run _ hθ h9, mul_div_cancel₀ _ h1.ne']; exact h7)
    rw [div_eq_one_iff_eq h1.ne'] at h10
    exact hn h10.ge
  obtain ⟨a1, a2, a3⟩ := key x hx hx'
  obtain ⟨b1, b2, b3⟩ := key y hy hy'
  have hlt' : c.firstTime {x} < c.firstTime {y} := by
    by_contra hn
    push Not at hn
    -- the first times of the second curve are images under a monotone clock
    let r : RawCurve := ⟨fun u => c.run (θ + (1 - θ) * u), by
      have := N17_2Window.continuous_run c; fun_prop⟩
    have hq : q = Curve.ofRaw r := by rw [← h5]; exact N1_2.ofFun_eq_ofRaw (q := r) fun u => rfl
    have h1θ : 0 < 1 - θ := by linarith
    have hL : 0 < Curve.clock r 1 := N5_2.clock_pos_of_ne r (a := 0) (b := 1) (by
      show c.run (θ + (1 - θ) * 0) ≠ c.run (θ + (1 - θ) * 1)
      have e0 : c.run θ = pt 0 := by rw [← N1_1J.part_finish c 0 θ, h4, h.finish]
      have e1 : c.run 1 = q.finish := by rw [← N1_1J.part_finish c θ 1, h5]
      rw [mul_zero, add_zero, mul_one, add_sub_cancel, e0, e1]
      exact h.ne.2.1.symm)
    have hfirst : ∀ z, θ ≤ c.firstTime {z} → c.firstTime {z} ∈ I → c.run (c.firstTime {z}) = z →
        ∃ u : I, (u : ℝ) = (c.firstTime {z} - θ) / (1 - θ) ∧ q.firstTime {z} = N4_3Rep.Phi r u := by
      intro z hz1 hz2 hz3
      refine ⟨⟨(c.firstTime {z} - θ) / (1 - θ), div_nonneg (by linarith) h1θ.le,
        (div_le_one h1θ).2 (by linarith [hz2.2])⟩, rfl, ?_⟩
      rw [hq]
      refine N15_1.firstTime_ofRaw hL ?_ fun t ht => ?_
      · show c.run (θ + (1 - θ) * ((c.firstTime {z} - θ) / (1 - θ))) = z
        rw [mul_div_cancel₀ _ h1θ.ne', add_sub_cancel]; exact hz3
      · refine Subtype.coe_le_coe.1 ((div_le_iff₀ h1θ).2 ?_)
        have ht0 := mul_nonneg h1θ.le t.2.1
        have ht1 := mul_le_of_le_one_right h1θ.le t.2.2
        have := N16_1Fin.firstTime_le (c := c) (t := θ + (1 - θ) * t) ⟨by linarith, by linarith⟩ ht
        linarith
    obtain ⟨u, hu, e1⟩ := hfirst x a1 a2 a3
    obtain ⟨v, hv, e2⟩ := hfirst y b1 b2 b3
    rw [e1, e2] at hlt
    refine absurd (N4_3Rep.Phi_mono r (show v ≤ u from ?_)) (not_le.2 (Subtype.coe_lt_coe.1 hlt))
    refine Subtype.coe_le_coe.1 ?_
    rw [hu, hv]
    exact div_le_div_of_nonneg_right (by linarith) h1θ.le
  have e := part_between (c := c) (a := θ) (b := 1) h1.le le_rfl a1 hlt' b2.2 a3
    (fun u hu he => N16_1Fin.firstTime_le ⟨h1.le.trans hu.1, hu.2⟩ he) b3
    (fun u hu he => N16_1Fin.firstTime_le ⟨h1.le.trans hu.1, hu.2⟩ he)
  rw [h5] at e
  rw [e]; rfl

end Join

/-- **A piece of the image.** -/
theorem between_map {f : Curve} {g : SphereMap} (hf : f.trace ⊆ closure half) (hg : ContinuousOn g (closure half))
    (hi : InjOn g (closure half)) {x y : Sph} (hx : x ∈ f.trace) (hy : y ∈ f.trace)
    (hlt : f.firstTime {x} < f.firstTime {y}) :
    (f.map g).between (g x) (g y) = (f.between x y).map g := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  obtain ⟨a1, a2⟩ := N17_2Step.firstTime_spec hx
  obtain ⟨b1, b2⟩ := N17_2Step.firstTime_spec hy
  have e0 := N17_2Raw.part_map hK hf hg 0 1
  rw [StrongMarkov.part_zero_one'] at e0
  have e1 := N17_2Raw.part_map hK hf hg (f.firstTime {x}) (f.firstTime {y})
  unfold Curve.between at e1 ⊢
  rw [e1, e0]
  change (Curve.ofRaw _).between _ _ = _
  set a := f.firstTime {x}
  set b := f.firstTime {y}
  have hmem : ∀ u : I, a + (b - a) * u ∈ I := fun u => by
    have h0 := mul_nonneg (sub_nonneg.2 hlt.le) u.2.1
    have h1 := mul_le_of_le_one_right (sub_nonneg.2 hlt.le) u.2.2
    exact ⟨by linarith [a1.1], by linarith [b1.2]⟩
  have hrun : ∀ (u v : ℝ) (s : I), (hv : u + (v - u) * s ∈ I) →
      N17_2Raw.piece (N17_2Chart.comp g f.rep hg fun u => hf (N17_2Chart.rep_mem_trace f u)) u v s =
        g (f.run (u + (v - u) * s)) := by
    intro u v s hv
    show g (f.rep (projIcc 0 1 zero_le_one (u + (v - u) * s))) = _
    rw [projIcc_of_mem zero_le_one hv, ← N17_2Chart.run_coe]
  have hrun' : ∀ s : I, N17_2Raw.piece (N17_2Chart.comp g f.rep hg fun u => hf (N17_2Chart.rep_mem_trace f u)) 0 1 s =
        g (f.run s) := fun s => by
    have e : (0 : ℝ) + (1 - 0) * s = s := by ring
    rw [hrun 0 1 s (by rw [e]; exact s.2), e]
  have hin : ∀ s : ℝ, f.run s ∈ closure half := fun s => hf (N9_8.run_mem_trace f s)
  let ψ : I → I := fun u => ⟨_, hmem u⟩
  have ha : ((ψ 0 : I) : ℝ) = a := by show a + (b - a) * 0 = a; ring
  have hb : ((ψ 1 : I) : ℝ) = b := by show a + (b - a) * 1 = b; ring
  have h0 : g (f.run (ψ 0 : I)) = g x := by rw [ha, a2]
  have h1 : g (f.run (ψ 1 : I)) = g y := by rw [hb, b2]
  refine between_ofRaw (ψ := ψ) (N5_2.clock_pos_of_ne _ (a := ψ 0) (b := ψ 1) ?_) ?_ ?_ ?_ (fun u => ?_)
    ((hrun' _).trans h0) (fun u hu => ?_) ((hrun' _).trans h1) (fun u hu => ?_)
  · rw [hrun', hrun', h0, h1]
    intro he
    have := hi (hf hx) (hf hy) he
    exact hlt.ne (by show f.firstTime {x} = f.firstTime {y}; rw [this])
  · exact Continuous.subtype_mk (by fun_prop) _
  · intro u v huv
    refine Subtype.coe_le_coe.1 ?_
    have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 huv) (sub_nonneg.2 hlt.le)
    show a + (b - a) * u ≤ a + (b - a) * v
    linarith
  · exact Subtype.coe_lt_coe.1 (by rw [ha, hb]; exact hlt)
  · rw [hrun', hrun _ _ _ (hmem u)]
  · refine Subtype.coe_le_coe.1 ?_
    rw [ha]
    rw [hrun'] at hu
    exact N16_1Fin.firstTime_le u.2 (hi (hin _) (hf hx) hu)
  · refine Subtype.coe_le_coe.1 ?_
    rw [hb]
    rw [hrun'] at hu
    exact N16_1Fin.firstTime_le u.2 (hi (hin _) (hf hy) hu)

end IGBlueprint.Lib.N17_1Fin
