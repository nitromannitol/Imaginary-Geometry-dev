import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N11_4TgnLop
import IGBlueprint.Lib.S2_N11_4FrWArc

/-! # Node 11.4, the banks of the alternative chord: simple arcs and four points of the line

`Jn E p q`: `p`, `q` are the ends of a simple arc in `E` (`S2_N11_4FrWArc`, `splice` and `Arc`, word for word for any Hausdorff space instead of the plane).
`two_sides`, `past`: an arc off the domain and a connected set off the domain which do not meet do not see the line crosswise. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F

section Join
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The first arc up to the last meeting, then the second. -/
theorem splice {α β : ℝ → X} {s₁ : ℝ} (hα : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1)) (hs0 : 0 < s₁)
    (hs1 : s₁ ≤ 1) (hβ : ContinuousOn β (Icc s₁ 1)) (hβi : InjOn β (Icc s₁ 1)) (he : β s₁ = α 1)
    (h0 : ∀ u ∈ Icc s₁ 1, β u ≠ α 0) (h1 : β 1 ∉ α '' Icc 0 1) :
    ∃ (lam : ℝ → X) (s₂ : ℝ), s₂ ∈ Ico s₁ 1 ∧ ContinuousOn lam (Icc 0 1) ∧ InjOn lam (Icc 0 1) ∧ lam 0 = α 0 ∧
      (∀ u ∈ Icc s₂ 1, lam u = β u) ∧ ∀ u ∈ Ioc 0 s₂, lam u ∈ α '' Ioc 0 1 := by
  have hA : IsCompact (α '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hα
  have hT : IsCompact (Icc s₁ 1 ∩ β ⁻¹' (α '' Icc 0 1)) :=
    isCompact_Icc.of_isClosed_subset (hβ.preimage_isClosed_of_isClosed isClosed_Icc hA.isClosed) inter_subset_left
  obtain ⟨s₂, ⟨hs2, v, hv, hve⟩, hmax⟩ := hT.exists_isGreatest
    ⟨s₁, ⟨le_rfl, hs1⟩, 1, ⟨zero_le_one, le_rfl⟩, he.symm⟩
  have hs20 : 0 < s₂ := hs0.trans_le hs2.1
  have hs21 : s₂ < 1 := lt_of_le_of_ne hs2.2 fun e => h1 ⟨v, hv, by rw [hve, e]⟩
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e => h0 s₂ hs2 (by rw [← hve, ← e])
  have hoff : ∀ u ∈ Icc s₁ 1, s₂ < u → β u ∉ α '' Icc 0 1 := fun u hu h k => not_lt.2 (hmax ⟨hu, k⟩) h
  set lam : ℝ → X := fun u => if u ≤ s₂ then α (u * (v / s₂)) else β u with hlam
  have l1 : ∀ u ∈ Icc 0 s₂, lam u = α (u * (v / s₂)) := fun u hu => ite_eq_left hu.2
  have e2 : lam s₂ = β s₂ := by
    rw [l1 s₂ ⟨hs20.le, le_rfl⟩, mul_div_cancel₀ _ hs20.ne', hve]
  have l2 : ∀ u ∈ Icc s₂ 1, lam u = β u := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · exact e2
    · exact ite_eq_right (not_le.2 h)
  have m1 : ∀ u ∈ Icc 0 s₂, u * (v / s₂) ∈ Icc (0:ℝ) 1 := fun u hu => by
    refine ⟨mul_nonneg hu.1 (div_nonneg hv.1 hs20.le), ?_⟩
    rw [mul_div_assoc', div_le_one hs20]
    nlinarith [hu.1, hu.2, hv.1, hv.2]
  have i1 : InjOn lam (Icc 0 s₂) := fun x hx y hy e => by
    rw [l1 x hx, l1 y hy] at e
    exact mul_right_cancel₀ (div_pos hv0 hs20).ne' (hαi (m1 x hx) (m1 y hy) e)
  have mix : ∀ x ∈ Icc 0 s₂, ∀ y ∈ Icc (0:ℝ) 1, s₂ < y → lam x ≠ lam y := fun x hx y hy h e => by
    rw [l1 x hx, l2 y ⟨h.le, hy.2⟩] at e
    exact hoff y ⟨hs2.1.trans h.le, hy.2⟩ h (e ▸ mem_image_of_mem _ (m1 x hx))
  refine ⟨lam, s₂, ⟨hs2.1, hs21⟩, ?_, ?_, ?_, l2, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hs20.le hs21.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hα.comp (by fun_prop) m1).congr l1
    · exact (hβ.mono (Icc_subset_Icc_left hs2.1)).congr l2
  · intro x hx y hy e
    rcases le_or_gt x s₂ with h | h <;> rcases le_or_gt y s₂ with k | k
    · exact i1 ⟨hx.1, h⟩ ⟨hy.1, k⟩ e
    · exact (mix x ⟨hx.1, h⟩ y hy k e).elim
    · exact (mix y ⟨hy.1, k⟩ x hx h e.symm).elim
    · rw [l2 x ⟨h.le, hx.2⟩, l2 y ⟨k.le, hy.2⟩] at e
      exact hβi ⟨hs2.1.trans h.le, hx.2⟩ ⟨hs2.1.trans k.le, hy.2⟩ e
  · rw [l1 0 ⟨le_rfl, hs20.le⟩, zero_mul]
  · intro u hu
    rw [l1 u ⟨hu.1.le, hu.2⟩]
    exact ⟨_, ⟨mul_pos hu.1 (div_pos hv0 hs20), (m1 u ⟨hu.1.le, hu.2⟩).2⟩, rfl⟩

/-- The points `p`, `q` are the ends of a simple arc in `E`. -/
def Jn (E : Set X) (p q : X) : Prop := ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
  MapsTo γ (Icc 0 1) E

omit [T2Space X] in
theorem Jn.symm {E : Set X} {p q : X} (h : Jn E p q) : Jn E q p := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := h
  have m : ∀ u ∈ Icc (0:ℝ) 1, 1 - u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨fun u => γ (1 - u), h1.comp (by fun_prop) m, fun x hx y hy e => ?_, ?_, ?_, fun u hu => h5 (m u hu)⟩
  · have := h2 (m x hx) (m y hy) e
    linarith
  · simpa using h4
  · simpa using h3

theorem Jn.trans {A B : Set X} {p q r : X} (h : Jn A p q) (k : Jn B q r) (hpr : p ≠ r) : Jn (A ∪ B) p r := by
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := k
  by_cases h1 : r ∈ α '' Icc 0 1
  · obtain ⟨v, hv, e⟩ := h1
    have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e' => hpr (by rw [← a3, ← e, ← e'])
    have m : ∀ u ∈ Icc (0:ℝ) 1, u * v ∈ Icc (0:ℝ) 1 := fun u hu => ⟨mul_nonneg hu.1 hv.1, by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩
    exact ⟨fun u => α (u * v), a1.comp (by fun_prop) m,
      fun x hx y hy e' => mul_right_cancel₀ hv0.ne' (a2 (m x hx) (m y hy) e'), by simpa using a3, by simpa using e,
      fun u hu => Or.inl (a5 (m u hu))⟩
  by_cases h2 : p ∈ β '' Icc 0 1
  · obtain ⟨v, hv, e⟩ := h2
    have hv1 : 0 < 1 - v := sub_pos.2 (lt_of_le_of_ne hv.2 fun e' => hpr (by rw [← b4, ← e, e']))
    have m : ∀ u ∈ Icc (0:ℝ) 1, v + u * (1 - v) ∈ Icc (0:ℝ) 1 := fun u hu =>
      ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2]⟩
    exact ⟨fun u => β (v + u * (1 - v)), b1.comp (by fun_prop) m,
      fun x hx y hy e' => mul_right_cancel₀ hv1.ne' (add_left_cancel (b2 (m x hx) (m y hy) e')), by simpa using e,
      by simpa using b4, fun u hu => Or.inr (b5 (m u hu))⟩
  have m : ∀ u ∈ Icc (1 / 2 : ℝ) 1, 2 * u - 1 ∈ Icc (0:ℝ) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨lam, s₂, hs, c1, c2, c3, c4, c5⟩ := splice (α := α) (β := fun u => β (2 * u - 1)) (s₁ := 1 / 2) a1 a2
    (by norm_num) (by norm_num) (b1.comp (by fun_prop) m) (fun x hx y hy e => by
      have := b2 (m x hx) (m y hy) e
      linarith) (by norm_num [b3, a4]) (fun u hu e => h2 ⟨_, m u hu, by rw [← a3, ← e]⟩) (by
      norm_num [b4]
      intro x hx hx' e
      exact h1 ⟨x, ⟨hx, hx'⟩, e⟩)
  refine ⟨lam, c1, c2, c3.trans a3, ?_, fun u hu => ?_⟩
  · rw [c4 1 ⟨hs.2.le, le_rfl⟩]
    norm_num [b4]
  · rcases le_or_gt u s₂ with h | h
    · rcases hu.1.eq_or_lt with rfl | h0
      · exact Or.inl (c3 ▸ a5 ⟨le_rfl, zero_le_one⟩)
      · obtain ⟨v, hv, e⟩ := c5 u ⟨h0, h⟩
        exact Or.inl (e ▸ a5 (Ioc_subset_Icc_self hv))
    · rw [c4 u ⟨h.le, hu.2⟩]
      exact Or.inr (b5 (m u ⟨hs.1.trans h.le, hu.2⟩))


omit [T2Space X] in
theorem Jn.mono {E F : Set X} {p q : X} (h : Jn E p q) (hs : E ⊆ F) : Jn F p q := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨γ, h1, h2, h3, h4, fun u hu => hs (h5 hu)⟩

omit [T2Space X] in
/-- A part of an injective path. -/
theorem jn_seg {F : ℝ → X} {a b : ℝ} (hab : a < b) (hF : ContinuousOn F (Icc a b)) (hi : InjOn F (Icc a b)) : Jn (F '' Icc a b) (F a) (F b) := by
  have m : ∀ u ∈ Icc (0:ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  refine ⟨fun u => F (a + (b - a) * u), hF.comp (by fun_prop) m, fun x hx y hy e => ?_, by simp, by simp, fun u hu => mem_image_of_mem _ (m u hu)⟩
  have h := hi (m x hx) (m y hy) e
  have h1 : 0 < b - a := sub_pos.2 hab
  exact mul_left_cancel₀ h1.ne' (add_left_cancel h)

/-- Arcs which may be points. -/
def Wj (E : Set X) (p q : X) : Prop := (p = q ∧ p ∈ E) ∨ Jn E p q

omit [T2Space X] in
theorem Wj.symm {E : Set X} {p q : X} (h : Wj E p q) : Wj E q p := h.imp (fun ⟨e, h⟩ => ⟨e.symm, e ▸ h⟩) Jn.symm

omit [T2Space X] in
theorem Wj.mono {E F : Set X} {p q : X} (h : Wj E p q) (hs : E ⊆ F) : Wj F p q := h.imp (fun h => ⟨h.1, hs h.2⟩) fun h => h.mono hs

omit [T2Space X] in
theorem Jn.left {E : Set X} {p q : X} (h : Jn E p q) : p ∈ E := by
  obtain ⟨γ, -, -, rfl, -, h5⟩ := h
  exact h5 ⟨le_rfl, zero_le_one⟩

theorem Wj.trans {A B : Set X} {p q r : X} (h : Wj A p q) (k : Wj B q r) : Wj (A ∪ B) p r := by
  rcases h with ⟨rfl, h⟩ | h
  · exact k.mono subset_union_right
  rcases k with ⟨rfl, k⟩ | k
  · exact Or.inr (h.mono subset_union_left)
  by_cases e : p = r
  · exact Or.inl ⟨e, Or.inl h.left⟩
  · exact Or.inr (h.trans k e)

omit [T2Space X] in
/-- A part of an injective path, in any order. -/
theorem wj_seg {F : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (hi : InjOn F (Icc a b)) : Wj (F '' Icc a b) (F a) (F b) := by
  rcases hab.eq_or_lt with rfl | h
  · exact Or.inl ⟨rfl, mem_image_of_mem _ ⟨le_rfl, le_rfl⟩⟩
  · exact Or.inr (jn_seg h hF hi)

end Join

open IGBlueprint.R11w.Rrd (crosscut') in
open IGBlueprint.Lib.N11_4Rch (turn_turn turn_inj) in
/-- **Two sides.** A connected set which holds the tip and the goal is off no arc which joins the two sides of the line. -/
theorem two_sides {e : End} {Φ : SphereMap} {V N A : Set Sph} (hΦ : Extended Φ half V) (hVh : V ⊆ half) (hg : Φ pole = e.turn (pt 0))
    (hN : IsPreconnected N) (hNV : Disjoint N V) (hAV : Disjoint A V) (hAN : Disjoint A N) (h0 : Φ (pt 0) ∈ N) (h1 : Φ pole ∈ N)
    {s : Side} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Wj A (Φ (realPt (s.sign * x))) (Φ (realPt (s.opp.sign * y)))) : False := by
  -- the turn which takes the goal to the pole
  obtain ⟨e', he'⟩ : ∃ e' : End, e'.turn (e.turn (pt 0)) = pole := by
    cases e
    · exact ⟨.top, N33_1Fin.exchange_zero⟩
    · exact ⟨.bottom, N33_1Fin.exchange_zero⟩
  have hψ := N77_3Fin.Sup.ext_post hΦ (turnHomeo e') (N11_4FrC.turn_holo e')
  have hm : ∀ (A : Set Sph) (p : Sph), p ∈ turnHomeo e' '' A ↔ e'.turn p ∈ A := fun A p => by
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [show e'.turn (turnHomeo e' q) = q from turn_turn _ _]
    · exact fun h => ⟨_, h, turn_turn _ _⟩
  have hV : pole ∉ turnHomeo e' '' V := fun h =>
    N17_2Comp.pole_not_mem_half ((turn_mem_half e' _).1 (hVh ((hm _ _).1 h)))
  have hN' : IsPreconnected (turnHomeo e' '' N) := hN.image _ (turnHomeo e').continuous.continuousOn
  have hNV' : Disjoint (turnHomeo e' '' N) (turnHomeo e' '' V) := (disjoint_image_iff (turnHomeo e').injective).2 hNV
  have hfin : ∀ p ∈ A, e'.turn p ≠ pole := fun p hp k => by
    have : p = Φ pole := turn_inj e' (by rw [k, hg, he'])
    exact disjoint_left.1 hAN hp (this ▸ h1)
  have ord : (s.sign * x < 0 ∧ 0 < s.opp.sign * y) ∨ (s.opp.sign * y < 0 ∧ 0 < s.sign * x) := by
    cases s
    · exact Or.inl ⟨by simp [Side.sign, hx], by simp [Side.sign, Side.opp, hy]⟩
    · exact Or.inr ⟨by simp [Side.sign, Side.opp, hy], by simp [Side.sign, hx]⟩
  have hb : turnHomeo e' (Φ (realPt 0)) ∈ turnHomeo e' '' N := mem_image_of_mem _ (by rw [N7_3Fin.realPt_zero]; exact h0)
  have hd : turnHomeo e' (Φ pole) ∈ turnHomeo e' '' N := mem_image_of_mem _ h1
  rcases h with ⟨hp, hA⟩ | ⟨F, F1, F2, F3, F4, F5⟩
  · have hv : pt (value (e'.turn (Φ (realPt (s.sign * x))))) = e'.turn (Φ (realPt (s.sign * x))) := N17_2Chart.pt_value (hfin _ hA)
    have k1 : pt (value (e'.turn (Φ (realPt (s.sign * x))))) ∉ turnHomeo e' '' V := by
      rw [hv, hm, turn_turn]; exact fun k => disjoint_left.1 hAV hA k
    have k2 : pt (value (e'.turn (Φ (realPt (s.sign * x))))) ∉ turnHomeo e' '' N := by
      rw [hv, hm, turn_turn]; exact fun k => disjoint_left.1 hAN hA k
    rcases ord with ⟨o1, o2⟩ | ⟨o1, o2⟩
    · exact loop hψ hV o1 o2 hv.symm (by rw [hv, hp]; rfl) k1 hN' hNV' k2 hb hd
    · exact loop hψ hV o1 o2 (by rw [hv, hp]; rfl) hv.symm k1 hN' hNV' k2 hb hd
  · have hτ : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (e'.turn (F t))) = e'.turn (F t) := fun t ht => N17_2Chart.pt_value (hfin _ (F5 ht))
    refine crosscut' hψ hV ord (τ := fun t => value (e'.turn (F t))) ?_ ?_ ?_ ?_ (fun t ht h => ?_) hN' hNV' (fun t ht h => ?_) hb hd
    · intro t ht
      refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin _ (F5 ht))) ?_
      exact (turnHomeo e').continuous.continuousAt.comp_continuousWithinAt (F1 t ht)
    · intro t ht t' ht' h
      exact F2 ht ht' (turn_inj e' (by rw [← hτ t ht, ← hτ t' ht', show value _ = value _ from h]))
    · show e'.turn _ = pt (value (e'.turn (F 0)))
      rw [hτ 0 ⟨le_rfl, zero_le_one⟩, F3]
    · show e'.turn _ = pt (value (e'.turn (F 1)))
      rw [hτ 1 ⟨zero_le_one, le_rfl⟩, F4]
    · rw [hτ t ht, hm, turn_turn] at h
      exact disjoint_left.1 hAV (F5 ht) h
    · rw [hτ t ht, hm, turn_turn] at h
      exact disjoint_left.1 hAN (F5 ht) h

open IGBlueprint.R11w.Rrd (cross) in
/-- **One side.** An arc from the goal to the point over `x` separates the tip from the points over larger places. -/
theorem past {e : End} {Φ : SphereMap} {V N A : Set Sph} (hΦ : Extended Φ half V) (hVh : V ⊆ half) (hg : Φ pole = e.turn (pt 0))
    (hN : IsPreconnected N) (hNV : Disjoint N V) (hAV : Disjoint A V) (hAN : Disjoint A N) (hA : e.turn pole ∉ A) (s : Side) {x x' : ℝ} (hx : 0 < x)
    (hxx : x < x') (h : Jn A (e.turn (pt 0)) (Φ (realPt (s.sign * x)))) (h0 : Φ (pt 0) ∈ N) (h1 : Φ (realPt (s.sign * x')) ∈ N) : False := by
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := h
  exact cross hΦ hVh hg s hx hxx one_pos F1 F2 F3 (fun u hu k => hA (k ▸ F5 hu)) (fun u hu k => disjoint_left.1 hAV (F5 hu) k) F4.symm hN hNV
    (fun u hu k => disjoint_left.1 hAN (F5 hu) k) h0 h1

end IGBlueprint.Lib.N11_4Tgn
