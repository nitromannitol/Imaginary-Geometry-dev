import IGBlueprint.Lib.N11_4SqfStp

/-! # Node 11.4, the middle of a walk, `EdgeStep`: the order along the two sides of the line

Plane topology without charts and without labels. `Ln D H`: the closed line `H` on `[-1, 1]`, with both ends at one point, along which a loop separates.
`mono`: a side of the line which stays on a simple arc `c` between the ends of `c` runs once along `c`.
`gl`: two simple arcs with one common point, one after the other. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib

/-- The line with its end, along which a loop separates. -/
structure Ln (D : Set Sph) (H : ℝ → Sph) : Prop where
  cont : ContinuousOn H (Icc (-1) 1)
  ends : H (-1) = H 1
  sep : ∀ r₁ r r₂ : ℝ, -1 ≤ r₁ → r₁ < r → r < r₂ → r₂ ≤ 1 → H r₁ = H r₂ → ∀ K : Set Sph, IsPreconnected K → Disjoint K D → H r₁ ∉ K → H r ∈ K → H 1 ∈ K → False

theorem Ln.neg {D : Set Sph} {H : ℝ → Sph} (h : Ln D H) : Ln D fun r => H (-r) where
  cont := h.cont.comp continuous_neg.continuousOn fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  ends := by rw [neg_neg]; exact h.ends.symm
  sep r₁ r r₂ a b c d e K k1 k2 k3 k4 k5 := h.sep (-r₂) (-r) (-r₁) (by linarith) (by linarith) (by linarith) (by linarith) e.symm K k1 k2 (e ▸ k3) k4 (h.ends ▸ k5)

/-- A path from one closed set to another, in their union, has a point in both. -/
theorem meet {H : ℝ → Sph} {u w : ℝ} (huw : u ≤ w) (hc : ContinuousOn H (Icc u w)) {S T : Set Sph} (hS : IsClosed S) (hT : IsClosed T)
    (h : ∀ r ∈ Icc u w, H r ∈ S ∪ T) (hu : H u ∈ S) (hw : H w ∈ T) : ∃ r ∈ Icc u w, H r ∈ S ∧ H r ∈ T := by
  obtain ⟨_, ⟨r, hr, rfl⟩, k⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc.image H hc) S T hS hT (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)
    ⟨_, ⟨u, left_mem_Icc.2 huw, rfl⟩, hu⟩ ⟨_, ⟨w, right_mem_Icc.2 huw, rfl⟩, hw⟩
  exact ⟨r, hr, k⟩

theorem arc_cl {c : ℝ → Sph} {a b x y : ℝ} (hc : ContinuousOn c (Icc a b)) (hx : a ≤ x) (hy : y ≤ b) : IsClosed (c '' Icc x y) :=
  (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hx hy))).isClosed

/-- A simple arc off `D` which carries the side `[0, 1]` of the line. -/
structure On (D : Set Sph) (H c : ℝ → Sph) (a b : ℝ) : Prop where
  ln : Ln D H
  le : a ≤ b
  cont : ContinuousOn c (Icc a b)
  inj : InjOn c (Icc a b)
  off : ∀ p ∈ Icc a b, c p ∉ D
  sub : ∀ r ∈ Icc (0 : ℝ) 1, ∃ p ∈ Icc a b, H r = c p
  zero : H 0 = c a
  one : H 1 = c b

variable {D : Set Sph} {H c : ℝ → Sph} {a b : ℝ}

theorem On.hit (h : On D H c a b) {u w p p' q : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ 1) (hp : p ∈ Icc a b) (hp' : p' ∈ Icc a b) (eu : H u = c p) (ew : H w = c p')
    (h1 : p ≤ q) (h2 : q ≤ p') : ∃ r ∈ Icc u w, H r = c q := by
  have hq : q ∈ Icc a b := ⟨hp.1.trans h1, h2.trans hp'.2⟩
  obtain ⟨r, hr, ⟨x, hx, ex⟩, y, hy, ey⟩ := meet (S := c '' Icc a q) (T := c '' Icc q b) huw (h.ln.cont.mono (Icc_subset_Icc (by linarith) hw))
    (arc_cl h.cont le_rfl hq.2) (arc_cl h.cont hq.1 le_rfl) (fun r hr => by
      obtain ⟨x, hx, ex⟩ := h.sub r ⟨hu.trans hr.1, hr.2.trans hw⟩
      rcases le_total x q with k | k
      · exact .inl ⟨x, ⟨hx.1, k⟩, ex.symm⟩
      · exact .inr ⟨x, ⟨k, hx.2⟩, ex.symm⟩) ⟨p, ⟨hp.1, h1⟩, eu.symm⟩ ⟨p', ⟨h2, hp'.2⟩, ew.symm⟩
  have e := h.inj ⟨hx.1, hx.2.trans hq.2⟩ ⟨hq.1.trans hy.1, hy.2⟩ (ex.trans ey.symm)
  have e2 : x = q := le_antisymm hx.2 (e ▸ hy.1)
  exact ⟨r, hr, by rw [← ex, e2]⟩

theorem On.surj (h : On D H c a b) {q : ℝ} (hq : q ∈ Icc a b) : ∃ r ∈ Icc (0 : ℝ) 1, H r = c q :=
  h.hit le_rfl zero_le_one le_rfl ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.zero h.one hq.1 hq.2

/-- **The side runs once along the arc.** -/
theorem On.mono (h : On D H c a b) {u w p p' : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ 1) (hp : p ∈ Icc a b) (hp' : p' ∈ Icc a b) (eu : H u = c p) (ew : H w = c p') :
    p ≤ p' := by
  by_contra k
  push Not at k
  obtain ⟨r, hr, e⟩ := h.hit le_rfl hu (huw.trans hw) ⟨le_rfl, h.le⟩ hp h.zero eu hp'.1 k.le
  have hru : r < u := hr.2.lt_of_ne fun k' => k.ne (h.inj hp' hp (by rw [← e, k', eu]))
  have huw' : u < w := huw.lt_of_ne fun k' => k.ne (h.inj hp' hp (by rw [← ew, ← k', eu]))
  refine h.ln.sep r u w (by linarith [hr.1]) hru huw' hw (e.trans ew.symm) (c '' Ioc p' b)
    (isPreconnected_Ioc.image _ (h.cont.mono fun x hx => ⟨hp'.1.trans hx.1.le, hx.2⟩)) ?_ ?_ (eu ▸ ⟨p, ⟨k, hp.2⟩, rfl⟩) (h.one ▸ ⟨b, ⟨k.trans_le hp.2, le_rfl⟩, rfl⟩)
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact h.off x ⟨hp'.1.trans hx.1.le, hx.2⟩
  · rintro ⟨x, hx, ex⟩
    exact hx.1.ne (h.inj hp' ⟨hp'.1.trans hx.1.le, hx.2⟩ (by rw [ex, e]))

/-- The arc `P` back from its end to the parameter `s`, then the arc `F` from the parameter `t` on. -/
def gl (P F : ℝ → Sph) (s t r : ℝ) : Sph := if r ≤ 0 then P (s - r) else F (t + r)

variable {P F : ℝ → Sph} {s t : ℝ}

theorem gl_neg {r : ℝ} (h : r ≤ 0) : gl P F s t r = P (s - r) := ite_eq_left h
theorem gl_pos (e : P s = F t) {r : ℝ} (h : 0 ≤ r) : gl P F s t r = F (t + r) := by
  rcases h.eq_or_lt with rfl | h
  · rw [gl_neg le_rfl, sub_zero, add_zero, e]
  · exact ite_eq_right (not_le.2 h)

theorem gl_cont (hP : ContinuousOn P (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (e : P s = F t) :
    ContinuousOn (gl P F s t) (Icc (s - 1) (1 - t)) := by
  have h1 : ContinuousOn (gl P F s t) (Icc (s - 1) 0) := (hP.comp (f := fun r => s - r) (by fun_prop) fun r hr => ⟨by linarith [hr.2, hs.1], by linarith [hr.1]⟩).congr
    fun r hr => gl_neg hr.2
  have h2 : ContinuousOn (gl P F s t) (Icc 0 (1 - t)) := (hF.comp (f := fun r => t + r) (by fun_prop) fun r hr => ⟨by linarith [hr.1, ht.1], by linarith [hr.2]⟩).congr
    fun r hr => gl_pos e hr.1
  rw [← Icc_union_Icc_eq_Icc (sub_nonpos.2 hs.2) (sub_nonneg.2 ht.2)]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

theorem gl_inj (hP : InjOn P (Icc 0 1)) (hF : InjOn F (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (e : P s = F t)
    (hd : ∀ p ∈ Icc s 1, ∀ q ∈ Icc t 1, P p = F q → p = s ∧ q = t) : InjOn (gl P F s t) (Icc (s - 1) (1 - t)) := by
  have key : ∀ x ∈ Icc (s - 1) (1 - t), ∀ y ∈ Icc (s - 1) (1 - t), x ≤ 0 → 0 ≤ y → gl P F s t x = gl P F s t y → x = y := by
    intro x hx y hy h0 h1 k
    rw [gl_neg h0, gl_pos e h1] at k
    have := hd _ ⟨by linarith, by linarith [hx.1]⟩ _ ⟨by linarith, by linarith [hy.2]⟩ k
    linarith [this.1, this.2]
  intro x hx y hy k
  rcases le_total x 0 with h | h <;> rcases le_total y 0 with h' | h'
  · rw [gl_neg h, gl_neg h'] at k
    have := hP ⟨by linarith [hs.1], by linarith [hx.1]⟩ ⟨by linarith [hs.1], by linarith [hy.1]⟩ k
    linarith
  · exact key x hx y hy h h' k
  · exact (key y hy x hx h' h k.symm).symm
  · rw [gl_pos e h, gl_pos e h'] at k
    have := hF ⟨by linarith [ht.1], by linarith [hx.2]⟩ ⟨by linarith [ht.1], by linarith [hy.2]⟩ k
    linarith

/-- The side runs along `gl`. -/
theorem On.gl (hl : Ln D H) (hP : ContinuousOn P (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1)) (iP : InjOn P (Icc 0 1)) (iF : InjOn F (Icc 0 1))
    (dP : ∀ p ∈ Icc (0 : ℝ) 1, P p ∉ D) (dF : ∀ p ∈ Icc (0 : ℝ) 1, F p ∉ D) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (e : P s = F t)
    (hd : ∀ p ∈ Icc s 1, ∀ q ∈ Icc t 1, P p = F q → p = s ∧ q = t) (h0 : H 0 = P 1) (h1 : H 1 = F 1)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, (∃ p ∈ Icc s 1, H r = P p) ∨ ∃ q ∈ Icc t 1, H r = F q) : On D H (gl P F s t) (s - 1) (1 - t) where
  ln := hl
  le := by linarith [hs.2, ht.2]
  cont := gl_cont hP hF hs ht e
  inj := gl_inj iP iF hs ht e hd
  off r hr := by
    rcases le_total r 0 with h | h
    · rw [gl_neg h]; exact dP _ ⟨by linarith [hs.1], by linarith [hr.1]⟩
    · rw [gl_pos e h]; exact dF _ ⟨by linarith [ht.1], by linarith [hr.2]⟩
  sub r hr := by
    rcases hb r hr with ⟨p, hp, k⟩ | ⟨q, hq, k⟩
    · exact ⟨s - p, ⟨by linarith [hp.2], by linarith [hp.1, ht.2]⟩, by rw [gl_neg (by linarith [hp.1]), k]; congr 1; ring⟩
    · exact ⟨q - t, ⟨by linarith [hq.1, hs.2], by linarith [hq.2]⟩, by rw [gl_pos e (by linarith [hq.1]), k]; congr 1; ring⟩
  zero := by rw [gl_neg (by linarith [hs.2]), h0]; congr 1; ring
  one := by rw [gl_pos e (by linarith [ht.2]), h1]; congr 1; ring

end IGBlueprint.Lib.N11_4Sqf
