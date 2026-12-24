import IGBlueprint.Lib.N11_4SqfPln

/-! # Node 11.4, the middle of a walk, `EdgeStep`: the order on the side of the flank

`f₁`: what is seen on the path before a point of the path is later on the path. `f₂`: after a point of the flank off the path only later points of the flank
are seen, off the path. `f₃`: if the end of the path is on the flank then this side sees the flank after it only. `f₄`: the flank seen before a point of the flank
off the path is earlier on the flank. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf.Pl
open IGBlueprint IGBlueprint.Lib

local notation "I" => Icc (0 : ℝ) 1

variable {D : Set Sph} {H P F X : ℝ → Sph}

/-- The side of the flank as one arc. -/
theorem onF (h : Pl D H P F X) : ∃ s ∈ I, ∃ t ∈ I, P s = F t ∧ (∀ p ∈ Ioc s 1, ∀ q ∈ I, P p ≠ F q) ∧ (∀ q ∈ I, t < q → F q ∉ P '' I) ∧
    On D (fun r => H (-r)) (gl P F s t) (s - 1) (1 - t) := by
  obtain ⟨s, hs, t, ht, e, h1, hl⟩ := h.exists_last
  have hfr := h.last_free hs ht e h1 hl
  refine ⟨s, hs, t, ht, e, hfr, hl, On.gl h.ln.neg h.cP h.cF h.iP h.iF h.dP h.dF hs ht e (fun p hp q hq k => ?_) (by rw [neg_zero, h.H0]) ?_ (h.last_sub hs ht e h1 hl)⟩
  · have hpI : p ∈ I := ⟨hs.1.trans hp.1, hp.2⟩
    have hqI : q ∈ I := ⟨ht.1.trans hq.1, hq.2⟩
    have hp' : p = s := le_antisymm (not_lt.1 fun k' => hfr p ⟨k', hp.2⟩ q hqI k) hp.1
    exact ⟨hp', h.iF hqI ht (by rw [← k, hp', e])⟩
  · rw [h.F1, ← h.H1, ← h.ln.ends]

/-- The place on the arc of a point of the path. -/
theorem plP {s t p x : ℝ} (h : Pl D H P F X) (hs : s ∈ I) (ht : t ∈ I) (e : P s = F t) (hl : ∀ q ∈ I, t < q → F q ∉ P '' I) (hp : p ∈ I) (hx : x ∈ Icc (s - 1) (1 - t))
    (k : gl P F s t x = P p) : x = s - p ∧ s ≤ p := by
  rcases le_total x 0 with h0 | h0
  · rw [gl_neg h0] at k
    have := h.iP ⟨by linarith [hs.1], by linarith [hx.1]⟩ hp k
    exact ⟨by linarith, by linarith⟩
  · rw [gl_pos e h0] at k
    have hI : t + x ∈ I := ⟨by linarith [ht.1], by linarith [hx.2]⟩
    have : x = 0 := le_antisymm (not_lt.1 fun k' => hl _ hI (by linarith) ⟨p, hp, k.symm⟩) h0
    subst this
    rw [add_zero, ← e] at k
    have := h.iP hs hp k
    exact ⟨by linarith, this.le⟩

/-- The place on the arc of a point of the flank. -/
theorem plF {s t q x : ℝ} (h : Pl D H P F X) (ht : t ∈ I) (e : P s = F t) (hfr : ∀ p ∈ Ioc s 1, ∀ q ∈ I, P p ≠ F q) (hq : q ∈ I)
    (hx : x ∈ Icc (s - 1) (1 - t)) (k : gl P F s t x = F q) : x = q - t ∧ t ≤ q := by
  have pos : 0 ≤ x := not_lt.1 fun h0 => by
    rw [gl_neg h0.le] at k
    exact hfr _ ⟨by linarith, by linarith [hx.1]⟩ q hq k
  rw [gl_pos e pos] at k
  have := h.iF ⟨by linarith [ht.1], by linarith [hx.2]⟩ hq k
  exact ⟨by linarith, by linarith⟩

theorem f₁ (h : Pl D H P F X) {r r' p : ℝ} (hr : r ∈ I) (hr' : r' ∈ I) (hrr : r ≤ r') (hp : p ∈ I) (e : H (-r') = P p) : ∃ p' ∈ Icc p 1, H (-r) = P p' := by
  obtain ⟨s, hs, t, ht, est, hfr, hl, o⟩ := h.onF
  obtain ⟨x, hx, k⟩ := o.sub r hr
  obtain ⟨y, hy, k'⟩ := o.sub r' hr'
  obtain ⟨e1, e2⟩ := h.plP hs ht est hl hp hy (k'.symm.trans e)
  have h1 := o.mono hr.1 hrr hr'.2 hx hy k k'
  exact ⟨s - x, ⟨by linarith, by linarith [hx.1]⟩, k.trans (gl_neg (by linarith))⟩

theorem f₂ (h : Pl D H P F X) {r r' q : ℝ} (hr : r ∈ I) (hr' : r' ∈ I) (hrr : r ≤ r') (hq : q ∈ I) (e : H (-r) = F q) (hn : H (-r) ∉ P '' I) :
    ∃ q' ∈ Icc q 1, H (-r') = F q' ∧ H (-r') ∉ P '' I := by
  obtain ⟨s, hs, t, ht, est, hfr, hl, o⟩ := h.onF
  obtain ⟨x, hx, k⟩ := o.sub r hr
  obtain ⟨y, hy, k'⟩ := o.sub r' hr'
  obtain ⟨e1, e2⟩ := h.plF ht est hfr hq hx (k.symm.trans e)
  have e3 : t < q := e2.lt_of_ne fun j => hn ⟨s, hs, by rw [e, ← j, est]⟩
  have h1 := o.mono hr.1 hrr hr'.2 hx hy k k'
  have e4 : H (-r') = F (t + y) := k'.trans (gl_pos est (by linarith))
  exact ⟨t + y, ⟨by linarith, by linarith [hy.2]⟩, e4, e4 ▸ hl _ ⟨by linarith [ht.1], by linarith [hy.2]⟩ (by linarith)⟩

theorem f₃ (h : Pl D H P F X) {q₀ : ℝ} (hq₀ : q₀ ∈ I) (e₀ : P 1 = F q₀) {r : ℝ} (hr : r ∈ I) : ∃ q ∈ Icc q₀ 1, H (-r) = F q ∧ (H (-r) ∈ P '' I → H (-r) = P 1) := by
  obtain ⟨s, hs, t, ht, est, hfr, hl, o⟩ := h.onF
  have s1 : s = 1 := le_antisymm hs.2 (not_lt.1 fun k => hfr 1 ⟨k, le_rfl⟩ q₀ hq₀ e₀)
  subst s1
  have et : t = q₀ := h.iF ht hq₀ (est.symm.trans e₀)
  subst et
  obtain ⟨x, hx, k⟩ := o.sub r hr
  have x0 : 0 ≤ x := by linarith [hx.1]
  have e4 : H (-r) = F (t + x) := k.trans (gl_pos est x0)
  refine ⟨t + x, ⟨by linarith, by linarith [hx.2]⟩, e4, fun j => ?_⟩
  have : t + x = t := le_antisymm (not_lt.1 fun k' => hl _ ⟨by linarith [ht.1], by linarith [hx.2]⟩ k' (e4 ▸ j)) (by linarith)
  rw [e4, this, est]

theorem f₄ (h : Pl D H P F X) {r r' q q' : ℝ} (hr : r ∈ I) (hr' : r' ∈ I) (hrr : r ≤ r') (hq : q ∈ I) (hq' : q' ∈ I) (e : H (-r') = F q) (e' : H (-r) = F q') :
    q' ≤ q := by
  obtain ⟨s, hs, t, ht, est, hfr, hl, o⟩ := h.onF
  obtain ⟨x, hx, k⟩ := o.sub r hr
  obtain ⟨y, hy, k'⟩ := o.sub r' hr'
  have e1 := (h.plF ht est hfr hq' hx (k.symm.trans e')).1
  have e2 := (h.plF ht est hfr hq hy (k'.symm.trans e)).1
  linarith [o.mono hr.1 hrr hr'.2 hx hy k k']

end IGBlueprint.Lib.N11_4Sqf.Pl
