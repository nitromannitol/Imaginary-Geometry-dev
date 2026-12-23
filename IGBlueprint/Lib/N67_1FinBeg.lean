import IGBlueprint.Lib.N67_1FinRls
import IGBlueprint.Lib.N47_4FinTls
import IGBlueprint.Lib.N56_9FinArmTop

/-!
# Node 67.1: the two sheets start together

The image of a bank up to the real line is an ordinary ray, and the two ordinary rays are exchanged. So the lifts up to this time differ by a translation (`lift_tr`), and
the common landing determines it (`Two.gap_step`): `Two.start_common`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Meet Ahead arc_simple)
open IGBlueprint.Lib.N57_2Fin (wp)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} {g : HField} {s : Side} {c c' : Curve} {φ φ' : ℝ → ℝ}

theorem neg_inv_inv_c : -(-u⁻¹)⁻¹ = u := by rw [inv_neg, neg_neg, inv_inv]

theorem run_p0 (d : Curve) (a b : ℝ) : (d.part a b).run 0 = d.run a := N47_3Fin.run_part_zero d a b

theorem run_p1 (d : Curve) (a b : ℝ) : (d.part a b).run 1 = d.run b := N47_3Fin.run_part_one d a b

theorem out_zero (hu : u ∈ H) : coverOut u (pt 0) = pt (-u⁻¹) := by
  show exchange (coverIn u (pt 0)) = _
  rw [N56_9Fin.coverIn_zero, N33_1Fin.exchange_pt (h_ne hu)]

/-- **The first real time of a bank**, if the ray does not end at infinity. -/
theorem Sheet.first (h : Sheet C K w z u g s c) (p : Pic (coverOut u) c φ) (sp : StrictMonoOn φ (Icc 0 1))
    (hn : ((c.map (coverOut u)).through (frontier half)).run 1 ≠ pole) : ∃ t₀ ∈ Ioo (0 : ℝ) 1, (∀ r ∈ Ioo 0 t₀, c.run r ∈ half) ∧ c.run t₀ ∉ half ∧
      (c.map (coverOut u)).through (frontier half) = (c.part 0 t₀).map (coverOut u) := by
  set X := c.map (coverOut u) with hX
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have x1 : X.run 1 = pole := by rw [(map_ends h.cont).2, h.fin, N65_4Fin.out_pole h.up]
  have x0 : X.run 0 ∈ half := by rw [(map_ends h.cont).1, h.start, out_zero h.up]; exact ⟨_, inv_uh h.up, rfl⟩
  have off : ∀ {x : Sph}, x ∈ half → x ∉ frontier half := fun {x} h1 h2 => by
    rw [N36_2Fin.isOpen_half.frontier_eq] at h2; exact h2.2 h1
  obtain ⟨f2, f1, -, f4⟩ := N47_4Fin.run_firstTime_mem (Y := X) (A := frontier half) isClosed_frontier I1 (by rw [x1]; exact N17_2Far.pole_mem_frontier)
  have hth : X.through (frontier half) = X.part 0 (X.firstTime (frontier half)) := rfl
  set τ := X.firstTime (frontier half) with hτ
  rw [hth, run_p1] at hn
  obtain ⟨t₀, ht₀, e⟩ := p.surj le_rfl zero_le_one le_rfl (x := τ) (by rw [p.zero, p.one]; exact f1)
  have h0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e0 => off x0 (by rw [← p.zero, e0, e]; exact f2)
  have h1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun e0 => hn (by rw [← e, e0, p.one]; exact x1)
  refine ⟨t₀, ⟨h0, h1⟩, fun r hr => ?_, fun hh => ?_, ?_⟩
  · have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans h1.le⟩
    rcases h.cases ⟨hr.1, hr.2.trans h1⟩ with h2 | ⟨ζ, y, -, h2⟩
    · exact h2
    · have h3 : φ r < τ := e ▸ sp hr1 ht₀ hr.2
      refine absurd (f4 _ (p.mem hr1) ?_) (not_le.2 h3)
      rw [p.run r hr1, h2]; exact N56_9Fin.real_front y
  · refine off (cover_half h.up hh) ?_
    rw [← p.run t₀ ht₀, e]; exact f2
  · rw [hth, ← e]
    have := p.part 0 t₀ le_rfl ht₀.1 ht₀.2
    rwa [p.zero] at this

/-- The two images avoid `0`, so the two rays do not end at infinity. -/
theorem Sheet.off_zero (h : Sheet C K w z u g s c) (p : Pic (coverOut u) c φ) : ∀ r ∈ Icc (0 : ℝ) 1, (c.map (coverOut u)).run r ≠ pt 0 := fun r hr => by
  obtain ⟨t, ht, rfl⟩ := p.surj le_rfl zero_le_one le_rfl (x := r) (by rw [p.zero, p.one]; exact hr)
  rw [p.run t ht]; exact h.miss t ht

/-- **The two banks start together**, for the translation `gap u (s.select 0 1)`. -/
theorem Two.start_common (h : Two C K w z u g s c c') : ∃ φ η κ ψ φ', Sq u (s.select 0 1) c φ η κ ψ ∧ Pic (coverOut (-u⁻¹)) c' φ' ∧ StrictMonoOn φ' (Icc 0 1) ∧
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ v₀ ∈ Ioo (0 : ℝ) 1, (∀ r ∈ Ioo 0 t₀, c.run r ∈ half) ∧
      (c.map (tr (gap u (s.select 0 1)))).part 0 (η t₀) = c'.part 0 v₀ := by
  obtain ⟨φ, pφ, sφ⟩ := h.one.pic
  obtain ⟨φ', p', s'⟩ := h.two.pic
  have e0 : (c'.map (coverOut (-u⁻¹))).through (frontier half) = ((c.map (coverOut u)).through (frontier half)).map exchange := by
    rw [h.one.stem, h.two.stem, neg_inv_inv_c, h.stem]
  have e1 : ((c'.map (coverOut (-u⁻¹))).through (frontier half)).run 1 = exchange (((c.map (coverOut u)).through (frontier half)).run 1) := by
    rw [e0, (map_ends ex_cont.continuousOn).2]
  have th : ∀ X : Curve, ∃ r ∈ Icc (0 : ℝ) 1, (X.through (frontier half)).run 1 = X.run r := fun X =>
    ⟨_, N56_9Fin.firstTime_mem_I X _, run_p1 ..⟩
  obtain ⟨t₀, ht₀, a1, a2, a3⟩ := h.one.first pφ sφ fun e => by
    obtain ⟨r, hr, e2⟩ := th (c'.map (coverOut (-u⁻¹)))
    rw [e1, e, N17_2Ends.exchange_pole] at e2
    exact h.two.off_zero p' r hr e2.symm
  obtain ⟨v₀, hv₀, b1, b2, b3⟩ := h.two.first p' s' fun e => by
    obtain ⟨r, hr, e2⟩ := th (c.map (coverOut u))
    rw [e1] at e
    refine h.one.off_zero pφ r hr ?_
    rw [← e2, ← N3_2.exchange_exchange (((c.map (coverOut u)).through (frontier half)).run 1), e, N17_2Ends.exchange_pole]
  have pt0 : ∀ {d : Curve} {t : ℝ}, d.run 0 = pt 0 → (d.part 0 t).run 0 = pt 0 := fun {d t} e => by rw [run_p0, e]
  have s1 := arc_simple h.one.simple le_rfl ht₀.1 ht₀.2.le
  have s2 := arc_simple h.two.simple le_rfl hv₀.1 hv₀.2.le
  obtain ⟨n, hn⟩ := lift_tr h.one.up s1 s2 (ne_of_start s1 (pt0 h.one.start)) (ne_of_start s2 (pt0 h.two.start))
    (h.one.cont.mono (part_sub le_rfl ht₀.1.le ht₀.2.le)) (h.two.cont.mono (part_sub le_rfl hv₀.1.le hv₀.2.le)) (by rw [← b3, e0, a3])
  obtain ⟨φ, η, κ, ψ, q⟩ := h.one.square n
  have ht' : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
  have hp : (c.map (tr (gap u n))).part 0 (η t₀) = c'.part 0 v₀ := by
    have := q.pη.part 0 t₀ le_rfl ht₀.1.le ht₀.2.le
    rw [q.pη.zero] at this
    rw [this, hn]
  rcases h.one.cases ht₀ with h1 | ⟨ζ, y, h1, h2⟩
  · exact absurd h1 a2
  have hk := h.gap_step q p' s' ht₀ hv₀ ⟨0, ⟨le_rfl, (q.pη.inner q.sη ht₀).1⟩, 0, ⟨le_rfl, hv₀.1⟩, hp⟩ h1 h2 (q.pφ.inner q.sφ ht₀).1 fun r hr => by
    obtain ⟨r', hr', rfl⟩ := q.pφ.surj le_rfl ht₀.1.le ht₀.2.le (x := r) ⟨q.pφ.zero.le.trans hr.1.le, hr.2.le⟩
    have g1 : 0 < r' := lt_of_le_of_ne hr'.1 fun e => by rw [← e, q.pφ.zero] at hr; exact lt_irrefl _ hr.1
    have g2 : r' < t₀ := lt_of_le_of_ne hr'.2 fun e => by rw [e] at hr; exact lt_irrefl _ hr.2
    exact h.one.run_half q.pφ ⟨hr'.1, hr'.2.trans ht₀.2.le⟩ (a1 r' ⟨g1, g2⟩)
  subst hk
  exact ⟨φ, η, κ, ψ, φ', q, p', s', t₀, ht₀, v₀, hv₀, a1, hp⟩

end IGBlueprint.Lib.N67_1Fin
