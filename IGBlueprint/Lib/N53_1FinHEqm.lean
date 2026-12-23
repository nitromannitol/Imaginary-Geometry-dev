import IGBlueprint.Lib.N53_1FinHPth

/-!
# Node 53.1, `HitStep`: equal marks mean equal angles

**`same_angle`**: if two arms with equal marks end on lines of two fields, the two lines have the same angle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt sample_iff)

variable {a b : OffRay} {p : Seed} {g g' : PlaneField} {θ θ' t t' : ℝ} {M N M' N' : Passage} {σ σ' : ℝ → ℝ}

/-- A late sample with its size. -/
theorem late_sample (ha : Arcy a) {s : ℝ} (hs : 0 < s) : ∃ t ≥ s, ∃ q : ℚ, a.sample q = some (a.liftedPart t) ∧ a.size t = q := by
  obtain ⟨t, ht, q, hq⟩ := exists_sample ha hs
  obtain ⟨t₁, -, h2, h3⟩ := (sample_iff ha).1 hq
  exact ⟨t, ht, q, hq, (size_of_lifted h3).symm.trans h2⟩

/-- The second entry of a mark at two samples. -/
theorem mark_at {u v : ℚ} {c d : Curve} (huv : u < v) (hc : a.sample u = some c) (hd : a.sample v = some d) (x r : ℚ) :
    (a.mark p g).2 u v x r = (d.after c).bankMark p g x r := by
  show (if u < v then _ else _) = _
  rw [ite_eq_left huv, hc, hd]
  rfl

/-- **Equal marks mean equal angles.** -/
theorem same_angle (hσ : 0 < p.σ) (ha : Arcy a) (hb : Arcy b) (h : a.mark p g = b.mark p g') (H : Gl p g θ M N) (H' : Gl p g' θ' M' N')
    (T : Tl a.u M.pos t σ) (T' : Tl b.u M'.pos t' σ') : θ = θ' := by
  have hs : a.sample = b.sample := congrArg Prod.fst h
  obtain ⟨φ, -, h1, h2, h3, h4⟩ := same_path ha hb hs
  obtain ⟨s₀, h5⟩ := (h3.eventually_ge_atTop t').exists_forall_of_atTop
  set S := max (max 0 t) s₀ with hS
  have hS0 : 0 ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hSt : t ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hSs : s₀ ≤ S := le_max_right _ _
  have T1 : Tl a.u M.pos S σ := T.later hSt
  have hm : MapsTo φ (Ici S) (Ici t') := fun s hs => h5 s (hSs.trans hs)
  have hI : Ici S ⊆ Ici (0 : ℝ) := Ici_subset_Ici.2 hS0
  have T2 : Tl a.u M'.pos S (σ' ∘ φ) := by
    refine ⟨T'.cont.comp (h1.mono hI) hm, fun s hs r hr hsr => T'.mono (hm hs) (hm hr) (h2 (hI hs) (hI hr) hsr), T'.top.comp h3, fun s hs => ?_⟩
    rw [h4 s (hS0.trans hs), T'.eq _ (hm hs)]
    rfl
  obtain ⟨t₁, ht1, q₁, hq1, hz1⟩ := late_sample ha (s := S + 1) (by linarith)
  obtain ⟨t₂, ht2, q₂, hq2, hz2⟩ := late_sample ha (s := t₁ + 1) (by linarith)
  have h12 : t₁ < t₂ := by linarith
  have hq : q₁ < q₂ := by
    have := size_lt ha (by linarith) h12
    rw [hz1, hz2] at this
    exact_mod_cast this
  have hi : InjOn a.u (Icc t₁ t₂) := fun s hs r hr hsr => by
    have e1 : S ≤ s := by linarith [hs.1]
    have e2 : S ≤ r := by linarith [hr.1]
    rw [T1.eq s e1, T1.eq r e2] at hsr
    exact T1.mono.injOn e1 e2 (H.la.line.inj hsr)
  have A : Arc ((a.liftedPart t₂).after (a.liftedPart t₁)) a.u t₁ t₂ := by
    rw [after_arc ha (by linarith) h12]
    exact arc_arc ha.1 h12 hi
  obtain ⟨x, r, m, e1, e2⟩ := two_lines H H' A T1 T2 (by linarith)
  have e3 := mark_at (p := p) (g := g) hq hq1 hq2 x r
  have e4 := mark_at (p := p) (g := g') hq (hs ▸ hq1) (hs ▸ hq2) x r
  rw [h, e4, e1, e2] at e3
  have e5 := Option.some.inj e3
  have e6 : (θ - θ') * p.σ = 0 := by linarith
  rcases mul_eq_zero.1 e6 with e7 | e7
  · linarith
  · exact absurd e7 hσ.ne'

end IGBlueprint.Lib.N53_1Fin
