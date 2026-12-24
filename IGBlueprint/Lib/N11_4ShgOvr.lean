import IGBlueprint.Lib.N11_4ShgWay
import IGBlueprint.Lib.N7_4FinBC
import IGBlueprint.Lib.N10_7Suffix

/-! # Node 11.4, the rule of a walk: whether the path is an arc is seen in the reference

`Good`: the path goes on from the first gate, and the path before the gate does not disturb it. `over_carry`: on environments with the same reference the path `m` is an
arc for both or for none, if it is `Good` for the second one. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see Over)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}
  {y y' : Env} {Y : Curve} {u : Curve × Curve} {K : Ref → Curve}

/-- The path goes on from the first gate, and what lies before the gate does not disturb it. -/
def Good (u : Curve × Curve) (m : Curve) : Prop := m.start = u.1.finish ∧ ((u.1.join m).Simple → (way u m).Simple)

theorem eq_const' {c : Curve} (h : ¬∃ t ∈ I, c.run t ≠ c.run 0) : c = Curve.const c.start ∧ c = Curve.const c.finish := by
  push Not at h
  have e : c = c.part 0 0 := by
    refine (seg_run c).trans (N5_2.ofFun_congr fun s hs => ?_)
    show c.run (0 + (1 - 0) * s) = c.run (0 + (0 - 0) * s)
    rw [sub_zero, one_mul, zero_add, sub_zero, zero_mul, add_zero]
    exact h s hs
  have e1 : c = Curve.const (c.run 0) := e.trans (N7_4.part_self_eq_const c 0)
  exact ⟨e1, e1.trans (congrArg Curve.const (h 1 I1).symm)⟩

/-- The parts of a simple curve are simple or points. -/
theorem part_cases {c : Curve} (hc : c.Simple) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (h : a ≤ b) :
    (c.part a b).Simple ∨ c.part a b = Curve.const (c.part a b).finish := by
  have e : c.part a b = seg c.run a b := rfl
  rcases h.eq_or_lt with h | h
  · subst h
    exact Or.inr (by rw [N7_4.part_self_eq_const c a, const_finish])
  · exact Or.inl (by rw [e]; exact seg_part_simple (N11_3Fin.run_cont c) (fun u hu v hv => hc hu hv) ha hb h)

/-- The two parts of a simple joined curve. -/
theorem join_cases {a b : Curve} (h : a.finish = b.start) (hs : (a.join b).Simple) :
    (a.Simple ∨ a = Curve.const a.finish) ∧ (b.Simple ∨ b = Curve.const b.finish) := by
  have cr := N11_3Fin.run_cont (a.join b)
  have gen : ∀ {x : ℝ}, x ∈ I → ∀ {p q : Curve}, seg (a.join b).run 0 x = p → seg (a.join b).run x 1 = q →
      (p.Simple ∨ p = Curve.const p.finish) ∧ (q.Simple ∨ q = Curve.const q.finish) := by
    rintro x hx p q rfl rfl
    exact ⟨part_cases hs I0 hx hx.1, part_cases hs hx I1 hx.2⟩
  by_cases ca : ∃ t ∈ I, a.run t ≠ a.run 0
  · by_cases cb : ∃ t ∈ I, b.run t ≠ b.run 0
    · obtain ⟨θ, h0, h1, hpa, hpb⟩ := N1_1J.join_parts h ca (N10_7.start_ne_finish_of_join_simple h hs cb)
      exact gen ⟨h0.le, h1.le⟩ hpa hpb
    · obtain ⟨e1, e2⟩ := eq_const' cb
      rw [e1, ← h, N8_4Fin.join_const] at hs
      exact ⟨Or.inl hs, Or.inr e2⟩
  · obtain ⟨-, e2⟩ := eq_const' ca
    refine ⟨Or.inr e2, Or.inl ?_⟩
    rw [e2, h, N7_4Fin.const_join_all] at hs
    exact hs

theorem head (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y ∈ envS Φ G w φ) : Head Φ (resY Φ.i y.1) y.2 := by
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · exact head_box T X hy hb
  · exact (head_free T X hK hy hb).1

/-- **Whether the path is an arc is seen in the reference.** -/
theorem over_carry (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y ∈ envS Φ G w φ) (hy' : y' ∈ envS Φ G w φ) (es : see y = see y')
    {m : Curve} (h : Over Φ (resY Φ.i y.1) y.2 m) (g : Good y'.2 m) : Over Φ (resY Φ.i y'.1) y'.2 m := by
  have H := head T X hK hy
  have H' := head T X hK hy'
  have e1 : y.2.1 = y'.2.1 := (Prod.ext_iff.1 es).2
  obtain ⟨h1, M, h3, h4⟩ := h
  obtain ⟨g1, g2⟩ := g
  have hm : m.start = y.2.1.finish := by rw [e1]; exact g1
  have ms : m.Simple := h4 ▸ M.simple
  have hj : (y.2.2.join y.2.1).finish = m.start := H.fin.trans hm.symm
  have s1 : (y'.2.1.join m).Simple := by
    rw [← e1]
    rcases (join_cases H.link H.simple).2 with h | h
    · refine N7_3Fin.simple_join hm.symm h ms fun p h5 h6 => N7_4Fin.join_meet hj h1 ?_ h6
      rw [N7_3Fin.trace_join H.link]; exact Or.inr h5
    · rw [h, ← hm, N7_4Fin.const_join_all]; exact ms
  obtain ⟨-, p2, p3, -⟩ := way_pieces T.geo H hm
  obtain ⟨-, q2, q3, q4⟩ := way_pieces T.geo H' g1
  have a' : Φ.arc (way y'.2 m) = m := by rw [q3, ← p3, h4]
  have c1 : Φ.cross (way y.2 m) = y.2.1 := congrArg Prod.fst p2
  have c2 : Φ.cross (way y'.2 m) = y.2.1 := (congrArg Prod.fst q2).trans e1.symm
  obtain ⟨θ, β, R, e⟩ := hK.trk y hy.1
  obtain ⟨θ', β', R', e'⟩ := hK.trk y' hy'.1
  have e0 : seg (fh Φ (resY Φ.i y.1)) θ β = seg (fh Φ (resY Φ.i y'.1)) θ' β' := by rw [e, e', es]
  refine ⟨g2 s1, ⟨q4, by rw [a']; exact ms, by rw [a']; have := M.hit; rwa [h4] at this, fun hb => ?_, fun hb => ?_, fun hb => ?_, fun hb => ?_⟩, q2, a'⟩
  · have := M.boxed₀ hb
    rw [h4, c1] at this; rw [a', c2]; exact this
  · have := M.free₀ hb
    rw [h4] at this; rw [a']
    exact free_a T.geo hy.1.2.1 hy'.1.2.1 R R' e0 hb this
  · have := M.boxed₁ hb
    rw [h4] at this; rw [a']; exact this
  · have := M.free₁ hb
    rw [h4] at this; rw [a']
    exact free_b T.geo hy.1.2.1 hy'.1.2.1 R R' e0 this

end IGBlueprint.Lib.N11_4Shg
