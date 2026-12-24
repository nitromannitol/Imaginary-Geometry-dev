import IGBlueprint.Lib.N11_4SsrCmp

/-! # Node 11.4, `RimStep`: two posed chords which agree in a band look the same

`keep`: the order of two points which are seen is kept. A third point decides: a point of the middle and another one, or a free point of the flank and a point of the
path. `rimStep` is the end result. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Ssr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rmt IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Ssn

variable {A : Scheme} {Φ : Strand A} {Z : Set Sph} {z z' : Pt} {c : Sph} {r : ℝ} {O : Set Sph}

/-- A point which is seen, with its image. -/
def Dot (z z' : Pt) (c : Sph) (r : ℝ) (O : Set Sph) (v v' : ℝ) : Prop := ∃ I T, Grm z z' c r O v I T ∧ T v = v'

theorem Dot.band (D : Duo Φ Z z z' c r O) {v v' : ℝ} (d : Dot z z' c r O v v') :
    z'.d.f (realPt v') = z.d.f (realPt v) ∧ z.d.f (realPt v) ∈ Z ∧ z.d.f (realPt v) ≠ pt 0 ∧ z.d.f (realPt v) ≠ pole := by
  obtain ⟨I, T, G, rfl⟩ := d
  exact ⟨G.eq v G.mem, G.band D G.mem⟩

/-- The points of the middle lie on the side of the middle of all others. -/
theorem mid_rest (F : Facts Φ z) (h : Posed Φ Z z) {a b : ℝ} (a0 : z.d.f (realPt a) ≠ pt 0) (a1 : z.d.f (realPt a) ≠ pole) (b0 : z.d.f (realPt b) ≠ pt 0)
    (b1 : z.d.f (realPt b) ≠ pole) (ha : z.d.f (realPt a) ∈ z.x.openTrace) (hb : z.d.f (realPt b) ∉ z.x.openTrace) :
    (tau Φ).sign * a < (tau Φ).sign * b := by
  have ka := (kinds F h a0 a1).resolve_right fun k => k.1 ha
  have kb := ((kinds F h b0 b1).resolve_left fun k => hb k.1).2
  have h1 := opp_mem.1 ka.2.1
  by_contra hn
  have hb' : b ∈ (tau Φ).opp.ray := opp_mem.2 (by linarith)
  rcases kb with kb | kb
  · exact sides_opp kb.2.1 hb'
  · have := F.first _ b hb' a ka.2.1 kb ka.2.2.1
    rw [abs_ray hb', abs_ray ka.2.1, opp_sign] at this
    linarith

/-- The points of the path lie on the side of the middle of the free points of the flank. -/
theorem path_rest (F : Facts Φ z) {a b : ℝ} (ha : z.d.f (realPt a) ∈ z.P.trace) (hb : z.d.f (realPt b) ∉ z.P.trace) (hb' : b ∈ (tau Φ).ray) :
    (tau Φ).sign * a < (tau Φ).sign * b := by
  have h1 := ray_mem.1 hb'
  by_contra hn
  have ha' : a ∈ (tau Φ).ray := ray_mem.2 (by linarith)
  have := F.first _ a ha' b hb' ha hb
  rw [abs_ray ha', abs_ray hb'] at this
  linarith

/-- The order of two points beside a third one, for either orientation. -/
theorem turn_order (D : Duo Φ Z z z' c r O) (hc : c ∈ O) (s : Side) {a b e a' b' e' : ℝ} (ha : Dot z z' c r O a a') (hb : Dot z z' c r O b b') (he : Dot z z' c r O e e')
    (hab : a < b) (h : (s.sign * e < s.sign * a ∧ s.sign * e < s.sign * b ∧ s.sign * e' < s.sign * a' ∧ s.sign * e' < s.sign * b') ∨
      (s.sign * a < s.sign * e ∧ s.sign * b < s.sign * e ∧ s.sign * a' < s.sign * e' ∧ s.sign * b' < s.sign * e')) : a' < b' := by
  have hne : a' ≠ b' := by
    obtain ⟨I, T, G, rfl⟩ := ha
    obtain ⟨J, S, H, rfl⟩ := hb
    exact fun e => hab.ne (grm_inj D G H e)
  have ac : ∀ {v v'}, Dot z z' c r O v v' → Acc z.d.f z'.d.f z'.d.region (com z z' c) v v' := fun d => by
    obtain ⟨I, T, G, rfl⟩ := d; exact G.acc D hc
  refine keep_order D.a.chart D.a.sub D.b.chart D.b.sub (com_open D) isPreconnected_connectedComponentIn (com_sub.trans inter_subset_left)
    (com_sub.trans inter_subset_right) (ac ha) (ac hb) (ac he) hab hne ?_
  cases s <;> simp only [Side.sign] at h
  · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Two points in the order which their kinds give. -/
theorem kind_order (s : Side) {a b a' b' : ℝ} (hab : a < b) (h : (s.sign * a < s.sign * b ∧ s.sign * a' < s.sign * b') ∨ (s.sign * b < s.sign * a ∧ s.sign * b' < s.sign * a')) :
    a' < b' := by
  cases s <;> simp only [Side.sign] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- With a point of the middle and another one in sight the order is kept. -/
theorem keep_mid (D : Duo Φ Z z z' c r O) (hc : c ∈ O) {m m' e e' : ℝ} (hm : Dot z z' c r O m m') (he : Dot z z' c r O e e') (m1 : z.d.f (realPt m) ∈ z.x.openTrace)
    (e1 : z.d.f (realPt e) ∉ z.x.openTrace) {a b a' b' : ℝ} (ha : Dot z z' c r O a a') (hb : Dot z z' c r O b b') (hab : a < b) : a' < b' := by
  have key : ∀ {x x' y y'}, Dot z z' c r O x x' → Dot z z' c r O y y' → z.d.f (realPt x) ∈ z.x.openTrace → z.d.f (realPt y) ∉ z.x.openTrace →
      (tau Φ).sign * x < (tau Φ).sign * y ∧ (tau Φ).sign * x' < (tau Φ).sign * y' := fun {x x' y y'} dx dy hx hy => by
    obtain ⟨p1, -, p2, p3⟩ := dx.band D
    obtain ⟨q1, -, q2, q3⟩ := dy.band D
    exact ⟨mid_rest (facts D.a) D.a p2 p3 q2 q3 hx hy, mid_rest (facts D.b) D.b (by rwa [p1]) (by rwa [p1]) (by rwa [q1]) (by rwa [q1])
      (by rw [p1, ← D.al.mid]; exact hx) (by rw [q1, ← D.al.mid]; exact hy)⟩
  by_cases h1 : z.d.f (realPt a) ∈ z.x.openTrace <;> by_cases h2 : z.d.f (realPt b) ∈ z.x.openTrace
  · have k1 := key ha he h1 e1
    have k2 := key hb he h2 e1
    exact turn_order D hc (tau Φ) ha hb he hab (Or.inr ⟨k1.1, k2.1, k1.2, k2.2⟩)
  · exact kind_order (tau Φ) hab (Or.inl (key ha hb h1 h2))
  · exact kind_order (tau Φ) hab (Or.inr (key hb ha h2 h1))
  · have k1 := key hm ha m1 h1
    have k2 := key hm hb m1 h2
    exact turn_order D hc (tau Φ) ha hb hm hab (Or.inl ⟨k1.1, k2.1, k1.2, k2.2⟩)

/-- With the same path, and a free point of the flank and a point of the path in sight, the order is kept. -/
theorem keep_path (D : Duo Φ Z z z' c r O) (hc : c ∈ O) (hPP : z.P = z'.P) {m m' e e' : ℝ} (hm : Dot z z' c r O m m') (he : Dot z z' c r O e e')
    (m1 : z.d.f (realPt m) ∈ wal Φ z.y \ z.P.trace) (e1 : z.d.f (realPt e) ∈ z.P.trace) {a b a' b' : ℝ} (ha : Dot z z' c r O a a') (hb : Dot z z' c r O b b')
    (hab : a < b) : a' < b' := by
  have onP : ∀ {x x'}, Dot z z' c r O x x' → z.d.f (realPt x) ∈ z.P.trace → z.d.f (realPt x) ∉ z.x.openTrace := fun _ h k => disjoint_left.1 D.a.off h k
  have mx : z.d.f (realPt m) ∉ z.x.openTrace := by
    obtain ⟨-, -, p2, p3⟩ := hm.band D
    exact apart D.a p2 p3 m1.1
  by_cases h1 : z.d.f (realPt a) ∈ z.x.openTrace
  · exact keep_mid D hc ha hm h1 mx ha hb hab
  by_cases h2 : z.d.f (realPt b) ∈ z.x.openTrace
  · exact keep_mid D hc hb hm h2 mx ha hb hab
  have key : ∀ {x x' y y'}, Dot z z' c r O x x' → Dot z z' c r O y y' → z.d.f (realPt x) ∈ z.P.trace → z.d.f (realPt y) ∉ z.P.trace → z.d.f (realPt y) ∉ z.x.openTrace →
      (tau Φ).sign * x < (tau Φ).sign * y ∧ (tau Φ).sign * x' < (tau Φ).sign * y' := fun {x x' y y'} dx dy hx hy hy' => by
    obtain ⟨p1, -, p2, p3⟩ := dx.band D
    obtain ⟨q1, -, q2, q3⟩ := dy.band D
    have k1 := ((kinds (facts D.a) D.a q2 q3).resolve_left fun k => hy' k.1).2.resolve_right hy
    have hy2 : z'.d.f (realPt y') ∉ z'.P.trace := by rw [q1, ← hPP]; exact hy
    have k2 := ((kinds (facts D.b) D.b (by rwa [q1]) (by rwa [q1])).resolve_left fun k => hy' (by rw [D.al.mid, ← q1]; exact k.1)).2.resolve_right hy2
    exact ⟨path_rest (facts D.a) hx hy k1.2.1, path_rest (facts D.b) (by rw [p1, ← hPP]; exact hx) hy2 k2.2.1⟩
  by_cases h3 : z.d.f (realPt a) ∈ z.P.trace <;> by_cases h4 : z.d.f (realPt b) ∈ z.P.trace
  · have k1 := key ha hm h3 m1.2 mx
    have k2 := key hb hm h4 m1.2 mx
    exact turn_order D hc (tau Φ) ha hb hm hab (Or.inr ⟨k1.1, k2.1, k1.2, k2.2⟩)
  · exact kind_order (tau Φ) hab (Or.inl (key ha hb h3 h4 h2))
  · exact kind_order (tau Φ) hab (Or.inr (key hb ha h4 h3 h1))
  · have k1 := key he ha e1 h3 h1
    have k2 := key he hb e1 h4 h2
    exact turn_order D hc (tau Φ) ha hb he hab (Or.inl ⟨k1.1, k2.1, k1.2, k2.2⟩)

/-- **Two posed chords which agree in a band look the same.** -/
theorem rimStep : RimStep := by
  intro A Φ Z z z' c r ha hb hal hr hsub hc hc' hsee hin
  set O := seenOf z.d.region c r with hO
  have D : Duo Φ Z z z' c r O := ⟨ha, hb, hal, hr, hsub, hc, hc', hO, hsee⟩
  have dot : ∀ {v v' : ℝ}, (𝓝[half ∩ z.d.f ⁻¹' O] realPt v).NeBot → z.d.f (realPt v) ∈ interior (band (level c) r) →
      Tendsto (InverseOn z'.d.f half ∘ z.d.f) (𝓝[half ∩ z.d.f ⁻¹' O] realPt v) (𝓝 (realPt v')) → Dot z z' c r O v v' := fun h1 h2 h3 => by
    obtain ⟨I, T, G⟩ := exists_grm D h1 h2
    exact ⟨I, T, G, (G.val h1 h3).symm⟩
  have see : ∀ {B : Set Sph}, Sees z.d O c r B → ∃ v v', Dot z z' c r O v v' ∧ z.d.f (realPt v) ∈ B := by
    rintro B ⟨v, h1, h2, h3⟩
    obtain ⟨I, T, G⟩ := exists_grm D h1 h2
    exact ⟨v, T v, ⟨I, T, G, rfl⟩, h3⟩
  -- the point `c` is in sight of itself, as something is in sight
  have cO : c ∈ O := by
    have : O.Nonempty := by
      obtain ⟨B, v, h1, -⟩ : ∃ B, Sees z.d O c r B := by
        rcases hin with h | h
        · exact ⟨_, h.1⟩
        · exact ⟨_, h.2.1⟩
      obtain ⟨q, hq⟩ := nonempty_of_mem (f := 𝓝[half ∩ z.d.f ⁻¹' O] realPt v) self_mem_nhdsWithin
      exact ⟨_, hq.2⟩
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 this)
  refine ⟨fun v h1 h2 => ?_, ⟨fun v v' h1 h2 h3 m1 m2 => ?_, fun v₁ v₂ v₁' v₂' h1 h2 h3 h4 h5 h6 h7 => ?_⟩, fun hPP v v' h1 h2 h3 n1 n2 => ?_⟩
  · obtain ⟨I, T, G⟩ := exists_grm D h1 h2
    exact ⟨T v, G.lim.mono_left (nhdsWithin_mono _ inter_subset_left)⟩
  · obtain ⟨I, T, G⟩ := exists_grm D h1 h2
    rw [G.val h1 h3] at m2 ⊢
    exact same_height D G m1 m2
  · rcases hin with ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
    · obtain ⟨m, m', dm, hm⟩ := see k1
      obtain ⟨e, e', de, he⟩ := see k2
      exact keep_mid D cO dm de hm he (dot h1 h3 h5) (dot h2 h4 h6) h7
    · obtain ⟨m, m', dm, hm⟩ := see k2
      obtain ⟨e, e', de, he⟩ := see k3
      exact keep_path D cO k1 dm de hm he (dot h1 h3 h5) (dot h2 h4 h6) h7
  · obtain ⟨I, T, G⟩ := exists_grm D h1 h2
    rw [G.val h1 h3] at n2 ⊢
    have key : ∀ s : Side, v ∈ s.ray → T v ∉ s.opp.ray := fun s hs => side_keep D G G.mem hs (Or.inr hPP)
    constructor
    · intro h
      have := key .left (by show 0 < -1 * v; linarith)
      rw [opp_mem] at this
      have h5 : ¬(-1 * T v < 0) := this
      exact lt_of_le_of_ne (by linarith) n2
    · intro h
      by_contra hn
      have h4 : 0 < v := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm n1)
      have := key .right (by show 0 < 1 * v; linarith)
      rw [opp_mem] at this
      have h5 : ¬(1 * T v < 0) := this
      linarith

end IGBlueprint.Lib.N11_4Ssr
