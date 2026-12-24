import IGBlueprint.Lib.N11_4SsrGrm
import IGBlueprint.Lib.N5_3FinWord
import IGBlueprint.Lib.N77_3FinStw

/-! # Node 11.4, `RimStep`, file 7: sides and heights

`side_off`: the side of a point of the path off the flank is kept; `side_all`: every side is kept if the paths are the same. `same_height`: the heights are kept. Where
the path runs along the flank it is seen from the side of the middle, and there `-2 - rdg` gives the same height as `rdg` on the side of the flank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Ssr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rmt IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Ssn
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)

variable {A : Scheme} {Φ : Strand A} {Z : Set Sph} {z z' : Pt} {c : Sph} {r : ℝ} {O : Set Sph}
variable {v : ℝ} {I : Set ℝ} {T : ℝ → ℝ}

theorem wal_closed (y : Curve) : IsClosed (wal Φ y) := (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed

/-- The flank and the middle meet only at the ends. -/
theorem apart (h : Posed Φ Z z) {q : Sph} (h0 : q ≠ pt 0) (h1 : q ≠ pole) (hw : q ∈ wal Φ z.y) : q ∉ z.x.openTrace := fun hx => by
  obtain ⟨φ, V, L, -, -⟩ := h.lane
  have wall_eq : wal Φ z.y = (flk Φ z.x z.y Φ.s).trace := by simp [wal, flk]
  rw [wall_eq] at hw
  rcases trace_cases L.chord hw with k | k | k
  · exact h0 k
  · exact h1 k
  rw [← L.bank_wall] at k
  rw [← L.bank_mid] at hx
  obtain ⟨_, ⟨a, ha, rfl⟩, ea⟩ := k
  obtain ⟨_, ⟨b, hb, rfl⟩, eb⟩ := hx
  have e : a = b := ofReal_injective (OnePoint.coe_injective (L.inj (real_closed a) (real_closed b) (ea.trans eb.symm)))
  rw [← e] at hb
  have h2 := opp_mem.1 hb
  have h3 := ray_mem.1 ha
  linarith

/-- A point of the band is on the middle, on the free flank or on the path. -/
theorem kinds (F : Facts Φ z) (h : Posed Φ Z z) (h0 : z.d.f (realPt v) ≠ pt 0) (h1 : z.d.f (realPt v) ≠ pole) :
    (z.d.f (realPt v) ∈ z.x.openTrace ∧ v ∈ (tau Φ).opp.ray ∧ z.d.f (realPt v) ∉ z.P.trace ∧ z.d.f (realPt v) ∉ wal Φ z.y) ∨
    (z.d.f (realPt v) ∉ z.x.openTrace ∧ ((z.d.f (realPt v) ∈ wal Φ z.y ∧ v ∈ (tau Φ).ray ∧ z.d.f (realPt v) ∉ z.P.trace) ∨ z.d.f (realPt v) ∈ z.P.trace)) := by
  by_cases hP : z.d.f (realPt v) ∈ z.P.trace
  · exact Or.inr ⟨fun k => disjoint_left.1 h.off hP k, Or.inr hP⟩
  rcases F.off v hP h0 h1 with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr ⟨apart h h0 h1 b, Or.inl ⟨b, a, hP⟩⟩
  · exact Or.inl ⟨b, a, hP, fun k => apart h h0 h1 k b⟩

theorem sides_opp {s : Side} {x : ℝ} (h : x ∈ s.ray) (h' : x ∈ s.opp.ray) : False := by
  have h2 := opp_mem.1 h'
  have h3 := ray_mem.1 h
  linarith

theorem cross {s t : Side} {x y : ℝ} (h1 : x ∈ s.ray) (h2 : y ∈ s.opp.ray) (h3 : x ∈ t.ray) (h4 : y ∈ t.ray) : False := by
  rw [opp_mem] at h2
  rw [N11_4Rmt.ray_mem] at h1 h3 h4
  cases s <;> cases t <;> simp only [Side.sign] at h1 h2 h3 h4 <;> linarith

section
variable (D : Duo Φ Z z z' c r O) (G : Grm z z' c r O v I T)
include D G

theorem Grm.band {t : ℝ} (ht : t ∈ I) : z.d.f (realPt t) ∈ Z ∧ z.d.f (realPt t) ≠ pt 0 ∧ z.d.f (realPt t) ≠ pole := inner_sub D (G.inn t ht)

/-- On the middle the side is kept. -/
theorem side_mid {t : ℝ} (ht : t ∈ I) (hx : z.d.f (realPt t) ∈ z.x.openTrace) : t ∈ (tau Φ).opp.ray ∧ T t ∈ (tau Φ).opp.ray := by
  obtain ⟨-, h0, h1⟩ := G.band D ht
  have e := G.eq t ht
  refine ⟨((kinds (facts D.a) D.a h0 h1).resolve_right fun k => k.1 hx).2.1, ?_⟩
  refine ((kinds (facts D.b) D.b (by rwa [e]) (by rwa [e])).resolve_right fun k => k.1 ?_).2.1
  rw [e, ← D.al.mid]; exact hx

/-- The time argument: a stretch of the path cannot change the side. -/
theorem side_time {s : Side} {t : ℝ} (ht : t ∈ I) (hs : t ∈ s.ray) (hT : T t ∈ s.opp.ray)
    (h : ∀ᶠ u in 𝓝 t, z.d.f (realPt u) ∈ z.P.trace ∧ (z.d.f (realPt u) ∉ wal Φ z.y ∨ z.P = z'.P)) : False := by
  have k : ∀ᶠ u in 𝓝 t, ((u ∈ I ∧ T u ∈ s.opp.ray) ∧ u ∈ s.ray) ∧ (z.d.f (realPt u) ∈ z.P.trace ∧ (z.d.f (realPt u) ∉ wal Φ z.y ∨ z.P = z'.P)) :=
    (((G.op.eventually_mem ht).and (G.near ht ((ray_open _).eventually_mem hT))).and ((ray_open s).eventually_mem hs)).and h
  have k0 := k.self_of_nhds
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 k
  obtain ⟨u, hu, hne⟩ := fibre_no_interval D.a.chart D.a.sub (z.d.f (realPt t)) (x₀ := t + s.sign * (ρ / 2)) (half_pos hρ)
  obtain ⟨u1, u2⟩ := beside hu
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4, k5⟩ := k (by rwa [Real.dist_eq])
  obtain ⟨-, k6, k7⟩ := k0
  have lt1 : |t| < |u| := by rw [abs_ray k3, abs_ray hs]; exact u1
  have lt2 : |T u| < |T t| := by
    rw [abs_ray k2, abs_ray hT, opp_sign]
    have h1 : s.sign * T t < s.sign * T u := by
      cases s <;> simp only [Side.sign] at u1 ⊢
      · have := G.mono k1 ht (by linarith); linarith
      · have := G.mono ht k1 (by linarith); linarith
    linarith
  obtain ⟨a, ha, ea⟩ := k6
  obtain ⟨b, hb, eb⟩ := k4
  have o1 := (facts D.a).order s u k3 t hs lt1 b hb a ha eb.symm ea.symm
  have o2 : b < a := lt_of_le_of_ne o1 fun e => hne (by rw [← eb, e, ea])
  -- the times in the second chord
  have hZ := (G.band D ht).1
  have hZ' := (G.band D k1).1
  obtain ⟨b', hb', a', ha', lt, eb', ea'⟩ : Before z'.P (z.d.f (realPt u)) (z.d.f (realPt t)) := by
    by_cases hPP : z.P = z'.P
    · exact hPP ▸ ⟨b, hb, a, ha, o2, eb, ea⟩
    · exact (D.al.path.order _ ⟨⟨⟨b, hb, eb⟩, k5.resolve_right hPP⟩, hZ'⟩ _ ⟨⟨⟨a, ha, ea⟩, k7.resolve_right hPP⟩, hZ⟩).1 ⟨b, hb, a, ha, o2, eb, ea⟩
  have := (facts D.b).order s.opp (T t) hT (T u) k2 lt2 a' ha' b' hb' ((G.eq t ht).trans ea'.symm) ((G.eq u k1).trans eb'.symm)
  linarith

/-- **The side is kept** off the flank, and everywhere if the paths are the same. -/
theorem side_keep {s : Side} {t : ℝ} (ht : t ∈ I) (hs : t ∈ s.ray) (h : z.d.f (realPt t) ∉ wal Φ z.y ∨ z.P = z'.P) : T t ∉ s.opp.ray := fun hT => by
  have k : ∀ᶠ u in 𝓝 t, ((u ∈ I ∧ T u ∈ s.opp.ray) ∧ u ∈ s.ray) ∧ (z.d.f (realPt u) ∉ wal Φ z.y ∨ z.P = z'.P) := by
    refine (((G.op.eventually_mem ht).and (G.near ht ((ray_open _).eventually_mem hT))).and ((ray_open s).eventually_mem hs)).and ?_
    rcases h with h | h
    · exact ((line_cont D.a.chart).continuousAt.eventually ((wal_closed z.y).isOpen_compl.mem_nhds h)).mono fun u hu => Or.inl hu
    · exact Eventually.of_forall fun _ => Or.inr h
  refine side_time D G ht hs hT (k.mono fun u hu => ⟨?_, hu.2⟩)
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k5⟩ := hu
  obtain ⟨-, h0, h1⟩ := G.band D k1
  have e := G.eq u k1
  rcases kinds (facts D.a) D.a h0 h1 with a | ⟨a1, ⟨a2, a3, a4⟩ | a⟩
  · obtain ⟨b1, b2⟩ := side_mid D G k1 a.1
    exact (cross k3 k2 b1 b2).elim
  · rcases k5 with k5 | k5
    · exact absurd a2 k5
    · have b := (kinds (facts D.b) D.b (by rwa [e]) (by rwa [e])).resolve_left fun k => a1 (by rw [D.al.mid, ← e]; exact k.1)
      have b := b.2.resolve_right fun k => a4 (by rw [k5, ← e]; exact k)
      exact (cross k3 k2 a3 b.2.1).elim
  · exact a

end

/-- The height on the flank, whether the path has run along it or not. -/
theorem wall_height (h : Posed Φ Z z) (F : Facts Φ z) {u : ℝ} (hm : u ∉ z.d.w.marks)
    (hB : ∀ᶠ t in 𝓝 u, z.d.f (realPt t) ∈ Z ∧ z.d.f (realPt t) ∈ wal Φ z.y ∧ z.d.f (realPt t) ≠ pt 0 ∧ z.d.f (realPt t) ≠ pole)
    (hP : z.d.f (realPt u) ∉ z.P.trace ∨ ∀ᶠ t in 𝓝 u, z.d.f (realPt t) ∈ z.P.trace) :
    z.d.w.heights Φ.k u = (tau Φ).sign * lam Φ.k * (1 + rdg Φ (z.d.f (realPt u))) := by
  obtain ⟨b1, b2, b3, b4⟩ := hB.self_of_nhds
  have hu0 : u ≠ 0 := fun e => hm (by rw [e]; exact (N7_1H.mem_marks _ _).2 (Or.inl rfl))
  rcases hP with hP | hP
  · have k := ((kinds F h b3 b4).resolve_left fun k => k.2.2.2 b2).2.resolve_right hP
    rw [N5_3Fin.heights_ray h.ordered Φ.k k.2.1 hm, h.readings.flank _ u k.2.1 hm b1 b2 hP]
  · have hs : u ∈ (tau Φ).opp.ray := by
      rw [opp_mem]
      refine lt_of_le_of_ne (not_lt.1 fun k => F.run u k ?_) (mul_ne_zero (by cases tau Φ <;> simp [Side.sign]) hu0)
      filter_upwards [hB, hP] with t a b using ⟨⟨b, a.2.1⟩, a.2.2⟩
    obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff_ball.1 ((hB.and hP).and ((ray_open _).eventually_mem hs))
    rw [Real.ball_eq_Ioo] at k
    rw [N5_3Fin.heights_ray h.ordered Φ.k hs hm, h.readings.both _ _ _ (fun t ht => (k t ht).2) (fun t ht => ⟨⟨(k t ht).1.1.1, (k t ht).1.2⟩, (k t ht).1.1.2.1⟩)
      u ⟨by linarith, by linarith⟩ hm, opp_sign]
    ring

/-- **The heights are kept.** -/
theorem same_height (D : Duo Φ Z z z' c r O) (G : Grm z z' c r O v I T) (hv : v ∉ z.d.w.marks) (hv' : T v ∉ z'.d.w.marks) :
    z.d.w.heights Φ.k v = z'.d.w.heights Φ.k (T v) := by
  have Fa := facts D.a
  have Fb := facts D.b
  have mo : ∀ w : Word, IsOpen {x | x ∉ w.marks} := fun w => (N77_3Fin.Sup.marks_finite w).isClosed.isOpen_compl
  have m0 : ∀ {w : Word} {u : ℝ}, u ∉ w.marks → u ≠ 0 := fun hm e => hm (by rw [e]; exact (N7_1H.mem_marks _ _).2 (Or.inl rfl))
  -- the good points
  have N : ∀ᶠ u in 𝓝 v, u ∈ I ∧ u ∉ z.d.w.marks ∧ T u ∉ z'.d.w.marks ∧ z.d.w.heights Φ.k u = z.d.w.heights Φ.k v ∧
      z'.d.w.heights Φ.k (T u) = z'.d.w.heights Φ.k (T v) := by
    filter_upwards [G.op.mem_nhds G.mem, (mo _).mem_nhds hv, G.near G.mem ((mo _).mem_nhds hv'), N42_1Fin.heights_near Φ.k _ hv,
      G.near G.mem (N42_1Fin.heights_near Φ.k _ hv')] with u a b c d e using ⟨a, b, c, d, e⟩
  obtain ⟨S, hS, hSo, hvS⟩ := _root_.eventually_nhds_iff.1 N
  suffices ∃ u ∈ S, z.d.w.heights Φ.k u = z'.d.w.heights Φ.k (T u) by
    obtain ⟨u, hu, e⟩ := this
    obtain ⟨-, -, -, e1, e2⟩ := hS u hu
    rw [← e1, e, e2]
  -- a point off the flank
  by_cases hW : ∃ u ∈ S, z.d.f (realPt u) ∉ wal Φ z.y
  · obtain ⟨u, hu, hw⟩ := hW
    obtain ⟨hI, h1, h2, -, -⟩ := hS u hu
    obtain ⟨hZ, h3, h4⟩ := G.band D hI
    have e := G.eq u hI
    refine ⟨u, hu, ?_⟩
    rcases kinds Fa D.a h3 h4 with a | ⟨a1, ⟨a2, -, -⟩ | a⟩
    · obtain ⟨b1, b2⟩ := side_mid D G hI a.1
      rw [N5_3Fin.heights_ray D.a.ordered Φ.k b1 h1, N5_3Fin.heights_ray D.b.ordered Φ.k b2 h2, D.a.readings.mid _ u b1 hZ a.1,
        D.b.readings.mid _ (T u) b2 (by rwa [e]) (by rw [e, ← D.al.mid]; exact a.1)]
    · exact absurd a2 hw
    · obtain ⟨s, hs⟩ : ∃ s : Side, u ∈ s.ray := by
        rcases lt_or_gt_of_ne (m0 h1) with k | k
        · exact ⟨.left, by show 0 < -1 * u; linarith⟩
        · exact ⟨.right, by show 0 < 1 * u; linarith⟩
      have hT : T u ∈ s.ray := by
        have h5 := side_keep D G hI hs (Or.inl hw)
        rw [opp_mem, not_lt] at h5
        exact lt_of_le_of_ne h5 (mul_ne_zero (by cases s <;> simp [Side.sign]) (m0 h2)).symm
      rw [N5_3Fin.heights_ray D.a.ordered Φ.k hs h1, N5_3Fin.heights_ray D.b.ordered Φ.k hT h2, D.a.readings.path _ u hs hZ a hw,
        D.b.readings.path _ (T u) hT (by rwa [e]) (by rw [e]; exact (D.al.path.set.subset ⟨⟨a, hw⟩, hZ⟩).1.1) (by rw [e]; exact fun k => hw ((wall_iff D hZ).2 k))]
  push Not at hW
  -- a stretch of the flank which is free, or taken, in either chord
  have split : ∀ (Q : ℝ → Prop), (∀ u ∈ S, Q u → ∀ᶠ t in 𝓝 u, Q t) → ∀ u ∈ S, ∃ w ∈ S, (w = u ∨ Q w) ∧ (Q w ∨ ∀ᶠ t in 𝓝 w, ¬Q t) := fun Q hQ u hu => by
    by_cases h : ∃ w ∈ S, Q w
    · obtain ⟨w, hw, q⟩ := h; exact ⟨w, hw, Or.inr q, Or.inl q⟩
    · push Not at h
      exact ⟨u, hu, Or.inl rfl, Or.inr (by filter_upwards [hSo.mem_nhds hu] with t ht using h t ht)⟩
  have pc : ∀ C : Curve, IsClosed C.trace := fun C => (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed
  have op1 : ∀ u, z.d.f (realPt u) ∉ z.P.trace → ∀ᶠ t in 𝓝 u, z.d.f (realPt t) ∉ z.P.trace := fun u hu =>
    (line_cont D.a.chart).continuousAt.eventually ((pc _).isOpen_compl.mem_nhds hu)
  have op2 : ∀ u ∈ S, z.d.f (realPt u) ∉ z'.P.trace → ∀ᶠ t in 𝓝 u, z.d.f (realPt t) ∉ z'.P.trace := fun u _ hu =>
    (line_cont D.a.chart).continuousAt.eventually ((pc _).isOpen_compl.mem_nhds hu)
  obtain ⟨u, hu, h1, h2⟩ : ∃ u ∈ S, (z.d.f (realPt u) ∉ z.P.trace ∨ ∀ᶠ t in 𝓝 u, z.d.f (realPt t) ∈ z.P.trace) ∧
      (z.d.f (realPt u) ∉ z'.P.trace ∨ ∀ᶠ t in 𝓝 u, z.d.f (realPt t) ∈ z'.P.trace) := by
    by_cases h : ∃ w ∈ S, z.d.f (realPt w) ∉ z.P.trace
    · obtain ⟨w, hw, q⟩ := h
      by_cases h' : ∃ y ∈ S, z.d.f (realPt y) ∉ z.P.trace ∧ z.d.f (realPt y) ∉ z'.P.trace
      · obtain ⟨y, hy, q1, q2⟩ := h'; exact ⟨y, hy, Or.inl q1, Or.inl q2⟩
      · push Not at h'
        exact ⟨w, hw, Or.inl q, Or.inr (by filter_upwards [hSo.mem_nhds hw, op1 w q] with t ht hq using h' t ht hq)⟩
    · push Not at h
      obtain ⟨w, hw, -, h3⟩ := split (fun u => z.d.f (realPt u) ∉ z'.P.trace) op2 v hvS
      refine ⟨w, hw, Or.inr (by filter_upwards [hSo.mem_nhds hw] with t ht using h t ht), h3.imp id fun k => k.mono fun t ht => not_not.1 ht⟩
  obtain ⟨hI, m1, m2, -, -⟩ := hS u hu
  have e := G.eq u hI
  refine ⟨u, hu, ?_⟩
  rw [wall_height D.a Fa m1 (by filter_upwards [hSo.mem_nhds hu] with t ht using ⟨(G.band D (hS t ht).1).1, hW t ht, (G.band D (hS t ht).1).2⟩) h1,
    wall_height D.b Fb m2 (G.push hI (by
      filter_upwards [hSo.mem_nhds hu] with t ht
      have k := G.band D (hS t ht).1
      rw [G.eq t (hS t ht).1]
      exact ⟨k.1, (wall_iff D k.1).1 (hW t ht), k.2⟩)) (by
      rcases h2 with h2 | h2
      · exact Or.inl (by rwa [e])
      · exact Or.inr (G.push hI (by
          filter_upwards [h2, G.op.mem_nhds hI] with t ht ht'
          rw [G.eq t ht']; exact ht))), e]

end IGBlueprint.Lib.N11_4Ssr
