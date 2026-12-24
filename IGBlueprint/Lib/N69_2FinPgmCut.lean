import IGBlueprint.Lib.N69_2FinPgmGo
import IGBlueprint.Lib.N69_2FinPgmJnr
import IGBlueprint.Lib.N69_2FinBnkRgt

/-!
# Node 69.2, `PortGerm`: cutting at a joint, and the lift of a common start

**`joint_cut`**: if the join of two curves is an arc of a simple curve, this arc is cut into the two curves. **`line_rest`**: the rest of a line piece.
**`lift_zero`**: a common piece of two images, which starts at time `0` of the second curve, comes from a common piece, if the map is locally injective there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Meet Ahead arc_run arc_image arc_simple arc_eq part_param)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N67_1Fin (Pic)

variable {Y P Q Z T : Curve} {p q t : ℝ} {F : SphereMap} {φ κ : ℝ → ℝ}

/-- A curve of positive length moves between any two times. -/
theorem len_move (hP : 0 < N1_1.Lc P) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ x ∈ Icc a b, P.run x ≠ P.run a := by
  obtain ⟨x, h1, h2, h3⟩ := N1_1.rep_ne_on_interval P hP (a := ⟨a, ha, hab.le.trans hb⟩) (b := ⟨b, ha.trans hab.le, hb⟩) hab
  refine ⟨x, ⟨h1, h2⟩, ?_⟩
  rw [N1_2.run_eq_rep P x, N1_2.run_eq_rep P ⟨a, ha, hab.le.trans hb⟩]
  exact h3

/-- **The joint in a simple curve.** -/
theorem joint_cut (hY : Y.Simple) (hP : 0 < N1_1.Lc P) (hQ : 0 < N1_1.Lc Q) (hPQ : P.finish = Q.start) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (h : Y.part p q = P.join Q) : ∃ e ∈ Ioo p q, Y.part p e = P ∧ Y.part e q = Q := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt : p < q := hpq.lt_of_ne fun e => by
    subst e
    obtain ⟨x, hx, hne⟩ := len_move hP le_rfl one_pos le_rfl
    have h1 := N7_3Fin.trace_join hPQ
    rw [← h, N47_3Fin.trace_part Y hp le_rfl hq, Icc_self, image_singleton] at h1
    have h2 : ∀ x ∈ Icc (0:ℝ) 1, P.run x = Y.run p := fun x hx => by
      have : P.run x ∈ ({Y.run p} : Set Sph) := h1 ▸ Or.inl (mem_image_of_mem _ hx)
      exact this
    exact hne ((h2 x hx).trans (h2 0 I0).symm)
  have hJ : (P.join Q).Simple := h ▸ arc_simple hY hp hlt hq
  have hQn : Q.start ≠ Q.finish := fun e => by
    obtain ⟨φ, hφ⟩ := exists_clocked (F := fun t : ℝ => if t ≤ 1/2 then P.run (2*t) else Q.run (2*t-1)) (N1_1J.continuous_joinF hPQ).continuousOn
    have hh : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h1 := hφ.run (1/2) hh
    have h2 := hφ.run 1 I1
    simp only [le_refl, ite_true, show ¬ (1 : ℝ) ≤ 1/2 by norm_num, ite_false, show (2:ℝ) * (1/2) = 1 by norm_num, show (2:ℝ) * 1 - 1 = 1 by norm_num] at h1 h2
    have h3 : φ (1/2) = φ 1 := hJ (hφ.toClk.maps hh) (hφ.toClk.maps I1) (h1.trans ((hPQ.trans e).trans h2.symm))
    have h4 : ∀ x ∈ Ioc (0:ℝ) 1, Q.run x = Q.run 1 := fun x hx => by
      have hu : (x+1)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h5 := hφ.run _ hu
      rw [if_neg (by linarith [hx.1]), show 2 * ((x+1)/2) - 1 = x by ring] at h5
      have h6 : φ ((x+1)/2) = φ 1 := le_antisymm (hφ.mono hu I1 hu.2) (h3 ▸ hφ.mono hh hu (by linarith [hx.1]))
      rw [← h5, h6, h2]
    obtain ⟨x, hx, hne⟩ := len_move hQ le_rfl one_pos le_rfl
    rcases hx.1.eq_or_lt with h0 | h0
    · exact hne (by rw [← h0])
    · exact hne ((h4 x ⟨h0, hx.2⟩).trans e.symm)
  obtain ⟨x, hx, hne⟩ := len_move hP le_rfl one_pos le_rfl
  obtain ⟨θ, h0, h1, e1, e2⟩ := N1_1J.join_parts hPQ ⟨x, hx, hne⟩ hQn
  obtain ⟨ψ, hψ⟩ := part_param hY hp hlt hq
  rw [h] at hψ
  have hθ : θ ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1.le⟩
  refine ⟨ψ θ, ⟨by rw [← hψ.zero]; exact hψ.mono I0 hθ h0, by rw [← hψ.one]; exact hψ.mono hθ I1 h1⟩, ?_, ?_⟩
  · rw [← e1, hψ.part hY hJ hp hq le_rfl h0 h1.le, hψ.zero]
  · conv_rhs => rw [← e2]
    rw [hψ.part hY hJ hp hq h0.le h1 le_rfl, hψ.one]

/-- **The rest of a line piece.** -/
theorem line_rest {s : Side} {v z c e : ℝ} (h : 0 < s.sign * (z - v)) (he : e ∈ Ioo (0:ℝ) 1) (hr : (linePiece v z).run e = realPt c) :
    (linePiece v z).part e 1 = linePiece c z ∧ 0 < s.sign * (z - c) := by
  have hm : StrictMonoOn (fun u => s.sign * (v + u * (z - v))) (Icc 0 1) := fun x _ y _ hxy => by
    show s.sign * _ < s.sign * _
    nlinarith
  obtain ⟨a, ha, h1, -⟩ := N69_3Fin.line_cut (s := s) (ξ := fun u => v + u * (z - v)) (by fun_prop) hm he
  have h2 : (linePiece v z).part e 1 = linePiece (v + a * (z - v)) z := by
    have : v + 1 * (z - v) = z := by ring
    rw [this] at h1; exact h1
  have h3 : v + a * (z - v) ≠ z := fun e => by
    have : (1 - a) * (z - v) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h'
    · linarith [ha.2]
    · rw [h', mul_zero] at h; exact lt_irrefl _ h
  have h4 := congrArg Curve.start h2
  rw [N47_3Fin.run_part_zero, hr, (N59_1Fin.line_simple h3).2] at h4
  have h5 := N7_3Fin.realPt_inj h4
  rw [← h5] at h2
  refine ⟨h2, ?_⟩
  rw [h5, show s.sign * (z - (v + a * (z - v))) = (1 - a) * (s.sign * (z - v)) by ring]
  exact mul_pos (by linarith [ha.2]) h

/-- Two line pieces from one point, in the same direction, have a common start. -/
theorem line_both {s : Side} {c z z' : ℝ} (h : 0 < s.sign * (z - c)) (h' : 0 < s.sign * (z' - c)) :
    ∃ x, 0 < s.sign * (x - c) ∧ 0 ≤ s.sign * (z' - x) ∧ ∃ q ∈ Ioc (0:ℝ) 1, (linePiece c z).part 0 q = linePiece c x := by
  by_cases h1 : 0 < s.sign * (z - z')
  · refine ⟨z', h', by rw [sub_self, mul_zero], ?_⟩
    have hj := N69_3Fin.lines_join (s := s) (v := c) (x := z') (z := z) (by linarith) (by linarith)
    have hne1 : c ≠ z' := fun e => by rw [e, sub_self, mul_zero] at h'; exact lt_irrefl _ h'
    have hne2 : z' ≠ z := fun e => by rw [e, sub_self, mul_zero] at h1; exact lt_irrefl _ h1
    have hne3 : c ≠ z := fun e => by rw [e, sub_self, mul_zero] at h; exact lt_irrefl _ h
    obtain ⟨s1, s2⟩ := N59_1Fin.line_simple hne1
    obtain ⟨s3, s4⟩ := N59_1Fin.line_simple hne2
    obtain ⟨e, he, e1, -⟩ := joint_cut (N59_1Fin.line_simple hne3).1 (N67_1Fin.len_simple s1) (N67_1Fin.len_simple s3)
      ((line_fin c z').trans s4.symm) le_rfl zero_le_one le_rfl ((N1_1.part_zero_one _).trans hj.symm)
    exact ⟨e, ⟨he.1, he.2.le⟩, e1⟩
  · exact ⟨z, h, by linarith [not_lt.1 h1], 1, ⟨one_pos, le_rfl⟩, N1_1.part_zero_one _⟩

/-- **The lift.** -/
theorem lift_zero (hZ : Z.Simple) (hT : T.Simple) (pZ : Pic F Z φ) (sp : StrictMonoOn φ (Icc 0 1)) (pT : Pic F T κ) (ht : t ∈ Ico (0 : ℝ) 1)
    (hr : Z.run t = T.run 0) {O : Set Sph} (hO : O ∈ 𝓝 (Z.run t)) (hi : InjOn F O) (h : Ahead (Z.map F) (T.map F) (φ t) 0) : Ahead Z T t 0 := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run Z).continuousAt.preimage_mem_nhds hO)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run T).continuousAt.preimage_mem_nhds (hr ▸ hO : O ∈ 𝓝 (T.run 0)))
  rw [Real.ball_eq_Ioo] at h1 h2
  set z₁ := min (t + ε / 2) 1 with hz₁
  set v₁ := min (δ / 2) 1 with hv₁
  have z1 : t < z₁ := lt_min (by linarith) ht.2
  have v1 : 0 < v₁ := lt_min (by linarith) one_pos
  have zI : z₁ ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans z1.le, min_le_right _ _⟩
  have vI : v₁ ∈ Icc (0:ℝ) 1 := ⟨v1.le, min_le_right _ _⟩
  have inZ : ∀ x ∈ Icc t z₁, Z.run x ∈ O := fun x hx => h1 ⟨by linarith [hx.1], by linarith [hx.2, min_le_left (t + ε / 2) 1]⟩
  have inT : ∀ x ∈ Icc 0 v₁, T.run x ∈ O := fun x hx => h2 ⟨by linarith [hx.1], by linarith [hx.2, min_le_left (δ / 2) 1]⟩
  have kv : 0 < κ v₁ := by
    refine lt_of_le_of_ne (by rw [← pT.zero]; exact pT.mono I0 vI v1.le) fun e => ?_
    have e1 := pT.run v₁ vI
    rw [← e, ← pT.zero, pT.run 0 I0] at e1
    exact v1.ne (hT I0 vI (hi (inT 0 ⟨le_rfl, v1.le⟩) (inT v₁ ⟨v1.le, le_rfl⟩) e1))
  obtain ⟨p, hp, q, hq, e⟩ := h
  obtain ⟨q', hq', e'⟩ := N67_1Fin.fwd_cut (A := T.map F) pZ.len (by rw [← pZ.zero]; exact pZ.mono I0 htI ht.1) hq hp e.symm (c := min p (φ z₁))
    ⟨lt_min hp.1 (sp htI zI z1), min_le_left _ _⟩
  obtain ⟨p', hp', e''⟩ := N67_1Fin.fwd_cut (A := Z.map F) pT.len le_rfl (p := min p (φ z₁)) (q := q') ⟨lt_min hp.1 (sp htI zI z1), (min_le_left _ _).trans hp.2⟩
    ⟨hq'.1, hq'.2.trans hq.2⟩ e'.symm (c := min q' (κ v₁)) ⟨lt_min hq'.1 kv, min_le_left _ _⟩
  obtain ⟨p₂, hp₂, rfl⟩ : p' ∈ φ '' Icc t z₁ := intermediate_value_Icc z1.le (pZ.cts.mono (Icc_subset_Icc ht.1 zI.2)) ⟨hp'.1.le, hp'.2.trans (min_le_right _ _)⟩
  obtain ⟨q₂, hq₂, hqe⟩ : min q' (κ v₁) ∈ κ '' Icc 0 v₁ := intermediate_value_Icc v1.le (pT.cts.mono (Icc_subset_Icc le_rfl vI.2))
    ⟨by rw [pT.zero]; exact (lt_min hq'.1 kv).le, min_le_right _ _⟩
  rw [← hqe] at e''
  have t2 : t < p₂ := hp₂.1.lt_of_ne fun e => by rw [← e] at hp'; exact lt_irrefl _ hp'.1
  have v2 : 0 < q₂ := hq₂.1.lt_of_ne fun e => by
    rw [← e, pT.zero] at hqe; exact (lt_min hq'.1 kv).ne hqe
  have p21 := hp₂.2.trans zI.2
  have q21 := hq₂.2.trans vI.2
  have e3 : F '' (Z.run '' Icc t p₂) = F '' (T.run '' Icc 0 q₂) := by
    have a1 := pZ.part t p₂ ht.1 t2.le p21
    have a2 := pT.part 0 q₂ le_rfl v2.le q21
    rw [pT.zero] at a2
    have a3 := congrArg Curve.trace (a1.symm.trans (e''.trans a2))
    rwa [N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (pZ.cont.mono (N67_1Fin.part_sub ht.1 t2.le p21)),
      N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (pT.cont.mono (N67_1Fin.part_sub le_rfl v2.le q21)),
      N47_3Fin.trace_part Z ht.1 t2.le p21, N47_3Fin.trace_part T le_rfl v2.le q21] at a3
  refine ⟨p₂, ⟨t2, p21⟩, q₂, ⟨v2, q21⟩, arc_eq hZ hT ht.1 t2 p21 le_rfl v2 q21 hr ?_⟩
  exact hi.image_eq_image_iff (by rintro _ ⟨x, hx, rfl⟩; exact inZ x ⟨hx.1, hx.2.trans hp₂.2⟩) (by rintro _ ⟨x, hx, rfl⟩; exact inT x ⟨hx.1, hx.2.trans hq₂.2⟩) |>.1 e3

end IGBlueprint.Lib.N69_2Fin
