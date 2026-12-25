import MoT.S13S1B
import MoT.S13C1
import MoT.Sk13Def

/-!
# 13.S1, part C: the walls in a component of one ray

`c` is one ray, `y` the other one, on the side `s` of `c`. `Host c s P`: `P` is a piece on the side `s` of `c`.
In the chart of `P` the walls `c` and the real ray `s` are the two real rays, and `y` is `Piece.branch P y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good clk clk_run entry_eq exit_eq between_trace visit_pocket contact_order left_contacts contacts)
open IGBlueprint.Lib.N3_2 (heightOf)
open IGBlueprint.Lib.N6_6Region (closed_cases dom_in dom_region dom_closed half_near base_closure region_eq run_mem pasted_local)

namespace MoT.S13S1

open MoT.Sk13 MoT.S13C0 MoT.S12E1 MoT.S13C1

variable {c y : Curve} {s : Side} {P Q : Piece}

abbrev Host (c : Curve) (s : Side) (P : Piece) : Prop := IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) P

theorem piece_sub {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) : p.U ⊆ half := by
  obtain ⟨z, -, e⟩ := hp.1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem Host.on_chord (hP : Host c s P) : ChordChart P.F P.U (c.run (P.a s.opp)) (c.run (P.b s.opp)) ∧
    RunsAlong P.F s.opp c (P.a s.opp) (P.b s.opp) (P.u s.opp) := by
  have := hP.2 s.opp; rwa [wall_in] at this

theorem Host.on_ray (hP : Host c s P) : ChordChart P.F P.U ((rayCurve s).run (P.a s)) ((rayCurve s).run (P.b s)) ∧
    RunsAlong P.F s (rayCurve s) (P.a s) (P.b s) (P.u s) := by
  have := hP.2 s; rwa [wall_out] at this

theorem Host.strip (hc : Good c) (hP : Host c s P) : StripChart P.F P.U (P.F (pt 0)) (P.F pole) := by
  obtain ⟨q, hq, -, hU, -⟩ := piece_pocket_times hc hP
  exact ⟨⟨hP.on_ray.1.1, rfl, rfl⟩, S28C1.chart_inj hP.on_ray.1.1 (hU ▸ hq.2.2.2.2.1) (piece_sub hP)⟩

/-- A wall of a piece in the chart of the piece is a real ray. -/
theorem arc_wall {A : Curve} {σ : Side} {F : SphereMap} {W : Region} {a b : ℝ} {u : ℝ → ℝ} (hA : A.Simple)
    (hF : ChordChart F W (A.run a) (A.run b)) (hr : RunsAlong F σ A a b u)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, A.run t ∈ closure W → t ∈ Icc a b) : Arc F W (rayCurve σ) A a b := by
  obtain ⟨a0, a1, a2, -, -, ui, ur⟩ := hr
  have hb : F '' σ.physicalRay = A.run '' Ioo a b := by
    ext z; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨r, hr, rfl⟩ := N47_2Fin.ray_sign ht
      exact ⟨u r, ui ▸ mem_image_of_mem _ hr, (ur r hr).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨r, hr, rfl⟩ : t ∈ u '' Ioi 0 := ui ▸ ht
      exact ⟨_, ⟨_, (ray_mem σ hr).1, rfl⟩, ur r hr⟩
  refine ⟨ray_simple σ, hA, a0, a1, a2, ?_, ?_, by rw [ray_zero]; exact hF.2.1, by rw [ray_one]; exact hF.2.2, ho⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact N5_3Fin.shore_subset (ray_mem_shore σ ht)
  · have e : ∀ {a b : ℝ}, a < b → Icc a b = insert b (insert a (Ioo a b)) := fun h => by
      rw [Ioo_insert_left h, Ico_insert_right h.le]
    show F '' ((rayCurve σ).run '' Icc 0 1) = _
    rw [e zero_lt_one, e a1]
    simp only [image_insert_eq]
    rw [ray_zero, ray_one, ray_open, hb, hF.2.1, hF.2.2]

theorem Host.arc_chord (hc : Good c) (hP : Host c s P) : Arc P.F P.U (rayCurve s.opp) c (P.a s.opp) (P.b s.opp) := by
  obtain ⟨q, hq, -, hU, h1, h2⟩ := piece_pocket_times hc hP
  refine arc_wall hc.1 hP.on_chord.1 hP.on_chord.2 fun t ht h => ?_
  rw [← hU] at h
  rw [← h1, ← h2]; exact (run_mem hq hc.1 ht).1 h

theorem Host.ends (hP : Host c s P) : (rayCurve s).run (P.a s) = c.run (P.a s.opp) ∧ (rayCurve s).run (P.b s) = c.run (P.b s.opp) :=
  ⟨hP.on_ray.1.2.1.symm.trans hP.on_chord.1.2.1, hP.on_ray.1.2.2.symm.trans hP.on_chord.1.2.2⟩

theorem Host.times (hP : Host c s P) (σ : Side) : P.a σ ∈ Icc (0 : ℝ) 1 ∧ P.b σ ∈ Icc (0 : ℝ) 1 ∧ P.a σ < P.b σ := by
  obtain ⟨-, h0, h1, h2, -⟩ := hP.2 σ
  exact ⟨⟨h0, h1.le.trans h2⟩, ⟨h0.trans h1.le, h2⟩, h1⟩

theorem Host.arc_ray (hc : Good c) (hP : Host c s P) : Arc P.F P.U (rayCurve s) (rayCurve s) (P.a s) (P.b s) := by
  obtain ⟨q, hq, rfl, hU, h1, h2⟩ := piece_pocket_times hc hP
  refine arc_wall (ray_simple _) hP.on_ray.1 hP.on_ray.2 fun t ht h => ?_
  rw [← hU] at h
  obtain ⟨e1, e2⟩ := hP.ends
  obtain ⟨v, v', v0, v1, v2, r1, r2, hb⟩ := S28C3.base_ray hc hq
  have i1 : v = P.a q.side := ray_simple _ ⟨v0, v1.le.trans v2⟩ (hP.times _).1 (by rw [r1, h1, e1])
  have i2 : v' = P.b q.side := ray_simple _ ⟨v0.trans v1.le, v2⟩ (hP.times _).2.1 (by rw [r2, h2, e2])
  rw [← i1, ← i2]
  have hsh := ray_mem_shore q.side ht
  rcases closed_cases hq h with h | h | ⟨r, hr, e⟩
  · exact (S12G.shore_not_half hsh (dom_in hq h).1).elim
  · rw [hb] at h
    obtain ⟨w, hw, e⟩ := h
    rw [← ray_simple _ ⟨v0.trans hw.1.le, hw.2.le.trans v2⟩ ht e]; exact Ioo_subset_Icc_self hw
  · obtain ⟨c1, c2⟩ := left_contacts hq rfl
    have hr' : r ∈ contacts q.side c := ⟨⟨hq.1.trans hr.1, hr.2.trans hq.2.2.1⟩, by show c.run r ∈ N5_3Fin.shore q.side; rw [e]; exact hsh⟩
    have m1 := (contact_order hc).monotoneOn c1 hr' hr.1
    have m2 := (contact_order hc).monotoneOn hr' c2 hr.2
    simp only [Function.comp_apply] at m1 m2
    rw [e, ← r1] at m1
    rw [e, ← r2] at m2
    exact ⟨((ray_height q.side).le_iff_le ⟨v0, v1.le.trans v2⟩ ht).1 m1,
      ((ray_height q.side).le_iff_le ht ⟨v0.trans v1.le, v2⟩).1 m2⟩

/-- The part of a simple curve which runs in the closure of a domain, read in a chart. -/
theorem branch_arc {F : SphereMap} {W : Region} {Y : Curve} (hF : StripChart F W (F (pt 0)) (F pole)) (hs : Y.Simple)
    (hf : Y.precedes (F (pt 0)) (F pole)) (hsub : (Y.between (F (pt 0)) (F pole)).trace ⊆ closure W)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, Y.run t ∈ closure W → t ∈ Icc (clk Y (F (pt 0))) (clk Y (F pole))) :
    Arc F W ((Y.between (F (pt 0)) (F pole)).map (InverseOn F (closure half))) Y (clk Y (F (pt 0))) (clk Y (F pole)) := by
  obtain ⟨he, hx, hle⟩ := id hf
  obtain ⟨hu, heu⟩ := N17_2Step.firstTime_spec he
  obtain ⟨hv, hxv⟩ := N17_2Step.firstTime_spec hx
  have h0 : pt 0 ∈ closure half := N6_6.pt_zero_mem_closure_half
  have h1 : pole ∈ closure half := N4_5.pole_mem_closure_half
  have hlt := hle.lt_of_ne (by
    intro h
    rw [h, hxv] at heu
    exact OnePoint.coe_ne_infty _ (hF.2 h1 h0 heu).symm)
  have htr := N47_2Fin.trace_between hf
  let u := Y.firstTime {F (pt 0)}
  let v := Y.firstTime {F pole}
  let a := N4_5B.partP Y u v
  have hab : Y.between (F (pt 0)) (F pole) = Curve.ofRaw a := N4_5B.part_eq Y u v
  have hat : (Y.between (F (pt 0)) (F pole)).trace = range a := by rw [hab, N19_2.trace_ofRaw]
  rw [hat] at hsub
  have ha : ∀ t, a t ∈ closure W := fun t => hsub ⟨t, rfl⟩
  let b := N17_2Chart.comp _ a (inverse_continuous hF) ha
  have hb : ∀ t, b t ∈ closure half ∧ F (b t) = a t := by
    intro t
    have ht := ha t
    rw [← closed_image hF] at ht
    exact Classical.epsilon_spec (show ∃ z, z ∈ closure half ∧ F z = a t from ht)
  have hb_inj : Function.Injective b := by
    intro s t h
    apply N4_5B.partP_inj hs hu.1 hlt hv.2
    exact (hb s).2.symm.trans ((congrArg F h).trans (hb t).2)
  have hb_eq : (Y.between (F (pt 0)) (F pole)).map (InverseOn F (closure half)) = Curve.ofRaw b := by
    rw [hab]
    exact N17_2Chart.map_ofRaw isClosed_closure.isCompact ha (inverse_continuous hF)
  rw [hb_eq]
  refine ⟨N4_5B.simple_ofRaw hb_inj, hs, hu.1, hlt, hv.2, ?_, ?_, ?_, ?_, ho⟩
  · rw [N19_2.trace_ofRaw]; rintro _ ⟨t, rfl⟩; exact (hb t).1
  · rw [N19_2.trace_ofRaw, ← range_comp, ← htr, hat]
    exact congrArg range (funext fun t => (hb t).2)
  · show F (Curve.ofRaw b).start = _
    rw [N4_3Rep.start_ofRaw, (hb 0).2]
    show Y.run (u + (v - u) * (0 : ℝ)) = _
    rw [mul_zero, add_zero]
  · show F (Curve.ofRaw b).finish = _
    rw [N4_3Rep.finish_ofRaw, (hb 1).2]
    show Y.run (u + (v - u) * (1 : ℝ)) = _
    rw [mul_one, add_sub_cancel]

theorem Host.arc_branch (hc : Good c) (hy : Pasted c y s) (hP : Host c s P) :
    Arc P.F P.U (Piece.branch P y) y (clk y (P.F (pt 0))) (clk y (P.F pole)) := by
  obtain ⟨q, hq, hs, hU, h1, h2⟩ := piece_pocket_times hc hP
  have e1 : P.F (pt 0) = q.entry := by rw [entry_eq hq, h1]; exact hP.on_chord.1.2.1
  have e2 : P.F pole = q.exit := by rw [exit_eq hq, h2]; exact hP.on_chord.1.2.2
  have hf := hy.2.2.2.1 q hq hs
  have hyg := N5_3Fin.good_pasted hy
  refine branch_arc (hP.strip hc) hyg.1 (by rw [e1, e2]; exact hf.1) (by rw [e1, e2, ← hU]; exact hf.2) fun v hv h => ?_
  rw [← hU] at h
  rw [e1, e2]
  have key : y.run v ∈ (y.between q.entry q.exit).trace → v ∈ Icc (clk y q.entry) (clk y q.exit) := fun h => by
    rw [between_trace hy hq hs] at h
    obtain ⟨w, hw, e⟩ := h
    have a1 := (N17_2Step.firstTime_spec hf.1.1).1.1
    have a2 := (N17_2Step.firstTime_spec hf.1.2.1).1.2
    rwa [← hyg.1 ⟨a1.trans hw.1, hw.2.trans a2⟩ hv e]
  rcases closed_cases hq h with h | h | ⟨t, ht, e⟩
  · exact key (pasted_local hq hc.1 hy ⟨N9_8.run_mem_trace y v, Or.inl h⟩)
  · exact key (pasted_local hq hc.1 hy ⟨N9_8.run_mem_trace y v, Or.inr h⟩)
  · rcases ht.1.eq_or_lt with h3 | h3
    · have : clk y q.entry = v := by rw [entry_eq hq, h3, e]; exact clk_run hyg hv
      exact ⟨this.le, this ▸ hf.1.2.2⟩
    rcases ht.2.eq_or_lt with h4 | h4
    · have : clk y q.exit = v := by rw [exit_eq hq, ← h4, e]; exact clk_run hyg hv
      exact ⟨this ▸ hf.1.2.2, this.ge⟩
    · exact visit_pocket hc hy hq hs ⟨h3, h4⟩ hv e

end MoT.S13S1
