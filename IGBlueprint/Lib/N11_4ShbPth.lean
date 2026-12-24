import IGBlueprint.Lib.N11_4ShbDef
import IGBlueprint.Lib.N11_4SchLeg
import IGBlueprint.Lib.N11_4SdjDown
import IGBlueprint.Lib.N11_4SglUnd
import IGBlueprint.Lib.N63_6FinPas
import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N64_2FinTai
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N43_4FinTim
import IGBlueprint.Lib.N65_1FinGluR

/-! # Node 11.4, the middle of a walk, `LawPart`: walks and their beginnings

`cancel`: a common first part of two paths can be dropped. `mid_ext`: `Mid` and the arc are read from any beginning which has them. `over_arc`: the walk up to the
end of its arc is `Over`. `pre_arc`: a beginning of the walk which has not met the gate of the other box is a beginning of the arc. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Over wnd)
open IGBlueprint.Lib.N11_4Sdj (Geo)
open IGBlueprint.Lib.N7_3Fin (start_mem finish_mem trace_join)

local notation "I" => unitInterval

/-! ### Curves -/

theorem lc_pos {c : Curve} (h : c.trace.Nontrivial) : 0 < N1_1.Lc c := by
  rcases (N1_1.Lc_nonneg c).lt_or_eq with h4 | h4
  · exact h4
  · obtain ⟨_, ⟨s, -, rfl⟩, _, ⟨r, -, rfl⟩, hxy⟩ := h
    exact absurd (N10_9Fin.run_const h4.symm s r) hxy

/-- The rest of a join which is not constant. -/
theorem after_nc {P Y : Curve} (h : P.finish = Y.start) (hn : (P.join Y).trace.Nontrivial) : (P.join Y).after P = Y := by
  obtain ⟨a, ha, e1, e2⟩ := N60_4Fin.join_split h
  have h4 := N1_1.after_part (P.join Y) ha (lc_pos hn)
  rwa [e1, e2] at h4

theorem start_ne {σ : Curve} (h : σ.Simple) : σ.finish ≠ σ.start := fun e =>
  one_ne_zero (h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ e)

theorem simple_nt {σ : Curve} (h : σ.Simple) : σ.trace.Nontrivial := ⟨_, start_mem σ, _, finish_mem σ, (start_ne h).symm⟩

theorem pre_start {P Q : Curve} (h : P.Prefix Q) : P.start = Q.start := by
  obtain ⟨t, -, rfl⟩ := h; exact N31_6.start_part Q 0 t

theorem join_start {a b : Curve} (h : a.finish = b.start) : (a.join b).start = a.start := (pre_start (N10_9Fin.prefix_join h)).symm

theorem join_finish {a b : Curve} (h : a.finish = b.start) : (a.join b).finish = b.finish := N1_1.join_finish _ _ h

theorem const_start (q : Sph) : (Curve.const q).start = q := by
  have h3 := start_mem (Curve.const q)
  rwa [DefectA06.trace_const] at h3

theorem pre_refl (c : Curve) : c.Prefix c := N10_6.prefix_refl c

theorem const_pre (c : Curve) : (Curve.const c.start).Prefix c := ⟨0, ⟨le_rfl, zero_le_one⟩, N7_4.part_self_eq_const c 0⟩

theorem pre_sub {P Q : Curve} (h : P.Prefix Q) : P.trace ⊆ Q.trace := by
  obtain ⟨e, h1⟩ := N64_2Fin.join_after h
  rw [← e, trace_join h1]; exact subset_union_left

theorem pre_total {a b c : Curve} (ha : a.Prefix c) (hb : b.Prefix c) : a.Prefix b ∨ b.Prefix a := by
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨t', ht', rfl⟩ := hb
  rcases le_total t t' with h | h
  · exact Or.inl (N63_6Fin.part_part' _ ht' ht h)
  · exact Or.inr (N63_6Fin.part_part' _ ht ht' h)

/-- A beginning of a simple curve with the same last point is the whole curve. -/
theorem pre_last {P S : Curve} (hS : S.Simple) (h : P.Prefix S) (e : P.finish = S.finish) : P = S := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [N1_1J.part_finish] at e
  rw [hS ht ⟨zero_le_one, le_rfl⟩ e, N1_1.part_zero_one]

/-- A beginning of a simple curve is simple, if it is not a point. -/
theorem pre_simple {P S : Curve} (hS : S.Simple) (h : P.Prefix S) (hn : P.trace.Nontrivial) : P.Simple := by
  obtain ⟨t, ht, rfl⟩ := h
  refine N43_4Fin.part_simple hS (lt_of_le_of_ne ht.1 fun e => ?_) ht.2
  rw [← e, N7_4.part_self_eq_const, DefectA06.trace_const] at hn
  exact not_nontrivial_singleton hn

theorem eq_const {c : Curve} (h : ∀ x ∈ I, c.run x = c.run 0) : c = Curve.const (c.run 0) := by
  have h1 : ∀ u : I, c.rep u = c.run 0 := fun u => by rw [← N17_2Chart.run_coe]; exact h u u.2
  have h2 := N42_1Fin.ofRaw_trivial (p := c.rep) fun u => (h1 u).trans (h1 0).symm
  rw [N17_2Chart.ofRaw_rep, h1 0] at h2
  exact h2

theorem const_of {c : Curve} (h : ¬c.trace.Nontrivial) : c = Curve.const c.start := by
  have h1 : c.trace.Subsingleton := not_nontrivial_iff.1 h
  exact eq_const fun x hx => h1 ⟨x, hx, rfl⟩ (start_mem c)

/-- **A common first part can be dropped.** -/
theorem cancel {p a b : Curve} (ha : p.finish = a.start) (hb : p.finish = b.start) (h : (p.join a).Prefix (p.join b)) : a.Prefix b := by
  by_cases hn : a.trace.Nontrivial
  · obtain ⟨e1, e2⟩ := N64_2Fin.join_after h
    set ζ := (p.join b).after (p.join a)
    have h2 : a.finish = ζ.start := (join_finish ha).symm.trans e2
    have e3 : p.join b = p.join (a.join ζ) := by rw [← N8_2Arc.join_assoc ha h2, e1]
    have n1 : (p.join b).trace.Nontrivial := hn.mono (by rw [e3, trace_join (ha.trans (join_start h2).symm), trace_join h2]; exact subset_union_left.trans subset_union_right)
    have e4 := after_nc hb n1
    rw [e3] at n1 e4
    rw [after_nc (ha.trans (join_start h2).symm) n1] at e4
    rw [← e4]
    exact N10_9Fin.prefix_join h2
  · rw [const_of hn, ← ha, hb]; exact const_pre b

theorem join_pre {p a b : Curve} (ha : p.finish = a.start) (h : a.Prefix b) : (p.join a).Prefix (p.join b) := by
  obtain ⟨e1, e2⟩ := N64_2Fin.join_after h
  rw [← e1, ← N8_2Arc.join_assoc ha e2]
  exact N10_9Fin.prefix_join ((join_finish ha).trans e2)

theorem thr_pre (c : Curve) (Z : Set Sph) : (c.through Z).Prefix c := N11_3Fin.through_pre c Z

/-! ### The pieces of a walk -/

variable {A : Scheme} {Φ : Strand A} {x y c m m' P Q : Curve}

/-- The two parts of the path up to the gate. -/
theorem front_path (G : Geo Φ) (c : Curve) : (Φ.front c).2.join (Φ.front c).1 = Φ.path c ∧ (Φ.front c).1.finish = (Φ.path c).finish := by
  obtain ⟨σ, τ', β', hσ, hτ', -, e1, e2, e3, -, -⟩ := N11_4Sdj.any_pieces G c
  have cr := N11_3Fin.run_cont c
  show (Φ.out c).join (Φ.cross c) = _ ∧ (Φ.cross c).finish = _
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  rw [e3, e2, e1]
  exact ⟨N11_4Rdn.seg_join' cr h0 hτ' hσ, (N11_3Fin.seg_ends cr ⟨hσ.1, hσ.2.trans hτ'.2⟩ hτ').2.trans (N11_3Fin.seg_ends cr h0 hτ').2.symm⟩

theorem way_eq (G : Geo Φ) (c m : Curve) : way (Φ.front c) m = (Φ.path c).join m := by
  show ((Φ.front c).2.join (Φ.front c).1).join m = _
  rw [(front_path G c).1]

/-- The walk `c` goes along the path `m` after its crossing. -/
def Goes (Φ : Strand A) (c m : Curve) : Prop := (way (Φ.front c) m).Prefix c

theorem gateW_near {B : ArcLabel} {L d : ℝ} {e : End} (O : N11_4Rdn.TubeOK B e L) : N11_4Sdj.gateW B e d ⊆ e.near (d - 40 * L) := by
  intro q hq
  have hq' := N11_4Sdj.mem_gateW.1 hq
  have ha : N11_4Rdn.zm e d q ∈ B.B.area := image_mono (fun _ h => h.1) hq'
  have h1 := O.area ha
  have L0 := O.pos
  have h2 : N11_4Rdn.zm e d q ∈ half := O.box.2.2 ha
  have h3 : N11_4Rdn.zm e d q ∈ e.near (-(40 * L)) := by
    obtain ⟨z, -, hz⟩ := h2
    have hz0 : N11_4Rdn.zm e d q ≠ pt 0 := fun h => half_not_zero (h ▸ O.box.2.2 ha)
    have hzp : N11_4Rdn.zm e d q ≠ pole := by rw [← hz]; exact OnePoint.coe_ne_infty z
    refine N12_2Fin.near_iff.2 (Or.inr ⟨hz0, hzp, ?_⟩)
    have h4 : ¬(0 + L / 2 < level (N11_4Rdn.zm e d q)) := fun h => h1.1 (Or.inr ⟨hz0, h⟩)
    have h5 : ¬(level (N11_4Rdn.zm e d q) < 0 - L / 2) := fun h => h1.2 (Or.inr ⟨hzp, h⟩)
    cases e <;> simp only [End.sign] <;> linarith
  have h4 := (N11_4.zoom_mem_near _ _ _ _).1 h3
  exact N12_2Fin.near_anti (by linarith) h4

/-- The gates of an end lie in its window. -/
theorem gate_wnd (G : Geo Φ) (e : End) : Φ.V e ⊆ wnd Φ e ∧ Φ.W e ⊆ wnd Φ e := by
  have L0 := G.pos
  by_cases h : e.activePart Φ.u Φ.i
  · obtain ⟨h1, h2⟩ := N11_4Sdj.V_act h
    have O := G.tube e (N11_4Sdj.act_ne h)
    rw [h1, h2]
    exact ⟨N11_4.gate_sub O.box O.area L0 e, (gateW_near O).trans subset_rfl⟩
  · obtain ⟨h1, h2⟩ := N11_4Sdj.V_flat h
    rw [h1, h2]
    exact ⟨N12_2Fin.level_near (by linarith), N12_2Fin.level_near (by linarith)⟩

theorem wnd_dj (G : Geo Φ) : Disjoint (wnd Φ Φ.a) (wnd Φ Φ.b) := by
  have := G.dj Φ.a; rwa [show N11_4Sdj.oth Φ.a = Φ.b from N11_4Sdj.oth_A _] at this

theorem WV_dj (G : Geo Φ) : Disjoint (Φ.W Φ.a) (Φ.V Φ.b) := (wnd_dj G).mono (gate_wnd G _).2 (gate_wnd G _).1

/-- What is read from the beginning of a walk. -/
theorem path_ext (G : Geo Φ) (h : P.Prefix Q) (hit : (Φ.path P).finish ∈ Φ.W Φ.a) : Φ.path Q = Φ.path P :=
  N63_6Fin.thr_prefix h (G.W_closed _) (not_disjoint_iff.2 ⟨_, pre_sub (thr_pre P _) (finish_mem _), hit⟩)

theorem front_ext (e : Φ.path Q = Φ.path P) : Φ.front Q = Φ.front P := by
  unfold Strand.front Strand.cross Strand.out; rw [e]

/-- `Mid` sees the path up to the gate and the arc. -/
theorem mid_congr (e : Φ.path Q = Φ.path P) (e' : Φ.arc Q = Φ.arc P) (h : Φ.Mid y P) : Φ.Mid y Q := by
  have e2 : Φ.cross Q = Φ.cross P := congrArg Prod.fst (front_ext e)
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8, a9, a10⟩ := h
  constructor
  · exact ⟨e.symm ▸ a1, fun hb => e.symm ▸ a2 hb, fun hb => e.symm ▸ a3 hb, fun hb => e.trans (a4 hb)⟩
  · rw [e']; exact a5
  · rw [e']; exact a6
  · rw [e', e2]; exact a7
  · rw [e']; exact a8
  · rw [e']; exact a9
  · rw [e']; exact a10

theorem rest_start (c : Curve) : (Φ.path c).finish = (c.after (Φ.path c)).start ∧ (Φ.path c).join (c.after (Φ.path c)) = c :=
  ((N64_2Fin.join_after (thr_pre c _)).symm)

theorem arc_start (c : Curve) : (Φ.path c).finish = (Φ.arc c).start :=
  (rest_start c).1.trans (pre_start (thr_pre _ _)).symm

/-- **`Mid` and the arc are read from a beginning which has them.** -/
theorem mid_ext (G : Geo Φ) (h : P.Prefix Q) (hM : Φ.Mid y P) : Φ.Mid y Q ∧ Φ.arc Q = Φ.arc P ∧ Φ.front Q = Φ.front P := by
  have e := path_ext G h hM.dep.hit
  obtain ⟨s1, s2⟩ := rest_start P
  obtain ⟨z1, z2⟩ := N64_2Fin.join_after h
  set X := P.after (Φ.path P)
  set Z := Q.after P
  have h1 : X.finish = Z.start := by rw [← z2, ← s2, join_finish s1]
  have e1 : Q = (Φ.path P).join (X.join Z) := by rw [← N8_2Arc.join_assoc s1 h1, s2, z1]
  have hX : X.trace ⊆ P.trace := by rw [← s2, trace_join s1]; exact subset_union_right
  have hV : (Φ.arc P).finish ∈ X.trace := pre_sub (thr_pre X _) (finish_mem _)
  have n1 : Q.trace.Nontrivial := by
    refine Set.Nontrivial.mono ⟨_, pre_sub (thr_pre P _) (finish_mem (Φ.path P)), _, hX hV, fun h2 => ?_⟩ (pre_sub h)
    exact disjoint_left.1 (WV_dj G) hM.dep.hit (h2 ▸ hM.hit)
  have e2 : Q.after (Φ.path P) = X.join Z := by
    rw [e1] at n1 ⊢
    exact after_nc (s1.trans (join_start h1).symm) n1
  have ea : Φ.arc Q = Φ.arc P := by
    show (Q.after (Φ.path Q)).through _ = X.through _
    rw [e, e2]
    exact N63_6Fin.thr_prefix (N10_9Fin.prefix_join h1) (G.V_closed _) (not_disjoint_iff.2 ⟨_, hV, hM.hit⟩)
  exact ⟨mid_congr e ea hM, ea, front_ext e⟩

/-- The walk goes along its arc. -/
theorem goes_arc (G : Geo Φ) (c : Curve) : Goes Φ c (Φ.arc c) := by
  unfold Goes
  rw [way_eq G]
  obtain ⟨s1, s2⟩ := rest_start c
  conv_rhs => rw [← s2]
  exact join_pre (arc_start c) (thr_pre _ _)

theorem goes_pre (G : Geo Φ) (hs : (Φ.path c).finish = m.start) (h : m.Prefix m') (h' : Goes Φ c m') : Goes Φ c m := by
  unfold Goes at *
  rw [way_eq G] at *
  exact StrongMarkov.prefix_trans (join_pre hs h) h'

/-- **The walk up to the end of its arc is over.** -/
theorem over_arc (G : Geo Φ) (hc : c.Simple) (h : Φ.Mid y c) : Over Φ y (Φ.front c) (Φ.arc c) := by
  have hq := goes_arc G c
  unfold Goes at hq
  unfold Over
  rw [way_eq G] at hq ⊢
  have s0 := arc_start (Φ := Φ) c
  set Q := (Φ.path c).join (Φ.arc c)
  have tQ : Q.trace = (Φ.path c).trace ∪ (Φ.arc c).trace := trace_join s0
  have nQ : Q.trace.Nontrivial := (simple_nt h.simple).mono (tQ ▸ subset_union_right)
  have mW : ¬Disjoint (Φ.path c).trace (Φ.W Φ.a) := not_disjoint_iff.2 ⟨_, finish_mem _, h.dep.hit⟩
  have eP : Φ.path Q = Φ.path c := by
    show Q.through _ = _
    rw [N63_6Fin.thr_prefix (N10_9Fin.prefix_join s0) (G.W_closed _) mW]
    exact (N63_6Fin.thr_prefix (thr_pre c _) (G.W_closed _) mW).symm
  have mV : ¬Disjoint (Φ.arc c).trace (Φ.V Φ.b) := not_disjoint_iff.2 ⟨_, finish_mem _, h.hit⟩
  have eA : Φ.arc Q = Φ.arc c := by
    show (Q.after (Φ.path Q)).through _ = _
    rw [eP, after_nc s0 nQ]
    exact (N63_6Fin.thr_prefix (thr_pre (c.after (Φ.path c)) _) (G.V_closed _) mV).symm
  exact ⟨pre_simple hc hq nQ, mid_congr eP eA h, front_ext eP, eA⟩

/-- The arc has only its last point in the gate. -/
theorem arc_meet (G : Geo Φ) (c : Curve) : (Φ.arc c).trace ∩ Φ.V Φ.b ⊆ {(Φ.arc c).finish} := N11_4Sgl.first_only (G.V_closed _)

/-- **A beginning of the walk which has not yet left the gate of the other box** is a beginning of the arc. -/
theorem pre_arc (G : Geo Φ) (hc : c.Simple) (h : Φ.Mid y c) (hs : (Φ.path c).finish = m.start) (hm : Goes Φ c m) (hV : m.trace ∩ Φ.V Φ.b ⊆ {m.finish}) :
    m.Prefix (Φ.arc c) ∧ (m.finish ∈ Φ.V Φ.b → m = Φ.arc c) := by
  have s0 := arc_start (Φ := Φ) c
  have ha := goes_arc G c
  unfold Goes at hm ha
  rw [way_eq G] at hm ha
  have key : m.Prefix (Φ.arc c) := by
    rcases pre_total hm ha with h1 | h1
    · exact cancel hs s0 h1
    · have h2 := cancel s0 hs h1
      have h3 := hV ⟨pre_sub h2 (finish_mem _), h.hit⟩
      have n : m.trace.Nontrivial := (simple_nt h.simple).mono (pre_sub h2)
      have sm : m.Simple := by
        have h4 := pre_simple hc hm (n.mono (by rw [trace_join hs]; exact subset_union_right))
        obtain ⟨a, ha, e1, e2⟩ := N60_4Fin.join_split hs
        rw [← e2]
        have ha1 : a < 1 := lt_of_le_of_ne ha.2 fun e => by
          rw [← e2, e, N7_4.part_self_eq_const, DefectA06.trace_const] at n
          exact not_nontrivial_singleton n
        exact N4_5B.simple_part h4 ha.1 ha1 le_rfl
      rw [pre_last sm h2 h3]; exact pre_refl _
  refine ⟨key, fun h5 => ?_⟩
  exact pre_last h.simple key (arc_meet G c ⟨pre_sub key (finish_mem _), h5⟩)

end IGBlueprint.Lib.N11_4Shb
