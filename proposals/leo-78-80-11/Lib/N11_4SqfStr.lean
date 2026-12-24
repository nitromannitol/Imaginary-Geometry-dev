import IGBlueprint.Lib.N11_4SqfRun
import IGBlueprint.Lib.N11_4ShhUnq

/-! # Node 11.4, the middle of a walk, `RecStep`: the strokes are the same

`Two.stroke`: a stroke of a state is a stroke of every state with the same records. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N12_2Fin (tip near_iff bp)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z z' : Pt} {γ γ' : Fin 3 → ℂ → Sph} {d d' : ChordData} {σ : Curve}

theorem goes_of (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (s : Stroke Φ z σ) : Goes z σ := ⟨s.simple, (P_eq h hi).2.trans s.start.symm, s.meet⟩

theorem start_P (h : Ready Φ N₀ B₀ z) : Φ.a.turn (pt 0) ∈ z.P.trace := by
  rw [← h.way.start, ← N11_4Ssn.prefix_start (cut_prefix (way z.u z.m) {z.d.launch})]
  exact sta_mem _

theorem tip_eq (e : End) : tip e = e.turn (pt 0) := by
  have e0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
  cases e <;> simp [tip, End.turn, e0]

/-- At an end where the walk follows the first one, the flank is dead. -/
theorem dead_rdg (hv : Φ.p.valid) (hc : Φ.p.clearEnds (Φ.h Φ.a - 40 * Φ.L)) (ht : Twin Φ.i Φ.a Φ.u) {q : Sph} (hq : q ∈ wnd Φ Φ.a) (hn : q ≠ Φ.a.turn (pt 0)) :
    rdg Φ q ≤ -2 := by
  unfold rdg
  rw [ite_eq_right (by simp [ht.1])]
  split_ifs with hr
  · rcases near_iff.1 hq with k | ⟨k0, k1, -⟩
    · exact absurd (k.trans (tip_eq _)) hn
    · obtain ⟨t, h0, rfl⟩ : ∃ t : ℝ, 0 < t ∧ q = bp Φ.s t := by
        rw [N10_7Fin.closure_ray] at hr
        rcases hr with k | k | ⟨x, hx, rfl⟩
        · exact absurd k k0
        · exact absurd k k1
        · exact ⟨Φ.s.sign * x, hx, by unfold bp; rw [sgq]⟩
      have e1 : ‖value (bp Φ.s t)‖ = t := by
        show ‖((Φ.s.sign * t : ℝ) : ℂ)‖ = t
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, show |Φ.s.sign| = 1 by cases Φ.s <;> simp [Side.sign], one_mul, abs_of_pos h0]
      have e2 : Φ.u.val t = Φ.a.wallValue Φ.u := N11_4Sdj.val_near hv hc h0 hq
      rw [e1, e2, max_eq_left (by linarith [ht.2])]
      norm_num
  · exact le_rfl

/-- The dead points there. -/
theorem dead_ded (hv : Φ.p.valid) (hc : Φ.p.clearEnds (Φ.h Φ.a - 40 * Φ.L)) (ht : Twin Φ.i Φ.a Φ.u) (y : Curve) {q : Sph} (hq : q ∈ wnd Φ Φ.a)
    (hn : q ≠ Φ.a.turn (pt 0)) : q ∈ ded Φ y := by
  have hi : Φ.i = false := by simpa using ht.1
  show if Φ.i then _ else _
  rw [ite_eq_right (by rw [hi]; exact Bool.false_ne_true)]
  intro hr
  rcases (norm_nonneg (value q)).lt_or_eq with h0 | h0
  · have e0 : N11_4Shh.pnt Φ ‖value q‖ = q := (N11_4Shh.ray_pnt hr h0).symm
    have oa : IsOpen (wnd Φ Φ.a \ {Φ.a.turn (pt 0)}) := (N10_9Fin.isOpen_near _ _).sdiff isClosed_singleton
    have h1 := (N11_4Shh.pnt_cont Φ).continuousAt.eventually (oa.mem_nhds (by rw [e0]; exact ⟨hq, hn⟩))
    filter_upwards [nhdsWithin_le_nhds h1] with r hr' _ using dead_rdg hv hc ht hr'.1 hr'.2
  · rw [← h0]
    filter_upwards [self_mem_nhdsWithin] with r hr' _ using (N11_4Shh.rdg_neg hi hr').le

/-- There a stroke does not come back into the window. -/
theorem twin_off (hv : Φ.p.valid) (hc : Φ.p.clearEnds (Φ.h Φ.a - 40 * Φ.L)) (ht : Twin Φ.i Φ.a Φ.u) (hb : ¬Boxed Φ.i Φ.a Φ.u) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle)
    (s : Stroke Φ z σ) : Disjoint σ.trace (wnd Φ Φ.a) := by
  have hm : z.μ = .launch := by
    cases k : z.μ with
    | fresh => exact absurd (h.fresh k).1 hb
    | launch => rfl
    | idle => exact absurd k hi
  obtain ⟨l1, -, l3, -⟩ := h.launch hm
  have ls : z.d.launch ∉ wnd Φ Φ.a := l1 ▸ fun k => l3 (.inl k)
  have hg := goes_of h hi s
  obtain ⟨e, he, hd, -, hy⟩ := s.sofar.free hb
  have key : ∀ q ∈ σ.trace, q ∈ wnd Φ Φ.a → q = σ.finish := by
    intro q hq hw
    have hns : q ≠ σ.start := fun k => ls (s.start ▸ k ▸ hw)
    have h1 : q ∈ (z.m.join σ).trace := by rw [N7_3Fin.trace_join hg.link]; exact .inr hq
    obtain ⟨e1, e2⟩ := N64_2Fin.join_after he
    rw [← e1, N7_3Fin.trace_join e2] at h1
    have h2 : q ∈ e.trace := h1.resolve_right fun k => disjoint_left.1 hd k hw
    have h3 : q ∈ (Φ.a.outward z.y).trace := by
      obtain ⟨f1, f2⟩ := N64_2Fin.join_after (cut_prefix (Φ.a.outward z.y) (Φ.W Φ.a))
      rw [← f1, N7_3Fin.trace_join f2]
      exact .inr (pre_sub (hy ht) h2)
    have h4 : q ∈ wal Φ z.y := by
      rw [y_wal ht.1]
      unfold End.outward at h3
      split_ifs at h3
      · exact h3
      · rwa [trace_rev] at h3
    have h5 : q ≠ Φ.a.turn (pt 0) := fun k => hns (s.meet ⟨hq, k ▸ start_P h⟩)
    exact s.first ⟨hq, .inr ⟨h4, dead_ded hv hc ht z.y hw h5, hns⟩⟩
  rw [disjoint_left]
  intro q hq hw
  have hf : σ.run 1 ∈ wnd Φ Φ.a := by
    have := key q hq hw
    rw [this] at hw; exact hw
  have hc : ContinuousWithinAt σ.run (Icc 0 1) 1 := N11_3Fin.run_cont σ 1 ⟨zero_le_one, le_rfl⟩
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), σ.run t ∈ wnd Φ Φ.a ∧ t ∈ Ioo (0 : ℝ) 1 := by
    have h2 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    have h3 : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := nhdsWithin_le_of_mem (mem_of_superset h2 Ioo_subset_Icc_self)
    exact ((hc.mono_left h3).eventually ((N10_9Fin.isOpen_near _ _).mem_nhds hf)).and h2
  obtain ⟨t, ht1, ht2⟩ := h1.exists
  have := s.simple ⟨ht2.1.le, ht2.2.le⟩ ⟨zero_le_one, le_rfl⟩ (key _ ⟨t, Ioo_subset_Icc_self ht2, rfl⟩ ht1)
  exact ht2.2.ne this

theorem clr {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) : Φ.p.clearEnds (Φ.h Φ.a - 40 * Φ.L) :=
  N11_4Sdj.clear_mono T.ok.clear (by linarith [N11_4Sdp.deep_le T.geo Φ.a])

/-- What is known of the paths which run off the gates. -/
structure Off (Φ : Strand A) (z : Pt) (γ : Fin 3 → ℂ → Sph) (d : ChordData) : Prop where
  run : ∀ σ : Curve, (∀ j, Act j z → Disjoint σ.trace (γ j '' long)) → (Run z.d σ ↔ Run d σ)
  off : ∀ σ, Stroke Φ z σ → ∀ j, Act j z → Disjoint σ.trace (γ j '' long)

/-- The dead points of the flank are the same. -/
theorem Two.ded (h : Two Φ N₀ B₀ z z' γ γ' d d') {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) {q : Sph} (hq : q ∈ N11_4Sdm.ded Φ z.y) : q ∈ N11_4Sdm.ded Φ z'.y := by
  have a := h.r.around
  have a' := h.r'.around
  have hb : N11_4Sdj.Before Φ z.y := a.first
  have hb' : N11_4Sdj.Before Φ z'.y := a'.first
  have e1 := N11_4Sdp.res_view T.geo T.big a.mid hb a.dummy
  have e2 := N11_4Sdp.res_view T.geo T.big a'.mid hb' a'.dummy
  have g1 := N11_4Sdp.mem_goodV T.geo T.big (G := univ) a.mid hb a.dummy trivial
  have g2 := N11_4Sdp.mem_goodV T.geo T.big (G := univ) a'.mid hb' a'.dummy trivial
  have := N11_4Shh.ded_same T g1 g2 (congrArg (fun r => r.1.1) h.rf) (q := q) (by rw [e1.2]; exact hq)
  rwa [e2.2] at this

/-- **A stroke of the one is a stroke of the other.** -/
theorem Two.stroke (h : Two Φ N₀ B₀ z z' γ γ' d d') (o : Off Φ z γ d) (o' : Off Φ z' γ' d') {Dm : ℝ} (T : N11_4Sch.Site Φ Dm)
    (s : Stroke Φ z σ) : Stroke Φ z' σ := by
  have hd := o.off σ s
  have hd' : ∀ j, Act j z' → Disjoint σ.trace (γ' j '' long) := fun j hj => (h.gate j ((h.act j).2 hj)).image_eq ▸ hd j ((h.act j).2 hj)
  have R : Run d σ := (o.run σ hd).1 (stroke_run s)
  have hcl : ∀ q ∈ σ.trace, q ∈ closure d.region := fun q hq => run_cl h.l.cl.good R hq
  have R' : Run z'.d σ := (o'.run σ hd').2 (run_same h.l.cl.good h.word h.chart R)
  have em : z'.m = z.m := (congrArg (fun r => r.2) h.rf).symm
  have eu : z'.u.1 = z.u.1 := (congrArg (fun r => r.1.2) h.rf).symm
  have st : σ.start = z'.d.launch := s.start.trans h.launch
  have meet : σ.trace ∩ z'.P.trace ⊆ {σ.start} := fun q hq => s.meet ⟨hq.1, (h.mem_P (hcl q hq.1)).2 hq.2⟩
  have wl : ∀ q ∈ σ.trace, q ≠ σ.start → (q ∈ wal Φ z.y ↔ q ∈ wal Φ z'.y) := fun q hq hn => by
    constructor
    · exact fun k => (h.sub_W (hcl q hq) k).resolve_right fun k => hn (s.meet ⟨hq, k.2.2⟩)
    · exact fun k => (h.symm.sub_W (h.region ▸ hcl q hq) k).resolve_right fun k => hn (meet ⟨hq, k.2.2⟩)
  have G := goes_of h.r h.i s
  have G' : Goes z' σ := ⟨s.simple, (P_eq h.r' h.i').2.trans st.symm, meet⟩
  have so : Sofar Φ z'.y z'.u (z'.m.join σ) := by
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [em, eu]; exact s.sofar.boxed hb
    · by_cases ht : Twin Φ.i Φ.a Φ.u
      · have hm : z'.μ = .launch := by
          cases k : z'.μ with
          | fresh => exact absurd (h.r'.fresh k).1 hb
          | launch => rfl
          | idle => exact absurd k h.i'
        obtain ⟨e, he, hdis, hf, hy⟩ := (h.r'.launch hm).2.2.2.1.free hb
        obtain ⟨p1, p2⟩ := after_pre G' he
        refine ⟨e, p1, ?_, hf, hy⟩
        rw [p2]
        exact disjoint_union_left.2 ⟨hdis, twin_off T.hp (clr T) ht hb h.r h.i s⟩
      · obtain ⟨e, he, hdis, hf, -⟩ := s.sofar.free hb
        rw [em]
        exact ⟨e, he, hdis, hf, fun k => absurd k ht⟩
  refine ⟨s.simple, st, run_stage s.simple R', ?_, ?_, meet, ?_, so, ?_, h.i'⟩
  · intro q hq
    have hq' : q ∈ σ.trace := image_mono Ioo_subset_Icc_self hq
    have hn : q ≠ σ.start := by
      rintro rfl
      obtain ⟨t, ht, e⟩ := hq
      exact ht.1.ne' (s.simple (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ e)
    rcases s.inside hq with k | k
    · left
      rcases h.l.cl.bd q (hcl q hq') k with k | ⟨_, ⟨j, hj, rfl⟩, y, hy, e⟩
      · exact h.l'.cl.sub (h.region ▸ k)
      · exact absurd ⟨_, posS_long (Stp.end_pos hy), e.symm⟩ (disjoint_left.1 (hd j hj) hq')
    · exact .inr ((wl q hq' hn).1 k)
  · exact disjoint_left.2 fun q hq k => disjoint_left.1 s.mid hq (h.symm.sub_x (h.region ▸ hcl q hq) k)
  · rintro q ⟨hq, k⟩
    refine s.first ⟨hq, k.imp_right fun k => ⟨(wl q hq k.2.2).2 k.1, h.symm.ded T k.2.1, k.2.2⟩⟩
  · rcases s.stop with ⟨b, hf, M, ha⟩ | ⟨hf, k⟩
    · left
      have a1 : (z.m.join σ).through (Φ.V Φ.b) = z.m.join σ := (arc_eq h.r h.i G).symm.trans ha
      have a2 : Φ.arc (way z'.u (z'.m.join σ)) = z'.m.join σ := by rw [arc_eq h.r' h.i' G', em, a1]
      have a3 : Φ.arc (way z'.u (z'.m.join σ)) = Φ.arc (way z.u (z.m.join σ)) := by rw [a2, ha, em]
      have c1 : Φ.cross (way z'.u (z'.m.join σ)) = z'.u.1 := congrArg Prod.fst (front_eq h.r' h.i' G')
      have c2 : Φ.cross (way z.u (z.m.join σ)) = z.u.1 := congrArg Prod.fst (front_eq h.r h.i G)
      refine ⟨b, hf, ⟨dep_eq' h.r' h.i' G', a3 ▸ M.simple, a3 ▸ M.hit, fun hb => ?_, fun hb => ?_, fun hb => a3 ▸ M.boxed₁ hb, fun hb => absurd b hb⟩, a2⟩
      · rw [a3, c1, eu, ← c2]; exact M.boxed₀ hb
      · rw [a2]; exact so.free hb
    · exact .inr ⟨(wl _ (fin_mem σ) (start_ne s.simple)).1 hf, h.ded T k.1, k.2⟩

theorem Two.stroke_iff (h : Two Φ N₀ B₀ z z' γ γ' d d') (o : Off Φ z γ d) (o' : Off Φ z' γ' d') {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) (σ : Curve) :
    Stroke Φ z σ ↔ Stroke Φ z' σ := ⟨h.stroke o o' T, h.symm.stroke o' o T⟩

end IGBlueprint.Lib.N11_4Sqf
