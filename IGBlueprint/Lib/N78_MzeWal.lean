import IGBlueprint.Lib.N78_MyxStp
import IGBlueprint.Lib.N78_MxiLns
import IGBlueprint.Lib.N78_MywLns
import IGBlueprint.Lib.N78_MymLen
import IGBlueprint.Lib.N78_MypTop
import IGBlueprint.Lib.N61_3FinPln

/-!
# Node 78.1, `EdgeStepJ`: a lens read in the plane

`l` is a lens of the gap of the held path `F`. `bank_time`: along each half of the real line `look l` runs forwards along `F`. `edge_held`: the boundary of the half plane is read on `F`.
`look_open`, `look_inj`: the open half plane is read once, in the open lens. `moving_time`: the moving path is in the open lens only at the times of the lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mze
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N29_5Fin (lineArc lt)
open IGBlueprint.Lib.N77_5Second (Span triple_of pl)
open IGBlueprint.Lib.N77_5FinFst.Len (Clk ex ex_mid inner exists_clk)
open IGBlueprint.Lib.N78_SlnFin (phys ex_translate)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- **The clock of one bank.** -/
theorem bank_time {l : Lens} (hv : l.valid) {e : Passage} (he : e.line) {s t : ℝ} (hs : Span l e s t) (σ : Side)
    (hw : (e.packedLine.between l.entry l.exit).openTrace = bank l.chart σ) :
    ∃ θ : ℝ → ℝ, StrictMono θ ∧ ∀ x : ℝ, θ x ∈ Ioo s t ∧ look l (realPt (σ.sign * Real.exp x)) = ex e (θ x) := by
  have hσ : σ.sign * σ.sign = 1 := by cases σ <;> norm_num [Side.sign]
  have hσ0 : σ.sign ≠ 0 := fun e => by rw [e] at hσ; simp at hσ
  let g : I → Sph := fun x => pt (lineArc e.pos x)
  have hg : IsClosedEmbedding g := by
    refine Continuous.isClosedEmbedding ?_ fun x y hxy => Subtype.ext (N77_5Second.arc_inj he x.2 y.2 hxy)
    exact (N77_2Fin.arc_cont (pl he)).comp_continuous continuous_subtype_val fun x => x.2
  have hmem : ∀ x : ℝ, realPt (σ.sign * Real.exp x) ∈ closure half := fun x => N9_8.realPt_mem_closure_half _
  have key : ∀ x : ℝ, ∃ y : I, (y : ℝ) ∈ Ioo s t ∧ g y = l.chart (realPt (σ.sign * Real.exp x)) := by
    intro x
    have h1 : l.chart (realPt (σ.sign * Real.exp x)) ∈ bank l.chart σ :=
      ⟨_, ⟨_, by show 0 < σ.sign * (σ.sign * Real.exp x); rw [← mul_assoc, hσ, one_mul]; exact Real.exp_pos x, rfl⟩, rfl⟩
    rw [← hw, (N77_5Second.between_span he hs).2] at h1
    obtain ⟨_, ⟨z, hz, rfl⟩, e1⟩ := h1
    exact ⟨⟨z, hs.s0.1.trans hz.1.le, hz.2.le.trans hs.t1.2⟩, hz, e1⟩
  choose θ hθ hgθ using key
  have hrc : Continuous fun x : ℝ => realPt x := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hcc : Continuous fun x : ℝ => l.chart (realPt x) := hv.2.2.1.comp_continuous hrc fun x => N9_8.realPt_mem_closure_half _
  have hθc : Continuous θ := by
    rw [hg.isInducing.continuous_iff]
    have : g ∘ θ = fun x => l.chart (realPt (σ.sign * Real.exp x)) := funext hgθ
    rw [this]
    exact hcc.comp (by fun_prop)
  have hθi : Function.Injective θ := by
    intro x y hxy
    have h1 : l.chart (realPt (σ.sign * Real.exp x)) = l.chart (realPt (σ.sign * Real.exp y)) := by rw [← hgθ, ← hgθ, hxy]
    have h2 := OnePoint.coe_injective (hv.2.2.2.1.injOn (hmem x) (hmem y) h1)
    exact Real.exp_injective (mul_left_cancel₀ hσ0 (Complex.ofReal_injective h2))
  have hθm : StrictMono θ := by
    refine (hθc.strictMono_of_inj hθi).resolve_right fun ha => ?_
    have h1 : Tendsto (fun x : ℝ => g (θ x)) atBot (𝓝 (g ⟨s, hs.s0⟩)) := by
      have e1 : g ⟨s, hs.s0⟩ = l.chart (realPt (σ.sign * 0)) := by
        rw [mul_zero]; show pt (lineArc e.pos s) = _
        rw [← hs.entry]; simp [Lens.entry, realPt]
      rw [e1]
      simp only [hgθ]
      exact (hcc.tendsto _).comp (Real.tendsto_exp_atBot.const_mul _)
    have h2 := hg.isInducing.tendsto_nhds_iff.2 h1
    have h3 : θ 0 ≤ ⟨s, hs.s0⟩ := ge_of_tendsto h2 ((eventually_le_atBot 0).mono fun x hx => ha.antitone hx)
    exact absurd (hθ 0).1 (not_lt.2 h3)
  refine ⟨fun x => θ x, fun x y h => hθm h, fun x => ⟨hθ x, ?_⟩⟩
  rw [N78_Myw.look_of (hmem x), ← hgθ]

section Pair
variable {F M : Curve} {a b : Passage} (h : orderedLifts a b (F, M)) {l : Lens} (hl : l.incident a (a.translate 1))
include h hl

/-- **On each half of the real line `look` runs forwards along the held path.** -/
theorem bank_run {y y' : ℝ} (hy : 0 < y ∧ y ≤ y' ∨ y' ≤ y ∧ y < 0) : ∃ u ∈ I, ∃ u' ∈ I, u ≤ u' ∧ look l (realPt y) = F.run u ∧ look l (realPt y') = F.run u' := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk h.1
  have hc : Clk F a φ ψ := hc
  obtain ⟨⟨s, t, A⟩, ⟨s', t', C⟩, -⟩ := N78_Mxi.spans h hl
  have T := (triple_of h).1
  obtain ⟨hv, -, w1, w2, w3, w4⟩ := hl
  have fin : ∀ {x x' : ℝ}, x ∈ I → x' ∈ I → x ≤ x' → look l (realPt y) = ex a x → look l (realPt y') = ex a x' →
      ∃ u ∈ I, ∃ u' ∈ I, u ≤ u' ∧ look l (realPt y) = F.run u ∧ look l (realPt y') = F.run u' := fun {x x'} hx hx' hle e e' =>
    ⟨φ x, hc.mφ hx, φ x', hc.mφ hx', hc.mono.monotoneOn hx hx' hle, by rw [hc.run x hx, e], by rw [hc.run x' hx', e']⟩
  rcases hy with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · obtain ⟨θ, m, hθ⟩ := bank_time hv T.ha A .right w3
    have e : ∀ r : ℝ, 0 < r → realPt r = realPt (Side.sign .right * Real.exp (Real.log r)) := fun r hr => by
      rw [Real.exp_log hr, show Side.sign .right = 1 from rfl, one_mul]
    have hm := fun x : ℝ => (⟨A.s0.1.trans (hθ x).1.1.le, (hθ x).1.2.le.trans A.t1.2⟩ : θ x ∈ I)
    exact fin (hm (Real.log y)) (hm (Real.log y')) (m.monotone (Real.log_le_log h0 h1)) (by rw [e y h0]; exact (hθ _).2)
      (by rw [e y' (h0.trans_le h1)]; exact (hθ _).2)
  · obtain ⟨θ, m, hθ⟩ := bank_time hv T.hc C .left w4
    have e : ∀ r : ℝ, r < 0 → realPt r = realPt (Side.sign .left * Real.exp (Real.log (-r))) := fun r hr => by
      rw [Real.exp_log (neg_pos.2 hr), show Side.sign .left = -1 from rfl, neg_one_mul, neg_neg]
    have hm := fun x : ℝ => (⟨C.s0.1.trans (hθ x).1.1.le, (hθ x).1.2.le.trans C.t1.2⟩ : θ x ∈ I)
    exact fin (hm (Real.log (-y))) (hm (Real.log (-y'))) (m.monotone (Real.log_le_log (neg_pos.2 h0) (neg_le_neg h1)))
      (by rw [e y h0, ← ex_translate a (hm _)]; exact (hθ _).2) (by rw [e y' (h1.trans_lt h0), ← ex_translate a (hm _)]; exact (hθ _).2)

/-- **The boundary of the half plane is read on the held path.** -/
theorem edge_held {z : Sph} (hz : z ∈ closure half) (hn : z ∉ half) : look l z ∈ F.trace := by
  obtain ⟨⟨s, t, A⟩, -, -⟩ := N78_Mxi.spans h hl
  rcases N78_Myp.cl_cases hz with h1 | rfl | ⟨y, rfl⟩
  · exact absurd h1 hn
  · rw [N78_Myw.look_of hz, show l.chart pole = _ from A.exit, N78_Mxi.lifts_trace h.1]
    exact ⟨t, A.t1, rfl⟩
  · rcases lt_trichotomy y 0 with h0 | rfl | h0
    · obtain ⟨u, hu, -, -, -, e, -⟩ := bank_run h hl (y := y) (y' := y) (Or.inr ⟨le_rfl, h0⟩)
      exact ⟨u, hu, e.symm⟩
    · rw [N78_Myw.look_of hz, ← N78_Myp.zero_eq, show l.chart (pt 0) = _ from A.entry, N78_Mxi.lifts_trace h.1]
      exact ⟨s, A.s0, rfl⟩
    · obtain ⟨u, hu, -, -, -, e, -⟩ := bank_run h hl (y := y) (y' := y) (Or.inl ⟨h0, le_rfl⟩)
      exact ⟨u, hu, e.symm⟩

theorem look_open {z : Sph} (hz : z ∈ half) : look l z ∈ phys l ∧ look l z ∉ F.trace := by
  have h1 : look l z ∈ phys l := by
    obtain ⟨u, hu, e⟩ := hl.1.2.1 hz
    rw [N78_Myw.look_of (subset_closure hz), ← e, N34_4.expPacked_packed]
    exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨h1, disjoint_left.1 (N78_Mxi.phys_off h hl) h1⟩

/-- **A point of the open half plane is read once.** -/
theorem look_inj {z z' : Sph} (hz : z ∈ half) (hz' : z' ∈ closure half) (e : look l z = look l z') : z = z' := by
  have hz2 : z' ∈ half := by_contra fun hn => (look_open h hl hz).2 (e ▸ edge_held h hl hz' hn)
  obtain ⟨u, hu, e1⟩ := hl.1.2.1 hz
  obtain ⟨u', hu', e2⟩ := hl.1.2.1 hz2
  rw [N78_Myw.look_of (subset_closure hz), N78_Myw.look_of hz', ← e1, ← e2, N34_4.expPacked_packed, N34_4.expPacked_packed] at e
  have hi := (triple_of h).2.2.2.2.2.1
  obtain ⟨z0, -, ed⟩ := hl.2.1
  have hs : ∀ {v}, v ∈ points l.dom → v ∈ a.gapRegion (a.translate 1) := fun hv => connectedComponentIn_subset _ _ (ed ▸ hv)
  have h3 : u = u' := hi.injOn (hs hu) (hs hu') (OnePoint.coe_injective e)
  exact hl.1.2.2.2.1.injOn (subset_closure hz) hz' (by rw [← e1, ← e2, h3])

/-- **The moving path is in the open lens only at the times of the lens.** -/
theorem moving_time {p q : ℝ} (S : Span l b p q) {y : ℝ} (hy : y ∈ I) (hp : ex b y ∈ phys l) : y ∈ Ioo p q := by
  have T := (triple_of h).1
  have hcr := (triple_of h).2.2.2.2.2.2.2.1 _ hl
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hp
  obtain ⟨y0, e1⟩ := inner hy (Complex.exp_ne_zero _) e.symm
  obtain ⟨n, e2⟩ := N78_FlfFin.deck_of_exp e1
  obtain ⟨z0, -, ed⟩ := hl.2.1
  have hg : z ∈ N77_5Second.gap a (a.translate 1) := connectedComponentIn_subset _ _ (ed ▸ hz)
  have hz1 : b.pos (lt y) ∈ points l.dom := by
    obtain ⟨n', e3⟩ := N78_FlfFin.deck_of_exp e1.symm
    have h4 : n' = 0 := N78_Mym.one_turn (N77_2Fin.core_of_ordered h) (by rw [← e3]; exact hg)
    rw [h4, N78_FlfFin.deck_zero] at e3
    rw [← e3]; exact hz
  have hr : pt (lineArc b.pos y) ∈ l.room := by rw [N77_5Second.arc_mid y0]; exact mem_image_of_mem _ hz1
  have hm := N77_5Second.mem_span T.hb S hcr hy (subset_closure hr)
  have hh := N77_5FinFst.Len.inv_room hl.1 hr
  refine ⟨hm.1.lt_of_ne ?_, hm.2.lt_of_ne ?_⟩
  · rintro rfl
    rw [← S.entry, show l.entry = l.chart (pt 0) from rfl, N77_5FinFst.Len.inv_left hl.1 N78_Myw.zero_half] at hh
    exact StrongMarkov.pt_zero_not_mem_half hh
  · rintro rfl
    rw [← S.exit, show l.exit = l.chart pole from rfl, N77_5FinFst.Len.inv_left hl.1 N78_Myw.pole_half] at hh
    exact N78_Myw.pole_not_half hh

end Pair
end IGBlueprint.Lib.N78_Mze
