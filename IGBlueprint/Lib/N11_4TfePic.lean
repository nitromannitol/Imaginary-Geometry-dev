import IGBlueprint.Lib.N11_4TfeTrn

/-! # Node 11.4, the third gate, `ReadStep`: the picture of the gate between the two flanks

`Setup.pic`: the flanks, read towards the end by `turn`, the chart and the gate form a `Pic`, with the radii `exp (11 L)` and `exp (6 L)`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa

namespace Setup
variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve} {F : Side → ℝ → Sph} {τ : Side → ℝ} {f : SphereMap}
  {p q : Side → ℝ} {δ H : ℝ} {γ : Gate} {a b : ℝ → ℝ} (S : Setup J N Q ε g F τ f p q δ H γ a b)
include S

/-- The end of the rail on the side `s`. -/
def _root_.IGBlueprint.Lib.N11_4Tfe.rl (f : SphereMap) (a b : ℝ → ℝ) : Side → Sph
  | .left => f (realPt (a 0))
  | .right => f (realPt (b 0))

theorem rl_front (s : Side) : rl f a b s ∈ front J (on J g s) := by
  cases s
  · exact S.test.railL 0 (by norm_num)
  · exact S.test.railR 0 (by norm_num)

theorem rl_cap (s : Side) : rl f a b s ∈ cap J 11 := by
  cases s
  · have := S.gate_cap (mem_seg0 (t := 0) (by norm_num) (y := 0) (by norm_num))
    rwa [S.arch.left 0 (by norm_num)] at this
  · have := S.gate_cap (mem_seg0 (t := 0) (by norm_num) (y := 1) (by norm_num))
    rwa [S.arch.right 0 (by norm_num)] at this

theorem rl_time (s : Side) : ∃ u ∈ Ioo (0 : ℝ) 1, u ≤ τ (departSide J.e s) ∧ F (departSide J.e s) u = rl f a b s ∧
    ∀ v ∈ Icc 0 u, F (departSide J.e s) v ∈ cap J 11 := by
  have h := S.rl_front s
  have h' : rl f a b s ∈ front J (N11_3Fin.seg (F (departSide J.e s)) 0 (τ (departSide J.e s))) := S.pre (departSide J.e s) ▸ h
  obtain ⟨u, hu, e, h11, -⟩ := (mem_front J (S.cont _) (S.inj _) le_rfl (S.τ0 _) (S.τ1 _)).1 h'
  refine ⟨u, ⟨hu.1.lt_of_ne ?_, (hu.2.trans (S.τ1 _)).lt_of_ne ?_⟩, hu.2, e, fun v hv => ?_⟩
  · rintro rfl
    rw [S.start] at e
    exact S.front_lev h (e ▸ end_lev J 6)
  · rintro rfl
    rw [S.fin] at e
    exact (S.rl_cap s).1 e.symm
  · rcases hv.2.eq_or_lt with rfl | k
    · rw [e]; exact S.rl_cap s
    · exact lev_cap J _ (h11 v ⟨hv.1, k⟩)

theorem first_trace (s : Side) {u v : ℝ} (hv : v ≤ τ (departSide J.e s)) (hu : u ∈ Icc 0 v) : F (departSide J.e s) u ∈ (on J g s).trace := by
  show _ ∈ (g (departSide J.e s)).trace
  rw [S.trace]; exact ⟨u, ⟨hu.1, hu.2.trans hv⟩, rfl⟩

theorem f_dom {u : Sph} (hu : u ∈ half) : f u ∈ dom J N g := S.cht.normal.1.1.2.2.1.mapsTo hu

/-- The base of the domain is over a point which is seen from the other end. -/
theorem base : ∃ u ∈ half, u ∉ Und γ a b ∧ u ∉ γ '' transverse ∧ Real.exp (11 * J.L) < ‖value ((J.e.turn ∘ f) u)‖ := by
  have h0 : (dom J N g).Nonempty := ⟨_, S.gate_dom N11_4Tfr.mid_hi.1⟩
  have h1 : pt (N11_4Tfa.basePt J) ∈ dom J N g := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 h0)
  obtain ⟨u, hu, e⟩ := S.cht.normal.1.1.2.2.1.surjOn h1
  have hr : ‖value ((J.e.turn ∘ f) u)‖ = Real.exp (21 * J.L) := by
    show ‖value (J.e.turn (f u))‖ = _
    rw [e, N11_4Tfc.turn_base]
    show ‖(Real.exp (21 * J.L) : ℂ) * Complex.I‖ = _
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlt : Real.exp (11 * J.L) < Real.exp (21 * J.L) := Real.exp_lt_exp.2 (by nlinarith [S.L])
  have hW : u ∈ Wc J N ε g f := S.cht.low u (subset_closure hu) fun k => absurd ((clev_cap k).2) (not_le.2 (by
    show _ < ‖value (J.e.turn (f u))‖
    rw [show ‖value (J.e.turn (f u))‖ = _ from hr]; exact hlt))
  have hga : ∀ z ∈ transverse, γ z ∉ Wc J N ε g f := fun z hz => S.test.clear z (rails_full (N11_4Tfr.trans_sub hz))
  refine ⟨u, hu, fun k => ?_, fun ⟨z, hz, e⟩ => hga z hz (e ▸ hW), hr ▸ hlt⟩
  have h2 := (arch_cut S.arch).sep (Y := Wc J N ε g f) isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans inter_subset_left)
    (arch_arc_eq S.arch ▸ disjoint_left.2 fun _ h ⟨z, hz, e⟩ => hga z hz (e ▸ h)) ⟨u, hW, k⟩ S.pole_Wc
  obtain ⟨z, -, e⟩ := h2
  exact OnePoint.coe_ne_infty _ e

theorem ring (r : Side → ℝ) (hr : ∀ s, r s ∈ Ioo (0 : ℝ) 1 ∧ r s ≤ τ (departSide J.e s) ∧ F (departSide J.e s) (r s) = rl f a b s ∧
    ∀ v ∈ Icc 0 (r s), F (departSide J.e s) v ∈ cap J 11) : Ring (fl J F) r ((J.e.turn ∘ f) ∘ γ) (Real.exp (11 * J.L)) where
  cont s := (N11_4Rfl.turn_cont J.e).comp_continuousOn (S.cont _)
  inj s u hu v hv e := S.inj _ hu hv (N11_4Tfa.turn_inj J.e e)
  zero s := by show J.e.turn (F _ 0) = _; rw [S.start, endPt, N11_4Tfa.turn_turn]
  one s := by show J.e.turn (F _ 1) = _; rw [S.fin, farPt, N11_4Tfa.turn_turn]
  sub s u hu := by
    have := N11_4FrC.turn_cl J.e (S.cl (departSide J.e s) u hu)
    exact this
  rt s := (hr s).1
  fc := (N11_4Rfl.turn_cont J.e).comp_continuousOn (S.gate_cont.mono rails_full)
  fi z hz w hw e := S.gate_inj (rails_full hz) (rails_full hw) (N11_4Tfa.turn_inj J.e e)
  fm z hz := turn_half.2 (dom_half (S.gate_dom hz))
  e₀ := by
    show J.e.turn (f (γ 0)) = J.e.turn (F _ (r .left))
    rw [(hr .left).2.2.1, show (0 : ℂ) = ⟨0, 0⟩ from rfl, S.arch.left 0 (by norm_num)]; rfl
  e₁ := by
    show J.e.turn (f (γ Complex.I)) = J.e.turn (F _ (r .right))
    rw [(hr .right).2.2.1, show Complex.I = ⟨0, 1⟩ from rfl, S.arch.right 0 (by norm_num)]; rfl
  rad s u hu := ((hr s).2.2.2 u hu).2
  radF z hz := (S.gate_cap (rails_full hz)).2
  off z hz s u hu e := S.gate_off hz _ hu (N11_4Tfa.turn_inj J.e e)
  only s u hu v hv e := by
    have e := N11_4Tfa.turn_inj J.e e
    have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans (hr s.opp).1.2.le⟩
    have hcap := (hr s.opp).2.2.2 v hv
    have htr := S.first_trace s.opp (hr s.opp).2.1 hv
    have h := S.back _ u hu (e ▸ cap_lev S.L (by norm_num) hcap)
    rw [e] at h
    rcases h with h | ⟨⟨c, -, h0, -, h1⟩, -⟩
    · exact S.inj _ hv1 ⟨le_rfl, zero_le_one⟩ ((S.only h htr).trans (S.start _).symm)
    · exact absurd htr (h0 ▸ (h1 0 ⟨le_rfl, zero_le_one⟩).2.2.1 (departSide J.e s.opp))

/-- **The picture.** -/
theorem pic : ∃ r, Pic (fl J F) r (J.e.turn '' N) (J.e.turn '' dom J ∅ g) (J.e.turn '' dom J N g) (J.e.turn ∘ f) γ a b (Real.exp (11 * J.L)) (Real.exp (6 * J.L)) := by
  choose r h1 h2 h3 h4 using S.rl_time
  have tr : ∀ s, ∀ u ∈ Icc 0 (r s), F (departSide J.e s) u ∈ (on J g s).trace := fun s u hu => S.first_trace s (h2 s) hu
  have fin : ∀ y : ℝ, (J.e.turn ∘ f) (realPt y) ≠ pole → ‖value ((J.e.turn ∘ f) (realPt y))‖ < Real.exp (6 * J.L) → f (realPt y) ∈ lev J 6 :=
    fun y h k => (mem_lev J).2 ⟨fun e => h ((turn_pole_iff J).2 e), k⟩
  refine ⟨r, ⟨S.ring r fun s => ⟨h1 s, h2 s, h3 s, h4 s⟩, ?_, S.arch, ?_, ?_, image_mono dom_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, S.base, ?_, ?_, ?_, ?_⟩⟩
  · exact N77_3Fin.Sup.ext_post S.cht.normal.1 (N11_4F.turnHomeo J.e) (N11_4FrC.turn_holo J.e)
  · exact turn_open J.e (cut_closed g isClosed_empty).isOpen_compl.connectedComponentIn
  · exact isPreconnected_connectedComponentIn.image _ (N11_4Rfl.turn_cont J.e).continuousOn
  · rintro _ ⟨z, hz, rfl⟩; exact turn_half.2 (dom_half hz)
  · intro s u hu h
    exact dom_trace (mem_turn.1 h) (departSide J.e s) (tr s u hu)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h
    exact dom_cut (mem_turn.1 h) (Or.inl (Or.inr hz))
  · rintro z ⟨h, k⟩
    have h : z ∈ J.e.turn '' closure (dom J N g) := by
      have := (N11_4F.turnHomeo J.e).image_closure (dom J N g)
      exact this ▸ h
    obtain ⟨z, hz, rfl⟩ := h
    have k := dom_cut (mem_turn.1 k)
    by_cases hN : z ∈ N
    · exact Or.inr ⟨z, hN, rfl⟩
    · refine Or.inl ⟨z, dom_cl S.fat.closed hz fun h => k ?_, rfl⟩
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact absurd h hN
      · exact Or.inr h
  · intro z hz h
    obtain ⟨t, k⟩ := S.rail_front hz
    exact dom_trace (mem_turn.1 h) t (front_tr t k)
  · intro y hy h
    exact S.line_N hy (mem_turn.1 h)
  · show J.e.turn (f pole) = pole
    rw [S.cht.normal.2.2.2, farPt, N11_4Tfa.turn_turn]
  · exact Real.exp_le_exp.2 (by nlinarith [S.L])
  · intro y hy h k
    obtain ⟨k1, k2⟩ := S.small hy (fin y h k)
    refine ⟨fun h => k1 (turn_half.1 h), fun e => k2 ?_⟩
    rw [endPt, ← e]; exact (N11_4Tfa.turn_turn _ _).symm
  · rintro _ ⟨z, hz, rfl⟩ hn s u hu e
    have e : F (departSide J.e s) u = z := N11_4Tfa.turn_inj J.e e
    have h6 : z ∈ lev J 6 := (mem_lev J).2 ⟨fun e => N17_2Comp.pole_not_mem_half (by
      rw [← (turn_pole_iff J).2 e]; exact turn_half.2 (dom_half hz)), hn⟩
    have h := S.back _ u hu (e ▸ lev_mono S.L (by norm_num) h6)
    rw [e] at h
    exact h.elim (dom_trace hz _) fun h => h.2 h6
  · intro s
    show _ ≤ rad J (F _ (r s))
    rw [h3 s]
    exact not_lev (S.front_lev (S.rl_front s)) (S.rl_cap s).1

end Setup

end IGBlueprint.Lib.N11_4Tfe
