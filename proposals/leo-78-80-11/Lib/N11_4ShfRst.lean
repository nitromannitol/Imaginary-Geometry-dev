import IGBlueprint.Lib.N11_4ShfPas
import IGBlueprint.Lib.N11_4ShkStg
import IGBlueprint.Lib.N11_4SchCde
import IGBlueprint.Lib.N11_4SglDed

/-! # Node 11.4, `WholeStep`: almost every stroke is whole

`Gd`: what almost every chord satisfies (`ae_gd`). `ae_rest`: **for almost every chord of a state each stroke with which it begins ends at the gate of the other box
or is a whole stroke of the pass.** -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdg (dead Under Cht sd runs_st)
open IGBlueprint.Lib.N11_4Sdm (Pt Env Ready Stroke wal core wnd)
open IGBlueprint.Lib.N11_4Sdj (ThinAt)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open IGBlueprint.Lib.N11_4Sqc (Nice)
open IGBlueprint.Lib.N11_4Sch (Fam LiveAt Rests)
open IGBlueprint.Lib.StrongMarkov (segWord segChart)

local notation "I" => unitInterval

/-- What almost every chord of a word of the pass satisfies. -/
structure Gd (t : Side) (w : Word) (C : Curve) : Prop where
  stage : ∃ a, N11_1FinDefs.Fine w a ∧ a.path = C
  simple : C.Simple
  off : Disjoint C.trace t.opp.physicalRay
  first : C.trace ∩ dead t w ⊆ {C.finish}
  pol : ∀ s : Side, ∀ x ∈ w.marks, 0 < s.sign * x → -2 < w.cum s (s.sign * x) → realPt x ∉ C.trace

/-- What holds for almost every stage holds for the stage of almost every path. -/
theorem ae_stage {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) {q : Stage → Prop} (h : ∀ᵐ a ∂stageLaw k w, q a) :
    ∀ᵐ c ∂chordal k w, ∃ a, q a ∧ N11_1FinDefs.Fine w a ∧ a.path = c := by
  obtain ⟨Ω, _, hs, Q, hQ, _, _, _, _, β, _, _, hcp⟩ := N11_1FinKer.exists_canon hk.1 hw.1
  obtain ⟨F, X, hG⟩ : ∃ F X, N4_1Parts.Good k w Q F X β := ⟨_, _, N11_1FinKer.good_of_coupling hk.1 hw.1 hcp⟩
  rw [← N11_1Rep.rd_stage hk hw hG] at h
  rw [← N11_1Rep.pth_law hk hw hG]
  filter_upwards [N11_1Rep.rd_fib (N11_1Rep.pth_meas hG).aemeasurable ((ae_of_ae_map hG.meas.aemeasurable h).and (hG.reg.and (N11_1Rep.rd_fine hk hw hG)))] with c hc
  obtain ⟨ω, ⟨h1, h2, h3⟩, rfl⟩ := hc
  exact ⟨_, h1, h3, (N11_1Rep.pth_eq h2.2).symm⟩

theorem ae_gd {k : ℝ} (hk : ordinary k) {t : Side} {w : Word} (hw : w.ready) (hc : Cls k t w) : ∀ᵐ C ∂chordal k w, Gd t w C := by
  filter_upwards [ae_stage hk hw ((ae_smp_fit hk hw hc).and ((N11_4Sgl.ae_dead hk hw hc).and (ae_polar hk hw.1)))] with C h
  obtain ⟨a, ⟨⟨-, h4⟩, h5, h6⟩, h7, rfl⟩ := h
  exact ⟨⟨a, h7, rfl⟩, h4.simple, h4.off, h5, h6⟩

/-- A chord which does not end at the pole is nice. -/
theorem Gd.nice {t : Side} {w : Word} {C : Curve} (h : Gd t w C) (hp : C.finish ≠ pole) : Nice C := by
  obtain ⟨a, ha, rfl⟩ := h.stage
  have hg := ha.traced.generated
  have hl : a.life ≠ ⊤ := fun e => hp (StrongMarkov.path_finish' hg e)
  have hpos : 0 < a.life.toNNReal := ENNReal.toNNReal_pos ha.reg.pos.ne' hl
  have e := path_seg hg hl
  rw [e]
  exact N11_4Sqc.nice_of_fine ha hpos (ENNReal.coe_toNNReal hl).le (e ▸ h.simple)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {z : Pt} {N₀ : ℕ} {B₀ : ℝ}

/-- **A stroke at the flank takes the whole chord.** -/
theorem stroke_all (T : N11_4Sch.Site Φ Dm) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {t : Side} (hc : Cls Φ.k t z.d.w) {C : Curve} (hC : Gd t z.d.w C)
    {r : ℝ} (hr : r ∈ I) (S : Stroke Φ z ((C.map z.d.f).part 0 r)) (hV : ((C.map z.d.f).part 0 r).finish ∉ Φ.V Φ.b) :
    (C.map z.d.f).part 0 r = C.map z.d.f ∧ End t z.d.w C := by
  have hsub : C.trace ⊆ closure half := by
    obtain ⟨a, ha, rfl⟩ := hC.stage; exact N4_1.trace_path_subset ha.traced.generated
  obtain ⟨ψ, k1, k2, k3, k4, k5, k6⟩ := N77_3Fin.Sup.map_clock (c := C) (F := z.d.f) (h.good.2.1.2.mono hsub)
  obtain ⟨s, hs, e⟩ := k4 r hr
  have ef : z.d.f (C.run s) = ((C.map z.d.f).part 0 r).finish := by
    show _ = ((C.map z.d.f).part 0 r).run 1
    rw [N11_4Shk.run_part hr i1, mul_one, ← e, k5 s hs]
  obtain ⟨s', hd⟩ := stop_dead T h hi S hV (hsub ⟨s, hs, rfl⟩) ef fun s' x hx h1 h2 h3 => hC.pol s' x hx h1 h2 (h3 ▸ ⟨s, hs, rfl⟩)
  have hs' : s' = t := by
    by_contra hne
    have h1 : s' = t.opp := by cases s' <;> cases t <;> first | rfl | exact absurd rfl hne
    obtain ⟨x, hx, h2, -⟩ := hd
    have h3 := hc.2 x hx.le
    rw [← h1] at h3
    linarith [N7_2Fin.avoid_gt T.hk.1]
  subst hs'
  have h1 : C.run s = C.finish := hC.first ⟨⟨s, hs, rfl⟩, hd⟩
  have h2 : s = 1 := hC.simple hs i1 h1
  subst h2
  have hd' : C.finish ∈ dead s' z.d.w := h1 ▸ hd
  refine ⟨by rw [← e, k3, N1_1.part_zero_one], hC.nice ?_, hC.off, hd', hC.first⟩
  obtain ⟨x, -, -, h3⟩ := hd'
  rw [h3]; exact OnePoint.coe_ne_infty _

/-- The goal is not on a stroke. -/
theorem goal_off (h : Ready Φ N₀ B₀ z) {σ : Curve} (S : Stroke Φ z σ) (hV : σ.finish ∉ Φ.V Φ.b) : z.d.goal ∉ σ.trace := by
  obtain ⟨-, -, -, k⟩ := S.stop.resolve_left fun k => hV k.2.1
  rw [h.goal]
  exact fun hh => disjoint_left.1 k hh (N11_4Rfl.end_near _ _)

section
variable {n : ℕ} {B : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph} {q : Env × Curve}

/-- The word of a state is one of the pass. -/
theorem live_cls (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hq : q.1.1 ∈ goodV Φ G) (L : LiveAt Φ w φ q z) (h : Ready Φ N₀ B₀ z) : Cls Φ.k (sd Φ) z.d.w := by
  have hw := (X.bed _ hq).1.bed.valid
  have key : ∀ c, N11_4Sdg.Runs Φ.k (sd Φ) (w q.1.1) c → Cls Φ.k (sd Φ) (tidy c.w) := fun c hc => by
    obtain ⟨h', hS⟩ := runs_st T.hk hw hc
    exact ⟨tidy_ordered hS.ord, fun r hr => by rw [tidy_cum hS.ord]; exact hS.hgt.cum_opp T.hk hS.ord hr⟩
  rcases L.mode with ⟨-, -, -, c, y, b, U⟩ | ⟨-, -, -, c, hc, -, -, ed⟩
  · have ew : z.d.w = segWord (tidy c.w) b := congrArg ChordData.w U.stroke.dom
    have hB : Beg (tidy c.w) b := by
      obtain ⟨a, T', h1, -, h2, -, h3⟩ := U.back.stage
      exact ⟨(key c U.runs).1, U.back.simple, a, T', h1, h2, h3⟩
    rw [ew]
    exact cls_after T.hk hB (key c U.runs) (ew ▸ h.good.1.1)
  · rw [ed]; exact key c hc

theorem live_idle (L : LiveAt Φ w φ q z) : z.μ ≠ .idle := by
  rcases L.mode with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> simp

/-- **Almost every stroke is whole.** -/
theorem ae_rest (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hq : q.1.1 ∈ goodV Φ G) (L : LiveAt Φ w φ q z) (h : Ready Φ N₀ B₀ z) :
    ∀ᵐ c ∂z.d.law Φ.k, ∀ r ∈ I, Stroke Φ z (c.part 0 r) → (c.part 0 r).finish ∈ Φ.V Φ.b ∨
      Rests Φ (w q.1.1) (φ q.1.1) (way q.1.2 (q.2.join (c.part 0 r))) := by
  have hi := live_idle L
  have hc := live_cls T X hq L h
  have hw := (X.bed _ hq).1.bed.valid
  have hφ := (X.bed _ hq).1.bed.cht
  have hP : IsProbabilityMeasure (chordal Φ.k z.d.w) := StageLaw.isProbabilityMeasure_chordal T.hk.1 h.good.1.1
  have hg := ae_gd T.hk h.good.1 hc
  have hm : AEMeasurable (fun c : Curve => c.map z.d.f) (chordal Φ.k z.d.w) := by
    refine ⟨fun c => N8_1Fin.imgB (N8_1Fin.bk z.d.f, c), N8_1Fin.measurable_imgB.comp measurable_prodMk_left, ?_⟩
    filter_upwards [N11_3Fin.ae_trace_half T.hk h.good.1] with c h1
    exact ((ite_eq_left h1).trans (N17_2Chart.map_congr h1 (N8_1Fin.fill_bk h.good.2.1.2))).symm
  have h1 := N11_1Rep.rd_fib hm hg
  filter_upwards [show ∀ᵐ c ∂z.d.law Φ.k, _ from h1] with c hc' r hr S
  obtain ⟨C, hC, rfl⟩ := hc'
  by_cases hV : ((C.map z.d.f).part 0 r).finish ∈ Φ.V Φ.b
  · exact Or.inl hV
  right
  obtain ⟨e1, e2⟩ := stroke_all T h hi hc hC hr S hV
  have hgo := goal_off h S hV
  obtain ⟨-, -, eu, em⟩ := L.env
  rcases L.mode with ⟨-, -, -, c, y, b, U⟩ | ⟨-, -, -, c, hc, hr', ep, ed⟩
  · rw [← eu, ← em] at U ⊢
    exact rest_fresh T.hk hw hφ h hi U e2 S e1.symm hgo
  · rw [← eu, ← em] at ep ⊢
    exact rest_launch T.hk hw hφ h hi hc hr' ep ed e2 S e1.symm

end

end IGBlueprint.Lib.N11_4Shf
