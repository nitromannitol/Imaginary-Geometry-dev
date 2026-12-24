import IGBlueprint.Lib.N11_4RgdPts
import IGBlueprint.Lib.N11_4RokRoot

/-! # Node 11.4: `GoodStepS`, the good points of the arrival of the redrawn chord

`goodStepS`: the good points of `N11_4RgdPts` are an analytic set, almost every point is good, and there the law of the arrival is a Borel kernel, since it does not see the
scale of the chart between the shields. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Rdr IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm

theorem exists_ctx {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) {L : ℝ} (hL : 0 < L) {A : Scheme}
    (hA' : N11_4Gek.AdmUsedK p L A) {J₀ J₁ : Junction} (hB : Based p L A J₀ J₁) :
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∃ b, Ctx C p k L D J₀ J₁ D₀ D₁ b := by
  have hA : ∀ e, (A e).valid p e L := hA'.used.1.redraw.1
  have E := hB.ends
  refine ⟨max (40 * L + 1) (100 * J₀.L + |J₀.H| + |J₁.H| + 1), fun C D D₀ D₁ hDm T => ?_⟩
  have hD : 40 * L < D := by linarith [(le_max_left _ _).trans hDm]
  have b0 := ((le_max_right _ _).trans hDm).trans T.low₀
  have b1 := ((le_max_right _ _).trans hDm).trans T.low₁
  obtain ⟨b, mb, hb, Fb⟩ := coreStep Rec (recs C p k L D) (gf k p) (redraw_fam hk hp hL hA hD)
  have H : Core k p C L D b := ⟨mb, hb, Fb⟩
  refine ⟨b, hk, hp, h1, hL, hA, hD, E, H, fun z hz => ?_⟩
  have hw := (recs_back hL hA hD hz.1.1).1
  have hS : usable (shields (wk z.1)) := hw.1.1.1
  have fl₀ := flanks_tied E.ok₀ hB.lab₀ hB.prof hB.bot hB.len T.edge₀ T.deep₀ hw.1.1 (hw.1.2 .bottom)
  have fl₁ := flanks_tied E.ok₁ hB.lab₁ (E.profile.symm.trans hB.prof) hB.top (E.scale.symm.trans hB.len) T.edge₁ T.deep₁
    hw.1.1 (hw.1.2 .top)
  have h := mid_ok E hB.bot hB.top hS (redraw_good hk hp hS).1 b0 b1 fl₀ fl₁ (box_step hk h1 hA hB T hw) (state hk hp hL hA hD H hz).1
    (state_stub hk hp hL hA hD H hz)
  exact scl_ok (sg_pos _) h

/-- **Part 4 of the arrival of the redrawn chord.** -/
theorem goodStepS {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : N11_4Rok.GoodStepS k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL A hA J₀ J₁ hB
  obtain ⟨Dm, h⟩ := exists_ctx hk hp h1 hL hA hB
  refine ⟨Dm, fun C D D₀ D₁ hDm T => ?_⟩
  obtain ⟨b, X⟩ := h C D D₀ D₁ hDm T
  obtain ⟨c, κ, fκ, aG, hc, hκ⟩ := X.kernel
  refine ⟨κ, gset C p k L D J₀ J₁ D₀ D₁ b, fκ, aG, fun w hw => ?_, fun w u m hG hw => ?_⟩
  · refine (X.full hw).mono fun u hu => hu.mono fun m hm => ⟨hm.1, ?_⟩
    rw [hκ _ hm.1, ← hm.2.2]
    exact congrArg (fun y => (box₁ J₁).outer.complete (slit _ y) k) ((hc _ hm.1.1 _).1 hm.2.1).symm
  · obtain ⟨d, y, h2, h3, h4⟩ := X.placed hG hw
    refine ⟨d, y, h2, ?_⟩
    rw [hκ _ hG, ← h4]
    exact congrArg (fun y => (box₁ J₁).outer.complete (slit _ y) k) ((hc _ hG.1 _).1 h3).symm

end IGBlueprint.Lib.N11_4Rgd
