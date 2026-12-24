import IGBlueprint.Lib.N11_4Rdm2Okp
import IGBlueprint.Lib.N11_4RtwTxt

/-! # Node 11.4: the states of the middle, with the path between the shields (P3)

`okPartB_used`: `OkPartB` for the labels of the redraw. The states are those of `N11_4Rdm2Okp`; each is a departure of the redrawn chord (`state`), so its path lies
between the shields (`PathIn.of_departed`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdz
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.Lib.N11_4Rgd IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Rtw

/-- **P3**, with the path between the shields. -/
theorem okPartB_used {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : OkPartB k p N11_4Gek.AdmUsedK := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL A hA' J₀ J₁ hB
  have hA := hA'.used.1.redraw.1
  have E := hB.ends
  refine ⟨max (40 * L + 1) (100 * J₀.L + |J₀.H| + |J₁.H| + 1), fun C D D₀ D₁ hDm T => ?_⟩
  have hD : 40 * L < D := by linarith [(le_max_left _ _).trans hDm]
  have b0 := ((le_max_right _ _).trans hDm).trans T.low₀
  have b1 := ((le_max_right _ _).trans hDm).trans T.low₁
  obtain ⟨b, mb, hb, Fb⟩ := coreStep Rec (recs C p k L D) (gf k p) (redraw_fam hk hp hL hA hD)
  have H : Core k p C L D b := ⟨mb, hb, Fb⟩
  have F := fam_xx (J₀ := J₀) (D₀ := D₀) hk hp hL hA hD E.ok₀ H
  have back : ∀ z ∈ vv p k J₀ D₀ b C L D, wk z.1 ∈ liveS C p k L D ∧ recEnds C p L D (wk z.1) = z.1 := fun z hz => recs_back hL hA hD hz.1.1
  have ok : ∀ z ∈ vv p k J₀ D₀ b C L D, OkAtA k p J₀ J₁ D₀ D₁ (wk z.1) (xx p k J₀ D₀ b z) z.2 := fun z hz => by
    have hw := (back z hz).1
    have hS : usable (shields (wk z.1)) := hw.1.1.1
    have fl₀ := flanks_tied E.ok₀ hB.lab₀ hB.prof hB.bot hB.len T.edge₀ T.deep₀ hw.1.1 (hw.1.2 .bottom)
    have fl₁ := flanks_tied E.ok₁ hB.lab₁ (E.profile.symm.trans hB.prof) hB.top (E.scale.symm.trans hB.len) T.edge₁ T.deep₁
      hw.1.1 (hw.1.2 .top)
    have h := mid_ok E hB.bot hB.top hS (redraw_good hk hp hS).1 b0 b1 fl₀ fl₁ (box_step hk h1 hA hB T hw) (state hk hp hL hA hD H hz).1
      (state_stub hk hp hL hA hD H hz)
    exact scl_ok (sg_pos _) h
  have ms : Measurable fun z : Rec × Curve => shields (wk z.1) := meas_shw.comp measurable_fst
  have mP : Measurable fun z : Rec × Curve => pth J₀ D₀ z.2 := meas_pth.comp measurable_snd
  have hF : (box₀ J₀).box.valid := (N11_4Rdj.box_ok E.ok₀).1
  have mf : Measurable fun z : Rec × Curve => flanks (wk z.1) := by
    refine measurable_pi_iff.2 fun t => ?_
    cases t
    · exact measurable_fst.comp ms
    · exact measurable_snd.comp ms
  have mx : Measurable fun z : Rec × Curve => (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (pth J₀ D₀ z.2)) :=
    (N11_3Fin.meas_crossing hF).comp (measurable_zoom_comp J₀.e measurable_const mP)
  let x : Rec × Curve → MidChord := fun z => mcd J₀ D₀ D₁ (wk z.1) z.2 (xx p k J₀ D₀ b z)
  have mc : Measurable fun z => (x z).record J₀ .redraw :=
    (measurable_const (a := (D₀, D₁))).prodMk (mf.prodMk mx)
  have arcs : Ana {y : (Rec × Curve) × Curve | y.1 ∈ vv p k J₀ D₀ b C L D ∧ (x y.1).Arc J₀ J₁ .redraw y.2} :=
    arc_ana runStep E (x := x) F mc mP (fun z hz => (ok z hz).region) fun z hz => (ok z hz).tip
  have law := lawStep k hk _ _ _ F
  have full : ∀ w ∈ liveS C p k L D, wk (recEnds C p L D w) = w ∧ ∀ᵐ u ∂frLaw k p J₀ D₀ w,
      (recEnds C p L D w, u) ∈ vv p k J₀ D₀ b C L D ∧
      (xx p k J₀ D₀ b (recEnds C p L D w, u)).launch = (mch k p J₀ D₀ D₁ w u).d.launch ∧
      (xx p k J₀ D₀ b (recEnds C p L D w, u)).region = (mch k p J₀ D₀ D₁ w u).d.region ∧
      (xx p k J₀ D₀ b (recEnds C p L D w, u)).law k = (mch k p J₀ D₀ D₁ w u).d.law k := fun w hw => by
    obtain ⟨e, h⟩ := full_vv (J₀ := J₀) (D₀ := D₀) hk hp h1 hL hA hD E.ok₀ H hw
    refine ⟨e, ?_⟩
    filter_upwards [h] with u hu
    have hs := sg_pos (shields (wk (recEnds C p L D w)))
    have e1 : (mch k p J₀ D₀ D₁ w u).d = dd p k J₀ D₀ b (recEnds C p L D w, u) := hu.2.symm
    rw [e1]
    exact ⟨hu.1, rsc_launch, rsc_region hs, rsc_law hs hk.1 (state hk hp hL hA hD H hu.1).1.2.1⟩
  exact ⟨vv p k J₀ D₀ b C L D, wk, xx p k J₀ D₀ b,
    { ana := F.ana, back := fun z hz => ⟨(back z hz).1.1, (back z hz).2⟩, ok := ok, full := full, word := F.word, chart := F.chart, arc := arcs, law := law },
    fun z hz => PathIn.of_departed k p (state hk hp hL hA hD H hz).1⟩

end IGBlueprint.Lib.N11_4Rdz
