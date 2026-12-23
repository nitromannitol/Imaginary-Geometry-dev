import IGBlueprint.Lib.S2_WallChange
import IGBlueprint.Lib.N11_4JnsDefs

/-!
# Node 11.4, the join with the middle comparison at one shape: the comparison of the two middles

`compare_of_parts` of `S2_WallChange` with `MiddleAtU .free` for `MiddleStmt`; the proof is the same. Copy made by a script.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Jns

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw
open IGBlueprint.Lib.StrongMarkov

/-- The comparison of the two middles, from the middle comparison between the walls at `y`, `WallChange` and the crossings. -/
theorem compare_of_parts (h1 : N11_1W) (hmid : MiddleAtU .free) {k : ℝ} (hk : ordinary k) {p : Profile}
    {J₀ J₁ : Junction} (ends : MidChord.Ends J₀ J₁) (hu₀ : EdgesUsed J₀) (hu₁ : EdgesUsed J₁) {w : Walks} {c : Side → Curve} (hc : ∀ t, halfChord (c t) ∧ (c t).Simple) {D₀ D₁ : ℝ}
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀)
    (py : PastOK k p J₀ J₁ w c D₀ D₁ r₀ r₁ ρ N₀ B₀) (lift : CrossingLift k p J₀ w D₀)
    (wc : WallChange k p J₀ J₁ w c D₀ D₁) :
    ∀ G : Set Curve, (∀ᵐ u ∂fr k J₀ (base k p) D₀, u ∈ G) → ∀ Z : Set Curve, MeasurableSet Z →
      ∀ᵐ u' ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u' ∈ (box₀ J₀).K →
        ∃ u ∈ G, (box₀ J₀).box.crossing u = (box₀ J₀).box.crossing u' ∧
          ((sd k J₀ (base k p) D₀ u).law k (protArcs k p J₀ J₁ c D₀ D₁ Z u) = 0 →
            (sd k J₀ (redrawData k p (shields w)) D₀ u').law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u') = 0) := by
  intro G hG Z mZ
  obtain ⟨N3, B3, δ3, hB3, hδ3, Cm, alt₃, place₃, _, hker, hval, _⟩ :=
    hmid J₀ J₁ ends hu₀ hu₁ trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨Rm, rdm, physm, Kpm, _, m1, m2, _, mx⟩ := hker k hk
  have hG' : ∀ᵐ u ∂fr k J₀ (base k p) D₀,
      u ∈ G ∩ {u | (xm k J₀ (base k p) c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀} := by
    filter_upwards [hG, Sx.middle] with u a b
    exact ⟨a, b.1⟩
  filter_upwards [lift _ hG', py, wc] with u' hlift hy hwc hK
  obtain ⟨u, ⟨huG, hux⟩, e⟩ := hlift hK
  have ux : (xm k J₀ (base k p) c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := hux
  obtain ⟨oky, incl⟩ := hy hK
  refine ⟨u, huG, e, fun h0 => hwc hK Z mZ ?_⟩
  set x := xm k J₀ (base k p) c D₀ D₁ u with hx
  set y := pastChord k p J₀ c D₀ D₁ u' with hydef
  set cr := (box₀ J₀).box.crossing u' with hcr
  set z : (ℝ × ℝ) × Key := ((D₀, D₁), c, cr) with hz
  have xrec : x.record J₀ .free = z := by
    show ((D₀, D₁), c, (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u))) = _
    rw [zoom_neg_cancel, e]
  have yrec : y.record J₀ .free = z := by
    show ((D₀, D₁), c, (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u'))) = _
    rw [zoom_neg_cancel]
  set V : Set Curve := {v | (zoomEnd J₀.e (-(h₀ J₀ D₀)) cr).join (physm (z, v)) ∈ Z} with hV
  have mV : MeasurableSet V :=
    mZ.preimage (CurveMeas.measurable_join.comp (measurable_const.prodMk (m2.comp measurable_prodMk_left)))
  have mrd : Measurable fun m => rdm (z, m) := m1.comp measurable_prodMk_left
  obtain ⟨_, xlaw, xarc, xpre, xae, _⟩ := mx x ux hc
  obtain ⟨ytrue, ylaw, yarc, _, _, ystop⟩ := mx y oky hc
  obtain ⟨xtrue, _⟩ := mx x ux hc
  rw [xrec] at xlaw xarc xpre xae xtrue
  rw [yrec] at ylaw yarc ystop ytrue
  have xfalse : (Cm x).law k false V = 0 := by
    rw [xlaw, Measure.map_apply mrd mV, Measure.restrict_apply (mV.preimage mrd), measure_eq_zero_iff_ae_notMem]
    have h0' : ∀ᵐ μ ∂(x.d.law k), μ ∉ protArcs k p J₀ J₁ c D₀ D₁ Z u := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [xae, h0'] with μ harc hnot hμ
    obtain ⟨hμV, hμK⟩ := hμ
    refine hnot ⟨physm (z, rdm (z, μ)), harc hμK, xpre μ hμK, ?_⟩
    show (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join (physm (z, rdm (z, μ))) ∈ Z
    rw [e]
    exact hμV
  have xt : (Cm x).law k true V = 0 := (cmp_ac h1 hk hδ3 hB3 3 N3 (Cm x) (hval x ux hc).1).2 xfalse
  have yt : (Cm y).law k true V = 0 := by
    rw [ytrue, ← xtrue]; exact xt
  have yfalse : (Cm y).law k false V = 0 := (cmp_ac h1 hk hδ3 hB3 3 N3 (Cm y) (hval y oky hc).1).1 yt
  rw [ylaw] at yfalse
  have ynull : (y.d.law k).restrict {m | (z, m) ∈ Kpm} ((fun m => rdm (z, m)) ⁻¹' V) = 0 :=
    le_antisymm (le_trans (Measure.le_map_apply mrd.aemeasurable V) yfalse.le) bot_le
  rw [Measure.restrict_apply (mV.preimage mrd)] at ynull
  refine measure_mono_null (fun μ hμ => ?_) ynull
  obtain ⟨m, hArc, hpre, hmZ⟩ := hμ
  have ya : y.Arc J₀ J₁ .free m := incl m hArc
  obtain ⟨s1, s2⟩ := ystop m μ ya hpre
  obtain ⟨_, a2⟩ := yarc m ya
  refine ⟨?_, s1⟩
  show (zoomEnd J₀.e (-(h₀ J₀ D₀)) cr).join (physm (z, rdm (z, μ))) ∈ Z
  rw [s2, a2]
  exact hmZ

end IGBlueprint.Lib.N11_4Jns
