import IGBlueprint.Lib.N11_4SgcFam

/-! # Node 11.4, the walk side: `CodeStep`, corrected

`N11_4Sdg.CodeStep` puts no condition on the box of `Φ`. The gate `box.v` is then the image of a segment under an ARBITRARY map, so it can be a set which is not
analytic; the paths of `Under` end in it, so the set of `CodeStep` need not be analytic. `CodeStepB` is the same text with the hypothesis that the box is valid;
the gate is then compact (`closed_gate`). `codeStepB`: **it is true**. `N11_4SgcTop` proves `GoodStepW` with it in place of `CodeStep`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N3_2 (BankMap fillChart)
open IGBlueprint.Lib.N8_1Fin (bk bk_congr fill_bk st imgB measurable_imgB)
open IGBlueprint.Lib.N11_4Rgd (Back ChordFam meas_fill meas_bk graph ana_graph gate_of_back Out)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **Part 5, corrected**: `CodeStep` for a strand whose far box is valid. -/
def CodeStepB : Prop := ∀ {A : Scheme} (Φ : Strand A), ordinary Φ.k → Φ.F₁.F.box.valid → ∀ (t : Side) (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (V : Set Y)
  (w : Y → Wall) (φ : Y → SphereMap) (f : Y × Sph → Sph), Ana V → Measurable w → Measurable f →
  (∀ v ∈ V, (w v).valid ∧ Cht (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half)) →
  Ana {q : (Y × Curve) × (Word × N3_2.BankMap) | q.1.1 ∈ V ∧ ∃ c z b d, Under t (w q.1.1) (φ q.1.1) Φ q.1.2 c z b d ∧ q.2.1 = d.w ∧ q.2.2 = N8_1Fin.bk d.f}

/-- The gate of a valid box is closed. -/
theorem closed_gate {B : EndBox} (hB : B.valid) : IsClosed B.v := by
  have h : IsCompact {z : ℂ | z ∈ EndBox.frame ∧ z.re = 0} := by
    have hc : IsClosed {z : ℂ | z ∈ EndBox.frame ∧ z.re = 0} :=
      ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)).inter
        (isClosed_eq Complex.continuous_re continuous_const)
    refine (Metric.isCompact_iff_isClosed_bounded).2 ⟨hc, (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 9)).subset fun z hz => ?_⟩
    rw [mem_closedBall_zero_iff]
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [hz.2, abs_zero, zero_add] at h1
    exact h1.trans (hz.1.2.trans (by norm_num))
  exact (h.image_of_continuousOn (hB.1.mono fun z hz => hz.1)).isClosed

section
variable {A : Scheme} {Φ : Strand A} {t : Side} {u : Wall} {φ : SphereMap} {P : Curve}

/-- The chart after the gate, from the chart in the coordinates of the box. -/
def unz (e : End) (h : ℝ) (F : BankMap) : BankMap := bk fun p => dilation (Real.exp (-(e.sign * -h))) (fillChart F p)

theorem meas_unz (e : End) (h : ℝ) : Measurable (unz e h) :=
  meas_bk (f := fun x : BankMap × Sph => dilation (Real.exp (-(e.sign * -h))) (fillChart x.1 x.2)) fun _ _ =>
    (N11_4ProtectedStroke.cont_zoom e (-h)).measurable.comp (meas_fill.comp (measurable_id.prodMk measurable_const))

/-- The conditions of `Under` on the state `s`, the stroke `z` and the path back `b`; `W`, `F` are word and chart in the coordinates of the box. -/
structure Und (Φ : Strand A) (t : Side) (φ : SphereMap) (P : Curve) (s : Cst) (z b : Curve) : Prop where
  back : Back (zoomData Φ.J₁.e (ht Φ) (chS φ s)) (zoomEnd Φ.J₁.e (ht Φ) z) b
  fin : (zoomEnd Φ.J₁.e (ht Φ) z).finish ∈ Φ.F₁.F.box.v
  first : (zoomEnd Φ.J₁.e (ht Φ) z).trace ∩ Φ.F₁.F.box.v ⊆ {(zoomEnd Φ.J₁.e (ht Φ) z).finish}
  live : Disjoint b.trace (dead t s.2.1)
  off : Disjoint b.trace t.opp.physicalRay
  path : P = (imgB (bk φ, s.1)).join z

/-- **`Under` in terms of the state.** -/
theorem under_iff (hk : ordinary Φ.k) (hu : u.valid) (hφ : Cht φ) (W : Word) (F : BankMap) :
    (∃ c z b d, Under t u φ Φ P c z b d ∧ W = d.w ∧ F = bk d.f) ↔ ∃ s z b, (u, s) ∈ Reach Φ.k t ∧ s.2.1.ready ∧ Und Φ t φ P s z b ∧
      W = StrongMarkov.segWord (tidy s.2.1) b ∧
      F = unz Φ.J₁.e (ht Φ) (bk ((zoomData Φ.J₁.e (ht Φ) (chS φ s)).f ∘ StrongMarkov.segChart b)) := by
  obtain ⟨V, hV, -⟩ := hφ.ext
  -- the path and the chart, for a cursor in the state `St`
  have key : ∀ {h : HField} {c : Cursor}, St Φ.k t u h c → strokePath φ c = imgB (bk φ, (st c).1) ∧
      EqOn (zoomData Φ.J₁.e (ht Φ) (chS φ (st c))).f (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)).f (closure half) := fun {h c} hS =>
    ⟨by rw [imgB_eq (show (st c).1.trace ⊆ closure half from hS.trav.walk.sub)]
        exact N17_2Chart.map_congr hS.trav.walk.sub (fill_bk hV.2).symm,
      fun p hp => congrArg (dilation _) ((chS_eq (φ := φ) hS).2 hp).symm⟩
  have fin : ∀ {h : HField} {c : Cursor} {b z : Curve}, St Φ.k t u h c → Back (zoomData Φ.J₁.e (ht Φ) (chS φ (st c))) z b →
      bk (zoomData Φ.J₁.e (-(ht Φ)) (N11_4Rgd.slit (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) b)).f =
        unz Φ.J₁.e (ht Φ) (bk ((zoomData Φ.J₁.e (ht Φ) (chS φ (st c))).f ∘ StrongMarkov.segChart b)) := fun {h c b z} hS hb => by
    refine bk_congr fun p hp => ?_
    have e : fillChart (bk ((zoomData Φ.J₁.e (ht Φ) (chS φ (st c))).f ∘ StrongMarkov.segChart b)) p = _ := fill_bk hb.good.2.1.2 hp
    rw [e]
    exact congrArg (dilation _) ((key hS).2 (seg_maps hb hp)).symm
  constructor
  · rintro ⟨c, z, b, d, U, rfl, rfl⟩
    obtain ⟨h, hS⟩ := runs_st hk hu U.runs
    have hb := back_congr (g := zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) (g' := zoomData Φ.J₁.e (ht Φ) (chS φ (st c))) rfl (key hS).2 U.back
    refine ⟨st c, z, b, (runs_iff hk hu _).1 ⟨c, U.runs, rfl⟩, U.stroke.ready,
      ⟨hb, U.stroke.gate.finish, U.stroke.gate.first, U.live, U.off, by rw [← (key hS).1]; exact U.stroke.path⟩, ?_, ?_⟩
    · rw [U.stroke.dom]; rfl
    · rw [U.stroke.dom]; exact fin hS hb
  · rintro ⟨s, z, b, hR, hr, U, rfl, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (runs_iff hk hu s).2 hR
    obtain ⟨h, hS⟩ := runs_st hk hu hc
    have hb := back_congr (g := zoomData Φ.J₁.e (ht Φ) (chS φ (st c))) (g' := zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) rfl (key hS).2.symm U.back
    have hg : (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)).good := N11_4ProtectedStroke.good_zoom (tidyData_good hk hS hr hφ) _ _
    exact ⟨c, z, b, _, ⟨hc, hb, U.live, U.off, ⟨hr, gate_of_back hg hb U.fin U.first, by rw [(key hS).1]; exact U.path, rfl⟩⟩, rfl, (fin hS U.back).symm⟩

end

/-- **`CodeStepB` is true.** -/
theorem codeStepB : CodeStepB := by
  intro A Φ hk hB t Y _ _ V w φ f hV mw mf H
  have hZ := closed_gate hB
  have aG := ana_graph ((stateFam (t := t) hk hV mw mf H).zoom Φ.J₁.e (ht Φ))
  have mfb : Measurable fun y : Y => bk fun p => f (y, p) := meas_bk fun p _ => mf.comp (measurable_id.prodMk measurable_const)
  have mz := N11_4ProtectedStroke.meas_zoom Φ.J₁.e (ht Φ)
  let P := ((Y × Curve) × (Word × BankMap)) × (Cst × (Curve × Out))
  have my : Measurable fun x : P => x.1.1.1 := measurable_fst.fst.fst
  have mP : Measurable fun x : P => x.1.1.2 := measurable_fst.fst.snd
  have mW : Measurable fun x : P => x.1.2.1 := measurable_fst.snd.fst
  have mF : Measurable fun x : P => x.1.2.2 := measurable_fst.snd.snd
  have ms : Measurable fun x : P => x.2.1 := measurable_snd.fst
  have mZ : Measurable fun x : P => zoomEnd Φ.J₁.e (ht Φ) x.2.2.1 := mz.comp measurable_snd.snd.fst
  have mb : Measurable fun x : P => x.2.2.2.1 := measurable_snd.snd.snd.fst
  have mW₀ : Measurable fun x : P => x.2.2.2.2.1 := measurable_snd.snd.snd.snd.fst
  have mF₀ : Measurable fun x : P => x.2.2.2.2.2 := measurable_snd.snd.snd.snd.snd
  have a0 := aG.preimage (((my.prodMk ms).prodMk mZ).prodMk measurable_snd.snd.snd)
  have a1 := (mZ (N1_1.measurable_finish hZ.measurableSet)).inter (mZ (meas_only hZ))
  have a2 := ((mb.prodMk ms.snd.fst) (meas_live t)).inter (mb (N7_2Fin.measurableSet_av t.opp))
  have a3 : MeasurableSet {x : P | x.1.1.2 = (imgB (bk fun p => f (x.1.1.1, p), x.2.1.1)).join x.2.2.1} :=
    measurableSet_eq_fun mP (CurveMeas.measurable_join.comp ((measurable_imgB.comp ((mfb.comp my).prodMk ms.fst)).prodMk measurable_snd.snd.fst))
  have a4 : MeasurableSet {x : P | x.1.2.1 = x.2.2.2.2.1} := measurableSet_eq_fun mW mW₀
  have a5 : MeasurableSet {x : P | x.1.2.2 = unz Φ.J₁.e (ht Φ) x.2.2.2.2.2} := measurableSet_eq_fun mF ((meas_unz _ _).comp mF₀)
  convert (a0.inter (a1.inter (a2.inter (a3.inter (a4.inter a5)))).ana).proj using 1
  ext ⟨⟨v, R⟩, W, F⟩
  constructor
  · rintro ⟨hv, hq⟩
    have hv : v ∈ V := hv
    obtain ⟨s, z, b, hR, hr, U, e1, e2⟩ := (under_iff hk (H v hv).1 (H v hv).2.1 W F).1 hq
    have e3 : bk (φ v) = bk fun p => f (v, p) := bk_congr (H v hv).2.2
    exact ⟨(s, z, b, _, _), ⟨⟨hv, hR, hr⟩, U.back, rfl, rfl⟩, ⟨U.fin, U.first⟩, ⟨U.live, U.off⟩, by
      show R = (imgB (bk fun p => f (v, p), s.1)).join z
      rw [← e3]; exact U.path, e1, e2⟩
  · rintro ⟨⟨s, z, b, W₀, F₀⟩, ⟨⟨hv, hR, hr⟩, hb, e1, e2⟩, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩
    have hv : v ∈ V := hv
    have e3 : bk (φ v) = bk fun p => f (v, p) := bk_congr (H v hv).2.2
    have h5 : R = (imgB (bk fun p => f (v, p), s.1)).join z := h5
    exact ⟨hv, (under_iff hk (H v hv).1 (H v hv).2.1 W F).2 ⟨s, z, b, hR, hr, ⟨hb, h1, h2, h3, h4, by rw [e3]; exact h5⟩,
      h6.trans e1, h7.trans (congrArg _ e2)⟩⟩

end IGBlueprint.Lib.N11_4Sgc
