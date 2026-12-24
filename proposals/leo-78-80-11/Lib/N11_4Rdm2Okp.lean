import IGBlueprint.Lib.N11_4Rdm2Bak
import IGBlueprint.Lib.N11_4Rdm2Fms
import IGBlueprint.Lib.N11_4Rdm2Arc
import IGBlueprint.Lib.N11_4RdlStep
import IGBlueprint.Lib.N11_4RokStep
import IGBlueprint.Lib.S2_N11_4Protected
import IGBlueprint.Lib.N11_4RgdFam
import IGBlueprint.Lib.N11_4RgdLaw
import IGBlueprint.Lib.N11_4TspStb

/-! # Node 11.4: the states of the middle of the redrawn chord (P3)

`okPartA_of`: `OkPartA` from the three steps on Borel families of chords. The states are the pairs of a record of a walk in `liveS` and a path `u` with a path back
in the Borel chart between the shields (`CoreStep`). The chord `X` after the path is the redrawn chord, slit along the path back, in the scale of that chart. So it is admissible
(`mid_ok` and `scl_ok`), its word and chart are Borel, and for almost every path it is `sd` up to the scale. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.Lib.N11_4Rgd
open IGBlueprint.Lib.N13_1Fin (Stub)

variable {A : Scheme} {p : Profile} {k L D D₀ D₁ : ℝ} {J₀ J₁ : Junction}

/-- The path `u` in the coordinates of the chord. -/
def pth (J₀ : Junction) (D₀ : ℝ) (u : Curve) : Curve := zoomEnd J₀.e (-(h₀ J₀ D₀)) u

theorem meas_pth : Measurable (pth J₀ D₀) := measurable_zoom_comp J₀.e measurable_const measurable_id

section
variable (k p) (J₀ : Junction) (D₀ : ℝ) (b : Rec × Curve → Curve)

/-- The path back of the path of a state. -/
def bb (z : Rec × Curve) : Curve := b (z.1, pth J₀ D₀ z.2)

/-- The redrawn chord, slit along the path back. -/
def dd (z : Rec × Curve) : ChordData :=
  slit (redrawData k p (shields (wk z.1))) ((bb J₀ D₀ b z).map (dilation (sg (shields (wk z.1)))))

/-- The same in the scale of the Borel chart. -/
def xx (z : Rec × Curve) : ChordData := rsc (sg (shields (wk z.1))) (dd p k J₀ D₀ b z)

/-- The states. -/
def vv (C : Copy A) (L D : ℝ) : Set (Rec × Curve) :=
  {z | (z.1, pth J₀ D₀ z.2) ∈ backs (recs C p k L D) (gf k p)} ∩ {z | (box₀ J₀).front z.2 ∧ Stub (bb J₀ D₀ b z)}

end

variable {b : Rec × Curve → Curve} {C : Copy A}

/-- What the core lemma gives for the redrawn chords. -/
structure Core (k : ℝ) (p : Profile) (C : Copy A) (L D : ℝ) (b : Rec × Curve → Curve) : Prop where
  meas : Measurable b
  back : ∀ x ∈ backs (recs C p k L D) (gf k p), ∀ y, Back (gf k p x.1) x.2 y ↔ y = b x
  fam : ChordFam (backs (recs C p k L D) (gf k p)) fun x => slit (gf k p x.1) (b x)

theorem adj_inv (S : Shields) (a : ℝ) : N61_1.wdil a (redrawData k p S).w = (redrawData k p S).w := wdil_adj _ _ _

/-- The chord of a state is a departure of the redrawn chord, and in its scale it is the chord of the core lemma. -/
theorem state (hk : ordinary k) (hp : p.valid) (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) (H : Core k p C L D b)
    {z : Rec × Curve} (hz : z ∈ vv p k J₀ D₀ b C L D) :
    Departed J₀ (redrawData k p (shields (wk z.1))) D₀ z.2 (dd p k J₀ D₀ b z) ∧
      (xx p k J₀ D₀ b z).w = (slit (gf k p z.1) (bb J₀ D₀ b z)).w ∧
      EqOn (xx p k J₀ D₀ b z).f (slit (gf k p z.1) (bb J₀ D₀ b z)).f (closure half) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hS : usable (shields (wk z.1)) := (recs_back hL hA hD h1.1).1.1.1.1
  obtain ⟨g1, -, -, g4⟩ := redraw_good hk hp hS
  obtain ⟨y, hy⟩ := h1.2
  have hy' := (H.back _ h1 y).1 hy
  subst hy'
  exact dep_of_back (sg_pos _) g1 g4 (adj_inv _) h2 h3 hy

/-- **The path of a state is a stub**, so the chord after it has a simple path (`mid_ok`). -/
theorem state_stub (hk : ordinary k) (hp : p.valid) (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) (H : Core k p C L D b)
    {z : Rec × Curve} (hz : z ∈ vv p k J₀ D₀ b C L D) : Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) z.2) := by
  obtain ⟨h1, -, h3⟩ := hz
  have hS : usable (shields (wk z.1)) := (recs_back hL hA hD h1.1).1.1.1.1
  obtain ⟨g1, -, g3, -⟩ := redraw_good hk hp hS
  obtain ⟨y, hy⟩ := h1.2
  have hy' := (H.back _ h1 y).1 hy
  subst hy'
  exact N11_4Tsp.stub_of_back (sg_pos _) g1 (N13_1Fin.btw_of_usable hS).emb.inj g3 h3 hy

theorem ana_vv (hE : J₀.OK) (H : Core k p C L D b) : Ana (vv p k J₀ D₀ b C L D) := by
  have m1 : Measurable fun z : Rec × Curve => (z.1, pth J₀ D₀ z.2) := measurable_fst.prodMk (meas_pth.comp measurable_snd)
  have hV : N11_4R.boxValid (box₀ J₀) J₀.N J₀.H := (hE.models.midBox J₀.i).valid
  have mf : MeasurableSet {c | (box₀ J₀).front c} := (N11_4Protected.front_arcsR hV).meas
  exact (H.fam.ana.preimage m1).inter ((measurable_snd mf).inter ((H.meas.comp m1) meas_stub)).ana

/-- **The chords of the states are a Borel family.** -/
theorem fam_xx (hk : ordinary k) (hp : p.valid) (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) (hE : J₀.OK) (H : Core k p C L D b) :
    ChordFam (vv p k J₀ D₀ b C L D) (xx p k J₀ D₀ b) := by
  have m1 : Measurable fun z : Rec × Curve => (z.1, pth J₀ D₀ z.2) := measurable_fst.prodMk (meas_pth.comp measurable_snd)
  obtain ⟨v, mv, hv⟩ := H.fam.word
  obtain ⟨f, mf, hf⟩ := H.fam.chart
  refine ⟨ana_vv hE H, fun z hz => rsc_good (sg_pos _) (state hk hp hL hA hD H hz).1.2.1, ⟨_, mv.comp m1, fun z hz => ?_⟩,
    ⟨fun x => f ((x.1.1, pth J₀ D₀ x.1.2), x.2), mf.comp ((m1.comp measurable_fst).prodMk measurable_snd), fun z hz => ?_⟩⟩
  · exact (state hk hp hL hA hD H hz).2.1.trans (hv _ hz.1)
  · exact (state hk hp hL hA hD H hz).2.2.trans (hf _ hz.1)

/-- Almost every path of a walk in `liveS` gives a state, with the redrawn chord in another scale. -/
theorem full_vv (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) (hE : J₀.OK)
    (H : Core k p C L D b) {w : Walks} (hw : w ∈ liveS C p k L D) :
    wk (recEnds C p L D w) = w ∧ ∀ᵐ u ∂frLaw k p J₀ D₀ w, (recEnds C p L D w, u) ∈ vv p k J₀ D₀ b C L D ∧
      dd p k J₀ D₀ b (recEnds C p L D w, u) = sd k J₀ (redrawData k p (shields w)) D₀ u := by
  have e : wk (recEnds C p L D w) = w := restore_walks hL hA C hD w hw.1
  have hS : usable (shields w) := hw.1.1.1
  obtain ⟨g1, -, g3, g4⟩ := redraw_good hk hp hS
  refine ⟨e, ?_⟩
  filter_upwards [redraw_departed hk hp h1 hS hE D₀, N11_4Rok.stub_ae hk hp h1 hS hE D₀] with u hu hst
  have hs := sg_pos (shields w)
  obtain ⟨y, ey, sy, hy⟩ := back_of_dep hs g1 (N13_1Fin.btw_of_usable hS).emb.inj g3 hst hu
  have hy' : Back (gf k p (recEnds C p L D w)) (pth J₀ D₀ u) (y.map (dilation (sg (shields w))⁻¹)) := by
    unfold gf
    rw [e]
    exact hy
  have hm : (recEnds C p L D w, pth J₀ D₀ u) ∈ backs (recs C p k L D) (gf k p) := ⟨⟨w, hw, rfl⟩, _, hy'⟩
  have eb : y.map (dilation (sg (shields w))⁻¹) = bb J₀ D₀ b (recEnds C p L D w, u) := (H.back _ hm _).1 hy'
  refine ⟨⟨hm, hu.1, ?_⟩, ?_⟩
  · rw [← eb]
    exact stub_dil (inv_pos.2 hs) sy
  · unfold dd
    rw [← eb, e, dil_dil_inv hs]
    exact ey.symm

/-- **P3 from the steps on Borel families.** -/
theorem okPartA_of {Adm : Profile → ℝ → Scheme → Prop} (hC : CoreStep) (hL' : LawStep) (hR : RunStep) (hk : ordinary k) (hp : p.valid)
    (h1 : p.one = none) (hAdm : ∀ {L A}, Adm p L A → ∀ e, (A e).valid p e L) : OkPartA k p Adm := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL A hA' J₀ J₁ hB
  have hA := hAdm hA'
  have E := hB.ends
  refine ⟨max (40 * L + 1) (100 * J₀.L + |J₀.H| + |J₁.H| + 1), fun C D D₀ D₁ hDm T => ?_⟩
  have hD : 40 * L < D := by linarith [(le_max_left _ _).trans hDm]
  have b0 := ((le_max_right _ _).trans hDm).trans T.low₀
  have b1 := ((le_max_right _ _).trans hDm).trans T.low₁
  obtain ⟨b, mb, hb, Fb⟩ := hC Rec (recs C p k L D) (gf k p) (redraw_fam hk hp hL hA hD)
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
    arc_ana hR E (x := x) F mc mP (fun z hz => (ok z hz).region) fun z hz => (ok z hz).tip
  have law := hL' k hk _ _ _ F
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
    { ana := F.ana, back := fun z hz => ⟨(back z hz).1.1, (back z hz).2⟩, ok := ok, full := full, word := F.word, chart := F.chart, arc := arcs, law := law }⟩

/-- **P3.** The states of the middle of the redrawn chord. -/
theorem okPartA {Adm : Profile → ℝ → Scheme → Prop} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none)
    (hAdm : ∀ {L A}, Adm p L A → ∀ e, (A e).valid p e L) : OkPartA k p Adm :=
  okPartA_of coreStep lawStep runStep hk hp h1 hAdm

/-- P3 for the labels of the redraw. -/
theorem okPart_used (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : OkPartA k p N11_4Gek.AdmUsedK :=
  okPartA hk hp h1 fun h => h.used.1.redraw.1

end IGBlueprint.Lib.N11_4Rdm2
