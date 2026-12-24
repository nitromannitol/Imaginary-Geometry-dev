import IGBlueprint.Lib.N11_4RgdGte
import IGBlueprint.Lib.N11_4RgdThn
import IGBlueprint.Lib.N11_4RgdLaw
import IGBlueprint.Lib.N11_4RdrKer

/-! # Node 11.4: the good points of the arrival of the redrawn chord

`gset`: the points (record, `u`, `m`) for which `u` has a path back in the redrawn chord and `m` is an arc with a path back in the chord after `u` (the core lemma, used twice).
`link`: a path back of `m` in the chord `dd` gives a point of `gset`, with the same law of the arrival. `gset_ae`: almost every point lies there.
`gset_placed`: at each point there are a chord after `u` and a path back of `m` as `PlacedS` wants. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Rdr IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm

section
variable {Q Q' : Type} [MeasurableSpace Q] [MeasurableSpace Q'] {V : Set Q} {g : Q → ChordData}

/-- A Borel family read through a Borel map. -/
theorem ChordFam.comap (F : ChordFam V g) {φ : Q' → Q} (hφ : Measurable φ) {V' : Set Q'} (hV : Ana V') (h : ∀ q ∈ V', φ q ∈ V) :
    ChordFam V' fun q => g (φ q) := by
  obtain ⟨v, mv, hv⟩ := F.word
  obtain ⟨f, mf, hf⟩ := F.chart
  exact ⟨hV, fun q hq => F.good _ (h q hq), ⟨_, mv.comp hφ, fun q hq => hv _ (h q hq)⟩,
    ⟨fun x => f (φ x.1, x.2), mf.comp ((hφ.comp measurable_fst).prodMk measurable_snd), fun q hq => hf _ (h q hq)⟩⟩

/-- A Borel family in the coordinates of a box. -/
theorem ChordFam.zoom (F : ChordFam V g) (e : End) (h : ℝ) : ChordFam V fun q => zoomData e h (g q) := by
  obtain ⟨f, mf, hf⟩ := F.chart
  exact ⟨F.ana, fun q hq => good_zoom (F.good q hq) _ _, F.word,
    ⟨fun x => dilation (Real.exp (-(e.sign * h))) (f x), (cont_zoom e h).measurable.comp mf,
      fun q hq p hp => congrArg (dilation _) (hf q hq hp)⟩⟩

/-- **The laws of the arrivals of a Borel family are a kernel.** -/
theorem ChordFam.arrival (F : ChordFam V g) {k : ℝ} (hk : ordinary k) {T : Tube} (hT : T.valid) :
    ∃ κ : Kernel Q Curve, IsFiniteKernel κ ∧ ∀ q ∈ V, κ q = T.complete (g q) k := by
  obtain ⟨v, mv, hv⟩ := F.word
  obtain ⟨f, mf, hf⟩ := F.chart
  obtain ⟨e, he, -, hc⟩ := complete_kernel hk hT
  let G : Q → ChordData := fun q => ⟨v q, fun p => f (q, p)⟩
  have mG : Measurable G := measurable_comap_iff.2 (mv.prodMk (measurable_pi_iff.2 fun p => mf.comp (measurable_id.prodMk measurable_const)))
  refine ⟨e.comap G mG, inferInstance, fun q hq => ?_⟩
  have h1 : (G q).w = (g q).w := (hv q hq).symm
  have h2 : EqOn (G q).f (g q).f (closure half) := (hf q hq).symm
  rw [Kernel.comap_apply, hc _ (N11_4Gate.good_congr h1 h2 (F.good q hq))]
  exact complete_congr hk (F.good q hq) h1 h2 T

end

/-- The picture of a stub between two shields is a stub. -/
theorem stub_pic {k : ℝ} {p : Profile} {S : Shields} (hS : usable S) {y P : Curve} (hy : N13_1Fin.Stub y)
    (h : Back (redrawData k p S) P y) : N13_1Fin.Stub P := by
  have B := N13_1Fin.btw_of_usable hS
  have hc : ContinuousOn (betweenChart S.1 S.2) (closure half) := B.emb.cont
  have e : y.map (betweenChart S.1 S.2) = P := by rw [← h.img, N14_4.mapOnTrace_apply h.sub]; rfl
  have hinj : InjOn (betweenChart S.1 S.2) (closure half) := B.emb.inj
  have hsim : P.Simple := e ▸ N7_3Base.curve_simple_map hy.simple closed_half hc h.sub hinj
  have hst : P.start = pt 0 := by rw [← e, N62_6Fin.start_map' (hc.mono h.sub), hy.start]; exact B.zero
  refine ⟨hsim, hst, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have h1 : P.run r ∈ betweenChart S.1 S.2 '' y.trace := by
    rw [← N62_6Fin.trace_map' (hc.mono h.sub), e]; exact ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, e1⟩ := h1
  rcases hs.1.eq_or_lt with h0 | h0
  · refine absurd (hsim ⟨le_rfl, zero_le_one⟩ ⟨hr.1.le, hr.2⟩ (?_ : P.run 0 = P.run r)) hr.1.ne
    rw [← e1, ← h0]
    exact hst.trans (by rw [show y.run 0 = pt 0 from hy.start]; exact B.zero.symm)
  · rw [← e1]
    exact B.emb.up (hy.sub ⟨s, ⟨h0, hs.2⟩, rfl⟩)

section
variable {A : Scheme} {p : Profile} {k L D D₀ D₁ : ℝ} {J₀ J₁ : Junction} {C : Copy A} {b : Rec × Curve → Curve} {c : (Rec × Curve) × Curve → Curve}

/-- The arc in the coordinates of the top box. -/
def arz (J₁ : Junction) (D₁ : ℝ) (y : (Rec × Curve) × Curve) : (Rec × Curve) × Curve := (y.1, zoomEnd J₁.e (h₁ J₁ D₁) y.2)

theorem meas_arz : Measurable (arz J₁ D₁) := measurable_fst.prodMk ((meas_zoom _ _).comp measurable_snd)

/-- The chord after the departure in the coordinates of the top box. -/
def xz (p : Profile) (k : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (b : Rec × Curve → Curve) (z : Rec × Curve) : ChordData :=
  zoomData J₁.e (h₁ J₁ D₁) (xx p k J₀ D₀ b z)

/-- The states with an arc. -/
def arcSet (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (b : Rec × Curve → Curve) : Set ((Rec × Curve) × Curve) :=
  {y | y.1 ∈ vv p k J₀ D₀ b C L D ∧ (mcd J₀ D₀ D₁ (wk y.1.1) y.1.2 (xx p k J₀ D₀ b y.1)).Arc J₀ J₁ .redraw y.2}

/-- The good points. -/
def gset (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (b : Rec × Curve → Curve) : Set ((Rec × Curve) × Curve) :=
  arz J₁ D₁ ⁻¹' backs (vv p k J₀ D₀ b C L D) (xz p k J₀ J₁ D₀ D₁ b) ∩ arcSet C p k L D J₀ J₁ D₀ D₁ b

/-- What is fixed. -/
structure Ctx (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (b : Rec × Curve → Curve) : Prop where
  hk : ordinary k
  hp : p.valid
  one : p.one = none
  hL : 0 < L
  hA : ∀ e, (A e).valid p e L
  hD : 40 * L < D
  ends : MidChord.Ends J₀ J₁
  core : Core k p C L D b
  ok : ∀ z ∈ vv p k J₀ D₀ b C L D, OkAtA k p J₀ J₁ D₀ D₁ (wk z.1) (xx p k J₀ D₀ b z) z.2

theorem Ctx.fam (X : Ctx C p k L D J₀ J₁ D₀ D₁ b) : ChordFam (vv p k J₀ D₀ b C L D) (xx p k J₀ D₀ b) :=
  fam_xx X.hk X.hp X.hL X.hA X.hD X.ends.ok₀ X.core

theorem Ctx.dep (X : Ctx C p k L D J₀ J₁ D₀ D₁ b) {z : Rec × Curve} (hz : z ∈ vv p k J₀ D₀ b C L D) :
    Departed J₀ (redrawData k p (shields (wk z.1))) D₀ z.2 (dd p k J₀ D₀ b z) :=
  (state X.hk X.hp X.hL X.hA X.hD X.core hz).1

theorem meas_record (hE : J₀.OK) : Measurable fun z : Rec × Curve => (mcd J₀ D₀ D₁ (wk z.1) z.2 (xx p k J₀ D₀ b z)).record J₀ .redraw := by
  have hbox₀ : (box₀ J₀).box.valid := (N11_4Rdj.box_ok hE).1
  have m1 : Measurable fun z : Rec × Curve => flanks (wk z.1) :=
    measurable_pi_iff.2 fun s => (meas_flanks s).comp (meas_wk.comp measurable_fst)
  have m2 : Measurable fun z : Rec × Curve => (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (pth J₀ D₀ z.2)) :=
    (N11_3Fin.meas_crossing hbox₀).comp ((meas_zoom J₀.e (h₀ J₀ D₀)).comp (meas_pth.comp measurable_snd))
  have m3 : Measurable fun z : Rec × Curve =>
      (((D₀, D₁), (flanks (wk z.1), (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (pth J₀ D₀ z.2)))) : (ℝ × ℝ) × Key) :=
    measurable_const.prodMk (m1.prodMk m2)
  exact m3

/-- The middle chord of a state. -/
def mst (p : Profile) (k : ℝ) (J₀ : Junction) (D₀ D₁ : ℝ) (b : Rec × Curve → Curve) (z : Rec × Curve) : MidChord :=
  mcd J₀ D₀ D₁ (wk z.1) z.2 (xx p k J₀ D₀ b z)

theorem Ctx.arcs (X : Ctx C p k L D J₀ J₁ D₀ D₁ b) : Ana (arcSet C p k L D J₀ J₁ D₀ D₁ b) := by
  have h1 : ∀ z ∈ vv p k J₀ D₀ b C L D,
      IsComp (half \ ((⋃ t, ((mst p k J₀ D₀ D₁ b z).c t).trace) ∪ (mst p k J₀ D₀ D₁ b z).P.trace)) (mst p k J₀ D₀ D₁ b z).d.region :=
    fun z hz => (X.ok z hz).region
  have h2 : ∀ z ∈ vv p k J₀ D₀ b C L D, (mst p k J₀ D₀ D₁ b z).d.launch = (mst p k J₀ D₀ D₁ b z).P.finish := fun z hz => (X.ok z hz).tip
  have h3 : ChordFam (vv p k J₀ D₀ b C L D) fun z => (mst p k J₀ D₀ D₁ b z).d := X.fam
  have h4 : Measurable fun z => (mst p k J₀ D₀ D₁ b z).record J₀ .redraw := meas_record X.ends.ok₀
  have h5 : Measurable fun z => (mst p k J₀ D₀ D₁ b z).P := meas_pth.comp measurable_snd
  exact arc_ana runStep X.ends h3 h4 h5 h1 h2

/-- **The laws of the arrivals at the good points are a kernel.** -/
theorem Ctx.kernel (X : Ctx C p k L D J₀ J₁ D₀ D₁ b) : ∃ (c : (Rec × Curve) × Curve → Curve) (κ : Kernel ((Rec × Curve) × Curve) Curve),
    IsFiniteKernel κ ∧ Ana (gset C p k L D J₀ J₁ D₀ D₁ b) ∧
    (∀ x ∈ backs (vv p k J₀ D₀ b C L D) (xz p k J₀ J₁ D₀ D₁ b), ∀ y, Back (xz p k J₀ J₁ D₀ D₁ b x.1) x.2 y ↔ y = c x) ∧
    ∀ y ∈ gset C p k L D J₀ J₁ D₀ D₁ b, κ y = (box₁ J₁).outer.complete (slit (xz p k J₀ J₁ D₀ D₁ b y.1) (c (arz J₁ D₁ y))) k := by
  have Fg : ChordFam (vv p k J₀ D₀ b C L D) (xz p k J₀ J₁ D₀ D₁ b) := X.fam.zoom J₁.e (h₁ J₁ D₁)
  obtain ⟨c, -, hc, Fc⟩ := coreStep (Rec × Curve) _ _ Fg
  have aG : Ana (gset C p k L D J₀ J₁ D₀ D₁ b) := (Fc.ana.preimage meas_arz).inter X.arcs
  have FG := Fc.comap (meas_arz (J₁ := J₁) (D₁ := D₁)) aG fun y hy => hy.1
  obtain ⟨κ, fκ, hκ⟩ := FG.arrival X.hk (T := (box₁ J₁).outer) (N11_4Rdj.box_ok X.ends.ok₁).2.2.1
  exact ⟨c, κ, fκ, aG, hc, hκ⟩

/-- A path back in the chord `dd` gives a good point, and there the two laws are the same. -/
theorem Ctx.link (X : Ctx C p k L D J₀ J₁ D₀ D₁ b) {z : Rec × Curve} (hz : z ∈ vv p k J₀ D₀ b C L D) {m y : Curve}
    (ha : (mcd J₀ D₀ D₁ (wk z.1) z.2 (dd p k J₀ D₀ b z)).Arc J₀ J₁ .redraw m)
    (hy : Back (zoomData J₁.e (h₁ J₁ D₁) (dd p k J₀ D₀ b z)) (zoomEnd J₁.e (h₁ J₁ D₁) m) y) :
    (z, m) ∈ gset C p k L D J₀ J₁ D₀ D₁ b ∧
    Back (xz p k J₀ J₁ D₀ D₁ b z) (zoomEnd J₁.e (h₁ J₁ D₁) m) (y.map (dilation (sg (shields (wk z.1)))⁻¹)) ∧
    (box₁ J₁).outer.complete (slit (xz p k J₀ J₁ D₀ D₁ b z) (y.map (dilation (sg (shields (wk z.1)))⁻¹))) k =
      awl J₁ D₁ (dd p k J₀ D₀ b z) y k := by
  have hs := sg_pos (shields (wk z.1))
  have gd : (dd p k J₀ D₀ b z).good := (X.dep hz).2.1
  have hy' : Back (xz p k J₀ J₁ D₀ D₁ b z) (zoomEnd J₁.e (h₁ J₁ D₁) m) (y.map (dilation (sg (shields (wk z.1)))⁻¹)) :=
    back_rsc hs (good_zoom gd _ _) hy
  refine ⟨⟨⟨hz, _, hy'⟩, hz, (scl_arc (x := mcd J₀ D₀ D₁ (wk z.1) z.2 (dd p k J₀ D₀ b z)) hs m).2 ha⟩, hy', ?_⟩
  rw [awl_eq]
  exact complete_slit X.hk hs hy _

/-- **Almost every point is good.** -/
theorem Ctx.full (X : Ctx C p k L D J₀ J₁ D₀ D₁ b) {w : Walks} (hw : w ∈ liveS C p k L D) :
    ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u,
      ((recEnds C p L D w, u), m) ∈ gset C p k L D J₀ J₁ D₀ D₁ b ∧
      Back (xz p k J₀ J₁ D₀ D₁ b (recEnds C p L D w, u)) (zoomEnd J₁.e (h₁ J₁ D₁) m)
        ((bk₁ k p J₀ J₁ D₀ D₁ w u m).map (dilation (sg (shields (wk (recEnds C p L D w))))⁻¹)) ∧
      (box₁ J₁).outer.complete (slit (xz p k J₀ J₁ D₀ D₁ b (recEnds C p L D w, u))
        ((bk₁ k p J₀ J₁ D₀ D₁ w u m).map (dilation (sg (shields (wk (recEnds C p L D w))))⁻¹))) k = arrLaw k p J₀ J₁ D₀ D₁ w u m := by
  obtain ⟨ew, hfull⟩ := full_vv (J₀ := J₀) (D₀ := D₀) X.hk X.hp X.one X.hL X.hA X.hD X.ends.ok₀ X.core hw
  have hS : usable (shields w) := hw.1.1.1
  have g2 := (redraw_good X.hk X.hp hS).2.1
  filter_upwards [hfull, redraw_departed X.hk X.hp X.one hS X.ends.ok₀ D₀] with u ⟨hu, ed⟩ hdep
  have hs := sg_pos (shields (wk (recEnds C p L D w)))
  have em : mcd J₀ D₀ D₁ (wk (recEnds C p L D w)) u (dd p k J₀ D₀ b (recEnds C p L D w, u)) = mch k p J₀ D₀ D₁ w u := by
    rw [ew, ed]; rfl
  have hAz : Ana {m | (mch k p J₀ D₀ D₁ w u).Arc J₀ J₁ .redraw m} := by
    have h := X.arcs.preimage (f := fun m : Curve => ((recEnds C p L D w, u), m)) (measurable_const.prodMk measurable_id)
    refine (congrArg Ana (Set.ext fun m => ?_)).mp h
    rw [← em]
    exact ⟨fun h => (scl_arc hs m).1 h.2, fun h => ⟨hu, (scl_arc hs m).2 h⟩⟩
  have hgate := arc_gate (D₁ := D₁) X.hk X.ends.ok₁ (x := mch k p J₀ D₀ D₁ w u) rfl hdep.2.1 (dep_legal g2 hdep) hdep.2.2.2.1 hAz
  refine Eventually.mono hgate ?_
  rintro m ⟨ha, hy⟩
  have hy' : Back (zoomData J₁.e (h₁ J₁ D₁) (dd p k J₀ D₀ b (recEnds C p L D w, u))) (zoomEnd J₁.e (h₁ J₁ D₁) m)
      (bk₁ k p J₀ J₁ D₀ D₁ w u m) := by
    rw [ed]; exact hy
  have h := X.link hu (em.symm ▸ ha) hy'
  rw [ed] at h
  exact h

/-- **The good points are placed.** -/
theorem Ctx.placed (X : Ctx C p k L D J₀ J₁ D₀ D₁ b) {w : Walks} {u m : Curve} (hG : ((recEnds C p L D w, u), m) ∈ gset C p k L D J₀ J₁ D₀ D₁ b)
    (hw : w ∈ C.wTest p L D) : ∃ d y, N11_4Rok.PlacedS C p k L D J₀ J₁ D₀ D₁ w u m d y ∧
      Back (xz p k J₀ J₁ D₀ D₁ b (recEnds C p L D w, u)) (zoomEnd J₁.e (h₁ J₁ D₁) m) (y.map (dilation (sg (shields (wk (recEnds C p L D w))))⁻¹)) ∧
      (box₁ J₁).outer.complete (slit (xz p k J₀ J₁ D₀ D₁ b (recEnds C p L D w, u)) (y.map (dilation (sg (shields (wk (recEnds C p L D w))))⁻¹))) k =
        awl J₁ D₁ d y k := by
  obtain ⟨⟨hzV, y₀, hy₀⟩, -, ha₀⟩ := hG
  have hzV : (recEnds C p L D w, u) ∈ vv p k J₀ D₀ b C L D := hzV
  have ew : wk (recEnds C p L D w) = w := N11_4.restore_walks X.hL X.hA C X.hD w hw
  have hs := sg_pos (shields (wk (recEnds C p L D w)))
  have hdep := X.dep hzV
  have gd := hdep.2.1
  have hS : usable (shields (wk (recEnds C p L D w))) := (recs_back X.hL X.hA X.hD hzV.1.1).1.1.1.1
  have ha : (mcd J₀ D₀ D₁ (wk (recEnds C p L D w)) u (dd p k J₀ D₀ b (recEnds C p L D w, u))).Arc J₀ J₁ .redraw m := (scl_arc hs m).1 ha₀
  have hy := back_unrsc hs (good_zoom gd J₁.e (h₁ J₁ D₁)) hy₀
  have hgt := gate_of_back (good_zoom gd J₁.e (h₁ J₁ D₁)) hy (Z := (box₁ J₁).box.v) ha.finish ha.first
  have hth := thin_of hS hdep ha (y := y₀.map (dilation (sg (shields (wk (recEnds C p L D w)))))) (good_zoom hy.good _ _)
  have hstub : N13_1Fin.Stub (pth J₀ D₀ u) := by
    obtain ⟨⟨hr, y', hy'⟩, -, hst'⟩ := hzV
    obtain rfl := (X.core.back _ ⟨hr, y', hy'⟩ _).1 hy'
    have g1 := (redraw_good X.hk X.hp hS).1
    exact stub_pic hS (stub_dil hs hst') (back_unrsc hs g1 hy')
  have hl := (X.link hzV ha hy).2
  refine ⟨_, _, ⟨⟨hw, ?_, ?_, hgt, ?_⟩, hstub⟩, hl⟩
  · rw [ew] at hdep; exact hdep
  · rw [ew] at ha; exact ha
  · rw [ew] at hth ⊢; exact hth

end

end IGBlueprint.Lib.N11_4Rgd
