import IGBlueprint.Lib.N11_4RdrDefs
import IGBlueprint.Lib.N11_4RomDef
import IGBlueprint.Lib.N11_3RmuTrn
import IGBlueprint.Lib.N11_4CrlCore
import IGBlueprint.Lib.N11_2Fin

/-! # Node 11.4, the arrival of the redrawn chord: the comparison at the top box

`arrive`: for the labels of `AdmUsedK` the comparison of `ArrivalAt .redraw`, with a lower bound for the mass of the alternative chord.
At an active end the bound comes from the room lemma for the true chord. At an end where both walls have the value `0` there are no shield labels, and
the room lemma says nothing: there `.redraw` is `.free`, and the bound comes from the room in the longer tube (`ArrivalAt .free`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_3Fin

/-- A tube which lets more curves pass has more mass. -/
theorem complete_mono {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) {T T' : Tube} (h : ∀ c, T.follows c → T'.follows c) :
    (T.complete d k).real univ ≤ (T'.complete d k).real univ := by
  have h1 : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hd.2.1.2 (ae_trace_half hk hd.1)
  have h2 : T.complete d k univ ≤ T'.complete d k univ := by
    unfold Tube.complete inChart
    rw [Measure.map_apply_of_aemeasurable (h1.mono_measure Measure.restrict_le_self) MeasurableSet.univ,
      Measure.map_apply_of_aemeasurable (h1.mono_measure Measure.restrict_le_self) MeasurableSet.univ]
    refine Measure.restrict_mono (s := {c : Curve | c.finish = pole ∧ T.follows (c.map d.f)}) (s' := {c : Curve | c.finish = pole ∧ T'.follows (c.map d.f)}) ?_ le_rfl _
    exact fun c hc => ⟨hc.1, h _ hc.2⟩
  exact ENNReal.toReal_mono ((complete_le hk hd T').trans_lt ENNReal.one_lt_top).ne h2

/-- The mass of comparable measures. -/
theorem mass_near {M q : ℝ} {μ ν : Measure Curve} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Near M ν μ) (hq : q ≤ ν.real univ) :
    q * Real.exp (-M) ≤ μ.real univ := by
  have h1 : ν.real univ ≤ Real.exp M * μ.real univ := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)) (h.apply univ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos M).le] at this
  have h2 : Real.exp M * Real.exp (-M) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc q * Real.exp (-M) ≤ (Real.exp M * μ.real univ) * Real.exp (-M) :=
        mul_le_mul_of_nonneg_right (hq.trans h1) (Real.exp_pos _).le
    _ = μ.real univ * (Real.exp M * Real.exp (-M)) := by ring
    _ = μ.real univ := by rw [h2, mul_one]

/-- At an end without active walls the redrawn chord is a chord between the walls. -/
theorem ok_free {J : Junction} (h0 : ∀ s, J.e.wallValue (J.p.wall s) = 0) {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (h : x.OK J .redraw r N₀ B₀) : x.OK J .free r N₀ B₀ := by
  have e : ∀ t, J.flank .redraw t = J.flank .free t := fun t => by
    show (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) = none
    rw [ite_eq_right (not_not.2 (h0 t))]
  exact ⟨h.good, h.bounded, h.tip, h.launch, h.goal, h.central, h.crossing, h.first,
    fun t => (e t) ▸ h.flanks t, h.region, h.banks, h.meets, h.readings, h.clean, h.path_simple, h.path_base, h.tip_off, h.far_off, h.center⟩

/-- What the assembly needs of the top box. -/
structure Arrives (k : ℝ) (p : Profile) (J : Junction) (N : ℕ) (B δ H M q : ℝ) (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph) : Prop where
  posB : 0 < B
  posδ : 0 < δ
  posH : 0 < H
  posM : 0 < M
  posq : 0 < q
  valid : (J.box .redraw).F.valid N H
  meas : Measurable alt
  comp : ∀ x : ArrChord, x.OK J .redraw (wt k p) 1 (wB k p) → ∃ A : Comparison 2, arrivalW (J.box .redraw).F A (wt k p) N B δ H ∧
    A.before.d = x.zoomed J .redraw ∧ A.alt.d = alt (x.key J .redraw) ∧ A.alt.d.good ∧
    (∀ i, EqOn (A.before.place i) (place (x.key J .redraw) i) withRails) ∧
    Near M ((J.box .redraw).F.outer.complete A.before.d k) ((J.box .redraw).F.outer.complete A.alt.d k) ∧
    q ≤ ((J.box .redraw).F.outer.complete A.alt.d k).real univ

theorem near_of {k δ B H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H) {N : ℕ} {r : Side → ℝ} (hr : ∀ s, -2 < r s)
    {F : BoxData} (hF : F.valid N H) (hl : F.fixed.launch ∉ F.box.w) :
    ∃ M : ℝ, 0 < M ∧ ∀ A, arrivalW F A r N B δ H → Near M (F.outer.complete A.before.d k) (F.outer.complete A.alt.d k) := by
  obtain ⟨_, M, _, hM, ⟨g, ok, h1, _⟩, _⟩ := N11_3Rmu.n11_3W k δ B H hk hd hB hH N r hr F hF hl
  refine ⟨M, hM, fun A hA => ?_⟩
  obtain ⟨_, _, h2, h3, h4⟩ := h1 A hA
  exact Near.of_log h2 (h3.mono fun c hc => h4 c hc)

theorem arrive (hred : N11_4Arv.ArrivalAt .redraw) (hfree : N11_4Arv.ArrivalAt .free) (hroom : Rom.RoomStmt)
    {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) {L : ℝ} (hL : 64 ≤ L) {A : Scheme} (hA : N11_4Gek.AdmUsedK p L A)
    {J₀ J₁ : Junction} (hJ : Based p L A J₀ J₁) :
    ∃ (N : ℕ) (B δ H M q : ℝ) (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), Arrives k p J₁ N B δ H M q alt place := by
  have hr : ∀ s, -2 < wt k p s := fun s => by
    cases s
    exacts [Crl.redrawWeight_gt hk hp .left, Crl.redrawWeight_gt hk hp .right]
  have ep : J₁.p = p := hJ.ends.profile.symm.trans hJ.prof
  have eL : J₁.L = L := hJ.ends.scale.symm.trans hJ.len
  have ok := hJ.ends.ok₁
  by_cases h0 : ∀ s, J₁.e.wallValue (J₁.p.wall s) = 0
  · -- no active wall
    obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, ma, hx⟩ := hfree J₁ ok trivial hJ.used₁ (wt k p) hr 1 (wB k p)
    have hv' := N11_3Rmu.valid_of_boxValid hv
    obtain ⟨M, hM, hn⟩ := near_of hk hδ hB hH hr hv' (Crl.launch_far hv (ok.models.midInner _))
    have hT : (J₁.A.mid J₁.i).longer.valid := (ok.models.midThrough J₁.i).2.ends.1
    obtain ⟨q, hq, hm⟩ := N11_2Fin.n11_2 k δ B hk hδ hB (max N (J₁.A.mid J₁.i).longer.n) (wt k p) hr
    refine ⟨N, B, δ, H, M, q, alt, place, hB, hδ, hH, hM, hq, hv', ma, fun x hok => ?_⟩
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := hx x (ok_free h0 hok)
    have g := c1.1.2.2.2.1 true
    refine ⟨C, c1, c2, c3, g.1, c5, hn C c1, ?_⟩
    have := hm C.alt.d _ g.1 (fun s => ⟨(g.2.1 s).1.trans (le_max_left _ _), (g.2.1 s).2⟩) hT (le_max_right _ _) (c4 rfl fun s hs => (hs (h0 s)).elim)
    show q ≤ ((J₁.mid J₁.i).outer.complete C.alt.d k).real univ
    rw [(ok.models.midBox J₁.i).outer]
    exact this.trans (complete_mono hk g.1 (ok.models.narrower J₁.i))
  · obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, ma, hx⟩ := hred J₁ ok trivial hJ.used₁ (wt k p) hr 1 (wB k p)
    have hv' := N11_3Rmu.valid_of_boxValid hv
    obtain ⟨M, hM, hn⟩ := near_of hk hδ hB hH hr hv' (Crl.launch_far hv (ok.models.midInner _))
    have hs : Rom.Site J₁ .redraw := by
      refine ⟨ok, ?_, ?_, by simp, trivial, not_forall.1 h0, hJ.used₁, ?_⟩
      · rw [hJ.lab₁, ep, hJ.top, eL]; exact hA.kept.1.guarded .top
      · rw [hJ.lab₁, ep, hJ.top, eL]; exact hA.2 .top
      · have : N11_4Protected.ShieldsUsed J₁.A J₁.p J₁.e := by rw [hJ.lab₁, ep, hJ.top]; exact hA.1.2 .top
        exact this _ _ _ _ _ ok.fits
    obtain ⟨η, hη, hrm⟩ := hroom J₁ .redraw (by rw [eL]; exact hL) hs (wt k p) 1 (wB k p)
    obtain ⟨q, hq, hm⟩ := N11_2Fin.n11_2 k η B hk hη hB N (wt k p) hr
    refine ⟨N, B, δ, H, M, q * Real.exp (-M), alt, place, hB, hδ, hH, hM, by positivity, hv', ma, fun x hok => ?_⟩
    obtain ⟨C, c1, c2, c3, -, c5⟩ := hx x hok
    have g := c1.1.2.2.2.1 true
    have g' := c1.1.2.2.2.1 false
    refine ⟨C, c1, c2, c3, g.1, c5, hn C c1, ?_⟩
    have := hm C.before.d _ g'.1 g'.2.1 hv.2.2.1 hv.2.2.2.1 (by
      show (J₁.mid J₁.i).outer.room _ _ _
      rw [c2, (ok.models.midBox J₁.i).outer]
      exact hrm x hok fun s t h => by simp at h)
    have f1 : IsFiniteMeasure ((J₁.box .redraw).F.outer.complete C.before.d k) := ⟨(complete_le hk g'.1 _).trans_lt ENNReal.one_lt_top⟩
    have f2 : IsFiniteMeasure ((J₁.box .redraw).F.outer.complete C.alt.d k) := ⟨(complete_le hk g.1 _).trans_lt ENNReal.one_lt_top⟩
    exact mass_near (hn C c1) this

end IGBlueprint.Lib.N11_4Rdr
