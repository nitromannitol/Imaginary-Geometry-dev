import IGBlueprint.Lib.N47_2FinPieLft
import IGBlueprint.Lib.N43_4FinCnd

/-!
# Node 47.2, `PieceStep`: the pieces of the strands of a walk

`cds`: the curves read from a field at a list of seeds and windows. `cell_cds`: on the fibres of the data of a state, the interior pieces
of the strand of a turn are pieces of the curves read from the first field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N43_1Fin (Basis Hits RepW ChartOk codeO tr qn)

variable {ι : Type} {k θ : ℝ}

/-- The seeds in the smaller window of a pair. -/
abbrev Ix (q : ℕ → ℂ) (w : ι → Window × Window) : Type := {p : ℕ × ι // q p.1 ∈ points (w p.2).1}

/-- The curves read from the field `h`. -/
def cds (k θ : ℝ) (q : ℕ → ℂ) (w : ι → Window × Window) {U : Window} (h : Fld U) (p : Ix q w) : Curve :=
  codeO (.flow k 0 0) (q p.1.1) (θ * (Seed.flow k 0 0).σ) (w p.1.2).1 (w p.1.2).2 (restrictField (w p.1.2).2 h)

theorem ix_nonempty {q : ℕ → ℂ} {w : ι → Window × Window} {U : Window} (hq : denseList U q) (hw : Basis (points U) w) : Nonempty (Ix q w) := by
  obtain ⟨l, h1, -⟩ := hw.ex {q 0} (points U) isCompact_singleton isConnected_singleton U.isOpen
    (singleton_subset_iff.2 (hq.1 ⟨0, rfl⟩)) subset_rfl
  exact ⟨⟨(0, l), h1 rfl⟩⟩

theorem measurable_cds [Countable ι] (hk : flowing k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) {q : ℕ → ℂ} {w : ι → Window × Window}
    {U : Window} (hw : Basis (points U) w) (p : Ix q w) : Measurable fun h : Fld U => cds k θ q w h p := by
  have hp := hw.pair p.1.2
  exact (N43_1Fin.measurable_codeO (N26_1Fin.flow_good k hk) hF p.2 hp.ins _).comp (N2_3R.measurable_restrictField (subset_closure.trans hp.sub))

variable {κ : Measure HField} [IsProbabilityMeasure κ] {b : Steps} {u : BoundaryPlan} {S : Skel} {i : BoundaryTurn}

/-- **The pieces of a strand on a fibre.** -/
theorem cell_cds [Countable ι] (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) (hO : FibOK κ k b u S)
    (hd : S.done = false) (hr : (S.turn k i).ready) (hT : κ.map S.fld = (tipSteps k S.w S.l).law)
    {a : ℂ → ℝ} (ha : Lift H (localCoord S.f) a) (hl : ∀ h : HField, S.fld h = coordField hWin (localCoord S.f) a (chi k) h)
    {q : ℕ → ℂ} (hq : denseList hWin q) {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ h ∂κ, ∃ codes : ℕ → OpenPath, (S.strand k i h).interiorPieces S.f codes ∧
      ∀ j n, ∃ p, codes j n = cds k i.θ q w h p := by
  obtain ⟨hfit, hhol, hc⟩ := hO.sst.conf hd
  have hm := hO.sst.meas_fld hd
  obtain ⟨hV', C⟩ := N43_1Fin.conf_of N43_1Fin.half_sc hc.hol hc.inj ha.1 ha.2
  set V := N43_1Fin.imW (localCoord S.f) hWin with hVd
  have hV : V ≤ hWin := by
    show points V ⊆ points hWin
    rw [hV']; rintro _ ⟨z, hz, rfl⟩; exact hc.maps hz
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hV hne
  have hHm : Harmonic (points hWin) (tipSteps k S.w S.l).mean := (N25_6Fin.mean_spec (tipSteps_valid S.w S.l)).1
  have f1 := N43_1Fin.ae_chart hk hF C hHG hHt hHc le_rfl hHm i.θ hw hV (q := q) (e := en)
  have f1' : ∀ᵐ g ∂(tipSteps k S.w S.l).law, _ := f1
  have f2 := N43_1Fin.chord_claims hk hS hF hr (C.pull_dense hq hV hen) (C.pull_basis hw hV)
  rw [← hT] at f1'
  rw [← strand_law hk hO hd hr] at f2
  have : Nonempty (Ix q w) := ix_nonempty hq hw
  obtain ⟨en', hen'⟩ := exists_surjective_nat (Ix q w)
  filter_upwards [ae_of_ae_map hm.aemeasurable f1',
    ae_of_ae_map ((hO.sst.meas_strand hd i).prodMk (hO.sst.meas_src hd i)).aemeasurable f2] with x g1 ⟨a1, a2, a3⟩
  refine ⟨fun _ n => cds k i.θ q w x (en' n), ?_, fun _ n => ⟨_, rfl⟩⟩
  have hch : ChartOk k (i.θ * (Seed.flow k 0 0).σ) hWin V (localCoord S.f) _ q en w (S.fld x) x :=
    g1 hWin x hV fun O' _ hO' => by
      have hO'' : O' ≤ hWin := subset_closure.trans hO'
      rw [hl x, ← N27_3Fin.pullAdd_self hO'']
      have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O') (f := localCoord S.f)
        (g := fun v => v) (a := fun v => -chi k * a v) (b := fun _ => 0) C.fd C.bij.injOn
        (fun v hv => hV (C.bij.mapsTo hv)) (continuousOn_const.mul C.acont) differentiableOn_id (injOn_id _)
        (fun v hv => hO'' hv) continuousOn_const x
      exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) x)
  refine N43_1Fin.stage_pieces a1 a2 C.fd.continuousOn C.bij.injOn (fun z hz => (hfit.geo.pt_coord hz).2)
    fun T r v n B' hB' c1 c2 c3 c4 c5 c6 => ?_
  have h1 := a3 T r v n B' hB' c1 c2 c3 c4 c5 c6
  have h2 : Hits RepW (.flow k 0 0) (i.θ * (Seed.flow k 0 0).σ) _ _ (S.fld x) B' (points hWin) _ :=
    N43_1Fin.Hits.shift (h := S.fld x) subset_rfl (by
      have e : S.src k i x = shift (S.fld x) (i.θ * (Seed.flow k 0 0).σ) := rfl
      rw [← e]; exact h1)
  -- the stretch lies in a compact part of the half-plane
  set s := S.strand k i x with hs
  have hη : Continuous s.η := N4_3Start.eta_continuous a1
  have hα : Continuous (tr s) := hη.comp continuous_real_toNNReal
  have hrv : (qn r : ℝ) ≤ qn v := NNReal.coe_le_coe.2 c3.le
  have him := N43_1Fin.im_all hη (NNReal.coe_lt_coe.2 (c2.trans c3)) c5
  have hKH : tr s '' Icc (qn r : ℝ) (qn v) ⊆ points hWin := by
    rintro _ ⟨y, hy, rfl⟩
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
      (him y ⟨(NNReal.coe_le_coe.2 c2.le).trans hy.1, hy.2⟩)
  have hKT : (N43_1Fin.cut s (qn r) (qn v)).trace ⊆ pt '' (tr s '' Icc (qn r : ℝ) (qn v)) := by
    rw [N43_1Fin.cut_eq a1 a2 (c1.trans c2) c3 c4, N43_1Fin.trace_arc hrv hα.continuousOn]
  obtain ⟨j, l, j1, -, j3⟩ := hch.push C hw hV hen (isCompact_Icc.image hα) hKH hKT h2
  obtain ⟨m, hm⟩ := hen' ⟨(j, l), j1⟩
  refine ⟨0, m, ?_⟩
  show RepW _ _ (cds k i.θ q w x (en' m))
  rw [hm]
  exact j3

end IGBlueprint.Lib.N47_2Fin.Pie
