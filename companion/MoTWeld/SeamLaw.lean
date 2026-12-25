import MoTWeld.ChosenSeam
import MoTWeld.DiskLaw
import MoTWeld.LabelledPoints
import MoTWeld.PieceEnds
import MoTWeld.PieceList
import MoTWeld.WedgePoisson
import MoT.Sk16Join
import MoT.ItemsA

/-!
# The beads cut out of a thin cone by an independent curve form a thin wedge

`seamPoisson`: the components, with labels which are read off from the lengths and strips centered at the median, are a measurable sequence and a
Poisson collection. `seamLaw`: this sequence has the law of the wedge of Section 76.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Weld.Labelled

open MoT.Anc MoT.S16C3B

/-- The good curves: facts for all fields and all lists. -/
structure GoodCurve (γ : ℝ) (E : Curve → ℕ → Option (ℝ × Piece)) (c : Curve) : Prop where
  cut : ∀ h : PlaneField, IsSlitCut γ (h, fun _ => c) (Sk16.slitList γ h (E c))
  geo : ∀ (h : PlaneField) (d : CutData), IsSlitCut γ (h, fun _ => c) d → Sk16.SlitGeometry c d
  shore : ∀ (h : PlaneField) (d : CutData), IsSlitCut γ (h, fun _ => c) d → ∀ s, Shore d s
  ends : ∀ (h : PlaneField) (d : CutData), IsSlitCut γ (h, fun _ => c) d →
    (∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) ∧ {m | (d.out m).isSome}.Infinite

theorem ae_goodCurve {γ W : ℝ} (h : Rng γ W) {E : Curve → ℕ → Option (ℝ × Piece)}
    (hE : ∀ᵐ c ∂wpTrace (γ ^ 2) (W - 2) 0, ∀ h : PlaneField, IsSlitCut γ (h, fun _ => c) (Sk16.slitList γ h (E c))) :
    ∀ᵐ c ∂wpTrace (γ ^ 2) (W - 2) 0, GoodCurve γ E c := by
  have hk : 0 < γ ^ 2 := by have := h.1.1; positivity
  filter_upwards [hE, SlitPieces.curveEnds γ W h, S16C4.ae_clocked hk (by nlinarith [h.1.1, h.1.2]) h.2.1] with c h1 h2 ⟨⟨L, θ, K⟩, hc⟩
  exact ⟨h1, fun h d hd => K.geometry hc rfl hd, fun h d hd => S16C3B.shore K hc rfl hd, h2⟩

/-- **The Poisson collection of the cut cone**: there is a measurable choice of list, enumeration, medians and labels for which the labelled
beads are a Poisson collection with the intensity of the wedge. -/
theorem seamPoisson :
    ∀ (γ W : ℝ), Rng γ W → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (R : Measure Ω) (h : Ω → PlaneField)
    (c : Ω → Curve), ConeCurve γ W R h c → ∃ (d : Ω → CutData) (e : Ω → ℕ → ℕ) (τ l : Ω → ℕ → ℝ),
      let D : Ω → BeadSequence := fun ω n => (l ω n, slitBead γ ((d ω).piece (e ω n)) (h ω) (τ ω n))
      AEMeasurable D R ∧
        Lev.IsPoisson (fun ω => points₇₆ (D ω)) ((volume.restrict (Ioi 0)).prod (ENNReal.ofReal (γ / (2 * dr γ W)) •
          (beadMeasure γ (dr γ W)).map fun h => centerDiskAtMedian γ (chg γ quantumStrip Complex.exp h))) R ∧
        ∀ᵐ ω ∂(R), SeamSample γ (h ω, fun _ => c ω) (d ω) (e ω) (τ ω) (l ω) ∧ ∀ n, centeredStrip γ (D ω n).2.field := by
  intro γ W hR Ω _ R h c H
  have hp := H.prob
  set ν := wpTrace (γ ^ 2) (W - 2) 0 with hν
  have hνp : IsProbabilityMeasure ν := Sk16.outLaw_prob hR.1 hR.2.1
  have hk : 0 < γ ^ 2 := by have := hR.1.1; positivity
  obtain ⟨E, mE1, -, mE3, mE4, mE5, mE6, mE7⟩ := SlitPieces.measurableList γ ν hνp
    (S08S1.ae_onceDense hk (by nlinarith [hR.1.1, hR.1.2]) hR.2.1)
  -- the sample as one random variable
  have hq : AEMeasurable (fun ω => (h ω, c ω)) R :=
    (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)).comp_aemeasurable H.curve.1
  let dd : PlaneField × Curve → CutData := fun x => Sk16.slitList γ x.1 (E x.2)
  have hout : Measurable fun x => (dd x).out := mE6
  have hoq : AEMeasurable (fun ω => (dd (h ω, c ω)).out) R := hout.comp_aemeasurable hq
  -- facts about the curve
  have curve : ∀ {p : Curve → Prop}, (∀ᵐ c ∂ν, p c) → ∀ᵐ ω ∂(R), p (c ω) := fun {p} hpc => by
    have a := S08S1.ae_curve (μ := R.map h) hpc
    rw [← H.curve.2] at a
    exact ae_of_ae_map H.curve.1 (ae_of_ae_map S08S1.meas_curve.aemeasurable a)
  have G0 := ae_goodCurve hR mE7
  obtain ⟨G₁, g1, g2, g3⟩ := ae_iff_exists_measurableSet_conull G0
  let G : Set (PlaneField × Curve) := Prod.snd ⁻¹' G₁
  have hG : MeasurableSet G := measurable_snd g2
  have hGR : ∀ᵐ ω ∂(R), c ω ∈ G₁ := curve (measure_eq_zero_iff_ae_notMem.1 g3 |>.mono fun c hc => not_not.1 hc)
  have gc : ∀ x ∈ G, GoodCurve γ E x.2 := fun x hx => g1 _ hx
  -- the law of the cut
  have hcut := ((MoT.Items.item_1_5 γ W hR.1 hR.2.1).1.choose_spec.2 R h (fun ω _ => c ω) H.cone H.curve).1
  have hchain : ∀ᵐ ω ∂(R), coneCut γ (h ω, fun _ => c ω) = plainBeads γ (dd (h ω, c ω)).out := by
    filter_upwards [hGR] with ω hω
    have g := g1 _ hω
    exact (S13C0.coneCut_chain (h ω, fun _ => c ω) (g.geo _ _ (g.cut (h ω))).once).2 _ (g.cut (h ω))
  have hlaw : HasLawOn R (fun ω => plainBeads γ (dd (h ω, c ω)).out) (wedge γ W) :=
    ⟨hcut.1.congr hchain, by rw [← hcut.2]; exact Measure.map_congr (hchain.mono fun ω hω => hω.symm)⟩
  obtain ⟨hnice, hpois⟩ := transfer hR hoq hlaw
  have hmatch := (Sk16.j16_kernel γ W hR.1 hR.2.1 R h (fun ω _ => c ω) H.cone H.curve).2
  -- the choice
  refine ⟨fun ω => dd (h ω, c ω), fun ω => pick (dd (h ω, c ω)).out, fun ω n => cent γ (dd (h ω, c ω)).out (pick (dd (h ω, c ω)).out n),
    fun ω n => fac γ W * reads γ W (dd (h ω, c ω)).out (pick (dd (h ω, c ω)).out n), ?_⟩
  have hoc : ∀ x m, ((dd x).out m).isSome → (E x.2 m).isSome := fun x m hm => by simpa [dd, Sk16.slitList] using hm
  have hmeas := measurable_choice hR.1 W hG hout (h := Prod.fst) (fun m y => (mE3 m y).comp measurable_snd)
    (fun m s y hy => (mE4 m s y hy).comp measurable_snd) (fun x hx => ((gc x hx).ends x.1 _ ((gc x hx).cut x.1)).2)
    (fun x hx m hm => ((SlitPieces.piece_of ((gc x hx).cut x.1) hm).2 .left).1.1.2) (fun x _ m hm y hy => mE5 x.2 m y (hoc x m hm) hy)
    (fun x hx m hm s => ((SlitPieces.piece_of ((gc x hx).cut x.1) hm).2 s).2.2.2.2.1)
    fun x hx m hm => field_of ((gc x hx).cut x.1) hm
  have hD : AEMeasurable (fun ω => choice γ W (dd (h ω, c ω)) (h ω)) R := by
    refine (hmeas.comp_aemeasurable hq).congr ?_
    filter_upwards [hGR] with ω hω
    exact ite_eq_left (show (h ω, c ω) ∈ G from hω)
  refine ⟨hD, ?_, ?_⟩
  · have hc : ∀ᵐ ω ∂(R), points₇₆ (choice γ W (dd (h ω, c ω)) (h ω)) = config γ W (dd (h ω, c ω)).out := by
      filter_upwards [hGR] with ω hω
      have g := g1 _ hω
      exact points_choice (g.cut (h ω)) (g.ends _ _ (g.cut (h ω))).2
    refine POIA.isPoisson_of_identDistrib hpois ⟨(measurable_config hR.1 W).comp_aemeasurable hoq, measurable_points.comp_aemeasurable hD, ?_⟩
    exact Measure.map_congr (hc.mono fun ω hω => hω.symm)
  · filter_upwards [hGR, hnice, hmatch] with ω hω ⟨r, N, S⟩ M
    have g := g1 _ hω
    have hd := g.cut (h ω)
    have he := g.ends _ _ hd
    exact ⟨seamSample hR hd (g.geo _ _ hd) (slitLengths (g.shore _ _ hd) (N.clock.congr N.len S)) (M.2 _ hd).shores he.1 he.2 N S,
      centered hd he.2 N S⟩

/-- **The cut cone is a thin wedge**: the seam sample exists, measurably, and its labelled beads have the law of the wedge of weight `W`. -/
theorem seamLaw :
    ∀ (γ W : ℝ), Rng γ W → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (R : Measure Ω) (h : Ω → PlaneField) (c : Ω → Curve),
    ConeCurve γ W R h c → ∃ (d : Ω → CutData) (e : Ω → ℕ → ℕ) (τ l : Ω → ℕ → ℝ),
      let D : Ω → BeadSequence := fun ω n => (l ω n, slitBead γ ((d ω).piece (e ω n)) (h ω) (τ ω n))
      AEMeasurable D R ∧ quantumWedge γ W (R.map D) ∧
        ∀ᵐ ω ∂(R), SeamSample γ (h ω, fun _ => c ω) (d ω) (e ω) (τ ω) (l ω) ∧ ∀ n, centeredStrip γ (D ω n).2.field := by
  intro γ W hr Ω _ R h c H
  obtain ⟨d, e, τ, l, h1, h2, h3⟩ := seamPoisson γ W hr Ω _ R h c H
  refine ⟨d, e, τ, l, h1, ?_, h3⟩
  have hp := H.prob
  refine (WedgePoisson.wedgePoisson γ W _ hr).2 ⟨⟨by rw [Measure.map_apply_of_aemeasurable h1 MeasurableSet.univ, preimage_univ, measure_univ]⟩, _, ((Disk.diskLaw γ W hr).2.2.2 _).2 rfl, ?_, ?_⟩
  · have hm : MeasurableSet {D : BeadSequence | Function.Injective (fun n => (D n).1) ∧ ∀ n, 0 < (D n).1} := by
      have m : ∀ n, Measurable fun D : BeadSequence => (D n).1 := fun n => (measurable_pi_apply n).fst
      have e1 : {D : BeadSequence | Function.Injective fun n => (D n).1} = ⋂ n, ⋂ k, {D | (D n).1 = (D k).1 → n = k} := by
        ext D; simp [Function.Injective]
      refine MeasurableSet.inter ?_ ?_
      · change MeasurableSet {D : BeadSequence | Function.Injective fun n => (D n).1}
        rw [e1]
        refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => ?_
        by_cases hnk : n = k
        · simp [hnk]
        · have e2 : {D : BeadSequence | (D n).1 = (D k).1 → n = k} = {D | (D n).1 = (D k).1}ᶜ := by
            ext D; simp [hnk]
          rw [e2]
          exact (measurableSet_eq_fun (m n) (m k)).compl
      · change MeasurableSet {D : BeadSequence | ∀ n, 0 < (D n).1}
        rw [ofPred_forall]
        exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (m n)
    rw [ae_map_iff h1 hm]
    filter_upwards [h3] with ω S
    exact ⟨label_inj S.1, S.1.label⟩
  · exact isPoisson_map_law h1 measurable_points h2

end MoT.Weld.Labelled
