import IGBlueprint.Lib.N27_1FrozenRead
import IGBlueprint.Lib.N27_1RayStepOn
import IGBlueprint.Lib.N27_1ChartCond

/-! Node 27.1 (board draft, igc-c2): **`hφ` at the radial-clock cap stops.**

`ray_cap_step_on` needs the cap reading `readOn` to be a.e.-measurable under the stop-data law
of the stop. For the cap stops `RadCap.capSeq σ0 A o N n` this is proved here (`hφ_capSeq`) from:
* the cap rule `RadCap.CapRule` (the stops' own premise);
* `FieldRule`: on the cap event the middle cap avoids the opening's point, the plane chart
  through the opening maps it into the exit window `U`, and the window term is continuous on it;
* pointwise measurable opening data (map, window term, inverse) and a measurable cap length;
* `ExitPassive.CandidateRep` (to reach the stop-data law, `CodedAE.ae_stopData_pred`).

The clock is `κ = capSeq (n+1) − capSeq n`, which is measurable (`RadCap.chainStop_capSeq`). On
the cap event it is the frozen ray's exit clock (`RadCap.ae_capSeq`). `capGood_step` gives
`ReadOnAE.CapGood` at a cap stop of a frozen exit ray from the generated ray (`FrozenRead`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapHPhi

/-- The middle-cap field conditions on the cap event: the middle cap avoids the opening's
point, the plane chart through the opening maps it into the exit window, and the window term is
continuous on it. Holomorphy, injectivity and the continuity of the additive term then follow at
the stops of generated rays (`ChartCond.chart_conditions`). -/
def FieldRule (o : ℝ × PlaneRay → Opening) (N : Nest) (p : Seed) (U : Window)
    (A : Set (ℝ × PlaneRay)) : Prop :=
  ∀ x ∈ A, RadCap.Reg x → (∀ w ∈ points N.middle.inside, 0 < w.im ∧ w ≠ (o x).z) ∧
    MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (points N.middle.inside) (points U) ∧
    ContinuousOn ((o x).windowTerm N p.q p.b) (points N.middle.inside)

/-- **`CapGood` at a cap stop of a frozen exit ray.** -/
theorem capGood_step {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc)
    {o : ℝ × PlaneRay → Opening} {N : Nest} {p : Seed} {U V : Window} {A : Set (ℝ × PlaneRay)}
    (hrule : RadCap.CapRule o N p.ρ V A) (hfr : FieldRule o N p U A) (hN : N.inner.valid)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {σ : PlaneRay → ℝ} {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X)
    (hσ : σ (e.exitRay V) ≤ e.exitTime V) (hA : RadStop.frz σ (e.exitRay V) ∈ A)
    {κ : (ℝ × PlaneRay) × ExitPair U → ℝ≥0} (h : Fld U)
    (hclock : κ (RadStop.frz σ (e.exitRay V), (e.exitRay V, h)) =
      (o (RadStop.frz σ (e.exitRay V))).exitClock N ((e.exitRay V).inward (σ (e.exitRay V)))) :
    ReadOnAE.CapGood Gc N p o κ (RadStop.frz σ (e.exitRay V), (e.exitRay V, h)) := by
  set x := RadStop.frz σ (e.exitRay V) with hx
  have hxs : x.1 = σ (e.exitRay V) := rfl
  have hx2 : x.2 = e.absolute (σ (e.exitRay V)) := by
    show (e.exitRay V).absolute (σ (e.exitRay V)) = e.absolute (σ (e.exitRay V))
    exact Galmarino.absolute_absolute_of_le hσ
  obtain ⟨hz, hzN, hoa, hmaps⟩ := hrule x hA ⟨e, hg, RadStop.good_cont (RadCap.good_of_generated hg hX), hx2⟩
  obtain ⟨haway, hmapsU, hwt⟩ := hfr x hA ⟨e, hg, RadStop.good_cont (RadCap.good_of_generated hg hX), hx2⟩
  have hinv : x.2.inv x.1 = e.inv (σ (e.exitRay V)) := by
    rw [hx2, hxs, StopAgree.inv_absolute le_rfl]
  have h0 : (e.inward (σ (e.exitRay V))).tip 0 = cis (o x).a.w := by
    rw [CapExit.inward_tip_zero hg (σ (e.exitRay V)) p.ρ, hoa, hx2, hxs,
      ExitChainStep.lifted_absolute le_rfl]
  have hmaps' : MapsTo (localCoord (e.inv (σ (e.exitRay V))) ∘ (o x).f)
      (closure (points N.inner.inside)) (points V) := by
    rw [← hinv]
    exact hmaps
  have hT := ExitChainStep.cap_exit_le_exitTime_of_le hg (o x) hz N hN hV0 hb h0 hmaps' hσ
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg (σ (e.exitRay V))
  have hmem := CapExit.exit_mem (o x) hz N hN hv hl hW h0 hzN
  rw [hinv] at hmapsU
  obtain ⟨hdiff, hinj, hterm⟩ := ChartCond.chart_conditions
    (N24_5Ray.atTip_of_generated hg (σ (e.exitRay V))).1 (o x) hz haway p hwt
  have hcont : e ∈ N20_0.planeCont := RadStop.good_cont (RadCap.good_of_generated hg hX)
  exact FrozenRead.capGood_absolute (z := (x, (e.exitRay V, h))) (T := e.exitTime V) hGc hN hg
    hcont rfl hσ hclock hz h0 hmem hT haway hdiff hinj hmapsU hterm

/-- **`hφ` of `ray_cap_step_on` at the radial-clock cap stops.** -/
theorem hφ_capSeq {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (hrep : ExitPassive.CandidateRep p m V U)
    {o : ℝ × PlaneRay → Opening} {N : Nest} {A : Set (ℝ × PlaneRay)}
    (hrule : RadCap.CapRule o N p.ρ V A) (hfr : FieldRule o N p U A) (hN : N.inner.valid)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    (hAm : MeasurableSet A) (hinv : Measurable fun z : (ℝ × PlaneRay) × ℂ => (o z.1).inv z.2)
    (hlen : Measurable (RadCap.capLen o N))
    (hOf : ∀ w ∈ points N.middle.inside, Measurable fun x => (o x).f w)
    (hOw : ∀ w ∈ points N.middle.inside, Measurable fun x => (o x).windowTerm N p.q p.b w)
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) (n : ℕ)
    (c0 : Curve × Fld N.middle.inside) :
    AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U => readOn A o N p c0 z.1 z.2)
      ((exitJoint p m V U).map fun y => (stopData (RadCap.capSeq σ0 A o N n) y, id y)) := by
  obtain ⟨Gc, hGcm, hGc⟩ := FieldRead.exists_prefixChartRead
  have hτm := (RadCap.chainStop_capSeq hp hrep hrule hN hV0 hb hAm hinv hlen hσ0 h0 n).meas
  have hτ'm := (RadCap.chainStop_capSeq hp hrep hrule hN hV0 hb hAm hinv hlen hσ0 h0 (n + 1)).meas
  let κ : (ℝ × PlaneRay) × ExitPair U → ℝ≥0 := fun z =>
    (CodedAE.τG (RadCap.capSeq σ0 A o N (n + 1)) z.2.1 -
      CodedAE.τG (RadCap.capSeq σ0 A o N n) z.2.1).toNNReal
  have hκ : Measurable κ :=
    (((CodedAE.measurable_τG hτ'm).comp measurable_snd.fst).sub
      ((CodedAE.measurable_τG hτm).comp measurable_snd.fst)).real_toNNReal
  have hJ1 := ae_of_ae_map measurable_fst.aemeasurable (RayMarginal.ae_marginal_generated hp hrep)
  have hJ2 := ae_of_ae_map measurable_fst.aemeasurable
    (RadCap.ae_capSeq hp hrep hrule hN hV0 hb h0)
  have hC : ∀ᵐ y ∂exitJoint p m V U, stopData (RadCap.capSeq σ0 A o N n) y ∈ A →
      ReadOnAE.CapGood Gc N p o κ (stopData (RadCap.capSeq σ0 A o N n) y, y) := by
    filter_upwards [hJ1, hJ2] with y hy1 hy2 hyA
    obtain ⟨e, hg, hX, hye⟩ := hy1
    obtain ⟨hle, _, hcap⟩ := hy2 n
    obtain ⟨_, hnext⟩ := hcap hyA
    rcases y with ⟨a, h⟩
    dsimp only at hye hle hnext hyA ⊢
    subst hye
    rw [ExitChainAE.exitTime_exitRay hg hV0 hb] at hle
    have hcE : e.exitRay V ∈ N20_0.planeCont :=
      CodedAE.cont_absolute (RadStop.good_cont (RadCap.good_of_generated hg hX)) (e.exitTime V)
    have hgood : e.exitRay V ∈ N24_5.Good := ⟨hcE.1.1, hcE.1.2, hcE.2⟩
    refine capGood_step hGc hrule hfr hN hV0 hb hg hX hle hyA h ?_
    show (CodedAE.τG (RadCap.capSeq σ0 A o N (n + 1)) (e.exitRay V) -
      CodedAE.τG (RadCap.capSeq σ0 A o N n) (e.exitRay V)).toNNReal = _
    rw [show CodedAE.τG (RadCap.capSeq σ0 A o N (n + 1)) (e.exitRay V) =
        RadCap.capSeq σ0 A o N (n + 1) (e.exitRay V) from if_pos hgood,
      show CodedAE.τG (RadCap.capSeq σ0 A o N n) (e.exitRay V) =
        RadCap.capSeq σ0 A o N n (e.exitRay V) from if_pos hgood,
      hnext, add_sub_cancel_left, Real.toNNReal_coe]
  exact ReadOnAE.aemeasurable_readOn hAm c0 hGcm hOf hOw hinv hκ
    (CodedAE.ae_stopData_pred hrep hτm
      (C := fun z => z.1 ∈ A → ReadOnAE.CapGood Gc N p o κ z) hC)

end CapHPhi

end IGBlueprint.Lib.N27_1
