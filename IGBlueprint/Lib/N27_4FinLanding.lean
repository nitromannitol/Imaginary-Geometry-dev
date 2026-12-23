import IGBlueprint.Lib.N27_4FinRead
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 27.4: the reading at a landing

The field of the pocket seen from a landing is the active field of the strand, so the strong Markov
property at landings gives the local law (`Site.land`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar)

theorem active_pocket {w : Word} {b : Stage} (hb : Reg w b) {r : ℝ≥0} (hr : (r : ℝ≥0∞) ≤ b.life) {W : ℂ → ℂ}
    {α : ℂ → ℝ} (hP : Plate W α) (k : ℝ) (F : HField) :
    b.active k (coordField hWin W α (chi k) F) r =
      coordField hWin (W ∘ zipMap b r) (fun z => α (zipMap b r z) + zipArg b r z) (chi k) F := by
  obtain ⟨-, u1, u2, u3⟩ := hb.unzip hr
  have hα : ContinuousOn (fun z => -chi k * α z) (points hWin) := continuousOn_const.mul hP.lift.1
  have hz : ContinuousOn (fun z => chi k * (QuantumZipper.logDerivFwd b.toDrive.realDriver r (b.unzip r z)).im)
      (points hWin) := by
    refine ((continuousOn_const (c := -chi k)).mul (zip_lift hb hr).1).congr fun z _ => ?_
    show _ = -chi k * -_
    rw [neg_mul_neg]
  unfold Stage.active coordField
  rw [N4_6FieldCompose.pullAdd_comp hP.hol hP.inj hP.up hα u1 u3 u2 hz]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz' => ?_) fun z hz' => ?_
  · show W (b.unzip r z) = W (zipMap b r z)
    rw [zip_eq hb hr hz']
  · show _ = -chi k * (α (zipMap b r z) + -_)
    rw [zip_eq hb hr hz']
    ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℝ} {e : Side} {m θ xb : ℝ} {V : Set ℂ} {T : HField}
    {h : Ω → HField} {f g : Ω → Passage} {Γ Δ Γ' Δ' : Ω → ℝ≥0 → ℂ} {τ σ : Ω → ℝ → ℝ≥0} {W : Ω → ℂ → ℂ}
    {α : Ω → ℂ → ℝ} {s₀ t₀ : Ω → ℝ≥0} {a : Ω → Stage} {ρ : Ω → ℝ≥0 → ℝ≥0}

/-- The time of the landing. -/
def landAt (a : Ω → Stage) (q : ℝ≥0) (ω : Ω) : ℝ≥0 := nextReal (a ω).η q

/-- The strand after a landing. -/
def laterOf (b : Stage) (r : ℝ≥0) : Stage := by
  classical
  exact if h : ∃ c, Later b r c then Classical.choose h else default

theorem laterOf_spec {b : Stage} {r : ℝ≥0} (h : ∃ c, Later b r c) : Later b r (laterOf b r) := by
  unfold laterOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem Site.land (H : Site μ k e m θ xb V T h f g Γ Δ Γ' Δ' τ σ W α s₀ t₀ a ρ) (hk : flowing k)
    (hm : -2 < m) (q : ℝ≥0) :
    Reading μ k e m θ xb T h Γ Δ s₀ t₀ {ω | Lands e.opp q (a ω).η}
      (fun ω => W ω ∘ zipMap (a ω) (landAt a q ω))
      (fun ω z => α ω (zipMap (a ω) (landAt a q ω) z) + zipArg (a ω) (landAt a q ω) z)
      (fun ω => ((a ω).liftedFuture (landAt a q ω), (a ω).active k (pfield k θ T h W α ω) (landAt a q ω)))
      (fun ω => laterOf (a ω) (landAt a q ω)) fun ω s => ρ ω (landAt a q ω + s) := by
  have hst := H.strand hk hm
  have ma : AEMeasurable a μ := by
    have h1 := measurable_fst.comp_aemeasurable H.pair
    exact h1
  have mF : AEMeasurable (pfield k θ T h W α) μ := by
    have h1 := measurable_snd.comp_aemeasurable H.pair
    exact h1
  have mη : ∀ t, AEMeasurable (fun ω => (a ω).η t) μ := fun t => (IGBlueprint.Lib.PathMeasurable.measurable_eta_at t).comp_aemeasurable ma
  have cη : ∀ᵐ ω ∂μ, Continuous (a ω).η := hst.mono fun ω h1 => h1.1.reg.cont
  have mr : AEMeasurable (landAt a q) μ := meas_nextReal mη cη q
  have hlife : ∀ᵐ ω ∂μ, ((landAt a q ω : ℝ≥0) : ℝ≥0∞) ≤ (a ω).life := hst.mono fun ω h1 => by
    rw [h1.2]; exact le_top
  have hok := hst.mono fun _ h1 => h1.1
  have hfut : ∀ᵐ ω ∂μ, ∀ t, (a ω).landingEnd (Word.one e.opp 0 m) e.opp m t → ∃ b, Later (a ω) t b :=
    H.full _ (landing_futures hk.1 hm e.opp)
  refine ⟨null_lands mη cη _ _, fun z hz => ?_, meas_active ma hok mr mF, ?_, fun c hc S hS => ?_, ?_, ?_⟩
  · refine (eval_H H.coord (H.plate.mono fun ω h1 => h1.hol.continuousOn) (meas_unzip ma hok mr hz) ?_).congr ?_
    · filter_upwards [hok, hlife] with ω h1 h2 using (h1.reg.unzip h2).2.2.1 hz
    · filter_upwards [hok, hlife] with ω h1 h2
      show W ω _ = W ω (zipMap _ _ z)
      rw [zip_eq h1.reg h2 hz]
  · filter_upwards [hok, hlife, H.plate] with ω h1 h2 h3 h4
    have h5 : 0 < landAt a q ω := bot_le.trans_lt h4.1
    exact h3.comp (zip_plate h1.reg h5 h2)
  · filter_upwards [H.full _ (landing_read hk.1 hm e.opp hS hc).2, hst] with ω h1 h2 h3
    exact h1 _ (lands_end h2.1.reg.cont h2.2 h3)
  · filter_upwards [hok, hlife, H.plate] with ω h1 h2 h3 _
    exact active_pocket h1.reg h2 h3 k _
  · filter_upwards [H.scene, hst, hfut] with ω h1 h2 h3 h4 h5 h6
    have h7 := laterOf_spec (h3 _ (lands_end h2.1.reg.cont h2.2 h4))
    have h8 : 0 < landAt a q ω := bot_le.trans_lt h4.1
    obtain ⟨s₁, h9⟩ := (h1 h5 h6).view h8 (lands_record h2.1.reg.cont h4).1 h7
    exact ⟨h7.gen, h7.path, s₁, _, h9⟩

end IGBlueprint.Lib.N27_4Fin
