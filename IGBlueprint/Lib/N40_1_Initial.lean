import IGBlueprint.Switches
import IGBlueprint.Lib.N40_1_HeadChart
import IGBlueprint.Lib.N40_1_StartGiven
import IGBlueprint.Lib.N42_1GeomCarrier
import IGBlueprint.Lib.N42_1TurnField
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N1_1LiftTail
import IGBlueprint.Lib.N30_2Trace

/-! The first turn: the empty replacement list tracks the launched curve, since every initial
time interval of the path of a simple stage contains an interior point. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-- Every initial time interval of the mapped path of a simple stage meets `half`. -/
theorem exists_interior_map {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hl : 0 < a.life) (hs : SimpleStage a) {f : Sph → Sph} (hf : Continuous f)
    (hm : MapsTo f half half) (hf0 : f (pt 0) ∉ half) {t : ℝ} (ht : 0 < t) :
    ∃ r ∈ Ioo (0:ℝ) t, (a.path.map f).run r ∈ half := by
  set c := a.path with hc
  have hc0 : c.run 0 = pt 0 := by
    have h := N4_3Start.path_start hg
    simpa [Curve.start, realPt] using h
  set p : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = (f ∘ c.run) u
    with hpdef
  have hp : ∀ u : unitInterval, p u = f (c.run u) := fun u =>
    N1_2.ofFun_spec (hf.comp_continuousOn (N1_2.continuousOn_run c)) u
  have hL : 0 < Curve.clock p 1 := by
    obtain ⟨s, hs', hh⟩ := N4_6ClockAlive.exists_interior_clock hg hW h0 hl hs (u := 0) (t := 1/2)
      le_rfl (by norm_num) (by norm_num)
    have hsI : s ∈ unitInterval := ⟨hs'.1.le, by linarith [hs'.2]⟩
    rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have hs0 : Curve.clock p 0 = Curve.clock p ⟨s, hsI⟩ := by
        have h1 := N4_3Rep.clock_mono p (show (⟨s, hsI⟩ : unitInterval) ≤ 1 from hsI.2)
        rw [← h] at h1
        rw [N4_3Rep.clock_zero]
        exact le_antisymm (N4_3Rep.clock_nonneg _ _) h1
      have he := N4_3Rep.eq_of_clock_eq p (show (0 : unitInterval) ≤ ⟨s, hsI⟩ from hsI.1) hs0
      rw [hp, hp] at he
      change f (c.run 0) = f (c.run s) at he
      rw [hc0] at he
      exact hf0 (he ▸ hm hh)
  have hrep : (c.map f).rep = N4_3Rep.q p hL := N1_1.rep_ofRaw hL
  have hopen : IsOpen {u : unitInterval | (N4_3Rep.Phi p u : ℝ) < t} :=
    isOpen_lt (continuous_subtype_val.comp (N4_3Rep.Phi_continuous p)) continuous_const
  have h00 : (0 : unitInterval) ∈ {u : unitInterval | (N4_3Rep.Phi p u : ℝ) < t} := by
    rw [mem_setOf_eq, N4_3Rep.Phi_zero p hL]
    exact ht
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h00
  obtain ⟨s, hs', hh⟩ := N4_6ClockAlive.exists_interior_clock hg hW h0 hl hs (u := 0)
    (t := min δ (1/2)) le_rfl (lt_min hδ (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  have hsI : s ∈ unitInterval := ⟨hs'.1.le, by linarith [hs'.2, min_le_right δ (1/2 : ℝ)]⟩
  have hst : (N4_3Rep.Phi p ⟨s, hsI⟩ : ℝ) < t := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |s - 0| < δ
    rw [sub_zero, abs_of_pos hs'.1]
    exact hs'.2.trans_le (min_le_left _ _))
  have hrun : (c.map f).run (N4_3Rep.Phi p ⟨s, hsI⟩) = f (c.run s) := by
    rw [N1_1.run_mk _ (N4_3Rep.Phi p _).2, hrep, Subtype.coe_eta, N4_3Rep.q_Phi p hL]
    exact hp _
  have hin : (c.map f).run (N4_3Rep.Phi p ⟨s, hsI⟩) ∈ half := hrun ▸ hm hh
  refine ⟨N4_3Rep.Phi p ⟨s, hsI⟩, ⟨?_, hst⟩, hin⟩
  refine lt_of_le_of_ne (N4_3Rep.Phi p _).2.1 fun h => hf0 ?_
  rw [← h] at hin
  have h0' : (c.map f).run 0 = f (pt 0) := by
    have e : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have e0 : (⟨0, e⟩ : unitInterval) = N4_3Rep.Phi p 0 := by
      rw [N4_3Rep.Phi_zero p hL]
      rfl
    rw [N1_1.run_mk _ e, hrep, e0, N4_3Rep.q_Phi p hL, hp]
    change f (c.run 0) = _
    rw [hc0]
  rwa [h0'] at hin

theorem Initial (k x α : ℝ) (b : Steps) (A : Set ℝ) (D : ChordDictionary)
    (hk : flowing k) (hb : b.valid) (ha : A.Countable) (hw : A ⊆ Ioo α (α+π))
    (hd : D.valid A) (θ : ℝ) (hθ : θ ∈ A) :
    ∀ᵐ h ∂b.law, let c := SwitchState.start k b x h
    let R := fun (p : List Switch) (θ : ℝ) =>
      let d := c.run k p
      d.runs k θ → ∀ t ∈ Ioo (0:ℝ) 1,
      ∃ v : List Switch, (∀ i ∈ v, i ∈ D.letters A) ∧ (∀ a j b, v = a ++ j::b → (c.run k a).available k j) ∧
        let e := c.run k v
        let a := ((d.strand k θ).path.map d.chart)
        let b' := ((e.strand k θ).path.map e.chart)
        e.runs k θ ∧ ∃ r ∈ Ioo (0:ℝ) t, ∃ s ∈ Ioo (0:ℝ) 1,
          a.run r ∈ half ∧ a.part r 1 = b'.part s 1 ∧
          d.past.realTrace ∪ (a.part 0 r).realTrace =
            e.past.realTrace ∪ (b'.part 0 s).realTrace
    R [] θ := by
  let W : Word := (b.word k x 0).more (-((θ-0)*chi k/lam k)) ((θ-0)*chi k/lam k)
  have hgood : ∀ᵐ h ∂b.law, W.ready → N42_1GeomCarrier.Good k
      (W, sampleStage (k, W, shift (SwitchState.start k b x h).h (θ*chi k))) := by
    by_cases hr : W.ready
    swap
    · exact ae_of_all _ fun _ h => absurd h hr
    have hG1 : (fun h => (SwitchState.start k b x h).h) =
        InteractingSLE.Exist.flowField x (0*chi k) := by
      funext h
      change pullAdd hWin (fun z => z+x) (fun _ => 0) h = _
      rw [N42_1Translation.pullAdd_translate]
      change _ = InteractingSLE.Exist.flowField x (0*chi k) h
      rw [zero_mul]
    have hlaw1 : b.law.map (InteractingSLE.Exist.flowField x (0*chi k)) =
        (b.word k x 0).field k := N42_1WordField.word_flow_field_law hb hk.1 x 0
    have hm1 : AEMeasurable (fun h => (SwitchState.start k b x h).h) b.law := by
      change AEMeasurable (fun h => pullAdd hWin (fun z => z+(x:ℂ)) (fun _ => 0) h) b.law
      exact (N7_3Base.measurable_translate_field.comp measurable_prodMk_left).aemeasurable
    have hm2 : Measurable fun g : HField => shift g (θ*chi k) :=
      N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
    have hlaw : b.law.map (fun h => shift (SwitchState.start k b x h).h (θ*chi k)) =
        W.field k := by
      have hf : W.field k = ((b.word k x 0).field k).map (fun h => shift h ((θ-0)*chi k)) :=
        N42_1TurnField.field_turn hk.1 (b.word k x 0) 0 θ
      rw [hf, sub_zero, ← hlaw1, ← hG1,
        AEMeasurable.map_map_of_aemeasurable hm2.aemeasurable hm1]
      rfl
    have hs := N42_1GeomCarrier.ae_sample_good hk hr
    rw [← hlaw] at hs
    exact (ae_of_ae_map (hm2.comp_aemeasurable hm1) hs).mono fun h hh _ => hh
  filter_upwards [hgood] with h hh
  intro c R
  intro hruns t ht
  have hready : W.ready := hruns.2
  obtain ⟨hreg, hlife, -, hsimple, -⟩ := N42_1GeomCarrier.good_spec (hh hready)
  have hchart := HeadChart k x b h
  have hf0 : c.chart (pt 0) ∉ half := by
    change pt (0+(x:ℂ)) ∉ half
    rintro ⟨z, hz, he⟩
    have e : z = 0+(x:ℂ) := OnePoint.coe_injective he
    rw [e] at hz
    change 0 < (0+(x:ℂ)).im at hz
    simp at hz
  obtain ⟨r, hr, hin⟩ := exists_interior_map (a := c.strand k θ) hreg.2.1 hreg.1.1 hreg.2.2.1
    hlife hsimple (f := c.chart) (N30_2Trace.continuous_translate _) hchart.2.1 hf0 ht.1
  exact ⟨[], by simp, fun a j b' e => by simp at e, hruns, r, hr, r,
    ⟨hr.1, hr.2.trans ht.2⟩, hin, rfl, rfl⟩

#print axioms Initial

end IGBlueprint.Lib.N40_1
