import IGBlueprint.Lib.N42_1LaunchSpec
import IGBlueprint.Lib.N42_1AdvanceField
import IGBlueprint.Lib.N42_1Iteration
import IGBlueprint.Lib.AeFactor

/-! Take the full Borel launch event through the actual prior-record
conditional field law. The event is evaluated only at the current
ready instruction, with the actual angle shift. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1LaunchMix
open N42_1OutwardCode N42_1RecordUpdate N42_1EventRead N42_1RecordAgreement
open N42_1LaunchCarrier N42_1LaunchSpec N42_1FlowAdvance N42_1AdvanceField
open N42_1Iteration

/-- Sample on the new turned normalization, using the old normalized
field supplied by the preceding conditional law. -/
def turnedSample (k : ℝ) (i : BoundaryTurn) (p : RecordCode×HField) : Stage :=
  sampleStage (k,turnWord k i p.1,shift p.2 ((i.θ-p.1.2.2.1)*chi k))

theorem measurable_turnedSample (k : ℝ) (i : BoundaryTurn) : Measurable (turnedSample k i) :=
  N42_1Sampler.sampler_sampleStage.1.comp (measurable_const.prodMk
    (((measurable_turnWord k i).comp measurable_fst).prodMk
      (N25_2.measurable_shiftMap.comp (measurable_snd.prodMk
        ((measurable_const.sub measurable_fst.snd.snd.fst).mul_const (chi k))))))

def launchSafe (k : ℝ) (u : BoundaryPlan) (p : RecordCode×HField) : Prop :=
  ∀ i,u[p.1.2.1]?=some i→ready (turnWord k i p.1)→carrier k i (p.1,turnedSample k i p)

theorem measurableSet_launchSafe (k : ℝ) (u : BoundaryPlan) :
    MeasurableSet {p : RecordCode×HField | launchSafe k u p} := by
  have h : ∀ (n : ℕ),MeasurableSet {p : RecordCode×HField |
      ∀ i,u[n]?=some i→ready (turnWord k i p.1)→carrier k i (p.1,turnedSample k i p)} := by
    intro n
    cases hi : u[n]? with
    | none => simp
    | some i =>
      have he : {p : RecordCode×HField | ∀ j,some i=some j→
          ready (turnWord k j p.1)→carrier k j (p.1,turnedSample k j p)} =
          {p | ¬ready (turnWord k i p.1)} ∪ {p | carrier k i (p.1,turnedSample k i p)} := by
        ext p
        simp only [mem_setOf_eq,Option.some.injEq,mem_union]
        constructor
        · intro h
          by_cases hr : ready (turnWord k i p.1)
          · exact Or.inr (h i rfl hr)
          · exact Or.inl hr
        · rintro (h|h) j heq hr
          · subst j;exact False.elim (h hr)
          · subst j;exact h
      rw [he]
      exact (((measurable_turnWord k i).comp measurable_fst) measurableSet_ready).compl.union
        ((measurable_fst.prodMk (measurable_turnedSample k i)) (measurableSet_carrier k i))
  have he : {p : RecordCode×HField | launchSafe k u p} =
      ⋃ n : ℕ,{p : RecordCode×HField | p.1.2.1=n} ∩
        {p | ∀ i,u[n]?=some i→ready (turnWord k i p.1)→carrier k i (p.1,turnedSample k i p)} := by
    ext p
    simp only [launchSafe,mem_setOf_eq,mem_iUnion,mem_inter_iff]
    constructor
    · exact fun h=>⟨p.1.2.1,rfl,h⟩
    · rintro ⟨n,hn,h⟩
      simpa only [hn] using h
  rw [he]
  exact MeasurableSet.iUnion fun n=>(measurableSet_eq_fun measurable_fst.snd.fst measurable_const).inter (h n)

/-- The active conditional word law gives jointly safe current
launches, for the actual old physical geometry. -/
theorem ae_launchSafe {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hu : u.valid) (hperm : b.permits k u) {P : Measure HField} [IsFiniteMeasure P]
    {R : HField→RecordCode} {G : HField→HField} (hR : Measurable R) (hG : Measurable G)
    (hGiven : Given P R G (fun r=>(decodeWord r.2.2.2.2.1).field k))
    {f : HField→Outward}
    (hGeom : ∀ᵐ g∂P,Matches (R g) (f g) ∧ Geometry k b u (f g) ∧ (f g).state.done=false) :
    ∀ᵐ g∂P,launchSafe k u (R g,G g) := by
  letI : StandardBorelSpace RecordCode := standardBorelSpace_record
  have hRgood : ∀ᵐ r∂P.map R,∃ c : Outward,Matches r c ∧ Geometry k b u c ∧ c.state.done=false :=
    AeFactor.ae_map_of_ae hR (hGeom.mono fun g hg=>⟨f g,hg⟩)
  obtain ⟨κ,hκ,hκe,hPair⟩ := N1_1.map_pair_eq_compProd hGiven
  letI := hκ
  have hSafe : ∀ᵐ p∂(P.map R) ⊗ₘ κ,launchSafe k u p := by
    apply (Measure.ae_compProd_iff (measurableSet_launchSafe k u)).2
    filter_upwards [hRgood,hκe] with r ⟨c,hr,hc,hlive⟩ hκr
    have hp : κ r=(previous r).2.1.field k := hκr
    rw [hp]
    cases hi : u[r.2.1]? with
    | none => exact ae_of_all _ fun g i h=>by simpa [hi] using h
    | some i =>
      have hiu : i∈u := List.mem_of_getElem? hi
      by_cases hready : ready (turnWord k i r)
      · have hor := N42_1Angle.turn_ordered (hc.live hlive).2.2.2.1
          ((i.θ-c.state.last)*chi k/lam k)
        have hOrd : (turnWord k i r).ordered := by rw [turn_matches (k:=k) (i:=i) hr];exact hor
        have hw := (ready_eq hOrd).1 hready
        have hs := ae_carrier hk hperm hiu hc hlive hr hw
        let T (g : HField) := shift g ((i.θ-r.2.2.1)*chi k)
        have hT : Measurable T := N25_2.measurable_add_fld _
        have hmap : ((previous r).2.1.field k).map T=(turnWord k i r).field k := turned_field_map hk.1 i r
        rw [←hmap] at hs
        filter_upwards [ae_of_ae_map hT.aemeasurable hs] with g hg j hj _
        have hij : i=j := Option.some.inj (hi.symm.trans hj)
        subst j
        exact hg
      · exact ae_of_all _ fun g j hj hjr=>by
          have hij : i=j := Option.some.inj (hi.symm.trans hj)
          subst j
          exact (hready hjr).elim
  rw [←hPair] at hSafe
  exact ae_of_ae_map (hR.prodMk hG).aemeasurable hSafe

end IGBlueprint.Lib.N42_1LaunchMix

#print axioms IGBlueprint.Lib.N42_1LaunchMix.measurableSet_launchSafe
#print axioms IGBlueprint.Lib.N42_1LaunchMix.ae_launchSafe
