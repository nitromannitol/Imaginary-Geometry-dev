import IGBlueprint.Lib.N27_5SampleLiveLog
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N27_5Deck
import IGBlueprint.Arrivals

/-! A live marked clock reads the entire actual closed history. The
early endpoint is part of that history even when no finite time
parametrizes the endpoint. This bridges a local passage to a compact
exit, its absolute stopped record and the actual conditional field. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_5LiveHistory
open N27_5LivePath N27_5MarkedLogLaw N27_5SampleLiveLog N29_1 N22_1

/-- Coherence through every earlier clock and regularity of every
actual stopped observation. -/
def LiveHistoryGood (U : Window) (γ : Ray) : Prop :=
  ∀ s,Ray.live U γ s →
    Continuous (Ray.atClock U γ s).η ∧
    Tendsto (Ray.atClock U γ s).η atBot (𝓝 0) ∧
    ∀ t≤s,Ray.live U γ t ∧ Ray.atClock U γ t=(Ray.atClock U γ s).absolute t

/-- The compact exit consistency supplies the full history property. -/
theorem liveHistoryGood_of_prefixes {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime U γ n)) :
    LiveHistoryGood U γ := by
  have hc (n : ℕ) := (hG n).1
  have h0 (n : ℕ) := (hG n).2.1
  intro s hs
  obtain ⟨n,hn⟩ := hs
  have he := atClock_eq_prefix hEx hCons hc h0 hn
  refine ⟨?_,?_,fun t ht=>⟨⟨n,ht.trans hn⟩,?_⟩⟩
  · rw [he]
    exact (hc n).comp (continuous_const.min continuous_id)
  · rw [he]
    change Tendsto ((γ n).η∘min s) atBot (𝓝 0)
    refine (h0 n).congr' ?_
    filter_upwards [eventually_le_atBot s] with u hu
    rw [Function.comp_apply,min_eq_right hu]
  · rw [he,atClock_eq_prefix hEx hCons hc h0 (ht.trans hn),absolute_absolute,min_eq_right ht]

/-- At every real clock of the full plane sequence the frozen selected
record is exactly the absolute clipping of the same original ray. -/
theorem atClock_sequence_eq {e : PlaneRay} (he : TipProps e) (j : ℤ) (s : ℝ) :
    Ray.atClock ⊤ (e.addIndex j).sequence s=(e.addIndex j).absolute s := by
  let n := sInf {n | s≤Ray.endTime ⊤ (e.addIndex j).sequence n}
  have hn : s≤Ray.endTime ⊤ (e.addIndex j).sequence n := Nat.sInf_mem (live_sequence he j s)
  rw [endTime_sequence he] at hn
  change (((e.addIndex j).absolute ((e.addIndex j).exitTime (exhauster ⊤ n))).absolute s)=_
  rw [absolute_absolute,min_eq_right hn]

theorem liveHistoryGood_sequence {e : PlaneRay} (he : TipProps e) (j : ℤ) :
    LiveHistoryGood ⊤ (e.addIndex j).sequence := by
  intro s hs
  rw [atClock_sequence_eq he]
  refine ⟨he.cont.comp (continuous_const.min continuous_id),?_,fun t ht=>⟨live_sequence he j t,?_⟩⟩
  · change Tendsto (e.η∘min s) atBot (𝓝 0)
    refine he.zero.congr' ?_
    filter_upwards [eventually_le_atBot s] with u hu
    rw [Function.comp_apply,min_eq_right hu]
  · rw [atClock_sequence_eq he,absolute_absolute,min_eq_right ht]

/-- The physical position at a live clock is the actual tip of the
selected original record, for every prescribed sheet index. -/
theorem pos_eq_atPoint {U : Window} {z : ℂ} {γ : Ray}
    (hLog : LiveLogGood (around U z) γ) (p : Seed) (θ : ℝ) (j : ℤ)
    {s : ℝ} (hs : Ray.live (around U z) γ s) :
    (Passage.fromRay U z γ p θ j).pos s=Ray.atPoint U z γ s := by
  change Complex.exp (deck j (Ray.logPath (around U z) γ s))+z=_
  rw [exp_deck,hLog.2.2.2.2.1 s hs]
  rfl

/-- The actual closed earlier history includes exactly the translated
trace of its absolute marked cut, including the initial endpoint.
In particular, no old point is lost by choosing a smaller exit. -/
theorem earlier_eq_marked_trace {U : Window} {z : ℂ} {γ : Ray}
    (hL : LiveLogGood (around U z) γ) (hG : LiveHistoryGood (around U z) γ)
    (p : Seed) (θ : ℝ) (j : ℤ) {s : ℝ} (hs : Ray.live (around U z) γ s) :
    (Passage.fromRay U z γ p θ j).earlier s =
      (fun w : ℂ=>w+z) '' (Ray.atClock (around U z) γ s).trace s := by
  let V := around U z
  let e := Ray.atClock V γ s
  let A := Passage.fromRay U z γ p θ j
  obtain ⟨hc,h0,hC⟩ := hG s hs
  have hset : A.I∩Iic s=Iic s := by
    ext t
    exact ⟨fun ht=>ht.2,fun ht=>⟨(hC t ht).1,ht⟩⟩
  have hpos (t : ℝ) (ht : t≤s) : A.pos t=e.η t+z := by
    change (Passage.fromRay U z γ p θ j).pos t=e.η t+z
    rw [pos_eq_atPoint hL p θ j (hC t ht).1]
    unfold Ray.atPoint
    rw [(hC t ht).2]
    change e.η (min t t)+z=_
    rw [min_self]
  have him : A.pos '' (A.I∩Iic s) = (fun w : ℂ=>w+z) '' (e.η '' Iic s) := by
    rw [hset]
    rw [←image_image]
    exact image_congr (fun t ht=>hpos t ht)
  unfold Passage.earlier
  change closure (A.pos '' (A.I∩Iic s))=(fun w : ℂ=>w+z) '' e.trace s
  rw [him]
  have hcl : IsClosed (e.trace s) := N21_3.isClosed_trace e s h0 hc.continuousOn
  have hcompact : IsCompact (e.trace s) := by
    have h := N21_3.isCompact_closure_trace (e:=e) ⟨hc,h0⟩ s
    rwa [hcl.closure_eq] at h
  apply subset_antisymm
  · exact closure_minimal (image_mono (by exact subset_insert _ _))
      (hcompact.image (continuous_id.add continuous_const)).isClosed
  · rintro _ ⟨w,hw,rfl⟩
    rcases hw with rfl|hw
    · have hearly : Tendsto (fun t=>e.η t+z) atBot (𝓝 (0+z)) := h0.add tendsto_const_nhds
      apply isClosed_closure.mem_of_tendsto hearly
      filter_upwards [eventually_le_atBot s] with t ht
      exact subset_closure ⟨e.η t,⟨t,ht,rfl⟩,rfl⟩
    · exact subset_closure ⟨w,hw,rfl⟩

/-- Both deterministic properties refer to one sampled plane ray,
with its actual random entrance mark and absolute deck. -/
theorem ae_plane_sample_history {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {p : Seed} (hp : p.good) (hq : p.q<4) (hU : b.U=⊤)
    {θ : ℝ} {z : ℂ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hs : RaySample b p P z θ h γ) :
    ∀ᵐ ω∂P,LiveLogGood (around b.U z) (γ ω) ∧ LiveHistoryGood (around b.U z) (γ ω) := by
  have hL := ae_plane_sample_live_log hp hq hU hs
  obtain ⟨-, -, hLaw⟩ := hs
  simp only [hU,if_true] at hLaw
  obtain ⟨e,hE,hγ⟩ := hLaw
  have h := ae_entrance_fst hp (ae_marked_logProps hp hq)
  rw [←hE.2] at h
  have hGood := ae_of_ae_map hE.1 h
  have hAround : around b.U z=⊤ := by simp [around,hU]
  filter_upwards [hL,hGood,hγ] with ω hl hw hr
  obtain ⟨j,_,he⟩ := hr
  refine ⟨hl,?_⟩
  rw [hAround,he]
  exact liveHistoryGood_sequence hw.2.1.toTipProps j

/-- In the proper experiment, the same compact marginals and consistency
give the simultaneous actual history and logarithmic geometry. -/
theorem ae_proper_sample_history {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {p : Seed} {z : ℂ} {θ : ℝ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hU : b.U≠⊤) (hs : RaySample b p P z θ h γ)
    (hEx : Exhausts (around b.U z) (exhauster (around b.U z)))
    (hMax : Maximal p (around b.U z) (fun w=>b.m (w+z)+θ*p.σ) (exhauster (around b.U z))
      (maximal p (around b.U z) (fun w=>b.m (w+z)+θ*p.σ)))
    (hGood : ∀ n,∀ᵐ y∂exitJoint p (fun w=>b.m (w+z)+θ*p.σ) (exhauster (around b.U z) n) (around b.U z),
      PrefixLogGood y.1 (y.1.exitTime (exhauster (around b.U z) n))) :
    ∀ᵐ ω∂P,LiveLogGood (around b.U z) (γ ω) ∧ LiveHistoryGood (around b.U z) (γ ω) := by
  exact (ae_proper_sample_prefixes hU hs hMax hGood).mono fun ω hω=>
    ⟨liveLogGood_of_prefixes hEx hω.1 hω.2,liveHistoryGood_of_prefixes hEx hω.1 hω.2⟩

end IGBlueprint.Lib.N27_5LiveHistory

#print axioms IGBlueprint.Lib.N27_5LiveHistory.liveHistoryGood_of_prefixes
#print axioms IGBlueprint.Lib.N27_5LiveHistory.atClock_sequence_eq
#print axioms IGBlueprint.Lib.N27_5LiveHistory.liveHistoryGood_sequence
#print axioms IGBlueprint.Lib.N27_5LiveHistory.pos_eq_atPoint
#print axioms IGBlueprint.Lib.N27_5LiveHistory.earlier_eq_marked_trace

#print axioms IGBlueprint.Lib.N27_5LiveHistory.ae_plane_sample_history
#print axioms IGBlueprint.Lib.N27_5LiveHistory.ae_proper_sample_history
