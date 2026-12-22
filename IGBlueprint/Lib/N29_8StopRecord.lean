import IGBlueprint.Lib.N29_8StopDefs
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N27_5BankStage
import IGBlueprint.Lib.N22_1PlaneExit

/-! The record at a stop of the second ray (node 29.8): it is measurable up to
null sets, and an earlier record is a measurable function of a later one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib N20_0

/-- A continuous plane ray starting at the seed, which leaves every window of
the exhaustion. -/
structure SeedRay (a : PlaneRay) : Prop where
  cont : a ∈ planeCont
  start : Tendsto a.η atBot (𝓝 0)
  exits : ∀ m, ∃ t, a.η t ∉ points (exhauster ⊤ m)

theorem exhausts_top : Exhausts ⊤ (exhauster ⊤) :=
  Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) isConnected_univ (Set.mem_univ 0))

theorem SeedRay.addIndex {a : PlaneRay} (ha : SeedRay a) (k : ℤ) : SeedRay (a.addIndex k) :=
  ⟨⟨⟨ha.cont.1.1.add continuous_const, ha.cont.1.2⟩, ha.cont.2⟩, ha.start, ha.exits⟩

theorem SeedRay.sequence_cont {a : PlaneRay} (ha : SeedRay a) (m : ℕ) :
    a.sequence m ∈ planeCont :=
  N25_1.absolute_mem_planeCont ha.cont _

theorem SeedRay.endTime {a : PlaneRay} (ha : SeedRay a) (m : ℕ) :
    Ray.endTime ⊤ a.sequence m = a.exitTime (exhauster ⊤ m) :=
  (N22_1.exitRay_stopped_of_hit (exhausts_top.1 m).1.1 ha.cont.1.2 ha.start (ha.exits m)).1

theorem SeedRay.live {a : PlaneRay} (ha : SeedRay a) (u : ℝ) : Ray.live ⊤ a.sequence u := by
  have hbdd : Bornology.IsBounded (a.η '' Iic u) := by
    obtain ⟨b, hb⟩ := eventually_atBot.1
      (ha.start.eventually (closedBall_mem_nhds (0 : ℂ) one_pos))
    refine ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).union
      ((isCompact_Icc.image ha.cont.1.2).isBounded (s := a.η '' Icc b u))).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s b with h | h
    · exact Or.inl (hb s h)
    · exact Or.inr ⟨s, ⟨h, hs⟩, rfl⟩
  have hmono : Monotone fun m => points (exhauster ⊤ m) :=
    monotone_nat_of_le_succ fun m => subset_closure.trans (exhausts_top.1 m).2.2
  obtain ⟨m, hm⟩ := hbdd.isCompact_closure.elim_directed_cover
    (fun m => points (exhauster ⊤ m)) (fun m => (exhauster ⊤ m).isOpen)
    (by rw [exhausts_top.2]; exact fun z _ => mem_univ z) hmono.directed_le
  refine ⟨m, ?_⟩
  rw [ha.endTime]
  refine le_csInf (ha.exits m) fun s hs => ?_
  by_contra h
  exact hs (hm (subset_closure ⟨s, (not_le.1 h).le, rfl⟩))

theorem absolute_absolute (a : PlaneRay) {u v : ℝ} (h : u ≤ v) :
    (a.absolute v).absolute u = a.absolute u := by
  have hm : min v ∘ min u = (min u : ℝ → ℝ) :=
    funext fun s => min_eq_right ((min_le_left u s).trans h)
  simp only [PlaneRay.absolute, Function.comp_assoc, hm]

theorem SeedRay.atClock {a : PlaneRay} (ha : SeedRay a) (u : ℝ) :
    Ray.atClock ⊤ a.sequence u = a.absolute u := by
  have h := Nat.sInf_mem (s := {n | u ≤ Ray.endTime ⊤ a.sequence n}) (ha.live u)
  change u ≤ Ray.endTime ⊤ a.sequence (sInf {n | u ≤ Ray.endTime ⊤ a.sequence n}) at h
  rw [ha.endTime] at h
  exact absolute_absolute a h

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
  {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- Each sampled ray of the pair is the sequence of stops of one seed ray. -/
theorem ae_seedRay (hp : p.good) (hg : conicPair p P θ h γ) (i : Fin 2) :
    AEMeasurable (fun x => γ x i) P ∧
      ∀ᵐ x ∂P, ∃ a : PlaneRay, SeedRay a ∧ γ x i = a.sequence := by
  have hS : RaySample (.plane p.r) p P 0 (θ i) h (fun x => γ x i) := hg.2.2.2.1 i
  have htop : (Background.plane p.r).U = ⊤ := rfl
  simp only [RaySample, htop, ↓reduceIte] at hS
  obtain ⟨_, hm, e, heLaw, hseq⟩ := hS
  refine ⟨hm, ?_⟩
  have hEnt : ∀ᵐ q ∂entrance p, q.1.canonical := (N24_5.isEntrance hp).2.2.1
  have heCan : ∀ᵐ x ∂P, (e x).canonical := ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hEnt)
  filter_upwards [heCan, hseq] with x hx ⟨j, _, hγx⟩
  have hadm : (e x).admissible := ⟨hx.1, fun T => ⟨(hx.2 T).1, (hx.2 T).2.1⟩⟩
  have hgen : (e x).generated := fun T => (hx.2 T).1
  have ha : SeedRay (e x) :=
    ⟨N21_3.admissible_cont hadm, (hgen 0).1, fun m =>
      N22_1.generated_has_exit hgen (exhausts_top.1 m).1.1
        ((exhausts_top.1 m).1.2.2.1.isBounded.subset subset_closure)⟩
  exact ⟨_, ha.addIndex j, hγx⟩

/-- The clock reading, through the continuous versions of the stops. -/
def clockRead (u : ℝ) (R : Ω → Ray) (x : Ω) : PlaneRay :=
  (planeContinuous (R x (sInf {n | u ≤ (planeContinuous (R x n)).exitTime
    (exhauster ⊤ n)}))).absolute u

theorem measurable_clockRead (u : ℝ) {R : Ω → Ray} (hR : Measurable R) :
    Measurable (clockRead u R) := by
  have hT (n : ℕ) : MeasurableSet {x | u ≤ (planeContinuous (R x n)).exitTime (exhauster ⊤ n)} :=
    measurableSet_le measurable_const
      ((N22_1.measurable_exitTime_version (exhauster ⊤ n)).comp ((measurable_pi_apply n).comp hR))
  have hN : Measurable fun x => sInf {n | u ≤ (planeContinuous (R x n)).exitTime
      (exhauster ⊤ n)} := by
    refine measurable_to_countable' fun k => ?_
    have he : (fun x => sInf {n | u ≤ (planeContinuous (R x n)).exitTime (exhauster ⊤ n)}) ⁻¹' {k} =
        ({x | u ≤ (planeContinuous (R x k)).exitTime (exhauster ⊤ k)} ∩
          ⋂ j < k, {x | u ≤ (planeContinuous (R x j)).exitTime (exhauster ⊤ j)}ᶜ) ∪
        ({x | k = 0} ∩ ⋂ j, {x | u ≤ (planeContinuous (R x j)).exitTime (exhauster ⊤ j)}ᶜ) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
        mem_compl_iff, mem_setOf_eq]
      set S := {n | u ≤ (planeContinuous (R x n)).exitTime (exhauster ⊤ n)} with hS
      change sInf S = k ↔ (k ∈ S ∧ ∀ j < k, j ∉ S) ∨ (k = 0 ∧ ∀ j, j ∉ S)
      constructor
      · rintro rfl
        rcases S.eq_empty_or_nonempty with h0 | h0
        · exact Or.inr ⟨by rw [h0, Nat.sInf_empty], by simp [h0]⟩
        · exact Or.inl ⟨Nat.sInf_mem h0, fun j hj => Nat.notMem_of_lt_sInf hj⟩
      · rintro (⟨hk, hmin⟩ | ⟨rfl, hnone⟩)
        · refine le_antisymm (Nat.sInf_le hk) (le_of_not_gt fun hlt => ?_)
          exact hmin _ hlt (Nat.sInf_mem ⟨k, hk⟩)
        · rw [eq_empty_of_forall_notMem hnone, Nat.sInf_empty]
    rw [he]
    exact ((hT k).inter (.iInter fun j => .iInter fun _ => (hT j).compl)).union
      ((MeasurableSet.const (k = 0)).inter (.iInter fun j => (hT j).compl))
  have hG (n : ℕ) : Measurable fun x => (planeContinuous (R x n)).absolute u :=
    N25_1.measurable_absolute_cont
      (measurable_planeContinuous.comp ((measurable_pi_apply n).comp hR))
      (fun _ => planeContinuous_cont _) measurable_const
  have hGG : Measurable fun q : ℕ × Ω => (planeContinuous (R q.2 q.1)).absolute u :=
    measurable_from_prod_countable_right hG
  exact hGG.comp (hN.prodMk measurable_id)

theorem clockRead_eq (u : ℝ) {R : Ω → Ray} {x : Ω} (hc : ∀ n, R x n ∈ planeCont) :
    clockRead u R x = Ray.atClock ⊤ (R x) u := by
  have h (n : ℕ) : planeContinuous (R x n) = R x n := N25_1.planeContinuous_eq_of_cont (hc n)
  simp only [clockRead, Ray.atClock, Ray.endTime, h]

/-- The record is measurable up to null sets, and an earlier record is a
measurable function of a later one. -/
theorem stop_record (hp : p.good) (hg : conicPair p P θ h γ) :
    (∀ u, AEMeasurable (stopRecord γ u) P) ∧
    ∀ u v, u ≤ v → ∃ f : Ray × PlaneRay → Ray × PlaneRay, Measurable f ∧
      stopRecord γ u =ᵐ[P] f ∘ stopRecord γ v := by
  obtain ⟨hm0, ha0⟩ := ae_seedRay hp hg 0
  obtain ⟨hm1, ha1⟩ := ae_seedRay hp hg 1
  refine ⟨fun u => ?_, fun u v huv => ?_⟩
  · let C (i : Fin 2) (hm : AEMeasurable (fun x => γ x i) P) (x : Ω) : Ray :=
      fun n => planeContinuous (hm.mk _ x n)
    have hC (i : Fin 2) (hm : AEMeasurable (fun x => γ x i) P) : Measurable (C i hm) :=
      measurable_pi_iff.2 fun n => measurable_planeContinuous.comp
        ((measurable_pi_apply n).comp hm.measurable_mk)
    let k (x : Ω) : ℤ := -((clockRead 0 (C 0 hm0) x).index 0)
    have hk : Measurable k :=
      ((N27_5.measurable_planeIndex 0).comp (measurable_clockRead 0 (hC 0 hm0))).neg
    let G (x : Ω) : Ray := Ray.addIndex (C 0 hm0 x) (k x)
    let S (x : Ω) : Ray := Ray.addIndex (C 1 hm1 x) (k x)
    have hG : Measurable G := N25_1.measurable_ray_addIndex_cont hm0.measurable_mk hk
    have hS : Measurable S := N25_1.measurable_ray_addIndex_cont hm1.measurable_mk hk
    refine ⟨fun x => (G x, clockRead u S x), hG.prodMk (measurable_clockRead u hS), ?_⟩
    filter_upwards [ha0, ha1, hm0.ae_eq_mk, hm1.ae_eq_mk] with x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ e0 e1
    have c0 : C 0 hm0 x = γ x 0 := funext fun n => by
      have : hm0.mk _ x = γ x 0 := e0.symm
      simp only [C, this, hax]
      exact N25_1.planeContinuous_eq_of_cont (ha.sequence_cont n)
    have c1 : C 1 hm1 x = γ x 1 := funext fun n => by
      have : hm1.mk _ x = γ x 1 := e1.symm
      simp only [C, this, hbx]
      exact N25_1.planeContinuous_eq_of_cont (hb.sequence_cont n)
    have ek : k x = (γ x 0).groundIndex := by
      simp only [k, Ray.groundIndex]
      rw [clockRead_eq 0 (fun n => by rw [c0, hax]; exact ha.sequence_cont n), c0]
    have eS : S x = second γ x := by
      simp only [S, c1, ek]
      rfl
    have hScont (n : ℕ) : S x n ∈ planeCont := by
      have : S x = (b.addIndex (k x)).sequence := by
        simp only [S, c1, hbx]
        rfl
      rw [this]
      exact (hb.addIndex _).sequence_cont n
    refine Prod.ext ?_ ?_
    · simp only [stopRecord, G, c0, ek]
      rfl
    · change Ray.atClock ⊤ (second γ x) u = clockRead u S x
      rw [clockRead_eq u hScont, eS]
  · refine ⟨fun q => (q.1, (planeContinuous q.2).absolute u), measurable_fst.prodMk
      (N25_1.measurable_absolute_cont (measurable_planeContinuous.comp measurable_snd)
        (fun _ => planeContinuous_cont _) measurable_const), ?_⟩
    filter_upwards [ha1] with x ⟨b, hb, hbx⟩
    have hs : second γ x = (b.addIndex (γ x 0).groundIndex).sequence := by
      simp only [second, Ray.companion, hbx]
      rfl
    have hb' := hb.addIndex (γ x 0).groundIndex
    refine Prod.ext rfl ?_
    change Ray.atClock ⊤ (second γ x) u =
      (planeContinuous (Ray.atClock ⊤ (second γ x) v)).absolute u
    rw [hs, hb'.atClock, hb'.atClock,
      N25_1.planeContinuous_eq_of_cont (N25_1.absolute_mem_planeCont hb'.cont v),
      absolute_absolute _ huv]

end IGBlueprint.Lib.N29_8

end
