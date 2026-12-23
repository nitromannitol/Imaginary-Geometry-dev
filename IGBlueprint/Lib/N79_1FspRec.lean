import IGBlueprint.Lib.N79_1FspFam
import IGBlueprint.Lib.N22_1FinExit
import IGBlueprint.Lib.N30_2Meas
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N27_3MeanReflect

/-!
# Node 79.1, `PlaneStep`: stopped rays with and without their integer

`read_past`: the stopped sequences of two lines, turned by integers, determine the lines up to the cut. `turned`: conversely, two lines which agree up to the cut after a turn have
stopped sequences which agree after the turn; so the reports without integers agree (`geo_same`). `norm_same`: a turn between lines normalized at the time 0 is trivial.
`past_same`: the pasts of two lines, at rational times, determine the lines up to a turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (TipProps zero_mem_exhauster isBounded_exhauster)
open IGBlueprint.Lib.N22_1Fin (SamePast)
open IGBlueprint.Lib.N30_2Meas (idxv)

variable {e e' : PlaneRay}

theorem add_add (e : PlaneRay) (i j : ℤ) : (e.addIndex i).addIndex j = e.addIndex (i + j) := N30_3Fin.addIndex_addIndex e i j

theorem ray_ext {a b : PlaneRay} (h1 : a.U = b.U) (h2 : a.X = b.X) (h3 : a.η = b.η) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

/-- One window of the exhaustion holds both lines up to `T`. -/
theorem exists_common (h : TipProps e) (h' : TipProps e') (T : ℝ) : ∃ m, T < e.exitTime (exhauster ⊤ m) ∧ T < e'.exitTime (exhauster ⊤ m) := by
  obtain ⟨m, hm⟩ := N29_1.exists_exhauster_of_isCompact ((N29_1.isBounded_image_Iic h T).union (N29_1.isBounded_image_Iic h' T)).isCompact_closure
  refine ⟨m, ?_, ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    exact (N29_1.exitTime_spec h (zero_mem_exhauster m) (isBounded_exhauster m)).1 (hm (subset_closure (Or.inl ⟨_, hle, rfl⟩)))
  · by_contra hle
    rw [not_lt] at hle
    exact (N29_1.exitTime_spec h' (zero_mem_exhauster m) (isBounded_exhauster m)).1 (hm (subset_closure (Or.inr ⟨_, hle, rfl⟩)))

/-- **The stopped sequence determines the line up to the cut.** -/
theorem read_past (h : TipProps e) (h' : TipProps e') {T : ℝ} {i i' a b : ℤ}
    (hs : Ray.addIndex ((RayCut.cut T).sample (e.addIndex i).sequence) a = Ray.addIndex ((RayCut.cut T).sample (e'.addIndex i').sequence) b) :
    SamePast (e.addIndex (i + a)) (e'.addIndex (i' + b)) T := by
  obtain ⟨m, h1, h2⟩ := exists_common h h' T
  have h3 := congrFun hs m
  have m1 : ∀ s ≤ T, min (e.exitTime (exhauster ⊤ m)) (min T s) = s := fun s hs => by rw [min_eq_right hs, min_eq_right (hs.trans h1.le)]
  have m2 : ∀ s ≤ T, min (e'.exitTime (exhauster ⊤ m)) (min T s) = s := fun s hs => by rw [min_eq_right hs, min_eq_right (hs.trans h2.le)]
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have h4 : e.U (min (e.exitTime (exhauster ⊤ m)) (min T s)) + i * fullTurn + a * fullTurn =
        e'.U (min (e'.exitTime (exhauster ⊤ m)) (min T s)) + i' * fullTurn + b * fullTurn := congrFun (congrArg PlaneRay.U h3) s
    rw [m1 s hs, m2 s hs] at h4
    show e.U s + ((i + a : ℤ) : ℝ) * fullTurn = e'.U s + ((i' + b : ℤ) : ℝ) * fullTurn
    push_cast; linarith
  · have h4 : e.X (min (e.exitTime (exhauster ⊤ m)) (min T s)) = e'.X (min (e'.exitTime (exhauster ⊤ m)) (min T s)) := congrFun (congrArg PlaneRay.X h3) s
    rwa [m1 s hs, m2 s hs] at h4
  · have h4 : e.η (min (e.exitTime (exhauster ⊤ m)) (min T s)) = e'.η (min (e'.exitTime (exhauster ⊤ m)) (min T s)) := congrFun (congrArg PlaneRay.η h3) s
    rwa [m1 s hs, m2 s hs] at h4

/-- Two lines which agree up to `T` after a turn have stopped pieces which agree after the turn. -/
theorem turned (h : TipProps e) (h' : TipProps e') {T : ℝ} {n : ℤ} (hs : SamePast (e.addIndex n) e' T) (m : ℕ) :
    (e'.exitRay (exhauster ⊤ m)).absolute T = ((e.exitRay (exhauster ⊤ m)).absolute T).addIndex n := by
  set V := exhauster ⊤ m
  have l1 := N29_1.exitTime_spec h (zero_mem_exhauster m) (isBounded_exhauster m)
  have l2 := N29_1.exitTime_spec h' (zero_mem_exhauster m) (isBounded_exhauster m)
  have hm : ∀ s, min (e'.exitTime V) (min T s) = min (e.exitTime V) (min T s) := fun s => by
    rcases le_or_gt (e.exitTime V) T with h1 | h1
    · have : e'.exitTime V = e.exitTime V := N22_1Fin.exitTime_congr (a := e.addIndex n) hs l1 h1
      rw [this]
    · rcases le_or_gt (e'.exitTime V) T with h2 | h2
      · have : e.exitTime V = e'.exitTime V := N22_1Fin.exitTime_congr (b := e.addIndex n) hs.symm l2 h2
        rw [this]
      · rw [min_eq_right ((min_le_left T s).trans h1.le), min_eq_right ((min_le_left T s).trans h2.le)]
  have hT : ∀ s, min (e.exitTime V) (min T s) ∈ Iic T := fun s => mem_Iic.2 ((min_le_right _ _).trans (min_le_left _ _))
  refine ray_ext (funext fun s => ?_) (funext fun s => ?_) (funext fun s => ?_)
  · show e'.U (min (e'.exitTime V) (min T s)) = e.U (min (e.exitTime V) (min T s)) + n * fullTurn
    rw [hm]; exact (hs.U (hT s)).symm
  · show e'.X (min (e'.exitTime V) (min T s)) = e.X (min (e.exitTime V) (min T s))
    rw [hm]; exact (hs.X (hT s)).symm
  · show e'.η (min (e'.exitTime V) (min T s)) = e.η (min (e.exitTime V) (min T s))
    rw [hm]; exact (hs.η (hT s)).symm

/-- The sample of a cut, with the integer taken out. -/
theorem sample_eq (e : PlaneRay) (i : ℤ) (T : ℝ) (m : ℕ) :
    (RayCut.cut T).sample (e.addIndex i).sequence m = ((e.exitRay (exhauster ⊤ m)).absolute T).addIndex i := rfl

theorem lift_eq (e : PlaneRay) (i : ℤ) (T : ℝ) : idxv (((e.addIndex i).sequence 0).U T) = idxv ((e.exitRay (exhauster ⊤ 0)).U T) + i :=
  N30_2Meas.idxv_add_int _ _

theorem lift_turned (h : TipProps e) (h' : TipProps e') {T : ℝ} {n : ℤ} (hs : SamePast (e.addIndex n) e' T) :
    idxv ((e'.exitRay (exhauster ⊤ 0)).U T) = idxv ((e.exitRay (exhauster ⊤ 0)).U T) + n := by
  have h1 := congrFun (congrArg PlaneRay.U (turned h h' hs 0)) T
  have h2 : (e'.exitRay (exhauster ⊤ 0)).U (min T T) = (e.exitRay (exhauster ⊤ 0)).U (min T T) + n * fullTurn := h1
  rw [min_self] at h2
  rw [h2, N30_2Meas.idxv_add_int]

/-- **The reports without integers are read from the lines up to a turn.** -/
theorem geo_same (h : TipProps e) (h' : TipProps e') {T : ℝ} {n : ℤ} (hs : SamePast (e.addIndex n) e' T) (i i' : ℤ) :
    Ray.addIndex ((RayCut.cut T).sample (e.addIndex i).sequence) (-idxv (((e.addIndex i).sequence 0).U T)) =
      Ray.addIndex ((RayCut.cut T).sample (e'.addIndex i').sequence) (-idxv (((e'.addIndex i').sequence 0).U T)) := by
  funext m
  show ((RayCut.cut T).sample (e.addIndex i).sequence m).addIndex _ = ((RayCut.cut T).sample (e'.addIndex i').sequence m).addIndex _
  rw [sample_eq, sample_eq, turned h h' hs, add_add, add_add, add_add, lift_eq, lift_eq, lift_turned h h' hs]
  congr 1
  ring

/-- **A turn between two lines normalized at the time 0 is trivial.** -/
theorem norm_same {T : ℝ} (hT : 0 ≤ T) (h : e.U 0 = fracTurn (e.U 0)) (h' : e'.U 0 = fracTurn (e'.U 0)) {a b : ℤ}
    (hs : SamePast (e.addIndex a) (e'.addIndex b) T) : SamePast e e' T := by
  have h0 : e.U 0 + a * fullTurn = e'.U 0 + b * fullTurn := hs.U (mem_Iic.2 hT)
  have h1 : fracTurn (e.U 0) = fracTurn (e'.U 0) := by
    rw [← N30_2Meas.fracTurn_add_int _ a, h0, N30_2Meas.fracTurn_add_int]
  have h2 : (a : ℝ) * fullTurn = b * fullTurn := by linarith [h.trans (h1.trans h'.symm)]
  refine ⟨fun s hs' => ?_, hs.X, hs.η⟩
  have h3 : e.U s + a * fullTurn = e'.U s + b * fullTurn := hs.U hs'
  linarith

/-- **The past at rational times determines the line up to a turn.** -/
theorem past_same {q : Seed} (h : Ln q e) (h' : Ln q e') {T : ℝ} (hs : ∀ r : ℚ, e.past T r = e'.past T r) : ∃ n : ℤ, SamePast (e.addIndex n) e' T := by
  have hm : Continuous fun s : ℝ => min s T := continuous_id.min continuous_const
  have ex : ∀ {A : Type} [TopologicalSpace A] [T2Space A] {f g : ℝ → A}, Continuous f → Continuous g → (∀ r : ℚ, f r = g r) → f = g :=
    fun hf hg hr => Rat.isDenseEmbedding_coe_real.dense.equalizer hf hg (funext hr)
  have cc : Continuous fun x : ℝ => cis x := by unfold cis; fun_prop
  have e1 := ex (f := fun s => cis (e.U (min s T))) (g := fun s => cis (e'.U (min s T))) (cc.comp (h.contU.comp hm)) (cc.comp (h'.contU.comp hm))
    fun r => congrArg Prod.fst (hs r)
  have e2 := ex (f := fun s => e.X (min s T)) (g := fun s => e'.X (min s T)) (h.X.comp hm) (h'.X.comp hm) fun r => congrArg (fun x => x.2.1) (hs r)
  have e3 := ex (f := fun s => e.η (min s T)) (g := fun s => e'.η (min s T)) (h.tip.cont.comp hm) (h'.tip.cont.comp hm) fun r => congrArg (fun x => x.2.2) (hs r)
  obtain ⟨n, hn⟩ := N27_3.cis_eq_cis.1 (congrFun e1 0).symm
  have hn' : e'.U (min 0 T) = e.U (min 0 T) + n * fullTurn := hn
  have e4 := N24_5.eq_of_cis_comp (f := fun s => e.U (min s T) + n * fullTurn) (g := fun s => e'.U (min s T)) ((h.contU.comp hm).add continuous_const)
    (h'.contU.comp hm) (fun s => (N27_3.cis_eq_cis.2 ⟨n, rfl⟩).trans (congrFun e1 s)) hn'.symm
  refine ⟨n, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have := congrFun e4 s
    simp only [min_eq_left (mem_Iic.1 hs)] at this
    exact this
  · have := congrFun e2 s
    simp only [min_eq_left (mem_Iic.1 hs)] at this
    exact this
  · have := congrFun e3 s
    simp only [min_eq_left (mem_Iic.1 hs)] at this
    exact this

end IGBlueprint.Lib.N79_1Fsp
