import IGBlueprint.Lib.N30_5FinMkTime
import IGBlueprint.Lib.N30_5FinRan

/-!
# Node 30.5, `MarkedOn`: whether the completed rays leave every compact set is seen in the record
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel

variable {n m : ℕ} {p : Seed}

/-- The exit of a stage from the window of the level `k`. -/
def endV (V : Window) (k : ℕ) (e : PlaneRay) : ℝ := onGood (fun e => e.exitTime (exhauster V k)) e

theorem measurable_endV (V : Window) (k : ℕ) : Measurable (endV V k) :=
  measurable_onGood (N22_1Fin.measurable_exitTime _)

/-- The rays which leave every window of the exhaustion for good. -/
def escQ (V : Window) : Set Ray :=
  {g | ∀ l : ℕ, ∃ i : ℕ, ∀ (k : ℕ) (t : ℚ), endV V i (g i) < t → (t : ℝ) < endV V k (g k) →
    (g k).η t ∉ points (exhauster V l)}

theorem measurableSet_escQ (V : Window) : MeasurableSet (escQ V) := by
  have h1 : ∀ k, Measurable fun g : Ray => endV V k (g k) := fun k =>
    (measurable_endV V k).comp (measurable_pi_apply k)
  have h2 : ∀ (k : ℕ) (t : ℝ), Measurable fun g : Ray => (g k).η t := fun k t =>
    (measurable_rayη t).comp (measurable_pi_apply k)
  have e : escQ V = ⋂ l : ℕ, ⋃ i : ℕ, ⋂ (k : ℕ) (t : ℚ), ({g : Ray | endV V i (g i) < t} ∩ {g : Ray | (t : ℝ) < endV V k (g k)} ∩
      {g : Ray | (g k).η t ∈ points (exhauster V l)})ᶜ := by
    ext g
    simp only [escQ, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_compl_iff, mem_inter_iff, not_and, and_imp]
  rw [e]
  refine MeasurableSet.iInter fun l => MeasurableSet.iUnion fun i => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun t => ((MeasurableSet.inter ?_ ?_).inter ?_).compl
  · exact measurableSet_lt (h1 i) measurable_const
  · exact measurableSet_lt measurable_const (h1 k)
  · exact h2 k t (exhauster V l).isOpen.measurableSet

theorem mem_escQ {U : Window} {z : ℂ} {g : Ray} (h : Rg p (around U z) g) :
    g ∈ escQ (around U z) ↔ Ray.escapes U z g := by
  have he : ∀ k, endV (around U z) k (g k) = Ray.endTime (around U z) g k := fun k =>
    onGood_eq (f := fun e => e.exitTime (exhauster (around U z) k)) (h.adm k).good
  have hw := N28_2Fin.walks_of_rg h
  have hpos : ∀ {t : ℝ} {k : ℕ}, t ≤ Ray.endTime (around U z) g k → Ray.atPoint U z g t = (g k).η t + z := fun ht =>
    congrArg (· + z) (hw.read ht).2
  constructor
  · intro hq L hL hc
    have hc' : IsCompact ((fun y => y - z) '' L) := hc.image (continuous_id.sub continuous_const)
    have hsub : (fun y => y - z) '' L ⊆ ⋃ k, points (exhauster (around U z) k) := by
      rw [h.ex.2]
      rintro _ ⟨y, hy, rfl⟩
      exact mem_around.2 (by simpa using hL hy)
    obtain ⟨l, hl⟩ := hc'.elim_directed_cover (fun k => points (exhauster (around U z) k))
      (fun k => (exhauster (around U z) k).isOpen) hsub (directed_of_isDirected_le (exhausts_mono h.ex))
    obtain ⟨i, hi⟩ := hq l
    refine ⟨i, fun t ht hit hmem => ?_⟩
    obtain ⟨k, hk⟩ := ht
    have hk' : t ≤ Ray.endTime (around U z) g k := hk
    rw [hpos hk'] at hmem
    have h1 : (g k).η t ∈ points (exhauster (around U z) l) := hl ⟨_, hmem, by simp⟩
    have hO : IsOpen ((g k).η ⁻¹' points (exhauster (around U z) l)) :=
      (exhauster (around U z) l).isOpen.preimage (h.adm k).continuous_η
    have h2 : ((g k).η ⁻¹' points (exhauster (around U z) l) ∩ Ioo (Ray.endTime (around U z) g i) t).Nonempty := by
      have h3 : t ∈ closure (Ioo (Ray.endTime (around U z) g i) t) := by
        rw [closure_Ioo hit.ne]; exact right_mem_Icc.2 hit.le
      exact mem_closure_iff.1 h3 _ hO h1
    obtain ⟨q, hq'⟩ := Rat.denseRange_cast.exists_mem_open (hO.inter isOpen_Ioo) h2
    refine hi k q ?_ ?_ hq'.1
    · rw [he]; exact hq'.2.1
    · rw [he]; exact hq'.2.2.trans_le hk'
  · intro hesc l
    have hin := (h.ex.1 l).1.2.2
    have hc : IsCompact ((fun y => y + z) '' closure (points (exhauster (around U z) l))) :=
      hin.1.image (continuous_id.add continuous_const)
    obtain ⟨i, hi⟩ := hesc _ (by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_around.1 (hin.2 hy)) hc
    refine ⟨i, fun k t h1 h2 hmem => ?_⟩
    rw [he] at h1 h2
    refine hi t ⟨k, h2.le⟩ h1 ?_
    rw [hpos h2.le]
    exact ⟨_, subset_closure hmem, rfl⟩

variable [NeZero n] {U : Window} {z : Fin n → ℂ} {g : Fin n → Ray}

/-- The records in which all completed rays leave every compact set. -/
def escR (U : Window) (z : Fin n → ℂ) (m : ℕ) : Set (Reports n) :=
  {L | U = ⊤ ∨ ∀ k : Fin m, (entry L k).2.1 = .full → (entry L k).2.2.2 ∈ escQ (around U (z (entry L k).1))}

theorem measurableSet_escR : MeasurableSet (escR U z m) := by
  by_cases hU : U = ⊤
  · have : escR U z m = univ := eq_univ_of_forall fun L => Or.inl hU
    rw [this]; exact MeasurableSet.univ
  have hE : MeasurableSet {e : Entry n | e.2.1 = .full → e.2.2.2 ∈ escQ (around U (z e.1))} := by
    have hc : MeasurableSet {e : Entry n | e.2.1 = .full} := (measurable_fst.comp measurable_snd) measurableSet_fullCut
    have e : {e : Entry n | e.2.1 = .full → e.2.2.2 ∈ escQ (around U (z e.1))} =
        {e : Entry n | e.2.1 = .full}ᶜ ∪ ⋃ i : Fin n, {e : Entry n | e.1 = i} ∩ {e : Entry n | e.2.2.2 ∈ escQ (around U (z i))} := by
      ext e
      simp [imp_iff_not_or]
    rw [e]
    exact hc.compl.union (MeasurableSet.iUnion fun i => (measurable_fst (measurableSet_singleton i)).inter
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)) (measurableSet_escQ _)))
  have : escR U z m = ⋂ k : Fin m, (fun L : Reports n => entry L k) ⁻¹'
      {e : Entry n | e.2.1 = .full → e.2.2.2 ∈ escQ (around U (z e.1))} := by
    ext L
    simp [escR, hU]
  rw [this]
  exact MeasurableSet.iInter fun k => (measurable_entry _) hE

theorem mem_escR (hN : ∀ i, Rg p (around U (z i)) (g i)) (s : Schedule n m) :
    Schedule.record U z g s .all ∈ escR U z m ↔
      (U = ⊤ ∨ ∀ k, (s k).atCut = .full → Ray.escapes U (z (s k).label) (g (s k).label)) := by
  unfold escR
  refine or_congr_right (forall_congr' fun k => ?_)
  rw [entry_record]
  refine forall_congr' fun hc => ?_
  have hc' : (s k).atCut = .full := hc
  have h1 : (rep1 U z g .all (Request.origin U z g (List.ofFn s)) (s k)).2.2.2 =
      Ray.addIndex (g (s k).label) (-Request.origin U z g (List.ofFn s)) := by
    unfold rep1
    simp only [hc', reduceCtorEq, ite_false]
    rfl
  rw [h1]
  exact mem_escQ ((hN (s k).label).addIndex _)

end IGBlueprint.Lib.N30_5FinMk
