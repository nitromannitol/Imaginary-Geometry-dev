import IGBlueprint.Lib.N40_4FinQTst
import IGBlueprint.Lib.N42_4FinFlw
import IGBlueprint.Lib.N40_1FinHist
import IGBlueprint.Lib.N7_4FinBE

/-!
# Node 40.4: the code of a record and of a strand

`kc (r, a)`: the values of the stages of the record `r` and of the strand `a` at countably many times, in a standard Borel space.
`tr t`: the cut of the code at the time `t`. `state_rec`: the code of the record determines the chart and the past of a state.
`own_test`: `exists_test` for the switched states.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_4Fin
open TopologicalSpace (denseSeq denseRange_denseSeq)

/-- The values of a stage at countably many times. -/
abbrev Cd := (ℕ → ℂ × ℝ) × ℝ≥0∞

abbrev dq : ℕ → ℝ≥0 := denseSeq ℝ≥0

def kd (a : Stage) : Cd := (fun n => (a.η (dq n), a.W (dq n)), a.life)

theorem measurable_kd : Measurable kd :=
  (Measurable.of_eval fun n => (N40_1Fin.measurable_η _).prodMk (N40_1Fin.measurable_W _)).prodMk N40_1Fin.measurable_life

/-- The code of a record. -/
def kr (r : SwitchRecord) : ℕ × (ℕ → Cd) := (r.length, fun j => (r[j]?.map fun x => kd x.2).getD default)

theorem measurable_kr : Measurable kr := by
  refine N42_1Fin.measurable_length.prodMk (Measurable.of_eval fun j => ?_)
  have h : Measurable fun o : Option (ℝ × Stage) => (o.map fun x => kd x.2).getD default :=
    N34_5Fin.meas_opt (measurable_kd.comp measurable_snd)
  exact h.comp (N30_2Rec.measurable_getElem?' j)

theorem kr_snoc {r r' : SwitchRecord} {x x' : ℝ × Stage} (h : kr (r ++ [x]) = kr (r' ++ [x'])) : kr r = kr r' ∧ kd x.2 = kd x'.2 := by
  have h1 : r.length = r'.length := by simpa [kr] using congrArg Prod.fst h
  have h2 : ∀ j, (((r ++ [x])[j]?.map fun x : ℝ × Stage => kd x.2).getD default) =
      (((r' ++ [x'])[j]?.map fun x : ℝ × Stage => kd x.2).getD default) :=
    fun j => congrFun (congrArg Prod.snd h) j
  refine ⟨Prod.ext h1 (funext fun j => ?_), ?_⟩
  · show (r[j]?.map fun x => kd x.2).getD default = (r'[j]?.map fun x => kd x.2).getD default
    by_cases hj : j < r.length
    · have := h2 j
      rwa [List.getElem?_append_left hj, List.getElem?_append_left (h1 ▸ hj)] at this
    · rw [List.getElem?_eq_none (not_lt.1 hj), List.getElem?_eq_none (h1 ▸ not_lt.1 hj)]
  · have := h2 r.length
    rw [List.getElem?_concat_length, h1, List.getElem?_concat_length] at this
    exact this

/-- The code of a record and a strand. -/
abbrev Cp := (ℕ × (ℕ → Cd)) × Cd

instance std_cd : StandardBorelSpace Cd := inferInstance

instance std_cp : StandardBorelSpace Cp := by
  have : StandardBorelSpace (ℕ → Cd) := StandardBorelSpace.pi_countable (α := fun _ : ℕ => Cd)
  exact inferInstance

def kc (x : SwitchRecord × Stage) : Cp := (kr x.1, kd x.2)

theorem measurable_kc : Measurable kc := (measurable_kr.comp measurable_fst).prodMk (measurable_kd.comp measurable_snd)

/-- The cut of a code. -/
def tr (t : ℝ≥0) (z : Cp) : Cp := (z.1, fun n => if dq n ≤ t then z.2.1 n else 0, if z.2.2 ≤ t then z.2.2 else ⊤)

theorem measurable_tr : Measurable (Function.uncurry tr) := by
  have h1 : Measurable fun x : ℝ≥0 × Cp => x.2.2.2 := measurable_snd.snd.snd
  refine measurable_snd.fst.prodMk ((Measurable.of_eval fun n => ?_).prodMk ?_)
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      ((measurable_pi_apply n).comp measurable_snd.snd.fst) measurable_const
  · exact Measurable.ite (measurableSet_le h1 measurable_fst.coe_nnreal_ennreal) h1 measurable_const

theorem tr_tr (s t : ℝ≥0) (z : Cp) (h : s ≤ t) : tr s (tr t z) = tr s z := by
  refine Prod.ext rfl (Prod.ext (funext fun n => ?_) ?_)
  · show (if dq n ≤ s then (if dq n ≤ t then z.2.1 n else 0) else 0) = if dq n ≤ s then z.2.1 n else 0
    by_cases h1 : dq n ≤ s
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (h1.trans h)]
    · rw [ite_eq_right h1, ite_eq_right h1]
  · show (if (if z.2.2 ≤ t then z.2.2 else ⊤) ≤ (s : ℝ≥0∞) then (if z.2.2 ≤ t then z.2.2 else ⊤) else ⊤) = if z.2.2 ≤ s then z.2.2 else ⊤
    by_cases h1 : z.2.2 ≤ s
    · have h2 : z.2.2 ≤ t := h1.trans (ENNReal.coe_le_coe.2 h)
      rw [ite_eq_left h2, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : z.2.2 ≤ t
      · rw [ite_eq_left h2, ite_eq_right h1]
      · rw [ite_eq_right h2, ite_eq_right (by simp)]

theorem tr_read {r : SwitchRecord} {a b : Stage} {t : ℝ≥0} (h : a.readAt t = b.readAt t) : tr t (kc (r, a)) = tr t (kc (r, b)) := by
  have h1 : a.W ∘ min t = b.W ∘ min t := congrArg Prod.fst h
  have h2 : a.η ∘ min t = b.η ∘ min t := congrArg (fun x => x.2.2.1) h
  have h3 : (if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤) = if b.life ≤ (t : ℝ≥0∞) then b.life else ⊤ := congrArg (fun x => x.2.2.2) h
  refine Prod.ext rfl (Prod.ext (funext fun n => ?_) h3)
  show (if dq n ≤ t then (a.η (dq n), a.W (dq n)) else 0) = if dq n ≤ t then (b.η (dq n), b.W (dq n)) else 0
  split_ifs with h4
  · have e1 := congrFun h1 (dq n)
    have e2 := congrFun h2 (dq n)
    simp only [Function.comp_apply, min_eq_right h4] at e1 e2
    rw [e1, e2]
  · rfl

/-- Equal cuts of the codes. -/
theorem of_tr {r r' : SwitchRecord} {a b : Stage} {t : ℝ≥0} (ht : 0 < t) (ha : Continuous a.η) (hb : Continuous b.η)
    (h : tr t (kc (r, a)) = tr t (kc (r', b))) : kr r = kr r' ∧ (∀ s ≤ t, a.η s = b.η s) ∧ (a.life ≤ t ↔ b.life ≤ t) := by
  refine ⟨congrArg Prod.fst h, ?_, ?_⟩
  · have h1 : Iio t ∩ range dq ⊆ {s | a.η s = b.η s} := by
      rintro _ ⟨hs, n, rfl⟩
      have h2 : (if dq n ≤ t then (a.η (dq n), a.W (dq n)) else 0) = if dq n ≤ t then (b.η (dq n), b.W (dq n)) else 0 :=
        congrFun (congrArg (fun z : Cp => z.2.1) h) n
      rw [ite_eq_left hs.le, ite_eq_left hs.le] at h2
      exact congrArg Prod.fst h2
    have h3 : closure (Iio t) ⊆ {s | a.η s = b.η s} := by
      refine closure_minimal ?_ (isClosed_eq ha hb)
      exact ((denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Iio).trans (closure_minimal h1 (isClosed_eq ha hb))
    rw [closure_Iio' (a := t) ⟨0, ht⟩] at h3
    exact fun s hs => h3 hs
  · have h3 : (if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤) = if b.life ≤ (t : ℝ≥0∞) then b.life else ⊤ :=
      congrArg (fun z : Cp => z.2.2) h
    constructor
    · intro h4
      by_contra h5
      rw [ite_eq_left h4, ite_eq_right h5] at h3
      rw [h3] at h4; exact absurd h4 (by simp)
    · intro h4
      by_contra h5
      rw [ite_eq_right h5, ite_eq_left h4] at h3
      rw [← h3] at h4; exact absurd h4 (by simp)

theorem kd_stop {a b : Stage} {s t : ℝ≥0} (ha : Continuous a.η) (hb : Continuous b.η) (ha' : Continuous a.W) (hb' : Continuous b.W)
    (h : kd (RootData.stopped a s) = kd (RootData.stopped b t)) :
    s = t ∧ a.zipChart s = b.zipChart t ∧ a.segment s = b.segment t := by
  have h1 : s = t := ENNReal.coe_injective (congrArg Prod.snd h)
  subst h1
  have h2 : ∀ n, (a.η (min s (dq n)), a.W (min s (dq n))) = (b.η (min s (dq n)), b.W (min s (dq n))) := fun n =>
    congrFun (congrArg Prod.fst h) n
  have hd := denseRange_denseSeq ℝ≥0
  have hm : Continuous fun r : ℝ≥0 => min s r := continuous_const.min continuous_id
  have h3 : (fun r => a.η (min s r)) = fun r => b.η (min s r) :=
    hd.equalizer (ha.comp hm) (hb.comp hm) (funext fun n => congrArg Prod.fst (h2 n))
  have h4 : (fun r => a.W (min s r)) = fun r => b.W (min s r) :=
    hd.equalizer (ha'.comp hm) (hb'.comp hm) (funext fun n => congrArg Prod.snd (h2 n))
  refine ⟨rfl, N8_2Fin.zip_congr' ha' hb' fun r hr => ?_, ?_⟩
  · have := congrFun h4 r
    simp only [min_eq_right hr] at this
    exact this
  · rw [← N42_1Fin.segment_stopped a, ← N42_1Fin.segment_stopped b]
    have e : (RootData.stopped a s).η = (RootData.stopped b s).η := h3
    unfold Stage.segment
    rw [e]

variable {k : ℝ} {ps ps' : ℕ → Switch} {g g' : HField}

/-- **The record determines the chart and the past.** -/
theorem state_rec (hF : Fair k ps g) (hF' : Fair k ps' g') (m : ℕ) : (sta k ps g m).done = false → (sta k ps' g' m).done = false →
    kr (sta k ps g m).record = kr (sta k ps' g' m).record →
      (sta k ps g m).chart = (sta k ps' g' m).chart ∧ (sta k ps g m).past = (sta k ps' g' m).past := by
  induction m with
  | zero => exact fun _ _ _ => ⟨rfl, rfl⟩
  | succ m ih =>
    intro h1 h2 h3
    rw [sta_succ] at h1 h2
    rw [sta_succ, sta_succ] at h3
    have d1 : (sta k ps g m).done = false := by
      by_contra h; rw [step_done (by simpa using h)] at h1; exact Bool.noConfusion h1
    have d2 : (sta k ps' g' m).done = false := by
      by_contra h; rw [step_done (by simpa using h)] at h2; exact Bool.noConfusion h2
    obtain ⟨a1, -, a3, -⟩ := live_step (hF.sound d1) h1
    obtain ⟨b1, -, b3, -⟩ := live_step (hF'.sound d2) h2
    have a5 := ((hF.sound d1).2 a1).ok.reg
    have b5 := ((hF'.sound d2).2 b1).ok.reg
    rw [a3, b3] at h3
    obtain ⟨c1, c2⟩ := kr_snoc (show kr ((sta k ps g m).record ++ [_]) = kr ((sta k ps' g' m).record ++ [_]) from h3)
    obtain ⟨e1, e2⟩ := ih d1 d2 c1
    obtain ⟨-, e4, e5⟩ := kd_stop a5.cont b5.cont a5.fr.1 b5.fr.1 c2
    rw [sta_succ, sta_succ, a3, b3]
    unfold N40_1Fin.cut
    exact ⟨by show _ ∘ _ = _ ∘ _; rw [e1, e4], by show Curve.join _ _ = Curve.join _ _; rw [e2, e5, e1]⟩

/-- **A determined time of the strands is an own test.** -/
theorem own_test {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : Ω → SwitchRecord} {a : Ω → Stage} {τ : Ω → ℝ≥0} {S : Set Ω} (hr : AEMeasurable (fun ω => (r ω, a ω)) (μ.restrict S))
    (hτ : AEMeasurable τ (μ.restrict S)) (hS : NullMeasurableSet S μ) {q : Ω → Prop} (hq : ∀ᵐ ω ∂μ, q ω)
    (hdet : ∀ ω ω', ω ∈ S → ω' ∈ S → q ω → q ω' → tr (τ ω) (kc (r ω, a ω)) = tr (τ ω) (kc (r ω', a ω')) → τ ω = τ ω') :
    ∃ T : OwnTest, T.valid ∧ ∀ᵐ ω ∂μ, (ω ∈ S → T (r ω) (a ω) = τ ω) ∧
      ((∀ ω' ∈ S, q ω' → tr (τ ω') (kc (r ω', a ω')) ≠ tr (τ ω') (kc (r ω, a ω))) → T (r ω) (a ω) = ⊤) := by
  obtain ⟨T, h1, h2, h3⟩ := exists_test measurable_kc measurable_tr tr_tr (measurable_kc.comp_aemeasurable hr) hτ hS hq hdet
  exact ⟨fun r a => T (r, a), ⟨h1, fun r a b t h => h2 _ _ t (tr_read h)⟩, h3.mono fun ω h => h (r ω, a ω) rfl⟩

end IGBlueprint.Lib.N40_4Fin
