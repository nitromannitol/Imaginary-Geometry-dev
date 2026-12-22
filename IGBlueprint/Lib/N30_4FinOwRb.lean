import IGBlueprint.Lib.N30_4FinOwRa
import IGBlueprint.Lib.N30_2FinB2Sig
import IGBlueprint.Lib.N27_1Q14Hist

/-!
# Node 30.4, `OwnRight`, in the plane

`hist_read`: the history of the plane ray at a fixed time is a function of its past. `plane_case`: an event which is known from the
history of a plane sample at every later time is known from the history at `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinOwR
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2FinB2 IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N24_3Fin (leftSet leftSet_meas left_known)
open IGBlueprint.Lib.N25_1Fin (Full)
open IGBlueprint.Lib.N27_1Q1 (absT angT meas_absT meas_angT absT_eq angT_eq)

/-- The history at the time `s` of the sequence of a plane ray. -/
def Hh (s : ℝ) (e : PlaneRay) : Ray := fun m =>
  (e.addIndex (-turn (e.U (min (lv 0 e) s)))).absolute (min (lv m e) s)

/-- The exit time from a stage, cut at `s`, read from the ray up to `s`. -/
def cx (m : ℕ) (s : ℝ) (b : PlaneRay) : ℝ :=
  if b ∈ leftSet (exhauster ⊤ m) then onGood (fun e => e.exitTime (exhauster ⊤ m)) b else s

theorem measurable_cx (m : ℕ) (s : ℝ) : Measurable (cx m s) :=
  Measurable.ite (leftSet_meas _) (measurable_onGood (f := fun e => e.exitTime (exhauster ⊤ m)) (measurable_exitTime _)) measurable_const

theorem cx_eq {e : PlaneRay} (he : Full e) (m : ℕ) (s : ℝ) (j : ℤ) :
    cx m s ((e.addIndex j).absolute s) = min (lv m e) s := by
  have hE := N29_1.exhauster_top.1 m
  have hG : (e.addIndex j).absolute s ∈ Good := good_absolute (N26_1Fin.good_addIndex he.st.1 _) _
  have hL : Leaves (exhauster ⊤ m) (e.addIndex j) := he.lv _ hE.1.1 hE.1.2.2.1
  have hu : (e.addIndex j).exitTime (exhauster ⊤ m) = lv m e := rfl
  unfold cx
  by_cases h : lv m e ≤ s
  · rw [ite_eq_left (show _ ∈ leftSet _ from ⟨hG, (left_known hL s).1 (hu.le.trans h)⟩), onGood_eq hG, min_eq_left h,
      exitTime_congr (SamePast.absolute _ s) hL (hu.le.trans h)]
    rfl
  · rw [ite_eq_right (show ¬ _ ∈ leftSet _ from fun hh => h (hu.ge.trans ((left_known hL s).2 hh.2))), min_eq_right (not_le.1 h).le]

variable {p : Seed}

theorem ae_full (hp : p.good) : ∀ᵐ e ∂p.rayLaw, Full e := by
  have : Fact p.good := ⟨hp⟩
  filter_upwards [N21_2Fin.ae_canonical (p := p), ae_rayLaw_starts hp] with e h1 h2
  exact N25_1Fin.full_of h1.1 h2.1 h2.2.2.2

/-- **The history at a fixed time is read from the past.** -/
theorem hist_read (hp : p.good) (s : ℝ) :
    ∃ g : (ℝ → ℂ × ℝ × ℂ) → Ray, Measurable g ∧ ∀ᵐ e ∂p.rayLaw, g (e.past s) = Hh s e := by
  have hf := ae_full hp
  have hG : ∀ᵐ e ∂p.rayLaw, e ∈ Good := hf.mono fun e he => he.st.1
  have hprob : IsProbabilityMeasure p.rayLaw := (N21_2Fin.planeLaw hp).1
  obtain ⟨g, hg, hgE⟩ := read_lift (P := p.rayLaw) hG (σ := fun _ => s) aemeasurable_const 0 0
  have hD : Measurable fun y : ℝ → ℂ × ℝ × ℂ => g (s, y) := hg.comp measurable_prodMk_left
  refine ⟨fun y m => (absT (cx m s (g (s, y)), g (s, y))).addIndex (-turn (angT (cx 0 s (g (s, y)), g (s, y)))),
    measurable_pi_iff.2 fun m => measurable_addIndexP.comp (Measurable.prodMk ?_ ?_), ?_⟩
  · exact (measurable_of_countable fun n : ℤ => -n).comp (measurable_turn.comp (meas_angT.comp
      (((measurable_cx 0 s).comp hD).prodMk hD)))
  · exact meas_absT.comp (((measurable_cx m s).comp hD).prodMk hD)
  filter_upwards [hgE, hf] with e h1 h2
  set A := turn (e.U (min 0 s))
  have hDe : g (s, e.past s) = (e.addIndex (0 - A)).absolute s := h1.symm
  have hgood : g (s, e.past s) ∈ Good := by
    rw [hDe]; exact good_absolute (N26_1Fin.good_addIndex h2.st.1 _) _
  funext m
  show (absT (cx m s (g (s, e.past s)), g (s, e.past s))).addIndex
    (-turn (angT (cx 0 s (g (s, e.past s)), g (s, e.past s)))) = _
  rw [absT_eq hgood, angT_eq hgood, hDe, cx_eq h2, cx_eq h2, absolute_absolute _ (min_le_right _ _)]
  have h3 : ((e.addIndex (0 - A)).absolute s).U (min (lv 0 e) s) =
      e.U (min (lv 0 e) s) + ((0 - A : ℤ) : ℝ) * fullTurn := by
    show e.U (min s (min (lv 0 e) s)) + _ = _
    rw [min_eq_right (min_le_right _ _)]
  rw [h3, turn_add, ← addIndex_absolute, N25_1Fin.addIndex_addIndex]
  unfold Hh
  congr 2
  ring

theorem measurable_past (t : ℝ) : Measurable fun e : PlaneRay => e.past t := by
  refine measurable_pi_iff.2 fun s => ?_
  exact ((N21_2.continuous_cis.measurable.comp (measurable_rayU _)).prodMk ((measurable_rayX _).prodMk (measurable_rayη _)))

/-- Every time is before the exit from a late stage. -/
theorem late {e : PlaneRay} (he : Full e) (t : ℝ) : ∃ m, t < lv m e := by
  have h1 : IsCompact (closure (e.η '' Iic t)) := by
    obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ s ≤ S, e.η s ∈ Metric.ball (0 : ℂ) 1 := by
      have := Starts.tendsto he.st (Metric.ball_mem_nhds (0 : ℂ) one_pos)
      rwa [Filter.mem_map, Filter.mem_atBot_sets] at this
    refine Bornology.IsBounded.isCompact_closure ?_
    have h2 : Bornology.IsBounded (e.η '' Icc (min S t) t) := (isCompact_Icc.image he.st.1.2.1).isBounded
    refine ((Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).union h2).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    by_cases hst : s ≤ min S t
    · exact Or.inl (hS s (hst.trans (min_le_left _ _)))
    · exact Or.inr ⟨s, ⟨(not_le.1 hst).le, hs⟩, rfl⟩
  obtain ⟨m, hm⟩ := N29_1.exists_exhauster_of_isCompact h1
  have hE := N29_1.exhauster_top.1 m
  refine ⟨m, ?_⟩
  by_contra hle
  exact (he.lv _ hE.1.1 hE.1.2.2.1).1 (hm (subset_closure ⟨_, not_lt.1 hle, rfl⟩))

/-- The past is read from the history. -/
theorem past_hist {e : PlaneRay} (he : Full e) (t : ℝ) (C : Set (ℝ → ℂ × ℝ × ℂ)) : e.past t ∈ C ↔
    Hh t e ∈ ⋃ m, {a : Ray | a m ∉ leftSet (exhauster ⊤ m) ∧ (a m).past t ∈ C} := by
  have key : ∀ m, Hh t e m ∉ leftSet (exhauster ⊤ m) → (Hh t e m).past t = e.past t := fun m hm => by
    have hE := N29_1.exhauster_top.1 m
    set j := -turn (e.U (min (lv 0 e) t))
    have hL : Leaves (exhauster ⊤ m) (e.addIndex j) := he.lv _ hE.1.1 hE.1.2.2.1
    have h1 : t < lv m e := by
      by_contra h
      refine hm ⟨good_absolute (N26_1Fin.good_addIndex he.st.1 _) _, ?_⟩
      show ∃ u, ((e.addIndex j).absolute (min (lv m e) t)).η u ∉ _
      rw [min_eq_left (not_lt.1 h)]
      exact (left_known hL _).1 (show (e.addIndex j).exitTime _ ≤ lv m e from le_rfl)
    have h2 : Hh t e m = (e.addIndex j).absolute t := by
      show (e.addIndex j).absolute (min (lv m e) t) = _
      rw [min_eq_right h1.le]
    rw [h2]
    funext s
    have h3 : min t (min s t) = min s t := min_eq_right (min_le_right _ _)
    show (cis (e.U (min t (min s t)) + (j : ℝ) * fullTurn), e.X (min t (min s t)), e.η (min t (min s t))) =
      (cis (e.U (min s t)), e.X (min s t), e.η (min s t))
    rw [h3, N26_1Fin.cis_add_turns]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := late he t
    have h1 : Hh t e m ∉ leftSet (exhauster ⊤ m) := fun hh => by
      have hE := N29_1.exhauster_top.1 m
      obtain ⟨u, hu⟩ := hh.2
      refine hu ((he.lv _ hE.1.1 hE.1.2.2.1).2 _ ?_)
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt hm
    exact mem_iUnion.2 ⟨m, h1, by rw [key m h1]; exact h⟩
  · intro h
    obtain ⟨m, h1, h2⟩ := mem_iUnion.1 h
    rwa [key m h1] at h2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The history of a plane sample is continuous from the right.** -/
theorem plane_case {z : ℂ} {c : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} {e : Ω → PlaneRay} {I : Ω → ℤ}
    (S : Smp P p z c h γ e I) {A : Set Ω} {t : ℝ}
    (hA : ∀ s > t, Known P (observed fun x => Ray.history ⊤ (γ x) s) A) :
    Known P (observed fun x => Ray.history ⊤ (γ x) t) A := by
  have hp := S.good
  have hae : AEMeasurable e P := measurable_fst.comp_aemeasurable S.law.1
  have hle : P.map e = p.rayLaw := by
    have h1 := congrArg (fun Q => Q.map Prod.fst) S.law.2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable S.law.1] at h1
    exact h1.trans (N24_5.Closed.map_fst_entrance hp)
  have hist : ∀ s, ∀ᵐ x ∂P, Ray.history ⊤ (γ x) s = Hh s (e x) := fun s => by
    filter_upwards [S.full, S.seq] with x h1 h2
    funext m
    rw [h2, hist_seq h1]; rfl
  have push : ∀ {R : PlaneRay → Prop}, (∀ᵐ a ∂p.rayLaw, R a) → ∀ᵐ x ∂P, R (e x) := fun hR => by
    rw [← hle] at hR; exact ae_of_ae_map hae hR
  choose g hg hgE using hist_read hp
  choose D hD hDe using fun s : {s // t < s} => N21_2FinK.known_iff.1 (hA s.1 s.2)
  let B : {s // t < s} → Set PlaneRay := fun s => {a | g s.1 (a.past s.1) ∈ D s}
  have hB : ∀ s, MeasurableSet (B s) := fun s => ((hg s.1).comp (measurable_past s.1)) (hD s)
  have hAB : ∀ s, ∀ᵐ x ∂P, x ∈ A ↔ e x ∈ B s := fun s => by
    filter_upwards [hDe s, hist s.1, push (hgE s.1)] with x h1 h2 h3
    rw [h1, h2, ← h3]; rfl
  let s₀ : {s // t < s} := ⟨t + 1, by linarith⟩
  have h1 : Known p.rayLaw (observed fun a : PlaneRay => a.past t) (B s₀) := by
    refine plane_right hp fun s hs => N21_2FinK.known_iff.2 ⟨g s ⁻¹' D ⟨s, hs⟩, hg s (hD ⟨s, hs⟩), ?_⟩
    show ∀ᵐ a ∂p.rayLaw, a ∈ B s₀ ↔ a ∈ B ⟨s, hs⟩
    rw [← hle]
    refine (ae_map_iff hae ((hB s₀).iff (hB ⟨s, hs⟩))).2 ?_
    filter_upwards [hAB s₀, hAB ⟨s, hs⟩] with x h1 h2 using h1.symm.trans h2
  obtain ⟨C, hC, hCe⟩ := N21_2FinK.known_iff.1 h1
  refine N21_2FinK.known_iff.2 ⟨⋃ m, {a : Ray | a m ∉ leftSet (exhauster ⊤ m) ∧ (a m).past t ∈ C},
    MeasurableSet.iUnion fun m => ?_, ?_⟩
  · exact ((measurable_pi_apply m) (leftSet_meas _)).compl.inter (((measurable_past t).comp (measurable_pi_apply m)) hC)
  · filter_upwards [hAB s₀, push hCe, hist t, S.full] with x h1 h2 h3 h4
    rw [h1, h2, h3]
    exact past_hist h4 t C

end IGBlueprint.Lib.N30_4FinOwR
