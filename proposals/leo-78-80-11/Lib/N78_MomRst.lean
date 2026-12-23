import IGBlueprint.Lib.N78_MomTxt
import IGBlueprint.Lib.N79_1RulEdmInn
import IGBlueprint.Lib.N79_1CovHlf
import IGBlueprint.Lib.N79_1CloMrk
import IGBlueprint.Lib.N65_1FinArmSmp
import IGBlueprint.Lib.S2_ReadUpGen

/-!
# Node 78.1, `ContMergeStep`: the boundary line

`ae_chordX`: the boundary line of a legal word is simple, from 0 to the pole. `ae_runs`: near each time it is a piece of a disc ray or of a boundary line.
`rest_runs`: so is its part from a time on. `ae_rays_apart`, `ae_lines_apart`: these pieces do not branch. `go_on`: two curves which are equal up to a
point, and are pieces of the same kind there, go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mom

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N79_1Pos (discRay subarc_eq further_of_noBranch)
open IGBlueprint.Lib.N79_1Cov (discOut)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

variable {q : ℝ} {w : Word}

theorem ready_steps (hq : flowing q) (hw : w.legal) : ((N7_1H.stepsOf q w).word q 0 0).ready :=
  N11_1FinWord.ready_norm hq.1 (N5_2.ready_of_legal hw)

theorem law_eq : (N7_1H.stepsOf q w).law = w.field q := N43_2Fin.law_stepsOf w

/-- **The boundary line** is a simple chord. -/
theorem ae_chordX (hq : flowing q) (hw : w.legal) : ∀ᵐ h ∂w.field q,
    (graphPath q w h).Simple ∧ (graphPath q w h).run 1 = pole ∧ (graphPath q w h).trace ⊆ closure half := by
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hP : IsProbabilityMeasure (paired q w) := N18_1Fin.isProb_paired hq.1 hw.1
  have h1 := IGBlueprint.R11w.Redrawn.ae_chord_up hk hw
  rw [← N15_6.paired_fst hq.1 hw.1] at h1
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
  have h3 : ∀ᵐ x ∂paired q w, (graphPath q w x.2).Simple ∧ halfChord (graphPath q w x.2) := by
    filter_upwards [h2, (N47_3Fin.graph_spec hq.1 hw.1).2] with x a b
    rw [b]; exact ⟨a.1, a.2.1⟩
  have h4 := N79_1Image.ae_map_of_standard (f := Prod.snd) measurable_snd.aemeasurable
    (P := fun h : HField => (graphPath q w h).Simple ∧ halfChord (graphPath q w h)) h3
  rw [N4_1.paired_snd' hq.1 hw.1] at h4
  filter_upwards [h4] with h a
  exact ⟨a.1, a.2.2.1, a.2.2.2⟩

/-- **The boundary line runs along disc rays and boundary lines.** -/
theorem ae_runs (hq : flowing q) (hw : w.legal) : ∀ᵐ h ∂w.field q,
    (∀ s ∈ Ioo (0:ℝ) 1, (graphPath q w h).run s ∈ half → OnRay q h (graphPath q w h) s) ∧
      ∀ s ∈ Ioo (0:ℝ) 1, ∀ y : ℝ, (graphPath q w h).run s = realPt y → OnLine q w h (graphPath q w h) s := by
  have hb : (N7_1H.stepsOf q w).valid := N7_1H.stepsOf_valid _ _
  have hr := ready_steps hq hw
  obtain ⟨z, hz, hzr⟩ := N79_1Clo.exists_rat_dense hWin N43_1Fin.half_greenian.1.1
  have e : ∀ h, (N7_1H.stepsOf q w).line q 0 0 h = graphPath q w h := N65_1Fin.ArmS.line_zero hq.1 hw.1
  have h1 := N79_1Edm.ae_inner hq hb hr hz
  have h2 := N79_1Cov.coverHalf q hq _ hb 0 0 hr
  have h3 := N79_1Clo.markHalf q hq _ hb 0 0 hr
  rw [law_eq] at h1 h2 h3
  filter_upwards [h1, h2, h3, ae_chordX hq hw] with h a1 a2 a3 a4
  rw [e] at a1 a2 a3
  have a1' := a1 a4.1
  rw [zero_mul, N21_2Fin.shift_zero] at a1'
  refine ⟨fun s hs hsH => ?_, fun s hs y hy => ?_⟩
  · obtain ⟨v, hv, ev⟩ := hsH
    obtain ⟨i, c, δ, η, ε, k1, k2, k3, k4, k5, x, y, l1, l2, l3, l4, l5⟩ := a1' s hs H QuantumZipper.isOpen_H subset_rfl v hv ev.symm
    exact ⟨(c, z i, δ, η, ε), ⟨k1, hzr i, k2, k3, k4, k5⟩, x, y, l1, l2, l3, l4, l5⟩
  · obtain ⟨x', -, k2, a, b, l1, l2, l3, l4, l5⟩ := a2.2 s hs y hy (a3 s hs y hy) 1 one_pos
    exact ⟨x', 1, one_pos, k2, a, b, l1, l2, l3, l4, l5⟩

/-- **Disc rays do not branch.** -/
theorem ae_rays_apart (hq : flowing q) : ∀ᵐ h ∂w.field q, ∀ d d' : ℂ × ℂ × ℚ × ℚ × ℚ, OkDisc d → OkDisc d' →
    ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h).part u v).Simple →
        ((discRay q d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 h).part u' v').Simple →
          NoBranch ((discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h).part u v)
            ((discRay q d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 h).part u' v') := by
  have hc : {d : ℂ × ℂ × ℚ × ℚ × ℚ | OkDisc d}.Countable := by
    refine (countable_range fun q : ((ℚ × ℚ) × (ℚ × ℚ)) × ℚ × ℚ × ℚ =>
      (((q.1.1.1 : ℂ) + (q.1.1.2 : ℂ) * Complex.I, (q.1.2.1 : ℂ) + (q.1.2.2 : ℂ) * Complex.I, q.2) : ℂ × ℂ × ℚ × ℚ × ℚ)).mono ?_
    rintro ⟨a, z, d⟩ ⟨⟨u, v, h⟩, ⟨u', v', h'⟩, -⟩
    exact ⟨(((u, v), (u', v')), d), by rw [show a = _ from h, show z = _ from h']⟩
  have h1 := (ae_ball_iff (μ := w.field q) (p := fun h d (_ : d ∈ {d : ℂ × ℂ × ℚ × ℚ × ℚ | OkDisc d}) => ∀ d' ∈ {d : ℂ × ℂ × ℚ × ℚ × ℚ | OkDisc d},
    ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h).part u v).Simple →
        ((discRay q d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 h).part u' v').Simple →
          NoBranch ((discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h).part u v)
            ((discRay q d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 h).part u' v')) hc).2 fun d hd => (ae_ball_iff hc).2 fun d' hd' => by
    have h2 := N79_1Edm.ae_rays hq (N7_1H.stepsOf_valid q w) 0 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 (ball_subset_closedBall.trans hd.2.2.2.2.2)
      hd'.2.2.1 hd'.2.2.2.1 hd'.2.2.2.2.1 (ball_subset_closedBall.trans hd'.2.2.2.2.2)
    rw [law_eq] at h2
    filter_upwards [h2] with h a
    rwa [N21_2Fin.shift_zero] at a
  exact h1.mono fun h a d d' hd hd' => a d hd d' hd'

/-- **Boundary lines do not branch.** -/
theorem ae_lines_apart (hq : flowing q) : ∀ᵐ h ∂w.field q, ∀ (x x' : ℚ) (S S' : Set Sph),
    (((N7_1H.stepsOf q w).line q x 0 h).through S).Simple → (((N7_1H.stepsOf q w).line q x' 0 h).through S').Simple →
      NoBranch (((N7_1H.stepsOf q w).line q x 0 h).through S) (((N7_1H.stepsOf q w).line q x' 0 h).through S') := by
  simp only [ae_all_iff (ι := ℚ)]
  intro x x'
  have h1 := N79Edges.noBranch_lines hq (N7_1H.stepsOf_valid q w) (x : ℝ) (x' : ℝ) 0
  rwa [law_eq] at h1

/-- The lines from rational points are simple. -/
theorem ae_lines_simple (hq : flowing q) : ∀ᵐ h ∂w.field q, ∀ x : ℚ, ((N7_1H.stepsOf q w).word q x 0).ready →
    ((N7_1H.stepsOf q w).line q x 0 h).Simple := by
  simp only [ae_all_iff]
  intro x hx
  have h1 := N79_1Clo.line_geom hq (N7_1H.stepsOf_valid q w) hx
  rw [law_eq] at h1
  exact h1.mono fun _ a => a.1

/-- A curve which goes on along a piece of another one, moved to the part from a time on. -/
theorem part_moves {X A : Curve} (hX : X.Simple) {τ : ℝ} (hτ : τ ∈ Ico (0:ℝ) 1) (hA : A = X.part τ 1) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ σ ∈ Ioo (0:ℝ) 1, X.run σ = A.run s ∧ ∀ a' b' : ℝ, 0 ≤ a' → a' < σ → σ < b' → b' ≤ 1 →
      ∃ a₁ b₁ : ℝ, 0 ≤ a₁ ∧ a₁ < s ∧ s < b₁ ∧ b₁ ≤ 1 ∧ (A.part a₁ b₁).subarc (X.part a' b') := by
  have hAs : A.Simple := hA ▸ N4_5B.simple_part hX hτ.1 hτ.2 le_rfl
  exact N79_1Pos.time_in hAs hX le_rfl hs.1 hs.2 le_rfl
    (by rw [N1_1.part_zero_one, hA]; exact ⟨τ, ⟨hτ.1, hτ.2.le⟩, 1, ⟨hτ.2.le, le_rfl⟩, rfl⟩)

/-- The kind of the piece at a time passes to a part. -/
theorem ray_moves {X A : Curve} (hX : X.Simple) {τ : ℝ} (hτ : τ ∈ Ico (0:ℝ) 1) (hA : A = X.part τ 1) {h : HField}
    (hR : ∀ s ∈ Ioo (0:ℝ) 1, X.run s ∈ half → OnRay q h X s) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hsH : A.run s ∈ half) : OnRay q h A s := by
  obtain ⟨σ, hσ, e, hb⟩ := part_moves hX hτ hA hs
  obtain ⟨d, hd, x, y, l1, l2, l3, l4, l5⟩ := hR σ hσ (e ▸ hsH)
  obtain ⟨a, b, k1, k2, k3, k4, k5⟩ := hb x y l1 l2 l3 l4
  exact ⟨d, hd, a, b, k1, k2, k3, k4, N63_1Fin.subarc_trans k5 l5⟩

theorem line_moves {X A : Curve} (hX : X.Simple) {τ : ℝ} (hτ : τ ∈ Ico (0:ℝ) 1) (hA : A = X.part τ 1) {h : HField}
    (hR : ∀ s ∈ Ioo (0:ℝ) 1, ∀ y : ℝ, X.run s = realPt y → OnLine q w h X s) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {y : ℝ} (hsH : A.run s = realPt y) :
    OnLine q w h A s := by
  obtain ⟨σ, hσ, e, hb⟩ := part_moves hX hτ hA hs
  obtain ⟨d, r, hr, hd, x, y, l1, l2, l3, l4, l5⟩ := hR σ hσ y (e.trans hsH)
  obtain ⟨a, b, k1, k2, k3, k4, k5⟩ := hb x y l1 l2 l3 l4
  exact ⟨d, r, hr, hd, a, b, k1, k2, k3, k4, N63_1Fin.subarc_trans k5 l5⟩

/-- **Two curves which are equal up to a point go on together** when their pieces there do not branch. -/
theorem go_on {A C : Curve} (hA : A.Simple) (hC : C.Simple) (h0 : A.run 0 = C.run 0) {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : A.run '' Icc 0 s = C.run '' Icc 0 t) {a b a' b' : ℝ} (ha : 0 ≤ a) (has : a < s) (hsb : s < b) (hb : b ≤ 1) (ha' : 0 ≤ a') (hat : a' < t)
    (htb : t < b') (hb' : b' ≤ 1) (hn : NoBranch (A.part a b) (C.part a' b')) :
    ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc t 1, A.run '' Icc s u = C.run '' Icc t v := by
  have h1 := N79_1Nest.part_eq_part hA hC ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ he h0
  obtain ⟨u, hu, v, hv, e⟩ := further_of_noBranch hA hC hs ht h1 ha has hsb hb ha' hat htb hb' hn
  have hu0 : 0 ≤ u := hs.1.le.trans hu.1.le
  have hv0 : 0 ≤ v := ht.1.le.trans hv.1.le
  have e1 : A.run '' Icc 0 u = C.run '' Icc 0 v := by
    rw [← N15_1.trace_part A le_rfl hu0 hu.2, e, N15_1.trace_part C le_rfl hv0 hv.2]
  refine ⟨u, hu, v, hv, ?_⟩
  -- a point of the arc after `s` is not before `s`, up to the point at `s`
  have key : ∀ {A C : Curve}, A.Simple → C.Simple → ∀ {s t u v : ℝ}, 0 ≤ s → s ≤ u → u ≤ 1 → 0 ≤ t → t ≤ v → v ≤ 1 → A.run '' Icc 0 s = C.run '' Icc 0 t →
      A.run '' Icc 0 u = C.run '' Icc 0 v → A.run s = C.run t → A.run '' Icc s u ⊆ C.run '' Icc t v := by
    intro A C hA hC s t u v hs hsu hu ht htv hv e e' e0
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', hr', er⟩ : A.run r ∈ C.run '' Icc 0 v := e' ▸ mem_image_of_mem _ ⟨hs.trans hr.1, hr.2⟩
    rcases le_total t r' with h | h
    · exact ⟨r', ⟨h, hr'.2⟩, er⟩
    · obtain ⟨x, hx, ex⟩ : C.run r' ∈ A.run '' Icc 0 s := e.symm ▸ mem_image_of_mem _ ⟨hr'.1, h⟩
      have hxr : x = r := hA ⟨hx.1, hx.2.trans (hsu.trans hu)⟩ ⟨hs.trans hr.1, hr.2.trans hu⟩ (ex.trans er)
      have hrs : r = s := le_antisymm (hxr ▸ hx.2) hr.1
      exact ⟨t, ⟨le_rfl, htv⟩, by rw [hrs, e0]⟩
  have hst : A.run s = C.run t := N79_1Nest.finish_eq hA hC le_rfl hs.1.le hs.2.le le_rfl ht.1.le ht.2.le he h0
  exact Subset.antisymm (key hA hC hs.1.le hu.1.le hu.2 ht.1.le hv.1.le hv.2 he e1 hst) (key hC hA ht.1.le hv.1.le hv.2 hs.1.le hu.1.le hu.2 he.symm e1.symm hst.symm)

end IGBlueprint.Lib.N78_Mom
