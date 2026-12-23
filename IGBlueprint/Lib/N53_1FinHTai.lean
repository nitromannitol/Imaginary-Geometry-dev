import IGBlueprint.Lib.N53_1FinHTyp

/-!
# Node 53.1, `HitStep`: two lines with one tail

`Tl`: a path runs along a line from some time on. `tail_arg`: two lines with one tail have the same normalized secant arguments there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine logSecants_spec)
open IGBlueprint.Lib.N40_4Fin (LineP)

/-- From the time `t` on, the path `x` runs along the line `f`, in the clock `σ`. -/
structure Tl (x : ℝ → ℂ) (f : ℝ → ℂ) (t : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Ici t)
  mono : StrictMonoOn σ (Ici t)
  top : Tendsto σ atTop atTop
  eq : ∀ s ≥ t, x s = f (σ s)

theorem Tl.later {x f : ℝ → ℂ} {t t' : ℝ} {σ : ℝ → ℝ} (h : Tl x f t σ) (ht : t ≤ t') : Tl x f t' σ :=
  ⟨h.cont.mono (Ici_subset_Ici.2 ht), h.mono.mono (Ici_subset_Ici.2 ht), h.top, fun s hs => h.eq s (ht.trans hs)⟩

/-- **Far to the right the normalized secant argument is the principal one.** -/
theorem secant_principal {f : ℝ → ℂ} (hf : ProperLine f) {s t : ℝ} (h : ∀ s' ≤ s, (f s').re < (f t).re) :
    logSecants univ f s t = (f t - f s).arg := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := logSecants_spec hf
  have hlt : ∀ s' ≤ s, s' < t := fun s' hs => by
    by_contra h4
    exact (h t ((not_lt.1 h4).trans hs)).false
  have hd : ∀ s' ∈ Iic s, (s', t) ∈ secantDomain univ := fun s' hs => ⟨mem_univ _, mem_univ _, hlt s' hs⟩
  have hre : ∀ s' ∈ Iic s, 0 < (f t - f s').re := fun s' hs => by rw [Complex.sub_re]; linarith [h s' hs]
  have hc : ContinuousOn (fun s' => logSecants univ f s' t - (f t - f s').arg) (Iic s) := by
    refine (h1.comp (f := fun s' : ℝ => (s', t)) (by fun_prop) hd).sub fun s' hs => ?_
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun s' => f t - f s') (Complex.continuousAt_arg (Or.inl (hre s' hs)))
      (continuous_const.sub hf.cont).continuousWithinAt
  obtain ⟨s₁, h4, h5⟩ := ((h3 t).and (eventually_le_atBot s)).exists
  have h6 := N29_1.connected_turn_constant isPreconnected_Iic hc (fun s' hs => N27_3Fin.argOf_diff (h2 _ (hd s' hs))
    (N27_3Fin.argOf_arg fun e => by have := hre s' hs; rw [e] at this; simp at this)) (mem_Iic.2 le_rfl) (mem_Iic.2 h5)
  rw [h4, sub_self] at h6
  exact sub_eq_zero.1 h6

/-- Late points of a line are to the right of an initial piece. -/
theorem late_right {f : ℝ → ℂ} (hf : ProperLine f) (s : ℝ) : ∀ᶠ t in atTop, ∀ s' ≤ s, (f s').re < (f t).re := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ s' ≤ s, (f s').re ≤ M := by
    obtain ⟨s₀, h1⟩ := (hf.lo.eventually_le_atBot 0).exists_forall_of_atBot
    obtain ⟨M, h2⟩ := (isCompact_Icc (a := s₀) (b := s)).exists_bound_of_continuousOn (Complex.continuous_re.comp hf.cont).continuousOn
    refine ⟨max 0 M, fun s' hs => ?_⟩
    rcases le_total s' s₀ with h | h
    · exact (h1 s' h).trans (le_max_left _ _)
    · exact ((le_abs_self _).trans (h2 s' ⟨h, hs⟩)).trans (le_max_right _ _)
  filter_upwards [hf.hi.eventually_gt_atTop M] with t ht s' hs using (hM s' hs).trans_lt ht

/-- **Two lines with one tail have the same normalized secant arguments there.** -/
theorem tail_arg {a a' : Passage} {u : ℝ → ℂ} {t : ℝ} {σ σ' : ℝ → ℝ} (ha : LineP a) (ha' : LineP a') (T : Tl u a.pos t σ) (T' : Tl u a'.pos t σ')
    {s s' : ℝ} (hs : t ≤ s) (hss : s < s') : a.arg (σ s) (σ s') = a'.arg (σ' s) (σ' s') := by
  let D : Set (ℝ × ℝ) := {q | t ≤ q.1 ∧ q.1 < q.2}
  have hD : Convex ℝ D := by
    rintro x ⟨a1, a2⟩ y ⟨b1, b2⟩ m n hm hn hmn
    simp only [D, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    constructor
    · have : t = m * t + n * t := by rw [← add_mul, hmn, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left a1 hm, mul_le_mul_of_nonneg_left b1 hn]
    · rcases hm.eq_or_lt with rfl | hm
      · obtain rfl : n = 1 := by linarith
        simpa using b2
      · nlinarith [mul_lt_mul_of_pos_left a2 hm, mul_le_mul_of_nonneg_left b2.le hn]
  have key : ∀ {a : Passage} {σ : ℝ → ℝ}, LineP a → Tl u a.pos t σ → ContinuousOn (fun q : ℝ × ℝ => a.arg (σ q.1) (σ q.2)) D ∧
      (∀ q ∈ D, ArgOf (a.arg (σ q.1) (σ q.2)) (u q.2 - u q.1)) ∧ ∀ᶠ r in atTop, a.arg (σ t) (σ r) = (u r - u t).arg := by
    intro a σ ha T
    obtain ⟨⟨h1, h2⟩, -⟩ := logSecants_spec ha.line
    have hm : ∀ q ∈ D, (σ q.1, σ q.2) ∈ secantDomain univ := fun q hq => ⟨mem_univ _, mem_univ _, T.mono hq.1 (hq.1.trans hq.2.le) hq.2⟩
    rw [ha.arg]
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · exact h1.comp (f := fun q : ℝ × ℝ => (σ q.1, σ q.2)) ((T.cont.comp continuousOn_fst fun q hq => hq.1).prodMk
        (T.cont.comp continuousOn_snd fun q hq => hq.1.trans hq.2.le)) hm
    · rw [T.eq _ hq.1, T.eq _ (hq.1.trans hq.2.le)]; exact h2 _ (hm q hq)
    · filter_upwards [T.top.eventually (late_right ha.line (σ t)), eventually_ge_atTop t] with r h3 h4
      rw [secant_principal ha.line h3, T.eq r h4, T.eq t le_rfl]
  obtain ⟨c1, c2, c3⟩ := key ha T
  obtain ⟨d1, d2, d3⟩ := key ha' T'
  obtain ⟨r, h1, h2, h3⟩ := (c3.and (d3.and (eventually_gt_atTop t))).exists
  have h4 : a.arg (σ s) (σ s') - a'.arg (σ' s) (σ' s') = a.arg (σ t) (σ r) - a'.arg (σ' t) (σ' r) := N29_1.connected_turn_constant hD.isPreconnected (c1.sub d1) (fun q hq => N27_3Fin.argOf_diff (c2 q hq) (d2 q hq))
    (show (s, s') ∈ D from ⟨hs, hss⟩) (show (t, r) ∈ D from ⟨le_rfl, h3⟩)
  rw [h1, h2, sub_self] at h4
  exact sub_eq_zero.1 h4

end IGBlueprint.Lib.N53_1Fin
