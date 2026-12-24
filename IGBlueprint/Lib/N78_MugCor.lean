import IGBlueprint.Lib.N78_MugWrd
import IGBlueprint.Lib.N78_MtoGeo
import IGBlueprint.Lib.N78_2Measure
import IGBlueprint.Lib.N79_1RulMovDsk

/-!
# Node 78.1: `terminalWord_exists`

Every chamber at the outer edge has a tight terminal word, whatever its exit on the edge is. On each side of the chart the edge is met from some
point on, or never: this happens when the exit is a corner of the edge interval of the chamber. On a side of the second kind the word is the word of the banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Real
open scoped Classical

namespace IGBlueprint.Lib.N78_Mug

open IGBlueprint IGBlueprint.Lib

variable {I : AnnularCut} {A B : Curve} {D : Chamber} {p : PairParameters}

/-- **The edge is met on one side of the chart from some point on, or never.** -/
theorem side_cases {g : SphereMap} {U : Region} {a b : Sph} (hg : StripChart g U a b) {M : ℝ} (hp : pole ∉ closure U) (ha : a ∉ N78_2Host.line M)
    (s : Side) (hup : ∀ x t : ℝ, g (realPt x) ∈ N78_2Host.line M → 1 ≤ t → g (realPt (t * x)) ∈ N78_2Host.line M) :
    (∃ T > 0, ∀ r, 0 ≤ r → (g (realPt (s.sign * r)) ∈ N78_2Host.line M ↔ T ≤ r)) ∨ ∀ r, 0 ≤ r → g (realPt (s.sign * r)) ∉ N78_2Host.line M := by
  by_cases h : ∃ r, 0 ≤ r ∧ g (realPt (s.sign * r)) ∈ N78_2Host.line M
  swap
  · right; push Not at h; exact h
  left
  obtain ⟨r, h0, h1⟩ := h
  have r0 : 0 < r := by
    refine h0.lt_of_ne fun e => ha ?_
    rw [← e, mul_zero] at h1
    exact hg.1.2.1 ▸ h1
  refine N78_2Mark.far_threshold hg hp ha s hup ?_
  filter_upwards [eventually_ge_atTop r] with t ht
  have := hup _ (t / r) h1 ((one_le_div r0).2 ht)
  rwa [show t / r * (s.sign * r) = s.sign * t by field_simp] at this

/-- The new marks on a side which meets the edge (the proof is that of `N78_2Mark.exists_farWord`). -/
theorem side_far {g : SphereMap} {U : Region} {a b : Sph} (hg : StripChart g U a b) {M : ℝ}
    (hp : pole ∉ closure U) (Ch : Set ℝ) (hCh : ∀ R, (Ch ∩ Icc (-R) R).Finite) (F : ℝ → ℝ)
    (hF : ∀ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → F y' = F y) (s : Side) {T : ℝ} (hT0 : 0 < T)
    (hT : ∀ r, 0 ≤ r → (g (realPt (s.sign * r)) ∈ N78_2Host.line M ↔ T ≤ r)) :
    ∃ (J : Finset ℝ) (f : ℝ → ℝ), (∀ r r', T ≤ r → r ≤ r' → (∀ a ∈ J, a ∉ Icc r r') → f r' = f r) ∧
      ∀ r u : ℝ, 0 ≤ r → g (realPt (s.sign * r)) = pt ((M : ℂ) + u * Complex.I) → u ∉ Ch → T ≤ r ∧ r ∉ J ∧ f r = F u := by
  set y : ℝ → ℝ := fun (r : ℝ) => (value (g (realPt (s.sign * r)))).im with hy
  have mem : ∀ (r : ℝ), g (realPt (s.sign * r)) ∈ closure U := fun r => by
    rw [← N78_2Mark.chart_image hg]; exact mem_image_of_mem g (N78_2Mark.realPt_mem_closure _)
  have far : ∀ (r : ℝ), T ≤ r → g (realPt (s.sign * r)) = pt ((M : ℂ) + y r * Complex.I) := by
    intro r h
    obtain ⟨z, hz, e⟩ := (hT r (hT0.le.trans h)).2 h
    have : y r = z.im := by simp only [hy, ← e]; rfl
    rw [← e, this]
    congr 1
    exact Complex.ext (by simpa using hz) (by simp)
  have hcont : Continuous fun r : ℝ => g (realPt (s.sign * r)) :=
    hg.1.1.2.comp_continuous (OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
      fun r => N78_2Mark.realPt_mem_closure _
  have hinj : InjOn y (Ici T) := by
    intro r hr r' hr' h
    have e : g (realPt (s.sign * r)) = g (realPt (s.sign * r')) := by
      rw [far r hr, far r' hr', h]
    have h1 := hg.2 (N78_2Mark.realPt_mem_closure _) (N78_2Mark.realPt_mem_closure _) e
    have h2 : s.sign * r = s.sign * r' := by
      have := OnePoint.coe_injective h1
      exact_mod_cast this
    exact sg_inj h2
  have yc : ContinuousOn y (Ici T) := by
    intro r hr
    have h1 : Tendsto (fun r' => g (realPt (s.sign * r'))) (𝓝[Ici T] r) (𝓝 (pt ((M : ℂ) + y r * Complex.I))) := by
      rw [← far r hr]
      exact (hcont.tendsto r).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r' => (M : ℂ) + y r' * Complex.I) (𝓝[Ici T] r) (𝓝 ((M : ℂ) + y r * Complex.I)) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h1.congr' ?_)
      exact eventually_nhdsWithin_of_forall fun r' hr' => far r' hr'
    have h3 := (Complex.continuous_im.tendsto _).comp h2
    have e : (Complex.im ∘ fun r' => (M : ℂ) + y r' * Complex.I) = y := by
      funext r'; simp
    rw [e] at h3
    have e2 : ((M : ℂ) + y r * Complex.I).im = y r := by simp
    rw [e2] at h3
    exact h3
  have bdd : ∃ R, ∀ r, T ≤ r → |y r| ≤ R := by
    have hc : IsCompact (closure U) := isClosed_closure.isCompact
    have h1 : IsCompact (value '' closure U) := by
      refine hc.image_of_continuousOn fun p hpm => ?_
      have hne : p ≠ pole := fun e => hp (e ▸ hpm)
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
      refine (OnePoint.continuousAt_coe.2 ?_).continuousWithinAt
      exact continuousAt_id
    obtain ⟨R, hR⟩ := h1.isBounded.exists_norm_le
    exact ⟨R, fun r _ => (Complex.abs_im_le_norm _).trans (hR _ (mem_image_of_mem _ (mem r)))⟩
  obtain ⟨R, hR⟩ := bdd
  have fin : {r | T ≤ r ∧ y r ∈ Ch}.Finite := by
    refine Set.Finite.of_finite_image (f := y) ((hCh R).subset ?_) (hinj.mono fun r h => h.1)
    rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, abs_le.1 (hR r h1)⟩
  refine ⟨fin.toFinset, fun r => F (y r), ?_, ?_⟩
  · intro r r' hr hrr hn
    refine hF _ _ fun z hz hzc => ?_
    have hsub : uIcc r r' ⊆ Ici T := by
      rw [uIcc_of_le hrr]; exact fun u hu => hr.trans hu.1
    obtain ⟨u, hu, e⟩ := intermediate_value_uIcc (yc.mono hsub) hz
    have hu' : u ∈ Icc r r' := uIcc_of_le hrr ▸ hu
    exact hn u (fin.mem_toFinset.2 ⟨hr.trans hu'.1, e ▸ hzc⟩) hu'
  · intro r u hr he hu
    have hTr : T ≤ r := (hT r hr).1 (he ▸ ⟨_, by simp, rfl⟩)
    have hyu : y r = u := by
      simp only [hy, he]
      show ((M : ℂ) + u * Complex.I).im = u
      simp
    refine ⟨hTr, ?_, by simp only [hyu]⟩
    rw [fin.mem_toFinset]
    exact fun h => hu (hyu ▸ h.2)

/-- Behind some point a word has no marks. -/
theorem side_end (v : Word) (s : Side) : ∃ T > 0, ∀ r, T ≤ r → v.cum s r = v.cum s T := by
  obtain ⟨T, hT⟩ := ((v.atSide s).toFinset.image fun m => |m.1|).exists_le
  refine ⟨max T 1, lt_max_of_lt_right one_pos, fun r hr => N78_2Mark.cum_eq_of_no_mark v s hr fun m hm h => ?_⟩
  exact absurd h.1 (not_lt.2 ((hT _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hm))).trans (le_max_left _ _)))

/-- `N78_2Mark.exists_farWord` when the edge may be missing on a side. -/
theorem exists_farWord' {g : SphereMap} {U : Region} {a b : Sph} (hg : StripChart g U a b) {M : ℝ}
    (hp : pole ∉ closure U) (Ch : Set ℝ) (hCh : ∀ R, (Ch ∩ Icc (-R) R).Finite) (F : Side → ℝ → ℝ)
    (hF : ∀ s y y', (∀ z ∈ uIcc y y', z ∉ Ch) → F s y' = F s y)
    (hT : ∀ s : Side, (∃ T > 0, ∀ r, 0 ≤ r → (g (realPt (s.sign * r)) ∈ N78_2Host.line M ↔ T ≤ r)) ∨ ∀ r, 0 ≤ r → g (realPt (s.sign * r)) ∉ N78_2Host.line M)
    (v : Word) (hv : v.ready) :
    ∃ w : Word, w.ready ∧ (∀ s r, 0 ≤ r → g (realPt (s.sign * r)) ∉ N78_2Host.line M → w.cum s r = v.cum s r) ∧
      ∀ (s : Side) (r u : ℝ), 0 ≤ r → g (realPt (s.sign * r)) = pt ((M : ℂ) + u * Complex.I) → u ∉ Ch → w.cum s r = F s u := by
  have key : ∀ s : Side, ∃ (T : ℝ) (J : Finset ℝ) (f : ℝ → ℝ), 0 < T ∧
      (∀ r r', T ≤ r → r ≤ r' → (∀ a ∈ J, a ∉ Icc r r') → f r' = f r) ∧
      (∀ r, 0 ≤ r → g (realPt (s.sign * r)) ∉ N78_2Host.line M → T ≤ r → r ∉ J ∧ f r = v.cum s r) ∧
      ∀ r u : ℝ, 0 ≤ r → g (realPt (s.sign * r)) = pt ((M : ℂ) + u * Complex.I) → u ∉ Ch → T ≤ r ∧ r ∉ J ∧ f r = F s u := by
    intro s
    rcases hT s with ⟨T, h0, h⟩ | h
    · obtain ⟨J, f, h1, h2⟩ := side_far hg hp Ch hCh (F s) (hF s) s h0 h
      exact ⟨T, J, f, h0, h1, fun r hr h3 h4 => absurd ((h r hr).2 h4) h3, h2⟩
    · obtain ⟨T, h0, h1⟩ := side_end v s
      exact ⟨T, ∅, fun _ => v.cum s T, h0, fun _ _ _ _ _ => rfl, fun r _ _ h4 => ⟨Finset.notMem_empty _, (h1 r h4).symm⟩,
        fun r u hr he _ => absurd (he ▸ ⟨_, by simp, rfl⟩) (h r hr)⟩
  choose T J f hT0 hf hn hfar using key
  obtain ⟨w, hw, h1, h2⟩ := N78_2Mark.exists_retarget_word v hv T hT0 J f hf
  refine ⟨w, hw, fun s r hr h => ?_, fun s r u hr he hu => ?_⟩
  · rcases lt_or_ge r (T s) with h3 | h3
    · exact h1 s r hr h3
    · obtain ⟨h4, h5⟩ := hn s r hr h h3
      rw [h2 s r h3 h4, h5]
  · obtain ⟨h3, h4, h5⟩ := hfar s r u hr he hu
    rw [h2 s r h3 h4, h5]

end IGBlueprint.Lib.N78_Mug
