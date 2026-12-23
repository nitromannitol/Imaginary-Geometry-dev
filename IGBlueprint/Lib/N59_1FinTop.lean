import IGBlueprint.Lib.N59_1FinArc
import IGBlueprint.Lib.N7_3FinTrav
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 59.1: the assembly

`side_eq`: two walks which arrive together at a real point see it on the same side of their roots. `ahead`: two walks which arrive
together at a point go on together. `same_tail`: the statement for one sample. `assembly`: 59.1 from the four steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

variable {A B : Curve} {a b t v r r' : ℝ}

theorem real_not_half (x : ℝ) : realPt x ∉ half := fun ⟨z, hz, he⟩ => by
  have h1 : z = x := OnePoint.coe_injective he
  have h2 : 0 < z.im := hz
  rw [h1, Complex.ofReal_im] at h2
  exact lt_irrefl _ h2

theorem side_or {y r : ℝ} (h : y ≠ r) : ∃ σ : Side, 0 < σ.sign * (y - r) :=
  N42_1Fin.exists_side (sub_ne_zero.2 h)

theorem landsAt_iff (hA : A.Simple) (ht : t ≤ 1) : LandsAt A t ↔ ∃ a ∈ Ico (0 : ℝ) t, ∀ u ∈ Ioo a t, A.run u ∈ half := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, fun u hu => h ?_⟩
    rw [arc_open hA ha.1 ha.2 ht]; exact mem_image_of_mem _ hu
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    rw [arc_open hA ha.1 ha.2 ht]
    rintro _ ⟨u, hu, rfl⟩; exact h u hu

/-- The way of arrival is a property of the common piece. -/
theorem lands_of_meet (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ≤ 1) (h : Meet A B t v) (hl : LandsAt A t) : LandsAt B v := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨a₁, ha₁, h₁⟩ := (landsAt_iff hA ht).1 hl
  obtain ⟨c, hc, -, h3, -⟩ := arc_cut hB hA hb.1 hb.2 hv ha.1 ha.2 ht h.symm (c := max a a₁) ⟨le_max_left _ _, max_lt ha.2 ha₁.2⟩
  refine ⟨c, ⟨hb.1.trans hc.1, hc.2⟩, ?_⟩
  rw [h3, arc_open hA (ha.1.trans (le_max_left _ _)) (max_lt ha.2 ha₁.2) ht]
  rintro _ ⟨u, hu, rfl⟩
  exact h₁ u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩

theorem acc_of_meet (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ≤ 1) (h : Meet A B t v) (hl : AccAt A t) :
    ∀ a₀ < t, ∀ b₀ < v, ∃ u ∈ Ioo a₀ t, ∃ e ∈ Ioo b₀ v, 0 < u ∧ 0 < e ∧ A.part u t = B.part e v ∧ Meet A B u e ∧ LandsAt A u ∧
      LandsAt B e ∧ ∃ x : ℝ, A.run u = realPt x := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  intro a₀ ha₀ b₀ hb₀
  obtain ⟨c, hc, -, h3, -⟩ := arc_cut hA hB ha.1 ha.2 ht hb.1 hb.2 hv h (c := max b b₀) ⟨le_max_left _ _, max_lt hb.2 hb₀⟩
  have hc0 : 0 ≤ c := ha.1.trans hc.1
  have hm0 : 0 ≤ max b b₀ := hb.1.trans (le_max_left _ _)
  obtain ⟨u, hu, hu1, x, hx⟩ := hl (max c a₀) (max_lt hc.2 ha₀)
  have hcu : c < u := (le_max_left _ _).trans_lt hu.1
  obtain ⟨e, he, -, h5, h6⟩ := arc_cut hB hA hm0 (max_lt hb.2 hb₀) hv hc0 hc.2 ht h3.symm (c := u) ⟨hcu.le, hu.2⟩
  obtain ⟨h7, h8⟩ := h6 hcu
  have hm : Meet A B u e := ⟨c, ⟨hc0, hcu⟩, _, ⟨hm0, h7⟩, h8.symm⟩
  exact ⟨u, ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩, e, ⟨(le_max_right _ _).trans_lt h7, he.2⟩, hc0.trans_lt hcu, hm0.trans_lt h7,
    h5.symm, hm, hu1, lands_of_meet hA hB (hu.2.le.trans ht) (he.2.le.trans hv) hm hu1, x, hx⟩

theorem Meet.symm (h : Meet A B t v) : Meet B A v t := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  exact ⟨b, hb, a, ha, h.symm⟩

theorem Meet.run (h : Meet A B t v) : A.run t = B.run v := by
  obtain ⟨a, -, b, -, h⟩ := h; exact (arc_run h).2

theorem line_not_lands (hA : A.Simple) (ht : t ≤ 1) {y : ℝ} (h : LineAt A r t y) : ¬ LandsAt A t := by
  intro h'
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨a₁, ha₁, h₁⟩ := (landsAt_iff hA ht).1 h'
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt ha.2 ha₁.2)
  obtain ⟨x, hx, -⟩ := h u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩
  exact real_not_half x (hx ▸ h₁ u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩)

theorem line_not_acc (hA : A.Simple) (ht : t ≤ 1) {y : ℝ} (h : LineAt A r t y) : ¬ AccAt A t := by
  intro h'
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨u, hu, hl, -⟩ := h' a ha.2
  obtain ⟨a₁, ha₁, h₁⟩ := (landsAt_iff hA (hu.2.le.trans ht)).1 hl
  obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt hu.1 ha₁.2)
  obtain ⟨x, hx, -⟩ := h z ⟨(le_max_left _ _).trans_lt hz1, hz2.trans hu.2⟩
  exact real_not_half x (hx ▸ h₁ z ⟨(le_max_right _ _).trans_lt hz1, hz2⟩)

theorem acc_symm (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ≤ 1) (h : Meet A B t v) (hl : AccAt A t) : AccAt B v := by
  intro b₀ hb₀
  have ht0 : 0 < t := by obtain ⟨a, ha, -⟩ := h; exact ha.1.trans_lt ha.2
  obtain ⟨u, -, e, he, -, -, -, hm, -, hl', x, hx⟩ := acc_of_meet hA hB ht hv h hl 0 ht0 b₀ hb₀
  exact ⟨e, he, hl', x, hm.run ▸ hx⟩

variable {C : Set Sample} {k θ : ℝ} {bd : Steps} {g : HField} {S S' : Curve}

/-- **The side of the root.** -/
theorem side_eq (hTurn : TurnStep k) (hA : Track C k θ bd g r S A) (hB : Track C k θ bd g r' S' B) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (h : Meet A B t v) {y : ℝ} (hy : A.run t = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) :
    0 < σ.sign * (y - r') := by
  have hy' : B.run v = realPt y := h.run ▸ hy
  have hne : y ≠ r' := fun e => hB.root v hv (e ▸ hy')
  obtain ⟨σ', hσ'⟩ := side_or hne
  by_cases hs : σ = σ'
  · exact hs ▸ hσ'
  exfalso
  -- landings
  have key : ∀ {t v : ℝ}, t ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 → Meet A B t v → LandsAt A t → ∀ x : ℝ, A.run t = realPt x →
      0 < σ.sign * (x - r) → 0 < σ'.sign * (x - r') → False := by
    intro t v ht hv h hl x hx h1 h2
    obtain ⟨a, ha, b, hb, h⟩ := h
    obtain ⟨a₁, ha₁, h₁⟩ := (landsAt_iff hA.simple ht.2.le).1 hl
    obtain ⟨c, hc, -, h3, -⟩ := arc_cut hB.simple hA.simple hb.1 hb.2 hv.2.le ha.1 ha.2 ht.2.le h.symm (c := max a a₁)
      ⟨le_max_left _ _, max_lt ha.2 ha₁.2⟩
    have hm : max a a₁ ∈ Ico 0 t := ⟨ha.1.trans (le_max_left _ _), max_lt ha.2 ha₁.2⟩
    have hop : (A.part (max a a₁) t).openTrace ⊆ half := by
      rw [arc_open hA.simple hm.1 hm.2 ht.2.le]
      rintro _ ⟨u, hu, rfl⟩
      exact h₁ u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩
    have hc' : c ∈ Ico 0 v := ⟨hb.1.trans hc.1, hc.2⟩
    have hx' : B.run v = realPt x := (arc_run h).2 ▸ hx
    cases σ <;> cases σ' <;> simp only [Side.sign, neg_one_mul, one_mul, not_true_eq_false] at h1 h2 hs
    · refine hTurn C θ bd g r' r S' S B A hB hA v hv t ht c hc' _ hm h3 (h3 ▸ hop) x hx' ⟨by linarith, by linarith⟩
    · refine hTurn C θ bd g r r' S S' A B hA hB t ht v hv _ hm c hc' h3.symm hop x hx ⟨by linarith, by linarith⟩
  rcases hA.arr t ht y hy with hl | hl | hl
  · exact key ht hv h hl y hy hσ hσ'
  · rcases hB.arr v hv y hy' with hl' | hl' | hl'
    · exact line_not_lands hA.simple ht.2.le hl (lands_of_meet hB.simple hA.simple hv.2.le ht.2.le h.symm hl')
    · -- both arrive along the line
      obtain ⟨a, ha, b, hb, h⟩ := h
      obtain ⟨a₁, ha₁, h₁⟩ := hl
      obtain ⟨b₁, hb₁, h₂⟩ := hl'
      obtain ⟨c, hc, -, h3, -⟩ := arc_cut hA.simple hB.simple ha.1 ha.2 ht.2.le hb.1 hb.2 hv.2.le h (c := max b b₁)
        ⟨le_max_left _ _, max_lt hb.2 hb₁.2⟩
      have hc0 : 0 ≤ c := ha.1.trans hc.1
      have hm0 : 0 ≤ max b b₁ := hb.1.trans (le_max_left _ _)
      obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hc.2 ha₁.2)
      have hcu : c < u := (le_max_left _ _).trans_lt hu1
      obtain ⟨e, he, h4, -, h6⟩ := arc_cut hB.simple hA.simple hm0 (max_lt hb.2 hb₁.2) hv.2.le hc0 hc.2 ht.2.le h3.symm (c := u)
        ⟨hcu.le, hu2⟩
      obtain ⟨x, hx, hx1⟩ := h₁ u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩
      obtain ⟨x', hx', hx2⟩ := h₂ e ⟨(le_max_right _ _).trans_lt (h6 hcu).1, he.2⟩
      obtain rfl : x' = x := N7_3Fin.realPt_inj (hx'.symm.trans (h4.trans hx))
      exact hs (N42_1Fin.side_unique (x := y - x') (hx1 σ hσ) (hx2 σ' hσ'))
    · exact line_not_acc hA.simple ht.2.le hl (acc_symm hB.simple hA.simple hv.2.le ht.2.le h.symm hl')
  · -- a landing close to the point
    have h1 : ∀ᶠ x in 𝓝 y, 0 < σ.sign * (x - r) ∧ 0 < σ'.sign * (x - r') := by
      have c1 : Continuous fun x : ℝ => σ.sign * (x - r) := by fun_prop
      have c2 : Continuous fun x : ℝ => σ'.sign * (x - r') := by fun_prop
      exact (c1.continuousAt.eventually (lt_mem_nhds hσ)).and (c2.continuousAt.eventually (lt_mem_nhds hσ'))
    have h2 : Tendsto (fun u => value (A.run u)) (𝓝 t) (𝓝 (y : ℂ)) := by
      have h3 := (N17_2Window.continuous_run A).tendsto t
      rw [hy] at h3
      exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty (y : ℂ))).tendsto.comp h3
    have h4 := ((Complex.continuous_re.tendsto _).comp h2).eventually (by rw [Complex.ofReal_re]; exact h1)
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h4
    obtain ⟨u, hu, e, he, hu0, he0, -, hm, hlu, -, x, hx⟩ := acc_of_meet hA.simple hB.simple ht.2.le hv.2.le h hl (t - ε) (by linarith)
      0 hv.1
    have h6 := h5 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    simp only [Function.comp_apply, hx] at h6
    exact key ⟨hu0, hu.2.trans ht.2⟩ ⟨he0, he.2.trans hv.2⟩ hm hlu x hx h6.1 h6.2

end IGBlueprint.Lib.N59_1Fin
