import IGBlueprint.Lib.N47_3FinTrk
import IGBlueprint.Lib.N59_1FinTss
import IGBlueprint.Lib.N59_1FinAsm

/-!
# Node 47.3, `ContStep`: two walks inside the same letter

`side_on`, `ahead_on`: as `side_eq` and `ahead` of node 59.1, for two walks after the times at which their last letters start. `start_on`: two walks which
arrive together at a real point, and whose last letters start there, go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin

variable {A B : Curve} {a b t v r r' s₁ s₂ : ℝ}

/-- The pieces of the two curves which end at the times `t` and `v` are the same, inside the last letters. -/
def MeetOn (A B : Curve) (s₁ s₂ t v : ℝ) : Prop := ∃ a ∈ Ico s₁ t, ∃ b ∈ Ico s₂ v, A.part a t = B.part b v

theorem MeetOn.meet (h : MeetOn A B s₁ s₂ t v) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) : Meet A B t v := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  exact ⟨a, ⟨h1.trans ha.1, ha.2⟩, b, ⟨h2.trans hb.1, hb.2⟩, h⟩

theorem MeetOn.symm (h : MeetOn A B s₁ s₂ t v) : MeetOn B A s₂ s₁ v t := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  exact ⟨b, hb, a, ha, h.symm⟩

theorem _root_.IGBlueprint.Lib.N59_1Fin.Meet.on (h : Meet A B t v) (hA : A.Simple) (hB : B.Simple) (h2 : 0 ≤ s₂) (ht : t ≤ 1) (hv : v ≤ 1)
    (h3 : s₁ < t) (h4 : s₂ < v) : MeetOn A B s₁ s₂ t v := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨c, hc, -, h5, -⟩ := arc_cut hA hB ha.1 ha.2 ht hb.1 hb.2 hv h (c := max b s₂) ⟨le_max_left _ _, max_lt hb.2 h4⟩
  have hm : 0 ≤ max b s₂ := h2.trans (le_max_right _ _)
  obtain ⟨d, hd, -, h6, -⟩ := arc_cut hB hA hm (max_lt hb.2 h4) hv (ha.1.trans hc.1) hc.2 ht h5.symm (c := max c s₁) ⟨le_max_left _ _, max_lt hc.2 h3⟩
  exact ⟨_, ⟨le_max_right _ _, max_lt hc.2 h3⟩, d, ⟨(le_max_right _ _).trans hd.1, hd.2⟩, h6.symm⟩

variable {C : Set Sample} {k θ : ℝ} {bd : Steps} {g : HField} {S S' : Curve}

theorem turn_on (hk : flowing k) (hA : TrackOn C k θ bd g r S A s₁) (hB : TrackOn C k θ bd g r' S' B s₂) (ht : t ∈ Ioo s₁ 1) (hv : v ∈ Ioo s₂ 1)
    (ha : a ∈ Ico s₁ t) (hb : b ∈ Ico s₂ v) (h : A.part a t = B.part b v) (hopA : ∀ s ∈ Ioo a t, A.run s ∈ half) {y : ℝ} (hy : A.run t = realPt y) :
    ¬ (r < y ∧ y < r') := by
  rintro ⟨h1, h2⟩
  have ht0 : t ∈ Ioo (0 : ℝ) 1 := ⟨hA.time.1.trans_lt ht.1, ht.2⟩
  have hv0 : v ∈ Ioo (0 : ℝ) 1 := ⟨hB.time.1.trans_lt hv.1, hv.2⟩
  have ha0 : a ∈ Ico (0 : ℝ) t := ⟨hA.time.1.trans ha.1, ha.2⟩
  have hb0 : b ∈ Ico (0 : ℝ) v := ⟨hB.time.1.trans hb.1, hb.2⟩
  have hy' : B.run v = realPt y := (arc_run h).2 ▸ hy
  have hopB : ∀ s ∈ Ioo b v, B.run s ∈ half := fun s hs => by
    have h3 : B.run s ∈ (B.part b v).openTrace := by rw [arc_open hB.simple hb0.1 hb.2 hv.2.le]; exact mem_image_of_mem _ hs
    rw [← h, arc_open hA.simple ha0.1 ha.2 ht.2.le] at h3
    obtain ⟨u, hu, h4⟩ := h3
    exact h4 ▸ hopA u hu
  obtain ⟨fA, θA, tA, cA⟩ := hA.land t ht y hy .right (by show (0 : ℝ) < 1 * (y - r); linarith) a ha hopA
  obtain ⟨fB, θB, tB, cB⟩ := hB.land v hv y hy' .left (by show (0 : ℝ) < -1 * (y - r'); linarith) b hb hopB
  have hcl : ∀ (X : Curve) (w : ℝ), IsClosed (X.run '' Icc 0 w) := fun X w =>
    (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have n1 : realPt y ∉ A.run '' Icc 0 a := by
    rintro ⟨s, hs, h1⟩
    have := hA.simple ⟨hs.1, hs.2.trans (ha.2.le.trans ht.2.le)⟩ ⟨ht0.1.le, ht.2.le⟩ (h1.trans hy.symm)
    linarith [hs.2, ha.2]
  have n2 : realPt y ∉ B.run '' Icc 0 b := by
    rintro ⟨s, hs, h1⟩
    have := hB.simple ⟨hs.1, hs.2.trans (hb.2.le.trans hv.2.le)⟩ ⟨hv0.1.le, hv.2.le⟩ (h1.trans hy'.symm)
    linarith [hs.2, hb.2]
  have e1 := far_of (N4_1.isCompact_trace S).isClosed (hy ▸ hA.off t ht0)
  have e2 := far_of (N4_1.isCompact_trace S').isClosed (hy' ▸ hB.off v hv0)
  have e3 := far_of (hcl A a) n1
  have e4 := far_of (hcl B b) n2
  have e5 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), r < z.re ∧ z.re < r' :=
    ((Complex.continuous_re.tendsto (y : ℂ)).eventually (lt_mem_nhds h1)).and
      ((Complex.continuous_re.tendsto (y : ℂ)).eventually (gt_mem_nhds h2))
  obtain ⟨ρ, hρ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and e5))))
  refine no_common hk hA.simple hB.simple ht0 hv0 ha0 hb0 h hopA hy hρ (fun z hz => ?_) (fun w hw => ?_) tA cA tB cB
  · obtain ⟨h1, h2, h3, h4, -⟩ := hb' z hz
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · obtain ⟨-, -, -, -, h5⟩ := hb' w hw
    exact h5

theorem acc_on (hA : A.Simple) (hB : B.Simple) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (ht : t ≤ 1) (hv : v ≤ 1) (h : MeetOn A B s₁ s₂ t v) (hl : AccAt A t) :
    ∀ a₀ < t, ∀ b₀ < v, ∃ u ∈ Ioo a₀ t, ∃ e ∈ Ioo b₀ v, s₁ < u ∧ s₂ < e ∧ A.part u t = B.part e v ∧ MeetOn A B s₁ s₂ u e ∧ LandsAt A u ∧
      LandsAt B e ∧ ∃ x : ℝ, A.run u = realPt x := by
  intro a₀ ha₀ b₀ hb₀
  have h3 : s₁ < t := by obtain ⟨a, ha, -⟩ := h; exact ha.1.trans_lt ha.2
  have h4 : s₂ < v := by obtain ⟨-, -, b, hb, -⟩ := h; exact hb.1.trans_lt hb.2
  obtain ⟨u, hu, e, he, -, -, h5, h6, h7, h8, h9⟩ := acc_of_meet hA hB ht hv (h.meet h1 h2) hl (max a₀ s₁) (max_lt ha₀ h3) (max b₀ s₂) (max_lt hb₀ h4)
  have h10 : s₁ < u := (le_max_right _ _).trans_lt hu.1
  have h11 : s₂ < e := (le_max_right _ _).trans_lt he.1
  exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩, e, ⟨(le_max_left _ _).trans_lt he.1, he.2⟩, h10, h11, h5,
    h6.on hA hB h2 (hu.2.le.trans ht) (he.2.le.trans hv) h10 h11, h7, h8, h9⟩

/-- **The side of the root.** -/
theorem side_on (hk : flowing k) (hA : TrackOn C k θ bd g r S A s₁) (hB : TrackOn C k θ bd g r' S' B s₂) (ht : t ∈ Ioo s₁ 1)
    (hv : v ∈ Ioo s₂ 1) (h : MeetOn A B s₁ s₂ t v) {y : ℝ} (hy : A.run t = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) :
    0 < σ.sign * (y - r') := by
  have h01 := hA.time.1
  have h02 := hB.time.1
  have hm0 := h.meet h01 h02
  have hy' : B.run v = realPt y := hm0.run ▸ hy
  have hne : y ≠ r' := fun e => hB.root v ⟨h02.trans_lt hv.1, hv.2⟩ (e ▸ hy')
  obtain ⟨σ', hσ'⟩ := side_or hne
  by_cases hs : σ = σ'
  · exact hs ▸ hσ'
  exfalso
  -- landings
  have key : ∀ {t v : ℝ}, t ∈ Ioo s₁ 1 → v ∈ Ioo s₂ 1 → MeetOn A B s₁ s₂ t v → LandsAt A t → ∀ x : ℝ, A.run t = realPt x →
      0 < σ.sign * (x - r) → 0 < σ'.sign * (x - r') → False := by
    intro t v ht hv h hl x hx h1 h2
    obtain ⟨a, ha, b, hb, h⟩ := h
    obtain ⟨a₁, ha₁, h₁⟩ := (landsAt_iff hA.simple ht.2.le).1 hl
    obtain ⟨c, hc, -, h3, -⟩ := arc_cut hB.simple hA.simple (h02.trans hb.1) hb.2 hv.2.le (h01.trans ha.1) ha.2 ht.2.le h.symm (c := max a a₁)
      ⟨le_max_left _ _, max_lt ha.2 ha₁.2⟩
    have hm : max a a₁ ∈ Ico s₁ t := ⟨ha.1.trans (le_max_left _ _), max_lt ha.2 ha₁.2⟩
    have hop : ∀ u ∈ Ioo (max a a₁) t, A.run u ∈ half := fun u hu => h₁ u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩
    have hc' : c ∈ Ico s₂ v := ⟨hb.1.trans hc.1, hc.2⟩
    have hopB : ∀ s ∈ Ioo c v, B.run s ∈ half := fun s hs => by
      have h3' : B.run s ∈ (B.part c v).openTrace := by rw [arc_open hB.simple (h02.trans hc'.1) hc.2 hv.2.le]; exact mem_image_of_mem _ hs
      rw [h3, arc_open hA.simple (h01.trans hm.1) hm.2 ht.2.le] at h3'
      obtain ⟨u, hu, h4⟩ := h3'
      exact h4 ▸ hop u hu
    have hx' : B.run v = realPt x := (arc_run h).2 ▸ hx
    cases σ <;> cases σ' <;> simp only [Side.sign, neg_one_mul, one_mul, not_true_eq_false] at h1 h2 hs
    · exact turn_on hk hB hA hv ht hc' hm h3 hopB hx' ⟨by linarith, by linarith⟩
    · exact turn_on hk hA hB ht hv hm hc' h3.symm hop hx ⟨by linarith, by linarith⟩
  rcases hA.arr t ht y hy with hl | hl | hl
  · exact key ht hv h hl y hy hσ hσ'
  · rcases hB.arr v hv y hy' with hl' | hl' | hl'
    · exact line_not_lands hA.simple ht.2.le hl (lands_of_meet hB.simple hA.simple hv.2.le ht.2.le hm0.symm hl')
    · -- both arrive along the line
      obtain ⟨a, ha, b, hb, h⟩ := hm0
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
    · exact line_not_acc hA.simple ht.2.le hl (acc_symm hB.simple hA.simple hv.2.le ht.2.le hm0.symm hl')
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
    obtain ⟨u, hu, e, he, hu0, he0, -, hm, hlu, -, x, hx⟩ := acc_on hA.simple hB.simple h01 h02 ht.2.le hv.2.le h hl (t - ε) (by linarith)
      s₂ hv.1
    have h6 := h5 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    simp only [Function.comp_apply, hx] at h6
    exact key ⟨hu0, hu.2.trans ht.2⟩ ⟨he0, he.2.trans hv.2⟩ hm hlu x hx h6.1 h6.2

/-- **Two walks which arrive together at a real point inside the letter go on together.** -/
theorem ahead_on (hk : flowing k) (hA : TrackOn C k θ bd g r S A s₁) (hB : TrackOn C k θ bd g r' S' B s₂)
    (hFlow : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, A.run t ∉ S.trace → B.run v ∉ S'.trace → Meet A B t v → ∀ y : ℝ,
      A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → 0 < σ.sign * (y - r') → ∀ q ∈ Ioc t 1, ∀ p ∈ Ioc v 1,
        (∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ bd.changes) ∧
          Restart C k bd g r S A σ u x q ∧ Restart C k bd g r' S' B σ e x p) → Ahead A B t v)
    (ht : t ∈ Ioo s₁ 1) (hv : v ∈ Ioo s₂ 1) (h : MeetOn A B s₁ s₂ t v) {y : ℝ} (hy : A.run t = realPt y) : Ahead A B t v := by
  have h01 := hA.time.1
  have h02 := hB.time.1
  have hm0 := h.meet h01 h02
  have ht0 : t ∈ Ioo (0 : ℝ) 1 := ⟨h01.trans_lt ht.1, ht.2⟩
  have hv0 : v ∈ Ioo (0 : ℝ) 1 := ⟨h02.trans_lt hv.1, hv.2⟩
  have hy' : B.run v = realPt y := hm0.run ▸ hy
  obtain ⟨σ, hσ⟩ := side_or (y := y) (r := r) fun e => hA.root t ht0 (e ▸ hy)
  have hσ' := side_on hk hA hB ht hv h hy hσ
  rcases hA.go t ht y hy σ hσ with ⟨l1, y₁, hy₁, l2⟩ | ⟨l1, q, hq, l2, l3⟩ <;>
    rcases hB.go v hv y hy' σ hσ' with ⟨m1, y₂, hy₂, m2⟩ | ⟨m1, p, hp, m2, m3⟩
  · -- both go on along the line
    have key : ∃ x : ℝ, 0 < σ.sign * (x - y) ∧ 0 ≤ σ.sign * (y₁ - x) ∧ 0 ≤ σ.sign * (y₂ - x) := by
      rcases le_total (σ.sign * (y₁ - y)) (σ.sign * (y₂ - y)) with h1 | h1
      · exact ⟨y₁, hy₁, by simp, by nlinarith⟩
      · exact ⟨y₂, hy₂, by nlinarith, by simp⟩
    obtain ⟨x, h1, h2, h3⟩ := key
    obtain ⟨q, hq, e1⟩ := l2 x h1 h2
    obtain ⟨p, hp, e2⟩ := m2 x h1 h3
    exact ⟨q, hq, p, hp, e1.trans e2.symm⟩
  · exact absurd (near_absurd (fun v (h1 : v ≤ -2) (h2 : -2 < v) => absurd h1 (not_le.2 h2)) l1 m1) id
  · exact absurd (near_absurd (fun v (h1 : v ≤ -2) (h2 : -2 < v) => absurd h1 (not_le.2 h2)) m1 l1) id
  -- both go on as flow lines
  refine hFlow t ht0 v hv0 (hA.off t ht0) (hB.off v hv0) hm0 y hy σ hσ hσ' q hq p hp fun a ha => ?_
  have same : ∀ {P : Prop}, (LandsAt A t ∨ LineAt A r t y) → (LandsAt B v ∨ LineAt B r' v y) →
      ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ bd.changes) ∧
          Restart C k bd g r S A σ u x q ∧ Restart C k bd g r' S' B σ e x p := fun h1 h2 =>
    ⟨t, ⟨ha, le_rfl⟩, v, ⟨hv0.1, le_rfl⟩, y, arc_point hm0.run, Or.inl ⟨rfl, rfl⟩, l2 h1, m2 h2⟩
  rcases hA.arr t ht y hy with hl | hl | hl
  · exact same (P := True) (Or.inl hl) (Or.inl (lands_of_meet hA.simple hB.simple ht.2.le hv.2.le hm0 hl))
  · refine same (P := True) (Or.inr hl) ?_
    rcases hB.arr v hv y hy' with hl' | hl' | hl'
    · exact Or.inl hl'
    · exact Or.inr hl'
    · exact absurd (acc_symm hB.simple hA.simple hv.2.le ht.2.le hm0.symm hl') (line_not_acc hA.simple ht.2.le hl)
  · obtain ⟨h1, a₁, ha₁, h2⟩ := l3 hl
    obtain ⟨-, b₁, hb₁, h4⟩ := m3 (acc_symm hA.simple hB.simple ht.2.le hv.2.le hm0 hl)
    obtain ⟨u, hu, e, he, hu0, he0, h5, hm, hlu, hle, x, hx⟩ := acc_of_meet hA.simple hB.simple ht.2.le hv.2.le hm0 hl (max a a₁)
      (max_lt ha ha₁) b₁ hb₁
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2.le⟩, e, ⟨he0, he.2.le⟩, x, h5, Or.inr h1,
      h2 u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hlu x hx, h4 e he hle x (hm.run ▸ hx)⟩

/-- **Two walks which arrive together at a real point where their last letters start go on together.** -/
theorem start_on (hA : TrackOn C k θ bd g r S A s₁) (hB : TrackOn C k θ bd g r' S' B s₂)
    (hFlow : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, A.run t ∉ S.trace → B.run v ∉ S'.trace → Meet A B t v → ∀ y : ℝ,
      A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → 0 < σ.sign * (y - r') → ∀ q ∈ Ioc t 1, ∀ p ∈ Ioc v 1,
        (∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ bd.changes) ∧
          Restart C k bd g r S A σ u x q ∧ Restart C k bd g r' S' B σ e x p) → Ahead A B t v)
    (h : Meet A B s₁ s₂) {y : ℝ} (hy : A.run s₁ = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) (hσ' : 0 < σ.sign * (y - r')) : Ahead A B s₁ s₂ := by
  have h1 : 0 < s₁ := by obtain ⟨a, ha, -⟩ := h; exact ha.1.trans_lt ha.2
  have h2 : 0 < s₂ := by obtain ⟨-, -, b, hb, -⟩ := h; exact hb.1.trans_lt hb.2
  have ht0 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨h1, hA.time.2⟩
  have hv0 : s₂ ∈ Ioo (0 : ℝ) 1 := ⟨h2, hB.time.2⟩
  have hy' : B.run s₂ = realPt y := h.run ▸ hy
  rcases hA.start y hy σ hσ with ⟨l1, y₁, hy₁, l2⟩ | ⟨l1, q, hq, l2⟩ <;>
    rcases hB.start y hy' σ hσ' with ⟨m1, y₂, hy₂, m2⟩ | ⟨m1, p, hp, m2⟩
  · have key : ∃ x : ℝ, 0 < σ.sign * (x - y) ∧ 0 ≤ σ.sign * (y₁ - x) ∧ 0 ≤ σ.sign * (y₂ - x) := by
      rcases le_total (σ.sign * (y₁ - y)) (σ.sign * (y₂ - y)) with h1 | h1
      · exact ⟨y₁, hy₁, by simp, by nlinarith⟩
      · exact ⟨y₂, hy₂, by nlinarith, by simp⟩
    obtain ⟨x, h1, h2, h3⟩ := key
    obtain ⟨q, hq, e1⟩ := l2 x h1 h2
    obtain ⟨p, hp, e2⟩ := m2 x h1 h3
    exact ⟨q, hq, p, hp, e1.trans e2.symm⟩
  · exact absurd (near_absurd (fun v (h1 : v ≤ -2) (h2 : -2 < v) => absurd h1 (not_le.2 h2)) l1 m1) id
  · exact absurd (near_absurd (fun v (h1 : v ≤ -2) (h2 : -2 < v) => absurd h1 (not_le.2 h2)) m1 l1) id
  · exact hFlow s₁ ht0 s₂ hv0 (hA.off _ ht0) (hB.off _ hv0) h y hy σ hσ hσ' q hq p hp fun a ha =>
      ⟨s₁, ⟨ha, le_rfl⟩, s₂, ⟨h2, le_rfl⟩, y, arc_point h.run, Or.inl ⟨rfl, rfl⟩, l2, m2⟩

end IGBlueprint.Lib.N47_3Fin
