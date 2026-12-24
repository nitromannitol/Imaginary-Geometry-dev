import IGBlueprint.Lib.N11_4SqhPts

/-! # Node 11.4, the middle of a walk: the order and the sides of the new boundary points

`arm t i y`: the boundary of the gate from the point `t` of the rail `i` round the corner to the point `y` of the end. It lies on the new line, so the points of the end are ordered as the
rails (`rail_old`, `two_rails`, `one_rail`); the rails are old points. `rimO`, `sideS`: order and sides are the same at corresponding points of the new lines. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw

variable {k : ℝ} {g : ℂ → Sph} {far : Bool} {U U' : Region} {a b a' b' : ChordData} {T T' : Set Sph} {ψ ψ' : SphereMap} {G M G' M' : ℂ → Sph} {O J : Set Sph}

/-- Second clause of `SameRim`. -/
def RimO (J : Set Sph) (O : Region) (a a' : ChordData) : Prop := ∀ v₁ v₂ v₁' v₂' : ℝ, (𝓝[wn a O] realPt v₁).NeBot → (𝓝[wn a O] realPt v₂).NeBot →
  a.f (realPt v₁) ∈ J → a.f (realPt v₂) ∈ J → Tendsto (ch a a') (𝓝[wn a O] realPt v₁) (𝓝 (realPt v₁')) →
  Tendsto (ch a a') (𝓝[wn a O] realPt v₂) (𝓝 (realPt v₂')) → v₁ < v₂ → v₁' < v₂'

/-- `SameSide`. -/
def Sid (J : Set Sph) (O : Region) (a a' : ChordData) : Prop := ∀ v v' : ℝ, (𝓝[wn a O] realPt v).NeBot → a.f (realPt v) ∈ J →
  Tendsto (ch a a') (𝓝[wn a O] realPt v) (𝓝 (realPt v')) → v ≠ 0 → v' ≠ 0 → (v < 0 ↔ v' < 0)

def arm (t i y : ℝ) : Set ℂ := (fun s : ℝ => (⟨s, i⟩ : ℂ)) '' Icc t 4 ∪ (fun s : ℝ => (⟨4, s⟩ : ℂ)) '' uIcc i y

theorem btw {c d x y : ℝ} (h : y ∈ uIcc c d) (h1 : x ∈ uIcc c y) (h2 : x ∈ uIcc y d) : x = y := by
  rcases mem_uIcc.1 h with h | h
  · rw [uIcc_of_le h.1] at h1; rw [uIcc_of_le h.2] at h2; exact le_antisymm h1.2 h2.1
  · rw [uIcc_of_ge h.2] at h1; rw [uIcc_of_ge h.1] at h2; exact le_antisymm h2.2 h1.1

theorem rl_half {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : y ∈ uIcc (rl y) (1/2) := by
  unfold rl; split_ifs with h
  · exact mem_uIcc.2 (.inl ⟨hy.1, h⟩)
  · exact mem_uIcc.2 (.inr ⟨(not_le.1 h).le, hy.2⟩)

theorem rl_full {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : y ∈ uIcc (1 - rl y) (rl y) := by
  rcases rl_or y with h | h <;> rw [h] <;> norm_num [hy.1, hy.2]

theorem rl_sep {y₁ y₂ : ℝ} (h : rl y₁ ≠ rl y₂) : y₂ ∉ uIcc (rl y₁) y₁ := by
  intro h3
  rcases mem_uIcc.1 h3 with h4 | h4 <;> unfold rl at h h4 <;> split_ifs at h h4 with q1 q2 q2 <;> first
    | exact h rfl
    | linarith [h4.1, h4.2]

theorem arm_conn {t : ℝ} (ht : t ≤ 4) (i y : ℝ) : IsPreconnected (arm t i y) :=
  (isPreconnected_Icc.image _ (N11_4Sqa.hor_cont i).continuousOn).union ⟨4, i⟩ ⟨4, ⟨ht, le_rfl⟩, rfl⟩ ⟨i, left_mem_uIcc, rfl⟩
    (isPreconnected_uIcc.image _ (N11_4Sqa.ver_cont 4).continuousOn)

theorem arm_fst {t : ℝ} (ht : t ≤ 4) (i y : ℝ) : (⟨t, i⟩ : ℂ) ∈ arm t i y := .inl ⟨t, ⟨le_rfl, ht⟩, rfl⟩
theorem arm_snd (t i y : ℝ) : (⟨4, y⟩ : ℂ) ∈ arm t i y := .inr ⟨y, right_mem_uIcc, rfl⟩

theorem arm_long {t i y : ℝ} (ht : -4 ≤ t) (hi : i ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : arm t i y ⊆ long := by
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · exact ⟨abs_le.2 ⟨ht.trans hs.1, hs.2⟩, hi⟩
  · exact fin_long (uIcc_subset_Icc hi hy hs)

/-- The part of the end between the rail `i` and `y` does not contain the goal. -/
def Clear (far : Bool) (i y : ℝ) : Prop := far = true → (1/2 : ℝ) ∉ uIcc i y

namespace Gt
variable (W : Gt k g far a b ψ G M)
include W

theorem arm_real {t i y : ℝ} (ht : -4 ≤ t) (hi : i = 0 ∨ i = 1) (hy : y ∈ Icc (0 : ℝ) 1) (hc : Clear far i y) : ∀ q ∈ arm t i y, ∃ r : ℝ, r ≠ 0 ∧ M q = realPt r := by
  have hi' : i ∈ Icc (0 : ℝ) 1 := by rcases hi with rfl | rfl <;> norm_num
  intro q hq
  have hl := arm_long ht hi' hy hq
  by_cases e : q = ⟨4, 1/2⟩
  · subst e
    cases far with
    | false => exact W.mf rfl
    | true =>
      exfalso
      rcases hq with ⟨s, -, e⟩ | ⟨s, hs, e⟩
      · have : i = 1/2 := congrArg Complex.im e
        rcases hi with rfl | rfl <;> norm_num at this
      · have : s = 1/2 := congrArg Complex.im e
        exact hc rfl (this ▸ hs)
  · refine W.mr q hl ?_ e
    rcases hq with ⟨s, -, rfl⟩ | ⟨s, hs, rfl⟩
    · exact hi.elim .inl fun h => .inr (.inl h)
    · exact .inr (.inr rfl)

/-- The end lies as the rail to each point off the way between them. -/
theorem side {t i y : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) (hi : i = 0 ∨ i = 1) (hy : y ∈ Icc (0 : ℝ) 1) (hc : Clear far i y) {r v w : ℝ} (er : M ⟨t, i⟩ = realPt r)
    (ev : M ⟨4, y⟩ = realPt v) (hw : ∀ q ∈ arm t i y, M q ≠ realPt w) : (r < w ↔ v < w) ∧ (w < r ↔ w < v) := by
  have hi' : i ∈ Icc (0 : ℝ) 1 := by rcases hi with rfl | rfl <;> norm_num
  exact line_side (W.mc.mono (arm_long ht.1 hi' hy)) (arm_conn ht.2 i y) (fun q hq => (W.arm_real ht.1 hi hy hc q hq).imp fun _ h => h.2) hw
    (arm_fst ht.2 i y) (arm_snd t i y) er ev

theorem off {t i y : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) (hi : i = 0 ∨ i = 1) (hy : y ∈ Icc (0 : ℝ) 1) {p : ℂ} (hp : p ∈ long) (hn : p ∉ arm t i y) {w : ℝ} (e : M p = realPt w) :
    ∀ q ∈ arm t i y, M q ≠ realPt w := fun q hq h => by
  have hi' : i ∈ Icc (0 : ℝ) 1 := by rcases hi with rfl | rfl <;> norm_num
  exact hn (W.mi (arm_long ht.1 hi' hy hq) hp (h.trans e.symm) ▸ hq)

/-- A point off the end is off the way from the rail close to it. -/
theorem off_near {i y : ℝ} (hi : i = 0 ∨ i = 1) (hy : y ∈ Icc (0 : ℝ) 1) {w : ℝ} (hw : ∀ s ∈ Icc (0 : ℝ) 1, M ⟨4, s⟩ ≠ realPt w) :
    ∀ᶠ t in 𝓝[<] (4 : ℝ), ∀ q ∈ arm t i y, M q ≠ realPt w := by
  have hi' : i ∈ Icc (0 : ℝ) 1 := by rcases hi with rfl | rfl <;> norm_num
  have h1 : ContinuousOn (fun s : ℝ => M ⟨s, i⟩) (Icc (-4) 4) := W.mc.comp (N11_4Sqa.hor_cont i).continuousOn fun s hs => ⟨abs_le.2 hs, hi'⟩
  have h2 := (h1 4 ⟨by norm_num, le_rfl⟩).eventually_ne (hw i hi')
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h2)
  filter_upwards [Ioo_mem_nhdsLT (show max (4 - ε) (-4) < 4 from max_lt (by linarith) (by norm_num))] with t ht q hq
  have k1 := (le_max_left _ _).trans_lt ht.1
  have k2 := (le_max_right _ _).trans_lt ht.1
  rcases hq with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact h3 s (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]) ⟨by linarith [hs.1], hs.2⟩
  · exact hw s (uIcc_subset_Icc hi' hy hs)

theorem clear_rl {y v : ℝ} (ev : M ⟨4, y⟩ = realPt v) : Clear far (rl y) y := by
  rintro rfl
  have h : y ≠ 1/2 := by rintro rfl; rw [W.mt rfl] at ev; exact OnePoint.coe_ne_infty _ ev.symm
  unfold rl
  split_ifs with h1
  · intro h2
    rcases mem_uIcc.1 h2 with h3 | h3
    · exact h (le_antisymm h1 h3.2)
    · linarith [h3.1, h3.2]
  · intro h2
    push Not at h1
    rcases mem_uIcc.1 h2 with h3 | h3 <;> linarith [h3.1, h3.2]

/-- Two points of the end next to different rails. -/
theorem two_rails {y₁ y₂ v₁ v₂ r₁ r₂ : ℝ} (h₁ : y₁ ∈ Icc (0 : ℝ) 1) (h₂ : y₂ ∈ Icc (0 : ℝ) 1) (e₁ : M ⟨4, y₁⟩ = realPt v₁) (e₂ : M ⟨4, y₂⟩ = realPt v₂)
    (hr : rl y₁ ≠ rl y₂) (f₁ : M ⟨0, rl y₁⟩ = realPt r₁) (f₂ : M ⟨0, rl y₂⟩ = realPt r₂) : v₁ < v₂ ↔ r₁ < r₂ := by
  have h0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have l2 : (⟨0, rl y₁⟩ : ℂ) ∈ long := ⟨by norm_num, by rcases rl_or y₁ with h | h <;> rw [h] <;> norm_num⟩
  have n1 : (⟨4, y₂⟩ : ℂ) ∉ arm 0 (rl y₁) y₁ := by
    rintro (⟨s, -, e⟩ | ⟨s, hs, e⟩)
    · have e' : rl y₁ = y₂ := congrArg Complex.im e
      apply hr; rcases rl_or y₁ with h | h <;> rw [h] at e' <;> subst e' <;> rw [h] <;> unfold rl <;> norm_num
    · have e' : s = y₂ := congrArg Complex.im e
      subst e'
      exact rl_sep hr hs
  have n2 : (⟨0, rl y₁⟩ : ℂ) ∉ arm 0 (rl y₂) y₂ := by
    rintro (⟨s, -, e⟩ | ⟨s, hs, e⟩)
    · exact hr (congrArg Complex.im e).symm
    · have e' : (4 : ℝ) = 0 := congrArg Complex.re e
      norm_num at e'
  rw [← (W.side h0 (rl_or _) h₁ (W.clear_rl e₁) f₁ e₁ (W.off h0 (rl_or _) h₁ (fin_long h₂) n1 e₂)).1,
    ← (W.side h0 (rl_or _) h₂ (W.clear_rl e₂) f₂ e₂ (W.off h0 (rl_or _) h₂ l2 n2 f₁)).2]

/-- Two points of the end next to one rail, `y₁` nearer to it. -/
theorem one_rail {y₁ y₂ v₁ v₂ r s : ℝ} (h₁ : y₁ ∈ Icc (0 : ℝ) 1) (h₂ : y₂ ∈ Icc (0 : ℝ) 1) (e₁ : M ⟨4, y₁⟩ = realPt v₁) (e₂ : M ⟨4, y₂⟩ = realPt v₂)
    (hr : rl y₁ = rl y₂) (hn : y₁ ≠ y₂) (hb : y₁ ∈ uIcc (rl y₂) y₂) (f₁ : M ⟨0, rl y₂⟩ = realPt r) (f₂ : M ⟨0, 1 - rl y₂⟩ = realPt s) :
    v₁ < v₂ ↔ (if far = true then s < r else r < s) := by
  have h0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have hj : 1 - rl y₂ = 0 ∨ 1 - rl y₂ = 1 := by rcases rl_or y₂ with h | h <;> rw [h] <;> norm_num
  have hji : 1 - rl y₂ ≠ rl y₂ := by rcases rl_or y₂ with h | h <;> rw [h] <;> norm_num
  have l2 : (⟨0, 1 - rl y₂⟩ : ℂ) ∈ long := ⟨by norm_num, by rcases hj with h | h <;> rw [h] <;> norm_num⟩
  have c1 : Clear far (rl y₂) y₁ := hr ▸ W.clear_rl e₁
  have c2 := W.clear_rl e₂
  have n1 : (⟨4, y₂⟩ : ℂ) ∉ arm 0 (rl y₂) y₁ := by
    have key : y₂ ∉ uIcc (rl y₂) y₁ := fun h => by
      rcases mem_uIcc.1 hb with h' | h'
      · rw [uIcc_of_le h'.1] at h; exact hn (le_antisymm h'.2 h.2)
      · rw [uIcc_of_ge h'.2] at h; exact hn (le_antisymm h.1 h'.1)
    rintro (⟨t, -, e⟩ | ⟨t, ht, e⟩)
    · have e' : rl y₂ = y₂ := congrArg Complex.im e
      exact key ((congrArg (fun z => z ∈ uIcc (rl y₂) y₁) e').mp left_mem_uIcc)
    · have e' : t = y₂ := congrArg Complex.im e
      exact key (e' ▸ ht)
  have n2 : ∀ y, (⟨0, 1 - rl y₂⟩ : ℂ) ∉ arm 0 (rl y₂) y := by
    rintro y (⟨t, -, e⟩ | ⟨t, ht, e⟩)
    · exact hji (congrArg Complex.im e).symm
    · have e' : (4 : ℝ) = 0 := congrArg Complex.re e
      norm_num at e'
  have A := W.side h0 (rl_or _) h₁ c1 f₁ e₁ (W.off h0 (rl_or _) h₁ (fin_long h₂) n1 e₂)
  have B := W.side h0 (rl_or _) h₁ c1 f₁ e₁ (W.off h0 (rl_or _) h₁ l2 (n2 _) f₂)
  have C := W.side h0 (rl_or _) h₂ c2 f₁ e₂ (W.off h0 (rl_or _) h₂ l2 (n2 _) f₂)
  have ne1 : v₁ ≠ v₂ := by
    rintro rfl
    exact hn (congrArg Complex.im (W.mi (fin_long h₁) (fin_long h₂) (e₁.trans e₂.symm)))
  have ne2 : r ≠ s := by
    rintro rfl
    have l3 : (⟨0, rl y₂⟩ : ℂ) ∈ long := ⟨by norm_num, by rcases rl_or y₂ with h | h <;> rw [h] <;> norm_num⟩
    exact hji (congrArg Complex.im (W.mi l2 l3 (f₂.trans f₁.symm)))
  cases hf : far with
  | false =>
    have cj : Clear far (1 - rl y₂) y₂ := fun h => by rw [hf] at h; exact absurd h (by simp)
    have n3 : (⟨4, y₁⟩ : ℂ) ∉ arm 0 (1 - rl y₂) y₂ := by
      have key : y₁ ∉ uIcc (1 - rl y₂) y₂ := fun h => by
        exact hn (btw (rl_full h₂) h (by rwa [uIcc_comm]))
      rintro (⟨t, -, e⟩ | ⟨t, ht, e⟩)
      · have e' : 1 - rl y₂ = y₁ := congrArg Complex.im e
        exact key ((congrArg (fun z => z ∈ uIcc (1 - rl y₂) y₂) e').mp left_mem_uIcc)
      · have e' : t = y₁ := congrArg Complex.im e
        exact key (e' ▸ ht)
    have D := W.side h0 hj h₂ cj f₂ e₂ (W.off h0 hj h₂ (fin_long h₁) n3 e₁)
    simp only [Bool.false_eq_true, ite_false]
    rw [B.1, D.2]
  | true =>
    simp only [ite_true]
    -- the end between `y₂` and the goal
    let Q : Set ℂ := (fun t : ℝ => (⟨4, t⟩ : ℂ)) '' (uIcc y₂ (1/2) \ {1/2})
    have hm : y₂ ≠ 1/2 := by rintro rfl; rw [W.mt hf] at e₂; exact OnePoint.coe_ne_infty _ e₂.symm
    have hQl : Q ⊆ long := by
      rintro _ ⟨t, ht, rfl⟩; exact fin_long (uIcc_subset_Icc h₂ (by norm_num) ht.1)
    have hQc : IsPreconnected Q := by
      refine IsPreconnected.image ?_ _ (N11_4Sqa.ver_cont 4).continuousOn
      rcases lt_or_gt_of_ne hm with h | h
      · rw [uIcc_of_le h.le, Icc_sdiff_right]; exact isPreconnected_Ico
      · rw [uIcc_of_ge h.le, Icc_sdiff_left]; exact isPreconnected_Ioc
    have hQ2 : (⟨4, y₂⟩ : ℂ) ∈ Q := ⟨y₂, ⟨left_mem_uIcc, hm⟩, rfl⟩
    have hQr : ∀ q ∈ Q, ∃ r, M q = realPt r := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, -, e⟩ := W.mr _ (hQl ⟨t, ht, rfl⟩) (.inr (.inr rfl)) fun e => ht.2 (congrArg Complex.im e)
      exact ⟨r, e⟩
    have hQp : pole ∈ closure (M '' Q) := by
      have h3 : (⟨4, 1/2⟩ : ℂ) ∈ closure Q := by
        have h4 : (1/2 : ℝ) ∈ closure (uIcc y₂ (1/2) \ {1/2}) := by
          rcases lt_or_gt_of_ne hm with h | h
          · rw [uIcc_of_le h.le, Icc_sdiff_right, closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩
          · rw [uIcc_of_ge h.le, Icc_sdiff_left, closure_Ioc h.ne]; exact ⟨le_rfl, h.le⟩
        exact image_closure_subset_closure_image (N11_4Sqa.ver_cont 4) ⟨_, h4, rfl⟩
      rw [← W.mt hf]
      exact (W.mc.mono (closure_minimal hQl N11_4Sqa.long_compact.isClosed)).image_closure ⟨_, h3, rfl⟩
    have o1 : ∀ q ∈ Q, M q ≠ realPt v₁ := by
      rintro _ ⟨t, ht, rfl⟩ e
      have e' : t = y₁ := congrArg Complex.im (W.mi (hQl ⟨t, ht, rfl⟩) (fin_long h₁) (e.trans e₁.symm))
      subst e'
      exact hn (btw (rl_half h₂) hb ht.1)
    have o2 : ∀ q ∈ Q, M q ≠ realPt s := by
      rintro _ ⟨t, ht, rfl⟩ e
      have e' : (4 : ℝ) = 0 := congrArg Complex.re (W.mi (hQl ⟨t, ht, rfl⟩) l2 (e.trans f₂.symm))
      norm_num at e'
    have F1 := line_far (W.mc.mono hQl) hQc hQr hQp o1 o2 hQ2 e₂
    have F2 := line_far (W.mc.mono hQl) hQc hQr hQp o2 o1 hQ2 e₂
    constructor
    · intro h
      by_contra h'
      exact F1 ⟨h, C.1.1 (lt_of_le_of_ne (not_lt.1 h') ne2)⟩
    · intro h
      by_contra h'
      exact F2 ⟨C.2.1 h, lt_of_le_of_ne (not_lt.1 h') ne1.symm⟩

end Gt

end IGBlueprint.Lib.N11_4Sqh
