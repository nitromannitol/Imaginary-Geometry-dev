import IGBlueprint.Lib.N11_4TfeSeat
import IGBlueprint.Lib.N11_4TfaClk
import IGBlueprint.Lib.N11_4TfaNrm
import IGBlueprint.Lib.N11_4TfcTrn

/-! # Node 11.4, the third gate, `ReadStep`: the flanks and the line of the chart

`Setup`: the two whole flanks `F t` from the end, their first parts `g t`, a chart of `dom J N g` and a good gate.
Points of the fronts are off `N` and beyond the level `6L`; a front meets the core and the other flank in at most one point (`front_core`), so the rails begin
before the core (`a_lt`, `b_gt`); near the end the line outside the gate is off the domain (`small`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa

structure Setup (J : Junction) (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ) (g : Side → Curve) (F : Side → ℝ → Sph) (τ : Side → ℝ) (f : SphereMap)
    (p q : Side → ℝ) (δ H : ℝ) (γ : Gate) (a b : ℝ → ℝ) : Prop where
  L : 0 < J.L
  fat : Fat J N Q
  eps : 0 < ε
  flk : Flk J N Q ε g
  meet : Meet J g
  cont : ∀ t, ContinuousOn (F t) (Icc 0 1)
  inj : ∀ t, InjOn (F t) (Icc 0 1)
  cl : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, F t u ∈ closure half
  start : ∀ t, F t 0 = endPt J
  fin : ∀ t, F t 1 = farPt J
  pre : ∀ t, g t = N11_3Fin.seg (F t) 0 (τ t)
  τ0 : ∀ t, 0 < τ t
  τ1 : ∀ t, τ t ≤ 1
  back : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, F t u ∈ lev J 15 → F t u ∈ (g t).trace ∪ str J N ε g \ lev J 6
  cht : Cht J N ε g f p q
  arch : Arch γ a b
  test : N11_4Tfa.Test J N ε δ H g f γ a b

theorem clev_cap {J : Junction} {c : ℝ} : closure (lev J c) ⊆ cap J c := closure_minimal (lev_cap J c) (cap_closed J c)

theorem end_lev (J : Junction) (c : ℝ) : endPt J ∈ lev J c := N11_4Rfl.end_near _ _

theorem mem_seg0 {t : ℝ} (h : |t| ≤ 4) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : (⟨t, y⟩ : ℂ) ∈ full := ⟨h, hy⟩

namespace Setup
variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve} {F : Side → ℝ → Sph} {τ : Side → ℝ} {f : SphereMap}
  {p q : Side → ℝ} {δ H : ℝ} {γ : Gate} {a b : ℝ → ℝ} (S : Setup J N Q ε g F τ f p q δ H γ a b)
include S

/-! ### Fronts -/

theorem trace (t : Side) : (g t).trace = F t '' Icc 0 (τ t) := by
  rw [S.pre t, N11_3Fin.seg_trace (S.cont t) ⟨le_rfl, zero_le_one⟩ ⟨(S.τ0 t).le, S.τ1 t⟩, uIcc_of_le (S.τ0 t).le]

omit S in
theorem front_tr (t : Side) : front J (g t) ⊆ (g t).trace := fun _ ⟨u, hu, e, _⟩ => ⟨u, hu, e⟩

omit S in
theorem first_tr (t : Side) : first J (g t) ⊆ (g t).trace := fun _ ⟨u, hu, e, _⟩ => ⟨u, hu, e⟩

theorem front_lev {t : Side} {z : Sph} (h : z ∈ front J (g t)) : z ∉ lev J 6 := by
  obtain ⟨u, hu, rfl, -, v, hv, h8⟩ := h
  exact (S.flk.late t v ⟨hv.1, hv.2.trans hu.2⟩ u hu hv.2 h8).2

theorem front_N {t : Side} {z : Sph} (h : z ∈ front J (g t)) : z ∉ N := fun k => S.front_lev h (lev_mono S.L (by norm_num) (S.fat.near k))

omit S in
theorem on_cases (J : Junction) (g : Side → Curve) (s t : Side) : g t = on J g s ∨ g t = on J g s.opp := by
  unfold on departSide
  cases J.e <;> cases s <;> cases t <;> simp [Side.opp]

theorem only {s : Side} {z : Sph} (h : z ∈ (on J g s).trace) (h' : z ∈ (on J g s.opp).trace) : z = endPt J := by
  refine S.meet.only ?_
  unfold on departSide at h h'
  cases he : J.e <;> cases s <;> simp [he, Side.opp] at h h' <;> exact ⟨by assumption, by assumption⟩

/-- A point of a front in the core or on the other flank is in the first part. -/
theorem front_first {s : Side} {z : Sph} (h : z ∈ front J (on J g s)) (k : z ∈ core J N g ∪ front J (on J g s.opp)) : z ∈ first J (on J g s) := by
  have hz : z ∉ lev J 6 := S.front_lev h
  have no : z ∉ (on J g s.opp).trace := fun k => hz (S.only (front_tr _ h) k ▸ end_lev J 6)
  rcases k with (k | k) | k
  · exact absurd k (S.front_N h)
  · obtain ⟨t, k⟩ := mem_iUnion.1 k
    rcases on_cases J g s t with e | e
    · rwa [e] at k
    · rw [e] at k; exact absurd (first_tr (departSide J.e s.opp) k) no
  · exact absurd (front_tr (departSide J.e s.opp) k) no

theorem front_one {t : Side} {z z' : Sph} (h : z ∈ front J (g t)) (k : z ∈ first J (g t)) (h' : z' ∈ front J (g t)) (k' : z' ∈ first J (g t)) : z = z' := by
  have key : ∀ {z}, z ∈ front J (g t) → z ∈ first J (g t) → ∃ u ∈ unitInterval, (g t).run u = z ∧ (∀ v ∈ Ico 0 u, (g t).run v ∈ lev J 8) ∧ (g t).run u ∉ lev J 8 := by
    rintro _ ⟨u, hu, rfl, -, v, hv, h8⟩ ⟨w, hw, e, h⟩
    obtain rfl := S.flk.simple t hw hu e
    rcases hv.2.eq_or_lt with rfl | hlt
    · exact ⟨_, hw, rfl, h, h8⟩
    · exact absurd (h v ⟨hv.1, hlt⟩) h8
  obtain ⟨u, hu, rfl, h1, h2⟩ := key h k
  obtain ⟨w, hw, rfl, h3, h4⟩ := key h' k'
  rcases lt_trichotomy u w with l | l | l
  · exact absurd (h3 u ⟨hu.1, l⟩) h2
  · rw [l]
  · exact absurd (h1 w ⟨hw.1, l⟩) h4

theorem front_core {s : Side} {z z' : Sph} (h : z ∈ front J (on J g s)) (k : z ∈ core J N g ∪ front J (on J g s.opp)) (h' : z' ∈ front J (on J g s))
    (k' : z' ∈ core J N g ∪ front J (on J g s.opp)) : z = z' := S.front_one h (S.front_first h k) h' (S.front_first h' k')

/-! ### The line -/

omit S in
theorem far_off : farPt J ∈ off J N ε g := Or.inl fun h => (clev_cap h).1 rfl

theorem pole_Wc : pole ∈ Wc J N ε g f := by
  refine mem_connectedComponentIn ⟨pole_mem_closure_half, ?_⟩
  show f pole ∈ off J N ε g
  rw [S.cht.normal.2.2.2]; exact far_off

omit S in
theorem pole_line {T : Set ℝ} (h : ∀ c : ℝ, ∃ y ∈ T, c < |y|) : pole ∈ closure (realPt '' T) := by
  have e : realPt '' T = pt '' ((fun y : ℝ => (y : ℂ)) '' T) := by rw [← image_comp]; rfl
  rw [e]
  refine N15_3Acc.pole_mem_closure fun c => ?_
  obtain ⟨y, hy, hc⟩ := h c
  exact ⟨_, ⟨y, hy, rfl⟩, by rw [Complex.norm_real]; exact hc⟩

theorem line_Wc {y : ℝ} (hy : y ≤ p .left ∨ p .right ≤ y) : realPt y ∈ Wc J N ε g f := by
  have key : ∀ T : Set ℝ, IsPreconnected T → (∀ c : ℝ, ∃ y ∈ T, c < |y|) → (∀ y ∈ T, y ≤ p .left ∨ p .right ≤ y) → ∀ y ∈ T, realPt y ∈ Wc J N ε g f := by
    intro T hT h1 h2 y hy
    have hc : IsPreconnected (realPt '' T ∪ {pole}) :=
      (hT.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn).subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 (pole_line h1)))
    refine hc.subset_connectedComponentIn (Or.inr rfl) (union_subset ?_ ?_) (Or.inl ⟨y, hy, rfl⟩)
    · rintro _ ⟨v, hv, rfl⟩; exact ⟨N2_9.realPt_mem_closure_half v, S.cht.outer v (h2 v hv)⟩
    · rw [singleton_subset_iff]; exact connectedComponentIn_subset _ _ S.pole_Wc
  rcases hy with h | h
  · refine key (Iic (p .left)) isPreconnected_Iic (fun c => ⟨min (p .left) (-(|c| + 1)), mem_Iic.2 (min_le_left _ _), ?_⟩) (fun _ h => Or.inl h) y h
    have h1 := min_le_right (p .left) (-(|c| + 1))
    have h2 := le_abs_self c; have h3 := abs_nonneg c
    rw [abs_of_nonpos (by linarith)]; linarith
  · refine key (Ici (p .right)) isPreconnected_Ici (fun c => ⟨max (p .right) (|c| + 1), mem_Ici.2 (le_max_left _ _), ?_⟩) (fun _ h => Or.inr h) y h
    have h1 := le_max_right (p .right) (|c| + 1)
    have h2 := le_abs_self c; have h3 := abs_nonneg c
    rw [abs_of_nonneg (by linarith)]; linarith

theorem ga {t : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) : a t ∈ Ioo (p .left) (p .right) := by
  have h : γ ⟨t, 0⟩ ∉ _ := S.test.clear _ (mem_seg0 (abs_le.2 ht) (by norm_num))
  rw [S.arch.left t ht] at h
  exact ⟨not_le.1 fun k => h (S.line_Wc (Or.inl k)), not_le.1 fun k => h (S.line_Wc (Or.inr k))⟩

theorem gb {t : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) : b t ∈ Ioo (p .left) (p .right) := by
  have h : γ ⟨t, 1⟩ ∉ _ := S.test.clear _ (mem_seg0 (abs_le.2 ht) (by norm_num))
  rw [S.arch.right t ht] at h
  exact ⟨not_le.1 fun k => h (S.line_Wc (Or.inl k)), not_le.1 fun k => h (S.line_Wc (Or.inr k))⟩

omit S in
theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

theorem a_lt : a (-4) < q .left := by
  by_contra k
  push Not at k
  have m4 : (-4 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have m3 : (-3 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have hlt : a (-4) < a (-3) := S.arch.monoL m4 m3 (by norm_num)
  have key : ∀ t ∈ Icc (-4 : ℝ) 4, q .left ≤ a t → f (realPt (a t)) ∈ core J N g ∪ front J (on J g .right) := fun t ht h => by
    rcases le_total (a t) (q .right) with k | k
    · exact Or.inl (S.cht.inner _ ⟨h, k⟩)
    · exact Or.inr (S.cht.frontR _ ⟨k, (S.ga ht).2.le⟩)
  have e := S.front_core (s := .left) (S.test.railL _ m4) (key _ m4 k) (S.test.railL _ m3) (key _ m3 (k.trans hlt.le))
  exact hlt.ne (real_inj (S.cht.inj _ _ (N2_9.realPt_mem_closure_half _) _ (N2_9.realPt_mem_closure_half _) (S.test.railL _ m3) e))

theorem b_gt : q .right < b (-4) := by
  by_contra k
  push Not at k
  have m4 : (-4 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have m3 : (-3 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have hlt : b (-3) < b (-4) := S.arch.monoR m4 m3 (by norm_num)
  have key : ∀ t ∈ Icc (-4 : ℝ) 4, b t ≤ q .right → f (realPt (b t)) ∈ core J N g ∪ front J (on J g .left) := fun t ht h => by
    rcases le_total (q .left) (b t) with k | k
    · exact Or.inl (S.cht.inner _ ⟨k, h⟩)
    · exact Or.inr (S.cht.frontL _ ⟨(S.gb ht).1.le, k⟩)
  have e := S.front_core (s := .right) (S.test.railR _ m4) (key _ m4 k) (S.test.railR _ m3) (key _ m3 (hlt.le.trans k))
  exact hlt.ne' (real_inj (S.cht.inj _ _ (N2_9.realPt_mem_closure_half _) _ (N2_9.realPt_mem_closure_half _) (S.test.railR _ m3) e))

theorem a_ivt {y : ℝ} (h1 : a (-4) ≤ y) (h2 : y ≤ a 0) : ∃ t ∈ Icc (-4 : ℝ) 4, a t = y := by
  have hc : ContinuousOn a (Icc (-4) 0) := by
    have h : ContinuousOn (fun t : ℝ => (value (γ ⟨t, 0⟩)).re) (Icc (-4) 0) := by
      refine Complex.continuous_re.comp_continuousOn ((N14_1FinTrc.value_cont.comp (S.arch.cont.comp (g := γ) (f := fun t : ℝ => (⟨t, 0⟩ : ℂ)) ?_ ?_)) ?_)
      · have : (fun t : ℝ => (⟨t, 0⟩ : ℂ)) = fun t : ℝ => (t : ℂ) := rfl
        rw [this]; exact Complex.continuous_ofReal.continuousOn
      · exact fun t ht => mem_seg0 (abs_le.2 ⟨ht.1, ht.2.trans (by norm_num)⟩) (by norm_num)
      · intro t ht
        show γ ⟨t, 0⟩ ≠ pole
        rw [S.arch.left t ⟨ht.1, ht.2.trans (by norm_num)⟩]; exact OnePoint.coe_ne_infty _
    refine h.congr fun t ht => ?_
    show a t = (value (γ ⟨t, 0⟩)).re
    rw [S.arch.left t ⟨ht.1, ht.2.trans (by norm_num)⟩]; rfl
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num) hc ⟨h1, h2⟩
  exact ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, e⟩

theorem b_ivt {y : ℝ} (h1 : b 0 ≤ y) (h2 : y ≤ b (-4)) : ∃ t ∈ Icc (-4 : ℝ) 4, b t = y := by
  have hc : ContinuousOn b (Icc (-4) 0) := by
    have h : ContinuousOn (fun t : ℝ => (value (γ ⟨t, 1⟩)).re) (Icc (-4) 0) := by
      refine Complex.continuous_re.comp_continuousOn ((N14_1FinTrc.value_cont.comp (S.arch.cont.comp (g := γ) (f := fun t : ℝ => (⟨t, 1⟩ : ℂ)) ?_ ?_)) ?_)
      · have : (fun t : ℝ => (⟨t, 1⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + Complex.I := funext fun t => Complex.ext (by simp) (by simp)
        rw [this]; exact (Complex.continuous_ofReal.add continuous_const).continuousOn
      · exact fun t ht => mem_seg0 (abs_le.2 ⟨ht.1, ht.2.trans (by norm_num)⟩) (by norm_num)
      · intro t ht
        show γ ⟨t, 1⟩ ≠ pole
        rw [S.arch.right t ⟨ht.1, ht.2.trans (by norm_num)⟩]; exact OnePoint.coe_ne_infty _
    refine h.congr fun t ht => ?_
    show b t = (value (γ ⟨t, 1⟩)).re
    rw [S.arch.right t ⟨ht.1, ht.2.trans (by norm_num)⟩]; rfl
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (by norm_num) hc ⟨h1, h2⟩
  exact ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, e⟩

/-- What lies over the line outside the gate. -/
theorem line_cases {y : ℝ} (hy : y ≤ a 0 ∨ b 0 ≤ y) : f (realPt y) ∈ off J N ε g ∨ ∃ t, f (realPt y) ∈ front J (g t) := by
  rcases hy with h | h
  · rcases le_total y (p .left) with k | k
    · exact Or.inl (S.cht.outer y (Or.inl k))
    rcases le_total y (q .left) with k' | k'
    · exact Or.inr ⟨_, S.cht.frontL y ⟨k, k'⟩⟩
    · obtain ⟨t, ht, rfl⟩ := S.a_ivt (S.a_lt.le.trans k') h
      exact Or.inr ⟨_, S.test.railL t ht⟩
  · rcases le_total (p .right) y with k | k
    · exact Or.inl (S.cht.outer y (Or.inr k))
    rcases le_total (q .right) y with k' | k'
    · exact Or.inr ⟨_, S.cht.frontR y ⟨k', k⟩⟩
    · obtain ⟨t, ht, rfl⟩ := S.b_ivt h (k'.trans S.b_gt.le)
      exact Or.inr ⟨_, S.test.railR t ht⟩

theorem line_N {y : ℝ} (hy : y ≤ a 0 ∨ b 0 ≤ y) : f (realPt y) ∉ N := by
  rcases hy with h | h
  · rcases le_total y (a (-4)) with k | k
    · exact S.test.outer y (Or.inl k)
    · obtain ⟨t, ht, rfl⟩ := S.a_ivt k h; exact S.front_N (S.test.railL t ht)
  · rcases le_total (b (-4)) y with k | k
    · exact S.test.outer y (Or.inr k)
    · obtain ⟨t, ht, rfl⟩ := S.b_ivt h k; exact S.front_N (S.test.railR t ht)

end Setup

end IGBlueprint.Lib.N11_4Tfe
