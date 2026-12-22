import IGBlueprint.Lib.N10_7FinPos
import IGBlueprint.Lib.N9_3FinOrient
import IGBlueprint.Lib.N10_6FinTv

/-!
# Node 10.7: weights and totals along a pass

`total_eq`: the words of a pass keep the two total weights `-2 + u.top` and `avoid k`. `wts_mem`: when the
values and the jumps of the wall lie in a finite set, all lists of weights lie in one finite set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Rim rim_cases rim_real size size_cursor)

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}

theorem far_pole (s : Side) : Tendsto (fun z : ℝ => realPt (s.sign * z)) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun x : ℝ => |x|) (map (fun z : ℝ => s.sign * z) atTop) atTop := by
    rw [tendsto_map'_iff]
    have h2 : ((fun x : ℝ => |x|) ∘ fun z : ℝ => s.sign * z) = fun z => |z| := by
      funext z
      show |s.sign * z| = |z|
      rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]
    rw [h2]
    exact tendsto_abs_atTop_atTop
  exact tendsto_map'_iff.1 (N9_3Fin.tendsto_realPt h1)

theorem abs_sgn (s : Side) (z : ℝ) : |s.sign * z| = |z| := by
  rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]

theorem val_top {u : Wall} : ∀ᶠ r in atTop, u.val r = u.top := by
  have h1 : ∀ᶠ r : ℝ in atTop, ∀ m ∈ u.steps, m.1 ≤ r := by
    have : ∀ l : Marks, ∀ᶠ r : ℝ in atTop, ∀ m ∈ l, m.1 ≤ r := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        filter_upwards [ih, eventually_ge_atTop a.1] with r h1 h2 m hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact h2
        · exact h1 m hm
    exact this _
  filter_upwards [h1] with r hr
  rw [val_eq, N8_1Fin.top_eq]
  congr 2
  exact List.map_congr_left fun m hm => ite_eq_left (hr m hm)

theorem cum_total {w : Word} (σ : Side) : ∀ᶠ z in atTop, w.cum σ z = w.total σ := by
  have : ∀ l : Marks, ∀ᶠ r : ℝ in atTop, ∀ m ∈ l, |m.1| ≤ r := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      filter_upwards [ih, eventually_ge_atTop |a.1|] with r h1 h2 m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h2
      · exact h1 m hm
  filter_upwards [this (w.atSide σ)] with z hz
  exact N10_6Fin.cum_far hz

theorem off_far {S : Set ℝ} (hS : S.Finite) (σ : Side) : ∀ᶠ z : ℝ in atTop, σ.sign * z ∉ S := by
  have h1 : ((fun z : ℝ => σ.sign * z) ⁻¹' S).Finite :=
    hS.preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne σ) e
  obtain ⟨B, hB⟩ := h1.bddAbove
  filter_upwards [eventually_gt_atTop B] with z hz h
  exact absurd (hB h) (not_le.2 hz)

/-- **The two totals of the words of a pass.** -/
theorem total_eq (hk : ordinary k) (hS : St k s u h c) :
    c.w.total s = -2 + u.top ∧ c.w.total s.opp = avoid k := by
  obtain ⟨S, hS1, hv⟩ := hS.hgt
  have hE := hS.trav.emb
  have hl : lam k ≠ 0 := (lam_pos hk.1).ne'
  have hlim : ∀ σ : Side, Tendsto (fun z : ℝ => c.chart (realPt (σ.sign * z))) atTop (𝓝 pole) := by
    intro σ
    have h1 := hE.cont pole (N9_3Fin.rim_sub s (Or.inr (Or.inl rfl)))
    rw [ContinuousWithinAt, hE.inf] at h1
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨far_pole σ, Eventually.of_forall fun z => realPt_mem _⟩)
  constructor
  · obtain ⟨g, g1, g2, g3⟩ := Trav.order hS.trav
    have hg : Tendsto g atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      have h1 := (hlim s).eventually ((isClosed_lowC |b|).isOpen_compl.mem_nhds (pole_lowC _))
      filter_upwards [h1, eventually_ge_atTop 0] with z hz hz0
      rw [g1 z hz0] at hz
      have h2 : ¬ ‖((s.sign * g z : ℝ) : ℂ)‖ ≤ |b| := fun h => hz (mem_lowC.2 h)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sgn, not_le, abs_of_nonneg
        (g3.trans (g2.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hz0) hz0))] at h2
      exact (le_abs_self b).trans h2.le
    obtain ⟨z, h1, h2, h3, h4, h5⟩ := ((cum_total (w := c.w) s).and ((hg.eventually (val_top (u := u))).and
      ((off_far hS1 s).and ((off_far (Finset.finite_toSet (spots c.w s)) s).and
        (eventually_gt_atTop 0))))).exists
    have hpos : 0 < s.sign * (s.sign * z) := by rw [sgn]; exact h5
    have h6 := heights_cum (k := k) hS.ord s hpos (not_spot h4)
    have hgz : 0 < g z := lt_of_le_of_lt g3 (g2 (mem_Ici.2 le_rfl) (mem_Ici.2 h5.le) h5)
    have hopp : c.chart (realPt (s.sign * z)) ∉ s.opp.physicalRay := by
      rw [g1 z h5.le, mem_opp, sgn]; exact not_lt.2 hgz.le
    have hnear : near s c.chart (s.sign * z) := by
      have h7 : ∀ᶠ x in 𝓝 (s.sign * z), 0 < s.sign * x :=
        (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hpos
      filter_upwards [h7] with x hx
      rw [← sgn s x, g1 _ hx.le]
      refine ⟨_, ?_, rfl⟩
      show 0 < s.sign * (s.sign * _)
      rw [sgn]
      exact lt_of_le_of_lt g3 (g2 (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx)
    have h8 := (hv _ h3).2.1 hopp
    unfold seen at h8
    rw [ite_eq_left hnear, h6, sgn, h1, g1 z h5.le] at h8
    have h9 : |(value (realPt (s.sign * g z))).re| = g z := by
      show |s.sign * g z| = g z
      rw [abs_sgn, abs_of_pos hgz]
    rw [h9, h2] at h8
    have h10 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) hl) h8
    linarith
  · have hcl : IsClosed c.past.trace := N9_8.isClosed_trace _
    have hnp : pole ∉ c.past.trace := by
      intro hp
      have h1 : pole ∈ c.chart '' shut s := by rw [hS.trav.left]; exact Or.inr hp
      obtain ⟨q, hq, e⟩ := h1
      have h2 : q = pole := hE.inj (shut_sub s hq) (N9_3Fin.rim_sub s (Or.inr (Or.inl rfl)))
        (e.trans hE.inf.symm)
      obtain ⟨x, -, hx⟩ := hq
      exact OnePoint.coe_ne_infty _ (hx.trans h2)
    obtain ⟨z, h1, h2, h3, h4, h5⟩ := ((cum_total (w := c.w) s.opp).and
      (((hlim s.opp).eventually (hcl.isOpen_compl.mem_nhds hnp)).and
      ((off_far hS1 s.opp).and ((off_far (Finset.finite_toSet (spots c.w s.opp)) s.opp).and
        (eventually_gt_atTop 0))))).exists
    have hpos : 0 < s.opp.sign * (s.opp.sign * z) := by rw [sgn]; exact h5
    have h6 := heights_cum (k := k) hS.ord s.opp hpos (not_spot h4)
    have h7 : c.chart (realPt (s.opp.sign * z)) ∈ s.opp.physicalRay := by
      have h8 : c.chart (realPt (s.opp.sign * z)) ∈ c.chart '' shut s :=
        ⟨_, ⟨_, by rw [sign_opp] at hpos ⊢; simp only [mem_ofPred_eq]; linarith, rfl⟩, rfl⟩
      rw [hS.trav.left] at h8
      exact h8.resolve_right h2
    have h8 := (hv _ h3).1 h7
    rw [h6, sgn, h1, sign_opp] at h8
    have h9 : s.sign * lam k * (1 + c.w.total s.opp) = s.sign * lam k * (1 + avoid k) := by linarith
    have h10 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) hl) h9
    linarith

/-- The values and the jumps of the wall lie in `A`, and it has at most `N` steps. -/
structure WData (A : Set ℝ) (N : ℕ) (u : Wall) : Prop where
  valid : u.valid
  bot : u.bottom ∈ A
  val : ∀ r, 0 ≤ r → u.val r ∈ A
  jump : ∀ m ∈ u.steps, m.2 ∈ A
  len : u.steps.length ≤ N

/-- The boundary values that can occur. -/
def VA (k : ℝ) (s : Side) (A : Set ℝ) : Set ℝ :=
  insert (-(s.sign * lam k * (1 + avoid k))) ((fun x => s.sign * lam k * (x - 1)) '' A)

/-- The weights that can occur. -/
def QA (k : ℝ) (s : Side) (A : Set ℝ) : Set ℝ :=
  insert (avoid k) ((fun x => -2 + x) '' A ∪ A) ∪ DV k (VA k s A)

theorem wts_entry {p : Pass} (hk : ordinary p.k) (hR : Regular p) {A : Set ℝ} (h0 : (0 : ℝ) ∈ A) {N : ℕ}
    (hu : WData A N p.data) : ∀ n, (p.cursor n).done = false →
      ∀ σ, ∀ r ∈ wts (p.cursor n).w σ, r ∈ QA p.k p.side A := by
  intro n
  induction n with
  | zero =>
    intro _ σ r hr
    have h1 := N8_4Fin.pw_side (k := p.k) p.side hu.valid
    rcases side_cases σ p.side with e | e <;> subst e
    · have hr' : r ∈ ((passWord p.k p.side p.data).atSide p.side).map Prod.snd := hr
      rw [h1.1, List.map_cons, List.mem_cons, List.map_map] at hr'
      rcases hr' with rfl | hr'
      · exact Or.inl (Or.inr (Or.inl ⟨_, hu.bot, rfl⟩))
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr'
        exact Or.inl (Or.inr (Or.inr (hu.jump m hm)))
    · have hr' : r ∈ ((passWord p.k p.side p.data).atSide p.side.opp).map Prod.snd := hr
      rw [h1.2] at hr'
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr'
      exact Or.inl (Or.inl hr')
  | succ n ih =>
    intro h σ r hr
    have hn := not_done_of_succ h
    obtain ⟨ζ, x, hs⟩ := exists_step hk hu.valid hR h
    have hS := (st_all hk hu.valid hR n hn).1
    have hV : InV ((p.cursor n).w.heights p.k) (VA p.k p.side A) := by
      obtain ⟨S, hS1, hv⟩ := hS.hgt
      refine ⟨S, hS1, fun y hy => ?_⟩
      by_cases ho : (p.cursor n).chart (realPt y) ∈ p.side.opp.physicalRay
      · exact Or.inl ((hv y hy).1 ho)
      · refine Or.inr ⟨_, ?_, ((hv y hy).2.1 ho).symm⟩
        unfold seen
        split_ifs
        · exact hu.val _ (abs_nonneg _)
        · exact h0
    rcases hs.wt _ hV σ r hr with h1 | h1
    · exact ih hn σ r h1
    · exact Or.inr h1

/-- **The lists of weights lie in a finite set.** -/
theorem wts_mem (k : ℝ) (hk : ordinary k) (s : Side) {A : Set ℝ} (hA : A.Finite) (h0 : (0 : ℝ) ∈ A)
    (N n₀ : ℕ) : ∃ G : Set (List ℝ), G.Finite ∧ ∀ p : Pass, p.k = k → p.side = s → Regular p →
      WData A N p.data → ∀ n ≤ n₀, (p.cursor n).done = false → ∀ σ, wts (p.cursor n).w σ ∈ G := by
  have hV : (VA k s A).Finite := (hA.image _).insert _
  have hQ : (QA k s A).Finite := (((hA.image _).union hA).insert _).union (finite_DV k hV)
  refine ⟨_, finite_lists hQ (N + 2 + 3 * n₀), ?_⟩
  rintro p rfl rfl hR hu n hn h σ
  refine ⟨?_, wts_entry hk hR h0 hu n h σ⟩
  have h1 := size_cursor hu.valid hR n h
  have h2 : (wts (p.cursor n).w σ).length ≤ size (p.cursor n).w := by
    unfold wts size
    rw [List.length_map]
    cases σ
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  have := hu.len
  omega

end IGBlueprint.Lib.N10_7Fin
