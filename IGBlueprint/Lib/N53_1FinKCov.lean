import IGBlueprint.Lib.N53_1FinKLnd

/-!
# Node 53.1, `HostStep`: a piece of the wall before the landing is not covered by the rays of the mark

`Pln.not_cover`: before the merging time the two rays of the mark do not cover any interval of the wall. One of countably many lines of the
logarithmic plane about the mark would contain an interval of the wall. A line of the other angle does not, and a line of the same angle would give an earlier
merging.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N28_4Fin (Nice pos crv Ridge Mat CR)
open IGBlueprint.Lib.N29_11Fin (line prj Alt)
open IGBlueprint.Lib.N31_6Fin (exp_line exists_turn)
open IGBlueprint.Lib.N32_1Fin (World pth alt_symm)

/-- An interval in a countable union of closed sets has a subinterval in one of them. -/
theorem baire_ivl {ι : Type} [Countable ι] {F : ι → Set ℝ} (hF : ∀ i, IsClosed (F i)) {x₁ x₂ : ℝ} (hx : x₁ < x₂) (h : ∀ x ∈ Icc x₁ x₂, ∃ i, x ∈ F i) :
    ∃ i p q, p < q ∧ Icc p q ⊆ Icc x₁ x₂ ∧ Icc p q ⊆ F i := by
  have : Nonempty (Icc x₁ x₂) := ⟨⟨x₁, left_mem_Icc.2 hx.le⟩⟩
  obtain ⟨i, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed (f := fun i => (Subtype.val ⁻¹' F i : Set (Icc x₁ x₂)))
    (fun i => (hF i).preimage continuous_subtype_val) (eq_univ_of_forall fun s => mem_iUnion.2 (h s s.2))
  obtain ⟨U, hU, hUE⟩ := isOpen_induced_iff.1 (isOpen_interior (s := (Subtype.val ⁻¹' F i : Set (Icc x₁ x₂))))
  have h0 : x₀.1 ∈ U := by have : x₀ ∈ Subtype.val ⁻¹' U := hUE ▸ hx₀; exact this
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hU _ h0
  have key : ∀ x ∈ Icc x₁ x₂, |x - x₀.1| < ε → x ∈ F i := fun x hx hxe => by
    have h1 : (⟨x, hx⟩ : Icc x₁ x₂) ∈ interior (Subtype.val ⁻¹' F i : Set (Icc x₁ x₂)) :=
      hUE ▸ (hB (by rwa [Metric.mem_ball, Real.dist_eq]) : x ∈ U)
    exact (interior_subset h1 : (⟨x, hx⟩ : Icc x₁ x₂) ∈ (Subtype.val ⁻¹' F i : Set (Icc x₁ x₂)))
  rcases lt_or_ge x₀.1 x₂ with h2 | h2
  · refine ⟨i, x₀, min x₂ (x₀ + ε / 2), lt_min h2 (by linarith), Icc_subset_Icc x₀.2.1 (min_le_left _ _), fun x hx =>
      key x ⟨x₀.2.1.trans hx.1, hx.2.trans (min_le_left _ _)⟩ ?_⟩
    have := hx.2.trans (min_le_right _ _)
    rw [abs_lt]; constructor <;> linarith [hx.1]
  · have h3 : x₁ < x₀.1 := hx.trans_le h2
    refine ⟨i, max x₁ (x₀ - ε / 2), x₀, max_lt h3 (by linarith), Icc_subset_Icc (le_max_left _ _) x₀.2.2, fun x hx =>
      key x ⟨(le_max_left _ _).trans hx.1, hx.2.trans x₀.2.2⟩ ?_⟩
    have := (le_max_right _ _).trans hx.1
    rw [abs_lt]; constructor <;> linarith [hx.2]

namespace Pln
variable {k : ℝ} {E E' : ℂ → PlaneRay} {S : Set ℂ} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {z u : ℂ}
variable (G : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u)
include G

/-- The ray of the mark as a plane ray. -/
def pr (_ : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u) (s : Side) : PlaneRay := s.select (E u) (E' u)

theorem nice (s : Side) : Nice (G.pr s) := by
  cases s
  · exact G.W.nL _ G.hu
  · exact G.W.nR _ G.hu

theorem pr_pos (s : Side) : pos (G.pr s) u = G.ray s := by cases s <;> rfl

/-- The wall has a lift about the mark. -/
theorem wall_lift (s : Side) : ∃ c : ℝ → ℂ, Continuous c ∧ prj u c = G.wall s := by
  cases s
  · obtain ⟨i, hi, -⟩ := N32_1Fin.idx_unique G.W G.hz G.hu G.ne.symm 0
    obtain ⟨-, c, h1, h2, -⟩ := N32_1Fin.idx_path G.W G.hz G.hu hi
    exact ⟨c, h1, h2⟩
  · obtain ⟨i, hi, -⟩ := N32_1Fin.idx_unique G.W.sw G.hz G.hu G.ne.symm 0
    obtain ⟨-, c, h1, h2, -⟩ := N32_1Fin.idx_path G.W.sw G.hz G.hu hi
    exact ⟨c, h1, h2⟩

/-- **No interval of the wall before the landing is covered by the two rays.** -/
theorem not_cover (s : Side) {T t : ℝ} (hl : ∀ s' t', Mat (G.ray s) (G.wall s) s' t' → T ≤ s' ∧ t ≤ t') {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hxt : x₂ < t) :
    ∃ r ∈ Icc x₁ x₂, ∀ e, G.wall s r ∉ range (G.ray e) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, hp⟩ := G.wall_lift s
  have hcv : ∀ r, Complex.exp (c r) + u = G.wall s r := fun r => congrFun hp r
  obtain ⟨⟨e, j⟩, p, r, hpr, hsub, hF⟩ := baire_ivl (F := fun i : Side × ℤ => c ⁻¹' range (line (G.pr i.1) i.2))
    (fun i => (N29_9Fin.line_embedding (N29_11Fin.properLine (G.nice i.1) i.2)).isClosed_range.preimage hc) hx fun r hr => by
      obtain ⟨e, r', h⟩ := hcon r hr
      have h1 : Complex.exp (c r) = Complex.exp (line (G.pr e) 0 r') := by
        refine add_right_cancel (b := u) ?_
        rw [hcv, exp_line (G.nice e), G.pr_pos, h]
      obtain ⟨n, hn⟩ := exists_turn h1
      refine ⟨(e, 0 + n), r', ?_⟩
      rw [hn]; exact N31_6Fin.line_turn _ _ _ _
  have hrun : c '' Icc p r ⊆ range (line (G.pr e) j) := image_subset_iff.2 hF
  by_cases he : e = s
  · subst he
    have pl := N29_11Fin.properLine (G.nice e) j
    obtain ⟨t', ht', t'', e1, h1⟩ := N29_11Fin.exists_run pl hc (z := u) (by rw [hp]; exact (G.ridge_w e).arc) hpr hrun
    have hq : prj u (line (G.pr e) j) = G.ray e := (N29_11Fin.prj_line (G.nice e) j u).trans (G.pr_pos e)
    rw [hq, hp] at h1
    have e2 : G.ray e t'' = G.wall e t' := by rw [← hq, ← hp]; exact congrArg (fun w => Complex.exp w + u) e1
    rcases h1 with h1 | h1
    · have h3 := (hl _ _ (N28_4Fin.mat_of_rule (G.ridge e) (G.ridge_w e) (fun _ _ => G.rule e) h1)).2
      linarith [ht'.2, (hsub ⟨hpr.le, le_rfl⟩).2]
    · exact (G.rule e e2).norev h1
  · cases s <;> cases e
    · exact he rfl
    · exact G.W.sw.noRun G.hz G.hu c hc hp j p r hpr hrun
    · exact G.W.noRun G.hz G.hu c hc hp j p r hpr hrun
    · exact he rfl

end Pln
end IGBlueprint.Lib.N53_1Fin
