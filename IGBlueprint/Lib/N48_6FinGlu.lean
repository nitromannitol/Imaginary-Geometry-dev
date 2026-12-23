import IGBlueprint.Lib.N48_4FinUnq
import IGBlueprint.Lib.N48_1FinSmall

/-!
# Node 48.6: gluing a path along a closed set of contacts

`glue_cont`: a function which is a continuous function `f` on a closed set `Z`, is continuous on each closed gap of `Z`, and is close to `f` on
all but finitely many gaps, is continuous. `Wal.finite_long`: finitely many lenses are long along a wall. `finite_big`: finitely many closed
lenses are not in a small ball around their ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- **Gluing.** -/
theorem glue_cont {X ι : Type*} [PseudoMetricSpace X] {f g : ℝ → X} {Z : Set ℝ} {T : Set ι} {u w : ι → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hZ : Z ⊆ Icc 0 1) (uZ : ∀ l ∈ T, u l ∈ Z) (wZ : ∀ l ∈ T, w l ∈ Z)
    (free : ∀ l ∈ T, ∀ y ∈ Ioo (u l) (w l), y ∉ Z) (gap : ∀ y ∈ Icc (0:ℝ) 1, y ∉ Z → ∃ l ∈ T, y ∈ Ioo (u l) (w l))
    (hg : ∀ y ∈ Z, g y = f y) (hc : ∀ l ∈ T, ContinuousOn g (Icc (u l) (w l)))
    (sm : ∀ ε > 0, {l ∈ T | ¬ ∀ y ∈ Ioo (u l) (w l), dist (g y) (f (u l)) ≤ ε ∧ dist (g y) (f (w l)) ≤ ε}.Finite) :
    ContinuousOn g (Icc 0 1) := by
  intro y hy
  by_cases hyZ : y ∈ Z
  swap
  · obtain ⟨l, hl, h⟩ := gap y hy hyZ
    exact ((hc l hl).continuousAt (Icc_mem_nhds h.1 h.2)).continuousWithinAt
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.1 (hf y hy) (ε / 2) (half_pos hε)
  set F := {l ∈ T | ¬ ∀ y ∈ Ioo (u l) (w l), dist (g y) (f (u l)) ≤ ε / 2 ∧ dist (g y) (f (w l)) ≤ ε / 2} with hF
  have hfin : F.Finite := sm _ (half_pos hε)
  have hU : ⋂ l ∈ F, (Icc (u l) (w l) ∩ g ⁻¹' {p | ε ≤ dist p (f y)})ᶜ ∈ 𝓝 y := by
    refine (biInter_mem hfin).2 fun l hl => ?_
    have h1 : IsClosed (Icc (u l) (w l) ∩ g ⁻¹' {p | ε ≤ dist p (f y)}) :=
      (hc l hl.1).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_le continuous_const (continuous_id.dist continuous_const))
    refine h1.isOpen_compl.mem_nhds fun h => ?_
    have h2 : ε ≤ dist (g y) (f y) := h.2
    rw [hg y hyZ, dist_self] at h2
    exact absurd hε (not_lt.2 h2)
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min δ η, lt_min hδ hη, fun {x} hx hxy => ?_⟩
  rw [hg y hyZ]
  have hxδ := hxy.trans_le (min_le_left _ _)
  by_cases hxZ : x ∈ Z
  · rw [hg x hxZ]; exact (hfδ hx hxδ).trans (half_lt_self hε)
  obtain ⟨l, hl, h⟩ := gap x hx hxZ
  by_cases hlF : l ∈ F
  · have h1 := mem_iInter₂.1 (hb (mem_ball.2 (hxy.trans_le (min_le_right _ _)))) l hlF
    by_contra hn
    exact h1 ⟨Ioo_subset_Icc_self h, not_lt.1 hn⟩
  have h2 : ∀ y ∈ Ioo (u l) (w l), dist (g y) (f (u l)) ≤ ε / 2 ∧ dist (g y) (f (w l)) ≤ ε / 2 := by
    by_contra hn; exact hlF ⟨hl, hn⟩
  obtain ⟨h3, h4⟩ := h2 x h
  rw [Real.dist_eq, abs_lt] at hxδ
  rcases le_or_gt y (u l) with h5 | h5
  · have h6 := hfδ (hZ (uZ l hl)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.1])
    linarith [dist_triangle (g x) (f (u l)) (f y)]
  · have h7 : w l ≤ y := by
      by_contra hn; exact free l hl y ⟨h5, not_le.1 hn⟩ hyZ
    have h6 := hfδ (hZ (wZ l hl)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.2])
    linarith [dist_triangle (g x) (f (w l)) (f y)]

variable {a c : Passage} {T : Set Lens} {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ}

/-- **Finitely many lenses are long along a wall.** -/
theorem finite_long (W : Wal a c T f Z u w) {δ : ℝ} (hδ : 0 < δ) : {l ∈ T | δ ≤ w l - u l}.Finite := by
  refine Set.Finite.of_injOn (f := fun l => ⌊u l / δ⌋₊) (t := Iic ⌊1 / δ⌋₊) (fun l hl => ?_) (fun l hl l' hl' e => ?_) (finite_Iic _)
  · have := (W.Zs (W.uZ l hl.1)).2
    exact Nat.floor_le_floor (by gcongr)
  · by_contra hn
    have key : ∀ {l l' : Lens}, l ∈ T → l' ∈ T → δ ≤ w l - u l → w l ≤ u l' → ⌊u l / δ⌋₊ < ⌊u l' / δ⌋₊ := by
      intro l l' h1 h2 h3 h4
      have h5 : u l / δ + 1 ≤ u l' / δ := by
        rw [div_add_one hδ.ne']; gcongr; linarith
      have h6 : 0 ≤ u l / δ := div_nonneg (W.Zs (W.uZ l h1)).1 hδ.le
      calc ⌊u l / δ⌋₊ < ⌊u l / δ⌋₊ + 1 := Nat.lt_succ_self _
        _ = ⌊u l / δ + 1⌋₊ := (Nat.floor_add_one h6).symm
        _ ≤ _ := Nat.floor_le_floor h5
    have e : ⌊u l / δ⌋₊ = ⌊u l' / δ⌋₊ := e
    rcases W.sep hl.1 hl'.1 hn with h | h
    · exact absurd e (key hl.1 hl'.1 hl.2 h).ne
    · exact absurd e (key hl'.1 hl.1 hl'.2 h).ne'

variable {s₀ s₁ t₀ t₁ : Lens → ℝ}

/-- **Finitely many closed lenses are not small.** -/
theorem finite_big (H : Str a c) (hC : ∀ l ∈ T, Cof a c l (s₀ l) (s₁ l) (t₀ l) (t₁ l)) (W : Wal a c T a.pos (Con a c) s₀ s₁)
    (W' : Wal a c T c.pos (Con c a) t₀ t₁) {ε : ℝ} (hε : 0 < ε) :
    {l ∈ T | ¬ (closure (jordanIn (loop a.pos c.pos (s₀ l) (s₁ l) (t₀ l) (t₁ l))) ⊆ closedBall (lineArc a.pos (s₀ l)) ε ∧
      closure (jordanIn (loop a.pos c.pos (s₀ l) (s₁ l) (t₀ l) (t₁ l))) ⊆ closedBall (lineArc a.pos (s₁ l)) ε)}.Finite := by
  have hu : ∀ {f : ℝ → ℂ}, ProperLine f → ∃ δ > 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, dist x y < δ → dist (lineArc f x) (lineArc f y) < ε :=
    fun hf => Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (lineArc_continuousOn hf)) ε hε
  obtain ⟨δ, hδ, h1⟩ := hu H.la
  obtain ⟨δ', hδ', h2⟩ := hu H.lc
  refine ((finite_long W hδ).union (finite_long W' hδ')).subset fun l hl => ?_
  by_contra hn
  have h3 : ¬ δ ≤ s₁ l - s₀ l := fun h => hn (.inl ⟨hl.1, h⟩)
  have h4 : ¬ δ' ≤ t₁ l - t₀ l := fun h => hn (.inr ⟨hl.1, h⟩)
  have h3 := not_le.1 h3
  have h4 := not_le.1 h4
  have h := (hC l hl.1).cell
  refine hl.2 ⟨?_, ?_⟩
  · refine closure_minimal (N48_1Fin.jordanIn_ball hε.le ?_) isClosed_closedBall
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (h1 x (h.sIcc hx) _ h.s0I (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).le
    · rw [mem_closedBall, h.opening]
      exact (h2 x (h.tIcc hx) _ h.t0I (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).le
  · refine closure_minimal (N48_1Fin.jordanIn_ball hε.le ?_) isClosed_closedBall
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (h1 x (h.sIcc hx) _ h.s1I (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).le
    · rw [mem_closedBall, h.closing]
      exact (h2 x (h.tIcc hx) _ h.t1I (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).le

end IGBlueprint.Lib.N48_6Fin
