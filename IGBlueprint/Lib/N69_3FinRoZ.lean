import IGBlueprint.Lib.N69_3FinRoP

/-!
# Node 69.3: a line stage which starts at the root

`cum_root`: near the root the reading of the data is the weight at `0`. `first_piece`: if this weight is at most `-2` for the extreme angle of a side, the
extreme walk of the side begins along the line. **`root_cover`**: a line stage from the root stays on the extreme walk of its side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N59_1Fin (Near Along)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N47_4Fin (ext ahead_ne reading_mono)
open IGBlueprint.Lib.N47_2Fin.Wal (near_finite)

variable {k : ℝ} {C : Set Sample} {b : Steps} {g ω : HField} {i : BoundaryTurn} {s : Side} {N : ℕ} {S A : Curve} {τ τ' : ℝ} {F : SphereMap} {q : Curve}
  {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {ξ : ℝ → ℝ}

/-- **The reading of the data near the root.** -/
theorem cum_root (hk : flowing k) (hb : b.valid) (α : ℝ) (s : Side) :
    Near b k α s 0 fun v => v = (turnW k (b.word k 0 0) (α - 0)).cum s 0 := by
  have hf : Fit k b [foreverTurn s.θ s] (translate ((0 : ℝ) : ℂ)) (Curve.const (realPt 0)) (b.word k 0 0) 0 := fit_initial hk hb
  set v := turnW k (b.word k 0 0) (α - 0) with hvd
  have hvo : v.ordered := turnW_ordered hf.ord _
  obtain ⟨T, hT, hv⟩ := hf.vis
  have h3 : Tendsto (fun y : ℝ => |y|) (𝓝[N47_2Fin.Wal.far s 0] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := N47_2Fin.Wal.far s 0))
      rwa [abs_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← N47_2Fin.Wal.ray_eq] at hy
      exact abs_pos.2 (ray_ne hy)
  have hset : {x : ℝ | 0 < s.sign * (x - 0)} = N47_2Fin.Wal.far s 0 := by
    rw [← N47_2Fin.Wal.ray_eq]; ext x; show 0 < s.sign * (x - 0) ↔ 0 < s.sign * x; rw [sub_zero]
  unfold Near
  rw [hset]
  filter_upwards [h3.eventually (cum_right v s 0), near_finite hT s 0, near_finite (N7_1H.finite_marks v) s 0, self_mem_nhdsWithin] with y h4 h5 h6 h7
  rw [← N47_2Fin.Wal.ray_eq] at h7
  have h8 := hv s y h7 h5 y (by show pt ((y : ℂ) + ((0 : ℝ) : ℂ)) = _; rw [Complex.ofReal_zero, add_zero]; rfl) (fun h => by
    have h9 : realPt y = realPt 0 := N47_2Fin.Pie.const_eq h
    exact ray_ne h7 (N7_3Fin.realPt_inj h9))
  rw [← h4, cum_heights hk.1 hvo h7 h6, hvd, turnW_heights hk.1 _ _ (ray_ne h7)]
  unfold Steps.reading
  rw [← h8]
  ring_nf

theorem cha_zero (k : ℝ) (b : Steps) (g : HField) (p : Sph) : (rt k b g).state.chart p = p := by
  show translate ((0 : ℝ) : ℂ) p = p
  rw [N42_1Fin.translate_zero]; rfl

variable {K : ℝ} {b₀ : Steps}

/-- **The extreme walk of a side begins along the line.** -/
theorem first_piece (hK : 4 < K) (hb : b₀.valid) (hE : Run (dual K) C b 0 (ext s) (rt (dual K) b₀ g) ω N 0 (foreverTurn s.θ s))
    (h : (turnW (dual K) (b₀.word (dual K) 0 0) (s.θ - 0)).cum s 0 ≤ -2) :
    ∃ ε > 0, ∀ y : ℝ, 0 ≤ s.sign * y → s.sign * y ≤ ε → realPt y ∈ (runOf (dual K) (ext s) (rt (dual K) b₀ g) N).state.past.trace := by
  set c := rt (dual K) b₀ g with hc
  have hk := hE.prg.hk
  have h0 : runOf (dual K) (ext s) c 0 = c := run_rt hK hb _ g 0
  have hN : 1 ≤ N := by
    by_contra hN
    obtain rfl : N = 0 := by omega
    have := hE.done
    rw [h0] at this; exact Bool.noConfusion this
  have hfit := ((hE.prg.st 0).live (by rw [h0]; rfl)).1
  have hs1 : runOf (dual K) (ext s) c 1 = c.step (dual K) (ext s) := by rw [Run.succ_eq, h0]
  have hne := hE.not_ended (n := 0) (by rw [h0]; rfl) (by rw [h0]; rfl)
  rw [h0] at hfit hne
  have hidx : (ext s)[c.index]? = some (foreverTurn s.θ s) := rfl
  have hcum : (c.state.turn (dual K) (foreverTurn s.θ s).θ).cum s 0 ≤ -2 := h
  have hr : ¬ c.state.runs (dual K) (foreverTurn s.θ s).θ := fun hr => absurd ((ready_iff.1 hr.2).2 s) (not_lt.2 hcum)
  have hside : wside c (dual K) (foreverTurn s.θ s) = s := ite_eq_left hcum
  have hsub : (runOf (dual K) (ext s) c 1).state.past.trace ⊆ (runOf (dual K) (ext s) c N).state.past.trace :=
    N49_3Fin.trace_prefix (run_pre hk hE.prg.path hN)
  have hi : foreverTurn s.θ s ∈ ext s := List.mem_singleton_self _
  have hcum' : (c.state.turn (dual K) (foreverTurn s.θ s).θ).cum (wside c (dual K) (foreverTurn s.θ s)) 0 ≤ -2 := by rw [hside]; exact hcum
  rcases lt_or_eq_of_le (le_top : wtime c (dual K) (foreverTurn s.θ s) ≤ ⊤) with ht | ht
  · have hwt : wtime c (dual K) (foreverTurn s.θ s) = Outward.lengthToVertex (c.state.turn (dual K) (foreverTurn s.θ s).θ)
        (wside c (dual K) (foreverTurn s.θ s)) := min_eq_right le_top
    have hs := wend_site ht (by
      show ¬ (⊤ : ℝ≥0∞) ≤ _
      rw [not_le]; exact hwt ▸ ht)
    have hpos := hs.2
    rw [hside] at hpos
    refine ⟨s.sign * wend c (dual K) (foreverTurn s.θ s), hpos, fun y h1 h2 => hsub ?_⟩
    rw [hs1, step_walk hne hidx hr, walk_fin ht, (walk_fit hk hE.prg.ang hfit hi hcum' wend_nonneg fun x hx hx' => wend_free hx hx').2]
    refine Or.inr ⟨realPt y, ?_, cha_zero _ _ _ _⟩
    rw [linePiece_trace wend_nonneg, hside]
    exact ⟨y, ⟨h1, h2⟩, rfl⟩
  · have hfree : ∀ z ∈ (c.state.turn (dual K) (foreverTurn s.θ s).θ).sites (wside c (dual K) (foreverTurn s.θ s)),
        z ∉ (wside c (dual K) (foreverTurn s.θ s)).ray := fun z hz hz' => absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)
    refine ⟨1, one_pos, fun y h1 _ => hsub ?_⟩
    rw [hs1, step_walk hne hidx hr, walk_top ht, (walk_ray hk hfit hi hcum' hfree).2.2]
    refine Or.inr ⟨realPt y, ?_, cha_zero _ _ _ _⟩
    rw [N7_3Fin.alongRay_trace, hside]
    exact Or.inr ⟨y, h1, rfl⟩

/-- **A line stage from the root stays on the extreme walk of its side.** -/
theorem line_root {S' B : Curve} {θ' : ℝ} (hL : Along k b i 0 S A τ τ' F q w l f θ s ξ) (hB : TrackOn C k θ' b g 0 S' B 0) (hB0 : B.run 0 = realPt 0)
    (hb : b.valid) (hθ : s.sign * θ' ≤ s.sign * i.θ) (hA : A.run τ = realPt 0)
    (hε : (turnW k (b.word k 0 0) (θ' - 0)).cum s 0 ≤ -2 → ∃ ε > 0, ∀ y : ℝ, 0 ≤ s.sign * y → s.sign * y ≤ ε → realPt y ∈ B.trace)
    {t : ℝ} (ht : t ∈ Icc τ τ') : A.run t ∈ B.trace := by
  have hk := hL.hk
  have h01 := hL.lin.lt_end
  have hle := hL.lin.le_one
  -- points of the stage near the root
  have key : ∀ ε > 0, ∀ z > τ, ∃ u ∈ Ioo τ (min z τ'), ∃ y : ℝ, A.run u = realPt y ∧ 0 < s.sign * (y - 0) ∧ s.sign * (y - 0) < ε := fun ε h1 z hz => by
    have h2 := ((N59_1Fin.re_cont A hA).mono_left (nhdsWithin_le_nhds (s := Ioi τ))).const_mul s.sign
    rw [mul_zero] at h2
    obtain ⟨u, h3, h4⟩ := ((h2.eventually (gt_mem_nhds h1)).and (Ioo_mem_nhdsGT (lt_min hz h01))).exists
    have h5 : u < τ' := h4.2.trans_le (min_le_right _ _)
    obtain ⟨y, h6, h7, -⟩ := hL.real ⟨h4.1, h5.le⟩ (h5.trans_le hle)
    refine ⟨u, h4, y, h6, h7, ?_⟩
    rw [h6] at h3
    rw [sub_zero]; exact h3
  have hcum : (turnW k (b.word k 0 0) (θ' - 0)).cum s 0 ≤ -2 := by
    have h1 := (cum_root hk hb i.θ s).and (cum_root hk hb θ' s)
    obtain ⟨ε, h2, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
    obtain ⟨u, h4, y, h5, h6, h7⟩ := key ε h2 _ h01
    have h8 : u < τ' := h4.2.trans_le (min_le_right _ _)
    obtain ⟨h9, -⟩ := hL.go ⟨h4.1.le, h8⟩ h5 h6
    have h10 : ∀ᶠ x : ℝ in 𝓝[{x | 0 < s.sign * (x - y)}] y, s.sign * (x - 0) < ε :=
      nhdsWithin_le_nhds ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds h7))
    have := ahead_ne s y
    obtain ⟨x, ⟨h11, h12⟩, h13⟩ := ((h9.and h10).and self_mem_nhdsWithin).exists
    have h14 : 0 < s.sign * (x - y) := h13
    have h15 : 0 < s.sign * (x - 0) := by rw [mul_sub] at h14 h6 ⊢; linarith
    obtain ⟨h16, h17⟩ := h3 (by
      rw [Real.dist_eq]
      cases s <;> simp only [Side.sign] at h12 h15 <;> rw [abs_lt] <;> constructor <;> linarith) h15
    rw [← h17]
    exact (reading_mono hk hθ x).trans h11
  obtain ⟨ε, h1, h2⟩ := hε hcum
  rcases ht.1.eq_or_lt with e | e
  · rw [← e, hA, ← hB0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · obtain ⟨u, h4, y, h5, h6, h7⟩ := key ε h1 t e
    have h8 : u < τ' := h4.2.trans_le (min_le_right _ _)
    refine line_cover hL hB hB0 hθ ⟨h4.1.le, h8⟩ ?_ h5 h6 ⟨(h4.2.trans_le (min_le_left _ _)).le, ht.2⟩
    rw [sub_zero] at h6 h7
    rw [h5]; exact h2 y h6.le h7.le

end IGBlueprint.Lib.N69_3Fin
