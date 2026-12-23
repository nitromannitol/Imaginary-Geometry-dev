import IGBlueprint.Lib.N69_3FinRoZ

/-!
# Node 69.3: a line stage which starts at the root, for a plan

`stage_root`: as `stage_cover`, for a stage whose tip is still the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N47_4Fin (ext)

variable {K : ℝ} {b₀ b : Steps} {C : Set Sample} {g ω : HField} {v : BoundaryPlan} {i : BoundaryTurn} {j n : ℕ}

/-- **A line stage which starts at the root stays on the extreme walk of its side.** -/
theorem stage_root (hK : 4 < K) (hb₀ : b₀.valid) (hwd : b₀.word (dual K) 0 0 = b.word (dual K) 0 0) {c : Outward} (hc : c = rt (dual K) b₀ g)
    (hP : Prg (dual K) C b 0 v c ω) (hh : Prg (dual K) C b 0 (hat v j i) c ω) (hj : v[j]? = some i) (ha : |i.θ| ≤ π / 2) {Nf : Side → ℕ}
    (hE : ∀ s, Run (dual K) C b 0 (ext s) c ω (Nf s) 0 (foreverTurn s.θ s))
    (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes)
    (hd : (runOf (dual K) v c n).state.done = false) (hidx : (runOf (dual K) v c n).index = j) (hr : ¬ (runOf (dual K) v c n).state.runs (dual K) i.θ)
    (hfin : (runOf (dual K) v c n).state.past.finish = pt 0)
    {x : ℝ} (hx : x ∈ (wside (runOf (dual K) v c n) (dual K) i).ray)
    (hx' : ∀ z ∈ ((runOf (dual K) v c n).state.turn (dual K) i.θ).sites (wside (runOf (dual K) v c n) (dual K) i),
      z ∈ (wside (runOf (dual K) v c n) (dual K) i).ray →
      (wside (runOf (dual K) v c n) (dual K) i).sign * x ≤ (wside (runOf (dual K) v c n) (dual K) i).sign * z) :
    ∃ s, (runOf (dual K) v c n).state.chart (realPt x) ∈ (runOf (dual K) v c n).state.past.trace ∪ (runOf (dual K) (ext s) c (Nf s)).state.past.trace := by
  have hT : c.state.past.finish = pt 0 := by rw [hc]; exact rt_finish _ _ _
  have hk := hP.hk
  have hT0 : Rooted c := rooted_of hT
  have hjl : j < v.length := (List.getElem?_eq_some_iff.1 hj).1
  have hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π := hP.ang
  obtain ⟨M, H⟩ := hh.hat_run hjl.le
  have hsame : runOf (dual K) (hat v j i) c n = runOf (dual K) v c n := hat_eq hj n hidx.le
  have hnM : n < M := by
    by_contra hc
    have h1 : runOf (dual K) (hat v j i) c n = runOf (dual K) (hat v j i) c M := atStage_ended (not_lt.1 hc) (Or.inl H.done)
    rw [← hsame, h1, H.done] at hd; exact Bool.noConfusion hd
  rw [← hsame] at hd hidx hr hfin hx hx' ⊢
  set y := runOf (dual K) (hat v j i) c n with hy
  obtain ⟨τ, h0⟩ := H.prg.exists_time (r := (0 : ℝ)) hnM.le
  obtain ⟨τ', h1⟩ := H.prg.exists_time (r := (0 : ℝ)) (Nat.succ_le_of_lt hnM)
  obtain ⟨q, f, θ, hAt⟩ := H.prg.exists_at hd
  obtain ⟨s', ξ, hL⟩ := H.walk_stage hd hidx hr hAt h0 h1
  have hE := hE s'
  set N := Nf s' with hN
  refine ⟨s', ?_⟩
  -- the extreme walk
  have hE0 : Time (dual K) (0 : ℝ) (ext s') c N 0 0 := by
    obtain ⟨τ₀, h2⟩ := hE.prg.exists_time (r := (0 : ℝ)) (Nat.zero_le N)
    rwa [h2.first hE.prg hE.simple] at h2
  have hB := track hE hbv hb hT0 (n₀ := 0) rfl hE0 (Nat.zero_le N) one_pos
  have hB0 : (N47_3Fin.way (dual K) (0 : ℝ) (ext s') c N).run 0 = realPt (0 : ℝ) := by
    show (N47_3Fin.way (dual K) (0 : ℝ) (ext s') c N).start = realPt (0 : ℝ)
    rw [(hE.prg.way_facts N).1]
    show translate ((0 : ℝ) : ℂ) (c.state.chart (pt 0)) = realPt (0 : ℝ)
    rw [hE.prg.fit.geo.tip, hT]
    show pt (0 + ((0 : ℝ) : ℂ)) = _
    rw [zero_add]; rfl
  have hang : s'.sign * (foreverTurn s'.θ s').θ ≤ s'.sign * (N47_3Fin.hold i).θ := by
    have h3 := abs_le.1 ha
    show s'.sign * s'.θ ≤ s'.sign * i.θ
    cases s' <;> simp only [Side.θ, Side.sign] <;> linarith [h3.1, h3.2]
  have hid : ∀ p, emb 0 c p = p := fun p => by
    show translate ((0 : ℝ) : ℂ) (c.state.chart p) = p
    rw [hc, cha_zero, N42_1Fin.translate_zero]; rfl
  have hAτ : (N47_3Fin.way (dual K) 0 (hat v j i) c M).run τ = realPt 0 := by
    rw [h0.run H.prg, hid]; exact hfin
  have hcov : ∀ t ∈ Icc τ τ', (N47_3Fin.way (dual K) 0 (hat v j i) c M).run t ∈ (N47_3Fin.way (dual K) 0 (ext s') c N).trace := fun t ht =>
    line_root hL hB hB0 hbv hang hAτ (fun h => by
      subst hc
      obtain ⟨ε, h1, h2⟩ := first_piece hK hb₀ hE (by rw [hwd]; exact h)
      refine ⟨ε, h1, fun y h3 h4 => ?_⟩
      rw [(hE.prg.way_facts N).2.2]
      exact ⟨_, h2 y h3 h4, hid _⟩) ht
  -- the point of the stage
  have hfit := ((H.prg.st n).live hd).1
  have hi : N47_3Fin.hold i ∈ hat v j i := H.mem
  have hcum := wside_dead (turnW_ordered hfit.ord _) (i := N47_3Fin.hold i) (fun h => hr ⟨hd, h⟩)
  have hstep : y.state.chart (realPt x) ∈ (runOf (dual K) (hat v j i) c (n + 1)).state.past.trace := by
    rw [Run.succ_eq, step_walk (H.not_ended hd hidx) (H.idx hidx) hr]
    rcases lt_or_eq_of_le (le_top : wtime y (dual K) (N47_3Fin.hold i) ≤ ⊤) with ht | ht
    · rw [walk_fin ht, (walk_fit hk H.prg.ang hfit hi hcum wend_nonneg fun x hx hx' => wend_free hx hx').2]
      refine Or.inr (mem_image_of_mem _ ?_)
      rw [linePiece_trace wend_nonneg]
      refine ⟨x, ⟨(show 0 < _ * x from hx).le, ?_⟩, rfl⟩
      have hs := wend_site ht (by
        have e1 : wtime y (dual K) (N47_3Fin.hold i) = Outward.lengthToVertex (y.state.turn (dual K) i.θ) (wside y (dual K) (N47_3Fin.hold i)) := min_eq_right le_top
        show ¬ (⊤ : ℝ≥0∞) ≤ _
        rw [not_le]; exact e1 ▸ ht)
      exact hx' _ hs.1 hs.2
    · have hfree : ∀ z ∈ (y.state.turn (dual K) i.θ).sites (wside y (dual K) (N47_3Fin.hold i)), z ∉ (wside y (dual K) (N47_3Fin.hold i)).ray := fun z hz hz' =>
        absurd (ht ▸ wtime_le (i := N47_3Fin.hold i) hz hz') (not_le.2 ENNReal.ofReal_lt_top)
      rw [walk_top ht, (walk_ray hk hfit hi hcum hfree).2.2]
      refine Or.inr (mem_image_of_mem _ ?_)
      rw [N7_3Fin.alongRay_trace]
      exact Or.inr ⟨x, (show 0 < _ * x from hx).le, rfl⟩
  have hseen := H.prg.inSeen (n + 1) hstep
  have h3 : emb (0 : ℝ) c (y.state.chart (realPt x)) ∈ (N47_3Fin.way (dual K) (0 : ℝ) (hat v j i) c M).run '' Icc 0 τ' := by
    rw [h1.image H.prg]; exact mem_image_of_mem _ hstep
  obtain ⟨t, ht, h4⟩ := h3
  rcases le_total t τ with h5 | h5
  · have h6 : emb (0 : ℝ) c (y.state.chart (realPt x)) ∈ emb (0 : ℝ) c '' y.state.past.trace := by
      rw [← h0.image H.prg]; exact ⟨t, ⟨ht.1, h5⟩, h4⟩
    obtain ⟨z, hz, h7⟩ := h6
    exact Or.inl (H.prg.emb_inj (H.prg.inSeen n hz) hseen h7 ▸ hz)
  · have h6 := hcov t ⟨h5, ht.2⟩
    rw [h4, (hE.prg.way_facts N).2.2] at h6
    obtain ⟨z, hz, h7⟩ := h6
    exact Or.inr (H.prg.emb_inj (hE.prg.inSeen N hz) hseen h7 ▸ hz)

end IGBlueprint.Lib.N69_3Fin
