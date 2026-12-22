import IGBlueprint.Lib.Stm61_4
import IGBlueprint.Lib.N61_4FinOff
import IGBlueprint.Lib.N56_9FinAsm

/-!
# Node 61.4: the frozen statement from the steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin

/-- The involution `z ↦ -1/z`. -/
def flip (w : ℂ) : ℂ := -w⁻¹

theorem flip_flip (w : ℂ) : flip (flip w) = w := by unfold flip; rw [inv_neg, inv_inv, neg_neg]

theorem exchange_flip {w : ℂ} (hw : w ≠ 0) : exchange (pt w) = pt (flip w) := by
  rw [N17_2Raw.exchange_pt hw]
  congr 1
  unfold flip; push_cast; ring

theorem flip_mem {w : ℂ} (hw : w ∈ H) : flip w ∈ H := N7_1F.J_mem hw

theorem ne_zero {w : ℂ} (hw : w ∈ H) : w ≠ 0 := N7_1F.ne_zero_of_mem hw

theorem ray_pos (k : ℝ) (b : Steps) (z : ℂ) (θ : ℝ) (h : HField) (m : ℤ) :
    (rayAt k b z θ h m).pos = (rayAt k b z θ h 0).pos := by
  funext t
  show Complex.exp (deck m _) + z = Complex.exp (deck 0 _) + z
  rw [N29_1.exp_deck, N29_1.exp_deck]

theorem ray_germ {k : ℝ} {b : Steps} {z : ℂ} {θ : ℝ} {h : HField} {m : ℤ} {t : ℝ} {X : Set ℂ}
    (H : Germ (rayAt k b z θ h 0) t X) : Germ (rayAt k b z θ h m) t X := by
  unfold Germ at H ⊢; rwa [ray_pos]

/-- The times of `f` in `Y` without earlier times nearby are countable. -/
theorem lonely_countable (f : ℝ → ℂ) (Y : Set ℂ) :
    {t : ℝ | f t ∈ Y ∧ ∃ ε > 0, ∀ r ∈ Ioo (t - ε) t, f r ∉ Y}.Countable := by
  refine (countable_setOfPred_isolated_left_within (s := f ⁻¹' Y)).mono ?_
  rintro t ⟨h1, ε, hε, h2⟩
  refine ⟨h1, ?_⟩
  rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin]
  refine ⟨Ioi (t - ε), isOpen_Ioi, by simpa using hε, ?_⟩
  rintro r ⟨hr1, hr2, hr3⟩
  exact h2 r ⟨hr1, hr3⟩ hr2

/-- **The frozen statement of 61.4 from the steps.** -/
theorem n61_4_from (h1 : GermStep) (h2 : MeetStep) (h3 : SideStep) (h4 : AnalyticStep) (h5 : BrownStep) (h6 : MoveStep) :
    IGBlueprint.Lib.Stm.n61_4 := by
  intro K w L hK hw hc hl
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨-, z, hz⟩ : True ∧ ∃ z : ℕ → ℂ, denseList hWin z :=
    ⟨trivial, N28_2Fin.exists_dense_seeds hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have m2 : ∀ᵐ g ∂w.field K, ∀ (s : Side) (i j : ℕ) (σ τ : ℝ),
      let a := rayAt (dual K) (w.outerSteps K) (z i) s.θ (centeredOut (dual K) g)
      let a' := rayAt (dual K) (w.outerSteps K) (z j) s.opp.θ (centeredOut (dual K) g)
      (a 0).freshAt (a' 0) σ τ → (a 0).pos σ ∈ H → (a 0).pos σ ≠ z i → (a 0).pos σ ≠ z j →
        ∃ m n : ℤ, Meet (dual K) (a m) (a' n) σ τ := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    have h7 := h2 (dual K) (w.outerSteps K) (z i) (z j) s hk (N47_2Fin.outerSteps_valid K w) (hzH i) (hzH j)
    rw [← N56_9Fin.out_law K w] at h7
    exact ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h7
  rw [ae_ball_iff hc]
  intro c hcL
  filter_upwards [m2, h1 K w z c hK.1 hw hz (hl c hcL)] with g x2 x1 hav s
  obtain ⟨o, ho, hg⟩ := x1 hav
  set Z := c.originalArm K w g with hZ
  set X : Set ℂ := (c.front K w g s).finiteTrace with hX
  set Y : Set ℂ := (c.front K w g s.opp).finiteTrace with hY
  have hcont := N17_2Rev.continuous_exchange
  have htr : ∀ s, (Z s).trace = exchange '' (c.front K w g s).trace := fun s => N7_1C.trace_map _ hcont
  have hst : ∀ s, (Z s).start = exchange o := fun s => by
    rw [← ho s]; exact N6_3Fin.map_start_of hcont _
  have hinv : ∀ x, exchange (exchange x) = x := N3_2.exchange_exchange
  have mem : ∀ (s : Side) (e : ℂ), e ≠ 0 → (pt e ∈ (Z s).trace ↔ flip e ∈ (c.front K w g s).finiteTrace) := fun s e he => by
    rw [htr s]
    constructor
    · rintro ⟨x, hx, hxe⟩
      show pt (flip e) ∈ (c.front K w g s).trace
      rw [← exchange_flip he, ← hxe, hinv]; exact hx
    · intro h
      exact ⟨pt (flip e), h, by rw [← exchange_flip he, hinv]⟩
  -- the pinches, as points of the plane
  set E : Set ℂ := {e | e ∈ H ∧ (∀ s, pt e ∈ (Z s).trace) ∧ pt e ≠ exchange o} with hE
  set a : ℕ → ℝ → ℂ := fun i => (rayAt (dual K) (w.outerSteps K) (z i) s.θ (centeredOut (dual K) g) 0).pos with ha
  set Q : Set ℂ := ⋃ i, (fun t => flip (a i t)) '' {t : ℝ | a i t ∈ Y ∧ ∃ ε > 0, ∀ r ∈ Ioo (t - ε) t, a i r ∉ Y} with hQ
  have hQc : Q.Countable := countable_iUnion fun i => (lonely_countable _ _).image _
  have key : ∀ e ∈ E, e ∈ Q ∨ NullAt (Z s).finiteTrace E e := by
    rintro e ⟨he, hes, heo⟩
    have he0 := ne_zero he
    have hfo : pt (flip e) ≠ o := fun h => heo (by rw [← h, ← exchange_flip he0, hinv])
    obtain ⟨i, σ, i1, i2, i3, i4⟩ := hg s _ (flip_mem he) ((mem s e he0).1 (hes s)) hfo
    obtain ⟨j, τ, j1, j2, j3, j4⟩ := hg s.opp _ (flip_mem he) ((mem _ e he0).1 (hes _)) hfo
    obtain ⟨m, n, hm⟩ := x2 s i j σ τ ⟨i2, j2, i3.trans j3.symm⟩ (by rw [i3]; exact flip_mem he) (by rw [i3]; exact i1)
      (by rw [i3]; exact j1)
    rcases h3 _ _ _ σ τ X Y hk hm (by rw [ray_pos _ _ _ _ _ m, ray_pos _ _ _ _ _ n]; exact i3.trans j3.symm) (ray_germ i4) (ray_germ j4) with h7 | h7
    · rw [ray_pos] at h7
      refine Or.inl (mem_iUnion.2 ⟨i, σ, ⟨?_, h7⟩, ?_⟩)
      · show a i σ ∈ Y
        rw [show a i σ = flip e from i3]; exact (mem _ e he0).1 (hes _)
      · show flip (a i σ) = e
        rw [show a i σ = flip e from i3, flip_flip]
    · rw [ray_pos, i3] at h7
      have h8 := h6 _ _ _ (ne_zero (flip_mem he)) h7
      change NullAt (flip ⁻¹' X) (flip ⁻¹' (X ∩ Y)) (flip (flip e)) at h8
      rw [flip_flip] at h8
      have h9 : ∀ᶠ w in 𝓝 e, w ≠ 0 := isOpen_ne.mem_nhds he0
      refine Or.inr (h8.congr (h9.mono fun w hw h => (mem s w hw).2 h) (h9.mono fun w hw h =>
        ⟨(mem s w hw).1 (h.2.1 s), (mem _ w hw).1 (h.2.1 _)⟩))
  -- the two parts
  have hon : ∀ e ∈ E, pt e ∈ (Z s).trace := fun e he => he.2.1 s
  set S : Set Region := insert (pt '' {e ∈ E | NullAt (Z s).finiteTrace E e}) ((fun e => pt '' {e}) '' (Q ∩ E)) with hS
  have hSn : ∀ R ∈ S, (Z s).nullOff R := by
    rintro R (rfl | ⟨e, he, rfl⟩)
    · exact nullOff_of h4 h5 (fun e he => hon e he.1) fun e he => he.2.mono fun _ h => h.1
    · exact nullOff_of h4 h5 (by rintro _ rfl; exact hon _ he.2) (by rintro _ rfl; exact nullAt_point (hon _ he.2))
  refine nullOff_mono (nullOff_sUnion (((hQc.mono inter_subset_left).image _).insert _) hSn) ?_
  rintro _ ⟨⟨⟨hzl, hzr⟩, e, he, rfl⟩, h7⟩
  have heE : e ∈ E := ⟨he, fun s' => by cases s' <;> assumption, fun h => h7 (Or.inl (by rw [h, hst s]))⟩
  rcases key e heE with h8 | h8
  · exact ⟨_, Or.inr ⟨e, ⟨h8, heE⟩, rfl⟩, e, rfl, rfl⟩
  · exact ⟨_, Or.inl rfl, e, ⟨heE, h8⟩, rfl⟩

end IGBlueprint.Lib.N61_4Fin
