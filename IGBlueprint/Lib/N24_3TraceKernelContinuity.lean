import IGBlueprint.Lib.N24_3MovingTransition
import IGBlueprint.Lib.N21_3Adm

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- Compactness of an actual finite trace uses only its geometric
continuation up to that cut and its entrance limit. -/
theorem compact_trace_of_continuous_prefix {e : PlaneRay} {T t : ℝ}
    (h₀ : Tendsto e.η atBot (𝓝 0)) (hη : ContinuousOn e.η (Iic T))
    (ht : t≤T) : IsCompact (e.trace t) := by
  have hc : ContinuousOn e.η (Iic t) := hη.mono (Iic_subset_Iic.2 ht)
  obtain ⟨a,ha⟩ := eventually_atBot.1
    (h₀.eventually (closedBall_mem_nhds (0:ℂ) one_pos))
  have hsub : e.trace t⊆closedBall 0 1∪e.η '' Icc (min a t) t := by
    rintro z (rfl|⟨u,hu,rfl⟩)
    · exact Or.inl (mem_closedBall_self zero_le_one)
    by_cases h : u≤ a
    · exact Or.inl (ha _ h)
    · exact Or.inr ⟨u,⟨(min_le_left _ _).trans (lt_of_not_ge h).le,hu⟩,rfl⟩
  have hb := (isBounded_closedBall.union
    (isCompact_Icc.image_of_continuousOn (hc.mono fun u hu=>hu.2)).isBounded).subset hsub
  have hclosed := isClosed_trace e t h₀ hc
  simpa [hclosed.closure_eq] using hb.isCompact_closure

/-- The actual compact prefix hull varies continuously in the
two-sided Hausdorff topology as its capacity cut varies. -/
theorem trace_HConv_of_continuous_cut {e : PlaneRay} {T t₀ : ℝ} (hη : ContinuousOn e.η (Iic T))
    (ht₀ : t₀≤T) {t : ℕ→ℝ} (ht : ∀ n,t n≤T) (hlim : Tendsto t atTop (𝓝 t₀)) :
    HConv (fun n=>e.trace (t n)) (e.trace t₀) := by
  intro ε hε
  have hc := hη t₀ ht₀
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.1 hc (ε/2) (half_pos hε)
  filter_upwards [hlim.eventually (ball_mem_nhds t₀ hδ)] with n hn
  have hnear : dist (e.η (t n)) (e.η t₀)<ε/2 := hd (ht n) hn
  refine ⟨?_,?_⟩
  · rintro z (rfl|⟨u,hu,rfl⟩)
    · exact ⟨0,mem_insert _ _,by simpa using hε⟩
    by_cases h : u≤ t₀
    · exact ⟨e.η u,mem_insert_of_mem _ (mem_image_of_mem _ h),by simpa using hε⟩
    have hu' : dist u t₀<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 (lt_of_not_ge h).le)]
      have hh := mem_ball.1 hn
      rw [Real.dist_eq,abs_lt] at hh
      have hut : u≤ t n := hu
      linarith
    exact ⟨e.η t₀,mem_insert_of_mem _ (mem_image_of_mem _ Set.self_mem_Iic),
      (hd (hu.trans (ht n)) hu').trans (half_lt_self hε)⟩
  · rintro z (rfl|⟨u,hu,rfl⟩)
    · exact ⟨0,mem_insert _ _,by simpa using hε⟩
    by_cases h : u≤ t n
    · exact ⟨e.η u,mem_insert_of_mem _ (mem_image_of_mem _ h),by simpa using hε⟩
    have hu' : dist u t₀<δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hu)]
      have hh := mem_ball.1 hn
      rw [Real.dist_eq,abs_lt] at hh
      linarith
    exact ⟨e.η (t n),mem_insert_of_mem _ (mem_image_of_mem _ Set.self_mem_Iic),
      (dist_triangle _ (e.η t₀) _).trans_lt (by
        rw [dist_comm (e.η t₀) (e.η u)]
        linarith [hd (hu.trans ht₀) hu'])⟩

end IGBlueprint.Lib.N24_3
