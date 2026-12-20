import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N14_1Labels

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The canonical time of a convergent sequence of physical points on a
simple path converges to the canonical time of the limiting point. -/
theorem tendsto_firstTime_point {c : Curve} (hc : c.Simple)
    {x : ℕ → Sph} (hx : ∀ n, x n ∈ c.trace) {t : unitInterval}
    (hlim : Tendsto x atTop (𝓝 (c.rep t))) :
    Tendsto (fun n => c.firstTime {x n}) atTop (𝓝 (t : ℝ)) := by
  have hinn : Function.Injective c.rep := by
    intro u v huv
    apply Subtype.ext
    apply hc u.2 v.2
    rwa [N1_2.run_eq_rep,N1_2.run_eq_rep]
  have he := c.rep.continuous.isClosedEmbedding hinn
  let T := fun n : ℕ => (⟨c.firstTime {x n},(N17_2Step.firstTime_spec (hx n)).1⟩ : unitInterval)
  have hT (n : ℕ) : c.rep (T n) = x n := by
    rw [← N1_2.run_eq_rep]
    exact (N17_2Step.firstTime_spec (hx n)).2
  have hTlim : Tendsto T atTop (𝓝 t) := he.tendsto_nhds_iff.2 (hlim.congr fun n => (hT n).symm)
  exact continuous_subtype_val.continuousAt.tendsto.comp hTlim

/-- Omitting the ends at physical gates that converge to the two ends of a
simple path leaves a record converging in the directed curve metric. -/
theorem tendsto_between_points {c : Curve} (hc : c.Simple)
    {a b : ℕ → Sph} (ha : ∀ n, a n ∈ c.trace) (hb : ∀ n, b n ∈ c.trace)
    (h₀ : Tendsto a atTop (𝓝 c.start)) (h₁ : Tendsto b atTop (𝓝 c.finish)) :
    Tendsto (fun n => c.between (a n) (b n)) atTop (𝓝 c) := by
  have hstart : c.start = c.rep (0 : unitInterval) := N1_2.run_eq_rep c 0
  have hfinish : c.finish = c.rep (1 : unitInterval) := N1_2.run_eq_rep c 1
  rw [hstart] at h₀
  rw [hfinish] at h₁
  exact tendsto_part_full c (tendsto_firstTime_point hc ha h₀) (tendsto_firstTime_point hc hb h₁)

/-- Physical levels approaching the two ends have the required endpoint
limits, irrespective of the angle of the gate point. -/
theorem norm_value_atLevel {z : Sph} {h : ℝ} (hz : z ∈ atLevel h) :
    z ≠ pole ∧ ‖value z‖ = Real.exp h := by
  have hp : z ≠ pole := fun he => hz.1 (Or.inl he)
  have h0 : z ≠ pt 0 := fun he => hz.2 (Or.inl he)
  have hn : value z ≠ 0 := by
    intro hz'
    exact h0 (by rw [← N17_2Chart.pt_value hp,hz'])
  have hl : level z = h := le_antisymm
    (le_of_not_gt fun he => hz.1 (Or.inr ⟨h0,he⟩))
    (le_of_not_gt fun he => hz.2 (Or.inr ⟨hp,he⟩))
  exact ⟨hp,by rw [← hl,level,Real.exp_log (norm_pos_iff.2 hn)]⟩

theorem isClosed_atLevel (h : ℝ) : IsClosed (atLevel h) := by
  have he : atLevel h = pt '' Metric.sphere (0 : ℂ) (Real.exp h) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hp,hn⟩ := norm_value_atLevel hz
      exact ⟨value z,by simpa only [Metric.mem_sphere,dist_zero_right] using hn,N17_2Chart.pt_value hp⟩
    · rintro ⟨w,hw,rfl⟩
      have hn : ‖w‖ = Real.exp h := by simpa only [Metric.mem_sphere,dist_zero_right] using hw
      have hp : pt w ≠ pole := OnePoint.coe_ne_infty w
      have h0 : pt w ≠ pt 0 := by
        intro h'
        have hw' : w = 0 := OnePoint.coe_injective h'
        rw [hw',norm_zero] at hn
        exact (ne_of_lt (Real.exp_pos h)) hn
      have hl : level (pt w) = h := by
        change Real.log ‖w‖ = h
        rw [hn,Real.log_exp]
      exact ⟨fun he => he.elim hp (fun he => (lt_irrefl h) (hl ▸ he.2)),
        fun he => he.elim h0 (fun he => (lt_irrefl h) (hl ▸ he.2))⟩
  rw [he]
  exact ((isCompact_sphere (0 : ℂ) (Real.exp h)).image OnePoint.continuous_coe).isClosed

/-- The two open end neighborhoods of a strip level are the open disk
and the outside of the closed disk in the compactified plane. -/
theorem low_eq_disk (h : ℝ) : {z | low h z} = pt '' Metric.ball (0 : ℂ) (Real.exp h) := by
  ext z
  constructor
  · rintro (he | ⟨hp,hl⟩)
    · exact ⟨0,by simp [Metric.mem_ball,Real.exp_pos],he.symm⟩
    · refine ⟨value z,?_,N17_2Chart.pt_value hp⟩
      rw [Metric.mem_ball,dist_zero_right]
      by_cases hv : value z = 0
      · simp [hv,Real.exp_pos]
      · have hn := Real.exp_lt_exp.mpr hl
        rwa [level,Real.exp_log (norm_pos_iff.2 hv)] at hn
  · rintro ⟨w,hw,rfl⟩
    by_cases h0 : w = 0
    · exact Or.inl (congrArg pt h0)
    right
    refine ⟨OnePoint.coe_ne_infty w,?_⟩
    change Real.log ‖w‖ < h
    rw [← Real.log_exp h]
    exact Real.log_lt_log (norm_pos_iff.2 h0) (by simpa only [Metric.mem_ball,dist_zero_right] using hw)

theorem high_compl_eq_closedDisk (h : ℝ) : {z | high h z}ᶜ =
    pt '' Metric.closedBall (0 : ℂ) (Real.exp h) := by
  ext z
  constructor
  · intro hz
    have hp : z ≠ pole := fun he => hz (Or.inl he)
    refine ⟨value z,?_,N17_2Chart.pt_value hp⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    by_cases hw : value z = 0
    · simp [hw,(Real.exp_pos h).le]
    · have h0 : z ≠ pt 0 := by
        intro he
        exact hw (by rw [he]; rfl)
      have hh : level z ≤ h := le_of_not_gt fun h' => hz (Or.inr ⟨h0,h'⟩)
      have hExp := Real.exp_le_exp.mpr hh
      rwa [level,Real.exp_log (norm_pos_iff.2 hw)] at hExp
  · rintro ⟨w,hw,rfl⟩
    intro hh
    rcases hh with hp | ⟨h0,hh⟩
    · exact OnePoint.coe_ne_infty w hp
    have hw0 : w ≠ 0 := fun e => h0 (congrArg pt e)
    change h < Real.log ‖w‖ at hh
    have hn := Real.exp_lt_exp.mpr hh
    rw [Real.exp_log (norm_pos_iff.2 hw0)] at hn
    exact (not_lt_of_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw)) hn

theorem isOpen_low (h : ℝ) : IsOpen {z | low h z} := by
  rw [low_eq_disk]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem isOpen_high (h : ℝ) : IsOpen {z | high h z} := by
  rw [← isClosed_compl_iff,high_compl_eq_closedDisk]
  exact ((isCompact_closedBall (0 : ℂ) (Real.exp h)).image OnePoint.continuous_coe).isClosed

/-- Every chord with both ends visits every finite physical level. -/
theorem trace_meets_level {c : Curve} (h0 : c.start = pt 0) (h1 : c.finish = pole)
    (h : ℝ) : (c.trace ∩ atLevel h).Nonempty := by
  have hconn : IsPreconnected c.trace :=
    isPreconnected_Icc.image c.run (N17_2Window.continuous_run c).continuousOn
  have hdisj : Disjoint {z | low h z} {z | high h z} := by
    rw [disjoint_left]
    rintro z (rfl | ⟨hp,hl⟩) (he | ⟨h0',hh⟩)
    · exact OnePoint.coe_ne_infty (0 : ℂ) he
    · exact h0' rfl
    · exact hp he
    · exact (not_lt_of_ge hl.le) hh
  by_contra hn
  have hsub : c.trace ⊆ {z | low h z} ∪ {z | high h z} := by
    intro z hz
    by_contra h'
    exact hn ⟨z,hz,fun hh => h' (Or.inr hh),fun hl => h' (Or.inl hl)⟩
  rcases hconn.subset_or_subset (isOpen_low h) (isOpen_high h) hdisj hsub with h | h
  · have hp := h (show c.finish ∈ c.trace from ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩)
    rw [h1] at hp
    exact hp.elim (fun he => (OnePoint.coe_ne_infty (0 : ℂ)) he.symm) (fun he => he.1 rfl)
  · have hz := h (show c.start ∈ c.trace from ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩)
    rw [h0] at hz
    exact hz.elim (OnePoint.coe_ne_infty _) (fun he => he.1 rfl)

theorem rev_rev_curve (c : Curve) : c.rev.rev = c := by
  rw [N17_2Rev.rev_eq c,N17_2Rev.rev_ofRaw]
  have he : N17_2Rev.revRaw (N17_2Rev.revRaw c.rep) = c.rep := by
    ext t
    simp only [N17_2Rev.revRaw_apply,unitInterval.symm_symm]
  rw [he,N17_2Chart.ofRaw_rep]

theorem trace_rev_eq (c : Curve) : c.rev.trace = c.trace := by
  have h₁ : c.rev.trace ⊆ c.trace :=
    N17_2Raw.trace_rev_subset (N37_3.isCompact_trace c).isClosed Subset.rfl
  have h₂ : c.rev.rev.trace ⊆ c.rev.trace :=
    N17_2Raw.trace_rev_subset (N37_3.isCompact_trace c.rev).isClosed Subset.rfl
  rw [rev_rev_curve] at h₂
  exact le_antisymm h₁ h₂

/-- The exact last-outward cut has its endpoint on the chosen physical level
and on the original trace. -/
theorem cutToRead_finish_mem_level {c : Curve} (h0 : c.start = pt 0) (h1 : c.finish = pole)
    (e : End) (h : ℝ) :
    (cutToRead e (atLevel h) c).finish ∈ c.trace ∩ atLevel h := by
  let a := (e.outward c).rev
  have ha : a.trace = c.trace := by
    dsimp [a]
    cases e
    · exact trace_rev_eq c
    · exact (trace_rev_eq c.rev).trans (trace_rev_eq c)
  obtain ⟨z,hz,hlev⟩ := trace_meets_level h0 h1 h
  have hza : z ∈ a.trace := ha.symm ▸ hz
  obtain ⟨t,ht,htz⟩ := hza
  have hhit : ∃ u : unitInterval, a.rep u ∈ atLevel h := by
    refine ⟨⟨t,ht⟩,?_⟩
    rw [← N1_2.run_eq_rep,htz]
    exact hlev
  obtain ⟨u,hu,huZ⟩ := N2_9.exists_first (isClosed_atLevel h) a hhit
  have hf : (cutToRead e (atLevel h) c).finish = a.rep u := by
    change ((a.part (a.firstTime (atLevel h)) 1).rev).finish = _
    unfold Curve.rev
    rw [N1_1J.part_finish]
    change (a.part (a.firstTime (atLevel h)) 1).start = _
    rw [N1_1J.part_start,← hu,N1_2.run_eq_rep]
  rw [hf]
  exact ⟨ha ▸ N17_2Chart.rep_mem_trace a u,huZ⟩

theorem tendsto_lower_level {z : ℕ → Sph} {h : ℕ → ℝ}
    (hz : ∀ n, z n ∈ atLevel (h n)) (hh : Tendsto h atTop atBot) :
    Tendsto z atTop (𝓝 (pt 0)) := by
  have hn : Tendsto (fun n => ‖value (z n)‖) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hh).congr fun n => (norm_value_atLevel (hz n)).2.symm
  have hv : Tendsto (fun n => value (z n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hn
  exact (OnePoint.continuous_coe.continuousAt.tendsto.comp hv).congr
    fun n => N17_2Chart.pt_value (norm_value_atLevel (hz n)).1

theorem tendsto_upper_level {z : ℕ → Sph} {h : ℕ → ℝ}
    (hz : ∀ n, z n ∈ atLevel (h n)) (hh : Tendsto h atTop atTop) :
    Tendsto z atTop (𝓝 pole) := by
  have hn : Tendsto (fun n => ‖value (z n)‖) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hh).congr fun n => (norm_value_atLevel (hz n)).2.symm
  have hv : Tendsto (fun n => value (z n)) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 hn
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  exact (h.comp hv).congr fun n => N17_2Chart.pt_value (norm_value_atLevel (hz n)).1

/-- The exact records converge when their lower and upper gate endpoints lie
on physical levels tending to the respective ends. -/
theorem tendsto_centralRecordRead_of_levels {c : Curve} (hc : c.Simple)
    (h0 : c.start = pt 0) (h1 : c.finish = pole)
    (g : ℕ → PairOfCuts) (a b : ℕ → ℝ) (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hbot : ∀ n, (cutToRead .bottom (g n .bottom) c).finish ∈ c.trace ∩ atLevel (a n))
    (htop : ∀ n, (cutToRead .top (g n .top) c).finish ∈ c.trace ∩ atLevel (b n)) :
    Tendsto (fun n => centralRecordRead (g n) c) atTop (𝓝 c) := by
  apply tendsto_between_points hc (fun n => (hbot n).1) (fun n => (htop n).1)
  · rw [h0]
    exact tendsto_lower_level (fun n => (hbot n).2) ha
  · rw [h1]
    exact tendsto_upper_level (fun n => (htop n).2) hb

/-- At strip levels moving to minus and plus infinity, the actual central
record of every simple chord converges to that chord. -/
theorem tendsto_centralRecord_levels {c : Curve} (hc : c.Simple)
    (h0 : c.start = pt 0) (h1 : c.finish = pole) :
    Tendsto (fun n : ℕ => centralRecordRead (fun e => atLevel (e.sign*n)) c) atTop (𝓝 c) := by
  have ha : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_centralRecordRead_of_levels hc h0 h1 (fun n e => atLevel (e.sign*n)) (fun n => -(n : ℝ)) (fun n => (n : ℝ)) ha hb
  · intro n
    simpa [End.sign] using cutToRead_finish_mem_level h0 h1 .bottom (-(n : ℝ))
  · intro n
    simpa [End.sign] using cutToRead_finish_mem_level h0 h1 .top (n : ℝ)

end IGBlueprint.Lib.N14_1
