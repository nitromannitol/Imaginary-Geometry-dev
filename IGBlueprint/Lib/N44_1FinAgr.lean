import IGBlueprint.Lib.N44_1FinGro
import IGBlueprint.Lib.N33_1FinDetClock
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N33_1FinDetChart

/-!
# Node 44.1: the area clock and the order of the visits

`agreeStep`: **the step `AgreeStep`**. The image `d` of the curve `c` in the chart, on its area clock, visits the images of the seeds
in the order of `c`. For a second clock `v` with visits at the times `t i` in the same order, the image of `[0, t i]` contains all
seeds before `i`, so it contains the past of `d` at `i` and `t i` is at least the old time; the image of `[t i, A]` gives the other
inequality. So the two clocks agree on a dense set of times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N33_1Fin (Grows)
open IGBlueprint.Lib.N33_1FinDet

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The image of the curve in the chart, with its time change and its area clock. -/
structure Setup (U : Window) (f : SphereMap) (z : SeedList) (c : Curve) (φ : ℝ → ℝ) : Prop where
  bdd : Bornology.IsBounded (points U)
  pos : 0 < areaLength U
  cont : ContinuousOn f (closure half)
  inj : InjOn f (closure half)
  seeds : ∀ i, z i ∈ H
  ne : Function.Injective z
  cross : Crosses c
  visits : c.denseVisits z
  clocked : N17_3Fin.Clocked (c.map f) (f ∘ c.run) φ
  fair : Fair (winM U) (c.map f)

namespace Setup

variable {U : Window} {f : SphereMap} {z : SeedList} {c : Curve} {φ : ℝ → ℝ} (S : Setup U f z c φ)
include S

theorem mem (t : ℝ) (ht : t ∈ I) : c.run t ∈ closure half := by rw [← S.cross.2.2]; exact ⟨t, ht, rfl⟩

theorem seed_mem (i : ℕ) : pt (z i) ∈ closure half := subset_closure ⟨z i, S.seeds i, rfl⟩

theorem start : (c.map f).start = f (pt 0) := by
  rw [N6_4Fin.start_map_on S.cross.2.2.subset S.cont, S.cross.1]

theorem finish : (c.map f).finish = f pole := by
  rw [N6_4Fin.finish_map_on S.cross.2.2.subset S.cont, S.cross.2.1]

theorem seed_ne_start (i : ℕ) : f (pt (z i)) ≠ f (pt 0) := fun e => by
  have h1 := S.inj (S.seed_mem i) (by have := S.mem 0 ⟨le_rfl, zero_le_one⟩; rwa [show c.run 0 = pt 0 from S.cross.1] at this) e
  have h2 : z i = 0 := OnePoint.coe_injective h1
  have h3 := S.seeds i
  rw [h2] at h3
  exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from h3))

theorem seed_ne_finish (i : ℕ) : f (pt (z i)) ≠ f pole := fun e => by
  have h1 := S.inj (S.seed_mem i) (by have := S.mem 1 ⟨zero_le_one, le_rfl⟩; rwa [show c.run 1 = pole from S.cross.2.1] at this) e
  exact OnePoint.coe_ne_infty _ h1

/-- The visit of the seed `i` on the clock of the image. -/
theorem run_vis (i : ℕ) : (c.map f).run (φ (vis c z i)) = f (pt (z i)) := by
  rw [S.clocked.run _ (vis_spec S.visits i).1]
  exact congrArg f (vis_spec S.visits i).2.1

theorem vis_lt {i j : ℕ} (h : vis c z i < vis c z j) : φ (vis c z i) < φ (vis c z j) := by
  refine S.clocked.lt_of (vis_spec S.visits i).1 (vis_spec S.visits j).1 h fun e => ?_
  have e' := S.inj (S.mem _ (vis_spec S.visits i).1) (S.mem _ (vis_spec S.visits j).1) e
  rw [(vis_spec S.visits i).2.1] at e'
  exact h.ne ((vis_spec S.visits j).2.2 _ (vis_spec S.visits i).1 ((vis_spec S.visits i).2.1.trans (e'.trans (vis_spec S.visits j).2.1)))

/-- The area of the past at the visit of the seed `i`. -/
theorem lt_iff [IsFiniteMeasure (winM U)] (i j : ℕ) :
    vis c z i < vis c z j ↔ big (winM U) (c.map f) (φ (vis c z i)) < big (winM U) (c.map f) (φ (vis c z j)) := by
  refine ⟨fun h => S.fair.strictMono (S.vis_lt h), fun h => ?_⟩
  rcases lt_trichotomy (vis c z i) (vis c z j) with h1 | h1 | h1
  · exact h1
  · rw [h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd h (S.fair.strictMono (S.vis_lt h1)).asymm

theorem clk_vis [IsFiniteMeasure (winM U)] (i : ℕ) :
    S.fair.clk (big (winM U) (c.map f) (φ (vis c z i))) = f (pt (z i)) := by
  rw [S.fair.clk_big, S.run_vis]

theorem big_one [IsFiniteMeasure (winM U)] : big (winM U) (c.map f) 1 = areaLength U := by
  rw [big_high S.fair le_rfl, winM_real]; ring

theorem time_mem [IsFiniteMeasure (winM U)] (i : ℕ) :
    big (winM U) (c.map f) (φ (vis c z i)) ∈ Ioo 0 (areaLength U) := by
  have h1 := S.clocked.maps (vis_spec S.visits i).1
  constructor
  · refine lt_of_le_of_ne ?_ fun e => S.seed_ne_start i ?_
    · exact (big_low le_rfl).symm.trans_le (S.fair.strictMono.monotone h1.1)
    · rw [← S.clk_vis i, ← e, S.fair.clk_low le_rfl, S.start]
  · refine lt_of_le_of_ne ?_ fun e => S.seed_ne_finish i ?_
    · rw [← S.big_one]; exact S.fair.strictMono.monotone h1.2
    · rw [← S.clk_vis i, e, S.fair.clk_high (winM_real U).le, S.finish]

/-- A closed set which contains the seeds of an interval of time contains the curve during this interval. -/
theorem sub_of_seeds {F : Set Sph} (hF : IsClosed F) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (h : ∀ j, vis c z j ∈ Ioo p q → f (pt (z j)) ∈ F) : (c.map f).run '' Icc (φ p) (φ q) ⊆ F := by
  refine (S.clocked.image hp hq hpq.le).trans ?_
  have hc : ContinuousOn (f ∘ c.run) (Icc p q) :=
    S.cont.comp (N17_2Window.continuous_run c).continuousOn fun t ht => S.mem t ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩
  have h1 : IsClosed (Icc p q ∩ (f ∘ c.run) ⁻¹' F) := hc.preimage_isClosed_of_isClosed isClosed_Icc hF
  have h2 : Icc p q ⊆ Icc p q ∩ (f ∘ c.run) ⁻¹' F := by
    rw [← closure_Ioo hpq.ne]
    refine closure_minimal ((vis_dense S.visits hp.1 hq.2).trans (closure_minimal ?_ (closure_Ioo hpq.ne ▸ h1)))
      (closure_Ioo hpq.ne ▸ h1)
    rintro _ ⟨ht, j, rfl⟩
    refine ⟨subset_closure ht, ?_⟩
    show f (c.run (vis c z j)) ∈ F
    rw [(vis_spec S.visits j).2.1]
    exact h j ht
  rintro _ ⟨t, ht, rfl⟩
  exact (h2 ht).2

/-- The times of the visits are dense. -/
theorem time_dense [IsFiniteMeasure (winM U)] :
    Icc 0 (areaLength U) ⊆ closure (range fun i => big (winM U) (c.map f) (φ (vis c z i))) := by
  rw [← closure_Ioo S.pos.ne]
  refine closure_minimal (fun b hb => Metric.mem_closure_iff.2 fun ε hε => ?_) isClosed_closure
  have hs : b ∈ Icc 0 ((winM U).real univ) := by rw [winM_real]; exact ⟨hb.1.le, hb.2.le⟩
  obtain ⟨e, he1, he2⟩ := exists_between (lt_min hb.2 (lt_add_of_pos_right b hε))
  have he : e ∈ Icc 0 ((winM U).real univ) := by
    rw [winM_real]; exact ⟨hb.1.le.trans he1.le, (he2.trans_le (min_le_left _ _)).le⟩
  have h1 := S.fair.iso.symm.strictMono he1
  obtain ⟨p, hp, hp'⟩ := S.clocked.surj (S.fair.iso_mem hs)
  obtain ⟨q, hq, hq'⟩ := S.clocked.surj (S.fair.iso_mem he)
  have hpq : p < q := not_le.1 fun h => by
    have := S.clocked.mono hq hp h
    rw [hp', hq'] at this
    exact absurd h1 (not_lt.2 this)
  obtain ⟨i, hi⟩ := vis_between S.visits hp.1 hpq hq.2
  have hi' := (vis_spec S.visits i).1
  have h2 := S.fair.iso.monotone (S.clocked.mono hp hi' hi.1.le)
  have h3 := S.fair.iso.monotone (S.clocked.mono hi' hq hi.2.le)
  rw [hp', OrderIso.apply_symm_apply] at h2
  rw [hq', OrderIso.apply_symm_apply] at h3
  refine ⟨_, ⟨i, rfl⟩, ?_⟩
  change b ≤ big (winM U) (c.map f) (φ (vis c z i)) at h2
  change big (winM U) (c.map f) (φ (vis c z i)) ≤ e at h3
  rw [dist_comm, Real.dist_eq, abs_lt]
  constructor <;> linarith [he2.trans_le (min_le_right _ _)]

/-- **The clock agrees with the order.** -/
theorem agrees [IsFiniteMeasure (winM U)] (hne : (points U).Nonempty) (htr : (c.map f).trace = closure (onSphere U)) :
    agreesWithOrder U f z (c.visitOrder z) S.fair.clk :=
  ⟨c.map f, S.start, S.finish, htr, clk_areaClock S.bdd hne S.fair, fun i => big (winM U) (c.map f) (φ (vis c z i)),
    fun i => ⟨S.time_mem i, S.clk_vis i⟩, fun i j => S.lt_iff i j⟩

/-- **The clock is the only one.** -/
theorem unique [IsFiniteMeasure (winM U)] {v : ℝ → Sph} (hv : agreesWithOrder U f z (c.visitOrder z) v) : v = S.fair.clk := by
  obtain ⟨d, d1, d2, -, ⟨v1, v2, v3, -, v5⟩, t, ht, ho⟩ := hv
  set A := areaLength U with hA
  let u : ℕ → ℝ := fun i => big (winM U) (c.map f) (φ (vis c z i))
  have ho' : ∀ i j, vis c z i < vis c z j ↔ t i < t j := ho
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have harea : ∀ p q, 0 ≤ p → p ≤ q → q ≤ A → (winM U).real (v '' Icc p q) = q - p := fun p q hp hpq hq =>
    (area_iff S.bdd (sub_nonneg.2 hpq)).1 (v5 p q hp hpq hq)
  have hcl : ∀ p q, IsClosed (v '' Icc p q) := fun p q => (isCompact_Icc.image v1).isClosed
  have hφ0 : φ 0 = 0 := by
    obtain ⟨r, hr, he⟩ := S.clocked.surj h0
    exact le_antisymm ((S.clocked.mono h0 hr hr.1).trans he.le) (S.clocked.maps h0).1
  have hφ1 : φ 1 = 1 := by
    obtain ⟨r, hr, he⟩ := S.clocked.surj h1
    exact le_antisymm (S.clocked.maps h1).2 (he.symm.le.trans (S.clocked.mono hr h1 hr.2))
  -- the visits are at the same times
  have key : ∀ i, t i = u i := fun i => by
    have hi := (vis_spec S.visits i).1
    have hφi := S.clocked.maps hi
    have hti := (ht i).1
    have hu : u i = ar (winM U) (c.map f) (φ (vis c z i)) := big_mem hφi
    have hone : ar (winM U) (c.map f) 1 = A := by rw [ar_one S.fair, winM_real]
    have hpos : 0 < vis c z i := lt_of_le_of_ne hi.1 fun e => by
      have h2 := S.run_vis i
      rw [← e, hφ0] at h2
      exact S.seed_ne_start i (h2.symm.trans S.start)
    have hlt : vis c z i < 1 := lt_of_le_of_ne hi.2 fun e => by
      have h2 := S.run_vis i
      rw [e, hφ1] at h2
      exact S.seed_ne_finish i (h2.symm.trans S.finish)
    have s1 : (c.map f).run '' Icc 0 (φ (vis c z i)) ⊆ v '' Icc 0 (t i) := by
      have := S.sub_of_seeds (hcl 0 (t i)) h0 hi hpos fun j hj =>
        ⟨t j, ⟨(ht j).1.1.le, ((ho' j i).1 hj.2).le⟩, (ht j).2⟩
      rwa [hφ0] at this
    have s2 : (c.map f).run '' Icc (φ (vis c z i)) 1 ⊆ v '' Icc (t i) A := by
      have := S.sub_of_seeds (hcl (t i) A) hi h1 hlt fun j hj =>
        ⟨t j, ⟨((ho' i j).1 hj.1).le, (ht j).1.2.le⟩, (ht j).2⟩
      rwa [hφ1] at this
    have a1 := measureReal_mono (μ := winM U) s1
    have a2 := measureReal_mono (μ := winM U) s2
    rw [harea 0 (t i) le_rfl hti.1.le hti.2.le] at a1
    rw [harea (t i) A hti.1.le hti.2.le le_rfl, S.fair.add hφi.1 hφi.2 le_rfl, hone, ← hu] at a2
    change ar (winM U) (c.map f) (φ (vis c z i)) ≤ _ at a1
    rw [← hu] at a1
    linarith
  have hE : IsClosed {s | v s = S.fair.clk s} := isClosed_eq v1 S.fair.clk_cont
  have hr : range u ⊆ {s | v s = S.fair.clk s} := by
    rintro _ ⟨i, rfl⟩
    show v (u i) = S.fair.clk (u i)
    rw [S.clk_vis i, ← key i, (ht i).2]
  funext s
  rcases le_total s 0 with hs | hs
  · rw [v2 s hs, S.fair.clk_low hs, d1, S.start]
  rcases le_total A s with hs' | hs'
  · rw [v3 s hs', S.fair.clk_high ((winM_real U).trans_le hs'), d2, S.finish]
  exact closure_minimal hr hE (S.time_dense ⟨hs, hs'⟩)

end Setup

/-- **The area clock visits the seeds in the same order, and it is the only one.** -/
theorem agreeStep : AgreeStep := by
  intro U x y f hU hf z hz c hc hv hg
  have := finite_winM hU
  have hne : (points U).Nonempty := by
    obtain ⟨_, w, hw, -⟩ := hf.1.1.1.2.1.2.nonempty
    exact ⟨w, hw⟩
  have htr : (c.map f).trace = closure (onSphere U) := by
    rw [N19_2.trace_map_eq hc.2.2.subset hf.1.1.2, hc.2.2]
    refine Subset.antisymm (N19_2.image_closure_subset hf)
      (closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hf.1.1.2).isClosed)
    rw [← hf.1.1.1.2.2.1.image_eq]
    exact image_mono subset_closure
  have hfair : Fair (winM U) (c.map f) := fair_of (htr ▸ subset_closure) hg
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun (q := f ∘ c.run)
    (hf.1.1.2.comp (N1_2.continuousOn_run c) fun t ht => hc.2.2 ▸ ⟨t, ht, rfl⟩)
  have S : Setup U f z c φ := ⟨hU, areaLength_pos hU hne, hf.1.1.2, hf.2, fun i => hz.1.1 ⟨i, rfl⟩, hz.2, hc, hv, hφ, hfair⟩
  rw [areaPath_eq hU hne hfair]
  exact ⟨S.agrees hne htr, fun v hv => S.unique hv⟩

end IGBlueprint.Lib.N44_1Fin
