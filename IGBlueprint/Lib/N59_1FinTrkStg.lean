import IGBlueprint.Lib.N59_1FinTrkSpl

/-!
# Node 59.1, Step 1: the stages of the walk

`Wlk`: the walk `A` of a candidate after the stem `S`. `Wlk.pos`: the position at the end of a stage. `Wlk.cut`: the walk is cut at the start of
a stage. `Wlk.flow`, `Wlk.along`: a stage is a flow stage or a line stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads later)
open QuantumZipper (Hbar)

/-- The turn of the walk on the side `s`. -/
abbrev ev (s : Side) : BoundaryTurn := foreverTurn s.θ s

/-- The walk `A` after the stem `S`: the run `runOf` with `N` stages. -/
structure Wlk (k : ℝ) (C : Set Sample) (b : Steps) (s : Side) (r : ℝ) (c : Outward) (g ω : HField) (S A : Curve) (N : ℕ) : Prop where
  hk : flowing k
  fit : Fit k (b.moved r) [ev s] c.state.chart c.state.past c.state.w c.state.last
  path : Path k (c.stepMean k) [ev s] c.state.h
  view : ∃ f θ, View k (translate (r : ℂ)) c ω f θ
  test : ∀ n, (runOf k [ev s] c n).state.done = false → (runOf k [ev s] c n).state.runs k s.θ →
    Tested k C ((runOf k [ev s] c n).state.turn k s.θ) ((runOf k [ev s] c n).state.strand k s.θ)
      (shift (runOf k [ev s] c n).state.h (s.θ * chi k))
  shft : g = shift ω (s.θ * chi k)
  stem : S = c.state.past.map (translate (r : ℂ))
  simple : A.Simple
  finish : A.finish = pole
  last : (runOf k [ev s] c N).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A
  live : ∀ n < N, (runOf k [ev s] c n).state.done = false

variable {k : ℝ} {C : Set Sample} {b : Steps} {s : Side} {r : ℝ} {c : Outward} {g ω : HField} {S A : Curve} {N n : ℕ} {T' : ℝ}

theorem mem_translate {K : Set Sph} {z : ℂ} : pt z ∈ translate (r : ℂ) '' K ↔ pt (z - r) ∈ K := by
  constructor
  · rintro ⟨p, hp, h⟩
    rwa [← pt_sub_eq h.symm]
  · intro h
    refine ⟨_, h, ?_⟩
    show pt (z - r + r) = _
    rw [sub_add_cancel]

namespace Wlk

variable (h : Wlk k C b s r c g ω S A N)
include h

theorem geo_cont : ContinuousOn (translate (r : ℂ) ∘ c.state.chart) (closure half) :=
  (N5_2.continuous_translate _).comp_continuousOn h.fit.geo.cont

omit h in
theorem step (n : ℕ) (hd : (runOf k [ev s] c n).state.done = false) : ¬ (runOf k [ev s] c n).ended [ev s] ∧
    [ev s][(runOf k [ev s] c n).index]? = some (ev s) := by
  have h1 : (runOf k [ev s] c n).index = 0 := by
    refine (N61_4Fin.index_forever n).resolve_right fun e => ?_
    rw [show (Outward.atStage k (c.stepMean k) [foreverTurn s.θ s] c.state.h n).state.done = false from hd] at e
    exact Bool.noConfusion e
  refine ⟨?_, by rw [h1]; rfl⟩
  rintro (e | e)
  · rw [hd] at e; exact Bool.noConfusion e
  · rw [h1] at e; exact absurd e (by simp)

theorem views (n : ℕ) : ∃ f θ, View k (translate (r : ℂ) ∘ c.state.chart) (runOf k [ev s] c n) ω f θ := by
  induction n with
  | zero =>
    obtain ⟨f, θ, h1⟩ := h.view
    exact ⟨f, θ, view_start h1⟩
  | succ n ih =>
    obtain ⟨f, θ, h1⟩ := ih
    rw [show runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).step k [ev s] from atStage_succ n]
    exact view_step (h.path.launch n) h1

theorem past_sub (n : ℕ) : (runOf k [ev s] c n).state.past.trace ⊆ closure half := (h.path.st n).tame.sub

/-- The run is injective in the chart of the stem. -/
theorem past_inj (n : ℕ) : InjOn (translate (r : ℂ) ∘ c.state.chart) (runOf k [ev s] c n).state.past.trace := by
  refine (N5_2L.translate_injective _).comp_injOn (h.fit.geo.inj_seen.mono (Geo.seen_of (h.past_sub n) fun σ x hx hm => ?_))
  exact (N47_3Fin.run_offV h.hk (self_turn (ev s)) h.fit h.path n).1 x (N7_2Fin.ray_ne hx) hm

/-- **The position at the end of a stage.** -/
theorem pos (hd : (runOf k [ev s] c n).state.done = false) {T : ℝ}
    (hT : (runOf k [ev s] c n).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T) : ∃ f θ q,
      q.trace = c.state.past.trace ∪ c.state.chart '' (runOf k [ev s] c n).state.past.trace ∧
      Pos k b (ev s) r S A T (c.state.chart ∘ (runOf k [ev s] c n).state.chart) q (runOf k [ev s] c n).state.w
        (runOf k [ev s] c n).state.last f θ ∧
      coordField hWin f θ (chi k) g = shift (runOf k [ev s] c n).state.h (s.θ * chi k) := by
  obtain ⟨f, θ, hv⟩ := h.views n
  obtain ⟨q, hq, hF⟩ := (N47_3Fin.run_offV h.hk (self_turn (ev s)) h.fit h.path n).2 hd
  obtain ⟨-, m2, m3⟩ := N7_3Fin.map_facts (h.past_sub n) h.geo_cont
  refine ⟨f, θ, q, hq, ⟨hF, hv.eq, hv.plate, hv.tame, fun z => ?_, ?_⟩, ?_⟩
  · have e1 : S.trace = translate (r : ℂ) '' c.state.past.trace := by
      rw [h.stem]; exact (N7_3Fin.map_facts h.fit.geo.sub (N5_2.continuous_translate _).continuousOn).2.2
    rw [← hT, m3, e1, image_comp, ← image_union, mem_translate, hq]
  · have h2 : A.run T = (A.part 0 T).finish := (N47_3Fin.run_part_one ..).symm
    rw [h2, ← hT, m2]
    show translate (r : ℂ) (c.state.chart _) = translate (r : ℂ) (c.state.chart ((runOf k [ev s] c n).state.chart (pt 0)))
    have h3 : (runOf k [ev s] c n).state.chart (pt 0) = (runOf k [ev s] c n).state.past.finish := ((h.path.st n).live hd).1.geo.tip
    rw [h3]
  · rw [hv.fld, h.shft]
    exact Conf.pull_shift ⟨hv.plate.hol, hv.plate.inj, hv.plate.up⟩ (continuousOn_const.mul hv.plate.lift.1) _ _

/-- **The walk is cut at the start of a stage** which goes along the curve `P`. -/
theorem cut (hd : (runOf k [ev s] c n).state.done = false) (h0 : 0 ≤ T') (h1 : T' ≤ 1)
    (hT : (runOf k [ev s] c (n + 1)).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T') {P : Curve}
    (hP : (runOf k [ev s] c (n + 1)).state.past = (runOf k [ev s] c n).state.past.join (P.map (runOf k [ev s] c n).state.chart))
    (hPs : P.trace ⊆ closure half) (hP0 : P.start = pt 0) (hPi : P.Simple)
    (hexp : ∀ q : Curve, Fit k (b.moved r) [ev s] (c.state.chart ∘ (runOf k [ev s] c n).state.chart) q (runOf k [ev s] c n).state.w
      (runOf k [ev s] c n).state.last → ∀ σ : Side, ∀ x ∈ σ.ray, realPt x ∈ P.trace →
        (c.state.chart ∘ (runOf k [ev s] c n).state.chart) (realPt x) ∉ q.trace) :
    ∃ T ∈ Ico 0 T', (runOf k [ev s] c n).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T ∧
      P.map (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) = A.part T T' ∧
      InjOn (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) P.trace := by
  set a := runOf k [ev s] c n with ha
  obtain ⟨q, hq, hF⟩ := (N47_3Fin.run_offV h.hk (self_turn (ev s)) h.fit h.path n).2 hd
  have hfa := ((h.path.st n).live hd).1.geo
  change Geo a.state.chart a.state.past at hfa
  have hinj : InjOn (translate (r : ℂ) ∘ (c.state.chart ∘ a.state.chart)) P.trace :=
    (N5_2L.translate_injective _).comp_injOn (hF.geo.inj_seen.mono (Geo.seen_of hPs (hexp q hF)))
  have hGc : ContinuousOn (translate (r : ℂ) ∘ (c.state.chart ∘ a.state.chart)) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hF.geo.cont
  obtain ⟨p1, p2, p3⟩ := N7_3Fin.map_facts (h.past_sub n) h.geo_cont
  obtain ⟨d1, d2, d3⟩ := N7_3Fin.map_facts hPs hGc
  obtain ⟨T, hT0, hT1, hT2⟩ := split h.simple h0 h1 (B := a.state.past.map (translate (r : ℂ) ∘ c.state.chart))
    (D := P.map (translate (r : ℂ) ∘ (c.state.chart ∘ a.state.chart))) (by
      rw [← hT, hP, (N7_4Fin.join_img (h.past_sub n) hPs hfa.cont hfa.maps h.geo_cont (by rw [hP0, hfa.tip])).2]; rfl)
    (by rw [p2, d1, hP0]
        show _ = translate (r : ℂ) (c.state.chart (a.state.chart (pt 0)))
        rw [hfa.tip]; rfl)
    (fun hn => by
      unfold Curve.Nontrivial at hn
      rw [p3] at hn
      exact N61_4Fin.map_simple (h.past_sub n) h.geo_cont (h.past_inj n) ((h.path.st n).tame.simple (Set.nontrivial_of_image _ _ hn)))
    (fun e => by
      rw [d1, d2] at e
      have h2 := hinj (N15_8Fin.start_mem P) (N15_8Fin.finish_mem P) e
      exact zero_ne_one (hPi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h2))
  exact ⟨T, hT0, hT1, hT2, hinj⟩

end Wlk

end IGBlueprint.Lib.N59_1Fin
