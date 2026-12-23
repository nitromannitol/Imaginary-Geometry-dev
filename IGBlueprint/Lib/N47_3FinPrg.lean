import IGBlueprint.Lib.N47_3FinOne
import IGBlueprint.Lib.N59_1FinTrkRst
import IGBlueprint.Lib.N59_1FinTrkLnd
import IGBlueprint.Lib.N59_1FinTrkLaw

/-!
# Node 47.3, `ContStep`: the run of a plan as a curve

`Prg`: what is used of a plan which starts at the tip of a slit. `way`: the path until a stage, in the common outward half-plane. `exists_time`: the time of
a stage. `exists_at`, `At.pos`: the chart and the position at a stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (View Tested Pos seen pt_sub_eq view_start view_step)

local notation "𝕀" => unitInterval

/-- A plan from the tip of a slit, with its strands in the carrier `C`; `b` are the data in the common half-plane and `r` is the root. -/
structure Prg (k : ℝ) (C : Set Sample) (b : Steps) (r : ℝ) (v : BoundaryPlan) (c : Outward) (ω : HField) : Prop where
  hk : flowing k
  ang : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π
  fit : Fit k (b.moved r) v c.state.chart c.state.past c.state.w c.state.last
  path : N42_1Fin.Path k (c.stepMean k) v c.state.h
  view : ∃ f θ, View k (translate (r : ℂ)) c ω f θ
  test : ∀ n i, v[(runOf k v c n).index]? = some i → (runOf k v c n).state.runs k i.θ →
    Tested k C ((runOf k v c n).state.turn k i.θ) ((runOf k v c n).state.strand k i.θ) (shift (runOf k v c n).state.h (i.θ * chi k))

/-- The chart of the slit in the common half-plane, the slit, and the path until the stage `n`. -/
def emb (r : ℝ) (c : Outward) : SphereMap := translate (r : ℂ) ∘ c.state.chart
def stem (r : ℝ) (c : Outward) : Curve := c.state.past.map (translate (r : ℂ))
def way (k r : ℝ) (v : BoundaryPlan) (c : Outward) (n : ℕ) : Curve := (runOf k v c n).state.past.map (emb r c)

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {v : BoundaryPlan} {c : Outward} {ω : HField} {m n N : ℕ} {i : BoundaryTurn}

namespace Prg

variable (h : Prg k C b r v c ω)
include h

theorem st (n : ℕ) : St k (c.stepMean k) v (runOf k v c n) := h.path.st n
theorem launch (n : ℕ) : N42_1Fin.Launch k v (runOf k v c n) := h.path.launch n

theorem sub (n : ℕ) : (runOf k v c n).state.past.trace ⊆ closure half := (h.st n).tame.sub

theorem inSeen (n : ℕ) : (runOf k v c n).state.past.trace ⊆ N42_1Fin.Seen c.state.chart c.state.past :=
  N42_1Fin.Geo.seen_of (h.sub n) fun _ x hx hm => (run_offV h.hk h.ang h.fit h.path n).1 x (N42_1Fin.ray_ne hx) hm

theorem emb_cont : ContinuousOn (emb r c) (closure half) := (N5_2.continuous_translate _).comp_continuousOn h.fit.geo.cont

theorem emb_maps : MapsTo (emb r c) (closure half) (closure half) := (N47_2Fin.Pie.tr_cl r).comp h.fit.geo.maps

theorem emb_inj : InjOn (emb r c) (N42_1Fin.Seen c.state.chart c.state.past) := (N47_2Fin.Pie.tr_inj r).comp_injOn h.fit.geo.inj_seen

theorem emb_pole : emb r c pole = pole := by
  show translate _ (c.state.chart pole) = _
  rw [h.fit.geo.inf]; rfl

theorem way_facts (n : ℕ) : (way k r v c n).start = emb r c (pt 0) ∧ (way k r v c n).finish = emb r c (runOf k v c n).state.past.finish ∧
    (way k r v c n).trace = emb r c '' (runOf k v c n).state.past.trace := by
  obtain ⟨h1, h2, h3⟩ := N7_3Fin.map_facts (h.sub n) h.emb_cont
  exact ⟨by rw [way, h1, (h.st n).tame.start], h2, h3⟩

theorem way_simple (hn : (runOf k v c n).state.past.Nontrivial) : (way k r v c n).Simple :=
  N61_4Fin.map_simple (h.sub n) h.emb_cont (h.emb_inj.mono (h.inSeen n)) ((h.st n).tame.simple hn)

theorem way_pre (hmn : m ≤ n) : (way k r v c m).Prefix (way k r v c n) :=
  pre_map (run_pre h.hk h.path hmn) (h.emb_cont.mono (h.sub n))

theorem way_sub (n : ℕ) : (way k r v c n).trace ⊆ closure half := by
  rw [(h.way_facts n).2.2]
  exact (h.emb_maps.mono_left (h.sub n)).image_subset

end Prg

/-- `τ` is the time of the stage `n` on the path until the stage `N`. -/
structure Time (k r : ℝ) (v : BoundaryPlan) (c : Outward) (N n : ℕ) (τ : ℝ) : Prop where
  mem : τ ∈ 𝕀
  eq : (way k r v c N).part 0 τ = way k r v c n

theorem Prg.exists_time (h : Prg k C b r v c ω) (hn : n ≤ N) : ∃ τ, Time k r v c N n τ := by
  obtain ⟨τ, h1, h2⟩ := h.way_pre hn
  exact ⟨τ, h1, h2⟩

namespace Time

variable {τ τ' : ℝ} (h : Prg k C b r v c ω)
include h

theorem image (ht : Time k r v c N n τ) : (way k r v c N).run '' Icc 0 τ = emb r c '' (runOf k v c n).state.past.trace := by
  rw [← (h.way_facts n).2.2, ← ht.eq, N15_1.trace_part _ le_rfl ht.mem.1 ht.mem.2]

theorem run (ht : Time k r v c N n τ) : (way k r v c N).run τ = emb r c (runOf k v c n).state.past.finish := by
  rw [← (h.way_facts n).2.1, ← ht.eq, run_part_one]

theorem le (hs : (way k r v c N).Simple) (ht : Time k r v c N m τ) (ht' : Time k r v c N n τ') (hmn : m ≤ n) : τ ≤ τ' := by
  have h1 : (way k r v c N).run τ ∈ (way k r v c N).run '' Icc 0 τ' := by
    rw [ht'.image h, ht.run h]
    exact mem_image_of_mem _ (N49_3Fin.trace_prefix (run_pre h.hk h.path hmn) (N7_3Fin.finish_mem _))
  obtain ⟨x, hx, e⟩ := h1
  exact hs ⟨hx.1, hx.2.trans ht'.mem.2⟩ ht.mem e ▸ hx.2

theorem last (hs : (way k r v c N).Simple) (ht : Time k r v c N N τ) : τ = 1 := by
  refine hs ht.mem ⟨zero_le_one, le_rfl⟩ ?_
  rw [ht.run h]
  exact (h.way_facts N).2.1.symm

theorem first (hs : (way k r v c N).Simple) (ht : Time k r v c N 0 τ) : τ = 0 := by
  refine hs ht.mem ⟨le_rfl, zero_le_one⟩ ?_
  rw [ht.run h]
  show emb r c (Curve.const (realPt 0)).finish = (way k r v c N).start
  rw [show (Curve.const (realPt 0)).finish = realPt 0 from N42_1Fin.finish_const _]
  exact (h.way_facts N).1.symm

end Time

/-- The chart and the word at the stage `n`. -/
structure At (k : ℝ) (b : Steps) (r : ℝ) (v : BoundaryPlan) (c : Outward) (ω : HField) (n : ℕ) (q : Curve) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  trace : q.trace = c.state.past.trace ∪ c.state.chart '' (runOf k v c n).state.past.trace
  fit : Fit k (b.moved r) v (c.state.chart ∘ (runOf k v c n).state.chart) q (runOf k v c n).state.w (runOf k v c n).state.last
  view : View k (emb r c) (runOf k v c n) ω f θ

theorem Prg.exists_at (h : Prg k C b r v c ω) (hd : (runOf k v c n).state.done = false) : ∃ q f θ, At k b r v c ω n q f θ := by
  obtain ⟨q, h1, h2⟩ := (run_offV h.hk h.ang h.fit h.path n).2 hd
  have h3 : ∀ m, ∃ f θ, View k (emb r c) (runOf k v c m) ω f θ := fun m => by
    induction m with
    | zero =>
      obtain ⟨f, θ, h3⟩ := h.view
      exact ⟨f, θ, view_start h3⟩
    | succ m ih =>
      obtain ⟨f, θ, h3⟩ := ih
      rw [show runOf k v c (m + 1) = (runOf k v c m).step k v from atStage_succ m]
      exact view_step (h.launch m) h3
  obtain ⟨f, θ, h4⟩ := h3 n
  exact ⟨q, f, θ, h1, h2, h4⟩

theorem fit_single {f : SphereMap} {q : Curve} {w : Word} {l : ℝ} {b' : Steps} (h : Fit k b' v f q w l) (hi : i ∈ v) : Fit k b' [i] f q w l := by
  refine ⟨h.geo, h.ord, h.vis, ?_, h.mrk⟩
  obtain ⟨S, hS, h1⟩ := h.flank
  exact ⟨S, hS, fun s x hx hn hq j hj => h1 s x hx hn hq j (List.mem_singleton.1 hj ▸ hi)⟩

/-- **The position at a stage**, on every curve `A` which starts with the path until the stage. -/
theorem At.pos (h : Prg k C b r v c ω) {q : Curve} {f : ℂ → ℂ} {θ : ℂ → ℝ} (ha : At k b r v c ω n q f θ) (hd : (runOf k v c n).state.done = false)
    (hi : i ∈ v) {A : Curve} {t : ℝ} (hA : A.part 0 t = way k r v c n) :
    Pos k b i r (stem r c) A t (c.state.chart ∘ (runOf k v c n).state.chart) q (runOf k v c n).state.w (runOf k v c n).state.last f θ := by
  have hS : (stem r c).trace = translate (r : ℂ) '' c.state.past.trace :=
    N19_2.trace_map_eq h.fit.geo.sub (N5_2.continuous_translate _).continuousOn
  have hrun : A.run t = emb r c (runOf k v c n).state.past.finish := by rw [← (h.way_facts n).2.1, ← hA, run_part_one]
  refine ⟨fit_single ha.fit hi, ha.view.eq, ha.view.plate, ha.view.tame, fun z => ?_, ?_⟩
  · rw [hA, hS, (h.way_facts n).2.2, ha.trace, emb, image_comp, ← image_union]
    constructor
    · rintro ⟨p, hp, e⟩
      rwa [← pt_sub_eq e.symm]
    · intro hp
      exact ⟨_, hp, by show pt (z - r + r) = pt z; rw [sub_add_cancel]⟩
  · rw [hrun, ← ((h.st n).live hd).1.geo.tip]; rfl

end IGBlueprint.Lib.N47_3Fin
