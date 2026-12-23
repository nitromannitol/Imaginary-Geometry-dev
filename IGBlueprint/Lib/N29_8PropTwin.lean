import IGBlueprint.Lib.N29_8PropSame
import IGBlueprint.Lib.N29_8FinGoal

/-!
# Node 29.8, proper domains: the pair of the plane from the comparison

`PairOk`: the almost sure properties of a pair of rays of the plane. `twin_of`: if the pair has the stopped traces
of the pair in the domain, and both rays have the same number `N` of turns with respect to them as the fields have
periods, the grounded pair is a `Twin`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

/-- A pair of rays `y` of the plane with its field `g`, read by the canonical rays `e`. -/
structure PairOk (p : Seed) (θ : Fin 2 → ℝ) (g : PlaneField) (y : Fin 2 → Ray) (e : Fin 2 → PlaneRay)
    (n : Fin 2 → ℤ) : Prop where
  nice : ∀ i, Nice (e i)
  fine : ∀ i, N29_7Fin.Fine (e i)
  ray : ∀ i, y i = ((e i).addIndex (n i)).sequence
  below : N29_5Fin.Below (e 0).tipLog (deck 1 ∘ (e 0).tipLog)
  part : ∀ m : ℤ, logPartition (sheets p (θ 0) ((y 0).addIndex m) 0) (sheets p (θ 1) ((y 1).addIndex m) 0)
      (sheets p (θ 0) ((y 0).addIndex m) 1)
  graph : ∀ l : Lens, l.based p (θ 0) (y 0).ground → l.scaled →
      l.transit p (θ 1) ((y 0).companion (y 1)) =
        graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) ((y 0).groundField p g))

variable {p : Seed} {θ : Fin 2 → ℝ} {g : PlaneField} {y : Fin 2 → Ray} {e : Fin 2 → PlaneRay} {n : Fin 2 → ℤ}

theorem posAt_plane {e : PlaneRay} (h : N29_7Fin.Fine e) (j : ℤ) (t : ℝ) :
    posAt ⊤ (e.addIndex j).sequence t = e.η t := by
  have h1 := N29_1.atPoint_sequence h.log.toTipProps j t
  unfold Ray.atPoint at h1
  rw [around_top rfl, add_zero] at h1
  exact h1

theorem alive_plane {e : PlaneRay} (h : N29_7Fin.Fine e) (j : ℤ) (t : ℝ) :
    t ∈ Alive ⊤ (e.addIndex j).sequence := N29_1.live_sequence h.log.toTipProps j t

theorem fine_plane {e : PlaneRay} (h : Nice e) (j : ℤ) : N28_2Fin.Fine ⊤ (e.addIndex j).sequence := by
  have := h.fine j 0
  rwa [around_top rfl] at this

/-- **The comparison of the two pairs.** -/
theorem twin_of (H : PairOk p θ g y e n) {U V W : Window} {h : Fld U} {x : Fin 2 → Ray} {N : ℤ}
    (hx : ∀ i, N28_2Fin.Fine (around U 0) (x i)) (hWU : W ≤ U) (hVW : points V ⊆ points W)
    (hfg : restrictField W h = restrictField W (shift g (N * p.r)))
    (hs : ∀ i, Same (around U 0) V (x i) (e i).η)
    (hN : ∀ i, ∀ T ∈ Alive (around U 0) (x i), (∀ t ≤ T, (e i).η t = posAt (around U 0) (x i) t) →
      (∀ t < T, posAt (around U 0) (x i) t ∈ points V) →
        ∀ t ≤ T, Ray.logPath (around U 0) (x i) t = deck N (Ray.logPath ⊤ (y i) t)) :
    Twin p (θ 0) (θ 1) h (x 0) (x 1) V (e 0) ((y 0).companion (y 1)) ((y 0).groundField p g) (N + n 0) := by
  have hG : (y 0).groundIndex = -n 0 := by rw [H.ray 0]; exact N29_7Fin.groundIndex_sequence (H.nice 0) _
  have hgr : (y 0).ground = (e 0).sequence := by rw [H.ray 0]; exact N29_7Fin.ground_sequence (H.nice 0) _
  have hB : (y 0).companion (y 1) = ((e 1).addIndex (n 1 - n 0)).sequence := by
    show (y 1).addIndex (y 0).groundIndex = _
    rw [hG, H.ray 1, PlaneTurn.sequence_addIndex ((e 1).addIndex (n 1)), PlaneTurn.addIndex_addIndex]
    rfl
  have h0 : (e 0).addIndex 0 = e 0 := N26_1Fin.addIndex_zero _
  -- the logarithmic paths of the grounded pair
  have hlog : ∀ i t, Ray.logPath ⊤ (y i) t =
      deck (n 0) (Ray.logPath ⊤ ((e i).addIndex (n i - n 0)).sequence t) := fun i t => by
    rw [H.ray i, N29_1.logPath_sequence (H.fine i).log.toTipProps, N29_1.logPath_sequence (H.fine i).log.toTipProps,
      N29_1.deck_deck, sub_add_cancel]
  have hcmp : ∀ i, ∀ T ∈ Alive (around U 0) (x i), (∀ t ≤ T, (e i).η t = posAt (around U 0) (x i) t) →
      (∀ t < T, posAt (around U 0) (x i) t ∈ points V) → ∀ (φ : ℝ) (j : ℤ),
        Cmp (Passage.logLine (around U 0) (x i) p φ j)
          (sheets p φ ((e i).addIndex (n i - n 0)).sequence j) (tn (N + n 0)) T := fun i T hT he hV φ j =>
    cmp_of_turns (hx i) (fine_plane (H.nice i) _) hT (alive_plane (H.fine i) _ T) (fun t ht => by
      rw [hN i T hT he hV t ht, hlog i t, N29_1.deck_deck, add_comm]) φ j
  -- a ray which stays in the window has not left it
  have key : ∀ i, ∀ T ∈ Alive (around U 0) (x i), (∀ u ≤ T, posAt (around U 0) (x i) u ∈ points V) →
      (∀ t ≤ T, (e i).η t = posAt (around U 0) (x i) t) := fun i T hT hV => by
    obtain ⟨τ, hτ, h1, h2, h3⟩ := hs i
    have hlt : T < τ := by
      by_contra hc
      exact h2 (hV τ (not_lt.1 hc))
    exact fun t ht => h1 t (ht.trans hlt.le)
  have e0 : (e 0).addIndex (n 0 - n 0) = e 0 := by rw [sub_self, h0]
  refine ⟨H.fine 0, H.below, ?_, ?_, ?_, ⟨W, hWU, hVW, ?_⟩, ?_, ?_, ?_⟩
  · have := H.part (y 0).groundIndex
    have e1 : (y 0).addIndex (y 0).groundIndex = (e 0).sequence := hgr
    rwa [e1] at this
  · rw [hB, (N29_7Fin.sheet_line ((H.fine 1).addIndex _) p (θ 1) 0).2.1, N29_7Fin.deck_zero_fun]
    exact ((H.fine 1).addIndex _).line
  · have := H.graph
    rwa [hgr] at this
  · rw [hfg]
    congr 1
    show _ = shift (shift g ((y 0).groundIndex * p.r)) _
    rw [N25_2Pin.shift_shift, hG]
    congr 1
    push_cast; ring
  · intro T hT hV j
    have hV' : ∀ u ≤ T, posAt (around U 0) (x 0) u ∈ points V := fun u hu => by
      rw [← exp_line (p := p) (θ := θ 0) (j := 0) (hx 0) (N28_2Fin.low_alive hT hu)]; exact hV u hu
    have := hcmp 0 T hT (key 0 T hT hV') (fun t ht => hV' t ht.le) (θ 0) j
    rwa [e0] at this
  · intro T hT hV
    have hV' : ∀ u ≤ T, posAt (around U 0) (x 1) u ∈ points V := fun u hu => by
      rw [← exp_line (p := p) (θ := θ 1) (j := 0) (hx 1) (N28_2Fin.low_alive hT hu)]; exact hV u hu
    rw [hB]
    exact hcmp 1 T hT (key 1 T hT hV') (fun t ht => hV' t ht.le) (θ 1) 0
  · intro T hV
    rw [hB] at hV ⊢
    obtain ⟨τ, hτ, h1, h2, h3⟩ := hs 1
    have hV' : ∀ u ≤ T, (e 1).η u ∈ points V := fun u hu => by
      have h4 := hV u hu
      rw [show Complex.exp ((sheets p (θ 1) ((e 1).addIndex (n 1 - n 0)).sequence 0).pos u) = _ from
        exp_line (fine_plane (H.nice 1) _) (alive_plane (H.fine 1) _ u), posAt_plane (H.fine 1)] at h4
      exact h4
    have hlt : T < τ := by
      by_contra hc
      have h5 := hV' τ (not_lt.1 hc)
      rw [h1 τ le_rfl] at h5
      exact h2 h5
    exact hcmp 1 T (N28_2Fin.low_alive hτ hlt.le) (fun t ht => h1 t (ht.trans hlt.le))
      (fun t ht => h3 t (ht.trans hlt)) (θ 1) 0

end IGBlueprint.Lib.N29_8Prop
