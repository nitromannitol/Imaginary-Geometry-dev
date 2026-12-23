import IGBlueprint.Lib.N67_1FinSht
import IGBlueprint.Lib.N67_1FinTsp

/-!
# Node 67.1: the two sheets at a common real time

`Two`: the two sheets of one colour. `common`: at a common time over a real point both banks are walks (`RealTurn`), and the walks arrive together up to the exchange.
`gap_step`: a common landing determines the translation between the two covers. `real_go`: at a common time over a real point the banks go on together or the time is a
stop: the point is on the shore and the lap in the stop interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Meet Ahead clean LandsAt Loaded Meet.symm Meet.run landsAt_iff)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_wc wp_ne)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N65_4Fin (Spot turnAngle)

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} {g : HField} {s : Side} {c c' : Curve} {k : ℤ} {x : Sph} {t v ζ y : ℝ}

/-- **The two sheets of one colour**: the bank `c` in the first plane and the bank `c'` of the other colour in the second plane. -/
structure Two (C : Set Sample) (K : ℝ) (w : Word) (z : ℕ → ℂ) (u : ℂ) (g : HField) (s : Side) (c c' : Curve) : Prop where
  low : narrow K
  ord : w.ordered
  one : Sheet C K w z u g s c
  two : Sheet C K (w.complement K) (zex z) (-u⁻¹) (exchangeSigned K g) s.opp c'
  rays : ∀ i, halfPath (dual K) s.opp.θ ((w.complement K).outerSteps K) (zex z i) (centeredOut (dual K) (exchangeSigned K g)) =
    (halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)).map exchange
  stem : halfPath (dual K) s.opp.θ ((w.complement K).outerSteps K) u (centeredOut (dual K) (exchangeSigned K g)) =
    (halfPath (dual K) s.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)).map exchange

/-- The field of a walk, with its angle. -/
def turnField (K : ℝ) (g : HField) (φ : ℝ) : HField := shift (centeredOut (dual K) g) (φ * chi (dual K))

/-- A walk `A` behind the curve `X` at the time `t`. -/
structure Behind (C : Set Sample) (K : ℝ) (w : Word) (g : HField) (X : Curve) (t y φ : ℝ) (σ : Side) (r : ℝ) (S A : Curve) (a : ℝ) : Prop where
  meet : Meet X A t a
  ahead : Ahead X A t a
  spot : Spot C (dual K) φ (clean (w.outerSteps K)) (turnField K g φ) r S A σ a y
  land : LandsAt A a → LandBoth (dual K) (turnField K g φ) r σ S A a y

/-- A walk behind a curve which lands lands. -/
theorem lands_walk {X A : Curve} {a t t' : ℝ} (hX : 0 < N1_1.Lc X) (hA : A.Simple) (ht' : t' ∈ Icc (0 : ℝ) 1) (ht : t ≤ 1) (hm : Meet X A t t') (hat : a < t)
    (hh : ∀ r ∈ Ioo a t, X.run r ∈ half) : LandsAt A t' := by
  obtain ⟨p, hp, q, hq, e⟩ := hm
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hat hp.2)
  have h1 := (le_max_left a p).trans_lt hb1
  have h2 := (le_max_right a p).trans_lt hb1
  obtain ⟨q', hq', -, e', -⟩ := arc_cut' hX hq.2 hp.1 hp.2 ht e.symm (c := b) ⟨h2.le, hb2⟩
  have h0 : 0 ≤ q' := hq.1.trans hq'.1
  refine (landsAt_iff hA ht'.2).2 ⟨q', ⟨h0, hq'.2⟩, fun r hr => ?_⟩
  have h3 : A.run r ∈ X.run '' Icc b t := by
    rw [← N47_3Fin.trace_part X (hp.1.trans h2.le) hb2.le ht, ← e', N47_3Fin.trace_part A h0 hq'.2.le ht'.2]
    exact mem_image_of_mem _ ⟨hr.1.le, hr.2.le⟩
  obtain ⟨r', hr', h4⟩ := h3
  rcases hr'.2.eq_or_lt with h5 | h5
  · have h6 : A.run r = A.run t' := by rw [← h4, h5]; exact ((N59_1Fin.arc_run e').2).symm
    exact absurd (hA ⟨h0.trans hr.1.le, hr.2.le.trans ht'.2⟩ ht' h6) hr.2.ne
  · rw [← h4]; exact hh r' ⟨h1.trans_le hr'.1, h5⟩

namespace Two

variable (h : Two C K w z u g s c c')
include h

theorem pos : 0 < K := by linarith [h.low.1]

/-- **The two walks at a common real time.** -/
theorem common {φ η κ ψ φ' : ℝ → ℝ} (q : Sq u k c φ η κ ψ) (p' : Pic (coverOut (-u⁻¹)) c' φ') (s' : StrictMonoOn φ' (Icc 0 1))
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hm : Meet (c.map (tr (gap u k))) c' (η t) v) (hζ : c.run t = wp ζ)
    (hy : coverOut u (c.run t) = realPt y) : ∃ (m m' : ℕ) (σ τ : Side), Laps u s σ τ m m' ζ y k ∧ ∃ (r : ℝ) (S A : Curve) (a r' : ℝ) (S' B : Curve) (b : ℝ),
      Behind C K w g (c.map (coverOut u)) (φ t) y (turnAngle s σ m) σ r S A a ∧
      Behind C K (w.complement K) (exchangeSigned K g) (c'.map (coverOut (-u⁻¹))) (φ' v) (-y⁻¹) (turnAngle s.opp τ m') τ r' S' B b ∧ MeetX A B a b := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have e1 : c'.run v = tr (gap u k) (c.run t) := by rw [← Meet.run hm, q.pη.run t ht']
  have e2 : coverOut (-u⁻¹) (c'.run v) = exchange (realPt y) := by rw [e1, cover_tr' h.one.up, hy]
  have hy0 : y ≠ 0 := fun h0 => h.two.npole v hv (by rw [e2, h0, N7_3Fin.realPt_zero]; exact N17_2Ends.exchange_pt_zero)
  rw [ex_real hy0] at e2
  have it := q.pφ.inner q.sφ ht
  have iv := p'.inner s' hv
  have f1 := q.pφ.part 0 t le_rfl ht.1.le ht.2.le
  have f2 := p'.part 0 v le_rfl hv.1.le hv.2.le
  rw [q.pφ.zero] at f1; rw [p'.zero] at f2
  obtain ⟨m, σ, ⟨r, S, A, a, a1, a2, a3, -, a5⟩, a6⟩ := h.one.real t ht _ it f1 y hy
  obtain ⟨m', τ, ⟨r', S', B, b, b1, b2, b3, -, b5⟩, b6⟩ := h.two.real v hv _ iv f2 _ e2
  refine ⟨m, m', σ, τ, ⟨?_, ?_, ?_, hy0⟩, r, S, A, a, r', S', B, b, ⟨a1, a2, a3, a5⟩, ⟨b1, b2, b3, b5⟩, ?_⟩
  · rwa [hζ, N65_2Fin.lapOf_wp] at a6
  · rw [e1, hζ, tr_wp, ← Complex.ofReal_add, N65_2Fin.lapOf_wp] at b6; exact b6
  · obtain ⟨n, h1, h2, h3, -⟩ := shore_of h.one.up (hζ ▸ hy); exact ⟨n, h1, h2, h3⟩
  · have g1 := meet_img q.pψ q.sψ p' s' (q.pη.mem ht').2 hv.2.le hm
    rw [q.image, q.clock t ht'] at g1
    have g2 := (meetX_of q.pκ (q.pφ.mem ht') (Meet.symm g1)).symm
    exact meetX_walk q.pφ.len p'.len (len_simple b3.simple) it.2.le ⟨iv.1.le, iv.2.le⟩ ⟨b3.time.1.le, b3.time.2.le⟩ a1 g2 b1

/-- **A common landing determines the translation.** -/
theorem gap_step {φ η κ ψ φ' : ℝ → ℝ} (q : Sq u k c φ η κ ψ) (p' : Pic (coverOut (-u⁻¹)) c' φ') (s' : StrictMonoOn φ' (Icc 0 1))
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hm : Meet (c.map (tr (gap u k))) c' (η t) v) (hζ : c.run t = wp ζ)
    (hy : coverOut u (c.run t) = realPt y) {a₀ : ℝ} (ha : a₀ < φ t) (hh : ∀ r ∈ Ioo a₀ (φ t), (c.map (coverOut u)).run r ∈ half) : k = s.select 0 1 := by
  obtain ⟨m, m', σ, τ, hL, r, S, A, a, r', S', B, b, hA, hB, hX⟩ := h.common q p' s' ht hv hm hζ hy
  have it := q.pφ.inner q.sφ ht
  have l1 : LandsAt A a := lands_walk q.pφ.len hA.spot.simple ⟨hA.spot.time.1.le, hA.spot.time.2.le⟩ it.2.le hA.meet ha hh
  have l2 : LandsAt B b := landsX hA.spot.simple hB.spot.simple hA.spot.time.2.le ⟨hB.spot.time.1.le, hB.spot.time.2.le⟩ hX l1
  refine hL.gap_of h.one.up ?_
  exact turnStep (dual K) _ _ _ r r' S S' A B σ τ a b y (N47_2Fin.dual_flowing h.low.1) hA.spot.simple hA.spot.sub hB.spot.simple hB.spot.sub
    hA.spot.time hB.spot.time hA.spot.real hL.ne hA.spot.off hB.spot.off hA.spot.side hB.spot.side hX l1 (hA.land l1) (hB.land l2)
    (field_rel K g hL.ne _ (turns_angle s σ τ m m' y))

/-- **At a common real time the banks go on together, or the time is a stop.** -/
theorem real_go {G Q E} (hC : Loaded (dual K) C G Q E) {φ η κ ψ φ' : ℝ → ℝ} (q : Sq u (s.select 0 1) c φ η κ ψ) (p' : Pic (coverOut (-u⁻¹)) c' φ')
    (s' : StrictMonoOn φ' (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hm : Meet (c.map (tr (gap u (s.select 0 1)))) c' (η t) v)
    (hζ : c.run t = wp ζ) (hy : coverOut u (c.run t) = realPt y) : Ahead (c.map (tr (gap u (s.select 0 1)))) c' (η t) v ∨
      y ∈ s.ray ∧ ζ / (2 * π) ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) := by
  obtain ⟨m, m', σ, τ, hL, r, S, A, a, r', S', B, b, hA, hB, hX⟩ := h.common q p' s' ht hv hm hζ hy
  by_cases hn : σ = τ
  swap
  · exact Or.inr (hL.stop_of h.one.up hn)
  left
  subst hn
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have it := q.pφ.inner q.sφ ht
  have iv := p'.inner s' hv
  have h0 := hL.turn_of h.one.up
  have e := turns_angle s σ σ m m' y
  rw [h0, Int.cast_zero, mul_zero, add_zero] at e
  have hsw : Swp (dual K) y (turnField K g (turnAngle s σ m)) (turnField K (exchangeSigned K g) (turnAngle s.opp σ m')) := by
    have := field_rel K g hL.ne 0 (φ := turnAngle s σ m) (φ' := turnAngle s.opp σ m') (by rw [Int.cast_zero, mul_zero, add_zero]; exact e)
    rwa [Int.cast_zero, mul_zero, zero_mul, N25_2Pin.shift_zero] at this
  have h1 := spot_go h.pos h.ord hC hA.spot hB.spot hL.ne e hsw hX
  have h2 := aheadX_walk p'.len (len_simple hA.spot.simple) (len_simple hB.spot.simple) hA.spot.time.1.le ⟨iv.1.le, iv.2.le⟩
    ⟨hB.spot.time.1.le, hB.spot.time.2.le⟩ hA.ahead h1 hB.ahead
  have h3 : AheadX (c'.map (coverOut (-u⁻¹))) (c.map (coverOut u)) (φ' v) (φ t) := by
    obtain ⟨p, hp, p₁, hp₁, e⟩ := h2; exact ⟨p₁, hp₁, p, hp, by rw [e, ex_ex']⟩
  have h4 := Ahead.symm (aheadX_ahead q.pκ q.sκ it.1.le h3)
  rw [← q.image, ← q.clock t ht'] at h4
  exact ahead_lift h.two.up (h.one.copy_simple _) h.two.simple (h.one.copy_nz _) h.two.nz q.pψ p' (q.pη.inner q.sη ht) hv (Meet.run hm) h4

end Two

end IGBlueprint.Lib.N67_1Fin
