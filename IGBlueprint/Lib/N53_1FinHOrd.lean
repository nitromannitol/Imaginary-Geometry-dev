import IGBlueprint.Lib.N53_1FinHBtw
import IGBlueprint.Lib.N53_1FinHHit
import IGBlueprint.Lib.N53_1FinPas
import IGBlueprint.Lib.N53_1FinMea

/-!
# Node 53.1: `OrderStep` from `LandStep` and `SideStep`

`first_iff_past`: a point of a path is first visited before another one, if the second one is not in the past of the first one.
**`orderStep_of`**: `OrderStep` from the landing of the arms and the side of the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Arcy)
open IGBlueprint.Lib.N29_1 (ProperLine)

variable {K : ℝ} {G : HGraph} {p : Seed} {v w : ℂ}

theorem first_iff_past {c : Curve} {x y : Sph} (hx : x ∈ c.trace) (hy : y ∈ c.trace) :
    c.firstTime {x} ≤ c.firstTime {y} ↔ y ∉ (c.through {x}).trace ∨ y = x := by
  have run : ∀ {x : Sph}, x ∈ c.trace → c.run (c.firstTime {x}) = x := fun {x} hx => N47_2Fin.first_run hx
  have ht : (c.through {x}).trace = c.run '' Icc 0 (c.firstTime {x}) := N16_1Fin.trace_through c
  rw [ht]
  constructor
  · intro h
    by_cases h1 : y ∈ c.run '' Icc 0 (c.firstTime {x})
    · right
      obtain ⟨t, ht, e⟩ := h1
      have h2 := N4_1.firstTime_le (c := c) (A := {y}) ⟨ht.1, ht.2.trans (N4_1.firstTime_mem c {x}).2⟩ e
      rw [← run hx, ← run hy, le_antisymm h (h2.trans ht.2)]
    · exact .inl h1
  · rintro (h | rfl)
    · by_contra h1
      exact h ⟨c.firstTime {y}, ⟨(N4_1.firstTime_mem c {y}).1, (not_le.1 h1).le⟩, run hy⟩
    · exact le_rfl

theorem tl_inf {a : OffRay} {f : ℝ → ℂ} {t : ℝ} {σ : ℝ → ℝ} (hf : ProperLine f) (T : Tl a.u f t σ) : a.toInfinity := by
  refine (hf.hi.comp T.top).congr' ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  simp only [Function.comp, T.eq s hs]

/-- What is used of one label at one field. -/
structure Rdy (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ) (x : WPField p.r) : Prop where
  arm : ∀ n j : ℤ, Arm (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).1 (deck j v.log) ∧
    Arm (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).2 (deck j v.log)
  off : ∀ n : ℤ, Off p v (sectorWalls p (shift x.rep (n * p.r)))
  land : ∀ n j : ℤ, deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) → Land p (shift x.rep (n * p.r)) (deck j v.log)
  side : ∀ n j : ℤ, deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) →
    Between (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).1 (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).2
      (pastSet (lowInterpolation K G p (shift x.rep (n * p.r))) (deck j v.log))

theorem rdy_ae (hL : LandStep) (hS : SideStep) (hI : Inp K G) (hp : p.sector K) (hv : v ≠ 0) : ∀ᵐ x ∂wpField p.r, Rdy K G p v x := by
  filter_upwards [arms_ae hp v, off_ae hI.narrow hp hv, N48_6Fin.shf_ae hp, hL K p v hI.narrow hp hv, hS K G p v hI hp hv] with x a1 a2 a3 a4 a5
  exact ⟨a1, fun n => a2.1.shf (a3 n).1 (a3 n).2, a4, a5⟩

/-- Equal pairs have the same past. -/
theorem past_eq {x x' : WPField p.r} (R : Rdy K G p v x) (R' : Rdy K G p v x') {n n' j j' : ℤ}
    (h : deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))))
    (h' : deck j' v.log ∈ sectorInterior p (sectorWalls p (shift x'.rep (n' * p.r))))
    (e : regularPair p (shift x.rep (n * p.r)) (deck j v.log) = regularPair p (shift x'.rep (n' * p.r)) (deck j' v.log)) :
    deck j v.log = deck j' v.log ∧ pastSet (lowInterpolation K G p (shift x.rep (n * p.r))) (deck j v.log) =
      pastSet (lowInterpolation K G p (shift x'.rep (n' * p.r))) (deck j' v.log) := by
  have e1 : (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).1.sample = (regularArms p (shift x'.rep (n' * p.r)) (deck j' v.log)).1.sample :=
    congrArg (fun y : RegularPair => y.1.1) e
  have e2 : (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).2.sample = (regularArms p (shift x'.rep (n' * p.r)) (deck j' v.log)).2.sample :=
    congrArg (fun y : RegularPair => y.2.1) e
  obtain ⟨a1, a2⟩ := R.arm n j
  obtain ⟨b1, b2⟩ := R'.arm n' j'
  have z1 := a1.base 0 le_rfl
  have z2 := a2.base 0 le_rfl
  have z3 := b1.base 0 le_rfl
  have z4 := b2.base 0 le_rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, h0, -, -, -, h4⟩ := same_path a1.arcy b1.arcy e1
    have := h4 0 le_rfl
    rw [h0, z1, z3] at this
    exact this
  · obtain ⟨⟨_, -, _, T1⟩, _, -, _, T2⟩ := R.land n j h
    obtain ⟨⟨_, -, _, T3⟩, _, -, _, T4⟩ := R'.land n' j' h'
    have i1 := tl_inf (R.off n).la T1
    have i2 := tl_inf (R.off n).lc T2
    have i3 := tl_inf (R'.off n').la T3
    have i4 := tl_inf (R'.off n').lc T4
    exact ((R.side n j h).sub a1.arcy a2.arcy b1.arcy b2.arcy (z1.trans z2.symm) e1 e2 i1 i2 (R'.side n' j' h')).antisymm
      ((R'.side n' j' h').sub b1.arcy b2.arcy a1.arcy a2.arcy (z3.trans z4.symm) e1.symm e2.symm i3 i4 (R.side n j h))

/-- The event that both labels are visited and the first one not later than the second one is measurable up to a null set. -/
theorem order_null (hI : Inp K G) (hp : p.sector K) (hv : v ≠ 0) (hw : w ≠ 0) (n i j : ℤ) :
    NullMeasurableSet {x : WPField p.r | (deck i v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) ∧
      deck j w.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r)))) ∧
      (lowInterpolation K G p (shift x.rep (n * p.r))).firstTime {packed (deck i v.log)} ≤
        (lowInterpolation K G p (shift x.rep (n * p.r))).firstTime {packed (deck j w.log)}} (wpField p.r) := by
  have hY := measStep' K G p hI hp
  have hf : ∀ y : Sph, AEMeasurable (fun x : WPField p.r => (lowInterpolation K G p x.rep).firstTime {y}) (wpField p.r) := fun y =>
    (N6_1C.measurable_firstTime isClosed_singleton).comp_aemeasurable hY
  have h1 := nullMeasurableSet_le (hf (packed (deck (i - n) v.log))) (hf (packed (deck (j - n) w.log)))
  refine (((band_null hI.narrow hp hv n i).inter (band_null hI.narrow hp hw n j)).inter h1).congr ?_
  filter_upwards [pathStep' K G p hI hp, off_ae hI.narrow hp hv, off_ae hI.narrow hp hw, N48_6Fin.shf_ae hp] with x ⟨S, H⟩ ⟨a1, _, _⟩ ⟨b1, _, _⟩ a4
  refine propext (and_congr_right fun ⟨h2, h3⟩ => ?_)
  have h2 : deck i v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) := h2
  have h3 : deck j w.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) := h3
  have e0 : shift x.rep ((0 : ℤ) * p.r) = x.rep := by rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
  have h4 : deck (i - n) v.log ∈ sectorInterior p (sectorWalls p (shift x.rep ((0 : ℤ) * p.r))) := by
    rw [e0, ← band_shf a1.la a1.lc (a4 n).1 (a4 n).2, deck_deck, add_sub_cancel]; exact h2
  have h5 : deck (j - n) w.log ∈ sectorInterior p (sectorWalls p (shift x.rep ((0 : ℤ) * p.r))) := by
    rw [e0, ← band_shf a1.la a1.lc (a4 n).1 (a4 n).2, deck_deck, add_sub_cancel]; exact h3
  have o1 := H.order hv hw (a1.shf (a4 n).1 (a4 n).2) (b1.shf (a4 n).1 (a4 n).2) h2 h3
  have o2 := H.order hv hw (a1.shf (a4 0).1 (a4 0).2) (b1.shf (a4 0).1 (a4 0).2) h4 h5
  rw [e0] at o2
  exact o2.trans o1.symm

/-- **`OrderStep` from the landing of the arms and the side of the past.** -/
theorem orderStep_of (hL : LandStep) (hS : SideStep) : OrderStep := by
  intro K G p v w hI hp hv hw
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let g : ℤ × ℤ × ℤ → WPField p.r → PlaneField := fun m x => shift x.rep (m.1 * p.r)
  let D : ℤ × ℤ × ℤ → Set (WPField p.r) := fun m => {x | deck m.2.1 v.log ∈ sectorInterior p (sectorWalls p (g m x)) ∧
    deck m.2.2 w.log ∈ sectorInterior p (sectorWalls p (g m x))}
  let S : ℤ × ℤ × ℤ → Set (WPField p.r) := fun m => {x | (deck m.2.1 v.log ∈ sectorInterior p (sectorWalls p (g m x)) ∧
    deck m.2.2 w.log ∈ sectorInterior p (sectorWalls p (g m x))) ∧
    (lowInterpolation K G p (g m x)).firstTime {packed (deck m.2.1 v.log)} ≤ (lowInterpolation K G p (g m x)).firstTime {packed (deck m.2.2 w.log)}}
  have hS1 : ∀ m, NullMeasurableSet (S m) (wpField p.r) := fun m => order_null hI hp hv hw m.1 m.2.1 m.2.2
  have hD : ∀ m, NullMeasurableSet (D m) (wpField p.r) := fun m => (band_null hI.narrow hp hv m.1 m.2.1).inter (band_null hI.narrow hp hw m.1 m.2.2)
  obtain ⟨le, h1, h2⟩ := exists_read (sepb_pair.prod sepb_pair) (N22_1Fin.measurable_reduceField p.r)
    (fun x => ⟨x.rep, N21_2.reduce_rep (N21_2.seed_r_pos hg) x⟩)
    (E := fun (m : ℤ × ℤ × ℤ) (x : WPField p.r) => (regularPair p (g m x) (deck m.2.1 v.log), regularPair p (g m x) (deck m.2.2 w.log)))
    (fun m => (N46_2Fin.measStep p hg hk (deck m.2.1 v.log) m.1).1.prodMk (N46_2Fin.measStep p hg hk (deck m.2.2 w.log) m.1).1)
    hS1 (fun m => (hD m).diff (hS1 m)) (((rdy_ae hL hS hI hp hv).and (rdy_ae hL hS hI hp hw)).and (pathStep' K G p hI hp)) (by
      rintro x x' m m' ⟨⟨R, Q⟩, _, H⟩ ⟨⟨R', Q'⟩, _, H'⟩ ⟨⟨a1, a2⟩, a3⟩ ⟨⟨b1, b2⟩, b3⟩ e
      obtain ⟨c1, c2⟩ := past_eq R R' a1 b1 (congrArg Prod.fst e)
      obtain ⟨c3, -⟩ := past_eq Q Q' a2 b2 (congrArg Prod.snd e)
      have tr : ∀ {x : WPField p.r} {n : ℤ} {z : ℂ} {S}, Lay K G p x.rep S → z ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) →
          packed z ∈ (lowInterpolation K G p (shift x.rep (n * p.r))).trace := fun H hz => by
        rw [(H.spec _).2.2.1]
        exact .inr (.inr ⟨_, ⟨subset_closure hz.1, subset_closure hz.2⟩, rfl⟩)
      have d1 := (first_iff_past (tr H a1) (tr H a2)).1 a3
      refine b3 ⟨⟨b1, b2⟩, (first_iff_past (tr H' b1) (tr H' b2)).2 ?_⟩
      rcases d1 with d1 | d1
      · left
        intro h
        have h3 : deck m'.2.2 w.log ∈ pastSet (lowInterpolation K G p (shift x'.rep (m'.1 * p.r))) (deck m'.2.1 v.log) := h
        rw [← c2, ← c3] at h3
        exact d1 h3
      · right
        rw [← c1, ← c3]; exact d1)
  refine ⟨le, h1, ?_⟩
  filter_upwards [h2] with x h3 n i j
  intro g₀ Y h4 h5
  obtain ⟨a1, a2⟩ := h3 (n, i, j)
  refine ⟨fun h6 => ?_, fun h6 => a1 ⟨⟨h4, h5⟩, h6⟩⟩
  by_contra h7
  have h8 := a2 ⟨⟨h4, h5⟩, fun h => h7 h.2⟩
  exact Bool.false_ne_true (h8.symm.trans h6)

end IGBlueprint.Lib.N53_1Fin
