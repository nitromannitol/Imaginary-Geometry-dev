import IGBlueprint.Lib.N72_4FinSen

/-!
# Node 72.4, the merging: one full turn

The boundary height of `dfl` near `(j-1, j)` is `lam - gap - period`, that of the flat word is `lam - gap`. So `Merge` speaks of `shift dfl period`.
* `rg_turn`: a read of the shifted field is a read of the field (the turn goes into the lift).
* `Match.turn`: the same for the gate pairs.
* `dfl_rd`: the height of the shifted field at a point of `(j-1, j)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)

theorem lift_turn {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ → ℝ} (h : Lift U f a) (n : ℤ) : Lift U f fun z => a z + n * fullTurn :=
  ⟨h.1.add continuousOn_const, fun z hz => (N29_1.argOf_add_int_mul n).2 (h.2 z hz)⟩

/-- A turn of the lift is a shift of the field. -/
theorem coord_turn {U V : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (ha : ContinuousOn a (points V)) (k : ℝ) (n : ℤ) (h : Fld U) :
    coordField V f (fun z => a z + n * fullTurn) (chi k) (shift h (n * period k)) = coordField V f a (chi k) h := by
  unfold coordField
  refine (N21_2Fin.pullAdd_shift hd hi hm (g := fun z => -chi k * a z) (continuousOn_const.mul ha) (n * period k) (n * period k) (fun z _ => ?_) h).trans ?_
  · show -chi k * (a z + n * fullTurn) = -chi k * a z - _
    unfold fullTurn period; ring
  · rw [sub_self, N25_2Pin.shift_zero]

/-- **A read of the shifted field is a read of the field.** -/
theorem rg_turn {k : ℝ} {T : TestFamily} {V : Window} {f : Fld V} {n : ℤ} {W : Word} {B : Curve} {J : Cap → SphereMap → Curve → ℝ → Prop}
    (h : Rg k T (shift f (n * period k)) W B J) : Rg k T f W B J := by
  obtain ⟨U, F, a, N, C, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hu : ∀ z ∈ points N.inside, ∃ v ∈ points V, F (pt z) = pt v := fun z hz => by
    obtain ⟨v, hv, e⟩ := h5 (h4.1.1.2.2.1.mapsTo ⟨z, h8 hz, rfl⟩); exact ⟨v, hv, e.symm⟩
  have hm : MapsTo (localCoord F) (points N.inside) (points V) := fun z hz => by
    obtain ⟨v, hv, e⟩ := hu z hz
    show value (F (pt z)) ∈ _; rw [e]; exact hv
  have hd : DifferentiableOn ℂ (localCoord F) (points N.inside) := fun z hz => by
    obtain ⟨v, hv, e⟩ := hu z hz
    exact (h4.1.1.2.2.2.2 z ⟨z, h8 hz, rfl⟩ (by rw [e]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hi : InjOn (localCoord F) (points N.inside) := fun z hz y hy e => by
    obtain ⟨v, hv, e1⟩ := hu z hz
    obtain ⟨v', hv', e2⟩ := hu y hy
    have e3 : v = v' := by
      have : value (F (pt z)) = value (F (pt y)) := e
      rw [e1, e2] at this; exact this
    exact OnePoint.coe_injective (h4.1.1.2.2.1.injOn ⟨z, h8 hz, rfl⟩ ⟨y, h8 hy, rfl⟩ (e1.trans ((congrArg pt e3).trans e2.symm)))
  refine ⟨U, F, fun z => a z + ((-n : ℤ) : ℝ) * fullTurn, N, C, G, h1, h2, h3, h4, h5, lift_turn h6 _, h7, h8, ?_, h10⟩
  have e : f = shift (shift f (n * period k)) (((-n : ℤ) : ℝ) * period k) := by
    rw [N25_2Pin.shift_shift]; push_cast; rw [neg_mul, add_neg_cancel, N25_2Pin.shift_zero]
  rw [h9]
  nth_rw 2 [e]
  exact (coord_turn hd hi hm (h6.1.mono h8) k (-n) _).symm

/-- **The gate pair sees the shifted field too.** -/
theorem Match.turn {k : ℝ} {g : GatePair} {G : HField} {x r : ℝ} {f : Fld (hb x r)} {A : Curve} {t : ℝ} {φ : ℂ → ℂ} {α : ℂ → ℝ} {u v : ℝ} {ρ τ : ℝ → ℝ}
    (h : Match k g G x r f A t φ α u v ρ τ) (n : ℤ) :
    Match k g G x r (shift f (n * period k)) A t φ (fun z => α z + ((-n : ℤ) : ℝ) * fullTurn) u v ρ τ := by
  have hi : InjOn φ (points (hb x r)) := h.inj.mono hb_sub
  have hm : MapsTo φ (points (hb x r)) (points hWin) := fun z hz => h.maps (hb_sub hz)
  refine ⟨h.pos, h.cont, h.inj, h.diff, h.maps, lift_turn h.lift _, ?_, h.con, h.at_, h.bank, h.time, h.wall⟩
  have e := coord_turn h.diff hi hm h.lift.1 k (-n) (shift (shift G (g.β * chi k)) (n * period k))
  rw [N25_2Pin.shift_shift _ (n * period k)] at e
  have e2 : (n : ℝ) * period k + ((-n : ℤ) : ℝ) * period k = 0 := by push_cast; ring
  rw [e2, N25_2Pin.shift_zero] at e
  rw [e, h.field]
  exact (N21_2.pullAdd_shift_window h.diff hi hm (continuousOn_const.mul h.lift.1) _ _).symm

/-- **The height of the shifted field.** -/
theorem dfl_rd {p : ConeProfile} (hp : Fit p) (w : ℝ) : ∀ᵐ u ∂one p w, ∀ (s : Side) (j : ℕ), ∀ x ∈ Ioo ((j : ℝ) - 1) j, ∀ r, 0 < r → r < 1/2 →
    RdAt (shift (dfl p (u.1.W 0) u.2 s (hb x r)) (period (dual p.K))) (fun y => y) (fun _ => 0) x (lam (dual p.K) - gap p s j) := by
  filter_upwards [dfl_height hp w, one_ae_path hp (N56_1Fin.ae_W_zero (hK0 hp) (N72_3Fin.low hp) (x := 0) ⟨le_rfl, by positivity⟩)] with u h2 h3 s j x hx r hr hr2
  rw [h3]
  have hx' : x ∈ Ioo (((j : ℤ) : ℝ) - 1) ((j : ℤ) : ℝ) := by exact_mod_cast hx
  obtain ⟨δ, hδ, -, -, -, -, b5⟩ := (h2 s j x hx').small hr
  have hle : HB x δ ≤ hb x r := by rw [hb_eq]; exact N53_3Fin.Rd.HB_le (N53_3Fin.Rd.hb_mono hδ.2)
  have c2 : InjOn (crc w) (points (hb x r)) := (crc_inj_ball w x).mono fun z hz => by
    rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans hr2
  have c3 : MapsTo (crc w) (points (hb x r)) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact crc_H (mem_hb.1 hz).1
  rw [← N53_3Fin.Rd.restr (T := -u.2) hle (crc_diff w).differentiableOn c2 c3 (aff_cont p w s).continuousOn, hgt_gap hp] at b5
  have b6 := N62_8Fin.bv_shift (c := period (dual p.K)) b5
  refine ⟨δ, hδ.1, differentiableOn_id, fun _ _ _ _ e => e, fun z hz => hle (show z ∈ points (HB x δ) by rw [HB_pts]; exact hz), continuousOn_const, ?_⟩
  rw [N27_3Fin.pullAdd_self hle, N29_12Fin.restrict_shift hle]
  have e : lam (dual p.K) - gap p s j + 2 * π * chi (dual p.K) * ((-1 : ℤ) : ℝ) + period (dual p.K) = lam (dual p.K) - gap p s j := by
    unfold period; push_cast; ring
  rw [e] at b6
  exact b6

end IGBlueprint.Lib.N72_4Fin.Mg
