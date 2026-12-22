import IGBlueprint.Lib.N30_4FinSMe
import IGBlueprint.Lib.N30_4FinOwSDefs
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# Node 30.4, `OwnGraph`: the continuation of one ray, modulo the period

`Cont p e k s`: in every small cap at the tip of the ray `e` at the time `s`, the next piece is the cap graph of each field which
agrees with the field of the chart modulo the period and has the right height on the bank interval. The ray and the field `k` are
centred at the seed. `Cont` only depends on the past of the ray up to a later time, on the ray up to full turns, and on the field
near the tip up to the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinOwG
open IGBlueprint IGBlueprint.Lib N22_1Fin N30_4Fin N30_4FinSMe PlaneTurn

/-- A piece `r` in the cap of an opening is the cap graph of each field which agrees with `F` modulo `per` and has the heights. -/
def Op (q per w v ρ : ℝ) (z : ℂ) (R x : ℝ) (F : Fld (hCap (2*R))) (r : Radial) : Prop :=
  ∀ a : Fld (hCap (2*R)), reduceField per a = reduceField per F → (before w v ρ z R x).reads q a →
    (before w v ρ z R x).cut r = capGraph q ((before w v ρ z R x).word, R, ⟨hCap (2*R), a⟩)

/-- The next piece in the cap of radius `R` is a cap graph modulo the period. -/
def Cg (p : Seed) (e : PlaneRay) {W : Window} (k : Fld W) (s R : ℝ) : Prop :=
  Op p.q p.r (-e.U s) (-e.V s) p.ρ (tz e s) R (tx e p s R) (e.capField p s R 0 0 k) (e.inward s)

/-- The same in all small caps. -/
def Cont (p : Seed) (e : PlaneRay) {W : Window} (k : Fld W) (s : ℝ) : Prop :=
  ∀ᶠ j in atTop, Cg p e k s (rad j)

variable {p : Seed} {e : PlaneRay} {s R : ℝ} {W W' B : Window}

theorem op_red {q per w v ρ : ℝ} {z : ℂ} {x : ℝ} {F F' : Fld (hCap (2*R))} {r : Radial}
    (h : reduceField per F = reduceField per F') : Op q per w v ρ z R x F r ↔ Op q per w v ρ z R x F' r := by
  unfold Op; rw [h]

theorem cg_iff {k : Fld W} : Cg p e k s R ↔ ∀ a : Fld (hCap (2*R)),
    reduceField p.r a = reduceField p.r (e.capField p s R 0 0 k) → (e.tipChart p s R).reads p.q a →
    (e.tipChart p s R).cut (e.inward s) = capGraph p.q ((e.tipChart p s R).word, R, ⟨hCap (2*R), a⟩) := Iff.rfl

/-! ### The field -/

theorem red_cap (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hR : 0 < R) (hR' : 8 * R < 1) (hm : Maps p B 0 R e s)
    {h h' : Fld B} (he : reduceField p.r h = reduceField p.r h') :
    reduceField p.r (e.capField p s R 0 0 h) = reduceField p.r (e.capField p s R 0 0 h') := by
  obtain ⟨h1, h2, -, h4⟩ := capMap_chart hf p hR hR' 0 0
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 he
  refine N25_2Pin.reduce_eq_iff.2 ⟨j, ?_⟩
  have h5 := pullAdd_shift h1 h2 (fun u hu => hm u hu) h4 (j * p.r) 0 (g' := fun u => 0 * p.σ +
    (e.tipChart p s R).correction p.q p.b u - e.chartTerm p s (e.capMap p s R u)) (fun u _ => (sub_zero _).symm) h
  rw [sub_zero, ← hj] at h5
  exact h5

/-- Only the field near the tip counts, up to the period. -/
theorem cg_field (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hR : 0 < R) (hR' : 8 * R < 1) (hm : Maps p B 0 R e s)
    (hB : B ≤ W) (hB' : B ≤ W') {k : Fld W} {k' : Fld W'}
    (he : reduceField p.r (restrictField B k) = reduceField p.r (restrictField B k')) : Cg p e k s R ↔ Cg p e k' s R := by
  refine op_red ?_
  rw [capField_restrict hf p hR hR' hB 0 0 hm k, capField_restrict hf p hR hR' hB' 0 0 hm k', red_cap hf hR hR' hm he]

theorem cont_field (hr : Rr e s) (hs : e.η s ∈ points B) (hB : B ≤ W) (hB' : B ≤ W') {k : Fld W} {k' : Fld W'}
    (he : reduceField p.r (restrictField B k) = reduceField p.r (restrictField B k')) : Cont p e k s ↔ Cont p e k' s := by
  refine eventually_congr ?_
  filter_upwards [ev_maps (z := 0) hr p (by rw [add_zero]; exact hs), ev_eight] with j h1 h2
  exact cg_field hr.tip.1 (rad_pos j) h2 h1 hB hB' he

/-- The field moved to the seed. -/
theorem capField_move {U : Window} {z : ℂ} {θ : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hR : 0 < R)
    (hR' : 8 * R < 1) (hm : Maps p (around U z) 0 R e s) (hV : ∀ w ∈ points (around U z), w + z ∈ points U) (h : Fld U) :
    e.capField p s R z θ h = e.capField p s R 0 0 (moveField (around U z) z (θ * p.σ) h) := by
  obtain ⟨h1, h2, -, h4⟩ := capMap_chart hf p hR hR' 0 0
  have h5 := N4_6FieldCompose.pullAdd_comp (U := U) (f := fun w => w + z) (a := fun _ => θ * p.σ)
    (differentiableOn_id.add_const z) (fun a _ b _ h => add_right_cancel h) hV continuousOn_const h1 h2
    (fun u hu => hm u hu) h4 h
  unfold PlaneRay.capField moveField
  refine Eq.trans ?_ h5.symm
  refine congrArg₂ (fun f g => pullAdd (hCap (2 * R)) f g h) ?_ ?_
  · funext w; show _ = e.capMap p s R w + 0 + z; rw [add_zero]
  · funext w; ring

/-! ### The ray -/

/-- Two rays with the same past up to the exit from the cap. -/
theorem cg_past {a b : PlaneRay} (ha : Rr a s) (hb : Rr b s) (hR : 0 < R) (hR' : 8 * R < 1)
    (h : SamePast a b (s + (a.tipChart p s R).time (a.inward s))) (k : Fld W) : Cg p a k s R ↔ Cg p b k s R := by
  have h1 := h.mono (le_add_of_nonneg_right (NNReal.coe_nonneg ((a.tipChart p s R).time (a.inward s))))
  have hU : a.U s = b.U s := h1.U (mem_Iic.2 le_rfl)
  have hX : a.X s = b.X s := h1.X (mem_Iic.2 le_rfl)
  have hV : a.V s = b.V s := by unfold PlaneRay.V; rw [hU, hX]
  have hz : tz a s = tz b s := by unfold tz; rw [hU, hV]
  have hx : tx a p s R = tx b p s R := by unfold tx; rw [tipChart_congr h1 p R]
  have hc : (before (-b.U s) (-b.V s) p.ρ (tz b s) R (tx b p s R)).cut (b.inward s) =
      (before (-a.U s) (-a.V s) p.ρ (tz a s) R (tx a p s R)).cut (a.inward s) := (cut_congr ha hb p hR hR' h).2
  rw [hU, hV, hz, hx] at hc
  unfold Cg Op
  rw [(capField_congr h1 p R 0 0 k).2, hU, hV, hz, hx, hc]

theorem cont_past {a b : PlaneRay} {T : ℝ} (ha : Rr a s) (hb : Rr b s) (hg : a.geometricTo T) (hT : s < T)
    (h : SamePast a b T) (k : Fld W) : Cont p a k s ↔ Cont p b k s := by
  refine eventually_congr ?_
  filter_upwards [ev_time ha hg hT p (sub_pos.2 hT), ev_eight] with j h1 h2
  exact cg_past ha hb (rad_pos j) h2 (h.mono (by linarith)) k

theorem rr_turn (hr : Rr e s) (n : ℤ) : Rr (e.addIndex n) s := by
  refine ⟨⟨⟨hr.cont.1.1.add continuous_const, hr.cont.1.2⟩, hr.cont.2⟩, hr.lim, hr.X_mem, ⟨hr.tip.1, ?_⟩, ?_⟩
  · rw [N26_1Fin.w_addIndex]; exact hr.tip.2
  · rw [N26_1Fin.inward_addIndex]; exact hr.valid

theorem op_turn {q per w v ρ : ℝ} {z : ℂ} {x : ℝ} {F : Fld (hCap (2*R))} {r : Radial} :
    Op q per (w - 2 * π) (v - 2 * π) ρ z R x F r ↔ Op q per w v ρ z R x F r := by
  have hc : (after w v ρ z R x).cut r = (before w v ρ z R x).cut r := by
    unfold Opening.cut Opening.time; rw [inv_turn]
  unfold Op
  refine forall₂_congr fun a _ => ?_
  rw [reads_turn, hc, word_turn]

/-- One full turn. -/
theorem cg_turn_one (hr : Rr e s) (hv : (e.tipChart p s R).valid) (hm : Maps p W 0 R e s) (k : Fld W) :
    Cg p (e.addIndex 1) k s R ↔ Cg p e k s R := by
  have hR : 0 < R := hv.2.1
  have hR' : 8 * R < 1 := by have := hv.2.2.1; rwa [show (e.tipChart p s R).z.im = 1 from tz_im e s] at this
  obtain ⟨w, v, z₀, x, h1, h2⟩ := tipChart_turn e p s R
  have hv' := hv
  rw [h1] at hv'
  have hmap : ∀ u, e.capMap p s R u = localCoord (e.inv s) ((before w v p.ρ z₀ R x).f u) := fun u => by
    unfold PlaneRay.capMap; rw [h1]; rfl
  have hf := capField_turn hr.tip.1 p 0 k (z := 0) hv' fun u hu => by
    rw [← hmap]; exact hm u (mem_hCap.2 hu)
  have h3 : (e.addIndex 1).capField p s R 0 0 (shift k p.r) = e.capField p s R 0 0 k := by
    unfold PlaneRay.capField PlaneRay.capMap
    rw [h1, h2]; exact hf
  have h4 : reduceField p.r ((e.addIndex 1).capField p s R 0 0 k) = reduceField p.r (e.capField p s R 0 0 k) := by
    rw [← h3]
    refine red_cap (rr_turn hr 1).tip.1 hR hR' (fun u hu => ?_) (N25_2Pin.reduce_eq_iff.2 ⟨1, by rw [Int.cast_one, one_mul]⟩)
    have h5 : (e.addIndex 1).capMap p s R u = e.capMap p s R u := by
      rw [hmap]; unfold PlaneRay.capMap; rw [h2, f_turn]; rfl
    rw [h5]; exact hm u hu
  have hU : -(e.addIndex 1).U s = -e.U s - 2 * π := by
    show -(e.U s + ((1 : ℤ) : ℝ) * fullTurn) = _
    unfold fullTurn; push_cast; ring
  have hV : -(e.addIndex 1).V s = -e.V s - 2 * π := by
    show -(e.U s + ((1 : ℤ) : ℝ) * fullTurn + e.X s) = -(e.U s + e.X s) - _
    unfold fullTurn; push_cast; ring
  have hz : tz (e.addIndex 1) s = tz e s := by unfold tz; rw [hU, hV, cis_sub_two_pi, cis_sub_two_pi]
  have hx : tx (e.addIndex 1) p s R = tx e p s R := by
    show (if fullTurn - e.X s < ((e.addIndex 1).tipChart p s R).pivot then _ else _) = _
    rw [tx_eq, h2, h1, pivot_turn]
  unfold Cg
  rw [op_red h4, hU, hV, hz, hx, N26_1Fin.inward_addIndex, op_turn]

theorem cont_turn (hp : p.good) (hr : Rr e s) (hs : e.η s ∈ points W) (n : ℤ) (k : Fld W) :
    Cont p (e.addIndex n) k s ↔ Cont p e k s := by
  have key : ∀ i : ℤ, Cont p (e.addIndex (i + 1)) k s ↔ Cont p (e.addIndex i) k s := fun i => by
    have hr' := rr_turn hr i
    refine eventually_congr ?_
    filter_upwards [ev_valid hp hr'.X_mem, ev_maps (z := 0) hr' p (B := W) (by rw [add_zero]; exact hs)] with j h1 h2
    have := cg_turn_one hr' h1.1 h2 k
    rwa [N25_1Fin.addIndex_addIndex] at this
  induction n using Int.induction_on with
  | zero => rw [N26_1Fin.addIndex_zero]
  | succ i ih => exact (key _).trans ih
  | pred i ih => exact ((key _).symm.trans (by rw [sub_add_cancel])).trans ih

end IGBlueprint.Lib.N30_4FinOwG
