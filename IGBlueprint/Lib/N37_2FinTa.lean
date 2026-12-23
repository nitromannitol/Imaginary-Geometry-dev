import IGBlueprint.Lib.N37_2FinCho
import IGBlueprint.Lib.N30_4FinOwG
import IGBlueprint.Lib.N30_4FinOwHTip

/-!
# Node 37.2: the next piece at a tip off the mark, modulo the period

`Cq`: each field which agrees with the field at the tip modulo the period and has the right heights reads the next piece as the cap
graph without forces, and it vanishes at the bank after subtraction of the mean without forces. `Cn`: the same in all small caps
which do not meet the mark. The dependence on the field (`cn_field`), on the past (`cn_past`) and on full turns (`cn_turn`). The
proofs are those of `N30_4FinOwGA` for the graph property alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N30_4Fin N30_4FinSMe PlaneTurn N30_4FinOwG

/-- The mark is far from a cap of radius `3R`. -/
def Fs (w v ρ R : ℝ) : Prop := 4 * R ≤ |Lo w v ρ|

theorem Fs.fr {w v ρ R : ℝ} (hR : 0 < R) (h : Fs w v ρ R) : Fr w v ρ R := Or.inr (by unfold Fs at h; linarith)

theorem fs_cis {w v w' v' ρ R : ℝ} (hw : cis w = cis w') (hv : cis v = cis v') : Fs w v ρ R ↔ Fs w' v' ρ R := by
  unfold Fs; rw [lo_cis hw hv]

def Oa (q per w v ρ : ℝ) (z : ℂ) (R x : ℝ) (F : Fld (hCap (2*R))) (r : Radial) : Prop :=
  ∀ a : Fld (hCap (2*R)), reduceField per a = reduceField per F → (before w v ρ z R x).reads q a →
    (before w v ρ z R x).cut r = capGraph q (.bare, R, ⟨hCap (2*R), a⟩) ∧ Nice (2 * R) (cen q (2 * R) a)

def Cq (p : Seed) (e : PlaneRay) {W : Window} (k : Fld W) (s R : ℝ) : Prop :=
  Oa p.q p.r (-e.U s) (-e.V s) p.ρ (tz e s) R (tx e p s R) (e.capField p s R 0 0 k) (e.inward s)

def Cn (p : Seed) (e : PlaneRay) {W : Window} (k : Fld W) (s : ℝ) : Prop :=
  ∀ᶠ j in atTop, Fs (-e.U s) (-e.V s) p.ρ (rad j) → Cq p e k s (rad j)

variable {p : Seed} {e : PlaneRay} {s R : ℝ} {W W' B : Window}

theorem oa_red {q per w v ρ : ℝ} {z : ℂ} {x : ℝ} {F F' : Fld (hCap (2*R))} {r : Radial}
    (h : reduceField per F = reduceField per F') : Oa q per w v ρ z R x F r ↔ Oa q per w v ρ z R x F' r := by
  unfold Oa; rw [h]

theorem cq_iff {k : Fld W} : Cq p e k s R ↔ ∀ a : Fld (hCap (2*R)),
    reduceField p.r a = reduceField p.r (e.capField p s R 0 0 k) → (e.tipChart p s R).reads p.q a →
    (e.tipChart p s R).cut (e.inward s) = capGraph p.q (.bare, R, ⟨hCap (2*R), a⟩) ∧ Nice (2 * R) (cen p.q (2 * R) a) := Iff.rfl

theorem cq_field (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hR : 0 < R) (hR' : 8 * R < 1) (hm : Maps p B 0 R e s)
    (hB : B ≤ W) (hB' : B ≤ W') {k : Fld W} {k' : Fld W'}
    (he : reduceField p.r (restrictField B k) = reduceField p.r (restrictField B k')) : Cq p e k s R ↔ Cq p e k' s R := by
  refine oa_red ?_
  rw [capField_restrict hf p hR hR' hB 0 0 hm k, capField_restrict hf p hR hR' hB' 0 0 hm k', red_cap hf hR hR' hm he]

theorem cn_field (hr : Rr e s) (hs : e.η s ∈ points B) (hB : B ≤ W) (hB' : B ≤ W') {k : Fld W} {k' : Fld W'}
    (he : reduceField p.r (restrictField B k) = reduceField p.r (restrictField B k')) : Cn p e k s ↔ Cn p e k' s := by
  refine eventually_congr ?_
  filter_upwards [ev_maps (z := 0) hr p (by rw [add_zero]; exact hs), ev_eight] with j h1 h2
  exact imp_congr_right fun _ => cq_field hr.tip.1 (rad_pos j) h2 h1 hB hB' he

theorem cq_past {a b : PlaneRay} (ha : Rr a s) (hb : Rr b s) (hR : 0 < R) (hR' : 8 * R < 1)
    (h : SamePast a b (s + (a.tipChart p s R).time (a.inward s))) (k : Fld W) : Cq p a k s R ↔ Cq p b k s R := by
  have h1 := h.mono (le_add_of_nonneg_right (NNReal.coe_nonneg ((a.tipChart p s R).time (a.inward s))))
  have hU : a.U s = b.U s := h1.U (mem_Iic.2 le_rfl)
  have hX : a.X s = b.X s := h1.X (mem_Iic.2 le_rfl)
  have hV : a.V s = b.V s := by unfold PlaneRay.V; rw [hU, hX]
  have hz : tz a s = tz b s := by unfold tz; rw [hU, hV]
  have hx : tx a p s R = tx b p s R := by unfold tx; rw [tipChart_congr h1 p R]
  have hc : (before (-b.U s) (-b.V s) p.ρ (tz b s) R (tx b p s R)).cut (b.inward s) =
      (before (-a.U s) (-a.V s) p.ρ (tz a s) R (tx a p s R)).cut (a.inward s) := (cut_congr ha hb p hR hR' h).2
  rw [hU, hV, hz, hx] at hc
  unfold Cq Oa
  rw [(capField_congr h1 p R 0 0 k).2, hU, hV, hz, hx, hc]

theorem cn_past {a b : PlaneRay} {T : ℝ} (ha : Rr a s) (hb : Rr b s) (hg : a.geometricTo T) (hT : s < T)
    (h : SamePast a b T) (k : Fld W) : Cn p a k s ↔ Cn p b k s := by
  refine eventually_congr ?_
  have hU : a.U s = b.U s := h.U (mem_Iic.2 hT.le)
  have hX : a.X s = b.X s := h.X (mem_Iic.2 hT.le)
  have hV : a.V s = b.V s := by unfold PlaneRay.V; rw [hU, hX]
  filter_upwards [ev_time ha hg hT p (sub_pos.2 hT), ev_eight] with j h1 h2
  rw [hU, hV]
  exact imp_congr_right fun _ => cq_past ha hb (rad_pos j) h2 (h.mono (by linarith)) k

theorem oa_turn {q per w v ρ : ℝ} {z : ℂ} {x : ℝ} {F : Fld (hCap (2*R))} {r : Radial} :
    Oa q per (w - 2 * π) (v - 2 * π) ρ z R x F r ↔ Oa q per w v ρ z R x F r := by
  have hc : (after w v ρ z R x).cut r = (before w v ρ z R x).cut r := by
    unfold Opening.cut Opening.time; rw [inv_turn]
  unfold Oa
  refine forall₂_congr fun a _ => ?_
  rw [reads_turn, hc]

/-- One full turn. -/
theorem cq_turn_one (hr : Rr e s) (hv : (e.tipChart p s R).valid) (hm : Maps p W 0 R e s) (k : Fld W) :
    Cq p (e.addIndex 1) k s R ↔ Cq p e k s R := by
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
  unfold Cq
  rw [oa_red h4, hU, hV, hz, hx, N26_1Fin.inward_addIndex, oa_turn]

/-- The property at one radius does not depend on full turns. -/
theorem cq_turn (hp : p.good) (hr : Rr e s) (hR : 0 < R) (hR' : 8 * R < 1) (hF : Fr (-e.U s) (-e.V s) p.ρ R)
    (hm : Maps p W 0 R e s) (n : ℤ) (k : Fld W) : Cq p (e.addIndex n) k s R ↔ Cq p e k s R := by
  have key : ∀ i : ℤ, Cq p (e.addIndex (i + 1)) k s R ↔ Cq p (e.addIndex i) k s R := fun i => by
    have hr' := rr_turn hr i
    have hv := valid_far hp hr'.X_mem hR hR' ((fr_cis (cis_turn e s i).1 (cis_turn e s i).2).2 hF)
    have hm' : Maps p W 0 R (e.addIndex i) s := fun u hu => by rw [N30_4Fin.capMap_addIndex]; exact hm u hu
    have := cq_turn_one hr' hv.1 hm' k
    rwa [N25_1Fin.addIndex_addIndex] at this
  induction n using Int.induction_on with
  | zero => rw [N26_1Fin.addIndex_zero]
  | succ i ih => exact (key _).trans ih
  | pred i ih => exact ((key _).symm.trans (by rw [sub_add_cancel])).trans ih

theorem cn_turn (hp : p.good) (hr : Rr e s) (hs : e.η s ∈ points W) (n : ℤ) (k : Fld W) :
    Cn p (e.addIndex n) k s ↔ Cn p e k s := by
  refine eventually_congr ?_
  filter_upwards [ev_eight, ev_maps (z := 0) hr p (B := W) (by rw [add_zero]; exact hs)] with j h1 h2
  rw [fs_cis (cis_turn e s n).1 (cis_turn e s n).2]
  exact imp_congr_right fun h => cq_turn hp hr (rad_pos j) h1 (h.fr (rad_pos j)) h2 n k

/-! ### The Borel set -/

theorem cq_int {k : Fld W} : Cq p e k s R ↔ ∀ n : ℤ,
    (e.tipChart p s R).reads p.q (shift (e.capField p s R 0 0 k) (n * p.r)) →
      (e.tipChart p s R).cut (e.inward s) = capGraph p.q (.bare, R, ⟨hCap (2 * R), shift (e.capField p s R 0 0 k) (n * p.r)⟩) ∧
        Nice (2 * R) (cen p.q (2 * R) (shift (e.capField p s R 0 0 k) (n * p.r))) := by
  rw [cq_iff]
  constructor
  · intro h n
    exact h _ (N25_2Pin.reduce_eq_iff.2 ⟨n, rfl⟩).symm
  · intro h a ha
    obtain ⟨n, hn⟩ := N25_2Pin.reduce_eq_iff.1 ha.symm
    rw [hn]; exact h n

theorem measurableSet_cq {Ω : Type} [MeasurableSpace Ω] {e : Ω → PlaneRay} {s : Ω → ℝ} (hG : Measurable (capGraph p.q))
    (he : Measurable e) (hs : Measurable s) (hr : ∀ ω, Rr (e ω) (s ω)) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) {B : Window}
    (hm : ∀ ω, Maps p B 0 R (e ω) (s ω)) (hf : ∀ ω, Fr (-(e ω).U (s ω)) (-(e ω).V (s ω)) p.ρ R)
    {h : Ω → Fld B} (hh : Measurable h) : MeasurableSet {ω | Cq p (e ω) (h ω) (s ω) R} := by
  obtain ⟨hU, hX⟩ := measurable_angles he hs hr
  have h1 : Measurable fun ω => (e ω).capField p (s ω) R 0 0 (h ω) :=
    measurable_pair (F := fun k ω => (e ω).capField p (s ω) R 0 0 k) (measurable_capField p he hs hr hR hR' 0 0 hm) hh
  have h2 : ∀ n : ℤ, Measurable fun ω => shift ((e ω).capField p (s ω) R 0 0 (h ω)) (n * p.r) := fun n =>
    (N25_2.measurable_add_fld _).comp h1
  simp only [cq_int, ofPred_forall]
  refine MeasurableSet.iInter fun n => ?_
  have h3 : Measurable fun ω => ((.bare, R,
      ⟨hCap (2 * R), shift ((e ω).capField p (s ω) R 0 0 (h ω)) (n * p.r)⟩) : Word × ℝ × Patch) :=
    measurable_const.prodMk (measurable_const.prodMk ((N5_3Fin.measurable_mkPatch (hCap (2 * R))).comp (h2 n)))
  exact (measurableSet_reads hU hX hR hf (h2 n)).imp ((measurableSet_eq_fun (measurable_cut p he hs hr hR hR') (hG.comp h3)).inter
    (((measurable_cen p.q (2 * R)).comp (h2 n)) (measurableSet_nice (2 * R))))

theorem exists_cq (hG : Measurable (capGraph p.q)) (B : Window) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) :
    ∃ S : Set (PlaneRay × Fld B × ℝ), MeasurableSet S ∧ ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s → Maps p B 0 R e s →
      Fr (-e.U s) (-e.V s) p.ρ R → ((e, h, s) ∈ S ↔ Cq p e h s R) := by
  have h := measurableSet_cq (Ω := {x : PlaneRay × Fld B × ℝ // Rr x.1 x.2.2 ∧ Maps p B 0 R x.1 x.2.2 ∧
      Fr (-x.1.U x.2.2) (-x.1.V x.2.2) p.ρ R})
    (e := fun ω => ω.1.1) (s := fun ω => ω.1.2.2) hG (measurable_fst.comp measurable_subtype_coe)
    ((measurable_snd.comp measurable_snd).comp measurable_subtype_coe) (fun ω => ω.2.1) hR hR' (fun ω => ω.2.2.1)
    (fun ω => ω.2.2.2) (h := fun ω => ω.1.2.1) ((measurable_fst.comp measurable_snd).comp measurable_subtype_coe)
  obtain ⟨S, hS, hSe⟩ := h
  exact ⟨S, hS, fun e h s h4 h5 h6 => Set.ext_iff.1 hSe ⟨(e, h, s), h4, h5, h6⟩⟩

end IGBlueprint.Lib.N37_2Fin
