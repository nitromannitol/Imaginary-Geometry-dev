import IGBlueprint.Lib.N69_2FinBnkPmv
import IGBlueprint.Lib.N69_2FinBnkLin

/-!
# Node 69.2, `GoStep`: the first copy near the right port

`RPort`: the index is at most `0`, and the real point `y > 0` of the first copy goes to the right port.
`port_order`: the points which go to the right bank are in `[0, y)`. **`right_inj`**: off these points and the left port the outward chart is injective.
**`near_corner`**: the reading of the right walk just after `y` is the weight of the corner. **`line_port`**: a segment after `y` goes to a segment after the landing point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_value Near)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N69_3Fin (toO)

variable {a : Arrival} {y : ℝ}

/-- The point `y` of the first copy goes to the right port. -/
structure RPort (a : Arrival) (y : ℝ) : Prop where
  slit : N62_7Fin.Slit a.stem a.z a.x a.port a.seam
  idx : a.index ≤ 0
  isFin : N69_2Fin.fin a 0 y
  img : imR a 0 y = a.port .right
  pos : 0 < y

namespace RPort

theorem mid (h : RPort a y) : a.port .left < a.seam ∧ a.seam < a.port .right := h.slit.mid
theorem gap (h : RPort a y) : gapV a 0 ≠ 0 := gap_ne h.slit.mid
theorem src : srcV a 0 = a.seam := ite_eq_left rfl

theorem neg (h : RPort a y) : 0 = a.index.natAbs ∨ gapV a 0 < 0 := by
  rcases h.idx.eq_or_lt with h1 | h1
  · exact Or.inl (by rw [h1]; rfl)
  · exact Or.inr ((gap_sign (i := 0) h.mid).1 h1)

/-- The points from the seam on are images. -/
theorem ok (h : RPort a y) {v : ℝ} (hv : a.seam ≤ v) : okV a 0 (v : ℂ) := by
  rw [ok_real, src]
  exact h.neg.imp id fun h1 => by linarith

theorem order (h : RPort a y) {s : ℝ} (hs : fin a 0 s) (hv : imR a 0 s ∈ Ico a.seam (a.port .right)) : s ∈ Ico 0 y := by
  have hg := h.gap
  have key : ∀ {v w : ℝ}, a.seam ≤ v → v < w → (miV a 0 v).re < (miV a 0 w).re := fun {v w} h1 h2 => mi_mono hg h2 (by
    rw [src]; exact h.neg.imp id fun h3 => mul_pos_of_neg_of_neg (by linarith) (by linarith))
  have e1 := (mi_im hg hs).2
  have h0 : fin a 0 0 := Or.inr (by simpa using hg)
  have e0 := (mi_im hg h0).2
  have ey := (mi_im hg h.isFin).2
  rw [imR_zero, src] at e0
  rw [h.img] at ey
  constructor
  · rcases hv.1.eq_or_lt with h1 | h1
    · rw [← h1, e0] at e1; exact e1.le
    · have := key le_rfl h1; rw [e0, e1] at this; exact this.le
  · have := key hv.1 hv.2; rwa [e1, ey] at this

/-- **The outward chart is injective** off the right bank and the left port. -/
theorem inj (h : RPort a y) : InjOn (toO a 0) {p | p ∈ closure half ∧ (∀ s ∈ Ico 0 y, p ≠ realPt s) ∧ Rm a 0 p ≠ realPt (a.port .left)} := by
  have hg := h.gap
  have hm : ∀ p ∈ {p | p ∈ closure half ∧ (∀ s ∈ Ico 0 y, p ≠ realPt s) ∧ Rm a 0 p ≠ realPt (a.port .left)},
      Rm a 0 p ∈ closure half \ realPt '' N62_7Fin.dropped a.seam (a.port .right) (a.port .left) := by
    rintro p ⟨h1, h2, h3⟩
    refine ⟨(Rm_mob hg).closed h1, ?_⟩
    rintro ⟨v, ⟨hv, hv'⟩ | hv, e⟩
    · rw [uIcc_of_le h.mid.2.le] at hv
      have hv2 : v < a.port .right := lt_of_le_of_ne hv.2 hv'
      have hok := h.ok hv.1
      obtain ⟨g1, g2⟩ := im_mi hg hok
      have e1 : Rm a 0 (pt (miV a 0 v)) = Rm a 0 p := (rm_mi hg hok).trans e
      refine h2 (miV a 0 v).re (h.order g1 (by rw [g2]; exact ⟨hv.1, hv2⟩)) ?_
      rw [← (Rm_mob hg).bij.1 e1, mi_real]; rfl
    · rw [mem_singleton_iff.1 hv] at e; exact h3 e.symm
  intro p hp q hq e
  exact (Rm_mob hg).bij.1 ((N62_7Fin.geomStep _ _ _ _ _ h.slit).2.2 .right .left (hm p hp) (hm q hq) e)

/-- The turns at the port. -/
theorem turn (h : RPort a y) : (turnN a 0 y : ℝ) = a.index := by
  have h1 : turnV a 0 = a.index := by unfold turnV; split_ifs <;> simp
  obtain ⟨-, -, hp, -⟩ := port_side h.slit (Nat.zero_le _) h.isFin h.img h.pos.ne'
  have h2 : turnN a 0 y = turnV a 0 := by
    unfold turnN
    rcases h.neg with h3 | h3
    · rw [ite_eq_left h3, add_zero]
    · by_cases h4 : 0 = a.index.natAbs
      · rw [ite_eq_left h4, add_zero]
      · have h5 := hp.resolve_left h4
        have h6 : gapV a 0 + y < 0 := by by_contra hn; nlinarith [not_lt.1 hn]
        rw [ite_eq_right h4, ite_eq_right (fun h => by linarith [h.2]), ite_eq_right (fun h => by linarith [h.1]), add_zero]
  rw [h2, h1]

/-- The real points of the outward chart after the port. -/
def out (a : Arrival) (s : ℝ) : ℝ := (hf a.stem ((imR a 0 s : ℝ) : ℂ)).re

theorem out_y (h : RPort a y) : toO a 0 (realPt y) = realPt a.x ∧ out a y = a.x := by
  have h1 : a.stem.hydroChart (realPt (a.port .right)) = realPt a.x := (h.slit.corner _).2 (Or.inr rfl)
  refine ⟨?_, ?_⟩
  · show a.stem.hydroChart (Rm a 0 (realPt y)) = _
    rw [Rm_real h.isFin, h.img, h1]
  · rw [h.slit.f_real] at h1
    unfold out
    rw [h.img, show hf a.stem ((a.port .right : ℝ) : ℂ) = ((a.x : ℝ) : ℂ) from OnePoint.coe_injective h1, Complex.ofReal_re]

theorem near (h : RPort a y) : ∃ δ > 0, ∀ s ∈ Ioo y (y + δ), fin a 0 s ∧ a.port .right < imR a 0 s ∧ turnN a 0 s = turnN a 0 y ∧ toO a 0 (realPt s) = realPt (out a s) ∧ a.x < out a s := by
  obtain ⟨-, -, hp, -⟩ := port_side h.slit (Nat.zero_le _) h.isFin h.img h.pos.ne'
  have hc : ContinuousAt (fun s : ℝ => gapV a 0 * (gapV a 0 + s)) y := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 y, 0 = a.index.natAbs ∨ 0 < gapV a 0 * (gapV a 0 + s) := by
    rcases hp with h1 | h1
    · exact Eventually.of_forall fun _ => Or.inl h1
    · exact (hc.eventually (lt_mem_nhds h1)).mono fun _ h => Or.inr h
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (turn_near h.isFin))
  rw [Real.ball_eq_Ioo] at h2
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨h3, h4⟩ := h2 s ⟨by linarith [hs.1], hs.2⟩
  have hf : fin a 0 s := h3.imp id fun h5 h6 => by rw [h6, add_neg_cancel, mul_zero] at h5; exact lt_irrefl _ h5
  have h5 : a.port .right < imR a 0 s := by
    rw [← h.img]
    refine im_mono h.gap hs.1 ?_
    by_cases h0 : 0 = a.index.natAbs
    · exact Or.inl h0
    · right
      have g1 := hp.resolve_left h0
      have g2 := h3.resolve_left h0
      refine pos_of_mul_pos_right (a := gapV a 0 ^ 2) ?_ (by positivity)
      calc (0:ℝ) < _ := mul_pos g1 g2
        _ = _ := by ring
  refine ⟨hf, h5, h4, ?_, h.slit.re_out.2 h5⟩
  show a.stem.hydroChart (Rm a 0 (realPt s)) = _
  rw [Rm_real hf, h.slit.f_real]
  exact congrArg pt (h.slit.out_real fun h6 => absurd h6.2 (not_le.2 h5)).2

theorem out_cont (h : RPort a y) {s : ℝ} (hs : 0 = a.index.natAbs ∨ gapV a 0 + s ≠ 0) : ContinuousAt (out a) s := by
  have h1 := h.slit.cont ((imR a 0 s : ℝ) : ℂ) (show (0 : ℝ) ≤ ((imR a 0 s : ℝ) : ℂ).im by simp)
  have h2 : Tendsto (fun s : ℝ => ((imR a 0 s : ℝ) : ℂ)) (𝓝 s) (𝓝[N59_2Fin.Hc] ((imR a 0 s : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.continuousAt.comp (im_cont hs)).tendsto, Eventually.of_forall fun s => show (0 : ℝ) ≤ ((imR a 0 s : ℝ) : ℂ).im by simp⟩
  exact Complex.continuous_re.continuousAt.comp (h1.tendsto.comp h2)

theorem fin_cont {s : ℝ} (h : fin a 0 s) : 0 = a.index.natAbs ∨ gapV a 0 + s ≠ 0 := h.imp id fun h h' => h (by linarith)

/-- **The reading of the right walk just after the port** is the weight of the corner. -/
theorem weight (h : RPort a y) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hθ : a.θ = Side.right.θ) {Q : ℝ → Prop} (hQ : Near (clean (stp a 0)) a.k Side.right.θ .right y Q) :
    Q (a.forwardWeight .right) := by
  have hsv : (stp a 0).valid := stp_valid h.slit hb h.gap
  obtain ⟨δ, hδ, h1⟩ := h.near
  have h2 : ∀ᶠ s in 𝓝 y, a.b.value (out a s) = a.b.value a.x := by
    have := h.out_cont (fin_cont h.isFin)
    have h3 := hb _ hx
    rw [← h.out_y.2] at h3 ⊢
    exact this.eventually h3
  have h4 : (((stp a 0).changes : Set ℝ) \ {y})ᶜ ∈ 𝓝 y := (((stp a 0).changes.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
  have hset : {x : ℝ | 0 < Side.right.sign * (x - y)} = Ioi y := by
    ext x; show 0 < (1:ℝ) * (x - y) ↔ y < x; constructor <;> intro h <;> linarith
  unfold Near at hQ
  rw [hset] at hQ
  obtain ⟨s, ⟨⟨g1, g2⟩, g3⟩, g4⟩ := ((hQ.and (nhdsWithin_le_nhds h2)).and (nhdsWithin_le_nhds h4)).and (Ioo_mem_nhdsGT (show y < y + δ by linarith)) |>.exists
  obtain ⟨k1, k2, k3, k4, -⟩ := h1 s g4
  have k5 : s ∉ (stp a 0).changes := fun h5 => g3 ⟨h5, g4.1.ne'⟩
  have k6 : (stp a 0).value s = a.b.value a.x - a.index * period a.k := by
    rw [stp_out h.gap k1 (fun h6 => absurd h6.2 (not_le.2 k2)) k4, g2, k3, h.turn]
  unfold Steps.reading at g1
  rw [clean_value hsv k5, k6] at g1
  have e : a.c + a.cornerShift .right = a.b.value a.x - a.index * period a.k + Side.right.θ * chi a.k := by
    show a.b.value a.x + a.θ * chi a.k + (-(1:ℝ) * lam a.k - (-lam a.k + a.index * period a.k)) = _
    rw [hθ]; ring
  unfold Arrival.forwardWeight
  rw [e, sub_eq_neg_add]
  exact g1

/-- **A segment after `y`** goes to a segment after the landing point. -/
theorem line (h : RPort a y) {y' : ℝ} (hy' : y < y') : ∃ y₂ ∈ Ioc y y', ∃ x₂, a.x < x₂ ∧ (linePiece y y₂).map (toO a 0) = linePiece a.x x₂ := by
  obtain ⟨δ, hδ, h1⟩ := h.near
  set y₂ := min y' (y + δ / 2) with hy₂
  have h2 : y < y₂ := lt_min hy' (by linarith)
  have h3 : y₂ < y + δ := (min_le_right _ _).trans_lt (by linarith)
  have hin : ∀ s ∈ Icc y y₂, toO a 0 (realPt s) = realPt (out a s) ∧ fin a 0 s ∧ a.port .right ≤ imR a 0 s := fun s hs => by
    rcases hs.1.eq_or_lt with e | e
    · rw [← e, h.out_y.1, h.out_y.2]; exact ⟨rfl, h.isFin, h.img.ge⟩
    · obtain ⟨k1, k2, -, k4, -⟩ := h1 s ⟨e, hs.2.trans_lt h3⟩; exact ⟨k4, k1, k2.le⟩
  have hc : ContinuousOn (out a) (Icc y y₂) := fun s hs => (h.out_cont (fin_cont (hin s hs).2.1)).continuousWithinAt
  have hi : InjOn (out a) (Icc y y₂) := fun s hs s' hs' e => by
    have hK : ∀ s ∈ Icc y y₂, realPt s ∈ {p | p ∈ closure half ∧ (∀ s ∈ Ico 0 y, p ≠ realPt s) ∧ Rm a 0 p ≠ realPt (a.port .left)} := fun s hs =>
      ⟨N7_3Fin.realPt_mem s, fun x hx e => absurd hx.2 (not_lt.2 (N43_3Fin.realPt_injective e ▸ hs.1)), fun e => by
        rw [Rm_real (hin s hs).2.1] at e
        have := (hin s hs).2.2
        rw [N43_3Fin.realPt_injective e] at this
        linarith [h.mid.1, h.mid.2]⟩
    exact N43_3Fin.realPt_injective (h.inj (hK s hs) (hK s' hs') (by rw [(hin s hs).1, (hin s' hs').1, e]))
  have hx₂ : a.x < out a y₂ := (h1 y₂ ⟨h2, h3⟩).2.2.2.2
  have hsm := ContinuousOn.strictMonoOn_of_injOn_Icc h2.le (by rw [h.out_y.2]; exact hx₂.le) hc hi
  set ξ : ℝ → ℝ := fun t => y + t * (y₂ - y) with hξ
  have hm : ∀ t ∈ Icc (0:ℝ) 1, ξ t ∈ Icc y y₂ := fun t ht => ⟨by simp only [hξ]; nlinarith [ht.1], by simp only [hξ]; nlinarith [ht.2]⟩
  have hlin : ContinuousOn (fun t => realPt (ξ t)) (Icc 0 1) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp_continuousOn (by fun_prop)
  have hsub : (fun t => realPt (ξ t)) '' Icc 0 1 ⊆ closure half := by rintro _ ⟨t, -, rfl⟩; exact N7_3Fin.realPt_mem _
  have x0 : ξ 0 = y := by simp [hξ]
  have x1 : ξ 1 = y₂ := by simp [hξ]
  refine ⟨y₂, ⟨h2, min_le_left _ _⟩, out a y₂, hx₂, ?_⟩
  refine (N47_2Fin.map_ofFun hlin ((N69_3Fin.toO_cont h.slit h.gap).mono hsub)).trans ?_
  refine (N1_2.ofFun_congr (g := fun t => realPt (out a (ξ t))) fun t ht => (hin _ (hm t ht)).1).trans ?_
  have h4 := N69_3Fin.mono_line (s := .right) (ξ := fun t => out a (ξ t)) (hc.comp (by fun_prop) hm) (fun t ht t' ht' h5 => by
    show (1:ℝ) * _ ≤ (1:ℝ) * _
    have := hsm.monotoneOn (hm t ht) (hm t' ht') (show ξ t ≤ ξ t' by simp only [hξ]; nlinarith)
    linarith) (by simp only [x0, x1, h.out_y.2]; exact hx₂.ne)
  simp only [x0, x1, h.out_y.2] at h4
  exact h4

end RPort

end IGBlueprint.Lib.N69_2Fin
