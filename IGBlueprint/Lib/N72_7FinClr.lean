import IGBlueprint.Lib.N72_5FinWlk
import IGBlueprint.Lib.N72_6FinReaDefs

/-!
# Node 72.7: the walks of 72.5 are clear

`Clear` (72.6) is `Passes` with the clause that near the piece the domain of the walk has no boundary but the real line. `fc_front`: the chart of a slit frame sends the real
points of its window to the real line. `exists_amb`: the open set of the walk meets the closed half-plane only in the window. `Pic.clear`: so the sides of the bands of 72.5 are
pieces of clear walks. `lateClear`: at a dense set of times before the full fusion. The proof of `Pic.clear` is that of `N72_5Fin.Pic.tested`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate NNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N47_2Fin (slitField)
open IGBlueprint.Lib.N72_6Fin (Clear)

theorem real_front (y : ℝ) : realPt y ∈ frontier half := by
  rw [N69_2Fin.frontier_iff (N9_8.realPt_mem_closure_half y)]
  rintro ⟨z, hz, e⟩
  have h : z = (y : ℂ) := OnePoint.coe_injective e
  rw [h] at hz
  have h2 : 0 < ((y : ℂ)).im := hz
  simp at h2

/-- **The real points of the window go to the real line.** -/
theorem fc_front {R : ℝ} {ℓ : ℂ → ℂ} (h : Slt R ℓ) (x : ℝ) {y : ℝ} (hy : ‖zt x y‖ < 1) : fc ℓ x (realPt y) ∈ frontier half := by
  have h0 : (0 : ℝ) ≤ (y : ℂ).im := by simp
  have h1 : zt x y = (((zt x y).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [zt_real hy])
  have hs : |(zt x y).re| < R := ((Complex.abs_re_le_norm _).trans_lt hy).trans h.one
  have h2 := h.real _ hs
  rw [← h1] at h2
  have h3 : ℓ (zt x y) = ((ℓ (zt x y)).im : ℂ) * Complex.I := Complex.ext (by simp [h2]) (by simp)
  have h4 : ℓ (zt x y) ≠ 0 := h.ne_zero (mem_ball_zero_iff.2 hy) (zt_ne h0)
  have h5 : ((ℓ (zt x y)).im : ℂ) ≠ 0 := fun e => h4 (by rw [h3, e, zero_mul])
  have h6 : fc ℓ x (realPt y) = realPt (-1 / (ℓ (zt x y)).im) := by
    refine (h.fc_pt x h0 hy).trans (congrArg pt ?_)
    conv_lhs => rw [h3]
    push_cast; field_simp
  rw [h6]; exact real_front _

/-- An open set of the sphere which cuts the window of the walk from the half-plane, and from the closed half-plane its closed part. -/
theorem exists_amb (n : ℕ) (x : ℝ) : ∃ O : Region, IsOpen O ∧ onSphere (Vw n x) = O ∩ half ∧
    ∀ y ∈ closure half, y ∈ O ↔ ‖mE (fr x y)‖ < (2 * rn n + 1) / 3 := by
  have h1 : ContinuousOn (fun y => mE (fr x y)) (closure half) := mE_cont.comp (turn_fr x).cont.continuousOn (turn_fr x).maps'
  obtain ⟨O, hO, h2⟩ := continuousOn_iff'.1 h1 (ball 0 ((2 * rn n + 1) / 3)) isOpen_ball
  have h3 : ∀ y ∈ closure half, y ∈ O ↔ ‖mE (fr x y)‖ < (2 * rn n + 1) / 3 := fun y hy => by
    have h4 := Set.ext_iff.1 h2 y
    rw [mem_inter_iff, and_iff_left hy, mem_inter_iff, and_iff_left hy, mem_preimage, mem_ball_zero_iff] at h4
    exact h4.symm
  refine ⟨O, hO, ?_, h3⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [points_Vw] at hz
    have hh : pt z ∈ half := ⟨z, hz.1, rfl⟩
    exact ⟨(h3 _ (subset_closure hh)).2 hz.2, hh⟩
  · rintro ⟨hy, z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [points_Vw]
    exact ⟨hz, (h3 _ (subset_closure ⟨z, hz, rfl⟩)).1 hy⟩

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {t : ℝ≥0} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ}
  {g : HField} {d : Candidate} {σ : ℝ}

/-- **The clause of `Clear` for the walks of 72.5**: `f = fc (el e l n) d.x`, `O` as in `exists_amb n d.x`. -/
theorem clear_clause (h : Frm p e l M c n) (x₀ : ℝ) {O : Region} (hO : ∀ y ∈ closure half, y ∈ O ↔ ‖mE (fr x₀ y)‖ < (2 * rn n + 1) / 3) :
    ∀ y : ℝ, realPt y ∈ O → fc (el e l n) x₀ (realPt y) ∈ frontier half := fun y hy => by
  refine fc_front h.slt x₀ ?_
  have h1 := (hO _ (N9_8.realPt_mem_closure_half y)).1 hy
  have h2 : zt x₀ y = mE (fr x₀ (realPt y)) := by
    show mE (exchange (pt ((y : ℂ) + x₀))) = mE (exchange (translate (x₀ : ℂ) (pt y)))
    rw [N59_2Fin.translate_pt]
  rw [h2]
  have := (rn_mem n).2
  linarith

/-- **The sides are pieces of clear walks.** -/
theorem Pic.clear (h : N72_5Fin.Pic p S x t e l M c n a b g d σ) (s : Side) : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo r 1, Clear p S x (s.θ+π) (upW p e l M c n g d s) r v := by
  intro r hr
  have hF := h.frm
  have hs := hF.slt
  have hd := h.chd
  have hK : 4 < p.K := hF.good.1
  set v := vw p e l M c n with hv
  obtain ⟨A, hA, hA1, hA2, hA3⟩ := hs.exists_turn
  obtain ⟨q₀, γ, hT, e1, e2⟩ := h.side s
  have hst := h.stay s hT.mem e2
  have hleg : N72_2Fin.Ch.Leg d v := ⟨hF.legal, hd.e⟩
  have hhalf : halfChord (lc d p.K v g s) := ⟨hd.beg s, hd.fin s, hd.sub s⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Icc q₀ 1, γ q = r := by
    have := intermediate_value_Icc hT.mem.2.le hT.cont
    rw [hT.zero, hT.one] at this
    exact this ⟨hr.1.le, hr.2.le⟩
  have hq1 : q < 1 := hq.2.lt_of_ne fun h1 => by rw [h1, hT.one] at hr; exact lt_irrefl _ hr.2
  obtain ⟨w, hw⟩ := exists_between hq1
  have hwI : w ∈ Icc q₀ 1 := ⟨hq.1.trans hw.1.le, hw.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc q₀ 1 := ⟨hT.mem.2.le, le_rfl⟩
  refine ⟨γ w, ⟨hT.mono hq hwI hw.1, by rw [← hT.one]; exact hT.mono hwI h1I hw.2⟩, ?_⟩
  obtain ⟨O, hO, hO1, hO2⟩ := exists_amb n d.x
  have hn := (rn_mem n).2
  refine ⟨Lc (el e l n) '' half, fc (el e l n) d.x, fun y => A (zt d.x y, zt d.x y), bs d p.K v, N72_5Fin.lp d s, O, Vw n d.x, slitField d p.K g,
    hs.fc_chart d.x, image_subset_iff.2 hs.mapsO, hs.cone_inj.mono (image_mono subset_closure), hs.fc_lift d.x hA hA1, bs_valid d p.K v,
    lp_valid hd.val s, lp_permits hK hleg hd.val s, fun y hy u hf _ => ?_, fun y u hf hm => (hF.hgt hd.e hf).1 hm, clear_clause hF d.x hO2, hO, hO1, hd.tst s,
    h.field_eq hA hA1 hA3, d.plan.length, by simp [N72_5Fin.lp], fun i hi => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := (hF.hgt hd.e hf).2 hy
    obtain ⟨k3, k4⟩ := Slt.fc_edge d.x hA hA3 k1
    refine ⟨k4, ?_⟩
    rw [k2]
    show _ = _ - _ * A (zt d.x y, zt d.x y)
    rw [k3]; ring
  · have h3 : i = foreverTurn s.θ s := by
      unfold N72_5Fin.lp at hi; rw [List.drop_left] at hi; exact List.mem_singleton.1 hi
    rw [h3]; show s.θ = s.θ + π - π; ring
  · have h3 : (N72_5Fin.lp d s).take d.plan.length = d.plan := by unfold N72_5Fin.lp; exact List.take_left
    simp only [h3]
    refine ⟨q₀, ⟨hT.mem.1, hT.mem.2.le⟩, q, hq, w, ⟨hw.1.le, hw.2.le⟩, e1, ?_, (hT.part q hq w ⟨hw.1.le, hw.2.le⟩).symm, ?_⟩
    · show ((lc d p.K v g s).part q w).trace ⊆ O
      rw [N15_1.trace_part _ (hT.mem.1.trans hq.1) hw.1.le hw.2.le]
      rintro _ ⟨o, ho, rfl⟩
      exact (hO2 _ (hd.sub s ⟨o, ⟨(hT.mem.1.trans hq.1).trans ho.1, ho.2.trans hw.2.le⟩, rfl⟩)).2
        ((hst o ⟨hq.1.trans ho.1, ho.2.trans hw.2.le⟩).trans (by linarith))
    · exact secants hs (hd.smp s) hhalf hT (fun o ho => (hst o ho).trans (rn_mem n).2) hA hA1 hA2 q ⟨hq.1, hq1⟩ w ⟨hw.1, hw.2.le⟩

/-- `N72_5Fin.Late` with clear walks. -/
def LateC (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop :=
  ∀ s t : ℝ≥0, s < t → t ≤ N72_3Fin.T p x.1 → ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt x.1 v X ∧ W.encloses X ∧
    ∀ i : Side, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo r 1, Clear p S x (i.θ+π) (W i) r b

/-- **`N72_5Fin.walkStep` with clear walks.** -/
theorem lateClear (h42 : N72_2Fin.Open42_2L) : ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p, LateC p S x := fun p hp S hS => by
  filter_upwards [pic_ae h42 hp hS] with x hx s t hst ht
  obtain ⟨v, hv, e, l, M, c, n, a, b, g, d, σ, h⟩ := hx.2 s t hst ht
  exact ⟨v, hv, _, _, h.liftAt, h.enc, Pic.clear h⟩

end IGBlueprint.Lib.N72_7Fin
