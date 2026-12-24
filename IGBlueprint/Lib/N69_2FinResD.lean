import IGBlueprint.Lib.N69_2FinResC
import IGBlueprint.Lib.N69_2FinResA
import IGBlueprint.Lib.N69_2FinTieB
import IGBlueprint.Lib.N62_6FinQCWgt
import IGBlueprint.Lib.N69_4FinPth

/-!
# Node 69.2: the marked continuation, seen from the chosen corner

`single_near`: the data of the marked continuation next to the corner. `field_eq`: its field is the field of the walk in the slit chart.
`real_go`: two walks along the real line with the same start agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_1Fin (realAt realAt_of realAt_mono real_line)
open IGBlueprint.Lib.N59_2Fin (hf)
open QuantumZipper (Hbar)

variable {a : Arrival}

/-! ### The weights -/

theorem single_near (S : Slit a.stem a.z a.x a.port a.seam) (hk : flowing a.k) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) :
    ((a.singleData a.chosen).word a.k 0 0).cum .left 0 = 0 ∧
      ((a.singleData a.chosen).word a.k 0 0).cum .right 0 = a.forwardWeight a.chosen := by
  have hl := N4_3.lam_pos hk.1
  have hv : (a.singleData a.chosen).valid := N62_7Fin.viewed_valid (N62_7Fin.slit_valid S hb) _ _
  have h0 : a.chosen.sign * a.cornerShift a.chosen = a.tilt 0 := by
    rw [N62_6Fin.QC.shift_eq, N62_6Fin.QC.tilt_cast (Nat.zero_le _)]; simp
  have hd : a.singleData a.chosen = (a.viewedData a.chosen).withHeight (a.tilt 0) := by unfold Arrival.singleData; rw [h0]
  have hn : N62_7Fin.nearEnd a < 0 := by
    have hm := S.mid
    unfold N62_7Fin.nearEnd
    cases a.chosen
    · show (-1:ℝ) * (a.seam - a.port .left) < 0; linarith [hm.1]
    · show (1:ℝ) * (a.seam - a.port .right) < 0; linarith [hm.2]
  constructor
  · have h1 := N5_2Fin.cum_left_lim (k := a.k) hk.1 hv 0 0 le_rfl
    have h2 : N5_2Fin.limL (a.singleData a.chosen).value 0 = -lam a.k := N5_2Fin.limL_eq (by
      have := (N62_7Fin.viewed_value S (Nat.zero_le _)).1
      filter_upwards [Ioo_mem_nhdsLT hn] with t ht
      rw [hd, this t ht]; simp)
    rw [neg_zero, zero_add, h2, zero_mul, add_zero] at h1
    have : lam a.k * ((a.singleData a.chosen).word a.k 0 0).cum .left 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hl.ne'
  · have h1 := N5_2Fin.cum_right_lim (k := a.k) hk.1 hv 0 0 le_rfl
    have h2 := N62_6Fin.QC.weight_eq (a := a) (Nat.zero_le _)
    have h3 := N5_2Fin.limR_eq (N62_6Fin.QC.out_near S hb hx (a.tilt 0)).1
    rw [← hd] at h3
    rw [zero_add, h3, zero_mul, add_zero] at h1
    simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero] at h2
    rw [h2, ← h1, mul_div_cancel_left₀ _ hl.ne']; ring

/-! ### The field -/

theorem port_field (S : Slit a.stem a.z a.x a.port a.seam) (σ : Side) :
    coordField hWin (fun v => hf a.stem (a.port σ + v)) (fun v => a.stem.hydroArg (a.port σ + v)) (chi a.k) a.angleField =
      moveField hWin (a.port σ : ℂ) 0 a.unzipped := by
  have hA := (N63_6Fin.slit_lift S).1.1
  have hN := N63_6Fin.slit_near S
  have hup : MapsTo (hf a.stem) H H := fun v hv => (S.ext_sub_H (S.bij.mapsTo hv)).1
  have hU : MapsTo (fun v : ℂ => v + (a.port σ : ℂ)) H H := fun v hv => by
    show 0 < (v + (a.port σ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hv
  have h2 := N42_1Fin.Conf.pullAdd_comp (a := fun z => -chi a.k * a.stem.hydroArg z) (b := fun _ => (0 : ℝ)) ⟨hN.diff, hN.inj, hup⟩
    ⟨by fun_prop, fun _ _ _ _ h => add_right_cancel h, hU⟩ (continuousOn_const.mul hA) continuousOn_const a.angleField
  refine Eq.trans ?_ h2.symm
  exact N42_1Fin.pullAdd_congr (fun z _ => by simp only [Function.comp_apply]; rw [add_comm]) (fun z _ => by simp only [add_zero]; rw [add_comm z]) _

/-- **The field of the marked continuation is the field of the walk in the slit chart**; on the left it is reflected. -/
theorem field_eq (S : Slit a.stem a.z a.x a.port a.seam) {φ : ℝ}
    (h : a.chosen.opp.sign * lam a.k - φ = arriveHeight a.k a.index a.chosen - a.θ * chi a.k) :
    let G := coordField hWin (fun v => hf a.stem (a.port a.chosen + v)) (fun v => a.stem.hydroArg (a.port a.chosen + v)) (chi a.k) (shift a.h φ)
    sngU a a.unzipped = a.chosen.select (N43_3Fin.flip G) G := by
  intro G
  have hP := (port_tip S a.chosen).plate
  have hcs : ∀ (g : HField) (c : ℝ), coordField hWin (fun v => hf a.stem (a.port a.chosen + v)) (fun v => a.stem.hydroArg (a.port a.chosen + v)) (chi a.k) (shift g c) =
      shift (coordField hWin (fun v => hf a.stem (a.port a.chosen + v)) (fun v => a.stem.hydroArg (a.port a.chosen + v)) (chi a.k) g) c := fun g c =>
    N21_2.pullAdd_shift_window (U := hWin) hP.hol hP.inj hP.up (continuousOn_const.mul hP.lift.1) g c
  have e1 : G = shift (moveField hWin (a.port a.chosen : ℂ) 0 a.unzipped) (a.cornerShift a.chosen) := by
    rw [← port_field S, ← hcs]
    show coordField hWin _ _ _ (shift a.h φ) = coordField hWin _ _ _ (shift (shift a.h (a.θ * chi a.k)) _)
    rw [N25_2Pin.shift_shift]
    congr 2
    unfold Arrival.cornerShift
    cases hc : a.chosen <;> rw [hc] at h <;> simp only [Side.opp, Side.sign] at h ⊢ <;> linarith
  unfold sngU N62_5Fin.viewOf
  rw [e1]
  cases hc : a.chosen
  · show shift (N43_3Fin.flip _) (-1 * _) = N43_3Fin.flip (shift _ _)
    rw [N63_6Fin.flip_shift, neg_one_mul]
  · show shift (moveField hWin (a.port .right : ℂ) 0 a.unzipped) (1 * _) = shift _ _
    rw [one_mul]

/-! ### Walks along the line -/

theorem line_go {D : Curve} (hD : D.Simple) (h0 : D.start = pt 0) (hsub : D.trace ⊆ closure half) (ht : ∀ p ∈ D.trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ x)
    {F : SphereMap} (hF : ContinuousOn F (closure half)) (hi : InjOn F (realPt '' Ici 0)) {g : ℝ → ℝ} {σ : Side} (hg : ∀ t, 0 ≤ t → F (realPt t) = realPt (g t))
    (gs : ∀ t, 0 < t → 0 < σ.sign * (g t - g 0)) (gc : ContinuousOn g (Ici 0)) {y' : ℝ} (hy' : 0 < σ.sign * (y' - g 0)) :
    ∃ x, 0 < σ.sign * (x - g 0) ∧ 0 ≤ σ.sign * (y' - x) ∧ (linePiece (g 0) x).Prefix (D.map F) := by
  have hr0 : realPt 0 = pt 0 := by unfold realPt; rw [Complex.ofReal_zero]
  have hz : D.run 0 = realPt 0 := by rw [hr0]; exact h0
  have hc := N17_2Window.continuous_run D
  have gi : InjOn g (Ici 0) := fun t ht t' ht' e => by
    have := hi ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ (by rw [hg t ht, hg t' ht', e])
    exact N43_3Fin.realPt_injective this
  obtain ⟨τ₁, hτ₁, h1⟩ : ∃ τ₁ ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc 0 τ₁, D.run u ≠ pole := by
    have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), D.run u ≠ pole :=
      hc.continuousAt.eventually_ne (by rw [hz]; exact OnePoint.coe_ne_infty _)
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    refine ⟨min (ε / 2) 1, ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩, fun u hu => h3 u ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2.trans (min_le_left _ _)]
  have h2 : ∀ u ∈ Icc 0 τ₁, ∃ x, D.run u = realPt x ∧ 0 ≤ Side.right.sign * x := fun u hu => by
    obtain ⟨x, hx, hx'⟩ := (ht _ ⟨u, ⟨hu.1, hu.2.trans hτ₁.2⟩, rfl⟩).resolve_left (h1 u hu)
    exact ⟨x, hx, by show 0 ≤ (1:ℝ) * x; rwa [one_mul]⟩
  have hm := realAt_mono hD hz hτ₁ h2
  have hrc : ContinuousOn (realAt D) (Icc 0 τ₁) := N59_1Fin.realAt_cont fun u hu => (h2 u hu).imp fun _ h => h.1
  have hr : ∀ u ∈ Icc 0 τ₁, D.run u = realPt (realAt D u) ∧ 0 ≤ realAt D u := fun u hu => by
    obtain ⟨x, hx, hx'⟩ := h2 u hu
    rw [realAt_of hx]; exact ⟨hx, by have h3 : 0 ≤ (1:ℝ) * x := hx'; rwa [one_mul] at h3⟩
  have hra : realAt D 0 = 0 := realAt_of hz
  -- a time close to the start
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ ∈ Ioc 0 τ₁, 0 ≤ σ.sign * (y' - g (realAt D τ)) := by
    have h3 : ContinuousOn (fun u => σ.sign * (y' - g (realAt D u))) (Icc 0 τ₁) :=
      continuousOn_const.mul (continuousOn_const.sub (gc.comp hrc fun u hu => (hr u hu).2))
    have h4 := (h3 0 ⟨le_rfl, hτ₁.1.le⟩).tendsto.eventually (lt_mem_nhds (a := 0) (by simp only [hra]; exact hy'))
    have h5 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < σ.sign * (y' - g (realAt D u)) :=
      (h4.filter_mono (nhdsWithin_mono 0 Ioc_subset_Icc_self)).filter_mono (by rw [nhdsWithin_Ioc_eq_nhdsGT hτ₁.1])
    obtain ⟨τ, h6, h7⟩ := (h5.and (Ioc_mem_nhdsGT hτ₁.1)).exists
    exact ⟨τ, h7, h6.le⟩
  set e := realAt D τ with he
  have hsubI : Icc 0 τ ⊆ Icc 0 τ₁ := Icc_subset_Icc_right hτ.2
  have he0 : 0 < e := by
    have := hm ⟨le_rfl, hτ₁.1.le⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
    simp only [hra, Side.sign] at this; linarith
  have hτ1 : τ ≤ 1 := hτ.2.trans hτ₁.2
  have h3 : D.part 0 τ = linePiece 0 e := by
    have := real_line hD le_rfl hτ.1 hτ1 (fun u hu => (h2 u (hsubI hu)).imp fun _ h => h.1) (hm.mono hsubI)
    rwa [hra] at this
  have h4 := N69_4Fin.map_prefix (hF.mono hsub) ⟨hτ.1.le, hτ1⟩
  rw [h3] at h4
  have h5 : (linePiece 0 e).trace = realPt '' Icc 0 e := by rw [Slit.line_trace, uIcc_of_le he0.le]
  have h6 : (linePiece 0 e).trace ⊆ closure half := by
    rw [h5]; rintro _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x
  have h7 : (linePiece 0 e).trace ⊆ realPt '' Ici 0 := by rw [h5]; exact image_mono fun x hx => hx.1
  have h8 := gs e he0
  have hgc := gc.mono (Icc_subset_Ici_self : Icc 0 e ⊆ Ici 0)
  have h9 : g '' Icc 0 e = uIcc (g 0) (g e) := by
    have hsm : StrictMonoOn (fun t => σ.sign * g t) (Icc 0 e) := by
      refine ContinuousOn.strictMonoOn_of_injOn_Icc he0.le (by rw [mul_sub] at h8; linarith) (continuousOn_const.mul hgc) fun u hu v hv huv => ?_
      exact gi hu.1 hv.1 (mul_left_cancel₀ (N7_3Fin.sign_ne σ) huv)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have a1 := hsm.monotoneOn ⟨le_rfl, he0.le⟩ hu hu.1
      have a2 := hsm.monotoneOn hu ⟨he0.le, le_rfl⟩ hu.2
      rw [mem_uIcc]
      cases σ <;> simp only [Side.sign] at a1 a2
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    · have := intermediate_value_uIcc (a := 0) (b := e) (f := g) (by rwa [uIcc_of_le he0.le])
      rwa [uIcc_of_le he0.le] at this
  have hne : g 0 ≠ g e := fun h => by rw [h, sub_self, mul_zero] at h8; exact lt_irrefl _ h8
  obtain ⟨l1, l2⟩ := N59_1Fin.line_simple hne
  have key : (linePiece 0 e).map F = linePiece (g 0) (g e) := by
    refine N44_1Fin.BacAux.simple_same (N7_4Fin.simple_map' (N59_1Fin.line_simple he0.ne).1 (hF.mono h6) (hi.mono h7)) l1 ?_ ?_
    · rw [N19_2.trace_map_eq h6 hF, h5, Slit.line_trace, ← h9, image_image, image_image]
      exact image_congr fun t ht => hg t ht.1
    · rw [N6_4Fin.start_map_on h6 hF, (N59_1Fin.line_simple he0.ne).2, hg 0 le_rfl, l2]
  exact ⟨g e, h8, hτ', key ▸ h4⟩

end IGBlueprint.Lib.N69_2Fin
