import IGBlueprint.Lib.N72_7FinCrtEnd

/-!
# Node 72.8, `GoMixed`: the walk of a corner

`Edge`: what is used of the bank `X` at a corner. The walk `R` runs from `0` along the wall to `-1` until the time `v₀`; then, until the time `w`, it is seen in the bank through the
chart of the corner, which has its corner at `0`. `edge_of`: a corner whose field passes the moved tests gives this.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Gmx

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin
open QuantumZipper (Hbar)

/-- **The walk of a corner.** -/
structure Edge (S : WalkTests) (k h : ℝ) (Φ : SphereMap) (X : Curve) (t : ℝ) (G G' : HField) (R : Curve) (v₀ w : ℝ) (κ : ℝ → ℝ) : Prop where
  mem : G' ∈ S (edgeSteps k h) edgePlan
  fld : G' = moveField hWin ((1 : ℝ) : ℂ) 0 G
  res : R = (Outward.result k (edgeSteps k h) edgePlan G').state.past
  simple : R.Simple
  half : halfChord R
  hv : v₀ ∈ Ioo (0 : ℝ) 1
  wall : R.part 0 v₀ = linePiece 0 (-1)
  hw : w ∈ Ioo v₀ 1
  cont : ContinuousOn κ (Icc v₀ w)
  mono : StrictMonoOn κ (Icc v₀ w)
  at_ : κ v₀ = t
  maps : MapsTo κ (Icc v₀ w) (Ioo 0 1)
  run : ∀ s ∈ Icc v₀ w, X.run (κ s) = pt (localCoord Φ (value (R.run s) + 1))
  disc : ∀ s ∈ Icc v₀ w, ‖value (R.run s) + 1‖ < 1
  off : ∀ s ∈ Ioc v₀ w, value (R.run s) + 1 ∈ H ∨ (value (R.run s) + 1).im = 0 ∧ (value (R.run s) + 1).re < 0

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {B : Curve} {t t₀ h : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G : HField}

/-- The walk is at the corner at the time `v₀`. -/
theorem Edge.corner {k : ℝ} {X R : Curve} {G' : HField} {v₀ w : ℝ} {κ : ℝ → ℝ} (E : Edge S k h Φ X t G G' R v₀ w κ) : R.run v₀ = realPt (-1) := by
  rw [← N60_4Fin.part_finish R 0 v₀, E.wall, line_finish]

/-- The walk is on the wall before. -/
theorem Edge.past {k : ℝ} {X R : Curve} {G' : HField} {v₀ w : ℝ} {κ : ℝ → ℝ} (E : Edge S k h Φ X t G G' R v₀ w κ) :
    (∀ y ∈ Icc (-1 : ℝ) 0, ∃ v ∈ Icc 0 v₀, R.run v = realPt y) ∧ ∀ v ∈ Icc 0 v₀, ∃ y ∈ Icc (-1 : ℝ) 0, R.run v = realPt y := by
  have e : R.run '' Icc 0 v₀ = realPt '' Icc (-1 : ℝ) 0 := by
    rw [← N15_1.trace_part R le_rfl E.hv.1.le E.hv.2.le, E.wall, N62_7Fin.Slit.line_trace, uIcc_of_ge (by norm_num)]
  constructor
  · intro y hy
    have : realPt y ∈ R.run '' Icc 0 v₀ := by rw [e]; exact mem_image_of_mem _ hy
    exact this
  · intro v hv
    have : R.run v ∈ realPt '' Icc (-1 : ℝ) 0 := by rw [← e]; exact mem_image_of_mem _ hv
    obtain ⟨y, hy, h⟩ := this
    exact ⟨y, hy, h.symm⟩

/-- **The walk of a corner exists.** -/
theorem edge_of (hC : Corner p (MovedTests S (dual p.K)) x B t t₀ Φ U a h G) (hBs : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ G' R v₀ w κ, Edge S (dual p.K) h Φ B t G G' R v₀ w κ := by
  obtain ⟨y0, ysub, G', hG', eG, Rs, Rh, eR⟩ := hC.mem.2 h rfl rfl
  set R := (Outward.result (dual p.K) (edgeSteps (dual p.K) h) edgePlan G').state.past with hR
  set Y := cornerWalk (dual p.K) h G with hY
  set τ : SphereMap := translate ((-1 : ℝ) : ℂ) with hτ
  have τc : Continuous τ := N30_2Trace.continuous_translate _
  have hf : ContinuousOn (Φ ∘ tr1) (closure half) := hC.cont.comp tr1_cont.continuousOn tr1_cl
  have τs : (Y.map τ).start = realPt (-1) := by
    rw [N53_2Fin.start_map_on τc.continuousOn, y0]
    show pt (0 + ((-1 : ℝ) : ℂ)) = pt _; rw [zero_add]
  have hj : (linePiece 0 (-1)).finish = (Y.map τ).start := by rw [τs, line_finish]
  obtain ⟨v₀, hv₀, s1, s2⟩ := N60_4Fin.join_split hj
  rw [← eR] at s1 s2
  have Rv : R.run v₀ = realPt (-1) := by rw [← N60_4Fin.part_finish R 0 v₀, s1, line_finish]
  have hv0 : 0 < v₀ := hv₀.1.lt_of_ne fun e => by
    rw [← e, show R.run 0 = pt 0 from Rh.1] at Rv
    have := real_inj (show realPt 0 = realPt (-1) from Rv); norm_num at this
  have hv1 : v₀ < 1 := hv₀.2.lt_of_ne fun e => by
    rw [e, show R.run 1 = pole from Rh.2.1] at Rv; exact OnePoint.infty_ne_coe _ Rv
  have Yf : (Y.map τ).finish = pole := by rw [← s2, N60_4Fin.part_finish]; exact Rh.2.1
  have hYne : Y.run 1 ≠ Y.run 0 := fun e => by
    have e1 : τ Y.finish = τ Y.start := congrArg τ e
    rw [← N63_6Fin.finish_mapK τc.continuousOn, ← N53_2Fin.start_map_on τc.continuousOn, Yf, τs] at e1
    exact OnePoint.infty_ne_coe _ e1
  obtain ⟨σ, hσ, hσO, r, hr, haway⟩ := hC.away
  -- the time of the end of the piece in the walk
  obtain ⟨γ₂, T₂⟩ := N72_5Fin.exists_tl (R := Y) (c := 0) (f := τ) ⟨le_rfl, zero_lt_one⟩ hYne τc.continuousOn (N5_2L.translate_injective _).injOn
  rw [part_all] at T₂
  obtain ⟨γ₁, T₁⟩ := N72_5Fin.exists_tl (R := R) (c := v₀) (f := id) ⟨hv0.le, hv1⟩ (by
    rw [show R.run 1 = pole from Rh.2.1, show R.run 0 = pt 0 from Rh.1]; exact OnePoint.infty_ne_coe _) continuousOn_id (injOn_id _)
  rw [s2, N1_1.map_id] at T₁
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ
  have g0 : 0 < γ₂ σ := by rw [← T₂.zero]; exact T₂.mono i0 hσI hσ.1
  have g1 : γ₂ σ < 1 := by rw [← T₂.one]; exact T₂.mono hσI i1 hσ.2
  have j0 : v₀ ∈ Icc v₀ 1 := ⟨le_rfl, hv1.le⟩
  have j1 : (1 : ℝ) ∈ Icc v₀ 1 := ⟨hv1.le, le_rfl⟩
  obtain ⟨w, hw, ew⟩ : ∃ w ∈ Icc v₀ 1, γ₁ w = γ₂ σ := by
    have := intermediate_value_Icc hv1.le T₁.cont
    rw [T₁.zero, T₁.one] at this
    exact this ⟨g0.le, g1.le⟩
  have w0 : v₀ < w := hw.1.lt_of_ne fun e => by rw [← e, T₁.zero] at ew; exact g0.ne ew
  have w1 : w < 1 := hw.2.lt_of_ne fun e => by rw [e, T₁.one] at ew; exact g1.ne ew.symm
  have piece : R.part v₀ w = (Y.part 0 σ).map τ := by
    have h1 := T₁.part v₀ j0 w hw
    have h2 := T₂.part 0 i0 σ hσI
    rw [T₁.zero, ew, N1_1.map_id] at h1
    rw [T₂.zero] at h2
    exact h1.symm.trans h2
  have Ysub : (Y.part 0 σ).trace ⊆ closure half := by
    rw [N15_1.trace_part Y le_rfl hσ.1.le hσ.2.le]
    rintro _ ⟨u, hu, rfl⟩; exact ysub ⟨u, ⟨hu.1, hu.2.trans hσ.2.le⟩, rfl⟩
  have eΦ : (Φ ∘ tr1) ∘ τ = Φ := funext fun y => congrArg Φ (tr1_back y)
  have e2 : (R.part v₀ w).map (Φ ∘ tr1) = B.part t r := by
    rw [piece, N67_1Fin.map_map' τc.continuousOn (hf.mono (by rintro _ ⟨y, hy, rfl⟩; exact N47_2Fin.Pie.tr_cl _ (Ysub hy))), eΦ]
    exact haway
  -- the clock
  have mI : ∀ v ∈ Icc v₀ w, v ∈ Ico (0 : ℝ) 1 := fun v hv => ⟨hv0.le.trans hv.1, hv.2.trans_lt w1⟩
  have mR : ∀ v ∈ Icc v₀ w, R.run v ∈ closure half := fun v hv => Rh.2.2 ⟨v, ⟨(mI v hv).1, (mI v hv).2.le⟩, rfl⟩
  have htrc : (R.part v₀ w).trace ⊆ closure half := by
    rw [N15_1.trace_part R hv0.le w0.le w1.le]; rintro _ ⟨v, hv, rfl⟩; exact mR v hv
  obtain ⟨-, κ, k1, k2, k3, k4, k5⟩ := N72_6Fin.Car.exists_clock Rs hBs hv0.le w0.le w1.le ht.1.le hr.1 hr.2.le (hf.mono htrc) e2
  have m0 : v₀ ∈ Icc v₀ w := ⟨le_rfl, w0.le⟩
  have m1 : w ∈ Icc v₀ w := ⟨w0.le, le_rfl⟩
  have κm : ∀ v ∈ Icc v₀ w, κ v ∈ Icc t r := fun v hv => ⟨by rw [← k3]; exact k2 m0 hv hv.1, by rw [← k4]; exact k2 hv m1 hv.2⟩
  have κs : StrictMonoOn κ (Icc v₀ w) := fun u hu v hv huv => by
    refine (k2 hu hv huv.le).lt_of_ne fun e1 => huv.ne ?_
    have e2 : Φ (tr1 (R.run u)) = Φ (tr1 (R.run v)) := by
      have h1 := k5 u hu; have h2 := k5 v hv
      rw [e1] at h1; exact h1.symm.trans h2
    have e3 := hC.inj (tr1_cl (mR u hu)) (tr1_cl (mR v hv)) e2
    exact Rs ⟨(mI u hu).1, (mI u hu).2.le⟩ ⟨(mI v hv).1, (mI v hv).2.le⟩ (N5_2L.translate_injective _ e3)
  have eR : ∀ v ∈ Icc v₀ w, R.run v = pt (value (R.run v)) := fun v hv => (N17_2Chart.pt_value (chord_fin Rs Rh (mI v hv))).symm
  have eT : ∀ v ∈ Icc v₀ w, tr1 (R.run v) = pt (value (R.run v) + 1) := fun v hv => by conv_lhs => rw [eR v hv, tr1_pt]
  have Xu : ∀ v ∈ Icc v₀ w, value (R.run v) + 1 ∈ Hbar := fun v hv => by
    have := chord_up Rs Rh (mI v hv)
    show 0 ≤ (value (R.run v) + 1).im
    rw [Complex.add_im, Complex.one_im, add_zero]; exact this
  -- a shorter piece
  obtain ⟨w', hw', hsm⟩ : ∃ w' ∈ Ioc v₀ w, ∀ v ∈ Icc v₀ w', ‖value (R.run v) + 1‖ < 1 := by
    have h1 : ContinuousAt (fun v => ‖value (R.run v) + 1‖) v₀ :=
      (((WindSwap.continuousAt_value (chord_fin Rs Rh (mI v₀ m0))).comp (N17_2Window.continuous_run R).continuousAt).add continuousAt_const).norm
    have h2 : ‖value (R.run v₀) + 1‖ < 1 := by
      rw [Rv]; show ‖((-1 : ℝ) : ℂ) + 1‖ < 1; norm_num
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (Iio_mem_nhds h2))
    have a1 := min_le_left (δ / 2) (w - v₀); have a2 := min_le_right (δ / 2) (w - v₀)
    have a3 : 0 < min (δ / 2) (w - v₀) := lt_min (half_pos hδ) (by linarith)
    refine ⟨v₀ + min (δ / 2) (w - v₀), ⟨by linarith, by linarith⟩, fun v hv => h3 ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]
  have sub : Icc v₀ w' ⊆ Icc v₀ w := Icc_subset_Icc le_rfl hw'.2
  refine ⟨G', R, v₀, w', κ, hG', eG, rfl, Rs, Rh, ⟨hv0, hv1⟩, s1, ⟨hw'.1, hw'.2.trans_lt w1⟩, k1.mono sub, κs.mono sub, k3,
    fun s hs => ⟨ht.1.trans_le (κm s (sub hs)).1, (κm s (sub hs)).2.trans_lt hr.2⟩, fun s hs => ?_, hsm, fun s hs => ?_⟩
  · rw [← hC.fin_pt (Xu s (sub hs)), ← eT s (sub hs)]; exact k5 s (sub hs)
  · have hsI := sub (Ioc_subset_Icc_self hs)
    rcases (show (0 : ℝ) ≤ (value (R.run s) + 1).im from Xu s hsI).eq_or_lt with hi | hi
    · refine Or.inr ⟨hi.symm, ?_⟩
      by_contra hn
      have h1 : (value (R.run s) + 1).re < 1 := (Complex.re_le_norm _).trans_lt (hsm s (Ioc_subset_Icc_self hs))
      have h2 : realPt ((value (R.run s) + 1).re - 1) ∈ R.run '' Icc 0 v₀ := by
        rw [← N15_1.trace_part R le_rfl hv0.le hv1.le, s1, N62_7Fin.Slit.line_trace, uIcc_of_ge (by norm_num)]
        exact mem_image_of_mem _ ⟨by linarith [not_lt.1 hn], by linarith⟩
      obtain ⟨u, hu, e1⟩ := h2
      have e3 : R.run s = realPt ((value (R.run s) + 1).re - 1) := by
        conv_lhs => rw [eR s hsI]
        refine congrArg pt (Complex.ext ?_ ?_)
        · rw [Complex.ofReal_re, Complex.add_re, Complex.one_re]; ring
        · rw [Complex.ofReal_im, hi, Complex.add_im, Complex.one_im, add_zero]
      have e4 := Rs ⟨hu.1, hu.2.trans hv1.le⟩ ⟨(mI s hsI).1, (mI s hsI).2.le⟩ (e1.trans e3.symm)
      linarith [hu.2, hs.1]
    · exact Or.inl hi

end IGBlueprint.Lib.N72_8Fin.Gmx
