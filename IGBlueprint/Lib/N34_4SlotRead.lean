import IGBlueprint.Lib.N34_4SlotCut
import IGBlueprint.Lib.N27_4_ActiveRead

/-!
# Node 34.4: the field of a slot record is the field of the active stage
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_4 IGBlueprint.N27_4HeldCut IGBlueprint.N27_4CapBoundary
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv logDerivFwd)
open Sec2.Assembly Exist.Param12

theorem pairLift_congr {U : Set ℂ} {f g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift U f L)
    (he : EqOn f g U) : PairLift U g L := by
  refine ⟨h.1, fun z hz w hw hne => ?_⟩
  rw [← he hz, ← he hw]
  exact h.2 z hz w hw hne

/-- The field of a valid slot record, read through the cap chart, is the active field of the
stage after the cut read through the chart at the landing. -/
theorem slot_active_read {k β θ θ' : ℝ} {e : Side} {W₀ : Window} {M : Set ℂ} {c₁ c₂ : Curve}
    {F : ℂ → ℂ} {R : RecordCap} {w : Fld W₀}
    (hF : SlotCap F M c₁ c₂ R.old R.incoming)
    (hR : R.valid e (boundaryPassage k θ c₁) (boundaryPassage k θ' c₂))
    (hE : EqOn F R.chart.f (closure (halfDisk 2))) (hMW : M ⊆ points W₀)
    {Q_q : Stage} {P f₀ : ℂ → ℂ} {X : ℝ → ℝ} {φ_y : ℝ → ℝ≥0} {t₀ : ℝ} {S : Set ℂ}
    (h : HeldCut e.opp.sign Q_q P f₀ M S (fun u => value (c₁.run u))
      (fun u => value (c₂.run u)) X φ_y R.old t₀ R.incoming)
    {G : ℂ → ℂ} (c : CapChart h M F G)
    {α : ℂ → ℝ} (ha : Lift (Metric.ball 0 4) G α) (ha0 : α 0 = 0)
    {Φ_qInv : ℂ → ℂ} {α_q : ℂ → ℝ} {h_q : HField}
    {U_q : Set ℂ} {a₀ : ℂ → ℝ} {h_B : HField}
    (hw_eq : shift w (β * chi k) = coordField W₀ f₀ a₀ (chi k) h_B)
    (hhq_eq : ∀ (V : Window) (ψ : ℂ → ℂ) (α : ℂ → ℝ),
      MapsTo ψ (points V) H → MapsTo (Φ_qInv ∘ ψ) (points V) U_q →
      DifferentiableOn ℂ ψ (points V) → InjOn ψ (points V) → ContinuousOn α (points V) →
      coordField V ψ α (chi k) h_q =
        coordField V (Φ_qInv ∘ ψ) (fun z => α_q (ψ z) + α z) (chi k) h_B)
    (hΦqInv_spec : ∀ ζ ∈ H, Φ_qInv ζ ∈ U_q)
    (hΦqInv_d : DifferentiableOn ℂ Φ_qInv H) (hΦqInv_l : Lift H Φ_qInv α_q)
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_inj : InjOn f₀ H) (hf₀_H : MapsTo f₀ H H)
    (hf₀_l : Lift H f₀ a₀) (hWH : points W₀ ⊆ H) (hP : EqOn P Φ_qInv H)
    (hang : CutAngle Q_q P f₀ α_q a₀ (fun u => value (c₂.run u)) φ_y t₀
      (boundaryPassage k θ' c₂).arg)
    (Wd : Word) :
    let L := Launch.mk Wd (pt ∘ G ∘ value) α
    coordField (N6_3Nest.semiNest 1).middle.inside R.chart.f R.arg (chi k) (shift w (β * chi k)) =
      L.localField (N6_3Nest.semiNest 1) k (Q_q.active k h_q (φ_y R.incoming)) := by
  intro L
  obtain ⟨hVr, hwl, -, -, -, ⟨x, y, hreal, hcalv⟩, -, -, -, -, -⟩ := hR
  have h24 : halfDisk 2 ⊆ halfDisk 4 := fun z hz =>
    ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have h2H : halfDisk 2 ⊆ H := inter_subset_left
  have hop : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hcl2 : closure (halfDisk 2) = closedHalf 2 := closure_halfDisk_eq two_pos
  have hcl4 : closure (halfDisk 2) ⊆ shoreDisk 4 := by
    rw [hcl2]; exact closedHalf_subset (by norm_num)
  have hEqX : EqOn (extH F) R.chart.f (closure (halfDisk 2)) := fun z hz => by
    rw [hF.extH_eq (hcl4 hz)]; exact hE hz
  have hEqF : EqOn (extH F) F (halfDisk 2) := fun z hz =>
    hF.extH_eq (hcl4 (subset_closure hz))
  have hFd : DifferentiableOn ℂ F (halfDisk 2) := hF.diff.mono h24
  have hFi : InjOn F (halfDisk 2) :=
    hF.inj.mono (h24.trans subset_closure)
  have hEd : DifferentiableOn ℂ (extH F) (halfDisk 2) := hFd.congr hEqF
  have hEqVX : EqOn R.chart.f (extH F) (halfDisk 2) := fun z hz =>
    (hEqX (subset_closure hz)).symm
  have hwl1 : Lift (halfDisk 2) R.chart.f R.arg := by rw [← hVr]; exact hwl.1
  have hEl : Lift (halfDisk 2) (extH F) R.arg := by
    refine ⟨hwl1.1, fun z hz => ?_⟩
    rw [← (hEqVX.deriv hop) hz]
    exact hwl1.2 z hz
  have hTd : ∀ z ∈ halfDisk 2, Tendsto (R.chart.turn z) (𝓝[≠] z) (𝓝 (R.arg z)) := fun z hz =>
    hwl.2 z (by rw [hVr]; exact hz)
  obtain ⟨-, -, -, -, hTV, -, -, -, hy0, -, hback⟩ := hreal
  have hT : PairLift (closure (halfDisk 2)) (extH F) R.chart.turn := by
    rw [hVr] at hTV
    exact pairLift_congr hTV fun z hz => (hEqX hz).symm
  have hcal : ∀ᶠ v in 𝓝[<] R.incoming, ∀ z : ℝ, z ∈ Icc (-1 : ℝ) 1 →
      e.opp.sign * z < 0 → extH F z = value (c₂.run v) →
      (boundaryPassage k θ' c₂).arg v R.incoming - R.chart.turn z 0 = e.select 0 Real.pi := by
    have hnorm : ∀ᶠ v in 𝓝[<] R.incoming, |y v| < 1 := by
      have h1 := hy0.abs
      rw [abs_zero] at h1
      exact h1.eventually_lt_const one_pos
    filter_upwards [hcalv, hback, hnorm] with v h1 h2 h3 z hz _ hzv
    have hmem : ∀ t : ℝ, |t| ≤ 1 → (t : ℂ) ∈ closedHalf 2 := fun t ht => by
      refine ⟨by simp, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact ht.trans one_le_two
    have hzc : (z : ℂ) ∈ closure (halfDisk 2) := by rw [hcl2]; exact hmem z (abs_le.2 hz)
    have hyc : (y v : ℂ) ∈ closure (halfDisk 2) := by rw [hcl2]; exact hmem _ h3.le
    have h4 : closure (halfDisk 2) ⊆ closure (halfDisk 4) := closure_mono h24
    have h5 : F (y v : ℂ) = F (z : ℂ) := by
      rw [hE hyc, h2.2, ← hF.extH_eq (hcl4 hzc), hzv]
      rfl
    have h6 : (y v : ℂ) = z := hF.inj (h4 hyc) (h4 hzc) h5
    rw [← h6]
    exact h1
  obtain ⟨V, hVdef⟩ : ∃ V : Window, V = (N6_3Nest.semiNest 1).middle.inside := ⟨_, rfl⟩
  have hVcap : V = hCap 2 := by
    rw [hVdef]
    change hCap (2 * 1) = hCap 2
    rw [mul_one]
  have hpts : points V = halfDisk 2 := by
    rw [hVcap]; exact hop.interior_eq
  have hFobs : MapsTo F (halfDisk 2) (points W₀) := fun z hz =>
    hMW (c.sub (c.maps (h24 hz)))
  have hGl : Lift (halfDisk 3) G α :=
    ⟨ha.1.mono (inter_subset_right.trans (ball_subset_ball (by norm_num))), fun z hz =>
      ha.2 z (ball_subset_ball (by norm_num) hz.2)⟩
  have hG0 : Tendsto α (𝓝[halfDisk 3] 0) (𝓝 0) := by
    have h1 := (ha.1.continuousAt (isOpen_ball.mem_nhds
      (mem_ball_self (by norm_num : (0:ℝ) < 4)))).tendsto
    rw [ha0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hPd : DifferentiableOn ℂ P H := hΦqInv_d.congr hP
  have hκ : e.select 0 Real.pi = (1 - e.opp.sign) / 2 * Real.pi := by
    cases e <;> simp [Side.select, Side.opp, Side.sign] <;> ring
  have hangle := c.angle_eq (α := α_q) (a₀ := a₀) (αE := R.arg) (aG := α)
    (T := R.chart.turn) (A := (boundaryPassage k θ' c₂).arg)
    (κ := e.select 0 Real.pi) hf₀_d hPd hEd hEl hT hTd hGl hG0 hang hκ hcal
  have hW := h.driver_cont
  have hW0 := h.driver_zero
  have hτ : (0 : ℝ) ≤ (φ_y (R.incoming) : ℝ) := (φ_y (R.incoming)).coe_nonneg
  have hchart := N37_3.isConformal_lchart (W := Q_q.toDrive.realDriver) hW hW0 hτ
  obtain ⟨U, hUdef⟩ : ∃ U : ℂ → ℂ, U = Q_q.unzip (φ_y (R.incoming)) := ⟨_, rfl⟩
  have hUfwd : U = fwdMapInv Q_q.toDrive.realDriver (φ_y (R.incoming)) := hUdef
  have hUd : DifferentiableOn ℂ U H := by rw [hUfwd]; exact hchart.1
  have hUH : MapsTo U H H := by rw [hUfwd]; exact hchart.2.1
  have hUi : InjOn U H := by rw [hUfwd]; exact hchart.injOn
  obtain ⟨Lg, hLgdef⟩ : ∃ Lg : ℂ → ℝ, Lg = fun z =>
      (logDerivFwd Q_q.toDrive.realDriver (φ_y (R.incoming)) (U z)).im := ⟨_, rfl⟩
  have hLgc : ContinuousOn Lg H := by
    have h1 := N37_3.continuousOn_logTerm (W := Q_q.toDrive.realDriver) hW hW0 hτ
    refine h1.congr fun z _ => ?_
    rw [hLgdef, hUfwd]
    rfl
  have hHpts : points hWin = H := rfl
  have hGmaps : MapsTo G (points V) H := fun z hz => by
    rw [hpts] at hz; exact c.G_H (h24 hz)
  have hGd : DifferentiableOn ℂ G (points V) := by
    rw [hpts]
    exact c.G_diff.mono (inter_subset_right.trans (ball_subset_ball (by norm_num)))
  have hGi : InjOn G (points V) := by
    rw [hpts]; exact c.G_inj.mono (h24.trans subset_union_left)
  have hαc : ContinuousOn α (points V) := by
    rw [hpts]; exact ha.1.mono (inter_subset_right.trans (ball_subset_ball (by norm_num)))
  -- the right side: compose the active field with the chart
  have hR : L.localField (N6_3Nest.semiNest 1) k
      (Q_q.active k h_q (φ_y (R.incoming))) =
      cast (congrArg Fld hVdef)
        (coordField V (U ∘ G) (fun z => α z - Lg (G z)) (chi k) h_q) := by
    subst hVdef
    have hact : Q_q.active k h_q (φ_y (R.incoming)) =
        pullAdd hWin U (fun z => chi k * Lg z) h_q := by
      unfold Stage.active
      rw [hLgdef, hUdef]
    change pullAdd _ G (fun z => -chi k * α z)
      (Q_q.active k h_q (φ_y (R.incoming))) = _
    rw [hact, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin)
      (a := fun z => chi k * Lg z) (b := fun z => -chi k * α z)
      (by rw [hHpts]; exact hUd) (by rw [hHpts]; exact hUi) (by rw [hHpts]; exact hUH)
      (by rw [hHpts]; exact continuousOn_const.mul hLgc) hGd hGi
      (by rw [hHpts]; exact hGmaps) (continuousOn_const.mul hαc)]
    change _ = pullAdd _ (U ∘ G) (fun z => -chi k * (α z - Lg (G z))) h_q
    refine N4_6FieldRead.pullAdd_congr_on h_q (fun _ _ => rfl) fun z _ => ?_
    ring
  -- the left side: compose the observed field with the local chart
  have hL : coordField V R.chart.f R.arg (chi k) (shift w (β * chi k)) =
      pullAdd V (f₀ ∘ F)
        (fun z => -chi k * a₀ (F z) + -chi k * R.arg z) h_B := by
    have h1 : coordField V R.chart.f R.arg (chi k) (shift w (β * chi k)) =
        pullAdd V (F) (fun z => -chi k * R.arg z)
          (shift w (β * chi k)) := by
      refine N4_6FieldRead.pullAdd_congr_on _ ?_ (fun _ _ => rfl)
      rw [hpts]; exact fun z hz => (hE (subset_closure hz)).symm
    rw [h1, hw_eq]
    exact N4_6FieldCompose.pullAdd_comp (U := hWin) (V := W₀) (W := V)
      (hf₀_d.mono hWH) (hf₀_inj.mono hWH)
      (by rw [hHpts]; exact hf₀_H.mono_left hWH)
      (continuousOn_const.mul (hf₀_l.1.mono hWH))
      (by rw [hpts]; exact hFd) (by rw [hpts]; exact hFi)
      (by rw [hpts]; exact hFobs)
      (by rw [hpts]; exact continuousOn_const.mul hEl.1) h_B
  have hψ := hhq_eq V (U ∘ G) (fun z => α z - Lg (G z))
    (fun z hz => hUH (hGmaps hz))
    (fun z hz => hΦqInv_spec _ (hUH (hGmaps hz)))
    (hUd.comp hGd hGmaps) (hUi.comp hGi hGmaps)
    (hαc.sub (hLgc.comp hGd.continuousOn hGmaps))
  have hmain : coordField V R.chart.f R.arg (chi k) (shift w (β * chi k)) =
      coordField V (U ∘ G) (fun z => α z - Lg (G z)) (chi k) h_q := by
    rw [hL, hψ]
    refine N4_6FieldRead.pullAdd_congr_on h_B (fun z hz => ?_) (fun z hz => ?_)
    · rw [hpts] at hz
      have h1 : G z ∈ H := c.G_H (h24 hz)
      have h2 : f₀ (F z) = h.shore (G z) := c.eq z (h24 hz)
      have h3 : extendFrom H (fwdMapInv Q_q.toDrive.realDriver (φ_y (R.incoming))) (G z) =
          fwdMapInv Q_q.toDrive.realDriver (φ_y (R.incoming)) (G z) := h.bdry_of_mem h1
      change f₀ (F z) = Φ_qInv (U (G z))
      rw [h2, ← hP (hUH h1), hUfwd, ← h3]
      rfl
    · rw [hpts] at hz
      have h1 := hangle z hz
      have h2 : Lg (G z) = (logDerivFwd Q_q.toDrive.realDriver (φ_y (R.incoming))
          (fwdMapInv Q_q.toDrive.realDriver (φ_y (R.incoming)) (G z))).im := by
        rw [hLgdef, hUfwd]
      have h3 : U (G z) =
          fwdMapInv Q_q.toDrive.realDriver (φ_y (R.incoming)) (G z) := by rw [hUfwd]
      change -chi k * a₀ (F z) + -chi k * R.arg z =
        -chi k * (α_q (U (G z)) + (α z - Lg (G z)))
      rw [h2, h3]
      linear_combination (-chi k) * h1
  change coordField (N6_3Nest.semiNest 1).middle.inside R.chart.f R.arg (chi k)
      (shift w (β * chi k)) =
    L.localField (N6_3Nest.semiNest 1) k (Q_q.active k h_q (φ_y (R.incoming)))
  rw [hR]
  subst hVdef
  exact hmain

end IGBlueprint.Lib.N34_4
