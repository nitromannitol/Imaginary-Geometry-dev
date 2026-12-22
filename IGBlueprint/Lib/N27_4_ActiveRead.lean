import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4_CapTurn

/-!
# Node 27.4: the field read in the reflected chart is the field of the landing cap (card 45)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv logDerivFwd)
open Sec2.Assembly Exist.Param12

theorem active_read {k δ_col : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j)
    {Q_q : Stage} {P f₀ : ℂ → ℂ} {X : ℝ → ℝ} {φ_y : ℝ → ℝ≥0} {t₀ : ℝ} {S : Set ℂ}
    (h : N27_4HeldCut.HeldCut e.opp.sign Q_q P f₀ (Metric.closedBall j.D.center (j.D.rad : ℝ))
      S (fun u => value ((Ψ w).1.run u)) (fun u => value ((Ψ w).2.run u))
      X φ_y (localRec_sRec Ψ j w) t₀ (localRec_tRec Ψ j w))
    {G : ℂ → ℂ} (c : N27_4HeldCut.CapChart h
      (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) (localRec_F Ψ j w) G)
    {α : ℂ → ℝ} (ha : Lift (Metric.ball 0 4) G α) (ha0 : α 0 = 0)
    {Φ_q Φ_qInv : ℂ → ℂ} {α_q : ℂ → ℝ} {h_q : HField}
    {U_q : Set ℂ} {a₀ : ℂ → ℝ} {h_B : HField}
    (hw_eq : shift w (g.β * chi k) = coordField p.obsWin f₀ a₀ (chi k) h_B)
    (hhq_eq : ∀ (V : Window) (ψ : ℂ → ℂ) (α : ℂ → ℝ),
      MapsTo ψ (points V) H → MapsTo (Φ_qInv ∘ ψ) (points V) U_q →
      DifferentiableOn ℂ ψ (points V) → InjOn ψ (points V) → ContinuousOn α (points V) →
      coordField V ψ α (chi k) h_q =
        coordField V (Φ_qInv ∘ ψ) (fun z => α_q (ψ z) + α z) (chi k) h_B)
    (hΦqInv_spec : ∀ ζ ∈ H, Φ_qInv ζ ∈ U_q ∧ Φ_q (Φ_qInv ζ) = ζ)
    (hΦqInv_d : DifferentiableOn ℂ Φ_qInv H) (hΦqInv_l : Lift H Φ_qInv α_q)
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_inj : InjOn f₀ H) (hf₀_H : MapsTo f₀ H H) (hf₀_l : Lift H f₀ a₀)
    (hP : EqOn P Φ_qInv H)
    (hΨ2_sim : (Ψ w).2.Simple)
    (h0 : (value ((Ψ w).2.run 0)).im = 0)
    (hΨ2_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).2.run t ≠ pole)
    (hang : N27_4HeldCut.CutAngle Q_q P f₀ α_q a₀ (fun u => value ((Ψ w).2.run u)) φ_y t₀
      (boundaryPassage k g.β (Ψ w).2).arg)
    (W : Word) :
    let R := localRec_Robs Ψ j w
    let L := Launch.mk W (pt ∘ G ∘ value) α
    coordField (N6_3Nest.semiNest 1).middle.inside R.chart.f R.arg (chi k) (shift w (g.β * chi k)) =
      L.localField (N6_3Nest.semiNest 1) k (Q_q.active k h_q (φ_y R.incoming)) := by
  intro R L
  obtain ⟨V, hVdef⟩ : ∃ V : Window, V = (N6_3Nest.semiNest 1).middle.inside := ⟨_, rfl⟩
  have hVcap : V = hCap 2 := by
    rw [hVdef]
    change hCap (2 * 1) = hCap 2
    rw [mul_one]
  have hop : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hpts : points V = halfDisk 2 := by
    rw [hVcap]; exact hop.interior_eq
  have h24 : halfDisk 2 ⊆ halfDisk 4 := fun z hz =>
    ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have h2H : halfDisk 2 ⊆ H := inter_subset_left
  have hr : 0 < (j.D.rad : ℝ) := j.hDv.1
  have hpre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) :=
    hw.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, hFd, hFi, -, -, -, -, hFl⟩ := localRec_F_conformal_of_preconnected Ψ j hpre
  have hFobs : MapsTo (localRec_F Ψ j w) (halfDisk 2) (points p.obsWin) := fun z hz =>
    j.hD_sub (c.sub (c.maps (h24 hz)))
  obtain ⟨hwl, ⟨x, y, hreal, -⟩, hcal⟩ :=
    cap_turn (k := k) hw h c hΨ2_sim h0 hΨ2_fin
  have hEF : localRec_Fext Ψ j w = N27_4CapBoundary.extH (localRec_F Ψ j w) :=
    localRec_Fext_eq_extH
  have hEqF : EqOn (localRec_Fext Ψ j w) (localRec_F Ψ j w) (halfDisk 2) := fun z hz => if_pos hz.1
  have hEd : DifferentiableOn ℂ (localRec_Fext Ψ j w) (halfDisk 2) :=
    (hFd.mono h2H).congr hEqF
  have hEl : Lift (halfDisk 2) (localRec_Fext Ψ j w) (localRec_arg Ψ j w) := hwl.1
  have hT : PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) (localRec_turn Ψ j w) :=
    hreal.2.2.2.2.1
  have hTd : ∀ z ∈ halfDisk 2,
      Tendsto (localRec_turn Ψ j w z) (𝓝[≠] z) (𝓝 (localRec_arg Ψ j w z)) := hwl.2
  rw [hEF] at hEd hEl hT hcal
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
  have hangle := c.angle_eq (α := α_q) (a₀ := a₀) (αE := localRec_arg Ψ j w) (aG := α)
    (T := localRec_turn Ψ j w) (A := (boundaryPassage k g.β (Ψ w).2).arg)
    (κ := e.select 0 Real.pi) hf₀_d hPd hEd hEl hT hTd hGl hG0 hang hκ hcal
  have hW := h.driver_cont
  have hW0 := h.driver_zero
  have hτ : (0 : ℝ) ≤ (φ_y (localRec_tRec Ψ j w) : ℝ) := (φ_y (localRec_tRec Ψ j w)).coe_nonneg
  have hchart := N37_3.isConformal_lchart (W := Q_q.toDrive.realDriver) hW hW0 hτ
  obtain ⟨U, hUdef⟩ : ∃ U : ℂ → ℂ, U = Q_q.unzip (φ_y (localRec_tRec Ψ j w)) := ⟨_, rfl⟩
  have hUfwd : U = fwdMapInv Q_q.toDrive.realDriver (φ_y (localRec_tRec Ψ j w)) := hUdef
  have hUd : DifferentiableOn ℂ U H := by rw [hUfwd]; exact hchart.1
  have hUH : MapsTo U H H := by rw [hUfwd]; exact hchart.2.1
  have hUi : InjOn U H := by rw [hUfwd]; exact hchart.injOn
  obtain ⟨Lg, hLgdef⟩ : ∃ Lg : ℂ → ℝ, Lg = fun z =>
      (logDerivFwd Q_q.toDrive.realDriver (φ_y (localRec_tRec Ψ j w)) (U z)).im := ⟨_, rfl⟩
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
      (Q_q.active k h_q (φ_y (localRec_tRec Ψ j w))) =
      cast (congrArg Fld hVdef)
        (coordField V (U ∘ G) (fun z => α z - Lg (G z)) (chi k) h_q) := by
    subst hVdef
    have hact : Q_q.active k h_q (φ_y (localRec_tRec Ψ j w)) =
        pullAdd hWin U (fun z => chi k * Lg z) h_q := by
      unfold Stage.active
      rw [hLgdef, hUdef]
    change pullAdd _ G (fun z => -chi k * α z)
      (Q_q.active k h_q (φ_y (localRec_tRec Ψ j w))) = _
    rw [hact, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin)
      (a := fun z => chi k * Lg z) (b := fun z => -chi k * α z)
      (by rw [hHpts]; exact hUd) (by rw [hHpts]; exact hUi) (by rw [hHpts]; exact hUH)
      (by rw [hHpts]; exact continuousOn_const.mul hLgc) hGd hGi
      (by rw [hHpts]; exact hGmaps) (continuousOn_const.mul hαc)]
    change _ = pullAdd _ (U ∘ G) (fun z => -chi k * (α z - Lg (G z))) h_q
    refine N4_6FieldRead.pullAdd_congr_on h_q (fun _ _ => rfl) fun z _ => ?_
    ring
  -- the left side: compose the observed field with the local chart
  have hL : coordField V R.chart.f R.arg (chi k) (shift w (g.β * chi k)) =
      pullAdd V (f₀ ∘ localRec_F Ψ j w)
        (fun z => -chi k * a₀ (localRec_F Ψ j w z) + -chi k * localRec_arg Ψ j w z) h_B := by
    have h1 : coordField V R.chart.f R.arg (chi k) (shift w (g.β * chi k)) =
        pullAdd V (localRec_F Ψ j w) (fun z => -chi k * localRec_arg Ψ j w z)
          (shift w (g.β * chi k)) := by
      refine N4_6FieldRead.pullAdd_congr_on _ ?_ (fun _ _ => rfl)
      rw [hpts]; exact hEqF
    rw [h1, hw_eq]
    exact N4_6FieldCompose.pullAdd_comp (U := hWin) (V := p.obsWin) (W := V)
      (hf₀_d.mono p.obsWin_sub_H) (hf₀_inj.mono p.obsWin_sub_H)
      (by rw [hHpts]; exact hf₀_H.mono_left p.obsWin_sub_H)
      (continuousOn_const.mul (hf₀_l.1.mono p.obsWin_sub_H))
      (by rw [hpts]; exact hFd.mono h2H) (by rw [hpts]; exact hFi.mono h2H)
      (by rw [hpts]; exact hFobs)
      (by rw [hpts]; exact continuousOn_const.mul (hFl.1.mono h2H)) h_B
  have hψ := hhq_eq V (U ∘ G) (fun z => α z - Lg (G z))
    (fun z hz => hUH (hGmaps hz))
    (fun z hz => (hΦqInv_spec _ (hUH (hGmaps hz))).1)
    (hUd.comp hGd hGmaps) (hUi.comp hGi hGmaps)
    (hαc.sub (hLgc.comp hGd.continuousOn hGmaps))
  have hmain : coordField V R.chart.f R.arg (chi k) (shift w (g.β * chi k)) =
      coordField V (U ∘ G) (fun z => α z - Lg (G z)) (chi k) h_q := by
    rw [hL, hψ]
    refine N4_6FieldRead.pullAdd_congr_on h_B (fun z hz => ?_) (fun z hz => ?_)
    · rw [hpts] at hz
      have h1 : G z ∈ H := c.G_H (h24 hz)
      have h2 : f₀ (localRec_F Ψ j w z) = h.shore (G z) := c.eq z (h24 hz)
      have h3 : extendFrom H (fwdMapInv Q_q.toDrive.realDriver (φ_y (localRec_tRec Ψ j w))) (G z) =
          fwdMapInv Q_q.toDrive.realDriver (φ_y (localRec_tRec Ψ j w)) (G z) := h.bdry_of_mem h1
      change f₀ (localRec_F Ψ j w z) = Φ_qInv (U (G z))
      rw [h2, ← hP (hUH h1), hUfwd, ← h3]
      rfl
    · rw [hpts] at hz
      have h1 := hangle z hz
      have h2 : Lg (G z) = (logDerivFwd Q_q.toDrive.realDriver (φ_y (localRec_tRec Ψ j w))
          (fwdMapInv Q_q.toDrive.realDriver (φ_y (localRec_tRec Ψ j w)) (G z))).im := by
        rw [hLgdef, hUfwd]
      have h3 : U (G z) =
          fwdMapInv Q_q.toDrive.realDriver (φ_y (localRec_tRec Ψ j w)) (G z) := by rw [hUfwd]
      change -chi k * a₀ (localRec_F Ψ j w z) + -chi k * localRec_arg Ψ j w z =
        -chi k * (α_q (U (G z)) + (α z - Lg (G z)))
      rw [h2, h3]
      linear_combination (-chi k) * h1
  change coordField (N6_3Nest.semiNest 1).middle.inside R.chart.f R.arg (chi k)
      (shift w (g.β * chi k)) =
    L.localField (N6_3Nest.semiNest 1) k (Q_q.active k h_q (φ_y (localRec_tRec Ψ j w)))
  rw [hR]
  subst hVdef
  exact hmain

end IGBlueprint.Lib.N27_4
