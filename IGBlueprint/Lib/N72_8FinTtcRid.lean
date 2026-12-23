import IGBlueprint.Lib.N72_8FinTtcBck
import IGBlueprint.Lib.N72_8FinTtcGap

/-!
# Node 72.8, `TurnCone`: back to the cone, the ride

`ride_back`: a sample which runs through a point of the line in the plane of the lap, in the field `h - gp` of the gap `gp = gapOf p s m N`, runs along the bank in the field of the bank: the chart is
composed with the map `bk`, the clock with the clock of the stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin.Tsn
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper (Hbar)
open QuantumZipper.CA (schwarzReflect)

theorem rbc_mono {φ : ℂ → ℂ} {x r x' r' : ℝ} (h : IsRealBoundaryConformal φ x r) (hs : ball (x' : ℂ) r' ⊆ ball (x : ℂ) r) : IsRealBoundaryConformal φ x' r' :=
  ⟨h.1.mono (inter_subset_inter_right _ hs), h.2.1.mono (inter_subset_inter_right _ hs), fun z hz => h.2.2.1 z (hs hz), h.2.2.2.1.mono_left (inter_subset_inter_right _ hs),
    h.2.2.2.2.mono (inter_subset_inter_right _ hs)⟩

theorem rbc_inj {φ : ℂ → ℂ} {x r : ℝ} (h : IsRealBoundaryConformal φ x r) : InjOn φ (Hbar ∩ ball (x : ℂ) r) := fun z hz w hw e =>
  h.injOn_schwarzReflect hz.2 hw.2 (by rw [ref_up hz.1, ref_up hw.1, e])

theorem sub_ball {x r x' : ℝ} (hx : x' ∈ Ioo (x - r) (x + r)) : ∃ δ > 0, ball (x' : ℂ) δ ⊆ ball (x : ℂ) r := by
  have h1 : (x' : ℂ) ∈ ball (x : ℂ) r := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  exact Metric.isOpen_iff.1 isOpen_ball _ h1

theorem ride_back {D : Dat} {m N : ℤ} (h : D.Ok) {A₁ : ℝ → ℂ} {t₁ : ℝ} {w' : Word} {X' : Stage} {h' : HField} {Φ : ℂ → ℂ} {a' : ℂ → ℝ} {x₀ ρ ε : ℝ} {κ : ℝ → ℝ}
    (R : RealRide (dual D.p.K) (W := hWin) (shift D.h (-gapOf D.p D.s m N)) A₁ t₁ w' X' h' Φ a' 0 x₀ ρ ε κ) {c₀ : ℝ} (hΦ : Φ x₀ = (c₀ : ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {W : Window} (hWH : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W)) (hC : ContinuousOn (bk D m) (Hbar ∩ ball (c₀ : ℂ) ε₀))
    (hn : ∀ v ∈ Hbar ∩ ball (c₀ : ℂ) ε₀, D.Z (pt v) ∈ D.O ∧ D.f (D.Z (pt v)) = coverShift m (pt (bk D m v)) ∧ (v.im = 0 → (bk D m v).im = 0) ∧ (v ∈ H → bk D m v ∈ points W))
    {l t r : ℝ} (hl : l < t) (hr : t < r) (ht : D.σ t = t₁) (sc : ContinuousOn D.σ (Icc l r)) (sm : StrictMonoOn D.σ (Icc l r))
    (hA : ∀ o ∈ Icc l r, value (D.X.run o) = bk D m (A₁ (D.σ o))) :
    ∃ Φ₂ a₂ a₀ x₀ ρ ε κ, RealRide (dual D.p.K) (shift (Goi.plane D.p D.x W) (D.s.θ * chi (dual D.p.K))) (fun o => value (D.X.run o)) t w' X' h' Φ₂ a₂ a₀ x₀ ρ ε κ := by
  have hx₀ : (x₀ : ℂ) ∈ Hbar := (Complex.ofReal_im x₀).ge
  -- a small half disc
  obtain ⟨ρ₂, hρ₂, hρ₂ρ, hΦb⟩ : ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ MapsTo Φ (Hbar ∩ ball (x₀ : ℂ) ρ₂) (ball (c₀ : ℂ) ε₀) := by
    have h1 := (R.cont x₀ ⟨hx₀, mem_ball_self R.rad⟩).eventually (show ball (c₀ : ℂ) ε₀ ∈ 𝓝 (Φ x₀) by rw [hΦ]; exact ball_mem_nhds _ hε₀)
    obtain ⟨q, hq, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨min q ρ, lt_min hq R.rad, min_le_right _ _, fun z hz => hb ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩⟩
  have hbb : ball (x₀ : ℂ) ρ₂ ⊆ ball (x₀ : ℂ) ρ := ball_subset_ball hρ₂ρ
  have hio : ∀ x ∈ Ioo (x₀ - ρ₂) (x₀ + ρ₂), x ∈ Ioo (x₀ - ρ) (x₀ + ρ) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hre : ∀ z ∈ ball (x₀ : ℂ) ρ₂, z.im = 0 → ∃ x ∈ Ioo (x₀ - ρ₂) (x₀ + ρ₂), z = ((x : ℝ) : ℂ) := fun z hz h0 => by
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0)
    refine ⟨z.re, ?_, e⟩
    rw [e, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    constructor <;> linarith [hz.1, hz.2]
  have mH : MapsTo Φ (H ∩ ball (x₀ : ℂ) ρ₂) H := fun z hz => R.maps ⟨hz.1, hbb hz.2⟩
  have rΦ : ∀ z ∈ ball (x₀ : ℂ) ρ₂, z.im = 0 → (Φ z).im = 0 := fun z hz h0 => by
    obtain ⟨x, hx, rfl⟩ := hre z hz h0
    exact (R.real x (hio x hx)).1
  have mB : MapsTo Φ (Hbar ∩ ball (x₀ : ℂ) ρ₂) (Hbar ∩ ball (c₀ : ℂ) ε₀) := fun z hz => by
    refine ⟨?_, hΦb hz⟩
    rcases (show 0 ≤ z.im from hz.1).lt_or_eq with h1 | h1
    · exact le_of_lt (show 0 < (Φ z).im from mH ⟨h1, hz.2⟩)
    · exact (rΦ z hz.2 h1.symm).ge
  have hH : H ∩ ball (x₀ : ℂ) ρ₂ ⊆ Hbar ∩ ball (x₀ : ℂ) ρ₂ := fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
  have oB : IsOpen (H ∩ ball (x₀ : ℂ) ρ₂) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hd : DifferentiableOn ℂ Φ (H ∩ ball (x₀ : ℂ) ρ₂) := R.diff.mono (inter_subset_inter_right _ hbb)
  have hHρ : H ∩ ball (x₀ : ℂ) ρ ⊆ {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ := fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
  have hi : InjOn Φ (H ∩ ball (x₀ : ℂ) ρ₂) := R.inj.mono ((inter_subset_inter_right _ hbb).trans hHρ)
  have hla : Lift (H ∩ ball (x₀ : ℂ) ρ₂) Φ a' := ⟨R.lift.1.mono (inter_subset_inter_right _ hbb), fun z hz => R.lift.2 z ⟨hz.1, hbb hz.2⟩⟩
  -- the new chart
  set Q : ℂ → ℂ := fun z => bk D m (Φ z) with hQ
  have dQ : DifferentiableOn ℂ Q (H ∩ ball (x₀ : ℂ) ρ₂) := (bk_diff h).comp hd mH
  have mQ : MapsTo Q (H ∩ ball (x₀ : ℂ) ρ₂) (points W) := fun z hz => (hn _ (mB (hH hz))).2.2.2 (mH hz)
  have iQ : InjOn Q (H ∩ ball (x₀ : ℂ) ρ₂) := (bk_inj h).comp hi mH
  have eQ : ∀ z ∈ H ∩ ball (x₀ : ℂ) ρ₂, D.f (D.Z (pt (Φ z))) = coverShift m (pt (Q z)) := fun z hz => (hn _ (mB (hH hz))).2.1
  have hRQ : IsRealBoundaryConformal Q x₀ ρ₂ := ⟨dQ, hC.comp (R.cont.mono fun z hz => ⟨hz.1, hbb hz.2⟩) mB,
    fun z hz h0 => (hn _ (mB ⟨h0.ge, hz⟩)).2.2.1 (rΦ z hz h0), mQ.mono_right hWH, iQ⟩
  have lQ := h.core_lift oB hd mH hla dQ (mQ.mono_right hWH) eQ N
  set aQ : ℂ → ℝ := fun z => a' z + (D.α (Φ z) + D.a (localCoord D.Z (Φ z))) + pa (localCoord D.f (localCoord D.Z (Φ z))) - pa (Q z) + 2 * π * N with haQ
  obtain ⟨j, hj⟩ := arg_base (φ := Q) (a := aQ) (S := Ioo (x₀ - ρ₂) (x₀ + ρ₂)) isPreconnected_Ioo fun x hx => by
    obtain ⟨δ, hδ, hs⟩ := sub_ball hx
    exact ⟨δ, hδ, rbc_mono hRQ hs, lQ.1.mono (inter_subset_inter_right _ hs), fun z hz => lQ.2 z ⟨hz.1, hs hz.2⟩⟩
  -- the field
  have pV : points (win (H ∩ ball (x₀ : ℂ) ρ₂)) = H ∩ ball (x₀ : ℂ) ρ₂ := Lst.win_pts oB
  have pV' : points (win (H ∩ ball (x₀ : ℂ) ρ)) = H ∩ ball (x₀ : ℂ) ρ := Lst.win_pts (QuantumZipper.isOpen_H.inter isOpen_ball)
  have le1 : win (H ∩ ball (x₀ : ℂ) ρ₂) ≤ win (H ∩ ball (x₀ : ℂ) ρ) := by
    show points (win (H ∩ ball (x₀ : ℂ) ρ₂)) ⊆ points (win (H ∩ ball (x₀ : ℂ) ρ))
    rw [pV, pV']; exact inter_subset_inter_right _ hbb
  have le2 : win (H ∩ ball (x₀ : ℂ) ρ) ≤ hWin := by
    show points (win (H ∩ ball (x₀ : ℂ) ρ)) ⊆ points hWin
    rw [pV']; exact fun z hz => hz.1
  have f1 : restrictField (win (H ∩ ball (x₀ : ℂ) ρ₂)) h' = coordField (win (H ∩ ball (x₀ : ℂ) ρ₂)) Q aQ (chi (dual D.p.K))
      (shift (Goi.plane D.p D.x W) (D.s.θ * chi (dual D.p.K))) := by
    have c1 := h.core_fld (V' := win (H ∩ ball (x₀ : ℂ) ρ₂)) (W' := W) (Ψ := Φ) (Q := Q) (c := a') (m := m) (N := N) (by rw [pV]; exact hd) (by rw [pV]; exact hi) (by rw [pV]; exact mH)
      (by rw [pV]; exact hla.1) (by rw [pV]; exact fun z hz => (hn _ (mB (hH hz))).1) (by rw [pV]; exact dQ) (by rw [pV]; exact iQ) (by rw [pV]; exact mQ) hWH hWi (by rw [pV]; exact eQ)
    rw [← c1]
    have e2 := congrArg (restrictField (win (H ∩ ball (x₀ : ℂ) ρ₂))) R.fld
    have hb2 : ContinuousOn (fun z => -chi (dual D.p.K) * a' z) (points (win (H ∩ ball (x₀ : ℂ) ρ))) := by rw [pV']; exact continuousOn_const.mul R.lift.1
    unfold coordField at e2 ⊢
    rw [N36_2Fin.restrict_two le1 le2, N21_2.restrictField_pullAdd le1 (by rw [pV']; exact R.diff) (by rw [pV']; exact R.inj.mono hHρ)
      (by rw [pV']; exact R.maps) hb2] at e2
    exact e2
  -- the clock
  have sA : ContinuousAt D.σ t := sc.continuousAt (Icc_mem_nhds hl hr)
  have kA : ContinuousAt κ (D.σ t) := by rw [ht]; exact R.clk.continuousAt (Icc_mem_nhds (by linarith [R.eps]) (by linarith [R.eps]))
  have q1 : ∀ᶠ o in 𝓝 t, D.σ o ∈ Icc (t₁ - ε) (t₁ + ε) := sA.eventually (by rw [ht]; exact Icc_mem_nhds (by linarith [R.eps]) (by linarith [R.eps]))
  have q2 : ∀ᶠ o in 𝓝 t, value (X'.path.run (κ (D.σ o))) ∈ ball (x₀ : ℂ) ρ₂ := by
    have e0 : X'.path.run (κ (D.σ t)) = realPt x₀ := by rw [ht]; exact R.at_
    have k1 : ContinuousAt (fun o => X'.path.run (κ (D.σ o))) t := (N17_2Window.continuous_run X'.path).continuousAt.comp (ContinuousAt.comp (g := κ) kA sA)
    have k2 : ContinuousAt (fun o => value (X'.path.run (κ (D.σ o)))) t := ContinuousAt.comp (g := value) (N4_5.continuousAt_value (by rw [e0]; exact OnePoint.coe_ne_infty _)) k1
    exact k2.eventually (show ball (x₀ : ℂ) ρ₂ ∈ 𝓝 (value (X'.path.run (κ (D.σ t)))) by rw [e0]; exact ball_mem_nhds _ hρ₂)
  obtain ⟨ε₂, hε₂, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((show ∀ᶠ o in 𝓝 t, o ∈ Icc l r from Icc_mem_nhds hl hr).and (q1.and q2))
  have hI : ∀ o ∈ Icc (t - ε₂ / 2) (t + ε₂ / 2), o ∈ Icc l r ∧ D.σ o ∈ Icc (t₁ - ε) (t₁ + ε) ∧ value (X'.path.run (κ (D.σ o))) ∈ ball (x₀ : ℂ) ρ₂ := fun o ho =>
    hb o (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ho.1, ho.2])
  refine ⟨Q, aQ, j * (2 * π), x₀, ρ₂, ε₂ / 2, fun o => κ (D.σ o), {
    rad := hρ₂, eps := by linarith, root := hρ₂ρ.trans_lt R.root, cont := hRQ.2.1, inj := rbc_inj hRQ, diff := dQ, maps := mQ, lift := lQ
    real := fun x hx => ⟨?_, hj x hx, (R.real x (hio x hx)).2.2⟩
    fld := f1
    clk := R.clk.comp (sc.mono fun o ho => (hI o ho).1) fun o ho => (hI o ho).2.1
    mono := fun o ho o' ho' hoo => R.mono (hI o ho).2.1 (hI o' ho').2.1 (sm (hI o ho).1 (hI o' ho').1 hoo)
    mem := fun o ho => R.mem (hI o ho).2.1
    at_ := by show X'.path.run (κ (D.σ t)) = _; rw [ht]; exact R.at_
    run := fun o ho => ?_ }⟩
  · refine hRQ.2.2.1 x ?_ (Complex.ofReal_im x)
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  · obtain ⟨o1, o2, o3⟩ := hI o ho
    obtain ⟨z, hz, e1, e2⟩ := R.run _ o2
    rw [e1] at o3
    exact ⟨z, ⟨hz.1, o3⟩, e1, by show value (D.X.run o) = bk D m (Φ z); rw [hA o o1, e2]⟩

end IGBlueprint.Lib.N72_8Fin.Ttc
