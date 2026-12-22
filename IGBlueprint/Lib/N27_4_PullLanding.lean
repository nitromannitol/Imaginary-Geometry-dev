import IGBlueprint.Lib.N27_4_LateTrace
import IGBlueprint.Lib.N27_4_CapRatio
import IGBlueprint.Lib.N27_4_CutVisible
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N27_4_RefSample

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar fwdMapInv)
open QuantumZipper.RS (shiftDrive)

theorem pull_landing {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hsx : 0 < sx) (hsy : 0 < sy) (hsam : RefSample k e g p sx sy f α A B (Ψ w))
    {Q : Stage} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hc : PocketCut e.opp.sign Q P f (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀)
    {s₀ t₁ : ℝ} {j : LocalRecSpec p}
    (h : HeldCut e.opp.sign Q P f j.D.cball Set.univ (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₀ t₀ t₁)
    (hd : DifferentiableOn ℂ P IGBlueprint.H) {K' : Set ℂ} {ε : ℝ} (heps : 0 < ε)
    (hsmall : K' ⊆ j.D.ball) (hmap : MapsTo h.shore (shoreDisk (2*ε)) (f '' K'))
    {t : ℝ} (ht : t ∈ Ico t₁ 1)
    (hw : ∀ u ∈ Icc (0 : ℝ) ((φ t : ℝ) - (φ t₁ : ℝ)),
        ‖loewnerTip (shiftDrive Q.toDrive.realDriver (φ t₁)) u‖ < capRatio*ε) :
    let a := fun v => value ((Ψ w).1.run v)
    let b := fun v => value ((Ψ w).2.run v)
    ∃ U : ℂ → ℂ, MapsTo U (shoreDisk (2*ε)) K' ∧
      ContinuousOn U (shoreDisk (2*ε)) ∧ DifferentiableOn ℂ U (halfDisk (2*ε)) ∧
      (∀ z ∈ shoreDisk (2*ε), f (U z) = h.shore z) ∧ U 0 = b t₁ ∧
      MapsTo b (Icc t₁ t) K' := by
  intro a b
  have hfd : DifferentiableOn ℂ f QuantumZipper.H := hsam.diff
  have hKH : K' ⊆ QuantumZipper.H := fun y hy =>
    SepDisk.cball_subset_H j.hDv (ball_subset_closedBall (hsmall hy))
  have hfi : InjOn f QuantumZipper.H := h.f_inj
  have hnt : QuantumZipper.H.Nontrivial := by
    refine ⟨I, show (0:ℝ) < I.im by simp, 2 * I, show (0:ℝ) < (2 * I : ℂ).im by simp, fun h => ?_⟩
    have h1 := congrArg Complex.im h
    norm_num at h1
  have hpc : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt (0:ℝ)).isPreconnected
  have hic : ContinuousOn (Function.invFunOn f QuantumZipper.H) (f '' QuantumZipper.H) :=
    continuousOn_invFunOn_of_univalent QuantumZipper.isOpen_H hpc hnt hfd hfi
  have hop : IsOpen (f '' QuantumZipper.H) := by
    rcases (hfd.analyticOnNhd QuantumZipper.isOpen_H).is_constant_or_isOpen hpc with ⟨c, hc'⟩ | ho
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      exact absurd (hfi hx hy ((hc' x hx).trans (hc' y hy).symm)) hxy
    · exact ho _ subset_rfl QuantumZipper.isOpen_H
  have hinv : ∀ y ∈ QuantumZipper.H, Function.invFunOn f QuantumZipper.H (f y) = y :=
    fun y hy => hfi.leftInvOn_invFunOn hy
  set U : ℂ → ℂ := fun z => Function.invFunOn f QuantumZipper.H (h.shore z) with hU
  have hUK : MapsTo U (shoreDisk (2*ε)) K' := by
    intro z hz
    obtain ⟨y, hy, he⟩ := hmap hz
    have h1 : U z = y := by rw [hU]; simp only; rw [← he]; exact hinv y (hKH hy)
    rw [h1]; exact hy
  have hsub : MapsTo h.shore (shoreDisk (2*ε)) (f '' QuantumZipper.H) :=
    fun z hz => image_mono hKH (hmap hz)
  have heq : ∀ z ∈ shoreDisk (2*ε), f (U z) = h.shore z := fun z hz =>
    Function.invFunOn_eq (hsub hz)
  have hb1 : b t₁ ∈ QuantumZipper.H := h.b_H t₁ ⟨h.t₁_pos, h.t_mem.2.2⟩
  have h0 : (0:ℂ) ∈ shoreDisk (2*ε) := ⟨by simp, by rw [norm_zero]; positivity⟩
  refine ⟨U, hUK, ?_, ?_, heq, ?_, ?_⟩
  · exact hic.comp (h.shore_cont.mono fun z hz => hz.1) hsub
  · intro z hz
    have hzH : z ∈ QuantumZipper.H := hz.1
    have hzs : z ∈ shoreDisk (2*ε) := ⟨le_of_lt hzH, by simpa using hz.2⟩
    have hF : DifferentiableAt ℂ (fwdMapInv Q.toDrive.realDriver (φ t₁)) z :=
      (QuantumZipper.RS.differentiableOn_fwdMapInv h.driver_cont h.driver_zero
        (φ t₁).coe_nonneg).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH)
    have hFH : fwdMapInv Q.toDrive.realDriver (φ t₁) z ∈ QuantumZipper.H :=
      (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.driver_cont h.driver_zero
        (φ t₁).coe_nonneg (w := z) hzH).1
    have hs : DifferentiableAt ℂ h.shore z := by
      have h1 : DifferentiableAt ℂ (fun ζ => P (fwdMapInv Q.toDrive.realDriver (φ t₁) ζ)) z :=
        (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hFH)).comp z hF
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with ζ hζ
      change P _ = P _
      rw [h.bdry_of_mem hζ]
    have hw0 := hsub hzs
    have hUH : U z ∈ QuantumZipper.H := hKH (hUK hzs)
    have hg : DifferentiableAt ℂ (Function.invFunOn f QuantumZipper.H) (h.shore z) := by
      have h1 : HasDerivAt f (deriv f (U z)) (Function.invFunOn f QuantumZipper.H (h.shore z)) :=
        (hfd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hUH)).hasDerivAt
      refine (HasDerivAt.of_local_left_inverse (hic.continuousAt (hop.mem_nhds hw0)) h1
        (QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hfd hfi hUH)
        ?_).differentiableAt
      filter_upwards [hop.mem_nhds hw0] with y hy
      exact Function.invFunOn_eq hy
    exact (hg.comp z hs).differentiableWithinAt
  · change Function.invFunOn f QuantumZipper.H (h.shore 0) = b t₁
    rw [h.shore_zero]
    exact hinv _ hb1
  · intro v hv
    obtain ⟨l, hl, hlt⟩ := late_trace h ht hw
    obtain ⟨z, hz, he, -⟩ := hlt v ⟨hv.1, hv.2.trans hl.1.le⟩
    have hzs : z ∈ shoreDisk (2*ε) := by
      refine ⟨hz.1, hz.2.trans_le ?_⟩
      exact mul_le_mul_of_nonneg_right (by linarith [capRatio_bounds.2]) heps.le
    obtain ⟨y, hy, hey⟩ := hmap hzs
    have hvH : b v ∈ QuantumZipper.H :=
      h.b_H v ⟨h.t₁_pos.trans_le hv.1, hv.2.trans_lt ht.2⟩
    have h1 : b v = y := hfi hvH (hKH hy) (he.symm.trans hey.symm)
    rw [h1]; exact hy

end IGBlueprint.Lib.N27_4
