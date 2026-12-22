import IGBlueprint.Lib.ExtYuFlank
import IGBlueprint.Lib.ExtYuUnion

/-!
# The boundary values in the chart of a `Scene`

`readChart F A` is the chart of the component, and `(readChart F A).loewner V T` the chart of what is left of it.
`faces`: off a finite set, every real point of the latter faces the ambient hull or faces `Λ` with the force
datum of the curve in the chart.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol chiC)
open scoped Real NNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE HalfPlaneSep MartChar.RealFlow

/-- The chart of `F(ℍ)` with the lift read from the logarithm `A` of `F'`. -/
def readChart (F A : ℂ → ℂ) : Chart :=
  (Function.invFunOn F H, F, fun z => -(A (Function.invFunOn F H z)).im)

namespace Scene

section Chart

variable {W V : ℝ → ℝ} {s T : ℝ} {E E' Λ : Set ℂ} {F A : ℂ → ℂ} (S : Scene W s E V T E' Λ F A)
include S

theorem inv_F {z : ℂ} (hz : z ∈ H) : Function.invFunOn F H (F z) = z := S.injH.leftInvOn_invFunOn hz

theorem isConformal_read : (readChart F A).IsConformal :=
  ⟨S.hFd, fun _ hz => (S.mapsTo hz).1, fun _ hz => S.inv_F hz⟩

theorem isConformal_chart : ((readChart F A).loewner V T).IsConformal := S.isConformal_read.loewner S.hV S.hV0 S.hT

theorem dom_chart : (((readChart F A).loewner V T).dom : Set ℂ) = F '' (H \ fwdHull V T) := by
  rw [S.isConformal_chart.coe_dom, ← QuantumZipper.RS.image_fwdMapInv_H S.hV S.hV0 S.hT, image_image]
  rfl

/-- The logarithm of the chart of what is left. -/
def chartLog (V : ℝ → ℝ) (T : ℝ) (F A : ℂ → ℂ) (z : ℂ) : ℂ :=
  logDerivFwd V T (Function.invFunOn F H z) + -A (Function.invFunOn F H z)

theorem isDerivLog_chart : IsDerivLog ((readChart F A).loewner V T).1 (chartLog V T F A)
    ((readChart F A).loewner V T).dom := by
  rw [S.dom_chart]
  have hb : SupercriticalConformalCovariance.IsConformalBijection F H (F '' H) := ⟨S.hFd, S.injH.bijOn_image⟩
  have hD : IsOpen (F '' H) := by
    have := (S.isConformal_read.isOpen_image)
    exact this
  have hinv : DifferentiableOn ℂ (Function.invFunOn F H) (F '' H) := by
    obtain ⟨G, hG, hGF⟩ := S.exists_inverse
    refine hG.congr ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [S.inv_F hz, hGF z hz]
  have hU := QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.hV S.hT
  have hDo : IsOpen (F '' (H \ fwdHull V T)) := by rw [← S.dom_chart]; exact (((readChart F A).loewner V T).dom).2
  have hsub : F '' (H \ fwdHull V T) ⊆ F '' H := image_mono sdiff_subset
  refine IsDerivLog.comp (ψ := fwdMap V T) (φ := Function.invFunOn F H) hDo hU (QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hV S.hT) (hinv.mono hsub)
    (by rintro _ ⟨z, hz, rfl⟩; rw [S.inv_F hz.1]; exact hz)
    (isDerivLog_fwdMap S.hV S.hT) ((S.log.invFunOn QuantumZipper.isOpen_H hb).mono hsub)

omit S in
theorem lift_chart (z : ℂ) : ((readChart F A).loewner V T).2.2 z = (chartLog V T F A z).im := by
  simp only [Chart.loewner, readChart, chartLog, Complex.add_im, Complex.neg_im]

theorem lift_inv {y : ℂ} (hy : y ∈ H) : ((readChart F A).loewner V T).2.2 (((readChart F A).loewner V T).2.1 y) =
    (logDerivFwd V T (fwdMapInv V T y)).im - (A (fwdMapInv V T y)).im := by
  simp only [Chart.loewner, readChart]
  rw [S.inv_F (S.inv_mem hy).1]
  ring

theorem T_pos {ξ : ℝ} (hl : lft V T < ξ) (hr : ξ < rgt V T) : 0 < T := by
  rcases S.hT.lt_or_eq with h | h
  · exact h
  exfalso
  have h1 : rgt V T = 0 := by
    unfold rgt; rw [← h, rightImg_zero S.hV S.hV0 le_rfl, S.hV0]; simp
  have h2 : lft V T = 0 := by
    unfold lft; rw [← h, rightImg_zero (w := fun s => -V s) S.hV.neg (by simp [S.hV0]) le_rfl, S.hV0]; simp
  linarith

end Chart

section Faces

variable {Ω : Type} {κ : ℝ} {nL nR mL mR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ω : Ω} {s : ℝ≥0} {V : ℝ → ℝ} {T : ℝ}
  {E E' Λ : Set ℂ} {F A : ℂ → ℂ} {pL yL : Fin mL → ℝ} {pR yR : Fin mR → ℝ} {m : ℂ → ℝ}

theorem faces (S : Scene (fun t => W t.toNNReal ω) s E V T E' Λ F A) {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hVL : ∀ i, VL i s ω = -rightImg (fun t => -W t.toNNReal ω) (aL i) s) (haL : ∀ i, 0 ≤ aL i)
    (hVR : ∀ j, VR j s ω = rightImg (fun t => W t.toNNReal ω) (aR j) s) (haR : ∀ j, 0 ≤ aR j)
    (hyL : ∀ i, yL i ≤ 0) (hyR : ∀ j, 0 ≤ yR j) {J₀ : Set ℝ} (hJ₀ : J₀.Finite) (hJy : forceJumpSet yL yR ⊆ J₀)
    (hm : ∀ x ∉ J₀, Tendsto (fun z => m (F z) - chiC κ * (A z).im) (𝓝[H] (x : ℂ))
      (𝓝 (forceBoundaryData κ pL pR yL yR x))) :
    ∃ J : Set ℝ, J.Finite ∧ forceJumpSet (fun i => -rightImg (fun t => -V t) (-yL i) T - V T)
        (fun j => rightImg V (yR j) T - V T) ⊆ J ∧
      ∀ ξ ∉ J, FacesHull κ ρL ρR W VL VR s ω (H \ (fwdHull (fun t => W t.toNNReal ω) s ∪ Λ))
          ((readChart F A).loewner V T) (forceBoundaryData κ pL pR
            (fun i => -rightImg (fun t => -V t) (-yL i) T - V T) (fun j => rightImg V (yR j) T - V T)) ξ ∨
        FacesSet κ (fwdHull (fun t => W t.toNNReal ω) s) Λ m ((readChart F A).loewner V T) (forceBoundaryData κ pL pR
            (fun i => -rightImg (fun t => -V t) (-yL i) T - V T) (fun j => rightImg V (yR j) T - V T)) ξ := by
  set w : ℝ → ℝ := fun t => W t.toNNReal ω with hw
  have hws : w s = W s ω := by simp [hw]
  have hJ0 : (0 : ℝ) ∈ J₀ := hJy (mem_insert _ _)
  set b := forceBoundaryData κ pL pR (fun i => -rightImg (fun t => -V t) (-yL i) T - V T)
    (fun j => rightImg V (yR j) T - V T) with hb
  set Jb := forceJumpSet (fun i => -rightImg (fun t => -V t) (-yL i) T - V T) (fun j => rightImg V (yR j) T - V T)
    with hJb
  set Jw := insert (rgt w s) (insert (lft w s) (forceJumpSet (fun i => VL i s ω - W s ω) (fun i => VR i s ω - W s ω)))
    with hJw
  have hJwf : Jw.Finite := ((Sec7.R5Same.forceJumpSet_finite' _ _).insert _).insert _
  have hpre : (Ioi (lft V T) ∩ bmap w V s T F ⁻¹' Jw).Finite :=
    Set.Finite.of_finite_image (hJwf.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2))
      (S.strictMonoOn_bmap.injOn.mono inter_subset_left)
  refine ⟨Jb ∪ ({lft V T, rgt V T} ∪ ((Ioi (lft V T) ∩ bmap w V s T F ⁻¹' Jw) ∪
    (fun x : ℝ => (fwdMap V T (x : ℂ)).re) '' J₀)), ?_, subset_union_left, ?_⟩
  · exact (Sec7.R5Same.forceJumpSet_finite' _ _).union ((Set.toFinite _).union (hpre.union (hJ₀.image _)))
  intro ξ hξ
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hξ
  obtain ⟨hξb, ⟨hξl, hξr⟩, hξw, hξJ⟩ := hξ
  have hξ0 : ξ ≠ 0 := fun h => hξb (by rw [h]; exact mem_insert _ _)
  -- a surviving point
  have alive : ∀ (x : ℝ) (v : ℝ → ℂ), IsForwardSol V (x : ℂ) T v → v T = ξ → x ≠ 0 →
      b ξ = forceBoundaryData κ pL pR yL yR x → FacesSet κ (fwdHull w s) Λ m ((readChart F A).loewner V T) b ξ := by
    intro x v hv hvT hx0 hval
    have hxJ : x ∉ J₀ := fun h => hξJ ⟨x, h, by
      simp only; rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨S.hT, le_rfl⟩, hvT, Complex.ofReal_re]⟩
    obtain ⟨h1, r, hr, h2⟩ := S.outer hx0 hv
    rw [hvT] at h2
    refine ⟨F x, h1, r, hr, h2, ?_⟩
    have h3 := S.tendsto_inv_alive hv
    rw [hvT] at h3
    have h4 := (hm x hxJ).comp h3
    have h5 := ((Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real S.hV S.hT hv).comp h3).const_mul (chiC κ)
    have h6 := h4.add h5
    rw [mul_zero, add_zero, ← hval] at h6
    refine h6.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [S.lift_inv hy]
    simp only [Function.comp_apply, Chart.loewner, readChart]
    ring
  rcases lt_or_gt_of_ne hξr with hr | hr
  · rcases lt_or_gt_of_ne hξl with hl | hl
    · -- left of the left image
      right
      obtain ⟨x, hx0, hx, hg⟩ := Restart.FCAux79.exists_alive_gImg_eq S.hV.neg S.hT
        (show rightImg (fun r => -V r) 0 T < -ξ - V T by unfold lft at hl; linarith)
      obtain ⟨u, hu, hus⟩ := Restart.FCAux79.exists_isForwardSol_of_alive S.hV.neg (by simp [S.hV0]) S.hT hx
      have h1 := QuantumZipper.RS.isForwardSol_neg hu
      have e : (fun t => -(-V) t) = V := funext fun t => neg_neg _
      have h2 : IsForwardSol V ((-x : ℝ) : ℂ) T (fun t => -u t) := by
        rw [e] at h1; rwa [Complex.ofReal_neg]
      have hxJ : -x ∉ J₀ := fun h => hξJ ⟨-x, h, by
        simp only
        rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol h2 ⟨S.hT, le_rfl⟩, hus, hg]
        simp⟩
      refine alive (-x) _ h2 (by simp only [hus, hg, Pi.neg_apply]; push_cast; ring) (by linarith) ?_
      have h3 := Restart.FCAux79.forceBoundaryData_flow_left (κ := κ) pL pR (xL := yL) (xR := yR) S.hV S.hT hx0 hx
        (fun i hi => hxJ (hJy (Or.inr (Or.inl ⟨i, by linarith⟩)))) (fun i hi => hξb (Or.inr (Or.inl ⟨i, by
          simp only
          have : gImg (fun s => -V s) x T = -ξ - V T := hg
          rw [← hi, this]; ring⟩)))
      have h4 : -gImg (fun s => -V s) x T - V T = ξ := by
        have : gImg (fun s => -V s) x T = -ξ - V T := hg
        rw [this]; ring
      rw [h4] at h3
      exact h3
    · -- the flank
      left
      have hT0 := S.T_pos hl hr
      set x := bmap w V s T F ξ with hx
      have hxw : x ∉ Jw := fun h => hξw ⟨hl, h⟩
      simp only [hJw, mem_insert_iff, not_or] at hxw
      obtain ⟨hxr, hxl, hxj⟩ := hxw
      obtain ⟨d, hd, hdisc⟩ := S.exists_halfDisc hl
      refine ⟨x, d, hd, hxj, hdisc.trans S.image_subset, (S.tendsto_cmp hl).mono_right nhdsWithin_le_nhds, ?_, ?_⟩
      · refine (S.tendsto_arg hl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [S.lift_inv hy]
        rfl
      · have eL : (fun i => VL i s ω - W s ω) = fun i => -rightImg (fun t => -w t) (- -aL i) s - w s := by
          funext i; rw [hVL, hws, neg_neg]
        have eR : (fun i => VR i s ω - W s ω) = fun i => rightImg w (aR i) s - w s := by
          funext i; rw [hVR, hws]
        rcases lt_or_gt_of_ne hξ0 with hneg | hpos
        · have h1 := S.bmap_neg hT0 hl hneg
          have h2 := lt_of_le_of_ne (S.le_bmap hT0 hl hr) (Ne.symm hxl)
          rw [hb, Restart.FCAux79.forceBoundaryData_flow_slit_left pL pR S.hV S.hT hyL hneg hl, eL, eR]
          exact (Restart.FCAux79.forceBoundaryData_flow_slit_left ρL ρR (xL := fun i => -aL i) S.hW S.hs
            (fun i => neg_nonpos.2 (haL i)) h1 h2).symm
        · have h1 := S.bmap_pos hT0 hl hpos
          have h2 := lt_of_le_of_ne (S.bmap_le hT0 hl hr) hxr
          rw [hb, Restart.FCAux79.forceBoundaryData_flow_slit_right pL pR S.hV S.hT hyR hpos.le hr, eL, eR]
          exact (Restart.FCAux79.forceBoundaryData_flow_slit_right ρL ρR (xL := fun i => -aL i) S.hW S.hs
            haR h1.le h2).symm
  · -- right of the right image
    right
    obtain ⟨x, hx0, hx, hg⟩ := Restart.FCAux79.exists_alive_gImg_eq S.hV S.hT
      (show rightImg V 0 T < ξ + V T by unfold rgt at hr; linarith)
    obtain ⟨u, hu, hus⟩ := Restart.FCAux79.exists_isForwardSol_of_alive S.hV S.hV0 S.hT hx
    have hxJ : x ∉ J₀ := fun h => hξJ ⟨x, h, by
      simp only
      rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨S.hT, le_rfl⟩, hus, hg]
      simp⟩
    refine alive x _ hu (by rw [hus, hg]; push_cast; ring) hx0.ne' ?_
    have h3 := Restart.FCAux79.forceBoundaryData_flow_right (κ := κ) pL pR (xL := yL) (xR := yR) S.hV S.hT hx0 hx
      (fun j hj => hxJ (hJy (Or.inr (Or.inr ⟨j, hj⟩))))
    rw [hg, add_sub_cancel_right] at h3
    exact h3

end Faces

end Scene

end IGBlueprint.Lib.ExtYu
