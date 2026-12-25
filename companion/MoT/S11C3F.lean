import MoT.S11C3E

/-!
# 11.C3, part F: what the normalized charts read

For a good curve the normalized chart is a chart of 11.J (`Pick.spec`). The field in the chart near `0` depends on the given field only near `0`
(`Pick.X_near`), on the event `Ev` that the chart does not leave a ball. All readings of a sample are taken on this event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical ENNReal

namespace MoT.S11C3

open Anc Sk11 S13C2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ : ℝ} {𝒢 : Set Curve} {s : Side} {c : Curve} {η : ℝ → ℂ} {p r ρ R : ℝ}

/-- Fields which agree near `0` agree on the test functions which live there. -/
theorem near_apply {g g' : HField} (h : near r g = near r g') {φ : HTest} (hφ : tsupport φ ⊆ Metric.ball 0 r) : g φ = g' φ := by
  have hs : tsupport φ ⊆ points (ballWin hWin r) := fun z hz => S11ZA.mem_ballWin.2 ⟨mem_ball_zero_iff.1 (hφ hz), φ.tsupport_subset hz⟩
  let φ' : Test (ballWin hWin r) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have e : ∀ k : HField, near r k φ' = k φ := fun k => by
    unfold near
    rw [S03F1.restrict_eval (S11ZG.ballWin_le hWin r)]
    exact congrArg k (DFunLike.ext _ _ fun z => S03F1.asTest_apply (S11ZG.ballWin_le hWin r) φ' z)
  rw [← e, ← e, h]

namespace Pick

variable (S : Pick γ 𝒢)

theorem spec (hc : c ∈ 𝒢) (hη : IsSimpleChord η) (h : Par η c) (s : Side) (hp : 0 < p) :
    S11J.Chart (S11J.sideComp η s) s.sign (s.sign * p) (S.cht s p c) ∧
    (∀ z ∈ QuantumZipper.Hbar, Tendsto (S.cht s p c) (𝓝[H] z) (𝓝 (S.cht s p c z))) ∧
    (∀ z ∈ QuantumZipper.Hbar, extendFrom H (S.cht s p c) z = S.cht s p c z) ∧
    ∃ w : Piece, Whole η c s w ∧ w.F = S.F s c ∧ w.u s.opp = S.tim s c := by
  obtain ⟨w, h1, h2, h3⟩ := S.piece hc s
  have hw := whole hη h h1
  obtain ⟨r, rm, ri, hr⟩ := hw.ray
  obtain ⟨x, hx, rfl⟩ := ri.symm.subset hp
  rw [h2] at hr
  have hl : S.lam s c (r x) = x := S.lam_eq rm hr hx
  have e : S.cht s (r x) c = fun z => localCoord w.F (S.lam s c (r x) * z) := by rw [h2]; rfl
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_, w, hw, h2, h3⟩
  · rw [e]; exact hw.chart hη h (S.lam_pos s c _) (by rw [hl, h2]; exact hr x hx)
  · rw [e]; exact hw.tendsto hη h (S.lam_pos s c _) hz
  · rw [e]; exact hw.ext_eq hη h (S.lam_pos s c _) hz

theorem conf (hc : c ∈ 𝒢) (hη : IsSimpleChord η) (h : Par η c) (s : Side) (hp : 0 < p) : Conf (S.cht s p c) hWin hWin := by
  obtain ⟨w, h1, h2, h3⟩ := S.piece hc s
  have hw := whole hη h h1
  have h4 := (S.spec hc hη h s hp).1
  refine ⟨h4.diff, h4.bij.injOn, fun z hz => ?_⟩
  have h5 := hw.bij.mapsTo ⟨_, scale_H (S.lam_pos s c p) hz, rfl⟩
  obtain ⟨z0, -, e⟩ := h1.1
  have h6 : w.F (pt (S.lam s c p * z)) ∈ half := (connectedComponentIn_subset _ _ (e ▸ h5)).1
  rw [h2] at h6
  obtain ⟨v, hv, e⟩ := h6
  show localCoord (S.F s c) (S.lam s c p * z) ∈ H
  show value (S.F s c (pt (S.lam s c p * z))) ∈ H
  rw [← e]; exact hv

/-- The field in the normalized chart. -/
theorem X_eq (hc : c ∈ 𝒢) (s : Side) (p : ℝ) (g : HField) : S.X s p (g, c) = chg γ hWin (S.cht s p c) g := by
  obtain ⟨z, hz⟩ := S.code s c hc
  have hcf : Conf (localCoord (S.q s c).map) hWin hWin :=
    ⟨hz.conf.1, hz.conf.2.injOn, fun v hv => (S05M2.cpt_sub _ _ (hz.conf.2.mapsTo hv)).1⟩
  show chg γ hWin (mulChart (S.lam s c p)) (S.Φ s (g, c)) = _
  rw [S.field s c hc, chg_comp γ hcf (conf_mul_half (S.lam_pos s c p))]
  rfl

/-- **The field in the chart near `0` depends only on the field near `0`.** -/
theorem X_near (hc : c ∈ 𝒢) (hη : IsSimpleChord η) (h : Par η c) (s : Side) (hp : 0 < p)
    (hb : ∀ z ∈ H, ‖z‖ < ρ → ‖S.cht s p c z‖ < R) {g g' : HField} (hg : near R g = near R g') :
    near ρ (S.X s p (g, c)) = near ρ (S.X s p (g', c)) := by
  have hf := S.conf hc hη h s hp
  have hf' : Conf (S.cht s p c) (ballWin hWin ρ) (ballWin hWin R) :=
    ⟨hf.diff.mono (S11ZG.ballWin_le hWin ρ), hf.inj.mono (S11ZG.ballWin_le hWin ρ), fun z hz => by
      obtain ⟨h1, h2⟩ := S11ZA.mem_ballWin.1 hz
      exact S11ZA.mem_ballWin.2 ⟨hb z h2 h1, hf.maps h2⟩⟩
  have e : ∀ k : HField, near ρ (chg γ hWin (S.cht s p c) k) = chg γ (ballWin hWin ρ) (S.cht s p c) (near R k) := fun k =>
    (S03S2.rest_chg γ hf (S11ZG.ballWin_le hWin ρ) k).trans (S03S2.chg_rest γ hf' (S11ZG.ballWin_le hWin R) k).symm
  rw [S.X_eq hc, S.X_eq hc, e, e, hg]

/-! ## The event on which the charts are read -/

/-- The normalization of the two charts: one on the left, the point at length one on the right. -/
def _root_.MoT.S11C3.nrm (γ R : ℝ) (g : HField) (s : Side) : ℝ := s.select 1 (zoomScale γ (.len .right) R 0 g)

theorem _root_.MoT.S11C3.nrm_left (γ R : ℝ) (g : HField) : nrm γ R g .left = 1 := by simp [nrm, Side.select]
theorem _root_.MoT.S11C3.nrm_right (γ R : ℝ) (g : HField) : nrm γ R g .right = zoomScale γ (.len .right) R 0 g := by simp [nrm, Side.select]

theorem _root_.MoT.S11C3.nrm_pos (γ R : ℝ) (g : HField) (s : Side) : 0 < nrm γ R g s := by
  cases s
  · rw [nrm_left]; exact one_pos
  · rw [nrm_right]; exact S11ZA.zoomScale_pos _ _ _ _

theorem _root_.MoT.S11C3.nrm_near {g g' : HField} (h : near R g = near R g') : nrm γ R g = nrm γ R g' := by
  funext s; cases s
  · rw [nrm_left, nrm_left]
  · rw [nrm_right, nrm_right]; exact S11ZA.zoomScale_near .right R 0 h

theorem _root_.MoT.S11C3.measurable_nrm (γ R : ℝ) (s : Side) : Measurable fun g => nrm γ R g s := by
  cases s
  · simp only [nrm_left]; exact measurable_const
  · simp only [nrm_right]; exact S11ZA2.measurable_zoomScale γ .right R 0

/-- The size on the right is large, and both charts take the half-disk of radius `ρ` into the disk of radius `R/2`. -/
def Ev (ρ R : ℝ) : Set (HField × Curve) := {x | x.2 ∈ 𝒢 ∧ 1 < (Gauge.len .right).size γ (Metric.ball 0 R) x.1 (R / 2) ∧
  ∀ s : Side, ∀ j : ℕ, TopologicalSpace.denseSeq ℂ j ∈ H → ‖TopologicalSpace.denseSeq ℂ j‖ < ρ →
    ‖S.cht s (nrm γ R x.1 s) x.2 (TopologicalSpace.denseSeq ℂ j)‖ ≤ R / 2}

theorem measurable_cht' (s : Side) (R : ℝ) {z : ℂ} (hz : z ∈ H) : Measurable fun x : HField × Curve => S.cht s (nrm γ R x.1 s) x.2 z := by
  have h1 : Measurable fun x : HField × Curve => (nrm γ R x.1 s, x.2) := ((measurable_nrm γ R s).comp measurable_fst).prodMk measurable_snd
  have h2 := (S.measurable_cht s hz).comp h1
  exact h2

theorem measurable_X' (s : Side) (R : ℝ) : Measurable fun x : HField × Curve => S.X s (nrm γ R x.1 s) x := by
  have h1 : Measurable fun x : HField × Curve => (nrm γ R x.1 s, x) := ((measurable_nrm γ R s).comp measurable_fst).prodMk measurable_id
  have h2 := (S.measurable_X s).comp h1
  exact h2

theorem measurable_Ev (h𝒢 : MeasurableSet 𝒢) (ρ R : ℝ) : MeasurableSet (S.Ev ρ R) := by
  have : Countable Side := countable_side
  have h1 : Measurable fun x : HField × Curve => (Gauge.len .right).size γ (Metric.ball 0 R) x.1 (R / 2) :=
    (S11ZA.measurable_size (γ := γ) .right (R / 2)).comp (measurable_const.prodMk measurable_fst)
  refine (measurable_snd h𝒢).inter ((measurableSet_lt measurable_const h1).inter ?_)
  have e : {x : HField × Curve | ∀ s : Side, ∀ j : ℕ, TopologicalSpace.denseSeq ℂ j ∈ H → ‖TopologicalSpace.denseSeq ℂ j‖ < ρ →
      ‖S.cht s (nrm γ R x.1 s) x.2 (TopologicalSpace.denseSeq ℂ j)‖ ≤ R / 2} = ⋂ (s : Side) (j : ℕ) (_ : TopologicalSpace.denseSeq ℂ j ∈ H)
        (_ : ‖TopologicalSpace.denseSeq ℂ j‖ < ρ), {x | ‖S.cht s (nrm γ R x.1 s) x.2 (TopologicalSpace.denseSeq ℂ j)‖ ≤ R / 2} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq]
  show MeasurableSet {x : HField × Curve | _}
  rw [e]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (S.measurable_cht' s R hj).norm measurable_const

variable {S} {g g' : HField}

/-- On the event the charts are bounded. -/
theorem ev_bound (hx : (g, c) ∈ S.Ev ρ R) (hη : IsSimpleChord η) (h : Par η c) (s : Side) {z : ℂ} (hz : z ∈ H) (hzρ : ‖z‖ < ρ) :
    ‖S.cht s (nrm γ R g s) c z‖ ≤ R / 2 := by
  obtain ⟨hc, -, h3⟩ := hx
  have hcont : ContinuousOn (S.cht s (nrm γ R g s) c) H := (S.spec hc hη h s (nrm_pos γ R g s)).1.diff.continuousOn
  by_contra hcon
  have hO : IsOpen (H ∩ Metric.ball 0 ρ ∩ {z | R / 2 < ‖S.cht s (nrm γ R g s) c z‖}) := by
    have hO' : IsOpen (H ∩ Metric.ball (0 : ℂ) ρ) := hWin.isOpen.inter Metric.isOpen_ball
    exact (hcont.norm.mono inter_subset_left).isOpen_inter_preimage hO' isOpen_Ioi
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hO ⟨z, ⟨hz, mem_ball_zero_iff.2 hzρ⟩, not_le.1 hcon⟩
  exact absurd (h3 s j hj.1.1 (mem_ball_zero_iff.1 hj.1.2)) (not_le.2 hj.2)

theorem ev_near (hx : (g, c) ∈ S.Ev ρ R) (hg : near R g = near R g') : (g', c) ∈ S.Ev ρ R := by
  refine ⟨hx.1, ?_, ?_⟩
  · show 1 < (Gauge.len .right).size γ (Metric.ball 0 R) g' (R / 2)
    rw [← S11ZA.size_near .right R hg]; exact hx.2.1
  · show ∀ s : Side, ∀ j : ℕ, _
    rw [← nrm_near (γ := γ) hg]; exact hx.2.2

/-- On the event the two fields near `0` depend only on the field in the disk of radius `R`. -/
theorem ev_X (hx : (g, c) ∈ S.Ev ρ R) (hR : 0 < R) (hη : IsSimpleChord η) (h : Par η c) (hg : near R g = near R g') (s : Side) :
    near ρ (S.X s (nrm γ R g s) (g, c)) = near ρ (S.X s (nrm γ R g' s) (g', c)) := by
  rw [← nrm_near (γ := γ) hg]
  exact S.X_near hx.1 hη h s (nrm_pos γ R g s) (fun z hz hzρ => (ev_bound hx hη h s hz hzρ).trans_lt (by linarith)) hg

end Pick

end MoT.S11C3
