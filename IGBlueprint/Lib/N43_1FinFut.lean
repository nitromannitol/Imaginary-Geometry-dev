import IGBlueprint.Lib.N43_1FinClr
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N27_4FinKit

/-!
# Node 43.1: the future of a stage in the chart of a cut

`Rst a b T`: the stage `b` is the stage `a` restarted at the time `T`. `Rst.future`: a point of the
future of `a` in the half-plane is the image under the chart of the cut of a point of `b` in the
half-plane. `path_stretch`: stretches of the path of a stage, read on the clock of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)
open IGBlueprint.Lib.PathMeasurable (raw raw_apply path_eq_raw good_of_generated)
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6PathTip IGBlueprint.Lib.N4_6Zip
open QuantumZipper (fwdMapInv fwdHull)

local notation "I" => unitInterval

/-- The trace with a real clock. -/
def tr (a : Stage) (t : ℝ) : ℂ := a.η t.toNNReal

structure Rst (a b : Stage) (T : ℝ≥0) : Prop where
  ga : a.generated
  gb : b.generated
  Wa : Continuous a.W
  Wb : Continuous b.W
  a0 : a.W 0 = 0
  b0 : b.W 0 = 0
  pos : 0 < T
  lt : (T : ℝ≥0∞) < a.life
  life : b.life = a.life - T
  shift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = a.W (T + s) - a.W T
  inj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}

namespace Rst

variable {a b : Stage} {T : ℝ≥0} (R : Rst a b T)
include R

theorem unzip_spec : ContinuousOn (a.zipChart T) (closure half) ∧
    ∀ z ∈ H, a.zipChart T (pt z) = pt (a.unzip T z) := by
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, -⟩ := exists_global_prefix R.ga R.Wa R.a0 R.lt
  have h1 := zipChart_of_global R.pos hγ hV hV0 hr hVE
  have hinv : fwdMapInv V T = a.unzip T := InteractingSLE.fwdMapInv_eq_of_eqOn T.coe_nonneg hr hVE
  refine ⟨h1.1, fun z hz => ?_⟩
  rw [h1.2 (subset_closure ⟨z, hz, rfl⟩), N6_3Inv.uzChart_pt hV hV0 T.coe_nonneg hz, hinv]

theorem drv : Continuous a.toDrive.realDriver ∧ a.toDrive.realDriver 0 = 0 := by
  refine ⟨R.Wa.comp continuous_real_toNNReal, ?_⟩
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero, R.a0]

theorem unzip_image : a.unzip T '' H = H \ fwdHull a.toDrive.realDriver T :=
  QuantumZipper.RS.image_fwdMapInv_H R.drv.1 R.drv.2 T.coe_nonneg

theorem unzip_inj : InjOn (a.unzip T) H := QuantumZipper.RS.injOn_fwdMapInv_H R.drv.1 R.drv.2 T.coe_nonneg

theorem unzip_diff : DifferentiableOn ℂ (a.unzip T) H :=
  QuantumZipper.RS.differentiableOn_fwdMapInv R.drv.1 R.drv.2 T.coe_nonneg

/-- **The future in the half-plane is the image of the restarted trace in the half-plane.** -/
theorem future {s : ℝ≥0} (hs : 0 < s) (hsl : ((T + s : ℝ≥0) : ℝ≥0∞) < a.life) (hH : a.η (T + s) ∈ H) :
    b.η s ∈ H ∧ a.unzip T (b.η s) = a.η (T + s) := by
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, -⟩ := exists_global_prefix R.ga R.Wa R.a0 R.lt
  obtain ⟨hc, hz⟩ := R.unzip_spec
  have htip : a.zipChart T (pt (b.η s)) = pt (a.η (T + s)) :=
    tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift s
  have hsb : (s : ℝ≥0∞) ≤ b.life := by
    rw [R.life]
    refine ENNReal.le_sub_of_add_le_left ENNReal.coe_ne_top ?_
    rw [← ENNReal.coe_add]; exact hsl.le
  have hbc : pt (b.η s) ∈ closure half := N1_1.pt_mem_cl (R.gb.2.1 s hsb)
  -- the point is a limit of the remaining domain
  have h1 : a.η (T + s) ∈ closure (a.unzip T '' H) := by
    have h2 : a.zipChart T (pt (b.η s)) ∈ closure (a.zipChart T '' half) :=
      hc.image_closure ⟨_, hbc, rfl⟩
    have h3 : a.zipChart T '' half = pt '' (a.unzip T '' H) := by
      show a.zipChart T '' (pt '' H) = _
      rw [image_image, image_image]
      exact image_congr hz
    rw [htip, h3] at h2
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image]
    exact h2
  -- it is off the past
  have h4 : a.η (T + s) ∉ a.η '' Icc 0 T := by
    rintro ⟨u, hu, h5⟩
    have h6 := R.inj (show ((u : ℝ≥0) : ℝ≥0∞) < a.life from (ENNReal.coe_le_coe.2 hu.2).trans_lt R.lt) hsl h5
    exact absurd (h6 ▸ hu.2 : T + s ≤ T) (not_le.2 (lt_add_of_pos_right T hs))
  have h5 : a.η (T + s) ∈ H \ fwdHull a.toDrive.realDriver T := by
    obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := R.ga.1.2.2 T R.lt
    have hcomp' : connectedComponentIn (H \ a.η '' Icc 0 T) z₀ = H \ fwdHull a.toDrive.realDriver T := hcomp
    have hcl : IsClosed (a.η '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn
      (R.ga.1.2.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans R.lt.le)).isClosed
    have ho : IsOpen (H \ a.η '' Icc 0 T) := QuantumZipper.isOpen_H.sdiff hcl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho _ ⟨hH, h4⟩
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 h1 ε hε
    rw [R.unzip_image, ← hcomp'] at hy
    have hyb : y ∈ ball (a.η (T + s)) ε := by rw [mem_ball, dist_comm]; exact hyd
    rw [← hcomp', connectedComponentIn_eq hy]
    exact (convex_ball _ ε).isPreconnected.subset_connectedComponentIn hyb hball (mem_ball_self hε)
  rw [← R.unzip_image] at h5
  obtain ⟨z, hzH, h6⟩ := h5
  have h7 : pt (b.η s) = pt z := zipChart_unique_interior R.pos hγ hV hV0 hr hVE ⟨z, hzH, rfl⟩ hbc
    (by rw [htip, hz z hzH, h6])
  rw [OnePoint.coe_injective h7]
  exact ⟨hzH, h6⟩

end Rst

/-- **Stretches of the path of a stage, on the clock of the path.** -/
theorem path_stretch {b : Stage} (hb : b.generated) {s s' s'' : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' < s'')
    (hi : InjOn (tr b) (Icc 0 s'')) :
    ∃ t t', 0 < t ∧ t < t' ∧ t' < 1 ∧ b.path.run t = pt (tr b s) ∧ b.path.part t t' = arc (tr b) s s' ∧
      (∀ x ∈ Ioc 0 t', ∃ y ∈ Ioc 0 s', b.path.run x = pt (tr b y)) ∧
      Curve.ofRaw (partOf (raw b) (s / (1 + s)) (s' / (1 + s'))) = arc (tr b) s s' := by
  have hη : Continuous b.η := N4_3Start.eta_continuous hb
  have hg := good_of_generated hb
  set p := raw b with hp
  set pr : ℝ → ℝ := fun x => x / (1 + x) with hpr
  have p1 : ∀ x, 0 ≤ x → pr x ∈ I ∧ pr x < 1 := fun x hx => by
    have h1 : 0 < 1 + x := by linarith
    have h2 : pr x < 1 := (div_lt_one h1).2 (by linarith)
    exact ⟨⟨div_nonneg hx h1.le, h2.le⟩, h2⟩
  have p2 : ∀ u, 0 ≤ u → u < 1 → ex p u = pt (tr b (u / (1 - u))) := fun u h0 h1 => by
    have hu : u ∈ I := ⟨h0, h1.le⟩
    rw [show ex p u = p ⟨u, hu⟩ from ex_coe p ⟨u, hu⟩, hp, raw_apply, ite_eq_left hg]
    show (if u < 1 then _ else _) = _
    rw [ite_eq_left h1]; rfl
  have p3 : ∀ x, 0 ≤ x → pr x / (1 - pr x) = x := fun x hx => by
    have h1 : (1 + x) ≠ 0 := by positivity
    simp only [hpr]; field_simp; ring
  have p4 : ∀ x, 0 ≤ x → ex p (pr x) = pt (tr b x) := fun x hx => by
    rw [p2 _ (p1 x hx).1.1 (p1 x hx).2, p3 x hx]
  have hmono : ∀ x y, 0 ≤ x → x < y → pr x < pr y := fun x y hx hxy => by
    simp only [hpr]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h0 : (0 : ℝ) ≤ s' := (hs.trans hss).le
  have hne : ∀ x y, x ∈ Icc 0 s'' → y ∈ Icc 0 s'' → x ≠ y → ex p (pr x) ≠ ex p (pr y) := fun x y hx hy hxy h => by
    rw [p4 x hx.1, p4 y hy.1] at h
    exact hxy (hi hx hy (OnePoint.coe_injective h))
  have m0 : (0 : ℝ) ∈ Icc 0 s'' := ⟨le_rfl, h0.trans hs'.le⟩
  have m1 : s ∈ Icc 0 s'' := ⟨hs.le, (hss.trans hs').le⟩
  have m2 : s' ∈ Icc 0 s'' := ⟨h0, hs'.le⟩
  have m3 : s'' ∈ Icc 0 s'' := ⟨h0.trans hs'.le, le_rfl⟩
  have hL : 0 < Curve.clock p 1 := clock_pos_of_ne (hne 0 s m0 m1 hs.ne)
  have hrun : ∀ x, b.path.run (phr p x) = ex p x := fun x => by
    rw [path_eq_raw hg]; exact run_phr hL x
  have hlt : ∀ x y, x ∈ Icc 0 s'' → y ∈ Icc 0 s'' → x < y → phr p (pr x) < phr p (pr y) := fun x y hx hy hxy =>
    lt_of_le_of_ne (monotone_phr p (hmono x y hx.1 hxy).le) fun h => hne x y hx hy hxy.ne (by
      rw [← hrun, ← hrun, h])
  have pr0 : pr 0 = 0 := by simp [hpr]
  have key : Curve.ofRaw (partOf p (pr s) (pr s')) = arc (tr b) s s' := by
    set x := pr s with hx
    set x' := pr s' with hx'
    have hxx : x < x' := hmono s s' hs.le hss
    have hx1 : x' < 1 := (p1 s' h0).2
    have hx0 : 0 ≤ x := (p1 s hs.le).1.1
    set v : ℝ → ℝ := fun u => x + (x' - x) * u with hv
    have v1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ v u ∧ v u ≤ x' := fun u hu =>
      ⟨add_nonneg hx0 (mul_nonneg (sub_pos.2 hxx).le hu.1), by simp only [hv]; nlinarith [hu.2]⟩
    set ψ : ℝ → ℝ := fun u => (v u / (1 - v u) - s) / (s' - s) with hψ
    have hd : 0 < s' - s := sub_pos.2 hss
    have hψ0 : ψ 0 = 0 := by simp only [hψ, hv, mul_zero, add_zero]; rw [hx, p3 s hs.le, sub_self, zero_div]
    have hψ1 : ψ 1 = 1 := by
      simp only [hψ, hv, mul_one, add_sub_cancel]; rw [hx', p3 s' h0, div_self hd.ne']
    have hψm : MonotoneOn ψ (Icc 0 1) := fun u hu u' hu' huu => by
      have h1 : v u ≤ v u' := by simp only [hv]; nlinarith
      have h2 := (v1 u hu).2.trans_lt hx1
      have h3 := (v1 u' hu').2.trans_lt hx1
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ s) hd.le
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [(v1 u hu).1]
    have hψc : ContinuousOn ψ (Icc 0 1) := by
      refine ((ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_).sub continuousOn_const).div_const _
      have := (v1 u hu).2; linarith
    have hψi : ψ '' Icc 0 1 = Icc 0 1 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨hψ0 ▸ hψm ⟨le_rfl, zero_le_one⟩ hu hu.1, hψ1 ▸ hψm hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
      · have := intermediate_value_Icc zero_le_one hψc
        rwa [hψ0, hψ1] at this
    have e1 := N27_4Fin.ofFun_reparam (f := fun u => tr b (v u / (1 - v u))) (g := fun u => tr b (s + (s' - s) * u))
      ((hη.comp continuous_real_toNNReal).comp (by fun_prop)).continuousOn hψm hψi (fun u _ => by
        show _ = tr b (s + (s' - s) * ((v u / (1 - v u) - s) / (s' - s)))
        rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel])
    show _ = Curve.ofFun fun u => pt (tr b (s + (s' - s) * u))
    rw [← e1]
    refine (N1_2.ofFun_eq_ofRaw fun u => ?_).symm
    rw [← ex_coe, ex_partOf _ u.2]
    exact p2 _ (v1 u u.2).1 ((v1 u u.2).2.trans_lt hx1)
  refine ⟨phr p (pr s), phr p (pr s'), ?_, hlt s s' m1 m2 hss, ?_, ?_, ?_, fun x hx => ?_, key⟩
  · have := hlt 0 s m0 m1 hs
    rwa [pr0, phr_zero hL] at this
  · exact (hlt s' s'' m2 m3 hs').trans_le (phr_mem p _).2
  · rw [hrun, p4 s hs.le]
  · rw [part_eq_partOf, path_eq_raw hg, ofRaw_part hL (p1 s hs.le).1 (p1 s' h0).1 (hmono s s' hs.le hss).le]
    exact key
  · obtain ⟨y, hy, rfl⟩ := exists_phr hL (a := 0) (b := pr s') (p1 s' h0).1.1
      (show x ∈ Icc _ _ from ⟨by rw [phr_zero hL]; exact hx.1.le, hx.2⟩)
    have hy1 : y < 1 := hy.2.trans_lt (p1 s' h0).2
    have hy0 : 0 < y := lt_of_le_of_ne hy.1 fun h => by
      have := hx.1; rw [← h, phr_zero hL] at this; exact lt_irrefl _ this
    refine ⟨y / (1 - y), ⟨div_pos hy0 (by linarith), ?_⟩, by rw [hrun, p2 y hy.1 hy1]⟩
    have h1 := hy.2
    simp only [hpr] at h1
    rw [div_le_iff₀ (by linarith)]
    rw [le_div_iff₀ (by linarith)] at h1
    linarith

end IGBlueprint.Lib.N43_1Fin
