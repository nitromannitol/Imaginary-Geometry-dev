import IGBlueprint.Lib.N64_8FinRgk
import IGBlueprint.Lib.N24_1FinCrv

/-!
# Node 72.6, `RoughStep`: the beginning of the path in an opening

`nsp_part`: a beginning of a curve without simple pieces has no simple pieces. `rw_cut`: if the path which is read in an opening (24.1) has no simple
piece, then no short early piece of the radial path is on a simple arc (`N64_8Fin.RW`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Rgh

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N24_1Fin (Reg Geo)
open IGBlueprint.Lib.N64_8Fin (RW arc_map tip_moves piece_nt)

local notation "I" => unitInterval

/-- **The beginning of a curve without simple pieces.** -/
theorem nsp_part {c : Curve} (h : NoSimplePiece c) {σ : ℝ} (hσ : σ ∈ Ioc (0:ℝ) 1) : NoSimplePiece (c.part 0 σ) := by
  intro u v hu huv hv d hd hsub
  have hv1 : σ * v < 1 := by nlinarith [hσ.1, hσ.2]
  refine h (σ * u) (σ * v) (mul_nonneg hσ.1.le hu) (mul_lt_mul_of_pos_left huv hσ.1) hv1 d hd (Subset.trans ?_ hsub)
  rw [N15_1.trace_part c (mul_nonneg hσ.1.le hu) (mul_lt_mul_of_pos_left huv hσ.1).le hv1.le, N15_1.trace_part _ hu huv.le hv.le]
  rintro _ ⟨x, hx, rfl⟩
  have h1 : u ≤ x / σ := (le_div_iff₀' hσ.1).2 hx.1
  have h2 : x / σ ≤ v := (div_le_iff₀' hσ.1).2 hx.2
  refine ⟨x / σ, ⟨h1, h2⟩, ?_⟩
  rw [N17_1Fin.part_run c ⟨hσ.1.le, hσ.2⟩ ⟨hu.trans h1, h2.trans hv.le⟩, mul_div_cancel₀ _ hσ.1.ne']

variable {o : Opening} {r : Radial}

/-- **The beginning of the path**, read in the opening. -/
theorem rw_cut (h : Reg o r) (g : Geo o) (hA : AllGen r.W) (hn : NoSimplePiece (o.cut r)) : RW r.W := by
  obtain ⟨hT0, -, -, hne⟩ := h.exit_spec g.z_big g.R_pos
  set T : ℝ≥0 := o.time r with hT
  have hT' : (0:ℝ) < T := hT0
  let F : ℝ → Sph := fun t => pt (o.inv (radialTip r.W ((T:ℝ) * t).toNNReal))
  have hF : ContinuousOn F (Icc 0 1) := continuousOn_iff_continuous_domRestrict.2 (N24_1Fin.continuous_open h g)
  have hcut : o.cut r = Curve.ofFun F := rfl
  rw [hcut] at hn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hFs : ∀ s : ℝ≥0, F ((s:ℝ) / T) = pt (o.inv (radialTip r.W s)) := fun s => by
    show pt (o.inv (radialTip r.W ((T:ℝ) * ((s:ℝ) / T)).toNNReal)) = _
    rw [mul_div_cancel₀ _ hT'.ne', Real.toNNReal_coe]
  have hsI : ∀ s ≤ T, (s:ℝ) / T ∈ Icc (0:ℝ) 1 := fun s hs => ⟨by positivity, (div_le_one hT').2 hs⟩
  -- the opening is injective on the path
  have hinj : ∀ s ≤ T, ∀ t ≤ T, o.inv (radialTip r.W s) = o.inv (radialTip r.W t) → radialTip r.W s = radialTip r.W t := fun s hs t ht e => by
    rw [← N24_1Fin.f_inv g.z_pos (hne s hs), e, N24_1Fin.f_inv g.z_pos (hne t ht)]
  have hst : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => by
    have h1 : (T * a.toNNReal : ℝ≥0) < T * b.toNNReal := mul_lt_mul_of_pos_left ((Real.toNNReal_lt_toNNReal_iff_of_nonneg ha).2 hab) hT0
    obtain ⟨s, hs, h2⟩ := tip_moves hA h1
    have ea : ((T * a.toNNReal : ℝ≥0) : ℝ) = T * a := by rw [NNReal.coe_mul, Real.coe_toNNReal _ ha]
    have eb : ((T * b.toNNReal : ℝ≥0) : ℝ) = T * b := by rw [NNReal.coe_mul, Real.coe_toNNReal _ (ha.trans hab.le)]
    have hb' : T * b.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, eb]; exact mul_le_of_le_one_right hT'.le hb
    have h3 : (T:ℝ) * a ≤ s := by rw [← ea]; exact hs.1
    have h4 : (s:ℝ) ≤ T * b := by rw [← eb]; exact hs.2
    refine ⟨(s:ℝ) / T, ⟨(le_div_iff₀' hT').2 h3, (div_le_iff₀' hT').2 h4⟩, fun e => h2 ?_⟩
    have ea' : F a = pt (o.inv (radialTip r.W (T * a.toNNReal))) := by
      rw [← hFs, ea, mul_div_cancel_left₀ _ hT'.ne']
    rw [hFs, ea'] at e
    exact hinj _ (hs.2.trans hb') _ (h1.le.trans hb') (OnePoint.coe_injective e)
  obtain ⟨n, hn1⟩ := exists_nat_one_div_lt hT'
  refine ⟨n, fun p q hpq hq d hd hsub => ?_⟩
  have hqT : q < T := NNReal.coe_lt_coe.1 (hq.trans_lt hn1)
  have hpI := hsI p (hpq.le.trans hqT.le)
  have hqI := hsI q hqT.le
  have hpq' : (p:ℝ) / T < (q:ℝ) / T := div_lt_div_of_pos_right (NNReal.coe_lt_coe.2 hpq) hT'
  set E := (fun s => pt (radialTip r.W s)) '' Icc p q with hE
  have hc : Continuous fun s => pt (radialTip r.W s) := OnePoint.continuous_coe.comp h.tip_cont
  obtain ⟨d', hd', hdt⟩ := arc_map hd (E := E) (isCompact_Icc.image hc) ((isConnected_Icc hpq.le).image _ hc.continuousOn) (piece_nt hA hpq) hsub
    (Φ := fun x => pt (o.inv (value x)))
    (by
      rintro _ ⟨s, hs, rfl⟩
      have h1 : ContinuousAt o.inv (value (pt (radialTip r.W s))) := by
        have h2 : value (pt (radialTip r.W s)) - o.poleImage ≠ 0 := sub_ne_zero.2 (hne s (hs.2.trans hqT.le))
        unfold Opening.inv
        exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) h2
      exact (OnePoint.continuous_coe.continuousAt.comp (h1.comp N59_2Fin.continuousAt_value)).continuousWithinAt)
    (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
      exact congrArg pt (hinj s (hs.2.trans hqT.le) t (ht.2.trans hqT.le) (OnePoint.coe_injective e)))
  have hφ1 : φ ((q:ℝ) / T) < 1 := by
    have h1 := hst hqI ⟨zero_le_one, le_rfl⟩ ((div_lt_one hT').2 (NNReal.coe_lt_coe.2 hqT))
    rwa [hφ.toClk.one] at h1
  refine hn _ _ (hφ.maps hpI).1 (hst hpI hqI hpq') hφ1 d' hd' ?_
  rw [N15_1.trace_part _ (hφ.maps hpI).1 (hst hpI hqI hpq').le hφ1.le, hdt]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hpq'.le (hφ.toClk.cont.mono (Icc_subset_Icc hpI.1 hqI.2)) hy
  have hx0 : 0 ≤ x := hpI.1.trans hx.1
  have h1 : (p:ℝ) ≤ T * x := (div_le_iff₀' hT').1 hx.1
  have h2 : (T:ℝ) * x ≤ q := (le_div_iff₀' hT').1 hx.2
  rw [hφ.run x ⟨hx0, hx.2.trans hqI.2⟩]
  exact ⟨_, ⟨((T:ℝ) * x).toNNReal, ⟨NNReal.le_toNNReal_of_coe_le h1, Real.toNNReal_le_iff_le_coe.2 h2⟩, rfl⟩, rfl⟩

end IGBlueprint.Lib.N72_6Fin.Rgh
