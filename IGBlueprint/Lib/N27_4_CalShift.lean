import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_2Sector
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N17_2Window

/-!
# Node 27.4: integer-turn calibration of a `Sector` (revived from the retired `N27_4Caps`, for card 42)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Integer-turn shifting and calibration of `Sector` -/

def shiftSector (V : Sector) (n : ℤ) : Sector :=
  ⟨V.r, V.f, fun z w => V.turn z w + (n : ℝ) * fullTurn⟩

theorem pairLift_shiftSector {V : Sector} {K : Set ℂ} (hL : PairLift K V.f V.turn) (n : ℤ) :
    PairLift K (shiftSector V n).f (shiftSector V n).turn := by
  refine ⟨hL.1.add continuousOn_const, fun z hz w hw hzw => ?_⟩
  have h := hL.2 z hz w hw hzw
  refine ⟨?_, by simp [shiftSector, h.2]⟩
  exact (N29_1.argOf_add_int_mul n).2 h.1

theorem withLift_shiftSector {V : Sector} {α : ℂ → ℝ} (hW : V.withLift α) (n : ℤ) :
    (shiftSector V n).withLift (fun z => α z + (n : ℝ) * fullTurn) := by
  refine ⟨⟨hW.1.1.add continuousOn_const, fun z hz => ?_⟩, fun z hz => ?_⟩
  · exact (N29_1.argOf_add_int_mul n).2 (hW.1.2 z hz)
  · exact (hW.2 z hz).add_const ((n : ℝ) * fullTurn)

theorem realizes_shiftSector {V : Sector} {e : Side} {a b : Passage} {s t : ℝ} {x y : ℝ → ℝ}
    (hR : V.realizes e a b s t x y) (n : ℤ) :
    (shiftSector V n).realizes e a b s t x y := by
  obtain ⟨hr, hc, hi, hd, hL, ha0, hb0, tx, ty, hx, hy⟩ := hR
  exact ⟨hr, hc, hi, hd, pairLift_shiftSector hL n, ha0, hb0, tx, ty, hx, hy⟩

/-- Every `Sector` realizing `(e, a, b, s, t)` (where `b.localArc t`) admits an integer shift `n : ℤ`
such that `∀ᶠ v in 𝓝[<] t, b.arg v t - (shiftSector V n).turn (y v) 0 = e.select 0 π`. -/
theorem exists_calibrated_shift {V : Sector} {e : Side} {a b : Passage} {s t : ℝ} {x y : ℝ → ℝ}
    (hb : b.localArc t) (hR : V.realizes e a b s t x y) :
    ∃ n : ℤ, ∀ᶠ v in 𝓝[<] t, b.arg v t - (shiftSector V n).turn (y v) 0 = e.select 0 π := by
  obtain ⟨d, hd, hI, hcb, hib, hsec⟩ := hb
  obtain ⟨hr, hc, hi, hdiff, hL, ha0, hb0, tx, ty, hx, hy⟩ := hR
  -- Near `t⁻`, `y v ∈ e.ray` and `|y v| < V.r`, so `0 - y v` is a negative (resp. positive) real
  -- for `e = .right` (resp. `e = .left`), giving `ArgOf (e.select 0 π) (0 - y v)`.
  have hnear : ∀ᶠ v in 𝓝[<] t, v ∈ Ioo (t - d) t ∧ y v ∈ e.ray ∧ |y v| < V.r ∧
      V.f (y v) = b.pos v := by
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self t hd), hy,
      ty (Metric.ball_mem_nhds (0 : ℝ) hr)] with v hv hyv hball
    exact ⟨hv, hyv.1, by simpa [Real.dist_eq] using Metric.mem_ball.1 hball, hyv.2⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hnear
  have harg_diff : ∀ v ∈ Ioo δ t,
      ∃ n : ℤ, b.arg v t - V.turn (y v) 0 - e.select 0 π = n * fullTurn := by
    intro v hv
    obtain ⟨hvI, hyr, hy_lt, hfy⟩ := hδ_sub hv
    have hvt : v < t := hv.2
    have harg_b := hsec.2 (v, t) ⟨⟨hvI.1.le, hvI.2.le.trans (le_add_of_nonneg_right hd.le)⟩,
      ⟨sub_le_self t hd.le, le_add_of_nonneg_right hd.le⟩, hvt⟩
    have hy_ne : (y v : ℂ) ≠ 0 := by
      intro h0
      have h0' : y v = 0 := by exact_mod_cast h0
      have hpos : 0 < e.sign * y v := hyr
      rw [h0', mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hmem_y : (y v : ℂ) ∈ closure (halfDisk V.r) := N27_2.mem_sector hy_lt
    have hmem_0 : (0 : ℂ) ∈ closure (halfDisk V.r) := by
      simpa using N27_2.mem_sector (z := 0) (by simpa using hr)
    have harg_V := (hL.2 (y v : ℂ) hmem_y 0 hmem_0 hy_ne).1
    have harg_0y : ArgOf (e.select 0 Real.pi) (0 - (y v : ℂ)) := by
      rw [zero_sub]
      cases e with
      | left =>
        have hneg : y v < 0 := by have : 0 < (-1 : ℝ) * y v := hyr; linarith
        have hpos : 0 < -y v := by linarith
        refine ⟨by rw [show -(y v : ℂ) = ((-y v : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast hpos.ne', ?_⟩
        simp only [Side.select, ↓reduceIte, cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [show -(y v : ℂ) = ((-y v : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg hpos.le]
      | right =>
        have hpos : 0 < y v := by have : 0 < (1 : ℝ) * y v := hyr; linarith
        refine ⟨neg_ne_zero.2 (by exact_mod_cast hpos.ne'), ?_⟩
        simp only [Side.select, reduceCtorEq, ↓reduceIte, cis, Complex.exp_pi_mul_I, mul_neg_one]
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hprod := N29_1.argOf_product harg_V harg_0y
    have hmul_eq : ((V.f 0 - V.f (y v : ℂ)) / (0 - (y v : ℂ))) * (0 - (y v : ℂ)) =
        b.pos t - b.pos v := by
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hy_ne.symm), hb0, hfy]
    rw [hmul_eq] at hprod
    obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT harg_b
    obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT hprod
    refine ⟨n₁ - n₂, ?_⟩
    have e1 : (n₁ : ℝ) * fullTurn = b.arg v t - (b.pos t - b.pos v).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hn₁
    have e2 : (n₂ : ℝ) * fullTurn = (V.turn (y v : ℂ) 0 + e.select 0 Real.pi) -
        (b.pos t - b.pos v).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hn₂
    push_cast
    linarith
  -- `b.arg v t - V.turn (y v) 0 - e.select 0 π` is continuous on `Ioo δ t` (Wait: is `y` continuous?
  -- Yes! `V.f` is a continuous bijection on the compact set `closure (halfDisk V.r)`, so `V.f⁻¹` is continuous
  -- on `V.f '' closure (halfDisk V.r)`, hence `y v = (V.f⁻¹ (b.pos v)).re` is continuous on `Ioo δ t`!).
  have hy_cont : ContinuousOn y (Ioo δ t) := by
    have hK : IsCompact (closure (halfDisk V.r)) :=
      (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
    have hinv_cont : ContinuousOn (Function.invFunOn V.f (closure (halfDisk V.r)))
        (V.f '' closure (halfDisk V.r)) := by
      -- Direct proof via `Continuous.homeoOfEquivCompactToT2` on the compact set `closure (halfDisk V.r)`:
      intro w hw
      haveI : CompactSpace (closure (halfDisk V.r)) := isCompact_iff_compactSpace.1 hK
      let fsub : closure (halfDisk V.r) → V.f '' closure (halfDisk V.r) :=
        fun z => ⟨V.f z.1, ⟨z.1, z.2, rfl⟩⟩
      let eV : closure (halfDisk V.r) ≃ₜ V.f '' closure (halfDisk V.r) :=
        Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective fsub
            ⟨fun z₁ z₂ h => Subtype.ext (hi z₁.2 z₂.2 (congrArg Subtype.val h)),
             fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩)
          (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hc)
            (fun z => ⟨z.1, z.2, rfl⟩))
      have hinv_eq : ∀ (u : ℂ) (hu : u ∈ V.f '' closure (halfDisk V.r)),
          Function.invFunOn V.f (closure (halfDisk V.r)) u = (eV.symm ⟨u, hu⟩).1 := by
        intro u hu
        obtain ⟨z, hz, rfl⟩ := hu
        have h1 : eV ⟨z, hz⟩ = ⟨V.f z, ⟨z, hz, rfl⟩⟩ := rfl
        have h2 : eV.symm ⟨V.f z, ⟨z, hz, rfl⟩⟩ = ⟨z, hz⟩ := by rw [← h1, eV.symm_apply_apply]
        rw [h2, hi.leftInvOn_invFunOn hz]
      have hcont_symm : ContinuousOn (fun u => if h : u ∈ V.f '' closure (halfDisk V.r)
          then (eV.symm ⟨u, h⟩).1 else 0) (V.f '' closure (halfDisk V.r)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp eV.symm.continuous).congr fun u => by
          change (eV.symm u).1 = if h : u.1 ∈ V.f '' closure (halfDisk V.r) then (eV.symm ⟨u.1, h⟩).1 else 0
          rw [dif_pos u.property]
      exact (hcont_symm.congr fun u hu => by rw [dif_pos hu, hinv_eq u hu]) w hw
    have hb_maps : MapsTo b.pos (Ioo δ t) (V.f '' closure (halfDisk V.r)) := fun v hv => by
      obtain ⟨-, -, hy_lt, hfy⟩ := hδ_sub hv
      exact ⟨(y v : ℂ), N27_2.mem_sector hy_lt, hfy⟩
    have hcomp : ContinuousOn (fun v => (Function.invFunOn V.f (closure (halfDisk V.r)) (b.pos v)).re)
        (Ioo δ t) :=
      Complex.continuous_re.comp_continuousOn
        (hinv_cont.comp (hcb.mono fun v hv => ⟨(hδ_sub hv).1.1.le, (hδ_sub hv).1.2.le.trans
          (le_add_of_nonneg_right hd.le)⟩) hb_maps)
    refine hcomp.congr fun v hv => ?_
    obtain ⟨-, -, hy_lt, hfy⟩ := hδ_sub hv
    dsimp only
    rw [← hfy, hi.leftInvOn_invFunOn (N27_2.mem_sector hy_lt), Complex.ofReal_re]
  have hdiff_cont : ContinuousOn (fun v => b.arg v t - V.turn (y v : ℂ) 0 - e.select 0 Real.pi)
      (Ioo δ t) := by
    have hc1 : ContinuousOn (fun v => b.arg v t) (Ioo δ t) :=
      hsec.1.comp (continuousOn_id.prodMk continuousOn_const) fun v hv =>
        ⟨⟨(hδ_sub hv).1.1.le, (hδ_sub hv).1.2.le.trans (le_add_of_nonneg_right hd.le)⟩,
         ⟨sub_le_self t hd.le, le_add_of_nonneg_right hd.le⟩, hv.2⟩
    have hc2 : ContinuousOn (fun v => V.turn (y v : ℂ) 0) (Ioo δ t) :=
      hL.1.comp ((Complex.continuous_ofReal.comp_continuousOn hy_cont).prodMk continuousOn_const)
        fun v hv => by
          obtain ⟨-, hyr, hy_lt, -⟩ := hδ_sub hv
          have hy_ne : (y v : ℂ) ≠ 0 := fun h0 => by
            have h0' : y v = 0 := by exact_mod_cast h0
            have hpos : 0 < e.sign * y v := hyr
            rw [h0', mul_zero] at hpos; exact lt_irrefl 0 hpos
          exact ⟨N27_2.mem_sector hy_lt, by simpa using N27_2.mem_sector (z := 0) (by simpa using hr), hy_ne⟩
    exact (hc1.sub hc2).sub continuousOn_const
  have hlt_δ : δ < t := hδ
  obtain ⟨v₀, hv₀⟩ := nonempty_Ioo.2 hlt_δ
  obtain ⟨n, hn⟩ := harg_diff v₀ hv₀
  refine ⟨n, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hlt_δ] with v hv
  have hconst := N29_1.connected_turn_constant isPreconnected_Ioo hdiff_cont harg_diff hv hv₀
  rw [hn] at hconst
  change b.arg v t - (V.turn (y v : ℂ) 0 + (n : ℝ) * fullTurn) = e.select 0 Real.pi
  linarith



end IGBlueprint.Lib.N27_4
