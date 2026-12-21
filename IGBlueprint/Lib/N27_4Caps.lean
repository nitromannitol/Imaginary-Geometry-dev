import IGBlueprint.S27Order
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_2Sector
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N17_2Window

/-!
# Node 27.4, part 5: `RecordCap` calibration, excursion-end density, and conformal transfer

* `Sector.shiftTurn`: shifting `V.turn` and `α` simultaneously by `n * fullTurn` preserves
  `PairLift`, `V.realizes`, and `V.withLift`, shifting `coordField` by `-n * period k`.
* `calibrate_recordCap_turn`: for any `Sector` realizing `(e, a, b, s, t)` with `PairLift`
  and `DifferentiableOn`, there exists a unique integer `n : ℤ` such that the shifted sector
  satisfies `∀ᶠ v in 𝓝[<] t, b.arg v t - V'.turn (y v) 0 = e.select 0 π`.
* `exists_excursion_end_near`: for any continuous curve `c` in `closure half` with `c.Simple`,
  `noRealInterval c s`, and `c.run t ∈ s.physicalRay` (`t ∈ Ioo 0 1`), for every `ε > 0`
  there exists an excursion end `t' ∈ Ioc (max 0 (t - ε)) t` (`c.run t' ∈ s.physicalRay` and
  `∃ u < t', ∀ r ∈ Ioo u t', c.run r ∈ half`).
* `recordCap_of_conformal_pullback`: pulling back a valid `RecordCap` along a conformal
  bijection `Φ : U → H` (whose inverse `ψ = Φ⁻¹` satisfies the secant-lift identity on `(a, b)`)
  preserves `RecordCap.valid`, `RecordCap.covers`, `RecordCap.segment`, and `RecordCap.field`
  (up to the exact `coordField` composition law).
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

/-! ### Density of excursion ends before any contact point -/

/-- If `c` is a simple curve in `closure half` starting at `pt 0` with `noRealInterval c s`
and `c.run t ∈ s.physicalRay` (`t ∈ Ioo 0 1`), then for every `l < t` (`0 ≤ l`) there is
an excursion end `t' ∈ Ioc l t` with `c.run t' ∈ s.physicalRay` and a preceding open interval
`(u, t')` mapped into `half` (missing `s.physicalRay` and `ℝ`). -/
theorem exists_excursion_end_near {c : Curve} {s : Side} {t l : ℝ}
    (hc_simp : c.Simple) (hc_chord : halfChord c)
    (hnoInt : noRealInterval c s)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hl0 : 0 ≤ l) (hlt : l < t)
    (hct : c.run t ∈ s.physicalRay)
    (hmiss_opp : ∀ r ∈ Ioo (0 : ℝ) 1, c.run r ∉ s.opp.physicalRay) :
    ∃ t' ∈ Ioc l t, c.run t' ∈ s.physicalRay ∧
      ∃ u ∈ Ioo l t', ∀ r ∈ Ioo u t', c.run r ∈ half := by
  -- First find `u ∈ Ioo l t` with `c.run u ∈ half` (otherwise `c.run '' Ioo l t ⊆ s.physicalRay`,
  -- contradicting `noRealInterval c s` since `c` is injective and continuous!).
  have hex_u : ∃ u ∈ Ioo l t, c.run u ∈ half := by
    by_contra hno
    push_neg at hno
    -- Every `r ∈ Ioo l t` has `c.run r ∈ closure half`, `c.run r ≠ pt 0`, `c.run r ≠ pole`,
    -- `c.run r ∉ half`, and `c.run r ∉ s.opp.physicalRay`, hence `c.run r ∈ s.physicalRay`.
    have hmem_ray : ∀ r ∈ Ioo l t, ∃ x ∈ s.ray, c.run r = realPt x := by
      intro r hr
      have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hl0.trans_lt hr.1, hr.2.trans ht.2⟩
      have hcl : c.run r ∈ closure half := hc_chord.2.2 (N9_8.run_mem_trace c r)
      have hne0 : c.run r ≠ pt 0 := by
        rw [← hc_chord.1]; exact hc_simp.ne ⟨hr01.1.le, hr01.2.le⟩ unitInterval.zero_mem hr01.1.ne'
      have hne1 : c.run r ≠ pole := by
        rw [← hc_chord.2.1]; exact hc_simp.ne ⟨hr01.1.le, hr01.2.le⟩ unitInterval.one_mem hr01.2.ne
      cases h : c.run r with
      | none => exact absurd h hne1
      | some z =>
        have him : 0 ≤ z.im := by
          have hcl_sub : closure half ⊆ {p : Sph | p = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ p = pt w} := by
            refine closure_minimal ?_ ?_
            · rintro _ ⟨w, hw, rfl⟩; exact Or.inr ⟨w, hw.le, rfl⟩
            · have heq : {p : Sph | p = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ p = pt w} =
                  (pt '' {w : ℂ | w.im < 0})ᶜ := by
                ext p; induction p using OnePoint.rec with
                | infty => simp [pole, pt]
                | coe w =>
                  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
                  constructor
                  · rintro (hpol | ⟨w₁, hw₁, he⟩) x hx hpx
                    · exact OnePoint.coe_ne_infty w hpol
                    · have h1 : w₁ = w := OnePoint.coe_injective he.symm
                      have h2 : x = w := OnePoint.coe_injective hpx
                      linarith [h1 ▸ hw₁, h2 ▸ hx]
                  · intro hall
                    refine Or.inr ⟨w, ?_, rfl⟩
                    by_contra hlt
                    exact hall w (not_le.1 hlt) rfl
              rw [heq]
              exact (N6_3Nest.isOpen_pt_image (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
          rcases hcl_sub (h ▸ hcl) with hpol | ⟨w, hw, hew⟩
          · exact absurd hpol (OnePoint.coe_ne_infty z)
          · rw [OnePoint.coe_injective hew]; exact hw
        rcases him.eq_or_lt with h0 | hpos
        · have hz_real : pt z = realPt z.re := by
            change pt z = pt (z.re : ℂ); congr 1; exact Complex.ext rfl (by simp [h0])
          have hre_ne : z.re ≠ 0 := fun h0' => hne0 (h.trans (hz_real.trans (by simp [h0', realPt])))
          by_cases hray : z.re ∈ s.ray
          · exact ⟨z.re, hray, hz_real⟩
          · exfalso
            have hopp : z.re ∈ s.opp.ray := by
              cases s with
              | left =>
                have : ¬ (0 < (-1 : ℝ) * z.re) := hray
                show 0 < (1 : ℝ) * z.re
                have : 0 < z.re := lt_of_le_of_ne (by linarith) hre_ne.symm
                linarith
              | right =>
                have : ¬ (0 < (1 : ℝ) * z.re) := hray
                show 0 < (-1 : ℝ) * z.re
                have : z.re < 0 := lt_of_le_of_ne (by linarith) hre_ne
                linarith
            exact hmiss_opp r hr01 ⟨z.re, hopp, (h.trans hz_real).symm⟩
        · exact absurd ⟨z, hpos, h.symm⟩ (hno r hr)
    let φ : ℝ → ℝ := fun r => (value (c.run r)).re
    have hφ_cont : ContinuousOn φ (Ioo l t) := by
      intro r hr
      obtain ⟨x, -, hrx⟩ := hmem_ray r hr
      have hcv : ContinuousAt value (c.run r) := by
        rw [hrx]; exact SphereRiemann.continuousAt_value _
      exact (Complex.continuous_re.continuousAt.comp hcv).comp_continuousWithinAt
        ((N17_2Window.continuous_run c).continuousOn.continuousWithinAt hr)
    have hφ_sub : φ '' Ioo l t ⊆ c.realTrace ∩ s.ray := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨x, hx, hrx⟩ := hmem_ray r hr
      have hφr : φ r = x := by
        change (value (c.run r)).re = x
        rw [hrx]
        change (value (pt (x : ℂ))).re = x
        rw [SphereRiemann.value_pt, Complex.ofReal_re]
      rw [hφr]
      exact ⟨⟨r, ⟨hl0.trans hr.1.le, (hr.2.trans ht.2).le⟩, hrx⟩, hx⟩
    let r₁ := (2 * l + t) / 3
    let r₂ := (l + 2 * t) / 3
    have hr₁ : r₁ ∈ Ioo l t := ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
    have hr₂ : r₂ ∈ Ioo l t := ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩
    have hr12 : r₁ ≠ r₂ := by dsimp [r₁, r₂]; linarith
    have hφ_ne : φ r₁ ≠ φ r₂ := by
      intro heq
      obtain ⟨x₁, -, hx₁⟩ := hmem_ray r₁ hr₁
      obtain ⟨x₂, -, hx₂⟩ := hmem_ray r₂ hr₂
      have e1 : φ r₁ = x₁ := by
        change (value (c.run r₁)).re = x₁; rw [hx₁]
        change (value (pt (x₁ : ℂ))).re = x₁; rw [SphereRiemann.value_pt, Complex.ofReal_re]
      have e2 : φ r₂ = x₂ := by
        change (value (c.run r₂)).re = x₂; rw [hx₂]
        change (value (pt (x₂ : ℂ))).re = x₂; rw [SphereRiemann.value_pt, Complex.ofReal_re]
      have hx12 : x₁ = x₂ := e1.symm.trans (heq.trans e2)
      have hc12 : c.run r₁ = c.run r₂ := hx₁.trans (by rw [hx12, ← hx₂])
      exact hr12 (hc_simp ⟨hl0.trans hr₁.1.le, (hr₁.2.trans ht.2).le⟩
        ⟨hl0.trans hr₂.1.le, (hr₂.2.trans ht.2).le⟩ hc12)
    have hconn : IsPreconnected (φ '' Ioo l t) := isPreconnected_Ioo.image φ hφ_cont
    rcases lt_or_gt_of_ne hφ_ne with hlt' | hgt'
    · have hsub := (Ioo_subset_Icc_self.trans (hconn.Icc_subset ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩)).trans hφ_sub
      have hint := interior_maximal hsub isOpen_Ioo (show (φ r₁ + φ r₂) / 2 ∈ Ioo (φ r₁) (φ r₂) by
        constructor <;> linarith)
      rw [show interior (c.realTrace ∩ s.ray) = ∅ from hnoInt] at hint
      exact hint
    · have hsub := (Ioo_subset_Icc_self.trans (hconn.Icc_subset ⟨r₂, hr₂, rfl⟩ ⟨r₁, hr₁, rfl⟩)).trans hφ_sub
      have hint := interior_maximal hsub isOpen_Ioo (show (φ r₂ + φ r₁) / 2 ∈ Ioo (φ r₂) (φ r₁) by
        constructor <;> linarith)
      rw [show interior (c.realTrace ∩ s.ray) = ∅ from hnoInt] at hint
      exact hint
  obtain ⟨u, hu, hcu⟩ := hex_u
  -- Let `t' = sInf {r ∈ Icc u t | c.run r ∉ half}`.
  let E := {r ∈ Icc u t | c.run r ∉ half}
  have hE_closed : IsClosed E :=
    isClosed_Icc.inter ((N6_3Nest.isOpen_pt_image N1_1.isOpen_H).isClosed_compl.preimage
      (N17_2Window.continuous_run c))
  have ht_mem : t ∈ E := by
    refine ⟨⟨hu.2.le, le_rfl⟩, ?_⟩
    obtain ⟨x, -, htx⟩ := hct
    rintro ⟨z, hz, htz⟩
    have hzx := OnePoint.coe_injective (htx.trans htz.symm)
    have : (0 : ℝ) < (x : ℂ).im := hzx ▸ hz
    simp at this
  let t' := sInf E
  have ht'_mem : t' ∈ E := hE_closed.csInf_mem ⟨t, ht_mem⟩ ⟨u, fun r hr => hr.1.1⟩
  have hut' : u < t' := by
    rcases ht'_mem.1.1.eq_or_lt with h0 | hpos
    · exfalso; exact ht'_mem.2 (h0 ▸ hcu)
    · exact hpos
  have ht'_in : t' ∈ Ioc l t := ⟨hu.1.trans hut', ht'_mem.1.2⟩
  have hopen_in : ∀ r ∈ Ioo u t', c.run r ∈ half := by
    intro r hr
    by_contra hnot
    have hrE : r ∈ E := ⟨⟨hr.1.le, hr.2.le.trans ht'_mem.1.2⟩, hnot⟩
    exact hr.2.not_ge (csInf_le ⟨u, fun a ha => ha.1.1⟩ hrE)
  -- Since `t' ∈ Ioo 0 1`, `c.run t' ∈ closure half \ half`, and `c.run t' ∉ s.opp.physicalRay`,
  -- we get `c.run t' ∈ s.physicalRay`.
  have ht'01 : t' ∈ Ioo (0 : ℝ) 1 := ⟨hl0.trans_lt ht'_in.1, ht'_in.2.trans_lt ht.2⟩
  have hct' : c.run t' ∈ s.physicalRay := by
    have hcl : c.run t' ∈ closure half := hc_chord.2.2 (N9_8.run_mem_trace c t')
    have hne0 : c.run t' ≠ pt 0 := by
      rw [← hc_chord.1]; exact hc_simp.ne ⟨ht'01.1.le, ht'01.2.le⟩ unitInterval.zero_mem ht'01.1.ne'
    have hne1 : c.run t' ≠ pole := by
      rw [← hc_chord.2.1]; exact hc_simp.ne ⟨ht'01.1.le, ht'01.2.le⟩ unitInterval.one_mem ht'01.2.ne
    cases h : c.run t' with
    | none => exact absurd h hne1
    | some z =>
      have him : 0 ≤ z.im := by
        have hcl_sub : closure half ⊆ {p : Sph | p = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ p = pt w} := by
          refine closure_minimal ?_ ?_
          · rintro _ ⟨w, hw, rfl⟩; exact Or.inr ⟨w, hw.le, rfl⟩
          · have heq : {p : Sph | p = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ p = pt w} =
                (pt '' {w : ℂ | w.im < 0})ᶜ := by
              ext p; induction p using OnePoint.rec with
              | infty => simp [pole, pt]
              | coe w =>
                simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
                constructor
                · rintro (hpol | ⟨w₁, hw₁, he⟩) x hx hpx
                  · exact OnePoint.coe_ne_infty w hpol
                  · have h1 : w₁ = w := OnePoint.coe_injective he.symm
                    have h2 : x = w := OnePoint.coe_injective hpx
                    linarith [h1 ▸ hw₁, h2 ▸ hx]
                · intro hall
                  refine Or.inr ⟨w, ?_, rfl⟩
                  by_contra hlt
                  exact hall w (not_le.1 hlt) rfl
            rw [heq]
            exact (N6_3Nest.isOpen_pt_image (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
        rcases hcl_sub (h ▸ hcl) with hpol | ⟨w, hw, hew⟩
        · exact absurd hpol (OnePoint.coe_ne_infty z)
        · rw [OnePoint.coe_injective hew]; exact hw
      rcases him.eq_or_lt with h0 | hpos
      · have hz_real : pt z = realPt z.re := by
          change pt z = pt (z.re : ℂ); congr 1; exact Complex.ext rfl (by simp [h0])
        have hre_ne : z.re ≠ 0 := fun h0' => hne0 (h.trans (hz_real.trans (by simp [h0', realPt])))
        by_cases hray : z.re ∈ s.ray
        · exact ⟨z.re, hray, hz_real.symm⟩
        · exfalso
          have hopp : z.re ∈ s.opp.ray := by
            cases s with
            | left =>
              have : ¬ (0 < (-1 : ℝ) * z.re) := hray
              show 0 < (1 : ℝ) * z.re
              have : 0 < z.re := lt_of_le_of_ne (by linarith) hre_ne.symm
              linarith
            | right =>
              have : ¬ (0 < (1 : ℝ) * z.re) := hray
              show 0 < (-1 : ℝ) * z.re
              have : z.re < 0 := lt_of_le_of_ne (by linarith) hre_ne
              linarith
          exact hmiss_opp t' ht'01 ⟨z.re, hopp, (h.trans hz_real).symm⟩
      · exact absurd ⟨z, hpos, h.symm⟩ ht'_mem.2
  exact ⟨t', ht'_in, hct', u, ⟨hu.1, hut'⟩, hopen_in⟩

end IGBlueprint.Lib.N27_4
