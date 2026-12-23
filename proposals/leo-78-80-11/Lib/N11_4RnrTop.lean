import IGBlueprint.Lib.N11_4RnrCls
import IGBlueprint.Lib.N11_3WidArr
import IGBlueprint.Lib.N11_3Rmu

/-! # Node 11.3, the piece of the band: `NearStep`

`tight_piece`, `arc_piece`: `tight` and `arc_tight` (`N11_3WidTig`, `N11_3WidArc`) with `Seen` for `agrees`. `nearStep` is the first part of
`ArrPart` (`N11_4RdrDefs`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs initial measurable_obs)
open IGBlueprint.Lib.Wid.N11_1Rep (Law whole all finite_records joint_eq)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

section
open IGBlueprint.Lib.N11_1FinFin hiding Same Same.symm common_sub core_bij core_closed core_cont
  core_image core_inj core_zero dom_point excl_iff excl_imp fw gate_right left_limit leg near_common
  point_dom rect_rails right_limit same_gate same_record stay_core wall_closed wall_iff wall_imp
  wall_sub
open IGBlueprint.Lib.Wid.N11_1FinFin
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)


variable {n N : ℕ} {k δ B : ℝ}

/-- **Two experiments which agree on the pieces at the gates have close laws.** -/
theorem tight_piece (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → Seen C.before C.alt R →
      Near ε (C.law k true) (C.law k false) := by
  obtain ⟨c, hc, hctg⟩ := contig k δ B n N hk hδ hB
  -- the numbers
  obtain ⟨θ, hθ, hθ1, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.exp (-ε) ≤ (1 - θ) ^ 2 := by
    refine ⟨1 - Real.exp (-ε / 2), by rw [sub_pos, Real.exp_lt_one_iff]; linarith, by linarith [Real.exp_pos (-ε / 2)], ?_⟩
    rw [sub_sub_cancel, ← Real.exp_nat_mul]
    exact le_of_eq (by congr 1; push_cast; ring)
  set L := 3 * (c + 1) / θ with hL
  have hL0 : 0 < L := by positivity
  set K₀ := 3 * Real.exp L / θ with hK
  have hK0 : 0 < K₀ := by positivity
  set η := θ ^ 3 / (24 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hsm : c / L + Real.exp L / K₀ + K₀ * (8 * η / θ ^ 2) ≤ θ := by
    have a1 : c / L ≤ θ / 3 := by
      rw [hL, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have a2 : Real.exp L / K₀ = θ / 3 := by
      rw [hK, div_div_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
    have a3 : K₀ * (8 * η / θ ^ 2) = θ / 3 := by
      rw [hη]; field_simp; norm_num
    rw [a2, a3]; linarith
  obtain ⟨R, hR, hcls⟩ := cls_piece k δ B n N hk hδ hB hη0
  refine ⟨R, hR, fun C hC ha => ?_⟩
  have haf := hcls _ _ (Pr.of hC) ha
  have hv := hC.2.2.2.1
  have hrd := fun t => all.read all.conv k δ B n N hk hδ (C.A t) C.S (hv t) hC.1
  choose h1 h2 h3 K hK d f using hrd
  obtain ⟨D, hD, z1, z2⟩ := N11_1Rep.exchange all.start all.one all.step all.fin all.cap hk hδ hC h1 h2
  have fin := fun t => finite_records hk.1 (hv t) C.S
  have hKm := fun t => Kernel.IsMarkovKernel.map (K t) (measurable_obs (k := k) (hv t))
  have hz : ∀ t, IsProbabilityMeasure (initial k (C.A t)) := fun t => (h3 t).prob' (hv t)
  have hz0 := hz false; have hz1 := hz true; have f0 := fin false; have f1 := fin true
  have m0 := hKm false; have m1 := hKm true
  have hj := fun t => joint_eq hk.1 (hv t) (h1 t) (h2 t) (d t)
  have hr : ∀ t, (C.A t).records k C.S = (N11_1FinDefs.joint k (C.A t) C.S).map Prod.fst := fun t => by
    have := hKm t; have := fin t
    rw [hj t]; exact (Measure.fst_compProd _ _).symm
  have hg : ∀ t, ∀ᵐ e ∂(C.A t).records k C.S, Ctg c (initial k (C.A t)) ((K t).map (obs k (C.A t)) e) := fun t => by
    filter_upwards [f t] with e ⟨m, hm⟩
    rw [Kernel.map_apply _ (measurable_obs (hv t))]
    exact hctg _ (hv t) e _ m hm
  have z2' := withDensity_back (hD.comp measurable_snd) z2
  have z1' := withDensity_back hD z1
  have key : ∀ {ν μ : Measure Curve}, (∀ S, MeasurableSet S → ENNReal.ofReal ((1 - θ) ^ 2) * μ S ≤ ν S) →
      μ ≤ ENNReal.ofReal (Real.exp ε) • ν := fun {ν μ} h => Measure.le_iff.2 fun S hS => by
    rw [Measure.smul_apply, smul_eq_mul]
    calc μ S = ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp (-ε)) * μ S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hθε) _).trans (h S hS)) _
  have s1 : (C.A false).records k C.S ≤ ENNReal.ofReal (Real.exp ε) • (C.A true).records k C.S := key fun S hS =>
    one_side hD z1 hθ hθ1 haf hL0 hK0 hη0.le hc hsm (hj false) z2 (hr true) (hg false) hS
  have s2 : (C.A true).records k C.S ≤ ENNReal.ofReal (Real.exp ε) • (C.A false).records k C.S := key fun S hS =>
    one_side hD.inv z1' hθ hθ1 (by rw [af_comm]; exact haf) hL0 hK0 hη0.le hc hsm (hj true) z2' (hr false) (hg true) hS
  exact Near.restrict ⟨s2, s1⟩ _

/-- **The arcs of two comparisons with one local experiment.** -/
theorem arc_piece (k δ B : ℝ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (A D : Comparison n) (Z : Set Sph) (Φ : Set Curve), A.valid N B δ → D.valid N B δ →
      A.alt.d = D.alt.d → (∀ i, EqOn (A.before.place i) (D.before.place i) withRails) →
      Seen A.before D.before R → Arcs Z Φ → A.shieldsAll (· ∈ Φ) → D.shieldsAll (· ∈ Φ) →
      Near ε (arcs k A.before.d Z Φ) (arcs k D.before.d Z Φ) := by
  obtain ⟨R, hR, h⟩ := tight_piece k δ B hk hδ hB n N hε
  refine ⟨R, hR, fun A D Z Φ hA hD hd hpl hAD hΦ sA sD => ?_⟩
  have hv : (mixC A D (setStop (Zc A.before Z)) (Kp A.before Φ)).valid N B δ :=
    mix hA hD hd hpl hn (setStop_valid (Zc_closed (hA.2.2.2.1 false) hΦ.closed)) (kp_meas (hA.2.2.2.1 false) hΦ.meas)
  have hs : (mixC A D (setStop (Zc A.before Z)) (Kp A.before Φ)).shieldsAll (· ∈ Φ) := by
    intro t
    cases t
    · exact sA false
    · intro p c h1 h2 h3 h4
      obtain ⟨a, b⟩ := sD false c h1 h2 h3 h4
      refine ⟨?_, b⟩
      show c.trace ⊆ closure (mvP A D).common
      rw [mvP_common hA hD hd hpl hn]; exact a
  exact (arc_near hk hδ hv hΦ hs (h _ (withArcs_valid hv hΦ) hAD)).symm

end

end IGBlueprint.Lib.Wid.N11_3Fin

namespace IGBlueprint.Lib.N11_4Rnr
open IGBlueprint IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_1Wid IGBlueprint.Lib.N11_3Wid
open IGBlueprint.Lib.N11_4 (arrivalW)
open IGBlueprint.Lib.Wid (Hh Tall)

/-- **Arrivals which agree on the pieces at the gates have close laws.** -/
theorem nearStep : N11_4Rdr.NearStep := by
  intro k δ B H hk hδ hB hH N r hr F hF ε hε
  let _ : Tall := tallOf hδ
  have hT : Hh * min δ 1 = 1 := tallOf_mul hδ
  obtain ⟨R, hR, h⟩ := Wid.N11_3Fin.arc_piece k (δ / Hh) B hk (div_pos hδ Wid.Hh_pos) hB 2 N (by norm_num) hε
  refine ⟨R, hR, fun A D hA hD hd hpl hAD => ?_⟩
  have vA := N11_3Rmu.valid'_of hδ hA.1
  have vD := N11_3Rmu.valid'_of hδ hD.1
  have ho : F.outer.valid := hF.2.2.1
  have hΦ := arA_arcs ho F.point
  have shl : ∀ C : Comparison 2, arrivalW F C r N B δ H → C.shieldsAll (· ∈ ArA F.outer F.point) := fun C hC t c a1 a2 a3 a4 =>
    hC.2.2.1 t c a1 a2 a3 ⟨a4.2.1, a4.2.2.1⟩
  have eqn : ∀ C : Comparison 2, arrivalW F C r N B δ H →
      F.outer.complete C.before.d k = arcs k C.before.d {F.point} (ArA F.outer F.point) := fun C hC =>
    complete_arcs hk (hC.1.2.2.2.1 false).1 ho hC.2.2.2.1 (hC.2.2.2.2.2.2.1 false)
  rw [eqn A hA, eqn D hD]
  refine h (tallC A δ) (tallC D δ) _ _ (tallC_valid hT hδ vA) (tallC_valid hT hδ vD) hd
    (fun i => place_tall hT hδ (vA.2.2.2.1 false) (vD.2.2.2.1 false) (hpl i)) (fun i => ?_) hΦ
    (tall_shields hT vA (shl A hA)) (tall_shields hT vD (shl D hD))
  have e : (tallC A δ).before.place i Wid.rCenter = A.before.place i rCenter := by
    show A.before.d.f (A.before.gate i (sig _ Wid.rCenter)) = _
    rw [sig_center]; rfl
  rw [e]
  exact hAD i

end IGBlueprint.Lib.N11_4Rnr
