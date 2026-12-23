import IGBlueprint.Lib.N72_7FinKfbGap
import IGBlueprint.Lib.N72_7FinKfbReg
import IGBlueprint.Lib.N72_7FinFld
import IGBlueprint.Lib.N72_7FinFlkTrn
import IGBlueprint.Lib.N72_3FinRooNeb

/-!
# Node 72.7, `FlankB`: `RetC`

`rz_rad`: for the profile `prz` of 72.8 (the mark `c` and marks of weight zero at both sides of the root) the first time without a free point is the time `T` of the collision. If the gap is
`0` then all marks are at the driver, and the path starts anew (`Flk.fut_ae`); it does not come back to its root (`nearStep`). `Rz` speaks of the driver only (the force is
determined, `force_uniq`), so it passes to the path of one mark (`one_of_rad`, ADAPTED COPY of the end of `Fld.denseStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N72_3Fin (Fit rad T Sol Sound ae_all ae_marks all_offset gap_i0 gap_i1 i0 i1 hK0 used72 fusionTime)
open IGBlueprint.Lib.N72_7Fin.Flk (Free)
open IGBlueprint.Lib.N72_7Fin.Fld (free_le free_anti prz_fit)
open IGBlueprint.Lib.N72_8Fin.Srt (prz prz_c prz_good prz_word mk4 rc0 rc0_legal drop_four)
open IGBlueprint.Lib.RadSew (shiftW)

variable {p : ConeProfile} {r : Radial}

/-- `RetL`, for the driver only. -/
def Rz (W : Angle) : Prop := ∀ X : Angle, ForceEq W X → X 0 = 0 → ∀ t : ℝ≥0, (∀ φ : ℝ, ¬ Free ⟨W, 0, 0⟩ t φ) → (∀ s < t, ∃ φ : ℝ, Free ⟨W, 0, 0⟩ s φ) → X t = 0 →
  ∀ v : ℝ≥0, 0 < v → radialTip (shiftW W t) v ≠ cis (W t)

theorem rz_rad (hp : Fit p) : ∀ᵐ r ∂rad p, Rz r.W := by
  have h0 := ae_all used72 hp
  have hret : ∀ᵐ r ∂radial p.K (-p.b / √p.K) (.one 0 0 p.c), ∀ v, 0 < v → r.tip v ≠ cis (r.W 0) := by
    have := N72_3Fin.Roo.nearStep p.K p.c (-p.b / √p.K) 0 hp.1.1 (N72_3Fin.crit_le hp) hp.2.2
    have e1 : OneRadial p.K p.c (-p.b / √p.K) 0 0 = radial p.K (-p.b / √p.K) (.one 0 0 p.c) := by
      show radial p.K _ (.one 0 (0 + 0) p.c) = _
      rw [add_zero]
    rw [e1] at this
    exact this.mono fun r h => h.ret
  filter_upwards [Flk.fut_ae hp hret, h0, ae_marks hp (h0.mono fun r h => h.2.life), free_le hp, N72_3Fin.ae_sol hp (h0.mono fun r h => h.2.life)]
    with r hfu ⟨hs, hd⟩ hm hfl h3 X hX hX0 t hno hfr hXt v hv he
  obtain ⟨B, hrun⟩ := hs.run
  have hg : ∀ i, r.gap (N72_3Fin.markedWord p) i = fun t => r.V i.val t - r.W t := fun i => funext fun t => by
    unfold Radial.gap; rw [all_offset, add_zero]
  have hv0 : ∀ i, r.V i.val 0 = (N72_3Fin.markedWord p).gap i := fun i => by
    have := hs.gap_init i
    rw [hg] at this; simp only [hs.init.1, sub_zero] at this; exact this
  have hM : N49_3Fin.Marks2 r.W (r.V (i0 p).val) (r.V (i1 p).val) := by
    refine ⟨hs.contV _, hs.contV _, ?_, ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [hv0, gap_i0, hs.init.1]
    · rw [hv0, gap_i1, hs.init.1]; unfold fullTurn; ring
    · have := hrun.mono (i0 p) (i1 p) t (Nat.zero_le _); rw [hg, hg] at this; linarith
    · have := (hrun.mem (i0 p) t).1; rw [hg] at this; linarith
    · have := (hrun.mem (i1 p) t).2; rw [hg] at this; linarith
    · have := (hm (i0 p) t).1; rwa [hg] at this
    · have := (hm (i1 p) t).1; rwa [hg] at this
    · rw [(hm (i0 p) t).2, hg, hs.init.2]
    · rw [(hm (i1 p) t).2, hg, hs.init.2]
  -- the marks meet at the time `t`
  have hPQ : r.V (i0 p).val t = r.V (i1 p).val t := by
    by_contra hne
    obtain ⟨a, ha, ha'⟩ := N49_3Fin.openStep _ _ _ hd.gen hM t (lt_of_le_of_ne (hM.le t) hne)
    refine hno ((a - r.W 0) / (2 * π)) ?_
    have e : r.W 0 + 2 * π * ((a - r.W 0) / (2 * π)) = a := by field_simp; ring
    refine ⟨?_, ?_⟩
    · show cis (r.W 0 + 2 * π * ((a - r.W 0) / (2 * π))) ∈ closure (radialDomain r.W t)
      rw [e]; exact ha'
    · show cis (r.W 0 + 2 * π * ((a - r.W 0) / (2 * π))) ∉ r.trace t
      rw [e]; rintro ⟨u, hu, e'⟩; exact ha u hu.2 e'
  -- and they are at the driver
  have hF : ForceEq r.W (fun s => r.V (i0 p).val s - r.W s) := by
    refine ⟨(hs.contV _).sub hs.contW, fun s => ?_, hM.ncP, fun s => ?_⟩
    · have := hrun.mem (i0 p) s; rwa [hg] at this
    · have := hM.eqP s; linarith
  have hXe := force_uniq hX hF (by rw [hX0, hM.startP, sub_self])
  have hP0 : r.V (i0 p).val t - r.W t = 0 := by rw [← hXt, hXe]
  have hfus : r.fullFusion (N72_3Fin.markedWord p) t := fun i => by
    have a1 := hrun.mono (i0 p) i t (Nat.zero_le _)
    have a2 := hrun.mono i (i1 p) t (Nat.le_sub_one_of_lt i.2)
    rw [hg] at a1 a2 ⊢
    rw [hg] at a1 a2
    linarith
  -- so this is the time of the collision
  have ht : t = T p r := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨s, h1, h2⟩ := exists_between hlt
      obtain ⟨φ, hφ⟩ := hfr s h2
      exact absurd (hfl s φ hφ) (not_le.2 h1)
    · have h1 : fusionTime p r ≤ t := sInf_le ⟨t, rfl, Or.inl hfus⟩
      show (fusionTime p r).toNNReal ≤ t
      simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top h1
  subst ht
  have hA : AllGen (r.rest (T p r)).W := N28_1Fin.allGen_shift hd.gen _
  have hC : r.rest (T p r) ∈ IGBlueprint.Lib.N21_3.Cset :=
    ⟨h3.contW.comp (continuous_const.add continuous_id), fun i => (h3.contV i).comp (continuous_const.add continuous_id)⟩
  have h5 := hfu hfus v hv
  have hW := N72_3Fin.nor_W (c := p.c) hC
  have e0 : (r.rest (T p r)).W 0 = r.W (T p r) := by show r.W (_ + 0) = _; rw [add_zero]
  refine h5 ?_
  have hA' : AllGen (N72_3Fin.nor p.c (r.rest (T p r))).W := by rw [hW]; exact N68_3Fin.allGen_turn hA _
  have e2 := N57_2Fin.coverTip_turn hA hA' (c := -(r.rest (T p r)).W 0) (fun s => congrFun hW s) v
  have e3 : Complex.exp (Complex.I * N23_1.radialCoverTip (r.rest (T p r)).W v) = cis (r.W (T p r)) := by
    rw [N23_1.radialCoverTip_exp hA.cont (hA.gen0 v)]; exact he
  have e4 : (N72_3Fin.nor p.c (r.rest (T p r))).W 0 = 0 := by rw [hW]; ring
  show radialTip (N72_3Fin.nor p.c (r.rest (T p r))).W v = _
  rw [← N23_1.radialCoverTip_exp hA'.cont (hA'.gen0 v), e2, mul_add, Complex.exp_add, e3, e4, e0, N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **From the profile `prz` to the path of one mark**, for a property of the driver. -/
theorem one_of_rad {K c μ : ℝ} (hK : 4 < K) (hc : -2 < c) {Q : Angle → Prop} (h3 : ∀ᵐ r ∂rad (prz K (μ * √K) c), Q r.W) : ∀ᵐ r ∂radial K μ (.one 0 0 c), Q r.W := by
  have hK0 : 0 < K := by linarith
  have hs : √K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
  have hl := N72_2Fin.marked_legal (prz_good (b := μ * √K) hK hc) (by rw [prz_c hK]; exact hc)
  have e1 : -(prz K (μ * √K) c).b / √(prz K (μ * √K) c).K = μ := by
    show - -(μ * √K) / √K = μ
    rw [neg_neg, mul_div_cancel_right₀ _ hs]
  unfold rad at h3
  rw [e1, show (prz K (μ * √K) c).K = K from rfl, show N72_3Fin.markedWord (prz K (μ * √K) c) = mk4 c from prz_word hK] at h3
  rw [prz_word hK] at hl
  have h4 := drop_four hK0 hl hc h3
  have hd0 : ∀ i, (rc0 c).gap i = 0 := fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    show (0 - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - 0 = 0; push_cast; ring
  have ht : (rc0 c).total = c := N72_0Fin.Vis.one_total _ _ _
  have ho : N35_2Fin.ow (rc0 c) = .one 0 0 c := by unfold N35_2Fin.ow; rw [ht]; rfl
  have hc' : -2 < (rc0 c).total := by rw [ht]; exact hc
  have h6 := N35_2Fin.radial_ow_map (b := μ * √K) hK0 (rc0_legal hc).1 hd0 hc'
  rw [ho, mul_div_cancel_right₀ _ hs] at h6
  rw [h6] at h4
  have h5 := N35_2Fin.ae_ow (b := μ * √K) (d := rc0 c) hK0 hc'
  rw [ho, mul_div_cancel_right₀ _ hs] at h5
  filter_upwards [ae_of_ae_map (N35_2Fin.measurable_fus _).aemeasurable h4, h5] with r a1 a2
  rw [N35_2Fin.fus_eq _ a2.2] at a1
  exact a1

/-- `Rz` for the path of one mark. -/
theorem rz_one {K c μ : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) : ∀ᵐ r ∂radial K μ (.one 0 0 c), Rz r.W :=
  one_of_rad hK (by unfold crit at h1; linarith) (rz_rad (prz_fit hK h1 h2))

/-- **`RetC`.** -/
theorem retC : RetC := fun K μ hK => by
  have hc : -2 < crit K := by unfold crit; linarith
  filter_upwards [rz_one (μ := μ) hK le_rfl (N2_7.crit_lt_avoid K), rg_one (μ := μ) (by linarith) hc] with r h1 h2 t a1 a2 a3
  exact h1 _ h2.force h2.zero t a1 a2 a3

end IGBlueprint.Lib.N72_7Fin.Kfb
