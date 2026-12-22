import IGBlueprint.Lib.N36_2FinSyn
import IGBlueprint.Lib.N34_5FinPrjGeo
import IGBlueprint.Lib.N34_5FinLen

/-!
# Node 36.2, step `BlockStep`: the future of a mark as a path

`fw c z` is the future path of the contour at `z` with the clock `u / (1 - u)`. It is continuous and constant on no interval.
`usr`: the clock value of a time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

variable {c : Contour} {z : ℂ}

/-- The future path at `z`. -/
def fw (c : Contour) (z : ℂ) (u : ℝ) : Sph := if u < 1 then pt (c.η (c.through z + u/(1-u))) else pole

theorem side_fw (c : Contour) (z : ℂ) : c.side z .right = Curve.ofFun (fw c z) := by
  have h : c.side z .right = Curve.ofFun (fun u => if u < 1 then pt (c.η (c.through z + Side.right.sign*u/(1-u))) else pole) := by
    unfold Contour.side Side.select
    exact ite_eq_right (by simp)
  rw [h]
  refine congrArg Curve.ofFun (funext fun u => ?_)
  unfold fw
  congr 2
  simp [Side.sign]

theorem fw_lt {u : ℝ} (h : u < 1) : fw c z u = pt (c.η (c.through z + u/(1-u))) := ite_eq_left h

theorem fw_one : fw c z 1 = pole := ite_eq_right (lt_irrefl _)

/-- The clock value of a time. -/
def usr (s : ℝ) : ℝ := s / (1 + s)

theorem usr_mem {s : ℝ} (h : 0 ≤ s) : usr s ∈ I ∧ usr s < 1 := by
  unfold usr
  have h1 : 0 < 1 + s := by linarith
  exact ⟨⟨div_nonneg h h1.le, (div_le_one h1).2 (by linarith)⟩, (div_lt_one h1).2 (by linarith)⟩

theorem usr_inv {s : ℝ} (h : 0 ≤ s) : usr s / (1 - usr s) = s := by
  unfold usr
  have h1 : 1 + s ≠ 0 := by linarith
  field_simp
  ring

theorem inv_usr {u : ℝ} (h : u < 1) : usr (u/(1-u)) = u := by
  unfold usr
  have h1 : 1 - u ≠ 0 := by linarith
  field_simp
  ring

theorem inv_nonneg {u : ℝ} (h0 : 0 ≤ u) (h : u < 1) : 0 ≤ u/(1-u) := div_nonneg h0 (by linarith)

theorem inv_lt {u v : ℝ} (huv : u < v) (h : v < 1) : u/(1-u) < v/(1-v) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem inv_lt_iff {u v : ℝ} (hu : u < 1) (h : v < 1) : u/(1-u) < v/(1-v) ↔ u < v := by
  refine ⟨fun h1 => ?_, fun h1 => inv_lt h1 h⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h2 | h2
  · exact absurd h1 (inv_lt h2 hu).not_gt
  · subst h2; exact lt_irrefl _ h1

theorem fw_usr {t : ℝ} (h : c.through z ≤ t) : fw c z (usr (t - c.through z)) = pt (c.η t) := by
  have h0 : 0 ≤ t - c.through z := sub_nonneg.2 h
  rw [fw_lt (usr_mem h0).2, usr_inv h0, add_sub_cancel]

theorem fw_cont (h : c.proper) : ContinuousOn (fw c z) I := by
  intro u hu
  rcases hu.2.lt_or_eq with h1 | rfl
  · have h2 : ContinuousAt (fun u : ℝ => pt (c.η (c.through z + u/(1-u)))) u := by
      have h3 : ContinuousAt (fun u : ℝ => c.through z + u/(1-u)) u :=
        continuousAt_const.add (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith))
      exact (OnePoint.continuous_coe.comp h.1).continuousAt.comp h3
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h1] with v hv using (fw_lt hv).symm
  · have h4 : Tendsto (fun u : ℝ => c.through z + u/(1-u)) (𝓝[<] 1) atTop := by
      refine tendsto_atTop_add_const_left _ _ ?_
      have h5 : Tendsto (fun u : ℝ => (1-u)⁻¹) (𝓝[<] 1) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto _
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact sub_pos.2 (mem_Iio.1 hv)
      have h6 : Tendsto (fun u : ℝ => u) (𝓝[<] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [div_eq_mul_inv] using h6.pos_mul_atTop zero_lt_one h5
    have h7 : Tendsto (fw c z) (𝓝[<] 1) (𝓝 pole) :=
      (h.2.2.comp h4).congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using (fw_lt hv).symm)
    show Tendsto (fw c z) (𝓝[I] 1) (𝓝 (fw c z 1))
    rw [fw_one]
    have h8 : 𝓝[I] (1 : ℝ) ≤ 𝓝[<] 1 ⊔ pure 1 := by
      have : I ⊆ insert 1 (Iio 1) := fun v hv => hv.2.eq_or_lt.imp id id
      refine (nhdsWithin_mono _ this).trans ?_
      rw [nhdsWithin_insert, sup_comm]
    refine Tendsto.mono_left (tendsto_sup.2 ⟨h7, ?_⟩) h8
    rw [← fw_one (c := c) (z := z)]
    exact tendsto_pure_nhds _ _

/-- The contour is constant on no interval. -/
theorem eta_nc (h : c.areaTime) {s t : ℝ} (hst : s < t) : ∃ r ∈ Icc s t, c.η r ≠ c.η s := by
  by_contra hn
  push Not at hn
  have h1 := h s t hst.le
  have h2 : c.interval s t ⊆ {c.η s} := by rintro _ ⟨r, hr, rfl⟩; exact hn r hr
  have h3 : volume (c.interval s t) = 0 := measure_mono_null h2 (measure_singleton _)
  rw [h3] at h1
  exact absurd h1.symm (ENNReal.ofReal_pos.2 (sub_pos.2 hst)).ne'

theorem fw_nc (h : c.areaTime) : NC (fw c z) := by
  intro a ha b hb hab
  set m := (a+b)/2 with hm
  have hm1 : m < 1 := by linarith [hb.2]
  have ha1 : a < 1 := by linarith [hb.2]
  have ham : a < m := by linarith
  obtain ⟨r, hr, hne⟩ := eta_nc h (add_lt_add_right (inv_lt ham hm1) (c.through z))
  have h0 : c.through z ≤ r := le_trans (by linarith [inv_nonneg ha.1 ha1]) hr.1
  have h1 : 0 ≤ r - c.through z := sub_nonneg.2 h0
  have h2 : r - c.through z ≤ m/(1-m) := by linarith [hr.2]
  have h3 : a/(1-a) ≤ r - c.through z := by linarith [hr.1]
  obtain ⟨m1, m2⟩ := usr_mem h1
  refine ⟨usr (r - c.through z), ⟨?_, ?_⟩, ?_⟩
  · by_contra hn
    have := inv_lt (not_le.1 hn) ha1
    rw [usr_inv h1] at this
    linarith
  · by_contra hn
    have := inv_lt ((by linarith : m < b).trans (not_le.1 hn)) m2
    rw [usr_inv h1] at this
    linarith
  · rw [fw_usr h0, fw_lt ha1]
    exact fun e => hne (OnePoint.coe_injective e)

end IGBlueprint.Lib.N36_2Fin
