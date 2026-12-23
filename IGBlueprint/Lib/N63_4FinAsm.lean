import IGBlueprint.Lib.N63_4FinDefs
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 63.4: the assembly

`statement_of`: the statement from the steps of `N63_4FinDefs.lean`. If an arc of one corner lies in the exchanged interior target, then
the interior target contains near `0` an interval (west) or a set of dimension `dd k5 (qe θ) > 2/5` (east).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N38_3Fin (dd)

theorem k5_eq : k5 = 16/5 := rfl

/-- The angle as a fraction of the full turn. -/
theorem frac_mem {θ : ℝ} (h : θ ∈ Ico (π/2) (3*π/2)) : θ/(2*π) ∈ Ico (1/4 : ℝ) (3/4) := by
  have hp := Real.pi_pos
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith [h.1]
  · rw [div_lt_iff₀ (by positivity)]; linarith [h.2]

/-- **The dimension of the eastern contacts is above `2/5`.** -/
theorem dd_gt {θ : ℝ} (h : θ ∈ Ico (π/2) (3*π/2)) : ENNReal.ofReal (2/5) < dd k5 (qe θ) := by
  obtain ⟨h1, h2⟩ := frac_mem h
  unfold dd forcedDim qe
  rw [k5_eq]
  set p := θ/(2*π)
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2 ?_
  rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by norm_num)]
  nlinarith

theorem map_exchange_mem {c : Curve} {x : Sph} (h : x ∈ (c.map exchange).trace) : exchange x ∈ c.trace := by
  rw [N30_2Trace.trace_map c N17_2Rev.continuous_exchange] at h
  obtain ⟨y, hy, rfl⟩ := h
  rwa [N3_2.exchange_exchange]

/-- The eastern port chart on the closed half-plane. -/
theorem place_right (a : Arrival) (t : ℝ) : a.place .right (realPt t) = a.stem.hydroChart (realPt (a.port .right + t)) := by
  show a.stem.hydroChart (pt ((t : ℂ) + (a.port .right : ℂ))) = a.stem.hydroChart (pt ((a.port .right + t : ℝ) : ℂ))
  rw [add_comm]; push_cast; rfl

theorem place_cont {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) : ContinuousOn (a.place .right) (closure half) := by
  have h1 : MapsTo (translate (a.port .right : ℂ)) (closure half) (closure half) := fun q hq =>
    N5_2L.translate_closure (Complex.ofReal_im _) hq
  exact S.contF.comp (N30_2Trace.continuous_translate _).continuousOn h1

/-- **The assembly.** -/
theorem hit_noDirect (hK : KnownStep) (hN : NearStep) (hW : WestStep) (hE : EastStep) (hC : ChartStep) {θ : ℝ}
    (hθ : θ ∈ Ico (π/2) (3*π/2)) : ∀ᵐ g ∂Word.bare.field 5, Hit (arr θ g) →
      noDirect N43_3Fin.flip N47_2Fin.jointGraph N33_1Rep.interiorTarget θ g := by
  filter_upwards [hK θ, hN, hE θ hθ] with g h1 ⟨ε, hε, h2⟩ h3 hh
  have S := h1 hh.hit
  refine ⟨hh.law, hh.mem, hh.index, fun s hs => ?_⟩
  set X := N33_1Rep.interiorTarget 5 .bare Complex.I g with hX
  have hmem : ∀ x, x ∈ (singleArc N43_3Fin.flip N47_2Fin.jointGraph (arr θ g) s).trace → exchange x ∈ X.trace :=
    fun x hx => map_exchange_mem (hs hx)
  cases s
  · -- an interval
    have h4 : Ioo 0 (min ε (1/2)) ⊆ {y ∈ Ioo 0 ε | realPt y ∈ X.trace} := fun y hy => by
      have hy1 : y < 1/2 := hy.2.trans_le (min_le_right _ _)
      refine ⟨⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩, ?_⟩
      have h5 : -y⁻¹ < (arr θ g).x := by
        have : 2 < y⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hy.1]; linarith
        linarith [hh.mem.1]
      have h6 := hmem _ (hW θ hθ g hh S _ h5)
      rwa [DefectA03.exchange_realPt (neg_ne_zero.2 (inv_ne_zero hy.1.ne')), inv_neg, inv_inv, neg_neg] at h6
    have h5 : dimH (Ioo (0:ℝ) (min ε (1/2))) = 1 := by
      have h6 : (0:ℝ) < min ε (1/2) := lt_min hε (by norm_num)
      rw [Real.dimH_of_mem_nhds (Ioo_mem_nhds (half_pos h6) (half_lt_self h6))]; simp
    have h6 := (dimH_mono h4).trans h2
    rw [h5, ENNReal.one_le_ofReal] at h6
    norm_num at h6
  · -- the eastern contacts
    obtain ⟨h4, h5⟩ := h3 hh
    set c := attempt N43_3Fin.flip N47_2Fin.jointGraph (arr θ g) .right with hc
    have h6 : (singleArc N43_3Fin.flip N47_2Fin.jointGraph (arr θ g) .right).trace = (arr θ g).place .right '' c.trace :=
      N19_2.trace_map_eq h4 (place_cont S)
    have h7 := hC _ _ _ _ _ S _ c.realTrace h5 ε hε
    refine (dd_gt hθ).not_ge ((h7.trans (dimH_mono ?_)).trans h2)
    rintro y ⟨hy, t, ht, he⟩
    refine ⟨hy, ?_⟩
    rw [← he, ← place_right]
    exact hmem _ (h6 ▸ mem_image_of_mem _ ht)

theorem two_mem : (2 : ℝ) ∈ Ico (π/2) (3*π/2) :=
  ⟨by linarith [Real.pi_le_four], by linarith [Real.pi_gt_three]⟩

theorem quarter_mem : π/2 ∈ Ico (π/2) (3*π/2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩

/-- **The statement from the steps.** -/
theorem statement_of (hP : PositiveStep) (hK : KnownStep) (hN : NearStep) (hW : WestStep) (hE : EastStep) (hC : ChartStep) :
    Statement := by
  have key : ∀ θ ∈ Ico (π/2) (3*π/2), 0 < Word.bare.field 5
      {g | noDirect N43_3Fin.flip N47_2Fin.jointGraph N33_1Rep.interiorTarget θ g} := fun θ hθ =>
    (hP θ hθ).trans_le (measure_mono_ae (hit_noDirect hK hN hW hE hC hθ))
  exact ⟨key _ quarter_mem, key _ two_mem⟩

end IGBlueprint.Lib.N63_4Fin
