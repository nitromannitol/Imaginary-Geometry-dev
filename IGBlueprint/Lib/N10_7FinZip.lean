import IGBlueprint.Lib.N10_7FinZp

/-!
# Node 10.7: the chart of a stage before its end

`tip_unique`: for a simple trace whose tip is an interior point, only the origin is sent to the tip.
`zp_good`: the chart of a stage at a positive time is a chart in the sense of `Zp`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin
open QuantumZipper (Hbar fwdMapInv fwdHull fwdMap)
open QuantumZipper.RS (shiftDrive)

/-- **Only the origin is sent to the tip**, for a Loewner trace. -/
theorem tip_unique_trace {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : IsLoewnerTrace W η) (hW : Continuous W)
    (hW0 : W 0 = 0) {t : ℝ} (ht : 0 < t) (hinj : ∀ s ∈ Ico 0 t, η s ≠ η t) (him : 0 < (η t).im)
    {x : ℂ} (hx : x ∈ Hbar) (h : N8_3Fin.ext W t x = η t) : x = 0 := by
  by_contra hx0
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨δ, hδ, hδW⟩ := Metric.continuous_iff.1 hW t (‖x‖ / 400) (by positivity)
  set u : ℝ := min (min (δ / 2) (t / 2)) ((‖x‖ / 80) ^ 2) with hu
  have hu0 : 0 < u := by positivity
  have huδ : u < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hut : u < t := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hsq : Real.sqrt u ≤ ‖x‖ / 80 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact min_le_right _ _
  set s := t - u with hs
  have hs0 : 0 ≤ s := by linarith
  have hst : s + u = t := by ring
  set V := shiftDrive W s with hV
  have hVc : Continuous V := QuantumZipper.RS.continuous_shiftDrive hW s
  have hV0 : V 0 = 0 := QuantumZipper.RS.shiftDrive_zero W s
  have hηs : IsLoewnerTrace V (loewnerTip V) := hη.isLoewnerTrace_shift hW hW0 hs0
  have hVb : ∀ r ∈ Icc 0 u, |V r| ≤ ‖x‖ / 200 := by
    intro r hr
    have h1 := hδW (s + r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have h2 := hδW s (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    rw [Real.dist_eq, abs_lt] at h1 h2
    show |W (s + r) - W s| ≤ _
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hbd : ∀ z ∈ Hbar, ‖N8_3Fin.ext V u z - z‖ ≤ 22 / 100 * ‖x‖ := fun z hz => by
    have := N8_3Fin.norm_ext_sub_le hηs hVc hV0 hu0.le hVb hz
    linarith
  have hη0 : N8_3Fin.ext W t 0 = η t := by
    have hT : IsLoewnerTraceLT W (t + 1) η :=
      ⟨hη.1, hη.2.1.mono fun v hv => hv.1, fun v hv _ => hη.2.2 v hv⟩
    exact hT.extendFrom_zero hW hW0 ht.le (by linarith)
  have hsLT : IsLoewnerTraceLT W (s + 1) η :=
    ⟨hη.1, hη.2.1.mono fun v hv => hv.1, fun v hv _ => hη.2.2 v hv⟩
  have key : ∀ z ∈ Hbar, N8_3Fin.ext W t z = η t → N8_3Fin.ext V u z ∈ H ∧
      N8_3Fin.ext W s (N8_3Fin.ext V u z) = η t := by
    intro z hz he
    obtain ⟨h1, h2⟩ := CfNoReturn.extendFrom_add_eq hη hW hW0 hs0 hu0.le hz
    have h3 : N8_3Fin.ext W s (N8_3Fin.ext V u z) = η t := by
      rw [← he, ← hst]; exact h1.symm
    refine ⟨?_, h3⟩
    by_contra hn'
    have h4 : (N8_3Fin.ext V u z).im = 0 := le_antisymm (not_lt.1 hn') h2
    have h5 : N8_3Fin.ext V u z = ((N8_3Fin.ext V u z).re : ℂ) := Complex.ext (by simp) (by simp [h4])
    rcases N15_1.extendFrom_real_LT hsLT hW hW0 hs0 (by linarith) (N8_3Fin.ext V u z).re with h6 | h6
    · rw [← h5] at h6
      obtain ⟨r, hr, hre⟩ := h6
      exact hinj r ⟨hr.1, by linarith [hr.2]⟩ (hre.trans h3)
    · rw [← h5] at h6
      have h7 : (N8_3Fin.ext W s (N8_3Fin.ext V u z)).im = 0 := h6
      rw [h3] at h7
      linarith
  obtain ⟨h1, h2⟩ := key x hx h
  have h0m : (0 : ℂ) ∈ Hbar := by simp [Hbar]
  obtain ⟨h3, h4⟩ := key 0 h0m hη0
  have h5 : N8_3Fin.ext V u x = N8_3Fin.ext V u 0 := by
    refine QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 hs0 h1 h3 ?_
    rw [← N8_3Fin.ext_eq hW hW0 hs0 h1, ← N8_3Fin.ext_eq hW hW0 hs0 h3, h2, h4]
  have h6 := hbd x hx
  have h7 := hbd 0 h0m
  rw [h5] at h6
  rw [sub_zero] at h7
  have h8 := norm_sub_le (N8_3Fin.ext V u 0) (N8_3Fin.ext V u 0 - x)
  rw [sub_sub_cancel] at h8
  linarith

/-- **The chart of a stage before its lifetime.** -/
theorem zp_stage {a : Stage} (ha : a ∈ N10_6Fin.GSt) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) < a.life) :
    Zp (a.zipChart t) ∧ a.zipChart t (pt 0) = pt (a.η t) ∧ a.zipChart t pole = pole ∧
      (∀ p ∈ closure half, a.zipChart t p = pole → p = pole) ∧
      a.zipChart t '' half = pt '' (H \ fwdHull a.toDrive.realDriver t) ∧
      ((∀ s < t, a.η s ≠ a.η t) → 0 < (a.η t).im →
        ∀ p ∈ closure half, a.zipChart t p = pt (a.η t) → p = pt 0) := by
  obtain ⟨hg, hW, h0⟩ := id ha
  have hRc := N10_6Fin.contRD ha
  have hR0 := N10_6Fin.zeroRD ha
  obtain ⟨hcont, hmaps, hval, htip⟩ := N4_6PostPhys.zipChart_geom hg hW h0 ht0 ht
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, hγE⟩ := N4_6Zip.exists_global_prefix hg hW h0 ht
  have hZ := N4_6Zip.zipChart_of_global ht0 hγ hV hV0 hr hVE
  have hup : MapsTo (a.zipChart t) half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hval z hz]
    exact ⟨_, QuantumZipper.RS.fwdMapInv_mem_H hRc hR0 t.coe_nonneg hz, rfl⟩
  have hinjh : InjOn (a.zipChart t) half := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hval z hz, hval w hw] at h
    exact congrArg pt (QuantumZipper.RS.injOn_fwdMapInv_H hRc hR0 t.coe_nonneg hz hw
      (OnePoint.coe_injective h))
  have hpole : ∀ p ∈ closure half, a.zipChart t p = pole → p = pole := by
    intro p hp h
    rw [hZ.2 hp] at h
    rcases N1_1.mem_cl_cases hp with h1 | ⟨z, hz, rfl⟩
    · exact h1
    · rw [N4_6Zip.uzChart_coe_of_mem hz] at h
      exact absurd h (OnePoint.coe_ne_infty _)
  refine ⟨⟨hcont, hinjh, hup, ?_, fun p hp q hq e =>
    N4_6Zip.zipChart_unique_interior ht0 hγ hV hV0 hr hVE hq hp e,
    N4_6Zip.zipChart_fibres ht0 hγ hV hV0 hr hVE⟩, htip, ?_, hpole, ?_, ?_⟩
  · refine (QuantumZipper.RS.differentiableOn_fwdMapInv hRc hR0 t.coe_nonneg).congr fun z hz => ?_
    show value (a.zipChart t (pt z)) = _
    rw [hval z hz]
    rfl
  · rw [hZ.2 N17_2Chart.pole_mem]
    rfl
  · have h1 := QuantumZipper.RS.image_fwdMapInv_H hRc hR0 t.coe_nonneg
    change _ = pt '' (QuantumZipper.H \ _)
    rw [← h1]
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (hval z hz).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, ⟨z, hz, rfl⟩, hval z hz⟩
  · intro hinj him p hp h
    have hγt : γ t = a.η t := by rw [hγE ⟨t.coe_nonneg, hr.le⟩]; simp
    rcases N1_1.mem_cl_cases hp with h1 | ⟨z, hz, rfl⟩
    · rw [h1, hZ.2 N17_2Chart.pole_mem] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [hZ.2 hp, N4_6Zip.uzChart_coe_of_mem hz] at h
      have h2 := tip_unique_trace hγ hV hV0 (t := t) (by exact_mod_cast ht0) (fun s hs e => ?_)
        (by rw [hγt]; exact him) hz ((OnePoint.coe_injective h).trans hγt.symm)
      · rw [h2]
      · rw [hγE ⟨hs.1, hs.2.le.trans hr.le⟩, hγt] at e
        exact hinj s.toNNReal ((Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2) e

end IGBlueprint.Lib.N10_7Fin
