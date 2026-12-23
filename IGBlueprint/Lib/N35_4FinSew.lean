import IGBlueprint.Lib.N35_4FinRes
import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.N23_1FinWindow
import IGBlueprint.Lib.N5_2

/-!
# Node 35.4: from the short windows to the whole radial path

`tip_ne`: if after every rational time the rest of the path misses, on short windows, the image of `z`,
then the whole path misses `z`: at the first visit of `z` the point is not on the old trace, hence it
is not swallowed before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_4FinSew

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew IGBlueprint.Lib.N35_4FinRes

/-- The lengths of the windows. -/
def len (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+6)

theorem len_pos (n : ℕ) : 0 < len n := by unfold len; positivity

theorem coe_len (n : ℕ) : (len n:ℝ) = 1/((n:ℝ)+6) := by unfold len; push_cast; rfl

theorem len_le (n : ℕ) : (len n:ℝ) ≤ π/16 := by
  rw [coe_len]
  have h : 1/((n:ℝ)+6) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  linarith [Real.pi_gt_three]

theorem exists_len {δ : ℝ} (hδ : 0 < δ) : ∃ n, (len n:ℝ) < δ := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n,(le_of_eq (coe_len n)).trans_lt (lt_of_le_of_lt ?_ hn)⟩
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **A point which is hit after `s` and not before is not swallowed at `s`, and its image is hit by
the rest of the path.** -/
theorem image_hit {W : Angle} (hW : Continuous W) {s u : ℝ≥0} (hs : diskGenerated W s)
    (hsc : ContinuousOn (radialTip W) (Icc 0 s)) (hu : diskGenerated (shiftW W s) u) {z : ℂ}
    (hz : z ∈ D) (hzs : z ∉ radialTip W '' Icc 0 s) (hhit : radialTip W (s+u) = z) :
    z ∈ radialDomain W s ∧ radialTip (shiftW W s) u = radialMap W s z := by
  have hW' := continuous_shiftW hW s
  have hWs := contW hW s
  have hbij := RadGen.bijOn_radialInv hWs
  have hinv := RadGen.invOn_radial hWs
  have hv : radialTip (shiftW W s) u ∈ closure D := tip_mem_closure hW' hu
  rw [radialTip_add hW hs.1 hu.1] at hhit
  -- `z` is in the closure of the remaining domain
  have hcl : z ∈ closure (radialDomain W s) := by
    rw [← hhit,← hbij.image_eq]
    exact hs.1.image_closure (mem_image_of_mem _ hv)
  have hO : IsOpen (D \ radialTip W '' Icc 0 s) :=
    Metric.isOpen_ball.sdiff (isCompact_Icc.image_of_continuousOn hsc).isClosed
  have hzdom : z ∈ radialDomain W s := by
    rw [hs.2.2.2.2.2] at hcl ⊢
    have hzO : z ∈ D \ radialTip W '' Icc 0 s := ⟨hz,hzs⟩
    obtain ⟨w,hwV,hwC⟩ := mem_closure_iff.1 hcl _ hO.connectedComponentIn (mem_connectedComponentIn hzO)
    rw [connectedComponentIn_eq hwC,← connectedComponentIn_eq hwV]
    exact mem_connectedComponentIn hzO
  refine ⟨hzdom,?_⟩
  by_cases hvD : radialTip (shiftW W s) u ∈ D
  · rw [← hhit]
    exact (hinv.1 hvD).symm
  · exfalso
    refine not_mem_image_of_frontier hs.1 hbij.injOn
      (fun S hS hSo => RadGen.isOpen_image_radialInv hWs hSo hS) hv hvD ?_
    rw [hhit,hbij.image_eq]
    exact hzdom

/-- **The whole path misses `z`.** -/
theorem tip_ne {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤) {z : ℂ}
    (hz : z ∈ D) (h : ∀ (s : ℚ) (n : ℕ), (r.rest (s:ℝ).toNNReal).valid ∧
      (z ∈ radialDomain r.W (s:ℝ).toNNReal → Soft (len n) (radialMap r.W (s:ℝ).toNNReal z)
        (r.rest (s:ℝ).toNNReal))) : ∀ t, r.tip t ≠ z := by
  intro t₀ h0
  have htop : ∀ t : ℝ≥0, (t:ℝ≥0∞) < r.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  have hgen : ∀ t, diskGenerated r.W t := fun t => hv.2 t (htop t)
  have htc : Continuous r.tip := by
    rw [← continuousOn_univ]
    exact hv.1.mono fun t _ => htop t
  -- the first visit
  have hKc : IsCompact (Icc 0 t₀ ∩ r.tip ⁻¹' {z}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage htc)
  obtain ⟨t₁,⟨ht₁I,ht₁⟩,hmin⟩ := hKc.exists_isLeast ⟨t₀,⟨bot_le,le_rfl⟩,h0⟩
  have ht₁z : r.tip t₁ = z := ht₁
  have hfirst : ∀ t < t₁, r.tip t ≠ z := fun t ht he =>
    absurd (hmin ⟨⟨bot_le,ht.le.trans ht₁I.2⟩,he⟩) (not_le.2 ht)
  have ht₁0 : 0 < t₁ := by
    refine pos_iff_ne_zero.2 fun he => ?_
    rw [he] at ht₁z
    have h1 : r.tip 0 = cis (r.W 0) := N23_1.radialTip_at_zero (hgen 0)
    have h2 : ‖z‖ < 1 := by simpa [D, Metric.mem_ball, dist_zero_right] using hz
    rw [← ht₁z,h1,SW.norm_cis'] at h2
    exact lt_irrefl _ h2
  -- a short window around the first visit
  obtain ⟨δ,hδ,hosc⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := t₁)) (π/32) (by positivity)
  obtain ⟨n,hn⟩ := exists_len hδ
  have ht₁r : (0:ℝ) < t₁ := by exact_mod_cast ht₁0
  obtain ⟨s,hs1,hs2⟩ := exists_rat_btwn (show max ((t₁:ℝ)-len n) 0 < t₁ from
    max_lt (by linarith [NNReal.coe_pos.2 (len_pos n)]) ht₁r)
  have hs0 : (0:ℝ) < s := (le_max_right _ _).trans_lt hs1
  have hs3 : (t₁:ℝ)-len n < s := (le_max_left _ _).trans_lt hs1
  obtain ⟨hrv,hsoft⟩ := h s n
  set s' : ℝ≥0 := (s:ℝ).toNNReal with hs'
  have hs'c : (s':ℝ) = s := Real.coe_toNNReal _ hs0.le
  have hst : s' < t₁ := by rw [← NNReal.coe_lt_coe,hs'c]; exact hs2
  have hadd : s'+(t₁-s') = t₁ := add_tsub_cancel_of_le hst.le
  have hrl : (r.rest s').life = ⊤ := by
    change r.life-s' = ⊤
    rw [hl]; exact ENNReal.top_sub_coe
  have hrtop : ∀ t : ℝ≥0, (t:ℝ≥0∞) < (r.rest s').life := fun t => by
    rw [hrl]; exact ENNReal.coe_lt_top
  have hzs : z ∉ radialTip r.W '' Icc 0 s' := by
    rintro ⟨t,ht,he⟩
    exact hfirst t (ht.2.trans_lt hst) he
  obtain ⟨hzd,hhit⟩ := image_hit hc (hgen s') htc.continuousOn (hrv.2 (t₁-s') (hrtop _)) hz hzs
    (by rw [hadd]; exact ht₁z)
  have hlen : t₁-s' ≤ len n := by
    rw [tsub_le_iff_right,← NNReal.coe_le_coe,NNReal.coe_add,hs'c]
    linarith
  refine miss_of_soft (r := r.rest s') (hc.comp (continuous_const.add continuous_id)) hrv (hsoft hzd)
    (hrtop _) (fun v hv' => ?_) (t₁-s') hlen hhit
  have hd (v : ℝ≥0) (hv' : v ≤ len n) : |r.W (s'+v)-r.W t₁| < π/32 := by
    have h1 : (v:ℝ) ≤ len n := by exact_mod_cast hv'
    have := hosc (x := s'+v) (by
      rw [NNReal.dist_eq,NNReal.coe_add,hs'c,abs_lt]
      constructor <;> linarith [v.2])
    rwa [Real.dist_eq] at this
  change |r.W (s'+v)-r.W (s'+0)| ≤ π/16
  have h1 := abs_lt.1 (hd v hv')
  have h2 := abs_lt.1 (hd 0 bot_le)
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

end IGBlueprint.Lib.N35_4FinSew
