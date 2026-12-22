import IGBlueprint.Lib.N4_6TipClass
import InteractingSLE.Spec.ZhanGT4.A2Part3PC
import InteractingSLE.Spec.Supplement.GW2NuConv

/-!
# Node 43.4: the marks of the cut word at the images of earlier contacts

`mass_right`: let `x > 0` be a point where the inverse chart at the time `t` has a real value which is swallowed. The marks whose
images are at `x` are the swallowed ones (or there are none), and the sum of their weights is above `-2`, since it is the sum at a
collision before `t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N43_4Fin

open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (H fwdMapInv)

variable {U : ℝ → ℝ}

/-- A swallowed mark has met the driver. -/
theorem collision_of_dead (hU : Continuous U) (hU0 : U 0 = 0) {y t : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hd : ¬ Alive U y t) :
    ∃ r ∈ Icc 0 t, rightImg U y r = U r := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ r ∈ Icc 0 t, 0 < rightImg U y r - U r := fun r hr =>
    sub_pos.2 (lt_of_le_of_ne (le_rightImg hU y hr.1) (Ne.symm (hcon r hr)))
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht)
    (((continuousOn_rightImg hU y).mono fun r hr => hr.1).sub hU.continuousOn) (f := fun r => rightImg U y r - U r)
  have h0 := hpos 0 ⟨le_rfl, ht⟩
  rw [rightImg_zero hU hU0 hy, hU0, sub_zero] at h0
  have ha : Alive U y 0 := alive_zero_iff.2 (by rw [hU0, sub_zero]; exact h0)
  refine hd (ha.of_forall_le_cflow hU le_rfl (hpos r₀ hr₀) fun u hu hau => ?_)
  have h1 : rightImg U y r₀ - U r₀ ≤ rightImg U y u - U u := hmin hu
  rw [rightImg_eq_gImg hU hu.1 hau] at h1
  simpa [gImg] using h1

theorem dead_of_collision (hU : Continuous U) {y r : ℝ} (hr : 0 ≤ r) (h : rightImg U y r = U r) : ¬ Alive U y r := fun ha => by
  rw [rightImg_eq_gImg hU hr ha] at h
  exact (ha.lt_gImg hU ⟨hr, le_rfl⟩).ne' h

/-- The value of the inverse chart at the image of a point which is alive. -/
theorem value_alive (hU : Continuous U) (hU0 : U 0 = 0) {t : ℝ} (ht : 0 ≤ t) (hB : HasBdryLimits (fwdMapInv U t)) {y x : ℝ}
    (hy : Alive U y t) (h : gImg U y t - U t = x) : extendFrom H (fwdMapInv U t) x = y := by
  have h1 := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hU hU0 ht (show (0 : ℝ) ≤ ((y : ℂ)).im by simp)
    (WangWu.isForwardSol_of_alive hU hy)
  have e : (cflow U y t : ℂ) = (x : ℂ) := by rw [← h]; simp [gImg]
  rw [← e]; exact h1

/-- **The marks at the image of a contact.** -/
theorem mass_right (hU : Continuous U) (hU0 : U 0 = 0) {t : ℝ} (ht : 0 ≤ t) (hB : HasBdryLimits (fwdMapInv U t)) {n : ℕ}
    {y ρ : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) {x c : ℝ} (hF : extendFrom H (fwdMapInv U t) x = c) (hc : ¬ Alive U c t)
    (hr : ∀ r ∈ Icc 0 t, -2 < ∑ i, if rightImg U (y i) r = U r then ρ i else 0) :
    -2 < ∑ i, if rightImg U (y i) t - U t = x then ρ i else 0 := by
  classical
  -- the marks with this image are swallowed
  have hdead : ∀ i, rightImg U (y i) t - U t = x → ¬ Alive U (y i) t := fun i hi ha => by
    rw [rightImg_eq_gImg hU ht ha] at hi
    have h1 := value_alive hU hU0 ht hB ha hi
    rw [hF] at h1
    exact hc (by rw [Complex.ofReal_injective h1]; exact ha)
  by_cases hne : ∃ i, rightImg U (y i) t - U t = x
  · obtain ⟨i₀, hi₀⟩ := hne
    -- all swallowed marks have this image
    have hall : ∀ i, ¬ Alive U (y i) t → rightImg U (y i) t - U t = x := fun i hi => by
      rcases le_total (y i) (y i₀) with h | h
      · rw [Theorem14.GW2Nu.rightImg_eq_of_not_alive_of_le hU ht h (hdead i₀ hi₀)]; exact hi₀
      · rw [← Theorem14.GW2Nu.rightImg_eq_of_not_alive_of_le hU ht h hi]; exact hi₀
    obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun i => ¬ Alive U (y i) t).exists_max_image y
      ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdead i₀ hi₀⟩⟩
    have hj' := (Finset.mem_filter.1 hj).2
    obtain ⟨r, hr0, hcol⟩ := collision_of_dead hU hU0 ht (hy j) hj'
    have h1 := hr r hr0
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hiff : rightImg U (y i) r = U r ↔ rightImg U (y i) t - U t = x := by
      constructor
      · intro h
        exact hall i fun ha => dead_of_collision hU hr0.1 h (ha.mono hr0.2)
      · intro h
        have h2 := hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdead i h⟩)
        exact le_antisymm ((rightImg_mono_index hU hr0.1 h2).trans hcol.le) (le_rightImg hU _ hr0.1)
    simp only [hiff]
  · push Not at hne
    rw [Finset.sum_eq_zero fun i _ => if_neg (hne i)]
    norm_num

/-- **No mark below the image of a contact**: a mark with a smaller image has no swallowed partner. -/
theorem none_below (hU : Continuous U) (hU0 : U 0 = 0) {t : ℝ} (ht : 0 ≤ t) (hB : HasBdryLimits (fwdMapInv U t)) {y x c : ℝ}
    (hy : 0 ≤ y) (hF : extendFrom H (fwdMapInv U t) x = c) (hc : ¬ Alive U c t) (hx : rightImg U y t - U t < x) : False := by
  obtain ⟨r, h1, h2, h3⟩ := ZhanGT4.A2X.P3.exists_alive_gImg_eq_of_rightImg_lt hU ht (show rightImg U y t < x + U t by linarith)
  have h4 := value_alive hU hU0 ht hB h2 (x := x) (by rw [h3]; ring)
  rw [hF] at h4
  exact hc (by rw [Complex.ofReal_injective h4]; exact h2)

end IGBlueprint.Lib.N43_4Fin
