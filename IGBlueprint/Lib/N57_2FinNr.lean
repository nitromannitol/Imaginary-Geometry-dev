import IGBlueprint.Lib.N57_2FinBnd

/-!
# Node 57.2: the banks near the target

`near_tb`: near the target the band is the band after the cut. `pull_near`: near the target the chart can be inverted. `near_int`, `near_con`: the
two clauses of `occupiedAt` on the start of the banks, said with neighborhoods. `cov_ph`: the cover after the lifted chart is a function of the cover.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec deck_eq_of_cover_exp_eq radialCoverInv_boundary_ne_interior)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve} {a : ℝ} {c : Curve}

/-! ### The start of a simple curve -/

theorem start_nbhd (hs : c.Simple) {a : ℝ} (ha : 0 < a) : ∃ O, IsOpen O ∧ c.start ∈ O ∧ ∀ t ∈ I, c.run t ∈ O → t < a := by
  rcases lt_or_ge 1 a with h | h
  · exact ⟨univ, isOpen_univ, mem_univ _, fun t ht _ => ht.2.trans_lt h⟩
  refine ⟨(c.run '' Icc a 1)ᶜ, (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed.isOpen_compl, ?_, fun t ht h1 => ?_⟩
  · rintro ⟨u, hu, e⟩
    have := hs ⟨ha.le.trans hu.1, hu.2⟩ ⟨le_rfl, zero_le_one⟩ e
    rw [this] at hu; exact absurd hu.1 (not_le.2 ha)
  · by_contra hn; exact h1 ⟨t, ⟨not_lt.1 hn, ht.2⟩, rfl⟩

theorem start_time {O : Set Sph} (hO : IsOpen O) (h : c.start ∈ O) : ∃ a ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 a, c.run t ∈ O := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (N17_2Window.continuous_run c)) 0 h
  refine ⟨min (δ/2) (1/2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ht => hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_left _ _)).trans_lt (by linarith)

theorem near_int (hs : c.Simple) : c.interiorStart ↔ ∃ O, IsOpen O ∧ c.start ∈ O ∧ ∀ w ∈ c.trace, w ∈ O → w ≠ c.start → w ∈ half := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨O, hO, h0, h1⟩ := start_nbhd hs ha.1
    refine ⟨O, hO, h0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ hw hn
    exact h ⟨t, ⟨ht.1.lt_of_ne fun e => hn (by rw [← e]; rfl), (h1 t ht hw).le⟩, rfl⟩
  · rintro ⟨O, hO, h0, h1⟩
    obtain ⟨a, ha, h2⟩ := start_time hO h0
    refine ⟨a, ha, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ I := ⟨ht.1.le, ht.2.trans ha.2.le⟩
    exact h1 _ ⟨t, ht', rfl⟩ (h2 t ⟨ht.1.le, ht.2⟩) fun e => ht.1.ne' (hs ht' ⟨le_rfl, zero_le_one⟩ e)

theorem near_con (hs : c.Simple) {S : Set Sph} (hS : S ⊆ c.trace) : (∀ t ∈ Ioo (0:ℝ) 1, (c.run '' Ioo 0 t ∩ S).Nonempty) ↔
    ∀ O, IsOpen O → c.start ∈ O → ∃ w ∈ S, w ∈ O ∧ w ≠ c.start := by
  constructor
  · intro h O hO h0
    obtain ⟨a, ha, h2⟩ := start_time hO h0
    obtain ⟨_, ⟨t, ht, rfl⟩, hw⟩ := h a ha
    exact ⟨_, hw, h2 t ⟨ht.1.le, ht.2.le⟩, fun e => ht.1.ne' (hs ⟨ht.1.le, ht.2.le.trans ha.2.le⟩ ⟨le_rfl, zero_le_one⟩ e)⟩
  · intro h t ht
    obtain ⟨O, hO, h0, h1⟩ := start_nbhd hs ht.1
    obtain ⟨w, hw, hwO, hn⟩ := h O hO h0
    obtain ⟨u, hu, rfl⟩ := hS hw
    exact ⟨_, ⟨u, ⟨hu.1.lt_of_ne fun e => hn (by rw [← e]; rfl), h1 u hu hwO⟩, rfl⟩, hw⟩

/-! ### The band near the target -/

/-- **Near the target the band is the band after the cut.** -/
theorem near_tb (h : Is Z X) (h0 : X.finish = pt 0) (hc : Cut X.run a) :
    ∃ O, IsOpen O ∧ pt 0 ∈ O ∧ (∀ w ∈ Z.closed, w ∈ O → w ∈ (Tb Z X a).closed) ∧ ∀ s, ∀ w ∈ (Z s).trace, w ∈ O → w ∈ (Tb Z X a s).trace := by
  have hP := pre_of_ordered h.ord
  have hE := ends_of h.ord
  have hm := bank_through hP hc
  have t := trunc_tb hE hc hm
  have hT := h.tb hc
  have g : Good Z X a := ⟨hc, hm, pre_of_ordered hT.1.ord⟩
  have hz : X.run a ∈ Z.contacts := ⟨hm _, hm _⟩
  have hne : X.run a ≠ pt 0 := fun e => by
    have e1 : X.run a = X.run 1 := e.trans h0.symm
    exact hc.1.2.ne' (hc.2 a ⟨hc.1.1.le, le_rfl⟩ 1 ⟨hc.1.2.le, le_rfl⟩ e1).2
  obtain ⟨O, hO, h1, h2⟩ := nbhd (Z := Z) (A := farD Z (X.run a)) (T := farT Z (X.run a)) (x := pt 0) (fun C hC => hC.1) (closedT h.ord hz).2
    (frontT h.ord hz).2 (fun ⟨s, hs⟩ => hne (prec_eq hs (h0 ▸ (start_last h.ord hs.1).2)))
    fun C hC hw => half_ne (h.disk C hC.1 hw) rfl
  have key : ∀ s, ∀ w ∈ (Z s).trace, w ∈ O → w ∈ (Tb Z X a s).trace := fun s w hw hwO => by
    rcases prec_total hw (hm s) with h3 | h3
    · exact (tb_mem hE g hw).2 h3.2.2
    · exact absurd ⟨s, h3⟩ (h2 w hwO).1
  refine ⟨O, hO, h1, fun w hw hwO => ?_, key⟩
  rcases hw with hw | hw
  · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
    rcases disk_side h.ord hz hC with h3 | h3
    · refine Or.inl (mem_iUnion₂.2 ⟨C, ?_, hwC⟩)
      rw [hT.2.1]
      exact ⟨hC, (trunc_iff hP t h3.2.1).1 ((tb_mem hE g h3.2.1).2 h3.2.2.2)⟩
    · exact absurd hwC ((h2 w hwO).2 C h3)
  · obtain ⟨s, hs⟩ := of_rim hw
    exact walk_closed s (key s w hs hwO)

/-- A disk is a disk after each early cut. -/
theorem disk_early (h : Is Z X) {a : ℝ} (hc : Cut X.run a) {C : Chamber} (hC : C ∈ Z.disks) (ha : a < C.last X) : C ∈ (Tb Z X a).disks := by
  have hP := pre_of_ordered h.ord
  have t := trunc_tb (ends_of h.ord) hc (bank_through hP hc)
  rw [(h.tb hc).2.1]
  exact ⟨hC, (chamber_side hP t hC).resolve_left (not_le.2 ha)⟩

/-- **The chart can be inverted near the target.** -/
theorem pull_near {φ : SphereMap} {K O : Set Sph} (hK : IsClosed K) (hφ : ContinuousOn φ K) (h0 : ∀ x ∈ K, φ x = pt 0 → x = pt 0) (hO : IsOpen O)
    (h : pt 0 ∈ O) : ∃ O', IsOpen O' ∧ pt 0 ∈ O' ∧ ∀ x ∈ K, φ x ∈ O' → x ∈ O := by
  have h1 : IsCompact (K \ O) := (hK.inter hO.isClosed_compl).isCompact
  refine ⟨(φ '' (K \ O))ᶜ, (h1.image_of_continuousOn (hφ.mono sdiff_subset)).isClosed.isOpen_compl, ?_, fun x hx h2 => ?_⟩
  · rintro ⟨x, hx, e⟩; rw [h0 x hx.1 e] at hx; exact hx.2 h
  · by_contra hn; exact h2 ⟨x, ⟨hx, hn⟩, rfl⟩

/-! ### The cover -/

section Cover

variable {W : Angle} {T : ℝ≥0} (hA : AllGen W) {v v' : ℂ} (h0 : W 0 = 2 * v.arg)
include hA h0

theorem cov_wp {w : ℂ} (hw : 0 ≤ w.im) : coverDisk v (wp (ph W T w)) = pt (radialInv W T (Complex.exp (Complex.I * (w + W T)))) := by
  have h1 := (radialCoverInv_spec hA.cont (hA.gen0 T)).2.2.2.2.2.1 (w + W T) (by simpa using hw)
  rw [cover_wp, ← h1]
  unfold ph cis
  rw [← Complex.exp_add]
  congr 2
  push_cast [← h0]; ring

/-- The cover after the chart as a function of the cover. -/
theorem cov_ph (x : Sph) (hx : x ∈ closure half) :
    coverDisk v (Ph W T x) = pt (radialInv W T (cis (W T - 2 * v'.arg) * value (coverDisk v' x))) := by
  by_cases hx0 : x = pt 0
  · rw [hx0, Ph_zero]
    have h1 : ∀ v, coverDisk v (pt 0) = pt 0 := fun v => by unfold coverDisk; rw [ite_eq_left rfl]
    rw [h1, h1, N59_2Fin.value_pt, mul_zero, radialInv_zero (hA.cont.comp continuous_real_toNNReal).continuousOn]
  · have h2 := wp_wc hx0
    have h3 := wc_im hx0 hx
    unfold Ph
    rw [ite_eq_right hx0, cov_wp hA h0 h3]
    conv_rhs => rw [← h2, cover_wp, N59_2Fin.value_pt]
    congr 2
    unfold cis
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- **The cover separates an interior point after the chart if it does so before.** -/
theorem cov_inj {x y : Sph} (hx : x ∈ half) (hy : y ∈ closure half) (hy0 : y ≠ pt 0) (h : coverDisk v (Ph W T x) = coverDisk v (Ph W T y)) :
    coverDisk v' x = coverDisk v' y := by
  have hx0 := half_ne hx
  have h3 := half_wc hx
  have h4 := wc_im hy0 hy
  have hs := radialCoverInv_spec hA.cont (hA.gen0 T)
  unfold Ph at h
  rw [ite_eq_right hx0, ite_eq_right hy0, cov_wp hA h0 h3.le, cov_wp hA h0 h4] at h
  have e := OnePoint.coe_injective h
  rw [← hs.2.2.2.2.2.1 _ (by simpa using h3.le), ← hs.2.2.2.2.2.1 _ (by simpa using h4)] at e
  obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e
  rw [← hs.2.2.2.2.2.2] at hn
  have h5 : (wc x + W T : ℂ) ∈ H := by show 0 < (wc x + W T : ℂ).im; simpa using h3
  have hi : (wc y + W T + 2 * π * n : ℂ).im = (wc y).im := by
    have : (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) := by push_cast; ring
    rw [this]; simp
  have e2 : wc x = wc y + 2 * π * n := by
    rcases h4.eq_or_lt with h6 | h6
    · exact absurd hn (radialCoverInv_boundary_ne_interior hA.cont (hA.gen0 T) h5 (by rw [hi, ← h6]))
    · have h7 := hs.2.2.2.2.1 h5 (show 0 < (wc y + W T + 2 * π * n : ℂ).im by rw [hi]; exact h6) hn
      linear_combination h7
  rw [← wp_wc hx0, ← wp_wc hy0, cover_wp, cover_wp, e2, show Complex.I * (wc y + 2 * π * n) = Complex.I * wc y + (n : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Cover

end IGBlueprint.Lib.N57_2Fin
