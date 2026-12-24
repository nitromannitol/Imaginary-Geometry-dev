import IGBlueprint.Lib.N78_MzoBnk
import IGBlueprint.Lib.N62_2FinTl

/-!
# Node 78.1, `PoleFarStep`: from a point of the bank to the tip

`bank_end`: the integer of `Near` at a point `Z₁` of the bank is the one of the secant from `Z₁` to the tip, if the tip is far away and the end of the ray is
an arc along which the argument of the ray is known.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N27_1Fin
open IGBlueprint.Lib.N78_Mvr (key_int)
local notation "QH" => QuantumZipper.H

variable {e : PlaneRay} {q Z₁ : ℝ} {T : ℝ → ℝ} {d : Side} {σ : ℂ × ℝ → ℝ}

theorem tip_mem : -e.U q ∈ Jb e q Z₁ := right_mem_uIcc
theorem one_mem : Z₁ ∈ Jb e q Z₁ := left_mem_uIcc

/-- The order from the bank to the tip. -/
theorem bank_dir {Z : ℝ} (h : Z ∈ Bk d e q) : d.select (Z < -e.U q) (-e.U q < Z) := by
  cases d
  · have h1 : Z + e.U q ∈ Ioo (-e.X q) 0 := h
    show Z < -e.U q; linarith [h1.2]
  · have h1 : Z + e.U q ∈ Ioo 0 (2 * π - e.X q) := h
    show -e.U q < Z; linarith [h1.1]

/-- The piece from a point to the tip, without the tip. -/
theorem seg_sub {Z₀ : ℝ} (h0 : Z₀ ∈ Jb e q Z₁) : uIcc Z₀ (-e.U q) ⊆ Jb e q Z₁ := uIcc_subset_uIcc h0 tip_mem

/-- Points a little later. -/
theorem toward (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) {Z₀ : ℝ} (h0 : Z₀ ∈ Jb e q Z₁) (hne : Z₀ ≠ -e.U q) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Z ∈ Jb e q Z₁, Z ≠ -e.U q ∧ Z ∈ Ioo (Z₀ - ρ) (Z₀ + ρ) ∧ T Z₀ < T Z := by
  have hb := jb_bank h1 h0 hne
  have hdir := bank_dir hb
  have hsub := seg_sub h0
  cases d
  · have hdir : Z₀ < -e.U q := hdir
    obtain ⟨Z, a1, a2⟩ := exists_between (lt_min hdir (show Z₀ < Z₀ + ρ by linarith))
    have a3 := a2.trans_le (min_le_left _ _)
    have m : Z ∈ Jb e q Z₁ := hsub (by rw [uIcc_of_le hdir.le]; exact ⟨a1.le, a3.le⟩)
    exact ⟨Z, m, a3.ne, ⟨by linarith, a2.trans_le (min_le_right _ _)⟩, (time_lt (d := .left) hT hb (jb_bank h1 m a3.ne)).2 a1⟩
  · have hdir : -e.U q < Z₀ := hdir
    obtain ⟨Z, a1, a2⟩ := exists_between (max_lt hdir (show Z₀ - ρ < Z₀ by linarith))
    have a3 := (le_max_left _ _).trans_lt a1
    have m : Z ∈ Jb e q Z₁ := hsub (by rw [uIcc_of_ge hdir.le]; exact ⟨a3.le, a2.le⟩)
    exact ⟨Z, m, a3.ne', ⟨(le_max_right _ _).trans_lt a1, by linarith⟩, (time_lt (d := .right) hT hb (jb_bank h1 m a3.ne')).2 a2⟩

/-- The bank from `Z₁`, without the tip. -/
def Jo (e : PlaneRay) (q Z₁ : ℝ) : Set ℝ := {Z | Z ∈ Jb e q Z₁ ∧ Z ≠ -e.U q}

theorem jo_pre (h1 : Z₁ ∈ Bk d e q) : IsPreconnected (Jo e q Z₁) := by
  have hdir := bank_dir h1
  cases d
  · have hdir : Z₁ < -e.U q := hdir
    have e1 : Jo e q Z₁ = Ico Z₁ (-e.U q) := by
      ext Z; unfold Jo Jb; rw [uIcc_of_le hdir.le]
      exact ⟨fun h => ⟨h.1.1, h.1.2.lt_of_ne h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne⟩⟩
    rw [e1]; exact isPreconnected_Ico
  · have hdir : -e.U q < Z₁ := hdir
    have e1 : Jo e q Z₁ = Ioc (-e.U q) Z₁ := by
      ext Z; unfold Jo Jb; rw [uIcc_of_ge hdir.le]
      exact ⟨fun h => ⟨h.1.1.lt_of_ne h.2.symm, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
    rw [e1]; exact isPreconnected_Ioc

theorem jo_one (h1 : Z₁ ∈ Bk d e q) : Z₁ ∈ Jo e q Z₁ := ⟨one_mem, ne_tip h1⟩

theorem near_uni (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) {Z₀ : ℝ} (h0 : Z₀ ∈ Jo e q Z₁) {c c' : ℤ} (h : Near e q Z₁ T σ c Z₀)
    (h' : Near e q Z₁ T σ c' Z₀) : c = c' := by
  obtain ⟨ρ, hρ, a⟩ := h
  obtain ⟨ρ', hρ', a'⟩ := h'
  obtain ⟨Z, m, -, hr, hlt⟩ := toward hT h1 h0.1 h0.2 (lt_min hρ hρ')
  have l1 := min_le_left ρ ρ'
  have l2 := min_le_right ρ ρ'
  have b1 := a Z₀ h0.1 Z m ⟨by linarith, by linarith⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩ hlt
  have b2 := a' Z₀ h0.1 Z m ⟨by linarith, by linarith⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩ hlt
  exact key_int (by linarith)

/-- **One integer along the bank.** -/
theorem near_all (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) (hσ : Sig e q Z₁ σ) {c : ℤ} (hc : Near e q Z₁ T σ c Z₁) {Z₂ : ℝ} (h2 : Z₂ ∈ Jo e q Z₁) :
    Near e q Z₁ T σ c Z₂ := by
  refine ((jo_pre h1).induction₂ (fun x y => ∀ c, Near e q Z₁ T σ c x ↔ Near e q Z₁ T σ c y) (fun x hx => ?_) (fun x y z _ _ _ a b c => (a c).trans (b c))
    (fun x y _ _ a c => (a c).symm) (jo_one h1) h2 c).1 hc
  obtain ⟨c₀, ρ, hρ, h⟩ := exists_near he hT h1 hσ hx.1 hx.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show x - ρ < x by linarith) (show x < x + ρ by linarith))] with y hy hyr c
  have hy0 : Near e q Z₁ T σ c₀ y := by
    refine ⟨min (y - (x - ρ)) (x + ρ - y), lt_min (by linarith [hyr.1]) (by linarith [hyr.2]), fun Y hY Z hZ a b => ?_⟩
    have l1 := min_le_left (y - (x - ρ)) (x + ρ - y)
    have l2 := min_le_right (y - (x - ρ)) (x + ρ - y)
    exact h Y hY Z hZ ⟨by linarith [a.1], by linarith [a.2]⟩ ⟨by linarith [b.1], by linarith [b.2]⟩
  exact ⟨fun k => near_uni hT h1 hx k ⟨ρ, hρ, h⟩ ▸ hy0, fun k => near_uni hT h1 hy k hy0 ▸ ⟨ρ, hρ, h⟩⟩

/-- The time is continuous on the bank. -/
theorem time_cont (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) : ContinuousOn T (Jo e q Z₁) := fun Z hZ => by
  obtain ⟨ρ, hL⟩ := exists_loc he hT (jb_bank h1 hZ.1 hZ.2)
  have h2 := (hL.t_cont he).continuousAt (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-ρ) ρ from ⟨by linarith [hL.rpos], hL.rpos⟩))
  have h3 : ContinuousAt (fun Y : ℝ => T (Z + (Y - Z))) Z := ContinuousAt.comp (f := fun Y : ℝ => Y - Z) (g := fun x => T (Z + x)) (by rw [sub_self]; exact h2) (by fun_prop)
  simpa using h3.continuousWithinAt

/-- The times on the bank come near the time of the tip. -/
theorem time_near (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) (hs : ∀ x < q, e.η x ≠ e.η q) {x : ℝ} (hx : x < q) : ∃ Z ∈ Jo e q Z₁, x < T Z := by
  by_contra! hcon
  have hnb : (𝓝[Jo e q Z₁] (-e.U q)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have hdir := bank_dir h1
    have h2 : (openSegment ℝ Z₁ (-e.U q)) ⊆ Jo e q Z₁ := by
      rw [openSegment_eq_Ioo' (ne_tip h1)]
      intro Y hY
      refine ⟨Ioo_subset_Icc_self hY, fun h => ?_⟩
      rw [h] at hY
      rcases le_total Z₁ (-e.U q) with h3 | h3
      · rw [max_eq_right h3] at hY; exact lt_irrefl _ hY.2
      · rw [min_eq_right h3] at hY; exact lt_irrefl _ hY.1
    refine closure_mono h2 ?_
    rw [openSegment_eq_Ioo' (ne_tip h1), closure_Ioo (min_lt_max.2 (ne_tip h1)).ne]
    exact right_mem_uIcc
  have l1 := ((fe_real_cont he hT h1) _ tip_mem).tendsto.mono_left (nhdsWithin_mono _ (show Jo e q Z₁ ⊆ Jb e q Z₁ from fun Z h => h.1))
  rw [fe_tip he] at l1
  have h3 : e.η q ∈ e.trace x := (N62_2Fin.closed_trace he x).mem_of_tendsto l1 (by
    filter_upwards [self_mem_nhdsWithin] with Z hZ
    rw [fe_bank he hT (jb_bank h1 hZ.1 hZ.2)]
    exact Or.inr ⟨T Z, hcon Z hZ, rfl⟩)
  rcases h3 with h3 | ⟨y, hy, h3⟩
  · exact he.ne q h3
  · exact hs y (lt_of_le_of_lt hy hx) h3

/-- Every time after the one of `Z₁` is on the bank. -/
theorem time_onto (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) (hs : ∀ x < q, e.η x ≠ e.η q) {x : ℝ} (hx : x < q) (hx1 : T Z₁ ≤ x) :
    ∃ Z ∈ Jo e q Z₁, T Z = x := by
  obtain ⟨Y, hY, hlt⟩ := time_near he hT h1 hs hx
  exact (jo_pre h1).intermediate_value (jo_one h1) hY (time_cont he hT h1) ⟨hx1, hlt.le⟩

/-- **From the bank to the tip.** -/
theorem bank_end (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) (hs : ∀ x < q, e.η x ≠ e.η q) (hσ : Sig e q Z₁ σ) {c : ℤ}
    (hc : Near e q Z₁ T σ c Z₁) {z : ℂ} {t₂ : ℝ} (h12 : T Z₁ ≤ t₂) (h2q : t₂ < q) (hfar : ∀ x ∈ Icc (T Z₁) t₂, ‖e.η x + z‖ < ‖e.η q + z‖)
    {S₂ : ℝ → ℝ} (S1 : ContinuousOn S₂ (Ioc t₂ q)) (S2 : ∀ x ∈ Ioc t₂ q, ArgOf (S₂ x) (e.η x - e.η t₂)) (S3 : ∀ᶠ x in 𝓝[>] t₂, S₂ x = Eo e t₂ x)
    (S4 : S₂ q = (e.η q + z).arg + (1 - (e.η t₂ + z) / (e.η q + z)).arg) :
    ∀ Z ∈ Jo e q Z₁, T Z ≤ t₂ → σ ((Z : ℂ), -e.U q) = (e.η q + z).arg + (1 - (e.η (T Z) + z) / (e.η q + z)).arg + c * (2 * π) := by
  classical
  obtain ⟨Z₂, hZ₂, hTZ⟩ := time_onto he hT h1 hs h2q h12
  have hb2 := jb_bank h1 hZ₂.1 hZ₂.2
  have hc2 := near_all he hT h1 hσ hc hZ₂
  set tp := -e.U q with htp
  -- the time up to the tip
  set T' : ℝ → ℝ := fun Z => if Z = tp then q else T Z with hT'
  have hTn : ∀ Z, Z ≠ tp → T' Z = T Z := fun Z h => ite_eq_right h
  have hTt : T' tp = q := ite_eq_left rfl
  have hle : ∀ Z ∈ Jo e q Z₁, T Z < q := fun Z hZ => by
    obtain ⟨Y, hY, -, -, hlt⟩ := toward hT h1 hZ.1 hZ.2 one_pos
    by_cases h : T Z < q
    · exact h
    · obtain ⟨Y, hY, hY', -, hlt⟩ := toward hT h1 hZ.1 hZ.2 one_pos
      exact hlt.trans_le (hT.val _ (bk_sub (jb_bank h1 hY hY'))).2.2
  have hFT : ∀ Z ∈ Jb e q Z₁, Fe e q Z = e.η (T' Z) := fun Z hZ => by
    by_cases h : Z = tp
    · rw [h, hTt]; exact fe_tip he
    · rw [hTn Z h]; exact fe_bank he hT (jb_bank h1 hZ h)
  have hTc : ContinuousOn T' (Jb e q Z₁) := fun Z hZ => by
    by_cases h : Z = tp
    · rw [h]
      refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rw [hTt] at hx
        obtain ⟨Y, hY, hxY⟩ := time_near he hT h1 hs hx
        have hYb := jb_bank h1 hY.1 hY.2
        have hdY := bank_dir hYb
        have key : ∀ W ∈ Jb e q Z₁, d.select (Y < W) (W < Y) → x < T' W := fun W hW hd => by
          by_cases hWt : W = tp
          · rw [hWt, hTt]; exact hx
          · rw [hTn W hWt]; exact hxY.trans ((time_lt hT hYb (jb_bank h1 hW hWt)).2 hd)
        cases d
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show Y < tp from hdY))] with W a b using key W a b
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show tp < Y from hdY))] with W a b using key W a b
      · rw [hTt] at hx
        filter_upwards [self_mem_nhdsWithin] with W hW
        by_cases hWt : W = tp
        · rw [hWt, hTt]; exact hx
        · rw [hTn W hWt]; exact (hle W ⟨hW, hWt⟩).trans hx
    · have h3 : ContinuousWithinAt T (Jb e q Z₁) Z := (time_cont he hT h1 Z ⟨hZ, h⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)] with W a b using ⟨a, b⟩)
      refine h3.congr_of_eventuallyEq ?_ (hTn Z h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)] with W b using hTn W b
  -- from `Z₂` to the tip
  set K : Set ℝ := {Z | Z ∈ uIcc Z₂ tp ∧ Z ≠ Z₂} with hK
  have hKJ : K ⊆ Jb e q Z₁ := fun Z hZ => seg_sub hZ₂.1 hZ.1
  have hd2 := bank_dir hb2
  have hKp : IsPreconnected K := by
    cases d
    · have hd2 : Z₂ < tp := hd2
      have e1 : K = Ioc Z₂ tp := by
        ext Z; rw [hK, uIcc_of_le hd2.le]
        exact ⟨fun h => ⟨h.1.1.lt_of_ne h.2.symm, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
      rw [e1]; exact isPreconnected_Ioc
    · have hd2 : tp < Z₂ := hd2
      have e1 : K = Ico tp Z₂ := by
        ext Z; rw [hK, uIcc_of_ge hd2.le]
        exact ⟨fun h => ⟨h.1.1, h.1.2.lt_of_ne h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne⟩⟩
      rw [e1]; exact isPreconnected_Ico
  have hKt : ∀ Z ∈ K, T' Z ∈ Ioc t₂ q := fun Z hZ => by
    by_cases h : Z = tp
    · rw [h, hTt]; exact ⟨h2q, le_rfl⟩
    · rw [hTn Z h, ← hTZ]
      refine ⟨(time_lt hT hb2 (jb_bank h1 (hKJ hZ) h)).2 ?_, (hle Z ⟨hKJ hZ, h⟩).le⟩
      have h3 := hZ.1
      cases d
      · rw [uIcc_of_le (show Z₂ ≤ tp from le_of_lt hd2)] at h3; exact h3.1.lt_of_ne hZ.2.symm
      · rw [uIcc_of_ge (show tp ≤ Z₂ from le_of_lt hd2)] at h3; exact h3.2.lt_of_ne hZ.2
  have hF2 : Fe e q Z₂ = e.η t₂ := by rw [hFT _ hZ₂.1, hTn _ hZ₂.2, hTZ]
  have hKD : ∀ Z ∈ K, ((Z₂ : ℂ), Z) ∈ Do e q Z₁ := fun Z hZ => ⟨hKJ hZ, Or.inr ⟨Z₂, hZ₂.1, rfl⟩, fun h => by
    have h3 := (S2 _ (hKt Z hZ)).1
    have h : Fe e q Z₂ = Fe e q Z := h
    rw [hF2, hFT Z (hKJ hZ)] at h
    exact h3 (sub_eq_zero.2 h.symm)⟩
  obtain ⟨c', hc'⟩ := arg_const hKp (x := fun Z => σ ((Z₂ : ℂ), Z)) (y := fun Z => S₂ (T' Z)) (z := fun Z => e.η (T' Z) - e.η t₂)
    (hσ.cont.comp (f := fun Z : ℝ => ((Z₂ : ℂ), Z)) (by fun_prop) hKD) (S1.comp (hTc.mono hKJ) hKt)
    (fun Z hZ => by have := hσ.arg _ (hKD Z hZ); rwa [hF2, hFT Z (hKJ hZ)] at this) fun Z hZ => S2 _ (hKt Z hZ)
  have hcc : c' = c := by
    obtain ⟨ρ, hρ, hn⟩ := hc2
    obtain ⟨ε, hε, hS3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 S3
    have hε : t₂ < ε := hε
    have h3 := (hTc Z₂ hZ₂.1).eventually (gt_mem_nhds (show T' Z₂ < ε by rw [hTn _ hZ₂.2, hTZ]; exact hε))
    obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
    obtain ⟨Z, m, hZt, hr, hlt⟩ := toward hT h1 hZ₂.1 hZ₂.2 (lt_min hρ hδ)
    have l1 := min_le_left ρ δ
    have l2 := min_le_right ρ δ
    have hZ2 : Z ≠ Z₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hZK : Z ∈ K := ⟨by
      have h5 := (time_lt hT hb2 (jb_bank h1 m hZt)).1 hlt
      have h6 := bank_dir (jb_bank h1 m hZt)
      cases d
      · rw [uIcc_of_le (show Z₂ ≤ tp from le_of_lt hd2)]; exact ⟨le_of_lt h5, le_of_lt h6⟩
      · rw [uIcc_of_ge (show tp ≤ Z₂ from le_of_lt hd2)]; exact ⟨le_of_lt h6, le_of_lt h5⟩, hZ2⟩
    have h5 : T' Z < ε := h4 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2], m⟩
    have h6 : σ ((Z₂ : ℂ), Z) = S₂ (T' Z) + c' * (2 * π) := hc' Z hZK
    have h7 : S₂ (T' Z) = Eo e t₂ (T' Z) := hS3 ⟨(hKt Z hZK).1, h5⟩
    have h8 := hn Z₂ hZ₂.1 Z m ⟨by linarith, by linarith⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩ hlt
    rw [h6, h7, hTn Z hZt, hTZ] at h8
    exact key_int (by linarith)
  have htK : tp ∈ K := ⟨right_mem_uIcc, hZ₂.2.symm⟩
  have e2 : σ ((Z₂ : ℂ), tp) = S₂ q + c * (2 * π) := by have := hc' tp htK; rw [hcc] at this; rw [← hTt]; exact this
  -- from `Z₁` to `Z₂`
  have hG : ∀ Z ∈ uIcc Z₁ Z₂, Z ∈ Jo e q Z₁ ∧ T Z ∈ Icc (T Z₁) t₂ := fun Z hZ => by
    have hm : Z ∈ Jb e q Z₁ := uIcc_subset_uIcc one_mem hZ₂.1 hZ
    have hd1 := bank_dir h1
    have h5 : ¬ T Z₂ < T Z₁ := by rw [hTZ]; exact not_lt.2 h12
    rw [time_lt hT hb2 h1] at h5
    have h3 : Z ≠ tp := by
      cases d
      · have h5 : Z₁ ≤ Z₂ := not_lt.1 h5
        rw [uIcc_of_le h5] at hZ; exact (hZ.2.trans_lt hd2).ne
      · have h5 : Z₂ ≤ Z₁ := not_lt.1 h5
        rw [uIcc_of_ge h5] at hZ; exact (lt_of_lt_of_le hd2 hZ.1).ne'
    have hbZ := jb_bank h1 hm h3
    refine ⟨⟨hm, h3⟩, not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
    · rw [time_lt hT hbZ h1] at h
      cases d
      · rw [uIcc_of_le (not_lt.1 h5)] at hZ; exact absurd h (not_lt.2 hZ.1)
      · rw [uIcc_of_ge (not_lt.1 h5)] at hZ; exact absurd h (not_lt.2 hZ.2)
    · rw [← hTZ, time_lt hT hb2 hbZ] at h
      cases d
      · rw [uIcc_of_le (not_lt.1 h5)] at hZ; exact absurd h (not_lt.2 hZ.2)
      · rw [uIcc_of_ge (not_lt.1 h5)] at hZ; exact absurd h (not_lt.2 hZ.1)
  have hGD : ∀ Z ∈ uIcc Z₁ Z₂, ((Z : ℂ), tp) ∈ Do e q Z₁ := fun Z hZ => ⟨tip_mem, Or.inr ⟨Z, (hG Z hZ).1.1, rfl⟩, fun h => by
    have h : Fe e q Z = Fe e q tp := h
    rw [hFT Z (hG Z hZ).1.1, hFT tp tip_mem, hTt, hTn Z (hG Z hZ).1.2] at h
    exact hs _ (hle Z (hG Z hZ).1) h⟩
  obtain ⟨i, hi⟩ := far_arg (S := uIcc Z₁ Z₂) isPreconnected_uIcc (P := e.η q + z) (p := fun Z : ℝ => Fe e q Z + z)
    (((fe_real_cont he hT h1).mono fun Z hZ => (hG Z hZ).1.1).add continuousOn_const)
    (fun Z hZ => by rw [hFT Z (hG Z hZ).1.1, hTn Z (hG Z hZ).1.2]; exact hfar _ (hG Z hZ).2) (a := fun Z : ℝ => σ ((Z : ℂ), tp))
    (hσ.cont.comp (f := fun Z : ℝ => ((Z : ℂ), tp)) (by fun_prop) hGD) fun Z hZ => by
      have := hσ.arg _ (hGD Z hZ)
      rw [hFT tp tip_mem, hTt] at this
      rwa [add_sub_add_right_eq_sub]
  have a2 : σ ((Z₂ : ℂ), tp) = (e.η q + z).arg + (1 - (Fe e q Z₂ + z) / (e.η q + z)).arg + i * (2 * π) := hi Z₂ right_mem_uIcc
  rw [hF2, e2, S4] at a2
  have hic : i = c := key_int (by linarith)
  intro Z hZ hZt
  have hZu : Z ∈ uIcc Z₁ Z₂ := by
    have hbZ := jb_bank h1 hZ.1 hZ.2
    have h5 : ¬ T Z₂ < T Z := by rw [hTZ]; exact not_lt.2 hZt
    rw [time_lt hT hb2 hbZ] at h5
    have h6 := hZ.1
    have hd1 := bank_dir h1
    unfold Jb at h6
    cases d
    · rw [uIcc_of_le (le_of_lt hd1)] at h6
      have h5 : Z ≤ Z₂ := not_lt.1 h5
      rw [uIcc_of_le (h6.1.trans h5)]; exact ⟨h6.1, h5⟩
    · rw [uIcc_of_ge (le_of_lt hd1)] at h6
      have h5 : Z₂ ≤ Z := not_lt.1 h5
      rw [uIcc_of_ge (h5.trans h6.2)]; exact ⟨h5, h6.2⟩
  have a1 : σ ((Z : ℂ), tp) = (e.η q + z).arg + (1 - (Fe e q Z + z) / (e.η q + z)).arg + i * (2 * π) := hi Z hZu
  rw [hFT _ hZ.1, hTn _ hZ.2, hic] at a1
  exact a1

end IGBlueprint.Lib.N78_Mzo
