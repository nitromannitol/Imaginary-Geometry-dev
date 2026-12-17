import IGBlueprint.Lib.N10_5Close

/-!
# Node 10.5, case (d): no threshold after the right group is swallowed

For a right total `r > -2` and a protected left side, a stage whose right marks are all swallowed
(the point `b` beyond them is no longer exposed) never meets the threshold afterwards:

* `right_eq_of_eq`: right force points that meet stay together (their gap is nonincreasing);
* `le_at_of_lt`: a non-strict inequality between continuous functions persists to the end of an
  interval;
* `life_top_of_merged`: once all right points sit at the driver, the lifetime is infinite. At a
  finite lifetime the limiting state would satisfy the threshold condition; on the right the
  merged points give the sum `r` or `0`, on the left the points at the driver are the marks at or
  right of the outermost one of them, of cumulative weight `> -2`;
* `ae_life_top_of_swallowed`: the same along every run, when `b` stops being exposed;
* `driveTail_of_width_surv`: for `r > -2`, `DriveTail` follows from `WidthTail` alone (the
  exposure of `b` that case (c) needed is replaced by the fact above);
* `n10_5_of_width`: node 10.5 from `WidthTail` in the case `-2 < r.sum`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

variable {nL nR : ℕ} {Ω : Type*} {S : Proc Ω nL nR}

/-- **The gaps between right points do not grow.** -/
theorem right_gap_le {ω : Ω} (h : S.Path ω) {i j : Fin nR} (hij : i ≤ j) {σ t : ℝ≥0}
    (hσt : σ ≤ t) (ht : (t : ℝ≥0∞) < S.ζ ω) :
    S.VR j t ω - S.VR i t ω ≤ S.VR j σ ω - S.VR i σ ω := by
  obtain ⟨-, -, -, -, -, -, -, -, hwR, hmono, -, hintR, -, -, hvReq, -, hcolR, -⟩ := h
  have hσ : (σ : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσt) ht
  have hgi : ∀ (s : ℝ≥0), (s : ℝ≥0∞) < S.ζ ω → ∀ k : Fin nR, IntervalIntegrable
      (fun u : ℝ => 2 / (S.VR k u.toNNReal ω - S.W u.toNNReal ω)) volume 0 s := by
    intro s hs k
    have h1 := (hintR s hs k).const_mul (-2)
    have hfun : (fun u : ℝ => 2 / (S.VR k u.toNNReal ω - S.W u.toNNReal ω)) =
        fun u => -2 * (S.W u.toNNReal ω - S.VR k u.toNNReal ω)⁻¹ := by
      funext u
      rw [div_eq_mul_inv, ← neg_sub, inv_neg]
      ring
    rw [hfun]
    exact h1
  have hlt : ∀ u : ℝ, u ∈ Icc (0 : ℝ) t → (u.toNNReal : ℝ≥0∞) < S.ζ ω := fun u hu =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) ht
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < S.ζ ω ∧ S.W s.toNNReal ω = S.VR i s.toNNReal ω} :=
    measure_eq_zero_iff_ae_notMem.1 (hcolR i)
  have hσt' : (σ : ℝ) ≤ t := hσt
  have hsub : uIcc (σ : ℝ) t ⊆ uIcc 0 (t : ℝ) := by
    rw [uIcc_of_le hσt', uIcc_of_le (NNReal.coe_nonneg t)]
    exact Icc_subset_Icc_left (NNReal.coe_nonneg σ)
  have hint : ∫ u in (σ : ℝ)..t, 2 / (S.VR j u.toNNReal ω - S.W u.toNNReal ω) ≤
      ∫ u in (σ : ℝ)..t, 2 / (S.VR i u.toNNReal ω - S.W u.toNNReal ω) := by
    refine intervalIntegral.integral_mono_ae_restrict hσt' ((hgi t ht j).mono_set hsub)
      ((hgi t ht i).mono_set hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with u hu hn
    have hu0 : u ∈ Icc (0 : ℝ) t := ⟨(NNReal.coe_nonneg σ).trans hu.1, hu.2⟩
    have hζ := hlt u hu0
    have hne : S.W u.toNNReal ω ≠ S.VR i u.toNNReal ω := fun h => hn ⟨hu0.1, hζ, h⟩
    have hiW : S.W u.toNNReal ω < S.VR i u.toNNReal ω := lt_of_le_of_ne (hwR _ hζ i) hne
    have hij' : S.VR i u.toNNReal ω ≤ S.VR j u.toNNReal ω := hmono _ hζ hij
    exact div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hiW) (by linarith)
  have hsplit : ∀ k : Fin nR, ∫ u in (0 : ℝ)..t, 2 / (S.VR k u.toNNReal ω - S.W u.toNNReal ω) =
      (∫ u in (0 : ℝ)..σ, 2 / (S.VR k u.toNNReal ω - S.W u.toNNReal ω)) +
        ∫ u in (σ : ℝ)..t, 2 / (S.VR k u.toNNReal ω - S.W u.toNNReal ω) := fun k =>
    (intervalIntegral.integral_add_adjacent_intervals (hgi σ hσ k)
      ((hgi t ht k).mono_set hsub)).symm
  have e1 := hvReq t ht i
  have e2 := hvReq t ht j
  have e3 := hvReq σ hσ i
  have e4 := hvReq σ hσ j
  rw [hsplit] at e1 e2
  linarith

/-- **Merged right points stay merged.** -/
theorem right_eq_of_eq {ω : Ω} (h : S.Path ω) {i j : Fin nR} (hij : i ≤ j) {σ t : ℝ≥0}
    (hσt : σ ≤ t) (ht : (t : ℝ≥0∞) < S.ζ ω) (he : S.VR i σ ω = S.VR j σ ω) :
    S.VR i t ω = S.VR j t ω := by
  have h1 := right_gap_le h hij hσt ht
  have h2 : S.VR i t ω ≤ S.VR j t ω := h.2.2.2.2.2.2.2.2.2.1 t ht hij
  linarith

/-- A non-strict inequality between continuous functions on `[a, T)` holds at `T`. -/
theorem le_at_of_lt {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {a T : ℝ≥0}
    (haT : a < T) (h : ∀ t, a ≤ t → t < T → f t ≤ g t) : f T ≤ g T := by
  have hcl : closure (Ico a T) ⊆ {t | f t ≤ g t} :=
    (isClosed_le hf hg).closure_subset_iff.2 fun t ht => h t ht.1 ht.2
  rw [closure_Ico haT.ne] at hcl
  exact hcl ⟨haT.le, le_rfl⟩

theorem eq_at_of_lt {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {a T : ℝ≥0}
    (haT : a < T) (h : ∀ t, a ≤ t → t < T → f t = g t) : f T = g T :=
  le_antisymm (le_at_of_lt hf hg haT fun t h1 h2 => (h t h1 h2).le)
    (le_at_of_lt hg hf haT fun t h1 h2 => (h t h1 h2).ge)

/-- **No left threshold at the end of the lifetime** for left sums `> -2` at or right of every
left mark. -/
theorem not_left_threshold_at {ω : Ω} (h : S.Path ω) (hW : Continuous fun t => S.W t ω)
    (hVL : ∀ j, Continuous fun t => S.VL j t ω)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR)
    (hcum : ∀ j, -2 < ∑ i ∈ Finset.univ.filter (fun i => S.xL j ≤ S.xL i), S.ρL i)
    {T : ℝ≥0} (hT0 : 0 < T) (hltT : ∀ t : ℝ≥0, t < T → (t : ℝ≥0∞) < S.ζ ω) :
    ¬ ∑ i ∈ Finset.univ.filter (fun i => S.VL i T ω = S.W T ω), S.ρL i ≤ -2 := by
  intro hL
  have hpath := h
  obtain ⟨-, -, -, -, -, -, hanti, hLw, -⟩ := hpath
  set A := Finset.univ.filter (fun i => S.VL i T ω = S.W T ω) with hA
  rcases A.eq_empty_or_nonempty with h0 | hne'
  · rw [h0, Finset.sum_empty] at hL
    norm_num at hL
  · set m := A.max' hne' with hm
    have hmA : S.VL m T ω = S.W T ω := (Finset.mem_filter.1 (A.max'_mem hne')).2
    have hEq : A = Finset.univ.filter (fun i => S.xL m ≤ S.xL i) := by
      ext i
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have him : i ≤ m := A.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        exact hord.1 him
      · intro hx
        rcases le_or_gt i m with him | hmi
        · -- `VL m ≤ VL i ≤ W` at `T`
          refine le_antisymm ?_ ?_
          · exact le_at_of_lt (hVL i) hW hT0 fun t _ ht => hLw t (hltT t ht) i
          · rw [← hmA]
            exact le_at_of_lt (hVL m) (hVL i) hT0 fun t _ ht => hanti t (hltT t ht) him
        · have hxe : S.xL m = S.xL i := le_antisymm hx (hord.1 hmi.le)
          have := eq_at_of_lt (hVL m) (hVL i) hT0 fun t _ ht =>
            left_eq_of_same_start h hmi.le hxe (hltT t ht)
          rw [← this, hmA]
    rw [hEq] at hL
    linarith [hcum m]

/-- **No threshold after the right points merge with the driver.** On a path with continuous
coordinates, an ordered word whose left sums at or right of every left mark exceed `-2` and whose
right total exceeds `-2` has infinite lifetime once all right points sit at the driver. -/
theorem life_top_of_merged {ω : Ω} (h : S.Path ω) (hW : Continuous fun t => S.W t ω)
    (hVL : ∀ j, Continuous fun t => S.VL j t ω) (hVR : ∀ i, Continuous fun t => S.VR i t ω)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR)
    (hcum : ∀ j, -2 < ∑ i ∈ Finset.univ.filter (fun i => S.xL j ≤ S.xL i), S.ρL i)
    (hr : -2 < ∑ i, S.ρR i) {σ : ℝ≥0} (hσ : (σ : ℝ≥0∞) < S.ζ ω)
    (hall : ∀ i, S.VR i σ ω = S.W σ ω) : S.ζ ω = ⊤ := by
  by_contra hne
  set T := (S.ζ ω).toNNReal with hTdef
  have hT : ((T : ℝ≥0) : ℝ≥0∞) = S.ζ ω := ENNReal.coe_toNNReal hne
  have hσT : σ < T := by
    rw [← hT] at hσ
    exact_mod_cast hσ
  have hT0 : 0 < T := (zero_le (a := σ)).trans_lt hσT
  have hltT : ∀ t : ℝ≥0, t < T → (t : ℝ≥0∞) < S.ζ ω := fun t ht => by
    rw [← hT]; exact_mod_cast ht
  have hpath := h
  obtain ⟨-, -, -, -, -, -, hanti, hLw, -, -, -, -, -, -, -, -, -, -, -, hthr⟩ := hpath
  have hlim : Tendsto (fun t => (S.W t ω, fun j => S.VL j t ω, fun i => S.VR i t ω)) (𝓝[<] T)
      (𝓝 (S.W T ω, fun j => S.VL j T ω, fun i => S.VR i T ω)) :=
    ((hW.prodMk ((continuous_pi hVL).prodMk (continuous_pi hVR))).tendsto T).mono_left
      nhdsWithin_le_nhds
  rcases hthr T hT0 hT _ _ _ hlim with hL | hR
  · exact not_left_threshold_at h hW hVL hord hcum hT0 hltT hL
  · -- the right side: the right points stay merged up to `T`
    have hsame : ∀ i j : Fin nR, S.VR i T ω = S.VR j T ω := by
      intro i j
      have hσe : ∀ i j : Fin nR, i ≤ j → ∀ t, σ ≤ t → t < T → S.VR i t ω = S.VR j t ω :=
        fun i j hij t hst ht => right_eq_of_eq h hij hst (hltT t ht) (by rw [hall i, hall j])
      rcases le_total i j with hij | hji
      · exact eq_at_of_lt (hVR i) (hVR j) hσT fun t h1 h2 => hσe i j hij t h1 h2
      · exact (eq_at_of_lt (hVR j) (hVR i) hσT fun t h1 h2 => hσe j i hji t h1 h2).symm
    by_cases hex : ∃ i, S.VR i T ω = S.W T ω
    · obtain ⟨i0, hi0⟩ := hex
      rw [Finset.filter_true_of_mem fun i _ => (hsame i i0).trans hi0] at hR
      linarith
    · push Not at hex
      rw [Finset.filter_false_of_mem fun i _ => hex i, Finset.sum_empty] at hR
      norm_num at hR

/-- **After `b` is swallowed the lifetime is infinite**, along every run of a ready word with
protected left side and right total `> -2`, `b` at or beyond the right marks. -/
theorem ae_life_top_of_swallowed {k : ℝ} {l r : List ℝ} {w : Word} (hk : 0 < k)
    (hwl : w.hasWeights l r) (hrd : w.ready) (hp : w.protects k .left) (hr : -2 < r.sum)
    {b : ℝ} (hb : 0 < b) (hsite : ∀ x ∈ w.sites .right, x ≤ b) {e : Experiment}
    {X : e.space → Stage} (hX : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ T : ℝ, 0 ≤ T → ((T.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life →
      (¬ ∃ u : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) b T u) →
      (X ω).life = ⊤ := by
  have hcon := N2_7Life.ae_contact hX
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hX
  have hsum := sum_ρR hwl
  filter_upwards [hcon, hE.2.2.2.2, hae] with ω hcω hpath hfg
  intro T hT hTl hnone
  set a := (X ω).toDrive with ha
  have hWc : Continuous a.W := hfg.1.1
  have hVc : ∀ s i, Continuous (a.V s i) := hfg.1.2.1
  set S := runProc k w X B with hS
  have hP : S.Path ω := hpath
  have hpc := hP
  obtain ⟨hW0', -, hR0, -, -, -, -, -, hwle, hmono, -⟩ := hpc
  have hW0 : a.W 0 = 0 := hW0'
  have hb' : a.W 0 < b := by rw [hW0]; exact hb
  set T' : ℝ≥0 := T.toNNReal with hT'
  have hTT : ((T' : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT
  -- `b` is not exposed at `T'`
  have hnot : ¬ a.exposed b T' := by
    intro hexp
    obtain ⟨X₀, hX₀⟩ := (N2_6.exposed_iff_alive a hWc hb' T').1 hexp
    refine hnone ⟨X₀, ?_, fun s hs => ?_⟩
    · rw [← hTT]; exact hX₀.1
    · have hs' : s ∈ Icc (0 : ℝ) T' := by rw [hTT]; exact hs
      exact ⟨(hX₀.2 s hs').1.ne', (hX₀.2 s hs').2⟩
  -- a time before the lifetime at which every right point sits at the driver
  have hmerge : ∃ σ : ℝ≥0, (σ : ℝ≥0∞) < (X ω).life ∧ ∀ i, S.VR i σ ω = S.W σ ω := by
    have hl0 : (((0 : ℝ≥0)) : ℝ≥0∞) < (X ω).life :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (zero_le (a := T'))) hTl
    by_cases hlen : w.right.length = 0
    · exact ⟨0, hl0, fun i => absurd i.2 (by omega)⟩
    set m : Fin w.right.length := ⟨w.right.length - 1, by omega⟩ with hm
    have him : ∀ i : Fin w.right.length, i ≤ m := fun i => by
      rw [Fin.le_def, hm]; simp only; omega
    have hxm : ∀ i, w.xR i ≤ w.xR m := fun i => hrd.1.2.2.1 (him i)
    rcases (hrd.1.2.2.2 m).eq_or_lt with h0 | hm0
    · -- every right mark is at `0`
      refine ⟨0, hl0, fun i => ?_⟩
      have hx0 : w.xR i = 0 := le_antisymm (h0 ▸ hxm i) (hrd.1.2.2.2 i)
      show (X ω).right w i 0 = (X ω).W 0
      rw [hW0]
      exact (hR0 i).trans hx0
    · have hxb : w.xR m ≤ b := hsite _ ⟨(w.right.get m).2, List.get_mem _ _⟩
      have hx' : a.W 0 < w.xR m := by rw [hW0]; exact hm0
      have hnotm : ¬ a.exposed (w.xR m) T' := fun h =>
        hnot (N2_7Run.exposed_of_le a hWc hW0 hm0 hxb h)
      obtain ⟨σ, hsw⟩ := N2_6.exists_swallows_of_not_exposed a hWc hx' hnotm hTl.le
      have hσT : σ ≤ T' := by
        by_contra hlt
        exact hnotm (hsw.2.2.2 T' (lt_of_not_ge hlt))
      have hσl : (σ : ℝ≥0∞) < (X ω).life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) hTl
      have hc := (hcω m hm0 σ hsw).1
      exact ⟨σ, hσl, fun i => le_antisymm ((hmono σ hσl (him i)).trans hc.le) (hwle σ hσl i)⟩
  obtain ⟨σ, hσl, hall⟩ := hmerge
  refine life_top_of_merged hP hWc (fun j => hVc .left j.val) (fun i => hVc .right i.val) hrd.1
    (fun j => ?_) (by rw [show (∑ i, S.ρR i) = ∑ i, w.ρR i from rfl, hsum]; exact hr) hσl hall
  have h1 := protects_sum hrd.1 hp (hrd.1.2.1 j)
  have h2 : -2 < k / 2 - 2 := by linarith
  exact lt_of_lt_of_le h2 h1

/-! ### Case (d) reduced to the width tail -/

/-- **`DriveTail` from the width tail when the right total exceeds `-2`.** The exposure of `b`
used in case (c) is replaced by `ae_life_top_of_swallowed`: if `b` is no longer exposed, the
lifetime is infinite and the drive event fails. -/
theorem driveTail_of_width_surv {k : ℝ} {l r : List ℝ} (hk : 0 < k) (hr : -2 < r.sum)
    (hw : WidthTail k l r) : DriveTail k l r := by
  obtain ⟨C, c, hC, hc, hT⟩ := hw
  refine ⟨C, c, hC, hc, fun w hwl hrd hp b R hb hsite hR e X hX => ?_⟩
  refine le_trans (measure_mono_ae ?_) (hT w hwl hrd hp b R hb hsite hR e X hX)
  filter_upwards [ae_life_top_of_swallowed hk hwl hrd hp hr hb hsite hX,
    expoLeft hk w hwl hrd hp b hb hsite e X hX, N9_2Flow.ae_driver hX] with ω hωr hωl hdr
  intro hev
  change DriveEv (R * b) (X ω).toDrive at hev
  obtain ⟨-, hWc, hW0⟩ := hdr
  set W : ℝ → ℝ := fun s => (X ω).W s.toNNReal with hWdef
  have hWc' : Continuous W := hWc.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simp [hWdef, hW0]
  obtain ⟨t, ht0, htl, hgt⟩ := width_of_driveEv (a := (X ω).toDrive) hev
  have hup : ∃ up : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) b t up := by
    by_contra hno
    have := hωr t ht0 htl hno
    have h1 : (X ω).life < ⊤ := hev.1
    rw [this] at h1
    exact lt_irrefl _ h1
  obtain ⟨up, hup⟩ := hup
  obtain ⟨um, hum⟩ := hωl t ht0 htl
  refine ⟨hev.1, t, ht0, htl, up, um, hup, hum, ?_⟩
  have h := hgt (fun s => up s + W s) (fun s => um s + W s)
    (flow_of_fwdSol hWc'.continuousOn hW0' ht0 hb (by linarith) hup hum)
    (by simp only [N9_2Unhit.FwdSol.zero hW0' ht0 hup, hW0']; linarith)
    (by simp only [N9_2Unhit.FwdSol.zero hW0' ht0 hum, hW0']; linarith)
  have e : up t + W t - (um t + W t) = up t - um t := by ring
  linarith

/-- **Node 10.5 from the width tail.** For `ordinary k`, the conclusion of node 10.5 follows from
`WidthTail k l r` in the case `-2 < r.sum` (the same statement `widthTail` proves for
`r.sum ≤ -2`). -/
theorem n10_5_of_width {k : ℝ} (hk : ordinary k) {l r : List ℝ}
    (hsurv : -2 < r.sum → WidthTail k l r) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    ∀ b R : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) → 2 ≤ R →
      (stageLaw k w).real {a | a.life < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧
        R*b < ‖a.η t‖} ≤ C*R^(-c) :=
  n10_5_of_surv hk fun hr => driveTail_of_width_surv hk.1 hr (hsurv hr)

end IGBlueprint.Lib.N10_5
