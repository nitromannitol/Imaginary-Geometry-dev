import IGBlueprint.Lib.PrintedR4AWindow
import QuantumZipper.Proofs.RS.GenerationCor
import QuantumZipper.Proofs.Loewner.ForwardHolo

/-!
# Every point which is not cut off has a window

A polyline with rational vertices leads from the point to large heights without meeting the hull.
Then at every high enough level the flow is still clear on the points near the polyline.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open QuantumZipper InteractingSLE IGBlueprint.PrintedIV

/-! ### Rational polylines in an open connected set -/

/-- The point with rational coordinates. -/
def ratPt (a : ℚ × ℚ) : ℂ := ((a.1 : ℝ) : ℂ) + ((a.2 : ℝ) : ℂ) * I

theorem denseRange_ratPt : DenseRange ratPt := by
  have h : DenseRange (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 := (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h
    Complex.equivRealProdCLM.symm.continuous
  refine h2.mono fun y hy => ?_
  obtain ⟨a, rfl⟩ := hy
  refine ⟨a, ?_⟩
  apply Complex.ext <;> simp [ratPt]

theorem exists_ratPt_dist_lt (y : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ a, dist (ratPt a) y < ε := by
  obtain ⟨a, ha⟩ := denseRange_ratPt.exists_dist_lt y hε
  exact ⟨a, by rwa [dist_comm]⟩

/-- The segments of the polyline lie in `U`. -/
def Chain (U : Set ℂ) (z : ℂ) (l : List (ℚ × ℚ)) : Prop :=
  ∀ k < l.length, segment ℝ (polyV z l k) (polyV z l (k + 1)) ⊆ U

theorem polyV_append_of_le {z : ℂ} {l : List (ℚ × ℚ)} {a : ℚ × ℚ} {k : ℕ} (hk : k ≤ l.length) :
    polyV z (l ++ [a]) k = polyV z l k := by
  cases k with
  | zero => rfl
  | succ j =>
    have hj : j < l.length := hk
    simp only [polyV, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem polyV_append_last {z : ℂ} {l : List (ℚ × ℚ)} {a : ℚ × ℚ} :
    polyV z (l ++ [a]) (l.length + 1) = ratPt a := by
  simp [polyV, ratPt]

theorem Chain.append {U : Set ℂ} {z : ℂ} {l : List (ℚ × ℚ)} {a : ℚ × ℚ} (h : Chain U z l)
    (hs : segment ℝ (polyV z l l.length) (ratPt a) ⊆ U) : Chain U z (l ++ [a]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with h1 | h1
  · rw [polyV_append_of_le h1.le, polyV_append_of_le (Nat.succ_le_of_lt h1)]
    exact h k h1
  · subst h1
    rw [polyV_append_of_le le_rfl, polyV_append_last]
    exact hs

/-- The endpoint of the polyline can be moved to a rational point next to `y`. -/
theorem Chain.extend {U : Set ℂ} {z : ℂ} {l : List (ℚ × ℚ)} (hU : IsOpen U) (h : Chain U z l)
    {y : ℂ} (hs : segment ℝ (polyV z l l.length) y ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ a, dist (ratPt a) y < η ∧ Chain U z (l ++ [a]) := by
  set p := polyV z l l.length with hp
  have hc : IsCompact (segment ℝ p y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hU hs
  obtain ⟨a, ha⟩ := exists_ratPt_dist_lt y (lt_min hη hδ)
  refine ⟨a, ha.trans_le (min_le_left _ _), h.append ?_⟩
  rw [← hp]
  refine Subset.trans ?_ hsub
  intro v hv
  rw [segment_eq_image_lineMap] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  refine mem_cthickening_of_dist_le _ (AffineMap.lineMap p y t) δ _ ?_ ?_
  · rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht
  · rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_add_left,
      dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (ha.le.trans (min_le_right _ _))

/-- In an open connected set every point is reached by a rational polyline. -/
theorem exists_chain {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {z y : ℂ} (hz : z ∈ U)
    (hy : y ∈ U) : ∃ l, Chain U z l ∧ segment ℝ (polyV z l l.length) y ⊆ U := by
  set R : Set ℂ := {y | y ∈ U ∧ ∃ l, Chain U z l ∧ segment ℝ (polyV z l l.length) y ⊆ U}
    with hR
  have hopen : IsOpen R := by
    refine Metric.isOpen_iff.2 fun y ⟨hyU, l, hl, hs⟩ => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hyU
    refine ⟨ε, hε, fun y' hy' => ?_⟩
    obtain ⟨a, ha, hch⟩ := hl.extend hU hs hε
    refine ⟨hball hy', l ++ [a], hch, ?_⟩
    rw [List.length_append, List.length_singleton, polyV_append_last]
    exact Subset.trans ((convex_ball y ε).segment_subset ha hy') hball
  have hne : (U ∩ R).Nonempty := by
    refine ⟨z, hz, hz, [], fun k hk => absurd hk (by simp), ?_⟩
    simpa [polyV] using hz
  have hclos : closure R ∩ U ⊆ R := by
    rintro y ⟨hyR, hyU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hyU
    obtain ⟨y', ⟨_, l, hl, hs⟩, hd⟩ := Metric.mem_closure_iff.1 hyR (ε / 2) (half_pos hε)
    obtain ⟨a, ha, hch⟩ := hl.extend hU hs (half_pos hε)
    have hay : dist (ratPt a) y < ε := by
      have h1 := dist_triangle (ratPt a) y' y
      rw [dist_comm y' y] at h1
      linarith
    refine ⟨hyU, l ++ [a], hch, ?_⟩
    rw [List.length_append, List.length_singleton, polyV_append_last]
    exact Subset.trans ((convex_ball y ε).segment_subset hay (mem_ball_self hε)) hball
  have h := hUc.subset_of_closure_inter_subset hopen hne hclos
  exact (h hy).2

/-! ### The window of a point -/

variable {w : ℝ → ℝ} {r : ℝ} {z : ℂ}

/-- Far above the hull the flow keeps half of the height. -/
theorem far_clear (hw : Continuous w) (hw0 : w 0 = 0) (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (hrn : r ≤ n) (hb : ∀ s ∈ Icc (0 : ℝ) r, |w s| ≤ n) {y : ℂ} (hy : 100 * (n : ℝ) + 100 ≤ y.im) :
    (∃ u, IsForwardSol w y r u) ∧ y.im / 2 ≤ (fwdMap w r y).im := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y.im := by linarith
  have hyn : y.im ≤ ‖y‖ := (le_abs_self _).trans (abs_im_le_norm y)
  have hnorm : 100 * (n : ℝ) + 100 ≤ ‖y‖ := hy.trans hyn
  have hz : y ∈ QuantumZipper.H \ fwdHull w r := by
    refine ⟨hy0, fun h => ?_⟩
    have := hull_subset_ball hw hw0 hr hrn hn hb h
    linarith
  obtain ⟨u, hu⟩ := exists_isForwardSol_of_not_mem_fwdHull hr hz.1 hz.2
  refine ⟨⟨u, hu⟩, ?_⟩
  have hrr : r ∈ Icc (0 : ℝ) r := ⟨hr, le_rfl⟩
  have hsq : Real.sqrt r ≤ n := by
    refine (Real.sqrt_le_sqrt (hrn.trans (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith))).trans ?_
    rw [Real.sqrt_sq (by positivity)]
  have hD : 2 * (24 * (n : ℝ) + 8 * Real.sqrt r) ≤ ‖y‖ := by linarith
  have hy' : 0 < ‖y‖ := by linarith
  have hbd : ∀ s ∈ uIoc (0 : ℝ) r, ‖(2 : ℂ) / u s‖ ≤ 4 / ‖y‖ := by
    intro s hs
    rw [uIoc_of_le hr] at hs
    have hs' : s ∈ Icc (0 : ℝ) r := ⟨hs.1.le, hs.2⟩
    have h := InteractingSLE.norm_fwdMap_ge_half hw hw0 hr hb hz hD hs'
    rw [fwdMap_eq hw hy0 hu hs'] at h
    rw [norm_div, Complex.norm_two, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) hy']
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_of_nonneg hr] at hint
  have hur := (hu.2 r hrr).2
  rw [fwdMap_eq hw hy0 hu hrr, hur, add_im, sub_im, ofReal_im, sub_zero]
  have h1 := (abs_le.1 ((abs_im_le_norm _).trans hint)).1
  have h2 : 4 / ‖y‖ * r ≤ y.im / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hy']
    have h3 : (100 * (n : ℝ) + 100) * (100 * (n : ℝ) + 100) ≤ y.im * ‖y‖ :=
      mul_le_mul hy hnorm (by positivity) hy0.le
    nlinarith
  linarith

/-- A point which is not cut off has a window at every high enough level. -/
theorem exists_window (hw : Continuous w) (hw0 : w 0 = 0) (hr : 0 ≤ r)
    (hz : z ∈ QuantumZipper.H \ fwdHull w r) :
    ∃ l : List (ℚ × ℚ), ∀ᶠ m : ℕ in atTop, WinOK z l m ∧ Clear w (winS z l m) (winc m) r := by
  set U := QuantumZipper.H \ fwdHull w r with hUdef
  have hU : IsOpen U := FwdHolo.isOpen_compl_fwdHull hw hr
  have hUc : IsPreconnected U := QuantumZipper.RS.isPreconnected_compl_fwdHull hw hw0 hr
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) r) hw.continuousOn
  set n : ℕ := ⌈max M r⌉₊ + 1 with hndef
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hnM : max M r ≤ n := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_succ _
  have hrn : r ≤ n := (le_max_right _ _).trans hnM
  have hb : ∀ s ∈ Icc (0 : ℝ) r, |w s| ≤ n := fun s hs =>
    (hM s hs).trans ((le_max_left _ _).trans hnM)
  set Y : ℝ := 100 * (n : ℝ) + 100 with hY
  have hY0 : 0 < Y := by positivity
  -- the polyline
  set top : ℂ := ((Y + 2 : ℝ) : ℂ) * I with htop
  have htim : top.im = Y + 2 := by simp [htop]
  have htopU : top ∈ U := by
    have h : Y ≤ top.im := by rw [htim]; linarith
    have h0 : 0 < top.im := by linarith
    obtain ⟨hsol, _⟩ := far_clear hw hw0 hr hn1 hrn hb h
    refine ⟨h0, fun hmem => ?_⟩
    have := hull_subset_ball hw hw0 hr hrn hn1 hb hmem
    have h2 : top.im ≤ ‖top‖ := (le_abs_self _).trans (abs_im_le_norm _)
    linarith
  obtain ⟨l₀, hl₀, hs₀⟩ := exists_chain hU hUc hz htopU
  obtain ⟨a, ha, hch⟩ := hl₀.extend hU hs₀ one_pos
  set l := l₀ ++ [a] with hl
  have hlen : l.length = l₀.length + 1 := by simp [hl]
  have hlast : polyV z l l.length = ratPt a := by rw [hlen, hl, polyV_append_last]
  have hq : Y + 1 ≤ (ratPt a).im := by
    have h1 : top.im - (ratPt a).im ≤ dist (ratPt a) top := by
      rw [dist_comm, dist_eq_norm]
      exact (le_abs_self _).trans (by simpa using abs_im_le_norm (top - ratPt a))
    rw [htim] at h1
    linarith
  refine ⟨l, ?_⟩
  -- the vertices lie in `U`
  have hvert : ∀ k ≤ l.length, polyV z l k ∈ U := by
    intro k hk
    cases k with
    | zero => exact hz
    | succ j => exact hch j hk (right_mem_segment ℝ _ _)
  -- the compact part
  set C : Set ℂ := insert (polyV z l l.length)
    (⋃ k ∈ Finset.range l.length, segment ℝ (polyV z l k) (polyV z l (k + 1))) with hC
  have hCc : IsCompact C := by
    refine IsCompact.insert ((Finset.range l.length).isCompact_biUnion fun k _ => ?_) _
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hCU : C ⊆ U := by
    refine insert_subset (hvert _ le_rfl) (iUnion₂_subset fun k hk => ?_)
    exact hch k (Finset.mem_range.1 hk)
  obtain ⟨δ, hδ, hK⟩ := hCc.exists_cthickening_subset_open hU hCU
  set K := cthickening δ C with hKdef
  have hKc : IsCompact K := hCc.cthickening
  have hKne : K.Nonempty := ⟨_, self_subset_cthickening C (mem_insert _ _)⟩
  have hsol : ∀ y ∈ K, ∃ u, IsForwardSol w y r u := fun y hy =>
    exists_isForwardSol_of_not_mem_fwdHull hr (hK hy).1 (hK hy).2
  have hpos : ∀ y ∈ K, 0 < (fwdMap w r y).im := by
    intro y hy
    obtain ⟨u, hu⟩ := hsol y hy
    have hrr : r ∈ Icc (0 : ℝ) r := ⟨hr, le_rfl⟩
    rw [fwdMap_eq hw (hK hy).1 hu hrr]
    exact (im_isForwardSol_le hw (hK hy).1 hu).2 r hrr
  have hcont : ContinuousOn (fun y => (fwdMap w r y).im / y.im) K := by
    refine ContinuousOn.div ?_ continuous_im.continuousOn fun y hy => ne_of_gt (hK hy).1
    refine continuous_im.comp_continuousOn fun y hy => ?_
    obtain ⟨ρ, hρ, L, hL, ε, hε, hloc⟩ := FwdHolo.fwdMap_local hw hr (hK hy)
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun η hη => ?_)
    refine ⟨min ε (η / (L + 1)), lt_min hε (div_pos hη (by linarith)), fun {v} hv => ?_⟩
    rw [dist_eq_norm] at hv ⊢
    have h := (hloc v (hv.trans_le (min_le_left _ _))).2 r ⟨hr, le_rfl⟩
    refine h.1.trans_lt ?_
    have h2 : ‖v - y‖ < η / (L + 1) := hv.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h2
    nlinarith [norm_nonneg (v - y)]
  obtain ⟨y₀, hy₀, hmin⟩ := hKc.exists_isMinOn hKne hcont
  set c₁ := (fwdMap w r y₀).im / y₀.im with hc₁
  have hc₁0 : 0 < c₁ := div_pos (hpos y₀ hy₀) (hK hy₀).1
  have e1 : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) < min δ 1 :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (lt_min hδ one_pos)
  have e2 : ∀ᶠ m : ℕ in atTop, ∀ k ∈ Finset.range (l.length + 1), 2 / (m : ℝ) ≤ (polyV z l k).im := by
    refine (eventually_all_finset _).2 fun k hk => ?_
    have h0 : 0 < (polyV z l k).im := (hvert k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).1
    refine ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_lt_const h0).mono
      fun m hm => hm.le
  have e3 : ∀ᶠ m : ℕ in atTop, winc m < min c₁ (1 / 2) := by
    have h : Tendsto (fun m : ℕ => winc m) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    exact h.eventually_lt_const (lt_min hc₁0 (by norm_num))
  filter_upwards [e1, e2, e3, eventually_ge_atTop 1] with m h1 h2 h3 h4
  have hok : WinOK z l m :=
    ⟨h4, fun k hk => h2 k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))⟩
  refine ⟨hok, fun y hy => ?_⟩
  have hy0 : 0 < y.im := hy.1
  obtain ⟨v, hv, hd⟩ := (isClosed_cutSet (p := polyV z l) (n := l.length)).exists_infDist_eq_dist
    winCut_nonempty y
  have hyv : dist y v ≤ 1 / (m : ℝ) := by
    rw [show dist y v = infDist y (winCut z l) from hd.symm]; exact hy.2.2
  have hcase : v ∈ C ∨ Y ≤ y.im := by
    rcases hv with hv | ⟨s, hs, rfl⟩
    · exact Or.inl (mem_insert_of_mem _ hv)
    · refine Or.inr ?_
      have hs0 : (0 : ℝ) ≤ s := hs
      have h5 : (polyV z l l.length + (s : ℂ) * I).im - y.im ≤
          dist y (polyV z l l.length + (s : ℂ) * I) := by
        rw [dist_comm, dist_eq_norm]
        exact (le_abs_self _).trans
          (by simpa using abs_im_le_norm (polyV z l l.length + (s : ℂ) * I - y))
      have h6 : (polyV z l l.length + (s : ℂ) * I).im = (ratPt a).im + s := by
        rw [hlast]; simp
      have h7 : 1 / (m : ℝ) ≤ 1 := h1.le.trans (min_le_right _ _)
      linarith
  rcases hcase with hvC | hfar
  · have hyK : y ∈ K :=
      mem_cthickening_of_dist_le _ v δ _ hvC (hyv.trans (h1.le.trans (min_le_left _ _)))
    refine ⟨hsol y hyK, ?_⟩
    have h5 : c₁ ≤ (fwdMap w r y).im / y.im := hmin hyK
    rw [le_div_iff₀ hy0] at h5
    exact (mul_le_mul_of_nonneg_right (h3.le.trans (min_le_left _ _)) hy0.le).trans h5
  · obtain ⟨hs, h5⟩ := far_clear hw hw0 hr hn1 hrn hb hfar
    refine ⟨hs, le_trans ?_ h5⟩
    have h6 := mul_le_mul_of_nonneg_right (h3.le.trans (min_le_right _ _)) hy0.le
    linarith

end IGBlueprint.PrintedIV.R4A
