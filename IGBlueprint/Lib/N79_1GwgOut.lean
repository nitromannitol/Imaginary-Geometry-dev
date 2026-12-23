import IGBlueprint.Lib.N79_1GwgInv

/-!
# Node 79.1, `GrowGrow`: the match of the outer edges

`outer_lim`: a map of the later strip into the earlier one which keeps the points read, and whose composition with the first growth
is the second growth, sends the height 0 of the outer edge to the height 0.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N79_1Gwg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin IGBlueprint.Lib.N80_3Fin.Grw
open IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg

theorem cis_ne_one {a : ℝ} (ha : a ∈ Ioo 0 fullTurn) : cis a ≠ 1 := fun h => by
  have h1 : cis a = cis 0 := by rw [h]; simp [cis]
  obtain ⟨n, hn⟩ := N79_Arms.cis_eq_turns h1
  rw [sub_zero] at hn
  have h2 : a < 2 * π := ha.2
  have h3 := ha.1
  have hπ := Real.two_pi_pos
  have h4 : 0 < n := by
    have : (0 : ℝ) * (2 * π) < n * (2 * π) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hπ.le
  have h5 : n < 1 := by
    have : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hπ.le
  omega

/-- Integers which tend to 0 after multiplication by a turn are 0. -/
theorem int_zero {X : Type*} {l : Filter X} {n : X → ℤ} (h : Tendsto (fun x => (n x : ℂ) * (2 * π * Complex.I)) l (𝓝 0)) : ∀ᶠ x in l, n x = 0 := by
  have h1 := (Metric.tendsto_nhds.1 h) 1 one_pos
  filter_upwards [h1] with x hx
  rw [dist_zero_right, norm_mul, Complex.norm_intCast, show (2 * π * Complex.I : ℂ) = ((2 * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.two_pi_pos.le] at hx
  by_contra h0
  have h2 : (1 : ℝ) ≤ |(n x : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  nlinarith [Real.pi_gt_three]

theorem outer_lim {J J' : AnnularCut} (hJ : J.marked) (hJ' : J'.marked) (ho : J'.outer = J.outer) {Φ Φ₁ Φ₂ : ℂ → ℂ} {b : ℂ}
    (hΦ : ∀ w ∈ J'.openStrip, Φ w ∈ J.openStrip ∧ J.logPoint (Φ w) = J'.logPoint w)
    (hper : ∀ w ∈ J.openStrip, ∀ n : ℤ, Φ₁ (w + n * (2 * π * Complex.I)) = Φ₁ w + n * (2 * π * Complex.I))
    (hcomp : ∀ w ∈ J'.openStrip, Φ₁ (Φ w) = Φ₂ w)
    (h1 : Tendsto Φ₁ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 b)) (h2 : Tendsto Φ₂ (𝓝[J'.openStrip] (J'.modulus : ℂ)) (𝓝 b)) :
    Tendsto Φ (𝓝[J'.openStrip] (J'.modulus : ℂ)) (𝓝 (J.modulus : ℂ)) := by
  have hπ := Real.two_pi_pos
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  have hUs : ∀ᶠ x in U, x ∈ J'.openStrip := hU self_mem_nhdsWithin
  have hop : ∀ (w : ℂ) (n : ℤ), w ∈ J.openStrip → w + n * (2 * π * Complex.I) ∈ J.openStrip := fun w n hw => by
    show (_ : ℂ).re ∈ Ioo 0 J.modulus
    rw [re_int]; exact hw
  set n : ℂ → ℤ := fun x => ⌊(Φ x).im / (2 * π)⌋ with hn
  set r : ℂ → ℂ := fun x => Φ x + ((-n x : ℤ) : ℂ) * (2 * π * Complex.I) with hr
  have hK : IsCompact (Icc (0 : ℝ) J.modulus ×ℂ Icc (0 : ℝ) (2 * π)) := isCompact_Icc.reProdIm isCompact_Icc
  have hrS : ∀ᶠ x in U, r x ∈ J.openStrip := hUs.mono fun x hx => hop _ _ (hΦ x hx).1
  have hrK : ∀ᶠ x in U, r x ∈ Icc (0 : ℝ) J.modulus ×ℂ Icc (0 : ℝ) (2 * π) := by
    filter_upwards [hrS] with x hx
    have h1 : (r x).im = (Φ x).im - n x * (2 * π) := by simp [hr]; ring
    have h2 := Int.floor_le ((Φ x).im / (2 * π))
    have h3 := Int.lt_floor_add_one ((Φ x).im / (2 * π))
    rw [le_div_iff₀ hπ] at h2
    rw [div_lt_iff₀ hπ] at h3
    refine Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self hx, ?_⟩
    rw [h1]; exact ⟨by simp only [hn]; linarith, by simp only [hn]; linarith⟩
  obtain ⟨r0, hr0, hlim⟩ := hK.ultrafilter_le_nhds (U.map r) (le_principal_iff.2 hrK)
  have hlim' : Tendsto r U (𝓝 r0) := hlim
  have hr0' := Complex.mem_reProdIm.1 hr0
  have hlog : ∀ᶠ x in U, J.logPoint (r x) = J'.logPoint x := by
    filter_upwards [hUs] with x hx
    rw [hr, logPoint_int, (hΦ x hx).2]
  -- the limit is on the outer edge
  have t1 : Tendsto (fun x => J.logPoint (r x)) U (𝓝 (J.logPoint r0)) :=
    (cont_log hJ r0 hr0'.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim', hrK.mono fun x hx => (Complex.mem_reProdIm.1 hx).1⟩)
  have hm' : ((J'.modulus : ℂ)).re ∈ Icc 0 J'.modulus := by simpa using hJ'.2.2.2.1.le
  have t2 : Tendsto J'.logPoint U (𝓝 (J'.logPoint (J'.modulus : ℂ))) :=
    ((cont_log hJ' _ hm').mono (s := J'.openStrip) fun w hw => Ioo_subset_Icc_self hw).tendsto.mono_left hU
  have e0 := tendsto_nhds_unique (t1.congr' hlog) t2
  have hre : r0.re = J.modulus := by
    by_contra h0
    have h3 := left_outer hJ (w := r0) ⟨hr0'.1.1, lt_of_le_of_ne hr0'.1.2 h0⟩
    rw [e0, ← ho] at h3
    exact outer_off hJ' (by simp) h3
  have hr0e : r0 = (J.modulus : ℂ) + (r0.im : ℝ) * Complex.I := by apply Complex.ext <;> simp [hre]
  have hd1 : Tendsto (fun x => J.diskLog (r x)) U (𝓝 1) := by
    refine (hJ'.2.2.2.2.2.2.2.2.1.mono_left hU).congr' ?_
    filter_upwards [hlog] with x hx
    unfold AnnularCut.diskLog
    rw [hx, ho]
  have him : r0.im = 0 ∨ r0.im = 2 * π := by
    by_contra h0
    push Not at h0
    obtain ⟨a, ha, h3⟩ := hJ.2.2.2.2.2.2.2.2.2.2 r0.im ⟨lt_of_le_of_ne hr0'.2.1 h0.1.symm, lt_of_le_of_ne hr0'.2.2 h0.2⟩
    rw [← hr0e] at h3
    exact cis_ne_one ha (tendsto_nhds_unique (h3.comp (tendsto_nhdsWithin_iff.2 ⟨hlim', hrS⟩)) hd1)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, r0 = (J.modulus : ℂ) + k * (2 * π * Complex.I) := by
    rcases him with h | h
    · exact ⟨0, by rw [hr0e, h]; simp⟩
    · exact ⟨1, by rw [hr0e, h]; push_cast; ring⟩
  -- the integer is 0
  set N : ℂ → ℤ := fun x => n x + k with hN
  set r' : ℂ → ℂ := fun x => Φ x + ((-N x : ℤ) : ℂ) * (2 * π * Complex.I) with hr'
  have l1 : Tendsto r' U (𝓝 (J.modulus : ℂ)) := by
    have h3 := hlim'.add_const (-(k * (2 * π * Complex.I)))
    rw [hk, add_neg_cancel_right] at h3
    refine h3.congr fun x => ?_
    simp only [hr, hr', hN]; push_cast; ring
  have l2 : ∀ᶠ x in U, r' x ∈ J.openStrip := hUs.mono fun x hx => hop _ _ (hΦ x hx).1
  have l3 := h1.comp (tendsto_nhdsWithin_iff.2 ⟨l1, l2⟩)
  have l4 := (h2.mono_left hU).sub l3
  rw [sub_self] at l4
  have l5 : Tendsto (fun x => (N x : ℂ) * (2 * π * Complex.I)) U (𝓝 0) := by
    refine l4.congr' ?_
    filter_upwards [hUs] with x hx
    simp only [Function.comp_apply, hr']
    rw [hper _ (hΦ x hx).1, hcomp x hx]; push_cast; ring
  refine l1.congr' ?_
  filter_upwards [int_zero l5] with x hx
  simp only [hr', hx]; simp

end IGBlueprint.Lib.N79_1Gwg
