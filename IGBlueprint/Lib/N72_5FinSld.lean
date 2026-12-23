import IGBlueprint.Lib.N72_5FinRie
import IGBlueprint.Lib.N72_5FinCht
import IGBlueprint.Lib.N72_2FinFpB
import IGBlueprint.Lib.N72_5FinDefs

/-!
# Node 72.5, the walks: the slit domain about a prefix

`exists_slit`: before the full fusion the prefix of the radial path lies, in the coordinate of a pole from a countable list, in the image of a disc
under a map `Qm` from a countable list; the image of the closed half disc lies in a rational window of 72.2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N47_2Fin (Whole)

/-- The radii. -/
def rn (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

theorem rn_mem (n : ℕ) : rn n ∈ Ioo (0 : ℝ) 1 := by
  have h : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one h]; linarith [n.cast_nonneg (α := ℝ)]
  have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  unfold rn
  exact ⟨by linarith, by linarith⟩

theorem rn_mono : Monotone rn := fun m n h => by
  have h1 : (m : ℝ) ≤ n := Nat.cast_le.2 h
  have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
  unfold rn; linarith

theorem exists_rn {x : ℝ} (hx : x < 1) : ∃ n, x < rn n * rn n := by
  have h : Tendsto (fun n : ℕ => rn n * rn n) atTop (𝓝 ((1 - 0) * (1 - 0))) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact (tendsto_const_nhds.sub h1).mul (tendsto_const_nhds.sub h1)
  exact ((tendsto_order.1 h).1 x (by simpa using hx)).exists

/-- The map onto the slit domain. -/
def Qo (z : ℂ) (l : List ℂ) : ℂ → ℂ :=
  if h : 0 < z.im ∧ ∀ q ∈ l, 0 < q.im then (exists_om h.1 h.2).choose else id

def Qm (z : ℂ) (l : List ℂ) (n : ℕ) (ζ : ℂ) : ℂ := Qo z l (rn n * ζ)

variable {z : ℂ} {l : List ℂ}

theorem Qo_spec (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im) : Sym 1 (Qo z l) ∧ ∀ w, (∃ v ∈ ball (0 : ℂ) 1, Qo z l v = w) ↔ w ∈ Om z l := by
  unfold Qo
  rw [dite_eq_left ⟨hz, hl⟩]
  exact (exists_om hz hl).choose_spec

theorem scale_mem (n : ℕ) {ζ : ℂ} {r : ℝ} : (rn n * ζ : ℂ) ∈ ball (0 : ℂ) (rn n * r) ↔ ζ ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rn_mem n).1.le, mul_lt_mul_iff_right₀ (rn_mem n).1]

theorem Qm_sym (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im) (n : ℕ) : Sym (1 / rn n) (Qm z l n) := by
  obtain ⟨h, -⟩ := Qo_spec hz hl
  have h0 := (rn_mem n).1
  have hm : ∀ ζ ∈ ball (0 : ℂ) (1 / rn n), (rn n * ζ : ℂ) ∈ ball (0 : ℂ) 1 := fun ζ hζ => by
    have := (scale_mem n).2 hζ
    rwa [mul_one_div_cancel h0.ne'] at this
  refine ⟨by positivity, h.diff.comp (by fun_prop) hm, fun a ha b hb e => ?_, fun x hx => ?_, fun ζ hζ h1 => h.up _ (hm ζ hζ) ?_, ?_⟩
  · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') (h.inj (hm a ha) (hm b hb) e)
  · have h1 : |rn n * x| < 1 := by rw [abs_mul, abs_of_pos h0, mul_comm]; exact (lt_div_iff₀ h0).1 hx
    have := h.real (rn n * x) h1
    rwa [Complex.ofReal_mul] at this
  · rw [Complex.im_ofReal_mul]; exact mul_pos (rn_mem n).1 h1
  · show Qo z l (rn n * 0) = 0
    rw [mul_zero, h.zero]

theorem one_lt_rn (n : ℕ) : 1 < 1 / rn n := (one_lt_div (rn_mem n).1).2 (rn_mem n).2

/-- The image of the closed disc is off the polygon and its reflection. -/
theorem Qm_mem (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : Qm z l n ζ ∈ Om z l := by
  refine ((Qo_spec hz hl).2 _).1 ⟨_, ?_, rfl⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rn_mem n).1.le]
  exact (mul_le_of_le_one_right (rn_mem n).1.le hζ).trans_lt (rn_mem n).2

/-- A compact connected set off the polygon which contains the origin lies in the image of a smaller disc. -/
theorem exists_rad (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im) {A : Set ℂ} (hA : IsCompact A) (hc : IsPreconnected A) (h0 : (0 : ℂ) ∈ A)
    (hs : A ⊆ Wo z l) : ∃ n, ∀ w ∈ A, ∃ ζ ∈ ball (0 : ℂ) (rn n), Qm z l n ζ = w := by
  obtain ⟨hQ, him⟩ := Qo_spec hz hl
  have h1 : A ⊆ Om z l := hc.subset_connectedComponentIn h0 hs
  have ho : ∀ n, IsOpen (Qo z l '' ball 0 (rn n * rn n)) := fun n => by
    have hr : ball (0 : ℂ) (rn n * rn n) ⊆ ball 0 1 := ball_subset_ball (by nlinarith [(rn_mem n).1, (rn_mem n).2])
    exact SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (hQ.diff.mono hr) (hQ.inj.mono hr)
  obtain ⟨n, hn⟩ := hA.elim_directed_cover _ ho (fun w hw => by
    obtain ⟨v, hv, rfl⟩ := (him w).2 (h1 hw)
    obtain ⟨n, hn⟩ := exists_rn (mem_ball_zero_iff.1 hv)
    exact mem_iUnion.2 ⟨n, v, mem_ball_zero_iff.2 hn, rfl⟩) (directed_of_isDirected_le fun m n h =>
      image_mono (ball_subset_ball (mul_le_mul (rn_mono h) (rn_mono h) (rn_mem m).1.le (rn_mem n).1.le)))
  refine ⟨n, fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hn hw
  have h2 : (rn n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (rn_mem n).1.ne'
  have h3 : (rn n * (v / rn n) : ℂ) = v := by field_simp
  exact ⟨v / rn n, (scale_mem n).1 (by rwa [h3]), by show Qo z l _ = _; rw [h3]⟩

/-! ### The prefix -/

section Path

variable {p : ConeProfile} {r : Radial}

/-- **The slit domain of a prefix.** -/
theorem exists_slit (hr : Whole r) (hW : r.tip 0 = 1) {t : ℝ≥0} (hu : r.untouched (N72_2Fin.markedWord p) t) {S : Set ℝ} (hS : Dense S) {Q : Set ℂ}
    (hQ : Dense Q) : ∃ e ∈ S, ∃ l : List ℂ, ∃ M c : ℚ, ∃ n : ℕ, e ∈ Ioo 0 (2 * π) ∧ (∀ q ∈ l, q ∈ Q) ∧ Pw (ze e) l M c ∧
      (∀ s ≤ t, (wp (N72_2Fin.markedWord p) (ze e) l M c).inv (r.tip s) ∈ Vp (ze e) l M c) ∧
      (∀ s ≤ t, r.tip s ≠ (wp (N72_2Fin.markedWord p) (ze e) l M c).poleImage) ∧
      (∀ s ≤ t, ∃ ζ ∈ ball (0 : ℂ) (rn n), Qm (ze e) l n ζ = (wp (N72_2Fin.markedWord p) (ze e) l M c).inv (r.tip s)) ∧
      ∀ ζ ∈ cdisk 1, Qm (ze e) l n ζ ∈ Vp (ze e) l M c := by
  obtain ⟨e, heS, l, M₀, c₀, he, hlQ, hPw, hef, hV, -⟩ := cover_det (p := p) hr hu hS hQ
  have hz : 0 < (ze e).im := ze_im he
  have hl := hPw.l_pos
  have hne : ∀ s ≤ t, r.tip s ≠ (wp (N72_2Fin.markedWord p) (ze e) l M₀ c₀).poleImage := fun s hs h => hef.2 (by
    rw [ze_pole] at h; rw [← h]; exact ⟨s, ⟨zero_le, hs⟩, rfl⟩)
  set o := wp (N72_2Fin.markedWord p) (ze e) l M₀ c₀ with ho
  set A : Set ℂ := (fun s => o.inv (r.tip s)) '' Icc 0 t with hA
  have hcont : ContinuousOn (fun s => o.inv (r.tip s)) (Icc 0 t) := fun s hs =>
    ((diff_inv (hne s hs.2)).continuousAt.comp hr.tip_cont.continuousAt).continuousWithinAt
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hcont
  have hAp : IsPreconnected A := isPreconnected_Icc.image _ hcont
  have h0 : (0 : ℂ) ∈ A := by
    refine ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩
    have h2 : o.f 0 = 1 := by
      rw [N72_2Fin.Fo.f_zero hz]
      rfl
    show o.inv (r.tip 0) = 0
    rw [hW, ← h2]
    exact N24_1Fin.inv_f hz (by simp)
  have hAim : ∀ w ∈ A, 0 ≤ w.im := by
    rintro _ ⟨s, hs, rfl⟩
    exact inv_pt hz (w_norm hr s) (hne s hs.2)
  have hAW : A ⊆ Wo (ze e) l := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 : 2 * (c₀ : ℝ) < gd (ze e) l (o.inv (r.tip s)) := (hV s hs.2).2
    change o.inv (r.tip s) ∉ _ ∧ conj (o.inv (r.tip s)) ∉ _
    have h2 := lt_min_iff.1 (lt_trans (by linarith [hPw.c_pos] : (0 : ℝ) < 2 * c₀) h1)
    exact ⟨fun h => by rw [infDist_zero_of_mem h] at h2; exact lt_irrefl _ h2.1, fun h => by rw [infDist_zero_of_mem h] at h2; exact lt_irrefl _ h2.2⟩
  obtain ⟨n, hn⟩ := exists_rad hz hl hAc hAp h0 hAW
  have hsy := Qm_sym hz hl n
  have hcd : cdisk 1 ⊆ ball (0 : ℂ) (1 / rn n) := fun ζ hζ => mem_ball_zero_iff.2 (hζ.2.trans_lt (one_lt_rn n))
  obtain ⟨M, c, hP, hsub⟩ := exists_window (A := A ∪ Qm (ze e) l n '' cdisk 1)
    (hAc.union ((isCompact_cdisk 1).image_of_continuousOn (hsy.diff.continuousOn.mono hcd))) (by
      rintro w (hw | ⟨ζ, hζ, rfl⟩)
      · exact hAim w hw
      · rcases hζ.1.eq_or_lt with h | h
        · have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
          have h1 : |ζ.re| < 1 / rn n := (Complex.abs_re_le_norm ζ).trans_lt (hζ.2.trans_lt (one_lt_rn n))
          rw [e]; exact (hsy.real ζ.re h1).ge
        · exact (hsy.up ζ (hcd hζ) h).le) (Or.inl h0) hz hl (by
      refine Set.disjoint_left.2 ?_
      rintro w hw (hw' | ⟨ζ, hζ, rfl⟩)
      · exact (hAW hw').1 hw
      · exact (connectedComponentIn_subset _ _ (Qm_mem hz hl n hζ.2)).1 hw)
  exact ⟨e, heS, l, M, c, n, he, hlQ, hP, fun s hs => hsub (Or.inl ⟨s, ⟨zero_le, hs⟩, rfl⟩), hne, fun s hs => hn _ ⟨s, ⟨zero_le, hs⟩, rfl⟩,
    fun ζ hζ => hsub (Or.inr ⟨ζ, hζ, rfl⟩)⟩

end Path

end IGBlueprint.Lib.N72_5Fin
