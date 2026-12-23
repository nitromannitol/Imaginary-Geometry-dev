import IGBlueprint.Lib.N72_7FinKfdBnd

/-!
# Node 72.7, `MisHi`: for `8 ≤ K` the right side of the band misses the line to the right of the root

The profile has its whole force at the root, on the right, and the critical weight. `right_val`: the data of a candidate on the line to the right of the root. `right_big`: for
`8 ≤ K` the right walk from the tip has a reading at least `avoid k` there. `right_off`: so the right side of the band of the lifted past contains no point `F y`, `0 < y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kmh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N47_2Fin (dual_flowing consts)
open IGBlueprint.Lib.N72_7Fin.Fot (theta_chi)
open IGBlueprint.Lib.N72_7Fin.Fld (F)
open IGBlueprint.Lib.N72_7Fin.Kfd (Mono Mt cl_cases F_real side_pts)

variable {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ}
  {g : HField} {d : Candidate} {σ : ℝ}

/-- The point of the diameter of a point of the line left of `-2`. -/
theorem zt_left {x y : ℝ} (hy : y + x < -2) : ∃ s ∈ Ioo (0 : ℝ) 1, zt x y = s := by
  have h0 : 0 < -(y + x) := by linarith
  have h1 : (-(y + x))⁻¹ < 1 / 2 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith)
  obtain ⟨t, ht, e1⟩ := ee_surj (inv_pos.2 h0).le h1
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h] at e1; unfold ee at e1; rw [zero_div] at e1; exact (inv_pos.2 h0).ne e1
  refine ⟨t, ⟨ht0, ht.2⟩, ?_⟩
  have hc : ((y : ℂ) + x) ≠ 0 := by exact_mod_cast (by linarith : y + x < 0).ne
  have hm : (t : ℂ) ∈ N6_3Nest.cdisk 1 := ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht.2.le⟩
  have h2 : kE (t : ℂ) = pt (-((y : ℂ) + x)⁻¹) := by
    unfold kE
    rw [ite_eq_right fun h6 => by have := congrArg Complex.im h6; simp at this, sE_eq]
    have h3 : ((ee t : ℝ) : ℂ) = (t : ℂ) / (1 + (t : ℂ) ^ 2) := by unfold ee; push_cast; rfl
    rw [← h3, e1, inv_neg]; push_cast; rfl
  unfold zt
  rw [N59_2Fin.exchange_of_ne hc, ← h2, mE_kE hm]

/-- **The data on the line to the right of the root.** -/
theorem right_val (h : Frm p e l M c n) (hp : Mono p) (hcr : p.c = crit p.K) (he : d.e = pole) {y : ℝ} (hy : y + d.x < -2)
    (hc : y ∉ (bs d p.K (vw p e l M c n)).changes) : (bs d p.K (vw p e l M c n)).value y = dual p.K / 4 * lam (dual p.K) := by
  have hK : 4 < p.K := h.good.1
  obtain ⟨s, hs, hz⟩ := zt_left hy
  have hs1 : |s| < 1 := abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  have hn := el_pos h hs1 hs.1
  have hre := (el_real h hs1).1
  have h1 : fc (el e l n) d.x (realPt y) = realPt (-1 / (el e l n s).im) := by
    have h2 := h.slt.fc_pt d.x (y := (y : ℂ)) (by simp) (by rw [hz, Complex.norm_real]; exact hs1)
    rw [hz] at h2
    refine h2.trans (congrArg pt ?_)
    have h3 : el e l n s = ((el e l n s).im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    have h5 : ((el e l n s).im : ℂ) ≠ 0 := by exact_mod_cast hn.1.ne'
    conv_lhs => rw [h3]
    push_cast; field_simp
  have h4 := (h.hgt he h1).2 hc
  rw [h4.2, cover_val (j := 0) rfl (a := (el e l n s).im) hn (by push_cast; ring) hn.1.ne', hp _ hn,
    Complex.arg_ofReal_of_neg (div_neg_of_neg_of_pos (by norm_num) hn.1), hcr]
  obtain ⟨c1, c2, -⟩ := consts hK
  have e1 : dual p.K * p.K = 16 := by unfold dual; field_simp
  unfold crit; push_cast
  linear_combination (4 - p.K / 2) * c1 + (3 / 2) * c2 - lam (dual p.K) / 8 * e1

/-- **The reading of the right walk there**, for `8 ≤ K`. -/
theorem right_big (h : Frm p e l M c n) (h8 : 8 ≤ p.K) (hp : Mono p) (hcr : p.c = crit p.K) (he : d.e = pole) :
    Fot.Mis.Big (dual p.K) (bs d p.K (vw p e l M c n)) Side.right.θ {y | y + d.x < -2} := by
  have hK : 4 < p.K := h.good.1
  intro s' y hy hyJ hyc
  obtain ⟨-, -, c3⟩ := consts hK
  have hv := right_val h hp hcr he hyJ hyc
  have h2 : dual p.K ≤ 2 := by unfold dual; rw [div_le_iff₀ (by linarith)]; linarith
  have key : ∀ r : ℝ, s'.sign * (dual p.K / 4 * lam (dual p.K) + -Side.right.sign * ((1 - dual p.K / 4) * lam (dual p.K))) = r * lam (dual p.K) →
      dual p.K / 2 - 2 ≤ -1 + r → avoid (dual p.K) ≤ (bs d p.K (vw p e l M c n)).reading (dual p.K) Side.right.θ s' y := fun r h1 h2 => by
    show dual p.K / 2 - 2 ≤ -1 + s'.sign * ((bs d p.K (vw p e l M c n)).value y + Side.right.θ * chi (dual p.K)) / lam (dual p.K)
    rw [hv, theta_chi hK, h1, mul_div_assoc, div_self c3.ne', mul_one]; exact h2
  cases s' with
  | right => exact key (dual p.K / 2 - 1) (by simp only [Side.sign]; ring) (by linarith)
  | left => exact key (1 - dual p.K / 2) (by simp only [Side.sign]; ring) (by linarith)

/-- **The right side misses the line to the right of the root**, for `8 ≤ K`. (ADAPTED COPY of `Kfd.left_off`.) -/
theorem right_off (h8 : 8 ≤ p.K) (hp : Mono p) (hcr : p.c = crit p.K) (h : Pic p (Mt (dual p.K)) x t e l M c n a b g d σ) {y : ℝ} (hy : 0 < y) :
    F y ∉ (upW p e l M c n g d .right).trace := by
  intro hq
  have hs := h.frm.slt
  have hd := h.chd
  obtain ⟨w, hw, hf, hn⟩ := side_pts h .right hq
  have hmis := hd.tst .right d.plan (foreverTurn Side.right.θ .right) rfl hd.val.2.2.1.1 hd.dn _
    (isOpen_lt (continuous_id.add continuous_const) continuous_const) (right_big h.frm h8 hp hcr hd.e)
  have hg := hd.slt.geo
  set f := (d.slit p.K (vw p e l M c n) g).state.chart with hfd
  have hpi := Real.pi_pos
  rw [F_real hy.ne'] at hf
  have ht0 : -(2 * π * y)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 (by positivity))
  have hin : f w ∉ half := fun h1 => by
    have h2 : fc (el e l n) d.x (f w) ∈ Lc (el e l n) '' half := by rw [← Slt.fc_img (ℓ := el e l n) (x := d.x)]; exact ⟨_, h1, rfl⟩
    rw [hf] at h2
    obtain ⟨z, hz, e1⟩ := h2
    exact N7_3Fin.realPt_not_half _ (e1 ▸ hs.mapsO hz)
  have hpo : f w ≠ pole := fun h1 => by
    rw [h1] at hf
    have h2 : fc (el e l n) d.x pole = pole := by
      show Lc (el e l n) (exchange (translate (d.x : ℂ) pole)) = pole
      rw [N59_2Fin.translate_pole, N59_2Fin.exchange_pole]; exact hs.root
    exact N42_1Fin.realPt_ne_pole _ (hf.symm.trans h2)
  rcases cl_cases (hd.walk_sub .right hw) with h1 | h1 | ⟨u, rfl⟩
  · exact hin (hg.up h1).1
  · exact hpo (by rw [h1]; exact hg.inf)
  have hu : u ≠ 0 := by
    rintro rfl
    refine hin ?_
    rw [show realPt 0 = pt 0 from N7_3Fin.realPt_zero, hg.tip]; exact hd.slt.tip
  have hcl : f (realPt u) ∈ closure half := by
    obtain ⟨s, hs'⟩ := N42_1Fin.exists_side hu
    rcases hg.bd s u hs' with h1 | ⟨z, -, h1⟩
    · exact hg.sub h1
    · rw [h1]; exact N7_3Fin.realPt_mem z
  obtain h1 | h1 | ⟨y', h1⟩ := cl_cases hcl
  · exact hin h1
  · exact hpo h1
  refine hmis u hu hw ⟨y', ?_, h1.symm⟩
  rw [h1] at hf hn
  show y' + d.x < -2
  have h0 : y' + d.x ≠ 0 := fun h2 => by
    have h3 : fr d.x (realPt y') = pole := by
      show exchange (pt ((y' : ℂ) + (d.x : ℂ))) = pole
      rw [show (y' : ℂ) + (d.x : ℂ) = 0 by exact_mod_cast h2, N59_2Fin.exchange_zero]
    have hI : Complex.I ∈ N6_3Nest.cdisk 1 := ⟨by simp, by simp⟩
    have h4 : mE pole = Complex.I := by
      have h5 := mE_kE hI
      rwa [show kE Complex.I = pole by unfold kE; exact ite_eq_left rfl] at h5
    rw [h3, h4, Complex.norm_I] at hn
    exact lt_irrefl _ hn
  obtain ⟨s, hz, hee, hs0, h2⟩ := h.frm.real_pt h0 hf
  have hs1 : |s| < 1 := by
    have h3 : zt d.x y' = mE (fr d.x (realPt y')) := rfl
    rw [← h3, hz, Complex.norm_real] at hn; exact hn
  have hb : |ee s| < 1 / 2 := by rw [ee_abs]; exact ee_lt hs1
  rcases h2 with ⟨-, h2⟩ | ⟨i, h2⟩
  · have hpos : 0 < s := by
      by_contra hc
      have h3 := (el_neg h.frm hs1 (lt_of_le_of_ne (not_lt.1 hc) hs0)).2
      rw [h2] at ht0
      exact absurd ht0 (not_lt.2 (div_nonneg_of_nonpos (by norm_num) h3.le))
    have h4 : 0 < ee s := div_pos hpos (by positivity)
    rw [hee, ← inv_neg] at h4 hb
    have h5 : 0 < -(y' + d.x) := inv_pos.1 h4
    rw [abs_of_pos h4, one_div] at hb
    have := (inv_lt_inv₀ h5 (by norm_num)).1 hb
    linarith
  · rw [hee, h2] at hb
    cases i <;> norm_num [Side.sign, abs_of_pos, abs_div] at hb

end IGBlueprint.Lib.N72_7Fin.Kmh
