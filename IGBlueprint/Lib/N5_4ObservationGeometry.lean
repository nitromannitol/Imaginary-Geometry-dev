import IGBlueprint.Lib.N5_4BufferedEvents
import IGBlueprint.Lib.N5_4CorridorGeometry

/-! An explicit vertical translation of a half-disk encloses the compact two-collar record inside its buffered observation. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric

namespace IGBlueprint.Lib.N5_4

theorem infDist_collar_sq {I : Set ℝ} (hI : IsOpen I) (hIc : Iᶜ.Nonempty)
    {z : ℂ} (hz : 0 ≤ z.im) :
    infDist z (collarOpen I)ᶜ ^ 2 = infDist z.re Iᶜ ^ 2 + z.im ^ 2 := by
  let B := (collarOpen I)ᶜ
  have hB : IsClosed B := (N4_5.isOpen_QH.union (hI.preimage Complex.continuous_re)).isClosed_compl
  have hbad (w : ℂ) : w ∈ B ↔ w.re ∈ Iᶜ ∧ w.im ≤ 0 := by
    change ¬ (0 < w.im ∨ w.re ∈ I) ↔ w.re ∉ I ∧ w.im ≤ 0
    rw [not_or,not_lt,and_comm]
  obtain ⟨a,ha,had⟩ := hI.isClosed_compl.exists_infDist_eq_dist hIc z.re
  have haB : (a : ℂ) ∈ B := (hbad _).2 ⟨by simpa using ha,by simp⟩
  obtain ⟨w,hw,hwd⟩ := hB.exists_infDist_eq_dist ⟨a,haB⟩ z
  have hw' := (hbad w).1 hw
  have hupper := infDist_le_dist_of_mem haB (x := z)
  have hgap := infDist_le_dist_of_mem hw'.1 (x := z.re)
  have hA : dist z (a:ℂ)^2 = dist z.re a ^ 2+z.im^2 := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Real.dist_eq, sq_abs]
    simp <;> ring
  have hW : dist z w ^ 2 = dist z.re w.re ^ 2+(z.im-w.im)^2 := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Real.dist_eq,sq_abs]
    simp <;> ring
  change infDist z B ^ 2 = infDist z.re Iᶜ ^ 2 + z.im ^ 2
  apply le_antisymm
  · rw [had,← hA]
    exact pow_le_pow_left₀ infDist_nonneg hupper 2
  · rw [hwd,hW]
    exact add_le_add (pow_le_pow_left₀ infDist_nonneg hgap 2)
      (pow_le_pow_left₀ hz (by linarith [hw'.2]) 2)

/-- Translate vertical lines by a continuous real function. -/
def verticalShift (l : ℝ → ℝ) (hl : Continuous l) : ℂ ≃ₜ ℂ where
  toFun z := z + (l z.re : ℂ) * Complex.I
  invFun z := z - (l z.re : ℂ) * Complex.I
  left_inv z := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  right_inv z := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  continuous_toFun := continuous_id.add ((Complex.continuous_ofReal.comp (hl.comp Complex.continuous_re)).mul continuous_const)
  continuous_invFun := continuous_id.sub ((Complex.continuous_ofReal.comp (hl.comp Complex.continuous_re)).mul continuous_const)

def lowerGraph (I : Set ℝ) (δ : ℝ) (x : ℝ) :=
  Real.sqrt (max 0 (δ^2 - infDist x Iᶜ^2))

theorem continuous_lowerGraph (I : Set ℝ) (δ : ℝ) : Continuous (lowerGraph I δ) := by
  unfold lowerGraph
  exact (continuous_const.max (continuous_const.sub ((continuous_infDist_pt Iᶜ).pow 2))).sqrt

theorem lowerGraph_bounds {I : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    0 ≤ lowerGraph I δ x ∧ lowerGraph I δ x ≤ δ := by
  unfold lowerGraph
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.2 ⟨hδ,max_le (sq_nonneg _) ?_⟩⟩
  linarith [sq_nonneg (infDist x Iᶜ)]

/-- A single explicit Jordan domain fits between the compact record
and its observation. Both real collars of the record are preserved. -/
theorem buffered_halfDisk_domain {I : Set ℝ} (hI : IsOpen I) (hIc : Iᶜ.Nonempty)
    (n : ℕ) :
    ∃ V Γ : Set ℂ, LQGMetric.JordanMap.IsJordanCurve Γ ∧
      V = InteractingSLE.WangWu.jordanIn Γ ∧
      IsOpen V ∧ V ⊆ points (observation I n) ∧
      innerRecord I n ∩ H ⊆ V ∧ innerRecord I n ⊆ closure V ∧
      (∀ x : ℝ, (x : ℂ) ∈ innerRecord I n → ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ V) ∧
      (∀ z ∈ closure V, 0 ≤ z.im) ∧
      (∀ x : ℝ, x ∉ I → (x : ℂ) ∉ closure V) := by
  let δ := 1/((n:ℝ)+2)
  let R := (n:ℝ)+3/2
  let l := lowerGraph I δ
  let S := verticalShift l (continuous_lowerGraph I δ)
  let V := S '' (H ∩ ball (0:ℂ) R)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/2 := by
    dsimp [δ]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl (x : ℝ) : 0 ≤ l x ∧ l x ≤ δ := by
    exact lowerGraph_bounds (I := I) hδ.le x
  have hR : 0 < R := by dsimp [R]; positivity
  have hVobs : V ⊆ points (observation I n) := by
    rintro _ ⟨z,⟨hzH,hzB⟩,rfl⟩
    have hzpos : 0 < z.im := hzH
    have hSre : (S z).re = z.re := by simp [S,verticalShift,Complex.mul_re]
    have hSim : (S z).im = z.im+l z.re := by simp [S,verticalShift,Complex.mul_im]
    have hLy : l z.re < (S z).im := by rw [hSim]; linarith
    have hy : 0 < (S z).im := (hl z.re).1.trans_lt hLy
    have hsq := infDist_collar_sq hI hIc hy.le (z := S z)
    rw [hSre] at hsq
    have hbaseSq := Real.sq_sqrt (le_max_left 0 (δ^2-infDist z.re Iᶜ^2))
    have hlySq : (Real.sqrt (max 0 (δ^2-infDist z.re Iᶜ^2)))^2 < (S z).im^2 :=
      pow_lt_pow_left₀ hLy (Real.sqrt_nonneg _) (by decide)
    rw [hbaseSq] at hlySq
    have hd : δ < infDist (S z) (collarOpen I)ᶜ := by
      by_contra hn
      have hs := pow_le_pow_left₀ (infDist_nonneg : 0 ≤ infDist (S z) (collarOpen I)ᶜ)
        (le_of_not_gt hn) 2
      linarith [le_max_right 0 (δ^2-infDist z.re Iᶜ^2)]
    have hzn : ‖z‖ < R := mem_ball_zero_iff.1 hzB
    have hSn : ‖S z‖ < (n:ℝ)+2 := by
      calc
        ‖S z‖ ≤ ‖z‖ + ‖(l z.re : ℂ)*Complex.I‖ := norm_add_le _ _
        _ = ‖z‖ + l z.re := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (hl _).1]
        _ < R+δ := add_lt_add_of_lt_of_le hzn (hl _).2
        _ ≤ (n:ℝ)+2 := by dsimp [R]; linarith
    exact ⟨⟨mem_ball_zero_iff.2 hSn,hd⟩,hy⟩
  obtain ⟨B,hB⟩ := exists_halfDisk_homeo hR
  let D := B.trans S
  have hD : D '' ball 0 1 = V := by change (S ∘ B) '' ball 0 1 = _; rw [image_comp,hB]
  have hHbar : ∀ z ∈ closure V, 0 ≤ z.im := by
    intro z hz
    exact closure_minimal (fun w hw => by change (0:ℝ) ≤ w.im; exact (show (0:ℝ) < w.im from (observation_contacts I n).1 (hVobs hw)).le)
      (isClosed_le continuous_const Complex.continuous_im) hz

  have hVo : IsOpen V := S.isOpenMap _ (N4_5.isOpen_QH.inter isOpen_ball)
  have hrec (z : ℂ) (hz : z ∈ innerRecord I n) :
      δ < infDist z (collarOpen I)ᶜ :=
    (one_div_lt_one_div_of_lt (by positivity) (by linarith : (n:ℝ)+1 < (n:ℝ)+2)).trans_le hz.1.2
  have hin : innerRecord I n ∩ H ⊆ V := by
    intro z hz
    have hy : 0 < z.im := hz.2
    have hd := hrec z hz.1
    have hs := infDist_collar_sq hI hIc hy.le
    have hlz : l z.re < z.im := by
      change Real.sqrt (max 0 (δ^2-infDist z.re Iᶜ^2)) < z.im
      rw [Real.sqrt_lt' hy]
      have hs' := pow_lt_pow_left₀ hd hδ.le (by decide : 2 ≠ 0)
      rw [hs] at hs'
      exact max_lt (pow_pos hy 2) (by linarith)
    let w := S.symm z
    have hwre : w.re = z.re := by simp [w,S,verticalShift,Complex.mul_re]
    have hwim : w.im = z.im-l z.re := by simp [w,S,verticalShift,Complex.mul_im]
    have hwH : w ∈ H := by change 0 < w.im; rw [hwim]; linarith
    have hnorm : ‖w‖ ≤ ‖z‖ := by
      have hsq' : ‖w‖^2 ≤ ‖z‖^2 := by
        rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hwre,hwim]
        nlinarith [(hl z.re).1,mul_nonneg (hl z.re).1 (sub_nonneg.2 hlz.le)]
      exact le_of_sq_le_sq hsq' (norm_nonneg _)
    have hwB : w ∈ ball 0 R := by
      rw [mem_ball_zero_iff]
      exact hnorm.trans_lt ((mem_closedBall_zero_iff.1 hz.1.1.1).trans_lt (by dsimp [R]; linarith))
    exact ⟨w,⟨hwH,hwB⟩,S.apply_symm_apply z⟩
  have hcol (x : ℝ) (hx : (x : ℂ) ∈ innerRecord I n) :
      ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ V := by
    have hdist := hrec (x : ℂ) hx
    have hs := infDist_collar_sq hI hIc (by simp : 0 ≤ (x:ℂ).im)
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_pow (by decide : 2 ≠ 0),add_zero] at hs
    have hxgap : δ < infDist x Iᶜ := by
      by_contra hn
      have hle := pow_le_pow_left₀ (infDist_nonneg (x := x) (s := Iᶜ)) (le_of_not_gt hn) 2
      have hlt := pow_lt_pow_left₀ hdist hδ.le (by decide : 2 ≠ 0)
      linarith
    have hxb : (x : ℂ) ∈ ball 0 R := mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hx.1.1).trans_lt (by dsimp [R]; linarith))
    let U := ball (0:ℂ) R ∩ {z : ℂ | δ < infDist z.re Iᶜ}
    have hUo : IsOpen U := isOpen_ball.inter
      (isOpen_lt continuous_const ((continuous_infDist_pt Iᶜ).comp Complex.continuous_re))
    obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.1 hUo (x:ℂ) ⟨hxb,by simpa using hxgap⟩
    refine ⟨ε,hε,fun z hz => ?_⟩
    have hzU := hεU hz.1
    have hzero : l z.re = 0 := by
      change Real.sqrt (max 0 (δ^2-infDist z.re Iᶜ^2)) = 0
      have hsq := pow_lt_pow_left₀ hzU.2 hδ.le (by decide : 2 ≠ 0)
      rw [max_eq_left (by linarith),Real.sqrt_zero]
    refine ⟨z,⟨hz.2,hzU.1⟩,?_⟩
    change z + (l z.re : ℂ)*Complex.I = z
    simp [hzero]
  have hcl : innerRecord I n ⊆ closure V := by
    intro z hz
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h | h
    · have hzreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
      obtain ⟨ε,hε,hεV⟩ := hcol z.re (hzreal ▸ hz)
      rw [hzreal]
      apply closure_mono hεV
      refine isOpen_ball.inter_closure ⟨mem_ball_self hε,?_⟩
      change (z.re:ℂ) ∈ closure QuantumZipper.H
      rw [InteractingSLE.closure_H]
      change 0 ≤ (z.re:ℂ).im
      simp
    · exact subset_closure (hin ⟨hz,h⟩)
  have hgap (x : ℝ) (hx : x ∉ I) : (x : ℂ) ∉ closure V := by
    intro h
    rw [show V = S '' (H ∩ ball (0:ℂ) R) from rfl,← S.image_closure] at h
    obtain ⟨z,hz,he⟩ := h
    have hzbar : 0 ≤ z.im := closure_minimal (fun w hw => by change (0:ℝ) ≤ w.im; exact (show (0:ℝ) < w.im from hw.1).le)
      (isClosed_le continuous_const Complex.continuous_im) hz
    have hSre : (S z).re = z.re := by simp [S,verticalShift,Complex.mul_re]
    have hSim : (S z).im = z.im+l z.re := by simp [S,verticalShift,Complex.mul_im]
    rw [he,Complex.ofReal_re] at hSre
    rw [he,Complex.ofReal_im,← hSre] at hSim
    have hlx : l x = δ := by
      change Real.sqrt (max 0 (δ^2-infDist x Iᶜ^2)) = δ
      rw [infDist_zero_of_mem (show x ∈ Iᶜ from hx),zero_pow (by decide : 2 ≠ 0),sub_zero,
        max_eq_right (sq_nonneg _),Real.sqrt_sq hδ.le]
    rw [hlx] at hSim
    linarith
  refine ⟨V,D '' sphere 0 1,⟨D,D.continuous.continuousOn,D.injective.injOn,rfl⟩,?_,
    hVo,hVobs,hin,hcl,hcol,hHbar,hgap⟩
  rw [← hD]
  exact N30_1DiskEmbedding.image_disk_eq_jordanIn D.continuous.continuousOn D.injective.injOn
    (D.isOpenMap _ isOpen_ball)

end IGBlueprint.Lib.N5_4
