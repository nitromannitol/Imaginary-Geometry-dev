import IGBlueprint.Lib.N59_1FinTrkClk

/-!
# Node 59.1, Step 1: the free points after a visit of the line

`record_free`: when a regular stage is at the real point `x`, all real points of its chart on this side of the tip are free.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin (Reg)
open QuantumZipper (Hbar fwdMapInv)
open InteractingSLE

variable {X : Stage} {v : Word} {T : ℝ≥0} {σ : Side} {x : ℝ}

theorem sign_abs {y : ℝ} (hy : y ∈ σ.ray) : σ.sign * y = |y| := by
  have h : 0 < σ.sign * y := hy
  cases σ <;> simp only [Side.sign, neg_one_mul, one_mul] at h ⊢
  · rw [abs_of_neg (by linarith)]
  · rw [abs_of_pos h]

theorem new_record (h : Reg v X) (ht : (T : ℝ≥0∞) ≤ X.life) (hx : x ∈ σ.ray) (he : X.η T = (x : ℂ)) : NewRecord X σ T := by
  refine ⟨by rw [he, Complex.ofReal_im], by rw [he, Complex.ofReal_re]; exact hx, fun u hu h0 => ?_⟩
  rw [he, Complex.ofReal_re]
  have h1 : X.η u = ((X.η u).re : ℂ) := real_of h0
  by_cases hy : (X.η u).re ∈ σ.ray
  · refine lt_of_le_of_ne ?_ fun e => ?_
    · rw [sign_abs hy, sign_abs hx]; exact h.times hu.le ht hy hx h1 he
    · have h2 : (X.η u).re = x := by
        have := congrArg (σ.sign * ·) e
        simpa only [of_ray] using this
      exact hu.ne (h.inj ((ENNReal.coe_le_coe.2 hu.le).trans ht) ht (h1.trans ((congrArg _ h2).trans he.symm)))
  · exact (not_lt.1 hy).trans_lt hx

/-- Close to the tip there are free points. -/
theorem record_near (h : Reg v X) (h0 : 0 < T) (ht : (T : ℝ≥0∞) ≤ X.life) (hx : x ∈ σ.ray) (he : X.η T = (x : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ σ.ray, σ.sign * p < ε ∧ ∃ y, X.zipChart T (realPt p) = realPt y ∧ σ.sign * x < σ.sign * y := by
  obtain ⟨b, hb, -, hbη, hbZ, -, -⟩ := h.exists_fine h0 ht
  have hbl : (T : ℝ≥0∞) < b.life := by rw [hb.good.2.1]; exact ENNReal.coe_lt_top
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, hγE⟩ := N4_6Zip.exists_global_prefix hb.good.1 hb.good.2.2.1.1 hb.good.2.2.2 hbl
  have hZ := N4_6Zip.zipChart_of_global h0 hγ hV hV0 hr hVE
  have hγη : ∀ u ∈ Icc (0 : ℝ) T, γ u = X.η u.toNNReal := fun u hu => by
    rw [hγE ⟨hu.1, hu.2.trans hr.le⟩]
    exact hbη _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
  have htip : γ T = (x : ℂ) := by rw [hγη T ⟨T.coe_nonneg, le_rfl⟩, Real.toNNReal_coe, he]
  have hfirst : ∀ u ∈ Ico 0 (T : ℝ), γ u ≠ (x : ℂ) := fun u hu h1 => by
    rw [hγη u ⟨hu.1, hu.2.le⟩] at h1
    have h2 : u.toNNReal < T := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
    exact h2.ne (h.inj ((ENNReal.coe_le_coe.2 h2.le).trans ht) ht (h1.trans he.symm))
  have hγLT : IsLoewnerTraceLT V r γ := ⟨hγ.1, hγ.2.1.mono Ico_subset_Ici_self, fun u hu _ => hγ.2.2 u hu⟩
  have hzip : ∀ {p y : ℝ}, extendFrom QuantumZipper.H (fwdMapInv V T) (p : ℂ) = (y : ℂ) → X.zipChart T (realPt p) = realPt y :=
    fun {p y} h1 => by
      rw [← hbZ]
      show b.zipChart T (pt (p : ℂ)) = _
      rw [hZ.2 (N1_1.pt_mem_cl (by simp)), N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (p : ℂ) ∈ Hbar), h1]; rfl
  cases σ
  · have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
    obtain ⟨hl, ha⟩ := N4_6ForwardBank.left_record_access hV hV0 hγLT (NNReal.coe_pos.2 h0) hr hx' htip hfirst
    obtain ⟨y, h1, h2⟩ := ((hl.eventually (lt_mem_nhds (show -ε < 0 by linarith))).and self_mem_nhdsWithin).exists
    obtain ⟨h3, h4⟩ := ha y h2
    refine ⟨_, by simpa [Side.ray, Side.sign] using h3, by simp only [Side.sign, neg_one_mul]; linarith, y, hzip h4, ?_⟩
    have : y < x := h2
    simp only [Side.sign, neg_one_mul]; linarith
  · have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    obtain ⟨hl, ha⟩ := N4_6ForwardBank.right_record_access hV hV0 hγLT (NNReal.coe_pos.2 h0) hr hx' htip hfirst
    obtain ⟨y, h1, h2⟩ := ((hl.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    obtain ⟨h3, h4⟩ := ha y h2
    refine ⟨_, by simpa [Side.ray, Side.sign] using h3, by simp only [Side.sign, one_mul]; linarith, y, hzip h4, ?_⟩
    have : x < y := h2
    simp only [Side.sign, one_mul]; linarith

/-- **The real points after the tip are free.** -/
theorem record_free (h : Reg v X) (h0 : 0 < T) (ht : (T : ℝ≥0∞) ≤ X.life) (hx : x ∈ σ.ray) (he : X.η T = (x : ℂ)) :
    ∀ p ∈ σ.ray, X.zipChart T (realPt p) ∉ (X.segment T).trace := by
  intro p hp
  obtain ⟨p', hp', h1, y, h2, h3⟩ := record_near h h0 ht hx he hp
  have hn := new_record h ht hx he
  have h4 : realPt y ∉ (X.segment T).trace := fun hm => by
    obtain ⟨u, hu, h5⟩ := N42_1Fin.segment_pt h T hm
    have h6 : X.η u = (y : ℂ) := (OnePoint.coe_injective h5).symm
    rcases hu.lt_or_eq with e | e
    · have h7 := hn.2.2 u e (by rw [h6, Complex.ofReal_im])
      rw [h6, he, Complex.ofReal_re, Complex.ofReal_re] at h7
      exact h7.asymm h3
    · rw [e, he] at h6
      rw [Complex.ofReal_injective h6] at h3
      exact lt_irrefl _ h3
  obtain ⟨y', h5, h6, -⟩ := (h.geo h0 ht).mono σ p' hp' p h1 y h2 h4
  rw [h5]; exact h6

end IGBlueprint.Lib.N59_1Fin
