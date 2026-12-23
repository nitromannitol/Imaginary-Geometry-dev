import IGBlueprint.Lib.N77_4Between
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N27_3_OrientPrefix

/-! Node 77.4, planar lemma for `lem:openprop` (IG.tex 35013, the deformation on arcs at 35143-35168):
a crossing arc of a strip which misses two disjoint closed sets, provided neither of them alone
separates the two end windows. -/

set_option autoImplicit false
open Set Metric InteractingSLE InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N77_4Between

/-- The point with real part `x` and imaginary part `y`. -/
private def P (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

private theorem P_re (x y : ℝ) : (P x y).re = x := by simp [P]

private theorem P_im (x y : ℝ) : (P x y).im = y := by simp [P]

private theorem P_eta (z : ℂ) : P z.re z.im = z := by simp [P, Complex.re_add_im]

private theorem continuous_P {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => P (f a) (g a) :=
  (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

private theorem dist_P_x (x x' y : ℝ) : dist (P x y) (P x' y) = |x - x'| := by
  have h : P x y - P x' y = ((x - x' : ℝ) : ℂ) := by simp [P]
  rw [dist_eq_norm, h, Complex.norm_real, Real.norm_eq_abs]

private theorem join_segment {S : Set ℂ} {f : ℝ → ℂ} {a b : ℝ} (hf : Continuous f)
    (h : ∀ t ∈ uIcc a b, f t ∈ S) : JoinedIn S (f a) (f b) := by
  refine JoinedIn.ofLine (f := fun u => f (a + u * (b - a)))
    (hf.comp (by fun_prop)).continuousOn (by simp) (by simp) ?_
  rintro z ⟨u, hu, rfl⟩
  refine h _ ?_
  have : a + u * (b - a) ∈ segment ℝ a b := by
    rw [segment_eq_image']
    exact ⟨u, hu, by simp⟩
  rwa [segment_eq_uIcc] at this

/-- A path from the left side to the right side of a strip has a last time on the left and after
it a first time on the right. -/
private theorem crossing_times {g : ℝ → ℂ} (hg : Continuous g) {m : ℝ} (hm : 0 < m)
    (h0 : (g 0).re ≤ 0) (h1 : m ≤ (g 1).re) :
    ∃ ta tb : ℝ, 0 ≤ ta ∧ ta < tb ∧ tb ≤ 1 ∧ (g ta).re = 0 ∧ (g tb).re = m ∧
      ∀ t ∈ Ioo ta tb, (g t).re ∈ Ioo 0 m := by
  have hre : Continuous fun t => (g t).re := Complex.continuous_re.comp hg
  set A : Set ℝ := Icc 0 1 ∩ {t | (g t).re ≤ 0} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le hre continuous_const)
  have hta : sSup A ∈ A := hAc.sSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  set ta := sSup A with htadef
  set B : Set ℝ := Icc ta 1 ∩ {t | m ≤ (g t).re} with hB
  have hBc : IsCompact B := isCompact_Icc.inter_right (isClosed_le continuous_const hre)
  have htb : sInf B ∈ B := hBc.sInf_mem ⟨1, ⟨hta.1.2, le_rfl⟩, h1⟩
  set tb := sInf B with htbdef
  have hlt : ta < tb := by
    refine lt_of_le_of_ne htb.1.1 fun e => ?_
    have h2 : m ≤ (g tb).re := htb.2
    have h3 : (g ta).re ≤ 0 := hta.2
    rw [← e] at h2
    linarith
  have hin : ∀ t ∈ Ioo ta tb, (g t).re ∈ Ioo 0 m := by
    intro t ht
    have ht1 : t ≤ 1 := ht.2.le.trans htb.1.2
    refine ⟨?_, ?_⟩
    · by_contra hc
      have : t ∈ A := ⟨⟨hta.1.1.trans ht.1.le, ht1⟩, le_of_not_gt hc⟩
      exact absurd (le_csSup hAc.bddAbove this) (not_le.2 ht.1)
    · by_contra hc
      have : t ∈ B := ⟨⟨ht.1.le, ht1⟩, le_of_not_gt hc⟩
      exact absurd (csInf_le hBc.bddBelow this) (not_le.2 ht.2)
  have hsub : Icc ta tb ⊆ closure (Ioo ta tb) := by rw [closure_Ioo hlt.ne]
  have hcl : ∀ t ∈ Icc ta tb, (g t).re ∈ Icc 0 m := by
    intro t ht
    have : closure (Ioo ta tb) ⊆ (fun t => (g t).re) ⁻¹' Icc 0 m :=
      closure_minimal (fun s hs => Ioo_subset_Icc_self (hin s hs)) (isClosed_Icc.preimage hre)
    exact this (hsub ht)
  refine ⟨ta, tb, hta.1.1, hlt, htb.1.2, ?_, ?_, hin⟩
  · exact le_antisymm hta.2 (hcl ta ⟨le_rfl, hlt.le⟩).1
  · exact le_antisymm (hcl tb ⟨hlt.le, le_rfl⟩).2 htb.2

/-- An arc in the open strip from near one end point to near the other can be completed by the two
short horizontal segments to a simple arc between the end points. -/
private theorem complete_arc {m ε y0 y1 : ℝ} (hε : 0 < ε) (hεm : 2 * ε < m) {O : Set ℂ}
    (hL : ∀ x ∈ Icc 0 ε, P x y0 ∈ O) (hR : ∀ x ∈ Icc (m - ε) m, P x y1 ∈ O)
    {σ : ℝ → ℂ} (hσ : IsArcFrom σ (P ε y0) (P (m - ε) y1))
    (hσS : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ O ∧ (σ t).re ∈ Ioo 0 m) :
    ∃ f : ℝ → ℂ, ContinuousOn f unitInterval ∧ InjOn f unitInterval ∧ f 0 = P 0 y0 ∧
      f 1 = P m y1 ∧ (∀ s ∈ unitInterval, f s ∈ O) ∧ ∀ s ∈ Ioo (0 : ℝ) 1, (f s).re ∈ Ioo 0 m := by
  obtain ⟨hσc, hσi, hσ0, hσ1⟩ := hσ
  have hcl : ∀ (y : ℝ) (p : ℝ → Prop), IsClosed {x | p x} →
      IsClosed (Icc (0 : ℝ) 1 ∩ {t | (σ t).im = y ∧ p (σ t).re}) := by
    intro y p hp
    have h1 : IsClosed (Icc (0 : ℝ) 1 ∩ σ ⁻¹' ({z : ℂ | z.im = y} ∩ {z : ℂ | p z.re})) :=
      hσc.preimage_isClosed_of_isClosed isClosed_Icc
        ((isClosed_eq Complex.continuous_im continuous_const).inter
          (hp.preimage Complex.continuous_re))
    exact h1
  set A : Set ℝ := Icc (0 : ℝ) 1 ∩ {t | (σ t).im = y0 ∧ (σ t).re ≤ ε} with hA
  have hAc : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (hcl y0 (· ≤ ε) isClosed_Iic) inter_subset_left
  have ht1 : sSup A ∈ A := hAc.sSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by
    show (σ 0).im = y0 ∧ (σ 0).re ≤ ε
    rw [hσ0]; exact ⟨P_im _ _, (P_re _ _).le⟩⟩
  set t1 := sSup A with ht1def
  set B : Set ℝ := Icc t1 1 ∩ (Icc (0 : ℝ) 1 ∩ {t | (σ t).im = y1 ∧ m - ε ≤ (σ t).re}) with hB
  have hBc : IsCompact B :=
    isCompact_Icc.inter_right (hcl y1 (m - ε ≤ ·) isClosed_Ici)
  have ht2 : sInf B ∈ B := hBc.sInf_mem ⟨1, ⟨ht1.1.2, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, by
    show (σ 1).im = y1 ∧ m - ε ≤ (σ 1).re
    rw [hσ1]; exact ⟨P_im _ _, (P_re _ _).ge⟩⟩
  set t2 := sInf B with ht2def
  have hlt : t1 < t2 := by
    refine lt_of_le_of_ne ht2.1.1 fun e => ?_
    have h2 : m - ε ≤ (σ t2).re := ht2.2.2.2
    have h3 : (σ t1).re ≤ ε := ht1.2.2
    rw [← e] at h2
    linarith
  set u1 := (σ t1).re with hu1
  set u2 := (σ t2).re with hu2
  have h01 : 0 ≤ t1 := ht1.1.1
  have h21 : t2 ≤ 1 := ht2.1.2
  have hu1' : 0 < u1 := (hσS t1 ht1.1).2.1
  have hu1e : u1 ≤ ε := ht1.2.2
  have hu2' : u2 < m := (hσS t2 ht2.2.1).2.2
  have hu2e : m - ε ≤ u2 := ht2.2.2.2
  have hσt1 : σ t1 = P u1 y0 := by rw [← P_eta (σ t1), ht1.2.1]
  have hσt2 : σ t2 = P u2 y1 := by rw [← P_eta (σ t2), ht2.2.2.1]
  set g1 : ℝ → ℂ := fun s => P (3 * s * u1) y0 with hg1
  set g2 : ℝ → ℂ := fun s => σ (t1 + (3 * s - 1) * (t2 - t1)) with hg2
  set g3 : ℝ → ℂ := fun s => P (u2 + (3 * s - 2) * (m - u2)) y1 with hg3
  set f : ℝ → ℂ := fun s => if s ≤ 1 / 3 then g1 s else if s ≤ 2 / 3 then g2 s else g3 s with hf
  have f1 : ∀ s, s ≤ 1 / 3 → f s = g1 s := fun s h => by simp only [hf, if_pos h]
  have f2 : ∀ s, 1 / 3 < s → s ≤ 2 / 3 → f s = g2 s := fun s h h' => by
    simp only [hf, if_neg (not_le.2 h), if_pos h']
  have f3 : ∀ s, 2 / 3 < s → f s = g3 s := fun s h => by
    have h' : ¬s ≤ 1 / 3 := not_le.2 (lt_trans (by norm_num) h)
    simp only [hf, if_neg h', if_neg (not_le.2 h)]
  have param : ∀ s, 1 / 3 ≤ s → s ≤ 2 / 3 →
      t1 + (3 * s - 1) * (t2 - t1) ∈ Icc t1 t2 := by
    intro s h h'
    have a : 0 ≤ (3 * s - 1) * (t2 - t1) := mul_nonneg (by linarith) (by linarith)
    have b : (3 * s - 1) * (t2 - t1) ≤ 1 * (t2 - t1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    constructor <;> linarith
  have h12 : g1 (1 / 3) = g2 (1 / 3) := by
    have e : t1 + (3 * (1 / 3 : ℝ) - 1) * (t2 - t1) = t1 := by ring
    have e' : 3 * (1 / 3 : ℝ) * u1 = u1 := by ring
    simp only [hg1, hg2, e, e', hσt1]
  have h23 : g2 (2 / 3) = g3 (2 / 3) := by
    have e : t1 + (3 * (2 / 3 : ℝ) - 1) * (t2 - t1) = t2 := by ring
    have e' : u2 + (3 * (2 / 3 : ℝ) - 2) * (m - u2) = u2 := by ring
    simp only [hg2, hg3, e, e', hσt2]
  have hc1 : ContinuousOn f (Icc 0 (1 / 3)) :=
    (continuous_P (by fun_prop) continuous_const).continuousOn.congr fun s hs => f1 s hs.2
  have hc2 : ContinuousOn f (Icc (1 / 3) (2 / 3)) := by
    have : ContinuousOn g2 (Icc (1 / 3) (2 / 3)) := by
      refine hσc.comp (by fun_prop) fun s hs => ?_
      have := param s hs.1 hs.2
      exact ⟨h01.trans this.1, this.2.trans h21⟩
    refine this.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.1 with e | h
    · rw [← e, f1 _ le_rfl, h12]
    · exact f2 s h hs.2
  have hc3 : ContinuousOn f (Icc (2 / 3) 1) := by
    refine (continuous_P (f := fun s => u2 + (3 * s - 2) * (m - u2)) (g := fun _ => y1)
      (by fun_prop) continuous_const).continuousOn.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.1 with e | h
    · rw [← e, f2 _ (by norm_num) le_rfl, h23]
    · exact f3 s h
  have hfc : ContinuousOn f unitInterval := by
    have h := (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).union_of_isClosed hc3
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  -- the three pieces
  have r1 : ∀ s, 0 ≤ s → s ≤ 1 / 3 → 3 * s * u1 ∈ Icc 0 u1 := by
    intro s h h'
    refine ⟨by positivity, ?_⟩
    have : 3 * s * u1 ≤ 1 * u1 := mul_le_mul_of_nonneg_right (by linarith) hu1'.le
    linarith
  have r3 : ∀ s, 2 / 3 < s → s ≤ 1 → u2 + (3 * s - 2) * (m - u2) ∈ Ioc u2 m := by
    intro s h h'
    have a : 0 < (3 * s - 2) * (m - u2) := mul_pos (by linarith) (by linarith)
    have b : (3 * s - 2) * (m - u2) ≤ 1 * (m - u2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    constructor <;> linarith
  have mid : ∀ s, 1 / 3 < s → s ≤ 2 / 3 → ∃ r ∈ Ioc t1 t2,
      r = t1 + (3 * s - 1) * (t2 - t1) ∧ f s = σ r ∧ r ∈ Icc (0 : ℝ) 1 := by
    intro s h h'
    have p := param s h.le h'
    have q : 0 < (3 * s - 1) * (t2 - t1) := mul_pos (by linarith) (by linarith)
    exact ⟨_, ⟨by linarith, p.2⟩, rfl, f2 s h h', h01.trans p.1, p.2.trans h21⟩
  have x12 : ∀ s s', 0 ≤ s → s ≤ 1 / 3 → 1 / 3 < s' → s' ≤ 2 / 3 → f s ≠ f s' := by
    intro s s' h0 h1 h2 h3 e
    obtain ⟨r, hr, -, hfr, hrI⟩ := mid s' h2 h3
    rw [f1 s h1, hfr] at e
    have hrA : r ∈ A := by
      refine ⟨hrI, ?_, ?_⟩
      · rw [← e]; exact P_im _ _
      · rw [← e]; simp only [hg1, P_re]; exact (r1 s h0 h1).2.trans hu1e
    exact absurd (le_csSup hAc.bddAbove hrA) (not_le.2 hr.1)
  have x23 : ∀ s s', 1 / 3 < s → s ≤ 2 / 3 → 2 / 3 < s' → s' ≤ 1 → f s ≠ f s' := by
    intro s s' h0 h1 h2 h3 e
    obtain ⟨r, hr, -, hfr, hrI⟩ := mid s h0 h1
    rw [hfr, f3 s' h2] at e
    have x := r3 s' h2 h3
    have hre : (σ r).re = u2 + (3 * s' - 2) * (m - u2) := by rw [e]; exact P_re _ _
    have hrB : r ∈ B := by
      refine ⟨⟨hr.1.le, hrI.2⟩, hrI, ?_, ?_⟩
      · rw [e]; exact P_im _ _
      · rw [hre]; linarith [x.1]
    have : r = t2 := le_antisymm hr.2 (csInf_le hBc.bddBelow hrB)
    rw [this, ← hu2] at hre
    linarith [x.1]
  have x13 : ∀ s s', 0 ≤ s → s ≤ 1 / 3 → 2 / 3 < s' → s' ≤ 1 → f s ≠ f s' := by
    intro s s' h0 h1 h2 h3 e
    rw [f1 s h1, f3 s' h2] at e
    have h := congrArg Complex.re e
    simp only [hg1, hg3, P_re] at h
    linarith [(r1 s h0 h1).2, (r3 s' h2 h3).1]
  have inj : InjOn f unitInterval := by
    intro s hs s' hs' e
    rcases le_or_gt s (1 / 3) with a | a
    · rcases le_or_gt s' (1 / 3) with b | b
      · rw [f1 s a, f1 s' b] at e
        have h := congrArg Complex.re e
        simp only [hg1, P_re] at h
        have := mul_right_cancel₀ hu1'.ne' h
        linarith
      · rcases le_or_gt s' (2 / 3) with c | c
        · exact absurd e (x12 s s' hs.1 a b c)
        · exact absurd e (x13 s s' hs.1 a c hs'.2)
    · rcases le_or_gt s (2 / 3) with a2 | a2
      · rcases le_or_gt s' (1 / 3) with b | b
        · exact absurd e.symm (x12 s' s hs'.1 b a a2)
        · rcases le_or_gt s' (2 / 3) with c | c
          · obtain ⟨r, -, hr, hfr, hrI⟩ := mid s a a2
            obtain ⟨r', -, hr', hfr', hrI'⟩ := mid s' b c
            rw [hfr, hfr'] at e
            have h := hσi hrI hrI' e
            rw [hr, hr'] at h
            have := mul_right_cancel₀ (sub_ne_zero.2 hlt.ne') (add_left_cancel h)
            linarith
          · exact absurd e (x23 s s' a a2 c hs'.2)
      · rcases le_or_gt s' (1 / 3) with b | b
        · exact absurd e.symm (x13 s' s hs'.1 b a2 hs.2)
        · rcases le_or_gt s' (2 / 3) with c | c
          · exact absurd e.symm (x23 s' s b c a2 hs.2)
          · rw [f3 s a2, f3 s' c] at e
            have h := congrArg Complex.re e
            simp only [hg3, P_re] at h
            have := mul_right_cancel₀ (sub_ne_zero.2 hu2'.ne') (add_left_cancel h)
            linarith
  refine ⟨f, hfc, inj, ?_, ?_, ?_, ?_⟩
  · rw [f1 0 (by norm_num)]
    simp [hg1]
  · have e : u2 + (3 * (1 : ℝ) - 2) * (m - u2) = m := by ring
    rw [f3 1 (by norm_num)]
    simp only [hg3, e]
  · intro s hs
    rcases le_or_gt s (1 / 3) with a | a
    · rw [f1 s a]
      have x := r1 s hs.1 a
      exact hL _ ⟨x.1, x.2.trans hu1e⟩
    · rcases le_or_gt s (2 / 3) with b | b
      · obtain ⟨r, -, -, hfr, hrI⟩ := mid s a b
        rw [hfr]
        exact (hσS r hrI).1
      · rw [f3 s b]
        have x := r3 s b hs.2
        exact hR _ ⟨hu2e.trans x.1.le, x.2⟩
  · intro s hs
    rcases le_or_gt s (1 / 3) with a | a
    · rw [f1 s a]
      simp only [hg1, P_re]
      have x := r1 s hs.1.le a
      refine ⟨mul_pos (mul_pos (by norm_num) hs.1) hu1', ?_⟩
      linarith [x.2]
    · rcases le_or_gt s (2 / 3) with b | b
      · obtain ⟨r, -, -, hfr, hrI⟩ := mid s a b
        rw [hfr]
        exact (hσS r hrI).2
      · rw [f3 s b]
        simp only [hg3, P_re]
        have x := r3 s b hs.2.le
        have y : (3 * s - 2) * (m - u2) < 1 * (m - u2) :=
          mul_lt_mul_of_pos_right (by linarith [hs.2]) (by linarith)
        exact ⟨by linarith [x.1], by linarith⟩

/-- The planar lemma of 77.4. `F` and `G` are disjoint closed sets which are half strips beyond the
two boundary lines of the strip. If each of them alone leaves a point of the left window joined to a
point of the right window, then a simple arc crosses the open strip between these windows and misses
both. -/
theorem arcBetween (m : ℝ) (hm : 0 < m) (F G : Set ℂ) (hFc : IsClosed F) (hGc : IsClosed G)
    (hFG : Disjoint F G) (a0 a1 c0 c1 : ℝ)
    (hF0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ a0))
    (hF1 : ∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ a1))
    (hG0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ c0 ≤ z.im))
    (hG1 : ∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ c1 ≤ z.im))
    (y0 : ℝ) (hy0 : y0 ∈ Ioo a0 c0) (y1 : ℝ) (hy1 : y1 ∈ Ioo a1 c1)
    (h1 : JoinedIn Fᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I)
      (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I))
    (h2 : JoinedIn Gᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I)
      (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)) :
    ∃ s : Curve, s.Simple ∧ s.start = pt ((y0 : ℂ) * Complex.I) ∧
      s.finish = pt ((m : ℂ) + (y1 : ℂ) * Complex.I) ∧
      s.openTrace ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} ∧ ∀ z : ℂ, pt z ∈ s.trace → z ∉ F ∪ G := by
  change JoinedIn Fᶜ (P (-1) y0) (P (m + 1) y1) at h1
  change JoinedIn Gᶜ (P (-1) y0) (P (m + 1) y1) at h2
  set O : Set ℂ := (F ∪ G)ᶜ with hO
  have hOo : IsOpen O := (hFc.union hGc).isOpen_compl
  have win0 : ∀ y ∈ Ioo a0 c0, ∀ x ≤ (0 : ℝ), P x y ∈ O := by
    intro y hy x hx h
    have h' : (P x y).re ≤ 0 := by rwa [P_re]
    rcases h with h | h
    · rw [hF0 _ h', P_im] at h; exact absurd h (not_le.2 hy.1)
    · rw [hG0 _ h', P_im] at h; exact absurd h (not_le.2 hy.2)
  have win1 : ∀ y ∈ Ioo a1 c1, ∀ x, m ≤ x → P x y ∈ O := by
    intro y hy x hx h
    have h' : m ≤ (P x y).re := by rwa [P_re]
    rcases h with h | h
    · rw [hF1 _ h', P_im] at h; exact absurd h (not_le.2 hy.1)
    · rw [hG1 _ h', P_im] at h; exact absurd h (not_le.2 hy.2)
  -- a far point of the left window, off the two given paths
  have hJ : JoinedIn O (P (-1) y0) (P (m + 1) y1) := by
    obtain ⟨γ1, hγ1⟩ := h1
    obtain ⟨γ2, hγ2⟩ := h2
    obtain ⟨C, hC⟩ := ((isCompact_range γ1.continuous).union
      (isCompact_range γ2.continuous)).isBounded.exists_norm_le
    set R := |C| + 1 with hR
    have hRpos : 0 < R := by positivity
    set w := P (-R) y0 with hw
    have hwre : w.re ≤ 0 := by rw [hw, P_re]; linarith
    have hwF : w ∉ F := by
      rw [hF0 w hwre, hw, P_im]; exact not_le.2 hy0.1
    have hwG : w ∉ G := by
      rw [hG0 w hwre, hw, P_im]; exact not_le.2 hy0.2
    have hfar : w ∉ range γ1 ∪ range γ2 := by
      intro h
      have h3 := (Complex.abs_re_le_norm w).trans (hC w h)
      rw [hw, P_re, abs_neg, abs_of_pos hRpos] at h3
      linarith [le_abs_self C]
    refine joinedIn_compl_union hFc hGc hFG hwF hwG ⟨γ1, fun t h => ?_⟩ ⟨γ2, fun t h => ?_⟩
    · rcases h with h | h
      · exact hγ1 t h
      · exact hfar (Or.inl ⟨t, h⟩)
    · rcases h with h | h
      · exact hγ2 t h
      · exact hfar (Or.inr ⟨t, h⟩)
  have hJ' : JoinedIn O (P 0 y0) (P m y1) := by
    have a : JoinedIn O (P 0 y0) (P (-1) y0) := by
      refine join_segment (f := fun x => P x y0) (continuous_P continuous_id continuous_const)
        fun x hx => win0 y0 hy0 x ?_
      rw [uIcc_of_ge (by norm_num)] at hx
      exact hx.2
    have b : JoinedIn O (P (m + 1) y1) (P m y1) := by
      refine join_segment (f := fun x => P x y1) (continuous_P continuous_id continuous_const)
        fun x hx => win1 y1 hy1 x ?_
      rw [uIcc_of_ge (by linarith)] at hx
      exact hx.1
    exact (a.trans hJ).trans b
  obtain ⟨γ, hγ⟩ := hJ'
  set g : ℝ → ℂ := fun t => γ.extend t with hg
  have hgc : Continuous g := γ.continuous_extend
  have hgO : ∀ t, g t ∈ O := by
    intro t
    have : g t ∈ range γ := by rw [← γ.extend_range]; exact mem_range_self t
    obtain ⟨s, hs⟩ := this
    rw [← hs]; exact hγ s
  obtain ⟨ta, tb, hta0, hab, htb1, hpre, hqre, hin⟩ := crossing_times hgc hm
    (by simp only [hg, γ.extend_zero, P_re, le_refl]) (by simp only [hg, γ.extend_one, P_re, le_refl])
  set p := g ta with hp
  set q := g tb with hq
  have hpw : p.im ∈ Ioo a0 c0 := by
    have hpO : p ∈ O := hgO ta
    refine ⟨lt_of_not_ge fun h => hpO (Or.inl ((hF0 p hpre.le).2 h)),
      lt_of_not_ge fun h => hpO (Or.inr ((hG0 p hpre.le).2 h))⟩
  have hqw : q.im ∈ Ioo a1 c1 := by
    have hqO : q ∈ O := hgO tb
    refine ⟨lt_of_not_ge fun h => hqO (Or.inl ((hF1 q hqre.ge).2 h)),
      lt_of_not_ge fun h => hqO (Or.inr ((hG1 q hqre.ge).2 h))⟩
  have hsub0 : uIcc y0 p.im ⊆ Ioo a0 c0 := ordConnected_Ioo.uIcc_subset hy0 hpw
  have hsub1 : uIcc y1 q.im ⊆ Ioo a1 c1 := ordConnected_Ioo.uIcc_subset hy1 hqw
  -- the two end segments on the boundary lines, thickened inside `O`
  set K : Set ℂ := (fun y => P 0 y) '' uIcc y0 p.im ∪ (fun y => P m y) '' uIcc y1 q.im with hK
  have hKc : IsCompact K :=
    (isCompact_uIcc.image (continuous_P continuous_const continuous_id)).union
      (isCompact_uIcc.image (continuous_P continuous_const continuous_id))
  have hKO : K ⊆ O := by
    rintro z (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact win0 y (hsub0 hy) 0 le_rfl
    · exact win1 y (hsub1 hy) m le_rfl
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_cthickening_subset_open hOo hKO
  have thick : ∀ z w : ℂ, w ∈ K → dist z w ≤ δ → z ∈ O := fun z w hw h =>
    hδK (mem_cthickening_of_dist_le z w δ K hw h)
  set ε := min (δ / 2) (m / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεm : 2 * ε < m := by
    have := min_le_right (δ / 2) (m / 4)
    rw [← hεdef] at this; linarith
  set S : Set ℂ := O ∩ {z | z.re ∈ Ioo 0 m} with hS
  have hSo : IsOpen S := hOo.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have nearL : ∀ y ∈ uIcc y0 p.im, ∀ x ∈ Icc 0 ε, P x y ∈ O := by
    intro y hy x hx
    refine thick _ (P 0 y) (Or.inl ⟨y, hy, rfl⟩) ?_
    rw [dist_P_x, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans hεδ.le
  have nearR : ∀ y ∈ uIcc y1 q.im, ∀ x ∈ Icc (m - ε) m, P x y ∈ O := by
    intro y hy x hx
    refine thick _ (P m y) (Or.inr ⟨y, hy, rfl⟩) ?_
    rw [dist_P_x, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
    linarith [hx.1]
  -- join the two points inside the open strip
  have ball : ∀ c : ℂ, c ∈ K → ∀ z w : ℂ, dist z c < δ → z.re ∈ Ioo 0 m → dist w c < δ →
      w.re ∈ Ioo 0 m → JoinedIn S z w := by
    intro c hc z w hz hzre hw hwre
    have hconv : Convex ℝ (Metric.ball c δ ∩ {u : ℂ | u.re ∈ Ioo 0 m}) :=
      (convex_ball c δ).inter ((convex_Ioo 0 m).linear_preimage Complex.reLm)
    have h := (hconv.isPathConnected ⟨z, hz, hzre⟩).joinedIn z ⟨hz, hzre⟩ w ⟨hw, hwre⟩
    exact h.mono fun u hu => ⟨thick u c hc (le_of_lt hu.1), hu.2⟩
  have near : ∀ t0 ∈ Icc ta tb, ∃ t ∈ Ioo ta tb, dist (g t) (g t0) < δ := by
    intro t0 ht0
    have h1 : t0 ∈ closure (Ioo ta tb) := by rwa [closure_Ioo hab.ne]
    obtain ⟨t, ht, h⟩ := Metric.mem_closure_iff.1
      (image_closure_subset_closure_image hgc (mem_image_of_mem g h1)) δ hδ
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, hs, by rwa [dist_comm]⟩
  have hεre : ε ∈ Ioo 0 m := ⟨hε, by linarith⟩
  have hmre : m - ε ∈ Ioo 0 m := ⟨by linarith, by linarith⟩
  have left : ∃ t ∈ Ioo ta tb, JoinedIn S (P ε y0) (g t) := by
    obtain ⟨t, ht, hd⟩ := near ta ⟨le_rfl, hab.le⟩
    have a : JoinedIn S (P ε y0) (P ε p.im) := by
      refine join_segment (f := fun y => P ε y) (continuous_P continuous_const continuous_id)
        fun y hy => ⟨nearL y hy ε ⟨hε.le, le_rfl⟩, ?_⟩
      show (P ε y).re ∈ Ioo 0 m
      rwa [P_re]
    have hpK : p ∈ K := by
      refine Or.inl ⟨p.im, right_mem_uIcc, ?_⟩
      show P 0 p.im = p
      rw [← hpre, P_eta]
    refine ⟨t, ht, a.trans (ball p hpK _ _ ?_ (by rwa [P_re]) hd (hin t ht))⟩
    have e : p = P 0 p.im := by rw [← hpre, P_eta]
    have h : dist (P ε p.im) p = dist (P ε p.im) (P 0 p.im) := by rw [← e]
    rw [h, dist_P_x, sub_zero, abs_of_pos hε]
    exact hεδ
  have right : ∃ t ∈ Ioo ta tb, JoinedIn S (g t) (P (m - ε) y1) := by
    obtain ⟨t, ht, hd⟩ := near tb ⟨hab.le, le_rfl⟩
    have a : JoinedIn S (P (m - ε) q.im) (P (m - ε) y1) := by
      refine join_segment (f := fun y => P (m - ε) y) (continuous_P continuous_const continuous_id)
        fun y hy => ?_
      have hy' : y ∈ uIcc y1 q.im := by rwa [uIcc_comm]
      refine ⟨nearR y hy' (m - ε) ⟨le_rfl, by linarith⟩, ?_⟩
      show (P (m - ε) y).re ∈ Ioo 0 m
      rwa [P_re]
    have e : q = P m q.im := by rw [← hqre, P_eta]
    have hqK : q ∈ K := Or.inr ⟨q.im, right_mem_uIcc, e.symm⟩
    refine ⟨t, ht, (ball q hqK _ _ hd (hin t ht) ?_ (by rwa [P_re])).trans a⟩
    have h : dist (P (m - ε) q.im) q = dist (P (m - ε) q.im) (P m q.im) := by rw [← e]
    rw [h, dist_P_x, abs_sub_comm, sub_sub_cancel, abs_of_pos hε]
    exact hεδ
  have hjoin : JoinedIn S (P ε y0) (P (m - ε) y1) := by
    obtain ⟨t, ht, a⟩ := left
    obtain ⟨t', ht', b⟩ := right
    refine a.trans (JoinedIn.trans ?_ b)
    refine join_segment hgc fun s hs => ⟨hgO s, hin s ?_⟩
    exact ordConnected_Ioo.uIcc_subset ht ht' hs
  -- a simple arc in the component
  have haS : P ε y0 ∈ S := hjoin.source_mem
  have hbW : P (m - ε) y1 ∈ connectedComponentIn S (P ε y0) := by
    obtain ⟨γ', hγ'⟩ := hjoin
    refine (isPreconnected_range γ'.continuous).subset_connectedComponentIn
      ⟨0, γ'.source⟩ (range_subset_iff.2 hγ') ⟨1, γ'.target⟩
  have hne : P ε y0 ≠ P (m - ε) y1 := by
    intro h
    have := congrArg Complex.re h
    rw [P_re, P_re] at this
    linarith
  obtain ⟨σ, hσ, hσW⟩ := N27_3.exists_arc_in_open hSo.connectedComponentIn
    isPreconnected_connectedComponentIn (mem_connectedComponentIn haS) hbW hne
  obtain ⟨f, hfc, hfi, hf0, hf1, hfO, hfre⟩ := complete_arc (O := O) hε hεm
    (nearL y0 left_mem_uIcc) (nearR y1 left_mem_uIcc) hσ fun t ht => by
      have h := connectedComponentIn_subset S _ (hσW (mem_image_of_mem σ ht))
      exact ⟨h.1, h.2⟩
  have hFc' : ContinuousOn (fun s => pt (f s)) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn hfc
  have hFi : InjOn (fun s => pt (f s)) unitInterval := fun a ha b hb h =>
    hfi ha hb (OnePoint.coe_injective h)
  set c := Curve.ofFun fun s => pt (f s) with hc
  have hsimple : c.Simple := N77_4Narrow.simple_ofFun hFc' hFi
  have hstart : c.start = pt (f 0) := by
    show (Curve.ofRaw _).start = pt (f 0)
    rw [N4_3Rep.start_ofRaw]
    exact Lib.N1_2.ofFun_spec hFc' 0
  have hfin : c.finish = pt (f 1) := N77_4Narrow.finish_ofFun hFc'
  have htr : c.trace = (fun s => pt (f s)) '' unitInterval := N30_2Trace.trace_ofFun hFc'
  refine ⟨c, hsimple, ?_, ?_, ?_, ?_⟩
  · rw [hstart, hf0]
    simp [P]
  · rw [hfin, hf1]
    rfl
  · rintro z ⟨τ, hτ, rfl⟩
    have hτI : τ ∈ unitInterval := Ioo_subset_Icc_self hτ
    have hmem : c.run τ ∈ c.trace := mem_image_of_mem _ hτI
    rw [htr] at hmem
    obtain ⟨s, hs, e⟩ := hmem
    have s0 : s ≠ 0 := by
      rintro rfl
      have : c.run τ = c.run 0 := by rw [← e]; exact hstart.symm
      exact hτ.1.ne' (hsimple hτI ⟨le_rfl, zero_le_one⟩ this)
    have s1 : s ≠ 1 := by
      rintro rfl
      have : c.run τ = c.run 1 := by rw [← e]; exact hfin.symm
      exact hτ.2.ne (hsimple hτI ⟨zero_le_one, le_rfl⟩ this)
    exact ⟨f s, hfre s ⟨lt_of_le_of_ne hs.1 (Ne.symm s0), lt_of_le_of_ne hs.2 s1⟩, e⟩
  · intro z hz
    rw [htr] at hz
    obtain ⟨s, hs, e⟩ := hz
    rw [← OnePoint.coe_injective e]
    exact hfO s hs


end IGBlueprint.Lib.N77_4Between
