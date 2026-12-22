import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N30_1JordanChart
import IGBlueprint.Lib.N30_1DiskCrosscut

/-! # Simple accesses to a point of a proper line from the two ends of the diamond. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1
open InteractingSLE.Foundations.ThetaCurve (arc arcInt IsArcFrom)

namespace IGBlueprint.Lib.N29_5

variable {f : ℝ → ℂ}

/-- The lower edges of the diamond. -/
def lowerEdge (t : ℝ) : ℂ := ⟨2 * t - 1, -(1 - |2 * t - 1|)⟩

theorem isArcFrom_lowerEdge : IsArcFrom lowerEdge (-1) 1 := by
  have e : lowerEdge = fun t : ℝ => ((2 * t - 1 : ℝ) : ℂ) + ((-(1 - |2 * t - 1|) : ℝ) : ℂ) * I := by
    funext t
    refine Complex.ext ?_ ?_ <;> simp [lowerEdge]
  refine ⟨?_, fun s _ t _ h => ?_, ?_, ?_⟩
  · have h1 : Continuous fun t : ℝ => 2 * t - 1 := by fun_prop
    rw [e]
    exact ((continuous_ofReal.comp h1).add
      ((continuous_ofReal.comp (continuous_const.sub h1.abs).neg).mul continuous_const)).continuousOn
  · have := congrArg Complex.re h
    simp only [lowerEdge] at this
    linarith
  · refine Complex.ext ?_ ?_ <;> norm_num [lowerEdge]
  · refine Complex.ext ?_ ?_ <;> norm_num [lowerEdge]

theorem isArcFrom_phi (hf : ProperLine f) : IsArcFrom (phi f) (-1) 1 :=
  ⟨(continuous_phi hf).continuousOn, injOn_phi hf, phi_zero f, phi_one f⟩

theorem lowerEdge_notMem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : lowerEdge t ∉ diamond := fun h => by
  have h' : |2 * t - 1| + |-(1 - |2 * t - 1|)| < 1 := h
  have h1 : |2 * t - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - |2 * t - 1|)] at h'
  linarith

theorem jordan_lower (hf : ProperLine f) :
    LQGMetric.JordanMap.IsJordanCurve (arc (phi f) ∪ arc lowerEdge) := by
  refine InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union (isArcFrom_phi hf)
    isArcFrom_lowerEdge ?_
  rintro w ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
  rcases phi_cases f hs with ⟨-, p⟩ | ⟨-, p⟩ | ⟨-, p⟩
  · exact Or.inl p
  · exact Or.inr p
  · rw [p] at h
    exact absurd (h ▸ dia_mem _) (lowerEdge_notMem ht)

/-- Points far below a proper line are in its lower side. -/
theorem exists_low (hf : ProperLine f) (A B : ℝ) :
    ∃ H : ℝ, (∀ z : ℂ, z.re ∈ Icc A B → z.im < -H → z ∈ downSet f) ∧
      (∀ z : ℂ, z.re ∈ Icc A B → H < z.im → z ∈ upSet f) := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound A B
  refine ⟨H, fun z hz h => ?_, fun z hz h => ?_⟩
  · refine hf.mem_downSet_of_ray fun t ht ⟨u, hu⟩ => ?_
    have hr : (f u).re = z.re := by rw [hu]; simp
    have hi : (f u).im = z.im - t := by rw [hu]; simp
    have := (abs_lt.1 (hH u (hr ▸ hz))).1
    linarith
  · refine hf.mem_upSet_of_ray fun t ht ⟨u, hu⟩ => ?_
    have hr : (f u).re = z.re := by rw [hu]; simp
    have hi : (f u).im = z.im + t := by rw [hu]; simp
    have := (abs_lt.1 (hH u (hr ▸ hz))).2
    linarith

theorem tendsto_dia_low (X : ℝ) : Tendsto (fun M : ℝ => dia ⟨X, M⟩) atBot
    (𝓝 ⟨squeeze X, -(1 - |squeeze X|)⟩) := by
  have e : (fun M : ℝ => dia ⟨X, M⟩) = fun M => (squeeze X : ℂ) +
      (((1 - |squeeze X|) * squeeze M : ℝ) : ℂ) * I := by
    funext M
    refine Complex.ext ?_ ?_ <;> simp [dia]
  have e' : (⟨squeeze X, -(1 - |squeeze X|)⟩ : ℂ) = (squeeze X : ℂ) +
      (((1 - |squeeze X|) * (-1) : ℝ) : ℂ) * I := by
    refine Complex.ext ?_ ?_ <;> simp
  rw [e, e']
  exact tendsto_const_nhds.add (((continuous_ofReal.tendsto _).comp
    (tendsto_squeeze_atBot.const_mul _)).mul tendsto_const_nhds)

theorem frontier_lower (hf : ProperLine f) :
    frontier (dia '' downSet f) = arc (phi f) ∪ arc lowerEdge := by
  obtain ⟨hU, hD, hdisj, hcov, -, hDc, -, -, hcl⟩ := hf.sides'
  have hopen : IsOpen (dia '' downSet f) := isOpen_image_dia hD
  have hsub : dia '' downSet f ⊆ diamond := by
    rintro w ⟨z, -, rfl⟩
    exact dia_mem z
  have hfc : IsClosed (frontier (dia '' downSet f)) := isClosed_frontier
  have hclos : ∀ {g : ℝ → ℂ}, ContinuousOn g (Icc 0 1) → g '' Ioo 0 1 ⊆ frontier (dia '' downSet f) →
      arc g ⊆ frontier (dia '' downSet f) := by
    intro g hg h
    have h1 : ContinuousOn g (closure (Ioo (0 : ℝ) 1)) := by rwa [closure_Ioo (zero_ne_one' ℝ)]
    have h2 := h1.image_closure
    rw [closure_Ioo (zero_ne_one' ℝ)] at h2
    exact h2.trans (closure_minimal h hfc)
  apply Subset.antisymm
  · intro w hw
    rw [hopen.frontier_eq] at hw
    obtain ⟨hwc, hwn⟩ := hw
    have hbox : |w.re| + |w.im| ≤ 1 := by
      have hc : IsClosed {w : ℂ | |w.re| + |w.im| ≤ 1} :=
        isClosed_le (continuous_re.abs.add continuous_im.abs) continuous_const
      have hsub' : dia '' downSet f ⊆ {w : ℂ | |w.re| + |w.im| ≤ 1} := fun v hv =>
        show |v.re| + |v.im| ≤ 1 from le_of_lt (show |v.re| + |v.im| < 1 from hsub hv)
      exact closure_minimal hsub' hc hwc
    by_cases hwd : w ∈ diamond
    · left
      have hat : ContinuousAt diaInv w :=
        continuousOn_diaInv.continuousAt (isOpen_diamond.mem_nhds hwd)
      have h1 : diaInv w ∈ closure (diaInv '' (dia '' downSet f)) :=
        hat.continuousWithinAt.mem_closure_image hwc
      have e : diaInv '' (dia '' downSet f) = downSet f := by
        rw [image_image]
        simp only [diaInv_dia, image_id']
      rw [e] at h1
      have h2 : diaInv w ∉ downSet f := fun h => hwn ⟨_, h, dia_diaInv hwd⟩
      have h3 : diaInv w ∈ range f := by
        by_contra h
        have h4 : diaInv w ∈ upSet f ∪ downSet f := by rw [hcov]; exact h
        rcases h4 with h4 | h4
        · exact (hdisj.closure_right hU).le_bot ⟨h4, h1⟩
        · exact h2 h4
      obtain ⟨t, ht⟩ := h3
      refine ⟨logistic t, Ioo_subset_Icc_self (logistic_mem t), ?_⟩
      rw [phi_logistic, ht, dia_diaInv hwd]
    · have heq : |w.re| + |w.im| = 1 := le_antisymm hbox (not_lt.1 hwd)
      rcases le_or_gt w.im 0 with hi | hi
      · right
        have hx : |w.re| ≤ 1 := by have := abs_nonneg w.im; linarith
        have hx' := abs_le.1 hx
        refine ⟨(w.re + 1) / 2, ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ?_⟩
        have e : 2 * ((w.re + 1) / 2) - 1 = w.re := by ring
        refine Complex.ext (by simp [lowerEdge, e]) ?_
        rw [abs_of_nonpos hi] at heq
        simp only [lowerEdge, e]
        linarith
      · exfalso
        rw [abs_of_pos hi] at heq
        have hx : |w.re| < 1 := by linarith
        have hx' := abs_lt.1 hx
        set r : ℝ := (1 - |w.re|) / 2 with hr
        have hr0 : 0 < r := by rw [hr]; linarith
        have hwin : ∀ x ∈ Icc (w.re - r) (w.re + r), x ∈ Ioo (-1 : ℝ) 1 := by
          intro x hx2
          have h1 := le_abs_self w.re
          have h2 := neg_abs_le w.re
          constructor <;> linarith [hx2.1, hx2.2]
        have hmono : ∀ x ∈ Icc (w.re - r) (w.re + r), ∀ y ∈ Icc (w.re - r) (w.re + r),
            x ≤ y → unsq x ≤ unsq y := by
          intro x hx2 y hy2 hxy
          rw [← strictMono_squeeze.le_iff_le, squeeze_unsq (abs_lt.2 (hwin x hx2)),
            squeeze_unsq (abs_lt.2 (hwin y hy2))]
          exact hxy
        have hA : w.re - r ∈ Icc (w.re - r) (w.re + r) := ⟨le_rfl, by linarith⟩
        have hB : w.re + r ∈ Icc (w.re - r) (w.re + r) := ⟨by linarith, le_rfl⟩
        obtain ⟨H, -, hup⟩ := exists_low hf (unsq (w.re - r)) (unsq (w.re + r))
        set N : Set ℂ := {v | |v.re - w.re| < r ∧ squeeze H * (1 - |v.re|) < v.im} with hN
        have hNo : IsOpen N := by
          apply IsOpen.and
          · exact isOpen_lt (continuous_re.sub continuous_const).abs continuous_const
          · exact isOpen_lt (continuous_const.mul (continuous_const.sub continuous_re.abs))
              continuous_im
        have hwN : w ∈ N := by
          refine ⟨by simpa using hr0, ?_⟩
          have h1 := (abs_lt.1 (abs_squeeze_lt H)).2
          have h2 : 0 < 1 - |w.re| := by linarith
          have h3 : w.im = 1 - |w.re| := by linarith
          rw [h3]
          nlinarith
        obtain ⟨v, hvN, ζ, hζ, rfl⟩ := mem_closure_iff.1 hwc N hNo hwN
        have h1 : |squeeze ζ.re - w.re| < r := hvN.1
        have h2 : squeeze H * (1 - |squeeze ζ.re|) < (1 - |squeeze ζ.re|) * squeeze ζ.im := hvN.2
        have h3 : 0 < 1 - |squeeze ζ.re| := by linarith [abs_squeeze_lt ζ.re]
        have h4 : H < ζ.im := by
          rw [← strictMono_squeeze.lt_iff_lt]
          rw [mul_comm] at h2
          exact lt_of_mul_lt_mul_left h2 h3.le
        have h5 : squeeze ζ.re ∈ Icc (w.re - r) (w.re + r) := by
          have := abs_lt.1 h1
          exact ⟨by linarith, by linarith⟩
        have h6 : ζ.re ∈ Icc (unsq (w.re - r)) (unsq (w.re + r)) := by
          rw [← unsq_squeeze ζ.re]
          exact ⟨hmono _ hA _ h5 h5.1, hmono _ h5 _ hB h5.2⟩
        exact hdisj.le_bot ⟨hup ζ h6 h4, hζ⟩
  · refine union_subset (hclos (continuous_phi hf).continuousOn ?_)
      (hclos isArcFrom_lowerEdge.1 ?_)
    · rintro w ⟨u, hu, rfl⟩
      rw [phi_of_mem f hu, hopen.frontier_eq]
      refine ⟨image_closure_subset_closure_image continuous_dia
        (mem_image_of_mem dia (hcl (mem_range_self _)).2), ?_⟩
      rintro ⟨z, hz, h⟩
      rw [dia_injective h] at hz
      have : f (logit u) ∈ upSet f ∪ downSet f := Or.inr hz
      rw [hcov] at this
      exact this (mem_range_self _)
    · rintro w ⟨t, ht, rfl⟩
      rw [hopen.frontier_eq]
      refine ⟨?_, fun h => lowerEdge_notMem (Ioo_subset_Icc_self ht) (hsub h)⟩
      set x : ℝ := 2 * t - 1 with hx
      have hx1 : |x| < 1 := by
        rw [abs_lt]; constructor <;> rw [hx] <;> linarith [ht.1, ht.2]
      have hX : squeeze (unsq x) = x := squeeze_unsq hx1
      have hlim := tendsto_dia_low (unsq x)
      rw [hX] at hlim
      have e : lowerEdge t = ⟨x, -(1 - |x|)⟩ := rfl
      rw [e]
      obtain ⟨H, hlow, -⟩ := exists_low hf (unsq x) (unsq x)
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [eventually_lt_atBot (-H)] with M hM
      exact mem_image_of_mem dia (hlow ⟨unsq x, M⟩ ⟨le_rfl, le_rfl⟩ hM)

/-- A simple access from the bottom vertex to a point of the line, inside the lower side. -/
theorem exists_lower_access (hf : ProperLine f) (s : ℝ) :
    ∃ w : ℝ → ℂ, IsArcFrom w (dia (f s)) (-I) ∧ arcInt w ⊆ dia '' downSet f := by
  obtain ⟨-, hD, -, -, -, hDc, -, ⟨Y, hY⟩, -⟩ := hf.sides'
  have hopen : IsOpen (dia '' downSet f) := isOpen_image_dia hD
  have hsub : dia '' downSet f ⊆ closedBall 0 1 := by
    rintro w ⟨z, -, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_diamond (dia_mem z)
  have hbound : Bornology.IsBounded (dia '' downSet f) := isBounded_closedBall.subset hsub
  have hconn : IsConnected (dia '' downSet f) :=
    ⟨⟨_, mem_image_of_mem dia (hY Y le_rfl)⟩, hDc.image _ continuous_dia.continuousOn⟩
  have hfr := frontier_lower hf
  obtain ⟨G, hG⟩ := N30_1JordanChart.exists_extended_of_jordan_frontier (jordan_lower hf)
    hopen hconn hbound hfr
  have hp : dia (f s) ∈ frontier (dia '' downSet f) := by
    rw [hfr]
    exact Or.inl ⟨logistic s, Ioo_subset_Icc_self (logistic_mem s), phi_logistic f s⟩
  have hq : -I ∈ frontier (dia '' downSet f) := by
    rw [hfr]
    refine Or.inr ⟨1 / 2, by norm_num, ?_⟩
    refine Complex.ext ?_ ?_ <;> norm_num [lowerEdge]
  have hpq : dia (f s) ≠ -I := fun h => by
    have h1 : |(dia (f s)).re| + |(dia (f s)).im| < 1 := dia_mem (f s)
    rw [h] at h1
    norm_num at h1
  exact N30_1DiskCrosscut.exists_crosscut_of_extended hG hopen hbound.isCompact_closure hp hq hpq

theorem upSet_of_downSet_conj {z : ℂ} (h : z ∈ downSet fun t => (starRingEnd ℂ) (f t)) :
    (starRingEnd ℂ) z ∈ upSet f := by
  show ∀ᶠ y : ℝ in atTop, (starRingEnd ℂ) z ∈ connectedComponentIn (range f)ᶜ (y * I)
  filter_upwards [tendsto_neg_atTop_atBot.eventually h] with y hy
  set g : ℝ → ℂ := fun t => (starRingEnd ℂ) (f t) with hg
  set C := connectedComponentIn (range g)ᶜ (((-y : ℝ) : ℂ) * I) with hC
  have hbase : (((-y : ℝ) : ℂ) * I) ∈ (range g)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
  have hsub : (starRingEnd ℂ) '' C ⊆ (range f)ᶜ := by
    rintro w ⟨v, hv, rfl⟩ ⟨t, ht⟩
    refine connectedComponentIn_subset _ _ hv ⟨t, ?_⟩
    simp only [hg, ht, Complex.conj_conj]
  have hpre : IsPreconnected ((starRingEnd ℂ) '' C) :=
    isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn
  have hmem : (y : ℂ) * I ∈ (starRingEnd ℂ) '' C := by
    refine ⟨_, mem_connectedComponentIn hbase, ?_⟩
    simp
  exact hpre.subset_connectedComponentIn hmem hsub (mem_image_of_mem _ hy)

theorem properLine_conj (hf : ProperLine f) : ProperLine fun t => (starRingEnd ℂ) (f t) := by
  refine ⟨Complex.continuous_conj.comp hf.cont, fun a b h => ?_, ?_, ?_⟩
  · exact hf.inj ((starRingEnd ℂ).injective h)
  · simpa [Function.comp_def] using hf.lo
  · simpa [Function.comp_def] using hf.hi

/-- A simple access from the top vertex to a point of the line, inside the upper side. -/
theorem exists_upper_access (hf : ProperLine f) (s : ℝ) :
    ∃ w : ℝ → ℂ, IsArcFrom w (dia (f s)) I ∧ arcInt w ⊆ dia '' upSet f := by
  obtain ⟨w, ⟨hc, hi, h0, h1⟩, hsub⟩ := exists_lower_access (properLine_conj hf) s
  refine ⟨fun t => (starRingEnd ℂ) (w t), ⟨Complex.continuous_conj.comp_continuousOn hc,
    fun a ha b hb h => hi ha hb ((starRingEnd ℂ).injective h), ?_, ?_⟩, ?_⟩
  · simp only [h0, dia_conj, Complex.conj_conj]
  · simp [h1]
  · rintro v ⟨t, ht, rfl⟩
    obtain ⟨z, hz, h⟩ := hsub ⟨t, ht, rfl⟩
    refine ⟨_, upSet_of_downSet_conj hz, ?_⟩
    rw [dia_conj, h]

end IGBlueprint.Lib.N29_5
