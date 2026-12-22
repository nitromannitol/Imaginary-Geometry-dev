import IGBlueprint.Lib.N27_3CrossDefs

/-! Node 27.3, negative gap: the incoming line leaves the receiver strictly. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem strictVisits {k : ℝ} {g : GatePair} {h : HField} {e : Side} {T s t : ℝ}
    (hor : Oriented k g h e T s t) (hd : CrossData k g h e s t)
    (F : Flattening) (hf : F.straight (g.first k h) s)
    (hs : ∀ᶠ v in 𝓝[>] t, 0 ≤ F.height e.opp (g.second k h) v) :
    ∃ᶠ v in 𝓝[>] t, 0 < F.height e.opp (g.second k h) v := by
  obtain ⟨-, -, -, hfirst, -⟩ := hor
  have hsI : s ∈ Ioo (0 : ℝ) 1 := hfirst.2.2.1.2.1.1
  have htI : t ∈ Ioo (0 : ℝ) 1 := hfirst.2.2.2.1.2.1.1
  unfold CrossData at hd
  dsimp only at hd
  generalize g.first k h = a at hd hf hs ⊢
  generalize g.second k h = b at hd hs ⊢
  obtain ⟨A, B, -, -, hfc, -, hout⟩ := hd
  intro hcon
  have hzero : ∀ᶠ v in 𝓝[>] t, (F.F (b.pos v)).im = 0 := by
    filter_upwards [hs, hcon] with v h1 h2
    have h3 : F.height e.opp b v = 0 := le_antisymm (not_lt.1 h2) h1
    unfold Flattening.height at h3
    have h4 : e.opp.sign ≠ 0 := by cases e <;> norm_num [Side.sign, Side.opp]
    have h5 := (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 h4)
    exact h5
  obtain ⟨-, h0, N, hN, hmono, hflat⟩ := hf
  obtain ⟨d, hd0, hdN⟩ : ∃ d : ℝ, 0 < d ∧ Icc (s - d) (s + d) ⊆ N ∩ Ioo 0 1 := by
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (isOpen_Ioo.mem_nhds hsI))
    refine ⟨ε / 2, by positivity, fun u hu => hεN ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlo : s - d ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
  have hmid : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have hhi : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  set r : ℝ → ℝ := fun u => (F.F (a.pos u)).re with hr
  have hrs : r s = 0 := by simp [hr, h0]
  have hr1 : r (s - d) < 0 := hrs ▸ hmono (hdN hlo).1 (hdN hmid).1 (by linarith)
  have hr2 : 0 < r (s + d) := hrs ▸ hmono (hdN hmid).1 (hdN hhi).1 (by linarith)
  have hsub : Icc (s - d) (s + d) ⊆ Ico (0 : ℝ) 1 := fun u hu =>
    Ioo_subset_Ico_self (hdN hu).2
  have hrc : ContinuousOn r (Icc (s - d) (s + d)) :=
    Complex.continuous_re.comp_continuousOn (F.F.continuous.comp_continuousOn (A.path.mono hsub))
  have hsI' := Ioo_subset_Ico_self hsI
  have htI' := Ioo_subset_Ico_self htI
  have hst : a.pos s = b.pos t := by
    rw [← A.pos s hsI', ← B.pos t htI']
    exact hfc.2.2.1
  have hbc : ContinuousAt b.pos t :=
    B.path.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds htI) Ioo_subset_Ico_self)
  have hlim : Tendsto (fun v => (F.F (b.pos v)).re) (𝓝 t) (𝓝 0) := by
    have h1 : ContinuousAt (fun v => (F.F (b.pos v)).re) t :=
      Complex.continuous_re.continuousAt.comp (F.F.continuous.continuousAt.comp hbc)
    have h2 : (F.F (b.pos t)).re = 0 := by rw [← hst, h0, Complex.zero_re]
    have h3 := h1.tendsto
    rwa [h2] at h3
  have hnear : ∀ᶠ v in 𝓝[>] t, (F.F (b.pos v)).re ∈ Ioo (r (s - d)) (r (s + d)) ∧
      (F.F (b.pos v)).im = 0 ∧ v < 1 :=
    ((hlim.mono_left nhdsWithin_le_nhds).eventually (Ioo_mem_nhds hr1 hr2)).and
      (hzero.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htI.2)))
  obtain ⟨w, htw, hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  obtain ⟨v, htv, hvw⟩ := exists_between (show t < w from htw)
  have hv1 : v < 1 := (hw ⟨htv, hvw⟩).2.2
  refine hout v ⟨htv, hv1⟩ ?_
  rintro z ⟨v', hv', rfl⟩
  obtain ⟨hre, him, hv'1⟩ := hw ⟨hv'.1, hv'.2.trans hvw⟩
  have hv'I : v' ∈ Ico (0 : ℝ) 1 := ⟨htI.1.le.trans hv'.1.le, hv'1⟩
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by linarith : s - d ≤ s + d) hrc
    (Ioo_subset_Icc_self hre)
  have huI := hsub hu
  have hpos : a.pos u = b.pos v' := by
    apply F.F.injective
    apply Complex.ext
    · exact hue
    · rw [hflat u (hdN hu).1, him]
  have heq : A.η (A.q u) = B.η (B.q v') := by rw [A.pos u huI, B.pos v' hv'I, hpos]
  have hle := (hfc.2.2.2 _ _ (A.onto.mapsTo huI).le (B.onto.mapsTo hv'I).le heq).1
  have hsu : s ≤ u := (A.mono.le_iff_le hsI' huI).1 hle
  exact ⟨u, ⟨hsu, huI.2⟩, hpos⟩

end IGBlueprint.Lib.N27_3
