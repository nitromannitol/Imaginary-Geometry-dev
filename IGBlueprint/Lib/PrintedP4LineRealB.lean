import IGBlueprint.Lib.PrintedP4LineRealA

/-!
# Every side chart of the path of a stage
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.P4LineReal

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
  IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N59_2Fin
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

variable {k : ℝ} {w : Word} {X : Stage} {g : HField} {S : Set Sample} {a : Passage} {τ : ℝ → ℝ≥0}

/-- The heights at the times at which the path is in the half-plane, from a later stage. -/
theorem banked_up (hX : Reg w X) (hS : ∀ p ∈ S, p.1.ready) (hR : ∀ p ∈ S, Reads k p.1 p.2.2)
    (h1 : (w, (X, g)) ∈ timeCarrier k S) (A : Rides a X.η X.life τ) (ha0 : a.offset = 0) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (huH : X.η (τ u) ∈ H) : Banked k g a u := by
  have hu' : u ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hu
  have hτ0 : 0 < τ u := by
    have := A.mono ⟨le_rfl, one_pos⟩ hu' hu.1
    rwa [A.zero] at this
  have n1 : X.η ⁻¹' H ∈ 𝓝 (τ u) := hX.cont.continuousAt (QuantumZipper.isOpen_H.mem_nhds huH)
  obtain ⟨a₁, c, hac, n2⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hτ0⟩ ⟨τ u + 1, lt_add_one _⟩).1 n1
  obtain ⟨j, j1, j2⟩ := rat_between (max_lt hac.1 hτ0)
  obtain ⟨c', c1, c2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (A.lt u hu')
  obtain ⟨i, i1, i2⟩ := rat_between (lt_min hac.2 (ENNReal.coe_lt_coe.1 c1))
  have hq0 : 0 < (j : ℝ).toNNReal := (le_max_right _ _).trans_lt j1
  have hql : (((j : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 j2).trans (A.lt u hu')
  have hTl : (((i : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < X.life :=
    (ENNReal.coe_lt_coe.2 (i2.trans_le (min_le_right _ _))).trans c2
  have hup : ∀ s : ℝ≥0, (j : ℝ).toNNReal < s → s ≤ (i : ℝ).toNNReal → X.η s ∈ H := fun s hs hsT =>
    n2 ⟨(le_max_left _ _).trans_lt (j1.trans hs), hsT.trans_lt (i2.trans_le (min_le_left _ _))⟩
  obtain ⟨Rs, ho, hbr⟩ := later_facts hX hS h1 rfl hq0 hql
  exact stage_banked hX Rs hbr ho A ha0 hTl (hR _ (timeCarrier_at h1 rfl (hτ0.trans i1) hTl)) hup hu j2 i1

/-- **The heights of the path of a stage at every interior time.** -/
theorem banked_all (hX : Reg w X) (hw : w.ordered) (hS : ∀ p ∈ S, p.1.ready) (hR : ∀ p ∈ S, Reads k p.1 p.2.2)
    (h1 : (w, (X, g)) ∈ timeCarrier k S) (A : Rides a X.η X.life τ) (ha0 : a.offset = 0) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : Banked k g a r := by
  intro σ rr Φ L α ρ sc hΦH
  have hrr := sc.pos
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  have hτ0 : 0 < τ r := by
    have := A.mono ⟨le_rfl, one_pos⟩ hr' hr.1
    rwa [A.zero] at this
  have h0m : (0 : ℝ) ∈ Ioo (-rr) rr := ⟨by linarith, hrr⟩
  have hmem : ∀ x ∈ Ioo (-rr) rr, ρ x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have := (sc.mem x hx).1
    rwa [A.I] at this
  set φ : ℝ → ℝ≥0 := fun x => τ (ρ x) with hφ
  have hΦφ : ∀ x ∈ Ioo (-rr) rr, Φ x = X.η (φ x) := fun x hx => by
    rw [(sc.mem x hx).2, A.pos _ (Ioo_subset_Ico_self (hmem x hx))]
  have φc : ContinuousOn φ (Ioo (-rr) rr) := A.cont.comp sc.time fun x hx => Ioo_subset_Ico_self (hmem x hx)
  have φi : InjOn φ (Ioo (-rr) rr) := fun x hx y hy h => sc.mono.injOn hx hy
    (congrArg (σ.opp.sign * ·) (A.mono.injOn (Ioo_subset_Ico_self (hmem x hx)) (Ioo_subset_Ico_self (hmem y hy)) h))
  have φm := φc.strictMonoOn_of_injOn_Ioo (by linarith) φi
  have φ0 : φ 0 = τ r := by simp only [hφ, sc.at_]
  have φl : ∀ x ∈ Ioo (-rr) rr, (φ x : ℝ≥0∞) < X.life := fun x hx => A.lt _ (Ioo_subset_Ico_self (hmem x hx))
  -- values of the time between two points of the chart
  have φiv : ∀ x y, x ∈ Ioo (-rr) rr → y ∈ Ioo (-rr) rr → ∀ s : ℝ≥0, min (φ x) (φ y) < s → s < max (φ x) (φ y) →
      ∃ z ∈ uIcc x y, z ≠ x ∧ z ≠ y ∧ φ z = s := fun x y hx hy s hs1 hs2 => by
    have hsub : uIcc x y ⊆ Ioo (-rr) rr := (ordConnected_Ioo).uIcc_subset hx hy
    obtain ⟨z, hz, he⟩ := intermediate_value_uIcc (φc.mono hsub) (show s ∈ uIcc (φ x) (φ y) from ⟨hs1.le, hs2.le⟩)
    refine ⟨z, hz, fun h => ?_, fun h => ?_, he⟩
    · rw [h] at he; rw [he] at hs1 hs2
      rcases le_total s (φ y) with h' | h'
      · rw [min_eq_left h'] at hs1; exact lt_irrefl _ hs1
      · rw [max_eq_left h'] at hs2; exact lt_irrefl _ hs2
    · rw [h] at he; rw [he] at hs1 hs2
      rcases le_total (φ x) s with h' | h'
      · rw [max_eq_right h'] at hs2; exact lt_irrefl _ hs2
      · rw [min_eq_right h'] at hs1; exact lt_irrefl _ hs1
  have hup : ∀ x y, x ∈ Ioo (-rr) rr → y ∈ Ioo (-rr) rr → x < y → ∃ z ∈ Ioo x y, Φ z ∈ H := fun x y hx hy hxy => by
    have hne : φ x ≠ φ y := fun h => hxy.ne (φi hx hy h)
    have hlt : min (φ x) (φ y) < max (φ x) (φ y) := by
      rcases hne.lt_or_gt with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hml : ((max (φ x) (φ y) : ℝ≥0) : ℝ≥0∞) < X.life := by
      rcases le_total (φ x) (φ y) with h | h
      · rw [max_eq_right h]; exact φl y hy
      · rw [max_eq_left h]; exact φl x hx
    obtain ⟨u, hu1, hu2, huH⟩ := stage_leaves hX hS h1 hlt hml
    obtain ⟨z, hz, hzx, hzy, he⟩ := φiv x y hx hy u hu1 hu2
    rw [uIcc_of_le hxy.le] at hz
    have hz' : z ∈ Ioo x y := ⟨lt_of_le_of_ne hz.1 (Ne.symm hzx), lt_of_le_of_ne hz.2 hzy⟩
    refine ⟨z, hz', ?_⟩
    rw [hΦφ z ⟨hx.1.trans hz'.1, hz'.2.trans hy.2⟩, he]; exact huH
  -- the path up to a slightly later time misses the chart
  obtain ⟨T₁, hT1a, hT1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (A.lt r hr')
  have hτT1 : τ r < T₁ := ENNReal.coe_lt_coe.1 hT1a
  have n1 : φ ⁻¹' Iio T₁ ∈ 𝓝 (0 : ℝ) := (φc.continuousAt (Ioo_mem_nhds h0m.1 h0m.2)) (Iio_mem_nhds (by rwa [φ0]))
  obtain ⟨ε1, hε1, hb1⟩ := Metric.mem_nhds_iff.1 n1
  set c := min (ε1 / 2) (rr / 2) with hc
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  have hcr : c < rr := (min_le_right _ _).trans_lt (by linarith)
  have hIc : Icc (-c) c ⊆ Ioo (-rr) rr := Icc_subset_Ioo (by linarith) hcr
  have hφT : ∀ x ∈ Icc (-c) c, φ x < T₁ := fun x hx => by
    refine hb1 (mem_ball_zero_iff.2 ?_)
    rw [Real.norm_eq_abs]
    exact (abs_le.2 hx).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hmc : -c ∈ Icc (-c) c := left_mem_Icc.2 (by linarith)
  have hpc : c ∈ Icc (-c) c := right_mem_Icc.2 (by linarith)
  set m := min (φ (-c)) (φ c) with hm
  set M := max (φ (-c)) (φ c) with hM
  have hmM : m < τ r ∧ τ r < M := by
    have h0c : -c < 0 := by linarith
    rcases φm with h | h
    · have a1 := h (hIc hmc) h0m h0c
      have a2 := h h0m (hIc hpc) hc0
      rw [φ0] at a1 a2
      exact ⟨(min_le_left _ _).trans_lt a1, a2.trans_le (le_max_right _ _)⟩
    · have a1 := h (hIc hmc) h0m h0c
      have a2 := h h0m (hIc hpc) hc0
      rw [φ0] at a1 a2
      exact ⟨(min_le_right _ _).trans_lt a2, a1.trans_le (le_max_left _ _)⟩
  have hMT : M < T₁ := max_lt (hφT _ hmc) (hφT _ hpc)
  set K := X.η '' (Icc 0 m ∪ Icc M T₁) with hK
  have hKc : IsCompact K := (isCompact_Icc.union isCompact_Icc).image hX.cont
  have hle : ∀ s : ℝ≥0, s ≤ T₁ → (s : ℝ≥0∞) ≤ X.life := fun s hs => (ENNReal.coe_le_coe.2 hs).trans hT1.le
  have h0K : Φ 0 ∉ K := by
    rw [← Complex.ofReal_zero, hΦφ 0 h0m, φ0]
    rintro ⟨s, hs, he⟩
    have hsT : s ≤ T₁ := by
      rcases hs with hs | hs
      · exact hs.2.trans (hmM.1.trans hτT1).le
      · exact hs.2
    have := hX.inj (hle s hsT) (hle _ hτT1.le) he
    rcases hs with hs | hs
    · exact not_lt.2 hs.2 (this ▸ hmM.1)
    · exact not_lt.2 hs.1 (this ▸ hmM.2)
  have h0b : (0 : ℂ) ∈ base rr := ⟨le_rfl, by rwa [norm_zero]⟩
  have n2 : Φ ⁻¹' Kᶜ ∈ 𝓝[base rr] (0 : ℂ) := (sc.cont 0 h0b) (hKc.isClosed.isOpen_compl.mem_nhds h0K)
  obtain ⟨ε2, hε2, hb2⟩ := Metric.mem_nhdsWithin_iff.1 n2
  set r2 := min (ε2 / 2) c with hr2d
  have hr2 : 0 < r2 := lt_min (by linarith) hc0
  have hr2c : r2 ≤ c := min_le_right _ _
  have hr2r : r2 < rr := hr2c.trans_lt hcr
  have hmiss : ∀ z ∈ halfDisk r2, Φ z ∉ X.η '' Icc 0 T₁ := by
    rintro z hz ⟨s, hs, he⟩
    have hzb : z ∈ base rr := base_mono' hr2r.le (half_base hz)
    have hzK : Φ z ∉ K := by
      refine hb2 ⟨?_, hzb⟩
      exact ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz.2
    rcases le_or_gt s m with h | h
    · exact hzK ⟨s, Or.inl ⟨hs.1, h⟩, he⟩
    rcases le_or_gt M s with h' | h'
    · exact hzK ⟨s, Or.inr ⟨h', hs.2⟩, he⟩
    obtain ⟨y, hy, -, -, hys⟩ := φiv (-c) c (hIc hmc) (hIc hpc) s h h'
    rw [uIcc_of_le (by linarith)] at hy
    have h5 : Φ y = Φ z := by rw [hΦφ y (hIc hy), hys, he]
    have h6 := sc.inj (mem_base (hIc hy)) hzb h5
    have h7 : 0 < z.im := hz.1
    rw [← h6, Complex.ofReal_im] at h7
    exact lt_irrefl _ h7
  -- a point of the path in the half-plane shortly after, and a time between
  set d := r2 / 2 with hd
  have hd0 : 0 < d := by positivity
  have hdr : d < r2 := by rw [hd]; linarith
  have hdI : d ∈ Ioo (-rr) rr := ⟨by linarith, by linarith⟩
  have hndI : -d ∈ Ioo (-rr) rr := ⟨by linarith, by linarith⟩
  obtain ⟨e1, he1, he1τ⟩ : ∃ e1 : ℝ, |e1| = d ∧ τ r < φ e1 := by
    rcases φm with h | h
    · exact ⟨d, abs_of_pos hd0, φ0 ▸ h h0m hdI hd0⟩
    · exact ⟨-d, by rw [abs_neg, abs_of_pos hd0], φ0 ▸ h hndI h0m (by linarith)⟩
  have he1I : e1 ∈ Ioo (-rr) rr := abs_lt.1 (by rw [he1]; linarith)
  have he1T : φ e1 < T₁ := hφT _ (abs_le.1 (by rw [he1]; linarith))
  obtain ⟨u, hu1, hu2, huH⟩ := stage_leaves hX hS h1 he1τ (φl e1 he1I)
  obtain ⟨xs, hxs, hxsφ⟩ : ∃ xs ∈ uIcc 0 e1, φ xs = u := by
    refine intermediate_value_uIcc (φc.mono ((ordConnected_Ioo).uIcc_subset h0m he1I)) ?_
    rw [φ0]; exact Icc_subset_uIcc ⟨hu1.le, hu2.le⟩
  have hxsd : |xs| ≤ d := by
    rw [← he1]
    have := abs_sub_left_of_mem_uIcc hxs
    simpa using this
  have hxsI : xs ∈ Ioo (-rr) rr := abs_lt.1 (hxsd.trans_lt (by linarith))
  obtain ⟨j, j1, j2⟩ := rat_between hu1
  set T := (j : ℝ).toNNReal with hT
  have hT0 : 0 < T := hτ0.trans j1
  have huT1 : u < T₁ := hu2.trans he1T
  have huL : (u : ℝ≥0∞) ≤ X.life := hle u huT1.le
  have hTL : (T : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 (j2.trans huT1)).trans hT1
  -- the unbounded component at that time contains the chart
  set E := H \ fwdHull X.toDrive.realDriver T with hE
  set C := X.η '' Icc 0 T with hC
  have hCc : IsClosed C := (isCompact_Icc.image hX.cont).isClosed
  obtain ⟨z0, -, hcomp⟩ : ∃ z0 ∈ E, connectedComponentIn (H \ C) z0 = E := (hX.gen.1.2.2 T hTL).1
  have hEC : E ⊆ H \ C := hcomp ▸ connectedComponentIn_subset _ _
  have huC : X.η u ∈ H \ C := by
    refine ⟨huH, ?_⟩
    rintro ⟨s, hs, he⟩
    have := hX.inj (hle s (hs.2.trans (j2.trans huT1).le)) huL he
    rw [this] at hs
    exact not_lt.2 hs.2 j2
  obtain ⟨ε3, hε3, hb3⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.sdiff hCc) _ huC
  have hballE : ball (X.η u) ε3 ⊆ E := by
    obtain ⟨y, hy2, hy1⟩ := Metric.mem_closure_iff.1 (eta_mem_compl hX j2 huL) ε3 hε3
    have hyb : y ∈ ball (X.η u) ε3 := by rwa [mem_ball, dist_comm]
    have h2 : ball (X.η u) ε3 ⊆ connectedComponentIn (H \ C) y :=
      (convex_ball _ _).isPreconnected.subset_connectedComponentIn hyb hb3
    have h3 : y ∈ connectedComponentIn (H \ C) z0 := by rw [hcomp]; exact hy2
    rwa [← connectedComponentIn_eq h3, hcomp] at h2
  have hΦc : ContinuousOn Φ (halfDisk r2) := sc.cont.mono (half_base.trans (base_mono' hr2r.le))
  have hΦC : MapsTo Φ (halfDisk r2) (H \ C) := fun z hz => by
    refine ⟨hΦH (half_mono hr2r.le hz), fun h => hmiss z hz ?_⟩
    exact image_mono (Icc_subset_Icc_right (j2.trans huT1).le) h
  have hΦE : MapsTo Φ (halfDisk r2) E := by
    have hxsb : (xs : ℂ) ∈ base rr := mem_base hxsI
    have t1 : Tendsto (fun e : ℝ => (xs : ℂ) + (e : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (xs : ℂ)) := by
      have h3 : Continuous (fun e : ℝ => (xs : ℂ) + (e : ℂ) * Complex.I) := by fun_prop
      have h4 := h3.tendsto 0
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have t2 : ∀ᶠ e : ℝ in 𝓝[>] 0, (xs : ℂ) + (e : ℂ) * Complex.I ∈ halfDisk r2 := by
      have h5 : ∀ᶠ e : ℝ in 𝓝[>] 0, (xs : ℂ) + (e : ℂ) * Complex.I ∈ ball (0 : ℂ) r2 := by
        refine t1.eventually (isOpen_ball.mem_nhds ?_)
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact hxsd.trans_lt hdr
      filter_upwards [h5, self_mem_nhdsWithin] with e he5 he
      have : (0 : ℝ) < e := he
      exact ⟨show 0 < ((xs : ℂ) + (e : ℂ) * Complex.I).im by simpa using this, he5⟩
    have t3 : Tendsto (fun e : ℝ => Φ ((xs : ℂ) + (e : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (Φ xs)) := by
      refine (sc.cont _ hxsb).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t1, ?_⟩)
      filter_upwards [t2] with e he
      exact base_mono' hr2r.le (half_base he)
    have t4 : ∀ᶠ e : ℝ in 𝓝[>] 0, Φ ((xs : ℂ) + (e : ℂ) * Complex.I) ∈ ball (X.η u) ε3 := by
      refine t3.eventually (isOpen_ball.mem_nhds ?_)
      rw [hΦφ xs hxsI, hxsφ]; exact mem_ball_self hε3
    obtain ⟨e, he2, he4⟩ := (t2.and t4).exists
    have hpre : IsPreconnected (Φ '' halfDisk r2) := (half_convex r2).isPreconnected.image _ hΦc
    have h6 := hpre.subset_connectedComponentIn (mem_image_of_mem Φ he2) hΦC.image_subset
    have h7 : Φ ((xs : ℂ) + (e : ℂ) * Complex.I) ∈ connectedComponentIn (H \ C) z0 := by
      rw [hcomp]; exact hballE he4
    rw [← connectedComponentIn_eq h7, hcomp] at h6
    exact fun z hz => h6 (mem_image_of_mem Φ hz)
  -- the collar
  have n3 : φ ⁻¹' Iio T ∈ 𝓝 (0 : ℝ) := (φc.continuousAt (Ioo_mem_nhds h0m.1 h0m.2)) (Iio_mem_nhds (by rwa [φ0]))
  obtain ⟨ε4, hε4, hb4⟩ := Metric.mem_nhds_iff.1 n3
  set r3 := min ε4 r2 with hr3d
  have hr3 : 0 < r3 := lt_min hε4 hr2
  have hr32 : r3 ≤ r2 := min_le_right _ _
  have hr3r : r3 < rr := hr32.trans_lt hr2r
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ ball ((0 : ℝ) : ℂ) r3 → y ∈ Ioo (-rr) rr ∧ φ y < T := fun y hy => by
    have h5 : |y| < r3 := by simpa using ofReal_mem_ball.1 hy
    refine ⟨abs_lt.1 (h5.trans hr3r), hb4 (mem_ball_zero_iff.2 ?_)⟩
    rw [Real.norm_eq_abs]; exact h5.trans_le (min_le_left _ _)
  have hflap := zip_flap hX hT0 hTL.le
  have h3h : ball ((0 : ℝ) : ℂ) r3 ∩ H = halfDisk r3 := (half_eq r3).symm
  have h3b : ball ((0 : ℝ) : ℂ) r3 ∩ Hc = base r3 := (base_ball r3).symm
  obtain ⟨G, δ, hδ, hδ3, hG, hGu, hGl, hGf, hGd⟩ := hflap.collar (ψ := Φ) (p := 0) hr3
    (by rw [h3b]; exact sc.cont.mono (base_mono' hr3r.le))
    (by rw [h3h]; exact sc.diff.mono (half_mono hr3r.le))
    (by rw [h3h]; exact hΦE.mono_left (half_mono hr32))
    (by rw [h3h]; exact sc.inj.mono (half_base.trans (base_mono' hr3r.le)))
    (fun y hy h => by
      obtain ⟨hyI, hyT⟩ := hreal y hy
      refine (hEC h).2 ⟨φ y, ⟨bot_le, hyT.le⟩, (hΦφ y hyI).symm⟩)
  have hδr : δ < rr := hδ3.trans_lt hr3r
  have hxb : ∀ x ∈ Ioo (-δ) δ, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := fun x hx =>
    ofReal_mem_ball.2 (by rw [sub_zero]; exact abs_lt.2 hx)
  have hGreal : ∀ x ∈ Ioo (-δ) δ, G x = ((G x).re : ℂ) := fun x hx =>
    Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact hG.real x (hxb x hx))
  have hGx : ∀ x ∈ Ioo (-δ) δ, zipMap X T (G x) = Φ x := fun x hx =>
    hGf x (hxb x hx) (le_of_eq (Complex.ofReal_im x).symm)
  have hmono : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-δ) δ) := by
    have := strictMono_re hG hGd
    rwa [zero_sub, zero_add] at this
  have hGcont : ContinuousOn (fun x : ℝ => (G x).re) (Ioo (-δ) δ) :=
    Complex.continuous_re.comp_continuousOn
      (hG.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hxb)
  have hne : ∀ x ∈ Ioo (-δ) δ, (G x).re ≠ 0 := fun x hx h => by
    have h5 := hGx x hx
    rw [hGreal x hx, h, Complex.ofReal_zero, IGBlueprint.Lib.N59_1Fin.zip_zero hX hT0 hTL.le] at h5
    obtain ⟨hxI, hxT⟩ := hreal x (ball_subset_ball hδ3 (hxb x hx))
    rw [hΦφ x hxI] at h5
    exact hxT.ne' (hX.inj hTL.le (φl x hxI).le h5)
  obtain ⟨e, he⟩ := side_const hδ hGcont hne
  have hx2 : -δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hx3 : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  set J := Ioo (G ((-δ / 2 : ℝ) : ℂ)).re (G ((δ / 2 : ℝ) : ℂ)).re with hJ
  have h0J : (G ((0 : ℝ) : ℂ)).re ∈ J := ⟨hmono hx2 h0δ (by linarith), hmono h0δ hx3 (by linarith)⟩
  have hJray : J ⊆ e.ray := fun y hy => by
    show 0 < e.sign * y
    have a1 := he _ hx2
    have a2 := he _ hx3
    cases e <;> simp only [Side.sign] at a1 a2 ⊢ <;> linarith [hy.1, hy.2]
  have hGJ : ∀ y ∈ J, ∃ x ∈ Ioo (-δ / 2) (δ / 2), (G x).re = y := fun y hy =>
    intermediate_value_Ioo (by linarith) (hGcont.mono (Icc_subset_Ioo hx2.1 hx3.2)) hy
  have hcum : ∀ x ∈ J, (X.reword w T).cum e |x| = 0 := fun x hx => by
    obtain ⟨ux, hux, huxe⟩ := hGJ x hx
    have huxI : ux ∈ Ioo (-δ) δ := ⟨by linarith [hux.1], by linarith [hux.2]⟩
    -- a point further out on the real line whose image is in the half-plane
    obtain ⟨u', hu'I, hu'lt, hu'H⟩ : ∃ u' ∈ Ioo (-δ) δ, e.sign * x < e.sign * (G u').re ∧ Φ u' ∈ H := by
      have hrI : ∀ v ∈ Ioo (-δ) δ, v ∈ Ioo (-rr) rr := fun v hv => ⟨by linarith [hv.1], hv.2.trans hδr⟩
      cases e with
      | right =>
        obtain ⟨z, hz, hzH⟩ := hup ux (δ / 2) (hrI _ huxI) (hrI _ hx3) hux.2
        have hzI : z ∈ Ioo (-δ) δ := ⟨huxI.1.trans hz.1, hz.2.trans hx3.2⟩
        refine ⟨z, hzI, ?_, hzH⟩
        have := hmono huxI hzI hz.1
        simp only [Side.sign, one_mul]; rw [← huxe]; exact this
      | left =>
        obtain ⟨z, hz, hzH⟩ := hup (-δ / 2) ux (hrI _ hx2) (hrI _ huxI) hux.1
        have hzI : z ∈ Ioo (-δ) δ := ⟨hx2.1.trans hz.1, hz.2.trans huxI.2⟩
        refine ⟨z, hzI, ?_, hzH⟩
        have := hmono hzI huxI hz.2
        simp only [Side.sign, neg_one_mul]; rw [← huxe]; exact neg_lt_neg this
    refine cum_free hw hX hT0 hTL.le e (x' := (G u').re) (hJray hx) hu'lt ?_
    rw [← hGreal u' hu'I, hGx u' hu'I]; exact hu'H
  have hread : boundaryValue (coordField hWin (zipMap X T) (zipArg X T) (chi k) g) J (e.sign * lam k * (1 + 0)) := by
    have h5 : coordField hWin (zipMap X T) (zipArg X T) (chi k) g = X.active k g T := by
      refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on g (fun z hz => zip_eq hX hTL.le hz) fun z _ => ?_
      simp only [zipArg]; ring
    rw [h5]
    exact hR _ (timeCarrier_at h1 rfl hT0 hTL) e J 0
      ⟨isOpen_Ioo, isConnected_Ioo (h0J.1.trans h0J.2), hJray, hcum⟩
  -- the arguments
  have hsubH : halfDisk δ ⊆ halfDisk rr := half_mono hδr.le
  have hbz : ∀ z ∈ halfDisk δ, z ∈ ball ((0 : ℝ) : ℂ) δ := fun z hz => by
    rw [Complex.ofReal_zero]; exact hz.2
  have hδ2 : halfDisk δ ⊆ halfDisk r2 := half_mono (hδ3.trans hr32)
  have hαc : ContinuousOn α (halfDisk rr) := diag_cont (half_convex rr) (half_open rr) (half_nonempty hrr) sc.diff
    (sc.inj.mono half_base) (pairLift_mono sc.pair half_base) sc.diag
  have hGH : MapsTo G (halfDisk δ) H := fun z hz => by
    rw [hGu z (hbz z hz) hz.1]
    exact hflap.gmaps (hΦE (hδ2 hz))
  have hzΦ : ∀ z ∈ halfDisk δ, zipMap X T (G z) = Φ z := fun z hz =>
    hGf z (hbz z hz) (le_of_lt hz.1)
  have hGd0 : ∀ z ∈ halfDisk δ, 0 < (deriv G z).re := fun z hz => hGd z (hbz z hz)
  have hlift := zip_lift hX hTL.le
  have hGdiff : DifferentiableOn ℂ G (ball ((0 : ℝ) : ℂ) δ) := hG.diff
  have hsubb : halfDisk δ ⊆ ball ((0 : ℝ) : ℂ) δ := fun z hz => hbz z hz
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ z ∈ halfDisk δ,
      α z = zipArg X T (G z) + (Complex.arg (deriv G z) + n * (2 * π)) := by
    have hc1 : ContinuousOn (fun z => zipArg X T (G z) + Complex.arg (deriv G z)) (halfDisk δ) := by
      refine (hlift.1.comp (hGdiff.continuousOn.mono hsubb) hGH).add ?_
      refine ContinuousOn.comp (t := Complex.slitPlane)
        (fun z hz => (Complex.continuousAt_arg hz).continuousWithinAt)
        ((hGdiff.deriv isOpen_ball).continuousOn.mono hsubb) fun z hz => ?_
      exact Or.inl (hGd0 z hz)
    obtain ⟨n, hn⟩ := IGBlueprint.Lib.N29_7Fin.arg_const (half_convex δ).isPreconnected (hαc.mono hsubH) hc1
      (z := deriv Φ) (fun z hz => argOf_diag (half_open rr) sc.diff (sc.inj.mono half_base)
        (pairLift_mono sc.pair half_base) sc.diag (hsubH hz)) fun z hz => by
      have hGz := hGH hz
      have hG0 : deriv G z ≠ 0 := fun h => by
        have := hGd0 z hz
        rw [h] at this; simp at this
      have d1 : HasDerivAt G (deriv G z) z := (hGdiff.differentiableAt (isOpen_ball.mem_nhds (hsubb hz))).hasDerivAt
      have d2 : HasDerivAt (zipMap X T) (deriv (zipMap X T) (G z)) (G z) :=
        (hflap.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hGz)).hasDerivAt
      have d3 : deriv Φ z = deriv (zipMap X T) (G z) * deriv G z := by
        refine ((d2.comp z d1).congr_of_eventuallyEq ?_).deriv
        filter_upwards [(half_open δ).mem_nhds hz] with v hv
        exact (hzΦ v hv).symm
      rw [d3]
      exact argOf_mul (hlift.2 (G z) hGz) (IGBlueprint.Lib.N27_3Fin.argOf_arg hG0)
    exact ⟨n, fun z hz => by rw [hn z hz, add_assoc]⟩
  have hplate := zip_plate hX hT0 hTL.le
  obtain ⟨r1, hr1, hval⟩ := germ_value (Φ := Φ) (α := α) hplate isOpen_Ioo hread hδ hG hGl hGd h0J
    (fun z hz => (hzΦ z hz).symm) n hn
  set b := e.sign * lam k * (1 + 0) - chi k * (n * (2 * π)) with hb
  -- the flow line height in this chart is constant
  set P : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-δ) δ ∧ p.2 ∈ Ioo (-δ) δ ∧ p.1 < p.2} with hP
  have hPc : IsPreconnected P := by
    refine Convex.isPreconnected ?_
    have : P = (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
      ext p
      simp only [hP, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
    rw [this]
    exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter
      (convex_halfSpace_lt (LinearMap.isLinear (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)) 0)
  have hPI : ∀ p ∈ P, p.1 ∈ Ioo (-rr) rr ∧ p.2 ∈ Ioo (-rr) rr := fun p hp =>
    ⟨⟨by linarith [hp.1.1], hp.1.2.trans hδr⟩, ⟨by linarith [hp.2.1.1], hp.2.1.2.trans hδr⟩⟩
  have hρne : ∀ p ∈ P, ρ p.1 ≠ ρ p.2 := fun p hp h =>
    hp.2.2.ne (sc.mono.injOn (hPI p hp).1 (hPI p hp).2 (congrArg (σ.opp.sign * ·) h))
  set mm : ℝ × ℝ → ℝ × ℝ := fun p => (min (ρ p.1) (ρ p.2), max (ρ p.1) (ρ p.2)) with hmm
  have hmmD : MapsTo mm P (secantDomain (Ico 0 1)) := fun p hp => by
    have a1 := Ioo_subset_Ico_self (hmem _ (hPI p hp).1)
    have a2 := Ioo_subset_Ico_self (hmem _ (hPI p hp).2)
    refine ⟨?_, ?_, min_lt_max.2 (hρne p hp)⟩
    · rcases min_choice (ρ p.1) (ρ p.2) with h | h <;> simp only [hmm, h] <;> assumption
    · rcases max_choice (ρ p.1) (ρ p.2) with h | h <;> simp only [hmm, h] <;> assumption
  have hmmc : ContinuousOn mm P := by
    have c1 : ContinuousOn (fun p : ℝ × ℝ => ρ p.1) P :=
      sc.time.comp continuousOn_fst fun p hp => (hPI p hp).1
    have c2 : ContinuousOn (fun p : ℝ × ℝ => ρ p.2) P :=
      sc.time.comp continuousOn_snd fun p hp => (hPI p hp).2
    exact fun p hp => ((c1 p hp).min (c2 p hp)).prodMk_nhds ((c1 p hp).max (c2 p hp))
  have hqc : ContinuousOn (fun p => Function.uncurry a.arg (mm p)) P := A.sec.1.comp hmmc hmmD
  have hLc : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) P := by
    have c3 : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) := by fun_prop
    refine sc.pair.1.comp c3.continuousOn fun p hp => ⟨mem_base (hPI p hp).1, mem_base (hPI p hp).2, ?_⟩
    exact fun h => hp.2.2.ne (Complex.ofReal_injective h)
  set zz : ℝ × ℝ → ℂ := fun p => a.pos (mm p).2 - a.pos (mm p).1 with hzz
  have hq : ∀ p ∈ P, ArgOf (Function.uncurry a.arg (mm p)) (zz p) := fun p hp => A.sec.2 _ (hmmD hp)
  obtain ⟨c0, hc0'⟩ : ∃ c0 : ℝ, ∀ p ∈ P, ArgOf (L p.1 p.2 + c0) (zz p) := by
    have hpos : ∀ p ∈ P, ∀ x ∈ Ioo (-rr) rr, x = p.1 ∨ x = p.2 → a.pos (ρ x) = Φ x :=
      fun p _ x hx _ => ((sc.mem x hx).2).symm
    have hL : ∀ p ∈ P, ArgOf (L p.1 p.2) ((Φ p.2 - Φ p.1) / ((p.2 : ℂ) - p.1)) := fun p hp =>
      (sc.pair.2 _ (mem_base (hPI p hp).1) _ (mem_base (hPI p hp).2)
        fun h => hp.2.2.ne (Complex.ofReal_injective h)).1
    have hne' : ∀ p ∈ P, ((p.2 : ℂ) - p.1) ≠ 0 := fun p hp =>
      sub_ne_zero.2 fun h => hp.2.2.ne' (Complex.ofReal_injective h)
    have hdir : StrictMonoOn ρ (Ioo (-rr) rr) ∨ StrictAntiOn ρ (Ioo (-rr) rr) := by
      have hm' := sc.mono
      cases σ
      all_goals simp only [Side.opp, Side.sign, one_mul, neg_one_mul] at hm'
      all_goals first
        | exact Or.inl hm'
        | exact Or.inr fun x hx y hy h => neg_lt_neg_iff.1 (hm' hx hy h)
    rcases hdir with h | h
    · refine ⟨0, fun p hp => ?_⟩
      have h5 := h (hPI p hp).1 (hPI p hp).2 hp.2.2
      have h6 : zz p = (Φ p.2 - Φ p.1) / ((p.2 : ℂ) - p.1) * (((p.2 - p.1 : ℝ)) : ℂ) := by
        rw [Complex.ofReal_sub, div_mul_cancel₀ _ (hne' p hp)]
        simp only [hzz, hmm, min_eq_left h5.le, max_eq_right h5.le]
        rw [hpos p hp _ (hPI p hp).2 (Or.inr rfl), hpos p hp _ (hPI p hp).1 (Or.inl rfl)]
      rw [h6]
      exact argOf_mul (hL p hp) (argOf_of_pos (sub_pos.2 hp.2.2))
    · refine ⟨π, fun p hp => ?_⟩
      have h5 := h (hPI p hp).1 (hPI p hp).2 hp.2.2
      have h6 : zz p = (Φ p.2 - Φ p.1) / ((p.2 : ℂ) - p.1) * ((-(p.2 - p.1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_neg, Complex.ofReal_sub, mul_neg, div_mul_cancel₀ _ (hne' p hp), neg_sub]
        simp only [hzz, hmm, min_eq_right h5.le, max_eq_left h5.le]
        rw [hpos p hp _ (hPI p hp).1 (Or.inl rfl), hpos p hp _ (hPI p hp).2 (Or.inr rfl)]
      have h7 : ArgOf π ((-(p.2 - p.1) : ℝ) : ℂ) := by
        have h8 : 0 < p.2 - p.1 := sub_pos.2 hp.2.2
        refine ⟨by exact_mod_cast (neg_lt_zero.2 h8).ne, ?_⟩
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h8]
        unfold cis
        rw [Complex.exp_pi_mul_I, Complex.ofReal_neg, mul_neg_one]
      rw [h6]
      exact argOf_mul (hL p hp) h7
  obtain ⟨jj, hjj⟩ := IGBlueprint.Lib.N29_7Fin.arg_const hPc hqc (hLc.add continuousOn_const) hq hc0'
  set h₀ := σ.sign * lam k + a.offset + chi k * (c0 + jj * (2 * π) - σ.select 0 π) with hh0
  have hbank : ∀ x ∈ Ioo (-δ) δ, ∀ y ∈ Ioo (-δ) δ, x < y → bankHeight k a σ L ρ x y = h₀ := by
    intro x hx y hy hxy
    have h5 := hjj (x, y) ⟨hx, hy, hxy⟩
    have h6 : a.arg (min (ρ x) (ρ y)) (max (ρ x) (ρ y)) = L x y + c0 + jj * (2 * π) := h5
    unfold bankHeight
    rw [h6, hh0]; ring
  -- its value, from a point of the path in the half-plane
  have hr1δ : r1 ≤ δ := hr1.2
  have hr10 : 0 < r1 := hr1.1
  have hb0 : h₀ = b := by
    obtain ⟨x1, hx1, hx1H⟩ := hup (-r1 / 2) (r1 / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
    have hx1a : |x1| < r1 / 2 := abs_lt.2 ⟨by linarith [hx1.1], hx1.2⟩
    have hx1I : x1 ∈ Ioo (-rr) rr := abs_lt.1 (hx1a.trans (by linarith))
    have hx1δ : x1 ∈ Ioo (-δ / 2) (δ / 2) := ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
    set rr1 := rr - |x1| with hrr1
    have hrr10 : 0 < rr1 := by rw [hrr1]; linarith [abs_lt.2 hx1I]
    have hnorm : ‖(x1 : ℂ)‖ = |x1| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hsh : ∀ x ∈ Ioo (-rr1) rr1, x + x1 ∈ Ioo (-rr) rr := fun x hx => by
      have a1 := le_abs_self x1
      have a2 := neg_abs_le x1
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcast : ∀ x : ℝ, (x : ℂ) + (x1 : ℂ) = ((x + x1 : ℝ) : ℂ) := fun x => (Complex.ofReal_add x x1).symm
    have hmb : MapsTo (fun z : ℂ => z + x1) (base rr1) (base rr) := fun z hz => by
      refine ⟨show 0 ≤ (z + (x1 : ℂ)).im by simpa using hz.1, ?_⟩
      refine (norm_add_le _ _).trans_lt ?_
      rw [hnorm]; linarith [hz.2]
    have hmh : MapsTo (fun z : ℂ => z + x1) (halfDisk rr1) (halfDisk rr) := fun z hz => by
      have h0 : 0 < z.im := hz.1
      refine ⟨show 0 < (z + (x1 : ℂ)).im by simpa using h0, mem_ball_zero_iff.2 ?_⟩
      refine (norm_add_le _ _).trans_lt ?_
      rw [hnorm]; linarith [mem_ball_zero_iff.1 hz.2]
    have sc1 : SideChart a σ (ρ x1) rr1 (fun z => Φ (z + x1)) (fun z v => L (z + x1) (v + x1))
        (fun z => α (z + x1)) (fun x => ρ (x + x1)) := by
      refine ⟨hrr10, sc.cont.comp (by fun_prop) hmb, fun z hz v hv h => ?_, ?_, ⟨?_, fun z hz v hv hzv => ?_⟩,
        fun z hz => ?_, by simp only [zero_add], ?_, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
      · exact add_right_cancel (sc.inj (hmb hz) (hmb hv) h)
      · exact sc.diff.comp (by fun_prop) hmh
      · have c3 : Continuous (fun p : ℂ × ℂ => (p.1 + x1, p.2 + x1)) := by fun_prop
        exact sc.pair.1.comp c3.continuousOn fun p hp =>
          ⟨hmb hp.1, hmb hp.2.1, fun h => hp.2.2 (add_right_cancel h)⟩
      · have h5 := sc.pair.2 _ (hmb hz) _ (hmb hv) fun h => hzv (add_right_cancel h)
        rwa [add_sub_add_right_eq_sub] at h5
      · have t : Tendsto (fun v : ℂ => v + x1) (𝓝[≠] z) (𝓝[≠] (z + x1)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((continuous_add_const (x1 : ℂ)).tendsto z).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with v hv h
            exact hv (add_right_cancel h)
        exact (sc.diag _ (hmh hz)).comp t
      · exact sc.time.comp (by fun_prop) hsh
      · exact sc.mono (hsh x hx) (hsh y hy) (by linarith)
      · refine ⟨(sc.mem _ (hsh x hx)).1, ?_⟩
        show Φ ((x : ℂ) + x1) = a.pos (ρ (x + x1))
        rw [hcast]; exact (sc.mem _ (hsh x hx)).2
    have hup1 : X.η (τ (ρ x1)) ∈ H := by
      have := hΦφ x1 hx1I
      rw [this] at hx1H; exact hx1H
    have hB := banked_up hX hS hR h1 A ha0 (hmem x1 hx1I) hup1
    have hH1 : MapsTo (fun z => Φ (z + x1)) (halfDisk rr1) (points hWin) := fun z hz => hΦH (hmh hz)
    obtain ⟨r'', hr'', hB1⟩ := hB σ rr1 _ _ _ _ sc1 hH1
    -- the reading through the translated germ
    set δ1 := δ - |x1| with hδ1
    have hδ10 : 0 < δ1 := by rw [hδ1]; linarith
    have hmg : MapsTo (fun z : ℂ => z + x1) (ball ((0 : ℝ) : ℂ) δ1) (ball ((0 : ℝ) : ℂ) δ) := fun z hz => by
      rw [Complex.ofReal_zero, mem_ball_zero_iff] at hz ⊢
      refine (norm_add_le _ _).trans_lt ?_
      rw [hnorm]; linarith
    have hG1 : RH (fun z => G (z + x1)) 0 δ1 := by
      refine ⟨hG.diff.comp (by fun_prop) hmg, fun x hx => ?_⟩
      have h5 := hmg hx
      simp only [hcast] at h5 ⊢
      exact hG.real _ h5
    have hmh1 : MapsTo (fun z : ℂ => z + x1) (halfDisk δ1) (halfDisk δ) := fun z hz => by
      have h0 : 0 < z.im := hz.1
      refine ⟨show 0 < (z + (x1 : ℂ)).im by simpa using h0, mem_ball_zero_iff.2 ?_⟩
      refine (norm_add_le _ _).trans_lt ?_
      rw [hnorm]; linarith [mem_ball_zero_iff.1 hz.2]
    have hder : ∀ z : ℂ, deriv (fun v => G (v + x1)) z = deriv G (z + x1) := fun z => deriv_comp_add_const G _ z
    have h1J : (G (((0 : ℝ) : ℂ) + x1)).re ∈ J := by
      rw [Complex.ofReal_zero, zero_add]
      have hx1δ' : x1 ∈ Ioo (-δ) δ := ⟨by linarith [hx1δ.1], by linarith [hx1δ.2]⟩
      exact ⟨hmono hx2 hx1δ' hx1δ.1, hmono hx1δ' hx3 hx1δ.2⟩
    obtain ⟨r3', hr3', hval1⟩ := germ_value (G := fun z => G (z + x1)) (Φ := fun z => Φ (z + x1))
      (α := fun z => α (z + x1)) hplate isOpen_Ioo hread hδ10 hG1
      (fun z hz hzi => hGl _ (hmg hz) (by simpa using hzi))
      (fun z hz => by rw [hder]; exact hGd _ (hmg hz)) h1J
      (fun z hz => (hzΦ _ (hmh1 hz)).symm) n (fun z hz => by rw [hder]; exact hn _ (hmh1 hz))
    set m1 := min r'' r3' with hm1
    have hm10 : 0 < m1 := lt_min hr''.1 hr3'.1
    have hsm : ∀ s : ℝ, 0 < s → s ≤ rr1 → DifferentiableOn ℂ (fun z => Φ (z + x1)) (halfDisk s) ∧
        InjOn (fun z => Φ (z + x1)) (halfDisk s) ∧ MapsTo (fun z => Φ (z + x1)) (halfDisk s) (points hWin) ∧
        ContinuousOn (fun z => α (z + x1)) (halfDisk s) := fun s _ hs => by
      have hsub : halfDisk s ⊆ halfDisk rr1 := half_mono hs
      refine ⟨sc1.diff.mono hsub, sc1.inj.mono (hsub.trans half_base), hH1.mono_left hsub, ?_⟩
      exact hαc.comp (by fun_prop) (hmh.mono_left hsub)
    have hr3rr : r3' ≤ rr1 := hr3'.2.trans (by rw [hδ1, hrr1]; linarith)
    obtain ⟨s1, s2, s3, s4⟩ := hsm r'' hr''.1 hr''.2
    obtain ⟨t1, t2, t3, t4⟩ := hsm r3' hr3'.1 hr3rr
    have hx4 : -m1 / 2 ∈ Ioo (-r'') r'' := by
      have : m1 ≤ r'' := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    have hx5 : m1 / 2 ∈ Ioo (-r'') r'' := by
      have : m1 ≤ r'' := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    have B1 := bv_shrink (min_le_left r'' r3') s1 s2 s3 s4 (hB1 _ hx4 _ hx5 (by linarith))
    have B2 := bv_shrink (min_le_right r'' r3') t1 t2 t3 t4 hval1
    have h5 := boundaryValue_unique isOpen_Ioo (nonempty_Ioo.2 (by rw [← hm1]; linarith)) B1 B2
    have h6 : bankHeight k a σ (fun z v => L (z + x1) (v + x1)) (fun x => ρ (x + x1)) (-m1 / 2) (m1 / 2) =
        bankHeight k a σ L ρ (-m1 / 2 + x1) (m1 / 2 + x1) := by
      unfold bankHeight
      simp only [hcast]
    have hm1d : m1 ≤ δ - |x1| := (min_le_right _ _).trans hr3'.2
    have a1 := le_abs_self x1
    have a2 := neg_abs_le x1
    have h7 := hbank (-m1 / 2 + x1) ⟨by linarith, by linarith⟩ (m1 / 2 + x1) ⟨by linarith, by linarith⟩ (by linarith)
    rw [h6, h7] at h5
    exact h5
  refine ⟨r1, ⟨hr10, hr1δ.trans hδr.le⟩, fun x hx y hy hxy => ?_⟩
  have hxd : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1], hx.2.trans_le hr1δ⟩
  have hyd : y ∈ Ioo (-δ) δ := ⟨by linarith [hy.1], hy.2.trans_le hr1δ⟩
  rw [hbank x hxd y hyd hxy, hb0]
  exact hval

end IGBlueprint.Lib.P4LineReal
