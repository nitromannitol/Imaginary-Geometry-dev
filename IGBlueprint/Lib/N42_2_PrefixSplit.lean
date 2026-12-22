import IGBlueprint.Lib.N42_2_Junction
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N35_3PolePush
import IGBlueprint.S35TargetsData
/-!
# Node 42.2: a chord which avoids the segment of the connector is not split before its end
-/

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped unitInterval Real Classical

namespace IGBlueprint.Lib.N42_2
open IGBlueprint
open IGBlueprint.Lib

/-- A mapped curve whose values before the end avoid the segment from `0` to `x` is not split from
its two ends of the segment before its end. -/
theorem toSplit_of_avoid422 {p : Curve} {g : Sph → Sph} (hg : Continuous g) {x : ℝ}
    (hav : ∀ s ∈ Ico (0:ℝ) 1, ∀ r ∈ uIcc 0 x, g (p.run s) ≠ pt (r:ℂ)) :
    (p.map g).toSplit half (pt (x:ℂ)) (pt 0) = p.map g := by
  have hav' : ∀ t ∈ Ico (0:ℝ) 1, availableTogether half (pt (x:ℂ)) (pt 0) (p.map g) t := by
    intro t ht
    have hF : ContinuousOn (g ∘ p.run) unitInterval :=
      hg.comp_continuousOn (N5_2Fin.continuousOn_run p)
    obtain ⟨φ, hm, hsur, hφ⟩ := N5_2Fin.exists_clock hF
    have hBeq : ((p.map g).part 0 t).trace = (p.map g).run '' Icc 0 t :=
      N15_1.trace_part _ le_rfl ht.1 ht.2.le
    have hBc : IsCompact ((p.map g).part 0 t).trace := by
      rw [hBeq]
      exact isCompact_Icc.image_of_continuousOn
        ((N5_2Fin.continuousOn_run _).mono (Icc_subset_Icc le_rfl ht.2.le))
    have hdisj : ∀ r ∈ uIcc 0 x, pt (r:ℂ) ∉ ((p.map g).part 0 t).trace := by
      intro r hr hmem
      rw [hBeq] at hmem
      obtain ⟨s, hs, hsr⟩ := hmem
      obtain ⟨u, hu⟩ := hsur ⟨s, hs.1, hs.2.trans ht.2.le⟩
      have h1 : (p.map g).run s = g (p.run u) := by
        have h2 := hφ u
        rw [hu] at h2
        exact h2
      have hu1 : (u:ℝ) < 1 := by
        refine lt_of_le_of_ne u.2.2 fun h => ?_
        obtain ⟨a, ha⟩ := hsur 1
        have h3 : (1 : unitInterval) ≤ φ u := by
          rw [← ha]
          exact hm (show a ≤ u from Subtype.coe_le_coe.1 (h ▸ a.2.2))
        rw [hu] at h3
        have h4 : (1:ℝ) ≤ s := h3
        linarith [hs.2, ht.2]
      exact hav u ⟨u.2.1, hu1⟩ r hr (h1.symm.trans hsr)
    have hSc : IsCompact ((fun r : ℝ => (r:ℂ)) '' uIcc 0 x) :=
      isCompact_uIcc.image Complex.continuous_ofReal
    have hO : IsOpen ((fun z : ℂ => pt z) ⁻¹' ((p.map g).part 0 t).traceᶜ) :=
      hBc.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
    have hSO : (fun r : ℝ => (r:ℂ)) '' uIcc 0 x ⊆
        (fun z : ℂ => pt z) ⁻¹' ((p.map g).part 0 t).traceᶜ := by
      rintro _ ⟨r, hr, rfl⟩
      exact hdisj r hr
    obtain ⟨δ, hδ, hsub⟩ := hSc.exists_thickening_subset_open hO hSO
    set A' := thickening δ ((fun r : ℝ => (r:ℂ)) '' uIcc 0 x) ∩ {z : ℂ | 0 < z.im} with hA'
    have hconv : Convex ℝ A' :=
      (((convex_uIcc (0:ℝ) x).linear_image Complex.ofRealCLM.toLinearMap).thickening δ).inter
        (convex_halfSpace_im_gt 0)
    have hnorm : ∀ ε : ℝ, 0 ≤ ε → ‖(ε:ℂ)*Complex.I‖ = ε := fun ε h0 => by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
    have hnear : ∀ r ∈ uIcc 0 x, ∀ ε : ℝ, 0 < ε → ε < δ → (r:ℂ) + (ε:ℂ)*Complex.I ∈ A' := by
      intro r hr ε h0 h1
      refine ⟨mem_thickening_iff.2 ⟨(r:ℂ), mem_image_of_mem _ hr, ?_⟩, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, hnorm ε h0.le]
        exact h1
      · show 0 < ((r:ℂ) + (ε:ℂ)*Complex.I).im
        simpa using h0
    have hcl : ∀ r ∈ uIcc 0 x, (r:ℂ) ∈ closure A' := by
      intro r hr
      refine Metric.mem_closure_iff.2 fun η hη => ?_
      have h0 : 0 < min δ η / 2 := half_pos (lt_min hδ hη)
      refine ⟨_, hnear r hr _ h0 ((half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)), ?_⟩
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hnorm _ h0.le]
      exact (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
    have hA'sub : (fun z : ℂ => pt z) '' A' ⊆ half \ ((p.map g).part 0 t).trace := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.2, rfl⟩, hsub hz.1⟩
    have hpre : IsPreconnected ((fun z : ℂ => pt z) '' A') :=
      hconv.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hz0 : ((0:ℝ):ℂ) + ((δ/2 : ℝ):ℂ)*Complex.I ∈ A' :=
      hnear 0 left_mem_uIcc (δ/2) (half_pos hδ) (half_lt_self hδ)
    have hz0' := mem_image_of_mem (fun z : ℂ => pt z) hz0
    have hcl' : ∀ r ∈ uIcc 0 x, pt (r:ℂ) ∈
        closure (connectedComponentIn (half \ ((p.map g).part 0 t).trace)
          (pt (((0:ℝ):ℂ) + ((δ/2 : ℝ):ℂ)*Complex.I))) := fun r hr =>
      closure_mono (hpre.subset_connectedComponentIn hz0' hA'sub)
        (image_closure_subset_closure_image OnePoint.continuous_coe
          (mem_image_of_mem (fun z : ℂ => pt z) (hcl r hr)))
    refine ⟨hdisj x right_mem_uIcc, by simpa using hdisj 0 left_mem_uIcc, _,
      ⟨_, hA'sub hz0', rfl⟩, hcl' x right_mem_uIcc, by simpa using hcl' 0 left_mem_uIcc⟩
  have h1 : sSup (insert 0 {t ∈ unitInterval |
      availableTogether half (pt (x:ℂ)) (pt 0) (p.map g) t}) = 1 := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (insert_nonempty _ _)
      (fun a ha => ?_) fun w hw => ?_
    · rcases ha with rfl | ha
      · exact zero_le_one
      · exact ha.1.2
    · have h2 : max ((w+1)/2) (1/2) ∈ Ico (0:ℝ) 1 :=
        ⟨le_max_of_le_right (by norm_num), max_lt (by linarith) (by norm_num)⟩
      exact ⟨_, Or.inr ⟨⟨h2.1, h2.2.le⟩, hav' _ h2⟩,
        lt_of_lt_of_le (by linarith : w < (w+1)/2) (le_max_left _ _)⟩
  unfold Curve.toSplit
  rw [h1]
  exact N1_1.part_zero_one _

/-- A chord with the sign guard avoids, after the exchange and the translation, the segment of the
connector. -/
theorem avoid_of_guard422 {K : ℝ} {v : Word} {p : Curve} (hg : Guard422 K v p) {x : ℝ}
    (hx : x ≠ 0) {s : Side} (hs : x ∈ s.ray) (hc : ∀ d ≥ |x|⁻¹, avoid K ≤ v.cum s d) :
    ∀ u ∈ Ico (0:ℝ) 1, ∀ r ∈ uIcc 0 x, translate x (exchange (p.run u)) ≠ pt (r:ℂ) := by
  intro u hu r hr h
  have htop : p.run u ≠ pole := hg.2.2.1 u hu
  obtain ⟨y, hy⟩ : ∃ y : ℂ, p.run u = pt y := by
    rcases h' : p.run u with _ | y
    · exact absurd h' htop
    · exact ⟨y, rfl⟩
  have hy0 : y ≠ 0 := by
    intro h0
    rw [hy, h0] at h
    have e1 : exchange (pt 0) = pole := by
      change dilation (-1) (if (0:ℂ) = 0 then pole else pt (0:ℂ)⁻¹) = _
      rw [if_pos rfl]
      rfl
    rw [e1] at h
    exact OnePoint.infty_ne_coe _ h
  rw [hy, N35_3.exchange_pt hy0] at h
  have h2 : -y⁻¹ + (x:ℂ) = (r:ℂ) := OnePoint.coe_injective h
  have h3 : y = (((x - r)⁻¹ : ℝ) : ℂ) := by
    have h4 : y⁻¹ = ((x - r : ℝ) : ℂ) := by
      push_cast
      linear_combination -h2
    rw [← inv_inv y, h4, Complex.ofReal_inv]
  have hq0 : x - r ≠ 0 := by
    intro h0
    rw [h0] at h3
    exact hy0 (by simpa using h3)
  have hq : 0 < s.sign*(x - r) ∧ |x - r| ≤ |x| := by
    have hs' : 0 < s.sign*x := hs
    rcases lt_or_gt_of_ne hx with hx0 | hx0
    · rw [uIcc_of_ge hx0.le] at hr
      have hq' : x - r < 0 := lt_of_le_of_ne (by linarith [hr.1]) hq0
      have hsn : s.sign < 0 := by
        by_contra h'
        exact absurd hs' (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h') hx0.le))
      refine ⟨mul_pos_of_neg_of_neg hsn hq', ?_⟩
      rw [abs_of_neg hq', abs_of_neg hx0]
      linarith [hr.2]
    · rw [uIcc_of_le hx0.le] at hr
      have hq' : 0 < x - r := lt_of_le_of_ne (by linarith [hr.2]) hq0.symm
      have hsp : 0 < s.sign := pos_of_mul_pos_left hs' hx0.le
      refine ⟨mul_pos hsp hq', ?_⟩
      rw [abs_of_pos hq', abs_of_pos hx0]
      linarith [hr.1]
  have hys : (x - r)⁻¹ ∈ s.ray := by
    show 0 < s.sign*(x - r)⁻¹
    have h5 : s.sign*(x - r)⁻¹ = (s.sign*(x - r))*((x - r)⁻¹*(x - r)⁻¹) := by
      field_simp
    rw [h5]
    exact mul_pos hq.1 (mul_self_pos.2 (inv_ne_zero hq0))
  have hle : |x|⁻¹ ≤ |(x - r)⁻¹| := by
    rw [abs_inv]
    exact inv_anti₀ (abs_pos.2 hq0) hq.2
  refine hg.2.2.2 s |x|⁻¹ (inv_pos.2 (abs_pos.2 hx)) hc u hu _ hys hle ?_
  rw [hy, h3]
  rfl

end IGBlueprint.Lib.N42_2
