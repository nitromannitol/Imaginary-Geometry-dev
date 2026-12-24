import IGBlueprint.Lib.N72_4FinMrgPts

/-!
# Node 72.4, the merging, part 8: after the first contact

`weave`: in the closed half-plane a compact connected set with two real points `a < b` on the left of `x` meets each connected set which contains a real point
between them and comes to `x` (the inversion at `x`, and `N51_3Fin.cross`). `tailStep`: so two curves which return to the left of `x` right after `x` have common
points right after `x`, and they run along each other from `x` on (`Lk.squeeze`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (Lk run_c)

theorem inv_im {x : ℝ} {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (-(z - x)⁻¹).im := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg (by simpa using h) (Complex.normSq_nonneg _)

theorem inv_cont {x : ℝ} {S : Set ℂ} (h : (x:ℂ) ∉ S) : ContinuousOn (fun z : ℂ => -(z - x)⁻¹) S := by
  refine ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun z hz e => h ?_)
  rwa [← sub_eq_zero.1 e]

/-- **Two interlaced sets meet.** -/
theorem weave {M S : Set ℂ} (hM : IsCompact M) (hMc : IsPreconnected M) (hM0 : ∀ z ∈ M, 0 ≤ z.im) (hS : IsPreconnected S) (hS0 : ∀ z ∈ S, 0 ≤ z.im)
    {x a u b : ℝ} (hxM : (x:ℂ) ∉ M) (hxS : (x:ℂ) ∉ S) (hxc : (x:ℂ) ∈ closure S) (ha : (a:ℂ) ∈ M) (hu : (u:ℂ) ∈ S) (hb : (b:ℂ) ∈ M)
    (hau : a < u) (hub : u < b) (hbx : b < x) : (S ∩ M).Nonempty := by
  by_contra hne
  have hd : Disjoint S M := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  set g : ℂ → ℂ := fun z => -(z - x)⁻¹ with hg
  have hinj : Function.Injective g := fun z w h => by
    have h1 : (z - x)⁻¹ = (w - x)⁻¹ := neg_injective h
    exact sub_left_injective (inv_injective h1)
  have hr : ∀ y : ℝ, g y = (((x - y)⁻¹ : ℝ) : ℂ) := fun y => by
    simp only [hg]; push_cast; rw [← inv_neg, neg_sub]
  have hMg := hM.image_of_continuousOn (inv_cont hxM)
  obtain ⟨R, hR⟩ := hMg.isBounded.exists_norm_le
  have hR1 : 0 < |R| + 1 := by positivity
  obtain ⟨w, hw, hwx⟩ := Metric.mem_closure_iff.1 hxc (|R| + 1)⁻¹ (inv_pos.2 hR1)
  have h0 : 0 < ‖w - x‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hxS (e ▸ hw))
  have h1 : ‖g w‖ < |R| + 1 := N51_3Fin.cross hMg (hMc.image _ (inv_cont hxM)) (by rintro _ ⟨z, hz, rfl⟩; exact inv_im (hM0 z hz))
    (a := (x-a)⁻¹) (u := (x-u)⁻¹) (b := (x-b)⁻¹) ⟨a, ha, hr a⟩ ⟨b, hb, hr b⟩
    (inv_strictAnti₀ (by linarith) (by linarith)) (inv_strictAnti₀ (by linarith) (by linarith)) (hS.image _ (inv_cont hxS))
    (by rintro _ ⟨z, hz, rfl⟩; exact inv_im (hS0 z hz)) ⟨u, hu, hr u⟩ ((disjoint_image_iff hinj).2 hd)
    (fun z hz => by linarith [hR z hz, le_abs_self R]) ⟨w, hw, rfl⟩
  rw [dist_comm, dist_eq_norm] at hwx
  have h2 : ‖g w‖ = ‖w - x‖⁻¹ := by simp only [hg]; rw [norm_neg, norm_inv]
  rw [h2] at h1
  have h3 := (lt_inv_comm₀ h0 hR1).1 hwx
  linarith

/-- Right after a time a curve is near. -/
theorem near_after {γ : ℝ → Sph} (hγ : Continuous γ) {s x : ℝ} (h : γ s = realPt x) {U : Set Sph} (hU : U ∈ 𝓝 (realPt x)) {η : ℝ} (hη : 0 < η) :
    ∃ η' > 0, η' ≤ η ∧ ∀ q ∈ Icc s (s+η'), γ q ∈ U := by
  obtain ⟨e, he, h1⟩ := Metric.mem_nhds_iff.1 (hγ.continuousAt.preimage_mem_nhds (h ▸ hU))
  refine ⟨min η (e/2), lt_min hη (by linarith), min_le_left _ _, fun q hq => h1 ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hq.1])]
  linarith [hq.2, min_le_right η (e/2)]

/-- The real points right of `y`, seen on the sphere, near `x`. -/
theorem right_nhds {x y : ℝ} (h : y < x) : pt '' {z : ℂ | y < z.re} ∈ 𝓝 (realPt x) :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds ⟨x, by simpa using h, rfl⟩

theorem right_real {y y' : ℝ} (h : realPt y' ∈ pt '' {z : ℂ | y < z.re}) : y < y' := by
  obtain ⟨z, hz, e⟩ := h
  have e' : z = (y' : ℂ) := OnePoint.coe_injective e
  subst e'; simpa using hz

/-- **Part 8.** -/
theorem tailStep : TailStep := by
  intro A C x t tb ρ hA hAh hC hCh ht htb hρ hAx hCx hAl hCl hgo
  have iA : InjOn A.run (Icc 0 1) := hA
  have iC : InjOn C.run (Icc 0 1) := hC
  have hρI : ρ ∈ Icc (0:ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, (ht.2.trans htb).le⟩
  -- common points right after `x`
  have key : ∀ η > 0, ∃ r ∈ Ioo ρ (ρ+η), r < 1 ∧ ∃ q ∈ Ioo t (t+η), q ≤ tb ∧ C.run r = A.run q := by
    intro η hη
    obtain ⟨η₁, h1, h1', h2⟩ := near_after (run_c A) hAx (right_nhds (sub_one_lt x)) (lt_min hη (sub_pos.2 ht.2))
    have h1a := h1'.trans (min_le_left _ _)
    have h1b := h1'.trans (min_le_right _ _)
    obtain ⟨q₂, hq₂, ys, hys, e₂⟩ := hAl η₁ h1
    obtain ⟨η₂, h3, h3', h4⟩ := near_after (run_c C) hCx (right_nhds hys) (lt_min hη (sub_pos.2 hρ.2))
    have h3a := h3'.trans (min_le_left _ _)
    have h3b := h3'.trans (min_le_right _ _)
    obtain ⟨r₁, hr₁, y', hy', e₁⟩ := hCl η₂ h3
    have hy1 : ys < y' := right_real (e₁ ▸ h4 r₁ ⟨hr₁.1.le, hr₁.2.le⟩)
    obtain ⟨η₃, h5, h5', h6⟩ := near_after (run_c A) hAx (right_nhds hy') (sub_pos.2 hq₂.1)
    obtain ⟨q₁, hq₁, y, hy, e₃⟩ := hAl η₃ h5
    have hy2 : y' < y := right_real (e₃ ▸ h6 q₁ ⟨hq₁.1.le, hq₁.2.le⟩)
    have hqq : q₁ < q₂ := by linarith [hq₁.2]
    set M := A.run '' Icc q₁ q₂ with hMd
    set S := C.run '' Ioc ρ r₁ with hSd
    have qI : ∀ q ∈ Icc q₁ q₂, q ∈ Icc (0:ℝ) 1 := fun q hq => ⟨(ht.1.trans hq₁.1).le.trans hq.1, by linarith [hq.2, hq₂.2]⟩
    have rI : ∀ r ∈ Ioc ρ r₁, r ∈ Icc (0:ℝ) 1 := fun r hr => ⟨(hρ.1.trans hr.1).le, by linarith [hr.2, hr₁.2]⟩
    have hMp : pole ∉ M := by
      rintro ⟨q, hq, e⟩
      obtain ⟨z, -, e'⟩ := h2 q ⟨hq₁.1.le.trans hq.1, hq.2.trans hq₂.2.le⟩
      exact OnePoint.coe_ne_infty z (e'.trans e)
    have hSp : pole ∉ S := by
      rintro ⟨r, hr, e⟩
      obtain ⟨z, -, e'⟩ := h4 r ⟨hr.1.le, hr.2.trans hr₁.2.le⟩
      exact OnePoint.coe_ne_infty z (e'.trans e)
    have hMcl : IsClosed M := (isCompact_Icc.image (run_c A)).isClosed
    obtain ⟨w, ⟨r, hr, er⟩, q, hq, eq⟩ := weave (M := pt ⁻¹' M) (S := pt ⁻¹' S) (x := x) (a := ys) (u := y') (b := y)
      (N67_2Fin.pre_comp hMcl hMp) (N67_2Fin.pre_conn (isPreconnected_Icc.image _ (run_c A).continuousOn) hMp)
      (fun z ⟨q, hq, e⟩ => N1_1.mem_closure_half (hAh ⟨q, qI q hq, e⟩))
      (N67_2Fin.pre_conn (isPreconnected_Ioc.image _ (run_c C).continuousOn) hSp)
      (fun z ⟨r, hr, e⟩ => N1_1.mem_closure_half (hCh ⟨r, rI r hr, e⟩))
      (fun ⟨q, hq, e⟩ => by
        have := iA (qI q hq) htI (e.trans hAx.symm)
        linarith [hq.1, hq₁.1])
      (fun ⟨r, hr, e⟩ => by
        have := iC (rI r hr) hρI (e.trans hCx.symm)
        linarith [hr.1])
      (by
        have hcl := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage (OnePoint.continuous_coe (X := ℂ)) S
        refine (hcl ▸ ?_ : (x:ℂ) ∈ closure ((OnePoint.some : ℂ → Sph) ⁻¹' S))
        show realPt x ∈ closure S
        rw [← hCx]
        refine image_closure_subset_closure_image (run_c C) ⟨ρ, ?_, rfl⟩
        rw [closure_Ioc hr₁.1.ne]; exact ⟨le_rfl, hr₁.1.le⟩)
      ⟨q₂, ⟨hqq.le, le_rfl⟩, e₂⟩ ⟨r₁, ⟨hr₁.1, le_rfl⟩, e₁⟩ ⟨q₁, ⟨le_rfl, hqq.le⟩, e₃⟩ hy1 hy2 hy
    exact ⟨r, ⟨hr.1, by linarith [hr.2, hr₁.2]⟩, by linarith [hr.2, hr₁.2], q, ⟨hq₁.1.trans_le hq.1, by linarith [hq.2, hq₂.2]⟩,
      by linarith [hq.2, hq₂.2], er.trans eq.symm⟩
  obtain ⟨r, hr, hr1, q, hq, hqb, e⟩ := key 1 one_pos
  obtain ⟨r', hr', hl⟩ := hgo r ⟨hr.1, hr1⟩ q ⟨hq.1, hqb⟩ e
  have hρr : ρ < r' := hr.1.trans_le hr'.1
  refine ⟨r', ⟨hρr, hr'.2⟩, Lk.squeeze (hCx.trans hAx.symm) hρr ht.2 fun ε hε => ?_⟩
  obtain ⟨r₂, hr₂, hr21, q₂, hq₂, hqb₂, e₂⟩ := key ε hε
  obtain ⟨r₃, hr₃, hl₂⟩ := hgo r₂ ⟨hr₂.1, hr21⟩ q₂ ⟨hq₂.1, hqb₂⟩ e₂
  have h3 : r₃ = r' := iC ⟨(hρ.1.trans hr₂.1).le.trans hr₃.1, hr₃.2.le⟩ ⟨(hρ.1.trans hρr).le, hr'.2.le⟩ (hl₂.top.trans hl.top.symm)
  exact ⟨r₂, ⟨hr₂.1.le, hr₂.2.le⟩, q₂, ⟨hq₂.1.le, hq₂.2.le⟩, h3 ▸ hl₂⟩

end IGBlueprint.Lib.N72_4Fin.Mg
