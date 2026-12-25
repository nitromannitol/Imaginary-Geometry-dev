import IGBlueprint.Lib.PrintedP4WholeInputs
import IGBlueprint.Lib.P4R1DGlue
import IGBlueprint.Lib.N4_1CorrA

/-!
# Gluing when the sets reach infinity

`F` is closed and is the union of the real line and finitely many connected sets `S j`. A set `S j`
may run to infinity without meeting the real line, so `F` may have components which are not compact;
their union is `wideSet F`. A harmonic function of logarithmic growth on a component of the complement
of `F`, which tends to zero at the circle in every chart of the complement of a compact component and of
`wideSet F`, vanishes (`eqOn_zero_of_ends`).

The proof moves a real point `x₀` to infinity by `z ↦ (x₀ - z)⁻¹`, which keeps the upper half plane and
sends infinity to `0`, and uses `eqOn_zero_of_components`. The point is chosen off a countable set, so
that every point of a set `S j` which meets the real line is still joined to the real line in
`S j \ {x₀}`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.P4R1D
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Joining a point to the real line -/

/-- A path, possibly with countably many limit points added: off a countable set of real points `x₀`,
every point of the set is joined to the real line without passing through `x₀`, as soon as the set
meets the real line. -/
theorem joined_of_path {S : Set ℂ} {P : ℝ → ℂ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hP : ContinuousOn P J) (h1 : P '' J ⊆ S) (h2 : S ⊆ closure (P '' J))
    (h3 : (S \ P '' J).Countable)
    (h4 : ∀ v ∈ S \ P '' J, v.im ≠ 0 → ∃ c ∈ J,
      (v ∈ closure (P '' (J ∩ Iic c)) ∧ ∀ t ∈ J ∩ Iic c, (P t).im ≠ 0) ∨
      (v ∈ closure (P '' (J ∩ Ici c)) ∧ ∀ t ∈ J ∩ Ici c, (P t).im ≠ 0)) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ x0 ∉ E, (∃ y : ℝ, (y : ℂ) ∈ S) → ∀ v ∈ S, v ≠ (x0 : ℂ) →
      ∃ T ⊆ S \ {(x0 : ℂ)}, IsPreconnected T ∧ v ∈ T ∧ ∃ y : ℝ, (y : ℂ) ∈ T := by
  set O : Set ℝ := J ∩ {t | (P t).im ≠ 0} with hOd
  set E : Set ℝ := Complex.re '' (S \ P '' J) ∪ ⋃ q : ℚ,
    {(P (sInf (connectedComponentIn O q))).re, (P (sSup (connectedComponentIn O q))).re} with hEd
  refine ⟨E, (h3.image _).union (countable_iUnion fun q => (toFinite _).countable),
    fun x0 hx0 hS v hv hvx => ?_⟩
  -- the excursions from the real line
  have hex : ∀ t ∈ O, ∃ T ⊆ S \ {(x0 : ℂ)}, IsPreconnected T ∧ P '' connectedComponentIn O t ⊆ T ∧
      ∃ y : ℝ, (y : ℂ) ∈ T := by
    intro t ht
    set K := connectedComponentIn O t with hKd
    have hKO : K ⊆ O := connectedComponentIn_subset _ _
    have hKJ : K ⊆ J := hKO.trans inter_subset_left
    have htK : t ∈ K := mem_connectedComponentIn ht
    have hKpc : IsPreconnected K := isPreconnected_connectedComponentIn
    have hKoc : K.OrdConnected := hKpc.ordConnected
    have hne : ∀ s ∈ K, P s ≠ (x0 : ℂ) := fun s hs h => (hKO hs).2 (by rw [h]; simp)
    by_cases hall : J ⊆ K
    · obtain ⟨y, hy⟩ := hS
      have hyP : (y : ℂ) ∉ P '' J := by
        rintro ⟨s, hs, e⟩
        exact (hKO (hall hs)).2 (by rw [e]; simp)
      have hyx : (y : ℂ) ≠ x0 := fun h => by
        refine hx0 (Or.inl ⟨(y : ℂ), ⟨hy, hyP⟩, ?_⟩)
        rw [h, Complex.ofReal_re]
      have hPJ : IsPreconnected (P '' J) := (isPreconnected_iff_ordConnected.2 hJ).image P hP
      refine ⟨insert (y : ℂ) (P '' J), ?_, ?_, ?_, y, mem_insert _ _⟩
      · rintro w (rfl | ⟨s, hs, rfl⟩)
        · exact ⟨hy, hyx⟩
        · exact ⟨h1 (mem_image_of_mem P hs), hne s (hall hs)⟩
      · exact hPJ.subset_closure (subset_insert _ _) (insert_subset (h2 hy) subset_closure)
      · exact (image_mono hKJ).trans (subset_insert _ _)
    obtain ⟨s, hsJ, hsK⟩ := not_subset.1 hall
    -- `K` has two points
    have hrel : ∀ c ∈ O, ∃ δ > 0, ∀ c' ∈ J, dist c' c < δ → c' ∈ O := by
      intro c hc
      have h := (hP c hc.1).eventually
        ((isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hc.2)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
      exact ⟨δ, hδ, fun c' hc' hd => ⟨hc', hsub ⟨hd, hc'⟩⟩⟩
    have hstep : ∀ c ∈ K, ∀ e ∈ J, e ≠ c → ∃ c' ∈ K, c' ∈ uIcc c e ∧ c' ≠ c := by
      intro c hc e he hec
      obtain ⟨δ, hδ, hsub⟩ := hrel c (hKO hc)
      obtain ⟨c', hcc', hc'e, hd⟩ : ∃ c', c' ≠ c ∧ c' ∈ uIcc c e ∧ uIcc c c' ⊆ ball c δ := by
        rcases lt_or_gt_of_ne hec with h | h
        · refine ⟨max (c - δ / 2) e, (max_lt (by linarith) h).ne, ?_, ?_⟩
          · rw [uIcc_of_ge h.le]
            exact ⟨le_max_right _ _, max_le (by linarith) h.le⟩
          · rw [uIcc_of_ge (max_le (by linarith) h.le), Real.ball_eq_Ioo]
            have := le_max_left (c - δ / 2) e
            exact fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
        · refine ⟨min (c + δ / 2) e, (lt_min (by linarith) h).ne', ?_, ?_⟩
          · rw [uIcc_of_le h.le]
            exact ⟨le_min (by linarith) h.le, min_le_right _ _⟩
          · rw [uIcc_of_le (le_min (by linarith) h.le), Real.ball_eq_Ioo]
            have := min_le_left (c + δ / 2) e
            exact fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hJsub : uIcc c c' ⊆ J := by
        refine (hJ.uIcc_subset (hKJ hc) ?_)
        exact hJ.uIcc_subset (hKJ hc) he hc'e
      have hOsub : uIcc c c' ⊆ O := fun w hw => hsub w (hJsub hw) (hd hw)
      have h := (isPreconnected_uIcc (a := c) (b := c')).subset_connectedComponentIn left_mem_uIcc hOsub
      rw [← connectedComponentIn_eq hc] at h
      exact ⟨c', h right_mem_uIcc, hc'e, hcc'⟩
    have hsne : s ≠ t := fun h => hsK (h ▸ htK)
    obtain ⟨t', ht'K, -, ht't⟩ := hstep t htK s hsJ hsne
    obtain ⟨q, hqK⟩ : ∃ q : ℚ, (q : ℝ) ∈ K := by
      have hlt : min t t' < max t t' := min_lt_max.2 ht't.symm
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, hKoc.uIcc_subset htK ht'K ⟨hq1.le, hq2.le⟩⟩
    have hqc : connectedComponentIn O q = K := (connectedComponentIn_eq hqK).symm
    -- an end of `K` in `J`, at which the path is real
    obtain ⟨c, hcJ, hccl, hcK, hcE⟩ : ∃ c ∈ J, c ∈ closure K ∧ c ∉ K ∧ (P c).re ∈ E := by
      have main : ∀ c, c ∈ uIcc t s → c ∈ closure K → (∀ w ∈ K, c ∈ uIcc w s) →
          (c = sInf K ∨ c = sSup K) → ∃ c ∈ J, c ∈ closure K ∧ c ∉ K ∧ (P c).re ∈ E := by
        intro c hc hccl hbet hend
        have hcJ : c ∈ J := hJ.uIcc_subset (hKJ htK) hsJ hc
        have hcK : c ∉ K := by
          intro hcK
          have hsc : s ≠ c := fun h => hsK (h ▸ hcK)
          obtain ⟨c', hc'K, hc', hc'c⟩ := hstep c hcK s hsJ hsc
          have h := hbet c' hc'K
          rcases le_total c s with hcs | hcs
          · rw [uIcc_of_le hcs] at hc'
            rcases le_total c' s with h' | h'
            · rw [uIcc_of_le h'] at h
              exact hc'c (le_antisymm h.1 hc'.1)
            · exact hc'c (by
                have : c' = s := le_antisymm hc'.2 h'
                exact absurd (this ▸ hc'K) hsK)
          · rw [uIcc_of_ge hcs] at hc'
            rcases le_total s c' with h' | h'
            · rw [uIcc_of_ge h'] at h
              exact hc'c (le_antisymm hc'.2 h.2)
            · exact hc'c (by
                have : c' = s := le_antisymm h' hc'.1
                exact absurd (this ▸ hc'K) hsK)
        refine ⟨c, hcJ, hccl, hcK, Or.inr (mem_iUnion.2 ⟨q, ?_⟩)⟩
        rw [hqc]
        rcases hend with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h]; rfl)
      rcases lt_or_gt_of_ne hsne with h | h
      · have hlb : ∀ w ∈ K, s < w := fun w hw => by
          by_contra hcon
          exact hsK (hKoc.uIcc_subset hw htK (by
            rw [uIcc_of_le ((not_lt.1 hcon).trans h.le)]
            exact ⟨not_lt.1 hcon, h.le⟩))
        have hbdd : BddBelow K := ⟨s, fun w hw => (hlb w hw).le⟩
        refine main (sInf K) ?_ (csInf_mem_closure ⟨t, htK⟩ hbdd) (fun w hw => ?_) (Or.inl rfl)
        · rw [uIcc_of_ge h.le]
          exact ⟨le_csInf ⟨t, htK⟩ fun w hw => (hlb w hw).le, csInf_le hbdd htK⟩
        · rw [uIcc_of_ge (hlb w hw).le]
          exact ⟨le_csInf ⟨t, htK⟩ fun w hw => (hlb w hw).le, csInf_le hbdd hw⟩
      · have hub : ∀ w ∈ K, w < s := fun w hw => by
          by_contra hcon
          exact hsK (hKoc.uIcc_subset htK hw (by
            rw [uIcc_of_le (h.le.trans (not_lt.1 hcon))]
            exact ⟨h.le, not_lt.1 hcon⟩))
        have hbdd : BddAbove K := ⟨s, fun w hw => (hub w hw).le⟩
        refine main (sSup K) ?_ (csSup_mem_closure ⟨t, htK⟩ hbdd) (fun w hw => ?_) (Or.inr rfl)
        · rw [uIcc_of_le h.le]
          exact ⟨le_csSup hbdd htK, csSup_le ⟨t, htK⟩ fun w hw => (hub w hw).le⟩
        · rw [uIcc_of_le (hub w hw).le]
          exact ⟨le_csSup hbdd hw, csSup_le ⟨t, htK⟩ fun w hw => (hub w hw).le⟩
    have hcim : (P c).im = 0 := by
      by_contra h
      have hcO : c ∈ O := ⟨hcJ, h⟩
      have hpc : IsPreconnected (insert c K) :=
        hKpc.subset_closure (subset_insert _ _) (insert_subset hccl subset_closure)
      exact hcK (hpc.subset_connectedComponentIn (mem_insert_of_mem _ htK)
        (insert_subset hcO hKO) (mem_insert _ _))
    have hPc : P c = ((P c).re : ℂ) := Complex.ext (by simp) (by simp [hcim])
    have hsubJ : insert c K ⊆ J := insert_subset hcJ hKJ
    have hpc : IsPreconnected (insert c K) :=
      hKpc.subset_closure (subset_insert _ _) (insert_subset hccl subset_closure)
    refine ⟨P '' insert c K, ?_, hpc.image P (hP.mono hsubJ), image_mono (subset_insert _ _),
      (P c).re, c, mem_insert _ _, hPc⟩
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨h1 (mem_image_of_mem P (hsubJ hw)), ?_⟩
    rcases hw with rfl | hw
    · intro h
      have h' : (P w).re = x0 := by rw [mem_singleton_iff.1 h, Complex.ofReal_re]
      exact hx0 (h' ▸ hcE)
    · exact hne w hw
  rcases eq_or_ne v.im 0 with hvi | hvi
  · have e : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [hvi])
    exact ⟨{v}, singleton_subset_iff.2 ⟨hv, hvx⟩, isPreconnected_singleton, rfl, v.re, e.symm⟩
  by_cases hvP : v ∈ P '' J
  · obtain ⟨t, ht, rfl⟩ := hvP
    have htO : t ∈ O := ⟨ht, hvi⟩
    obtain ⟨T, hT, hTc, hsub, hy⟩ := hex t htO
    exact ⟨T, hT, hTc, hsub (mem_image_of_mem P (mem_connectedComponentIn htO)), hy⟩
  obtain ⟨c, hcJ, hc⟩ := h4 v ⟨hv, hvP⟩ hvi
  obtain ⟨A, hAJ, hApc, hcA, hvA, hAim⟩ : ∃ A ⊆ J, IsPreconnected A ∧ c ∈ A ∧ v ∈ closure (P '' A) ∧
      ∀ t ∈ A, (P t).im ≠ 0 := by
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨J ∩ Iic c, inter_subset_left, (hJ.inter ordConnected_Iic).isPreconnected,
        ⟨hcJ, self_mem_Iic⟩, h, h'⟩
    · exact ⟨J ∩ Ici c, inter_subset_left, (hJ.inter ordConnected_Ici).isPreconnected,
        ⟨hcJ, self_mem_Ici⟩, h, h'⟩
  have hAO : A ⊆ O := fun t ht => ⟨hAJ ht, hAim t ht⟩
  obtain ⟨T, hT, hTc, hsub, y, hy⟩ := hex c (hAO hcA)
  have hvT : v ∈ closure T :=
    closure_mono ((image_mono (hApc.subset_connectedComponentIn hcA hAO)).trans hsub) hvA
  exact ⟨insert v T, insert_subset ⟨hv, hvx⟩ hT,
    hTc.subset_closure (subset_insert _ _) (insert_subset hvT subset_closure), mem_insert _ _,
    y, mem_insert_of_mem _ hy⟩

/-! ### The change of variable -/

/-- `z ↦ (x₀ - z)⁻¹`, a bijection of the plane which sends `x₀` to `0`. -/
def umfMob (x0 : ℝ) : ℂ ≃ ℂ where
  toFun z := ((x0 : ℂ) - z)⁻¹
  invFun w := (x0 : ℂ) - w⁻¹
  left_inv z := by simp
  right_inv w := by simp

theorem umfMob_apply (x0 : ℝ) (z : ℂ) : umfMob x0 z = ((x0 : ℂ) - z)⁻¹ := rfl

theorem umfMob_symm (x0 : ℝ) (w : ℂ) : (umfMob x0).symm w = (x0 : ℂ) - w⁻¹ := rfl

theorem umfMob_x0 (x0 : ℝ) : umfMob x0 (x0 : ℂ) = 0 := by simp [umfMob_apply]

theorem umfMob_symm_zero (x0 : ℝ) : (umfMob x0).symm 0 = (x0 : ℂ) := by simp [umfMob_symm]

theorem umfMob_eq_zero {x0 : ℝ} {z : ℂ} : umfMob x0 z = 0 ↔ z = x0 := by
  rw [← umfMob_x0 x0, (umfMob x0).injective.eq_iff]

theorem umfMob_cont (x0 : ℝ) : ContinuousOn (umfMob x0) {(x0 : ℂ)}ᶜ :=
  (continuousOn_const.sub continuousOn_id).inv₀ fun _ hz => sub_ne_zero.2 (Ne.symm hz)

theorem umfMob_symm_differentiableOn (x0 : ℝ) : DifferentiableOn ℂ (umfMob x0).symm {0}ᶜ :=
  (differentiableOn_const _).sub (differentiableOn_id.inv fun _ hw => hw)

theorem umfMob_range (x0 : ℝ) : umfMob x0 '' range Complex.ofReal = range Complex.ofReal := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨(x0 - y)⁻¹, by simp [umfMob_apply]⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨x0 - y⁻¹, rfl⟩, by simp [umfMob_apply]⟩

theorem umfMob_isClosed {x0 : ℝ} {T : Set ℂ} (hT : IsClosed T) (h : (x0 : ℂ) ∈ T) :
    IsClosed (umfMob x0 '' T) := by
  rw [← isOpen_compl_iff, ← image_compl_eq (umfMob x0).bijective, Equiv.image_eq_preimage_symm]
  have e : (umfMob x0).symm ⁻¹' Tᶜ = {0}ᶜ ∩ (umfMob x0).symm ⁻¹' Tᶜ := by
    refine (inter_eq_self_of_subset_right ?_).symm
    intro w hw h0
    refine hw ?_
    rw [mem_singleton_iff.1 h0, umfMob_symm_zero]
    exact h
  rw [e]
  exact (umfMob_symm_differentiableOn x0).continuousOn.isOpen_inter_preimage isOpen_compl_singleton
    hT.isOpen_compl

theorem umfMob_symm_isClosed {x0 : ℝ} {T : Set ℂ} (hT : IsClosed T) (h : (0 : ℂ) ∈ T) :
    IsClosed ((umfMob x0).symm '' T) := by
  rw [← isOpen_compl_iff, ← image_compl_eq (umfMob x0).symm.bijective, Equiv.image_eq_preimage_symm,
    Equiv.symm_symm]
  have e : umfMob x0 ⁻¹' Tᶜ = {(x0 : ℂ)}ᶜ ∩ umfMob x0 ⁻¹' Tᶜ := by
    refine (inter_eq_self_of_subset_right ?_).symm
    intro z hz h0
    refine hz ?_
    rw [mem_singleton_iff.1 h0, umfMob_x0]
    exact h
  rw [e]
  exact (umfMob_cont x0).isOpen_inter_preimage isOpen_compl_singleton hT.isOpen_compl

/-- The components of a set off `x₀` move with the set. -/
theorem umfMob_component {x0 : ℝ} {A : Set ℂ} (hA : (x0 : ℂ) ∉ A) {z : ℂ} (hz : z ∈ A) :
    connectedComponentIn (umfMob x0 '' A) (umfMob x0 z) = umfMob x0 '' connectedComponentIn A z := by
  have hAx : A ⊆ {(x0 : ℂ)}ᶜ := fun a ha h => hA (mem_singleton_iff.1 h ▸ ha)
  refine Subset.antisymm ?_ ?_
  · set T := connectedComponentIn (umfMob x0 '' A) (umfMob x0 z) with hT
    have hTA : T ⊆ umfMob x0 '' A := connectedComponentIn_subset _ _
    have hT0 : T ⊆ {0}ᶜ := fun w hw h0 => by
      obtain ⟨a, ha, e⟩ := hTA hw
      rw [mem_singleton_iff.1 h0, umfMob_eq_zero] at e
      exact hA (e ▸ ha)
    have h1 : IsPreconnected ((umfMob x0).symm '' T) := isPreconnected_connectedComponentIn.image _
      ((umfMob_symm_differentiableOn x0).continuousOn.mono hT0)
    have h2 : (umfMob x0).symm '' T ⊆ connectedComponentIn A z := by
      refine h1.subset_connectedComponentIn ⟨umfMob x0 z,
        mem_connectedComponentIn (mem_image_of_mem _ hz), Equiv.symm_apply_apply _ _⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hTA hw
      rwa [Equiv.symm_apply_apply]
    exact fun w hw => ⟨_, h2 (mem_image_of_mem _ hw), Equiv.apply_symm_apply _ _⟩
  · exact (isPreconnected_connectedComponentIn.image _
      ((umfMob_cont x0).mono ((connectedComponentIn_subset _ _).trans hAx))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono (connectedComponentIn_subset _ _))

/-! ### Two facts about charts -/

/-- A segment which leaves an open set meets its frontier. -/
theorem umf_cross {W : Set ℂ} (hW : IsOpen W) {x y : ℂ} (hx : x ∈ W) (hy : y ∉ W) :
    ∃ p ∈ frontier W, dist x p ≤ dist x y := by
  by_contra hcon
  push Not at hcon
  have h1 := (convex_segment (𝕜 := ℝ) x y).isPreconnected.subset_of_closure_inter_subset hW
    ⟨x, left_mem_segment _ _ _, hx⟩ fun w hw => by
      by_contra h2
      have h3 := hcon w (hW.frontier_eq ▸ ⟨hw.1, h2⟩)
      have h4 := dist_add_dist_of_mem_segment hw.2
      linarith [dist_nonneg (x := w) (y := y)]
  exact hy (h1 (right_mem_segment _ _ _))

/-- The disc is not mapped conformally onto a set which surrounds a point it does not contain. -/
theorem umf_no_disc {g : ℂ → ℂ} {W : Set ℂ} (hg : IsConformalBijection g (ball 0 1) W) {p : ℂ} {R : ℝ}
    (hp : p ∉ W) (hpR : ‖p‖ < R) (hR : sphere (0 : ℂ) R ⊆ W) : False := by
  have hR0 : 0 < R := (norm_nonneg p).trans_lt hpR
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := hg.1.analyticOnNhd isOpen_ball
  have hne : ∀ t ∈ ball (0 : ℂ) 1, g t - p ≠ 0 := fun t ht h =>
    hp (sub_eq_zero.1 h ▸ hg.2.mapsTo ht)
  have hf : DifferentiableOn ℂ (fun t => deriv g t / (g t - p)) (ball 0 1) :=
    (hga.deriv.differentiableOn).div (hg.1.sub_const p) hne
  obtain ⟨L, hL⟩ := hf.isExactOn_ball
  -- `g - p` is a constant times `exp L`
  set q : ℂ → ℂ := fun t => (g t - p) * Complex.exp (-L t) with hq
  have hqd : ∀ t ∈ ball (0 : ℂ) 1, HasDerivAt q 0 t := by
    intro t ht
    have h1 : HasDerivAt g (deriv g t) t := (hga t ht).differentiableAt.hasDerivAt
    have h2 : HasDerivAt q (deriv g t * Complex.exp (-L t)
        + (g t - p) * (Complex.exp (-L t) * -(deriv g t / (g t - p)))) t :=
      (h1.sub_const p).mul (hL t ht).neg.cexp
    have e : deriv g t * Complex.exp (-L t)
        + (g t - p) * (Complex.exp (-L t) * -(deriv g t / (g t - p))) = 0 := by
      field_simp [hne t ht]
      ring
    rw [e] at h2
    exact h2
  have hqc : ∀ t ∈ ball (0 : ℂ) 1, q t = q 0 := by
    intro t ht
    refine (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hqd s hs).differentiableAt.differentiableWithinAt) (fun s hs => ?_) ht
      (mem_ball_self one_pos)
    rw [fderivWithin_of_isOpen isOpen_ball hs, (hqd s hs).hasFDerivAt.fderiv]
    ext
    simp
  have h0 : q 0 ≠ 0 := mul_ne_zero (hne 0 (mem_ball_self one_pos)) (Complex.exp_ne_zero _)
  -- the inverse is continuous
  set h := Function.invFunOn g (ball 0 1) with hh
  have hopen : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (g '' s) := by
    rcases hga.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h
    · have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; norm_num
      have h2 := hg.2.injOn h1 (mem_ball_self one_pos) ((hw _ h1).trans (hw 0 (mem_ball_self one_pos)).symm)
      norm_num at h2
    · exact h
  have hW : IsOpen W := hg.2.image_eq ▸ hopen _ subset_rfl isOpen_ball
  have hinv : ∀ w ∈ W, h w ∈ ball (0 : ℂ) 1 ∧ g (h w) = w := fun w hw =>
    ⟨Function.invFunOn_mem (hg.2.surjOn hw), Function.invFunOn_eq (hg.2.surjOn hw)⟩
  have hhc : ∀ w ∈ W, ContinuousAt h w := by
    intro w hw
    refine _root_.continuousAt_def.2 fun A hA => ?_
    obtain ⟨B, hBA, hBo, hwB⟩ := _root_.mem_nhds_iff.1 hA
    refine mem_of_superset ((hopen (B ∩ ball 0 1) inter_subset_right (hBo.inter isOpen_ball)).mem_nhds
      ⟨h w, ⟨hwB, (hinv w hw).1⟩, (hinv w hw).2⟩) ?_
    rintro _ ⟨t, ⟨htB, ht⟩, rfl⟩
    have e : h (g t) = t := hg.2.injOn.leftInvOn_invFunOn ht
    exact mem_preimage.2 (e.symm ▸ hBA htB)
  have hder : ∀ w ∈ sphere (0 : ℂ) R, HasDerivWithinAt (fun w => L (h w)) (w - p)⁻¹
      (sphere (0 : ℂ) R) w := by
    intro w hw
    have hwW := hR hw
    have hwp : w - p ≠ 0 := sub_ne_zero.2 fun e => hp (e ▸ hwW)
    set m : ℂ → ℂ := fun y => L (h (q 0 * y + p)) with hm
    set y₀ := (w - p) / q 0 with hy₀
    have hy : q 0 * y₀ + p = w := by
      rw [hy₀, mul_div_cancel₀ _ h0, sub_add_cancel]
    have haff : ContinuousAt (fun y : ℂ => q 0 * y + p) y₀ := by fun_prop
    have hmc : ContinuousAt m y₀ := by
      have h1 : ContinuousAt (fun w => L (h w)) w :=
        (hL _ (hinv w hwW).1).continuousAt.comp (hhc w hwW)
      exact ContinuousAt.comp (g := fun w => L (h w)) (by rw [hy]; exact h1) haff
    have hme : ∀ᶠ y in 𝓝 y₀, Complex.exp (m y) = y := by
      have h1 : ∀ᶠ y in 𝓝 y₀, q 0 * y + p ∈ W := haff.preimage_mem_nhds (by rw [hy]; exact hW.mem_nhds hwW)
      filter_upwards [h1] with y hy1
      have h2 := hqc _ (hinv _ hy1).1
      change (g (h (q 0 * y + p)) - p) * Complex.exp (-L (h (q 0 * y + p))) = q 0 at h2
      rw [(hinv _ hy1).2, add_sub_cancel_right] at h2
      rw [Complex.exp_neg, mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at h2
      exact (mul_left_cancel₀ h0 h2).symm
    have hmd : HasDerivAt m y₀⁻¹ y₀ := by
      have h1 : Complex.exp (m y₀) = y₀ := hme.self_of_nhds
      have h2 := HasDerivAt.of_local_left_inverse hmc (Complex.hasDerivAt_exp (m y₀))
        (Complex.exp_ne_zero _) hme
      rwa [h1] at h2
    have h3 : HasDerivAt (fun w => (w - p) / q 0) (q 0)⁻¹ w := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id w).sub_const p).mul_const (q 0)⁻¹
    have h4 := HasDerivAt.comp w (h₂ := m) (h := fun w => (w - p) / q 0) hmd h3
    have e : (fun w => L (h w)) = m ∘ fun w => (w - p) / q 0 := by
      funext z
      simp only [Function.comp_apply, hm, mul_div_cancel₀ _ h0, sub_add_cancel]
    have e' : y₀⁻¹ * (q 0)⁻¹ = (w - p)⁻¹ := by
      rw [hy₀, inv_div]
      field_simp
    rw [e', ← e] at h4
    exact h4.hasDerivWithinAt
  have h1 := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR0.le hder
  have h2 := circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := p) (R := R)
    (mem_ball_zero_iff.2 hpR)
  rw [h2] at h1
  exact Complex.two_pi_I_ne_zero h1

/-- The disc automorphism which exchanges `0` and `a`. -/
theorem umf_swap {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ σ : ℂ → ℂ, σ 0 = a ∧ (∀ w, ‖w‖ ≤ 1 → σ (σ w) = w ∧ DifferentiableAt ℂ σ w) ∧
      (∀ w, ‖w‖ < 1 → ‖σ w‖ < 1) ∧ ∀ w, ‖w‖ = 1 → ‖σ w‖ = 1 := by
  set σ : ℂ → ℂ := fun w => (a - w) / (1 - conj a * w) with hσ
  have hden : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - conj a * w ≠ 0 := fun w hw h => by
    have h1 : ‖conj a * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt ha
    rw [← sub_eq_zero.1 h, norm_one] at h1
    exact lt_irrefl _ h1
  have hsq : ∀ w : ℂ, Complex.normSq (1 - conj a * w) - Complex.normSq (a - w)
      = (1 - Complex.normSq a) * (1 - Complex.normSq w) := fun w => by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have ha' : 0 < 1 - Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  have hnorm : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖σ w‖ ^ 2
      = 1 - (1 - Complex.normSq a) * (1 - ‖w‖ ^ 2) / Complex.normSq (1 - conj a * w) := by
    intro w hw
    have h0 : Complex.normSq (1 - conj a * w) ≠ 0 := by
      rw [Ne, Complex.normSq_eq_zero]; exact hden w hw
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← hsq w, sub_div, div_self h0]
    simp only [hσ, Complex.normSq_div]
    ring
  refine ⟨σ, by simp [hσ], fun w hw => ⟨?_, ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · have h0 := hden w hw
    have h1 : (1 : ℂ) - conj a * a ≠ 0 := hden a ha.le
    have e1 : a - σ w = w * (1 - conj a * a) / (1 - conj a * w) := by
      simp only [hσ]
      rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]
      ring
    have e2 : 1 - conj a * σ w = (1 - conj a * a) / (1 - conj a * w) := by
      simp only [hσ]
      rw [eq_div_iff h0, sub_mul, mul_assoc, div_mul_cancel₀ _ h0]
      ring
    show (a - σ w) / (1 - conj a * σ w) = w
    rw [e1, e2, div_div_div_cancel_right₀ h0, mul_div_cancel_right₀ _ h1]
  · exact (((differentiableAt_const _).sub differentiableAt_id).div
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)) (hden w hw))
  · have h0 : 0 < Complex.normSq (1 - conj a * w) := Complex.normSq_pos.2 (hden w hw.le)
    have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 := div_pos (mul_pos ha' h1) h0
    have h3 : ‖σ w‖ ^ 2 < 1 := by rw [hnorm w hw.le]; linarith
    nlinarith [norm_nonneg (σ w)]
  · have h3 : ‖σ w‖ ^ 2 = 1 := by rw [hnorm w hw.le, hw]; simp
    nlinarith [norm_nonneg (σ w)]

/-! ### The gluing -/

/-- The boundary condition of `eqOn_zero_of_components`, in every chart of `W`. -/
def UmfEnds (u : ℂ → ℝ) (W : Set ℂ) : Prop :=
  ∀ D : Set ℂ, D = ball 0 1 ∨ D = ball 0 1 \ {0} → ∀ g : ℂ → ℂ, IsConformalBijection g D W →
    ∃ Q : Set ℂ, Q.Finite ∧ ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ∉ Q → Tendsto (fun w => u (g w)) (𝓝[D] ξ) (𝓝 0)

theorem umfEnds_move {u : ℂ → ℝ} {W : Set ℂ} {x0 : ℝ} (hx : (x0 : ℂ) ∉ W) (h : UmfEnds u W) :
    UmfEnds (u ∘ (umfMob x0).symm) (umfMob x0 '' W) := by
  intro D hD g hg
  have h0 : umfMob x0 '' W ⊆ {0}ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ h0
    rw [mem_singleton_iff, umfMob_eq_zero] at h0
    exact hx (h0 ▸ ha)
  refine h D hD ((umfMob x0).symm ∘ g)
    ⟨(umfMob_symm_differentiableOn x0).comp hg.1 fun w hw => h0 (hg.2.mapsTo hw), ?_⟩
  have h1 : BijOn (umfMob x0).symm (umfMob x0 '' W) W := by
    refine ⟨?_, (umfMob x0).symm.injective.injOn, fun w hw =>
      ⟨_, mem_image_of_mem _ hw, Equiv.symm_apply_apply _ _⟩⟩
    rintro _ ⟨a, ha, rfl⟩
    rwa [Equiv.symm_apply_apply]
  exact h1.comp hg.2

/-- The case of a chart of a domain which contains `x₀`: its image surrounds `0`. -/
theorem umfEnds_move_far {u : ℂ → ℝ} {K : Set ℂ} {x0 : ℝ} {z₁ p : ℂ} {R : ℝ}
    (hK : IsClosed K) (hKc : IsPreconnected K) (hKn : K.Nontrivial)
    (hpK : p ∈ K) (hpR : ‖p‖ < R) {W : Set ℂ} (hx : (x0 : ℂ) ∈ W)
    (hW' : umfMob x0 '' W = connectedComponentIn Kᶜ z₁) (hR : sphere (0 : ℂ) R ⊆ umfMob x0 '' W)
    (h : UmfEnds u W) : UmfEnds (u ∘ (umfMob x0).symm) (umfMob x0 '' W) := by
  intro D hD g hg
  have hpW : p ∉ umfMob x0 '' W := by
    rw [hW']
    exact fun h => connectedComponentIn_subset _ _ h hpK
  rcases hD with rfl | rfl
  · exact (umf_no_disc hg hpW hpR hR).elim
  have h0W : (0 : ℂ) ∈ umfMob x0 '' W := ⟨_, hx, umfMob_x0 x0⟩
  obtain ⟨a0, ha0, hga0⟩ := hg.2.surjOn h0W
  have ha1 : ‖a0‖ < 1 := mem_ball_zero_iff.1 ha0.1
  have hinf : Tendsto g (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    collar_chart_puncture hK hKc hKn (hW' ▸ hg)
  have hgne : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, w ≠ a0 → g w ≠ 0 := fun w hw hne h0 =>
    hne (hg.2.injOn hw ha0 (h0.trans hga0.symm))
  set G : ℂ → ℂ := fun w => if w = 0 then (x0 : ℂ) else (umfMob x0).symm (g w) with hG
  have hG0 : G 0 = x0 := if_pos rfl
  have hGw : ∀ w, w ≠ 0 → G w = (umfMob x0).symm (g w) := fun w hw => if_neg hw
  have hback : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, (umfMob x0).symm (g w) ∈ W := by
    intro w hw
    obtain ⟨v, hv, e⟩ := hg.2.mapsTo hw
    rwa [← e, Equiv.symm_apply_apply]
  have hGd : DifferentiableOn ℂ G (ball 0 1 \ {a0}) := by
    have hs : ball (0 : ℂ) 1 \ {a0} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨mem_ball_self one_pos, fun h => ha0.2 h.symm⟩
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1 ⟨?_, ?_⟩
    · intro w hw
      have hw1 : w ∈ ball (0 : ℂ) 1 \ {0} := ⟨hw.1.1, hw.2⟩
      have hgd : DifferentiableAt ℂ g w :=
        hg.1.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw1)
      have h1 := ((umfMob_symm_differentiableOn x0).differentiableAt
        (isOpen_compl_singleton.mem_nhds (hgne w hw1 hw.1.2))).comp w hgd
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_compl_singleton.mem_nhds hw.2] with v hv
      exact hGw v hv
    · rw [continuousAt_iff_punctured_nhds, hG0]
      have h1 : Tendsto (fun w => (x0 : ℂ) - (g w)⁻¹) (𝓝[≠] 0) (𝓝 ((x0 : ℂ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv₀_cobounded.comp hinf)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hGw w hw, umfMob_symm]
  have hGb : BijOn G (ball 0 1 \ {a0}) W := by
    refine ⟨fun w hw => ?_, fun w hw v hv e => ?_, fun v hv => ?_⟩
    · rcases eq_or_ne w 0 with rfl | hw0
      · rwa [hG0]
      · rw [hGw w hw0]
        exact hback w ⟨hw.1, hw0⟩
    · have key : ∀ t ∈ ball (0 : ℂ) 1 \ {a0}, t ≠ 0 → G t ≠ x0 := by
        intro t ht ht0 h
        rw [hGw t ht0, ← umfMob_symm_zero x0] at h
        exact hgne t ⟨ht.1, ht0⟩ ht.2 ((umfMob x0).symm.injective h)
      rcases eq_or_ne w 0 with rfl | hw0 <;> rcases eq_or_ne v 0 with rfl | hv0
      · rfl
      · exact absurd (e.symm.trans hG0) (key v hv hv0)
      · exact absurd (e.trans hG0) (key w hw hw0)
      · rw [hGw w hw0, hGw v hv0] at e
        exact hg.2.injOn ⟨hw.1, hw0⟩ ⟨hv.1, hv0⟩ ((umfMob x0).symm.injective e)
    · rcases eq_or_ne v x0 with rfl | hvx
      · exact ⟨0, ⟨mem_ball_self one_pos, fun h => ha0.2 h.symm⟩, hG0⟩
      obtain ⟨w, hw, e⟩ := hg.2.surjOn (mem_image_of_mem (umfMob x0) hv)
      refine ⟨w, ⟨hw.1, fun h => hvx ?_⟩, ?_⟩
      · rw [mem_singleton_iff.1 h, hga0] at e
        exact umfMob_eq_zero.1 e.symm
      · rw [hGw w hw.2, e, Equiv.symm_apply_apply]
  obtain ⟨σ, hσ0, hσ, hσb, hσs⟩ := umf_swap ha1
  have hσa : σ a0 = 0 := by
    have h := (hσ 0 (by simp)).1
    rwa [hσ0] at h
  have hmap : MapsTo σ (ball 0 1 \ {0}) (ball 0 1 \ {a0}) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
    refine ⟨mem_ball_zero_iff.2 (hσb w hw1), fun h => hw.2 ?_⟩
    rw [mem_singleton_iff, ← (hσ w hw1.le).1, mem_singleton_iff.1 h, hσa]
  have hmap' : MapsTo σ (ball 0 1 \ {a0}) (ball 0 1 \ {0}) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
    refine ⟨mem_ball_zero_iff.2 (hσb w hw1), fun h => hw.2 ?_⟩
    rw [mem_singleton_iff, ← (hσ w hw1.le).1, mem_singleton_iff.1 h, hσ0]
  have hσbij : BijOn σ (ball 0 1 \ {0}) (ball 0 1 \ {a0}) := by
    refine ⟨hmap, fun w hw v hv e => ?_, fun v hv => ⟨σ v, hmap' hv, (hσ v ?_).1⟩⟩
    · have h1 := (hσ w (mem_ball_zero_iff.1 hw.1).le).1
      rw [e, (hσ v (mem_ball_zero_iff.1 hv.1).le).1] at h1
      exact h1.symm
    · exact (mem_ball_zero_iff.1 hv.1).le
  have hchart : IsConformalBijection (G ∘ σ) (ball 0 1 \ {0}) W :=
    ⟨hGd.comp (fun w hw => (hσ w (mem_ball_zero_iff.1 hw.1).le).2.differentiableWithinAt) hmap,
      hGb.comp hσbij⟩
  obtain ⟨Q, hQ, hQt⟩ := h _ (Or.inr rfl) _ hchart
  refine ⟨σ '' Q, hQ.image σ, fun ξ hξ hξQ => ?_⟩
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.1 hξ
  have hη : σ ξ ∉ Q := fun h => hξQ ⟨_, h, (hσ ξ hξ1.le).1⟩
  have h1 := hQt (σ ξ) (mem_sphere_zero_iff_norm.2 (hσs ξ hξ1)) hη
  have hfar : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1 \ {0}] ξ, w ≠ a0 := by
    refine mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds fun h => ?_)
    rw [mem_singleton_iff.1 h] at hξ1
    exact ha1.ne hξ1
  have h2 : Tendsto σ (𝓝[ball (0 : ℂ) 1 \ {0}] ξ) (𝓝[ball (0 : ℂ) 1 \ {0}] (σ ξ)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(hσ ξ hξ1.le).2.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hfar] with w hw hne
    exact hmap' ⟨hw.1, hne⟩
  refine (h1.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have e : σ (σ w) = w := (hσ w (mem_ball_zero_iff.1 hw.1).le).1
  simp only [Function.comp_apply, e, hGw w hw.2, Equiv.symm_apply_apply]

/-! ### Sets in the plane -/

/-- The part of the plane outside a large disc, and a punctured disc, are connected. -/
theorem umf_shell (x : ℂ) {J : Set ℝ} (hJ : IsPreconnected J) (hJ0 : ∀ r ∈ J, 0 ≤ r) :
    IsPreconnected {z : ℂ | ‖z - x‖ ∈ J} := by
  have h : {z : ℂ | ‖z - x‖ ∈ J}
      = (fun p : ℝ × ℝ => x + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) '' (J ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z - x‖, Complex.arg (z - x)), ⟨hz, mem_univ _⟩, ?_⟩
      simp only [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      have e : ‖x + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - x‖ = r := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hJ0 r hr)]
      rw [mem_setOf_eq, e]
      exact hr
  rw [h]
  exact (hJ.prod isPreconnected_univ).image _ (by fun_prop)

/-- A connected open set stays connected when one point is removed. -/
theorem umf_punctured {W : Set ℂ} (hW : IsOpen W) (hWc : IsPreconnected W) (x : ℂ) :
    IsPreconnected (W \ {x}) := by
  by_cases hx : x ∈ W
  swap
  · rwa [diff_singleton_eq_self hx]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hW x hx
  have hP : IsPreconnected (ball x δ \ {x}) := by
    have e : ball x δ \ {x} = {z : ℂ | ‖z - x‖ ∈ Ioo 0 δ} := by
      ext z
      simp [mem_ball, dist_eq_norm, norm_pos_iff, sub_ne_zero, and_comm]
    rw [e]
    exact umf_shell x isPreconnected_Ioo fun r hr => hr.1.le
  have hPW : ball x δ \ {x} ⊆ W \ {x} := diff_subset_diff_left hb
  have key : ∀ U V : Set ℂ, IsOpen U → IsOpen V → Disjoint U V → W \ {x} ⊆ U ∪ V →
      (W \ {x} ∩ V).Nonempty → ball x δ \ {x} ⊆ U → W \ {x} ⊆ V := by
    intro U V hU hV hd hs hne hPU
    have hWx : IsOpen (W \ {x}) := hW.sdiff isClosed_singleton
    have h1 : IsOpen (W \ {x} ∩ U ∪ ball x δ) := (hWx.inter hU).union isOpen_ball
    have h2 : IsOpen (W \ {x} ∩ V) := hWx.inter hV
    have h3 : Disjoint (W \ {x} ∩ U ∪ ball x δ) (W \ {x} ∩ V) := by
      refine Set.disjoint_left.2 fun z hz hzV => ?_
      rcases hz with hz | hz
      · exact Set.disjoint_left.1 hd hz.2 hzV.2
      · exact Set.disjoint_left.1 hd (hPU ⟨hz, hzV.1.2⟩) hzV.2
    have h4 : W ⊆ (W \ {x} ∩ U ∪ ball x δ) ∪ (W \ {x} ∩ V) := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl (Or.inr (hzx ▸ mem_ball_self hδ))
      rcases hs ⟨hz, hzx⟩ with h | h
      · exact Or.inl (Or.inl ⟨⟨hz, hzx⟩, h⟩)
      · exact Or.inr ⟨⟨hz, hzx⟩, h⟩
    rcases hWc.subset_or_subset h1 h2 h3 h4 with h | h
    · obtain ⟨z, hz, hzV⟩ := hne
      exact (Set.disjoint_left.1 h3 (h hz.1) ⟨hz, hzV⟩).elim
    · exact ((h hx).1.2 rfl).elim
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hs hUV
  -- reduce to disjoint open sets inside the punctured set
  have hWx : IsOpen (W \ {x}) := hW.sdiff isClosed_singleton
  set U' := W \ {x} ∩ U with hU'
  set V' := W \ {x} ∩ V with hV'
  have hd : Disjoint U' V' := Set.disjoint_left.2 fun z h1 h2 =>
    (Set.eq_empty_iff_forall_notMem.1 hUV z) ⟨h1.1, h1.2, h2.2⟩
  have hs' : W \ {x} ⊆ U' ∪ V' := fun z hz => (hs hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  by_cases hVne : (W \ {x} ∩ V').Nonempty
  swap
  · refine Or.inl fun z hz => ?_
    rcases hs' hz with h | h
    · exact h.2
    · exact (hVne ⟨z, hz, h⟩).elim
  by_cases hUne : (W \ {x} ∩ U').Nonempty
  swap
  · refine Or.inr fun z hz => ?_
    rcases hs' hz with h | h
    · exact (hUne ⟨z, hz, h⟩).elim
    · exact h.2
  rcases hP.subset_or_subset (hWx.inter hU) (hWx.inter hV) hd (hPW.trans hs') with h | h
  · have h' := key U' V' (hWx.inter hU) (hWx.inter hV) hd hs' hVne h
    exact Or.inr fun z hz => (h' hz).2
  · have h' := key V' U' (hWx.inter hV) (hWx.inter hU) hd.symm (union_comm U' V' ▸ hs') hUne h
    exact Or.inl fun z hz => (h' hz).2

/-- A component of an open set is closed in it. -/
theorem umf_rel_closed {O : Set ℂ} (hO : IsOpen O) {z : ℂ} :
    closure (connectedComponentIn O z) ∩ O ⊆ connectedComponentIn O z := by
  rintro y ⟨hy, hyO⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO y hyO
  obtain ⟨q, hqb, hqW⟩ := mem_closure_iff.1 hy _ isOpen_ball (mem_ball_self hr)
  have hzO : z ∈ O := connectedComponentIn_nonempty_iff.1 ⟨q, hqW⟩
  have h1 : IsPreconnected (connectedComponentIn O z ∪ ball y r) :=
    isPreconnected_connectedComponentIn.union q hqW hqb (convex_ball y r).isPreconnected
  exact h1.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hzO))
    (union_subset (connectedComponentIn_subset _ _) hb) (Or.inr (mem_ball_self hr))

/-- A component of a closed set is closed. -/
theorem umf_comp_closed {F : Set ℂ} (hF : IsClosed F) (c : ℂ) :
    IsClosed (connectedComponentIn F c) := by
  by_cases hc : c ∈ F
  swap
  · rw [connectedComponentIn_eq_empty hc]
    exact isClosed_empty
  refine isClosed_of_closure_subset ?_
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hc))
    (closure_minimal (connectedComponentIn_subset _ _) hF)

/-- With finitely many components, the union of the other components is closed. -/
theorem umf_rest_closed {F : Set ℂ} (hF : IsClosed F)
    (hfin : (connectedComponentIn F '' F).Finite) (c : ℂ) :
    IsClosed (F \ connectedComponentIn F c) := by
  have e : F \ connectedComponentIn F c
      = ⋃ K ∈ (connectedComponentIn F '' F) \ {connectedComponentIn F c}, K := by
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hy, hyc⟩
      refine ⟨_, ⟨mem_image_of_mem _ hy, fun h => hyc ?_⟩, mem_connectedComponentIn hy⟩
      rw [mem_singleton_iff] at h
      exact h ▸ mem_connectedComponentIn hy
    · rintro ⟨K, ⟨⟨k, hk, rfl⟩, hne⟩, hy⟩
      refine ⟨connectedComponentIn_subset _ _ hy, fun hyc => hne ?_⟩
      exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyc).symm
  rw [e]
  refine (hfin.sdiff).isClosed_biUnion fun K hK => ?_
  obtain ⟨k, -, rfl⟩ := hK.1
  exact umf_comp_closed hF k

/-- A connected set in the union of two disjoint closed sets which meets the first lies in it. -/
theorem umf_side {s A B : Set ℂ} (hs : IsPreconnected s) (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (h : s ⊆ A ∪ B) (hne : (s ∩ A).Nonempty) : s ⊆ A := by
  intro y hy
  rcases h hy with h' | h'
  · exact h'
  obtain ⟨w, -, hwA, hwB⟩ := isPreconnected_closed_iff.1 hs A B hA hB h hne ⟨y, hy, h'⟩
  exact (Set.disjoint_left.1 hd hwA hwB).elim

theorem umf_range_unbounded {K : Set ℂ} (hK : range Complex.ofReal ⊆ K) : ¬ IsCompact K := by
  intro h
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h.isBounded
  have h1 := hR _ (hK (mem_range_self (|R| + 1)))
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith [le_abs_self R]

/-! ### The gluing when the sets reach infinity -/

theorem eqOn_zero_of_ends {ι : Type*} [Finite ι] {S : ι → Set ℂ} {F : Set ℂ} (hF : IsClosed F)
    (hFS : F = (⋃ j, S j) ∪ range Complex.ofReal) (hc : ∀ j, IsPreconnected (S j))
    (hcl : ∀ j, IsClosed (S j)) (hn : ∀ j, (S j).Nontrivial)
    (hjoin : ∃ E : Set ℝ, E.Countable ∧ ∀ x0 ∉ E, ∀ j, (∃ y : ℝ, (y : ℂ) ∈ S j) →
      ∀ v ∈ S j, v ≠ (x0 : ℂ) →
        ∃ T ⊆ S j \ {(x0 : ℂ)}, IsPreconnected T ∧ v ∈ T ∧ ∃ y : ℝ, (y : ℂ) ∈ T)
    {z₀ : ℂ} (hz₀ : z₀ ∉ F) (hz₀i : 0 < z₀.im) {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (connectedComponentIn Fᶜ z₀))
    (hgrowth : ∃ C : ℝ, ∀ z ∈ connectedComponentIn Fᶜ z₀, |u z| ≤ C * (1 + Real.log (1 + ‖z‖)
      + Real.log (1 + (infDist z (frontier (connectedComponentIn Fᶜ z₀)))⁻¹)))
    (hbd : ∀ a ∈ closure (connectedComponentIn Fᶜ z₀) ∩ F,
      UmfEnds u (connectedComponentIn
        (if IsCompact (connectedComponentIn F a) then connectedComponentIn F a else wideSet F)ᶜ z₀)) :
    EqOn u 0 (connectedComponentIn Fᶜ z₀) := by
  obtain ⟨E, hE, hj⟩ := hjoin
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, x0 ∉ E := (hE.dense_compl ℝ).nonempty
  set e := umfMob x0 with he
  have hRF : range Complex.ofReal ⊆ F := hFS ▸ subset_union_right
  have hSF : ∀ j, S j ⊆ F := fun j => hFS ▸ (subset_iUnion S j).trans subset_union_left
  have hx0F : (x0 : ℂ) ∈ F := hRF (mem_range_self x0)
  have hz₀x : z₀ ≠ (x0 : ℂ) := fun h => hz₀ (h ▸ hx0F)
  have he0 : e x0 = 0 := umfMob_x0 x0
  have hex0 : ∀ a, e a = 0 ↔ a = x0 := fun a => umfMob_eq_zero
  -- the sets after the change of variable
  set S' : ι → Set ℂ := fun j =>
    if ∃ y : ℝ, (y : ℂ) ∈ S j then e '' (S j \ {(x0 : ℂ)}) ∪ range Complex.ofReal
    else if Bornology.IsBounded (S j) then e '' S j else e '' S j ∪ {0} with hS'
  set F' := e '' F with hF'd
  have hF' : IsClosed F' := umfMob_isClosed hF hx0F
  have h0F' : (0 : ℂ) ∈ F' := ⟨_, hx0F, he0⟩
  have hRe : e '' range Complex.ofReal = range Complex.ofReal := umfMob_range x0
  have hRF' : range Complex.ofReal ⊆ F' := hRe ▸ image_mono hRF
  have hnx : ∀ j, (¬ ∃ y : ℝ, (y : ℂ) ∈ S j) → S j ⊆ {(x0 : ℂ)}ᶜ := by
    intro j h a ha h'
    exact h ⟨x0, mem_singleton_iff.1 h' ▸ ha⟩
  have hS'F : ∀ j, S' j ⊆ F' := by
    intro j
    simp only [hS']
    split_ifs
    · exact union_subset (image_mono (diff_subset.trans (hSF j))) hRF'
    · exact image_mono (hSF j)
    · exact union_subset (image_mono (hSF j)) (singleton_subset_iff.2 h0F')
  have hFS' : F' = (⋃ j, S' j) ∪ range Complex.ofReal := by
    refine Subset.antisymm ?_ (union_subset (iUnion_subset hS'F) hRF')
    rintro _ ⟨a, ha, rfl⟩
    rw [hFS] at ha
    rcases ha with ha | ha
    swap
    · exact Or.inr (hRe ▸ mem_image_of_mem _ ha)
    obtain ⟨j, hja⟩ := mem_iUnion.1 ha
    by_cases hax : a = x0
    · exact Or.inr (hax ▸ he0 ▸ ⟨0, Complex.ofReal_zero⟩)
    refine Or.inl (mem_iUnion.2 ⟨j, ?_⟩)
    simp only [hS']
    split_ifs
    · exact Or.inl (mem_image_of_mem _ ⟨hja, hax⟩)
    · exact mem_image_of_mem _ hja
    · exact Or.inl (mem_image_of_mem _ hja)
  have hec : ContinuousOn e {(x0 : ℂ)}ᶜ := umfMob_cont x0
  have hS'c : ∀ j, IsPreconnected (S' j) := by
    intro j
    simp only [hS']
    split_ifs with h1 h2
    · refine isPreconnected_of_forall (0 : ℂ) fun w hw => ?_
      have hRc : IsPreconnected (range Complex.ofReal) :=
        isPreconnected_range Complex.continuous_ofReal
      have h0R : (0 : ℂ) ∈ range Complex.ofReal := ⟨0, Complex.ofReal_zero⟩
      rcases hw with ⟨a, ⟨ha, hax⟩, rfl⟩ | hw
      swap
      · exact ⟨_, subset_union_right, h0R, hw, hRc⟩
      obtain ⟨T, hT, hTc, haT, y, hyT⟩ := hj x0 hx0 j h1 a ha hax
      have hTx : T ⊆ {(x0 : ℂ)}ᶜ := fun b hb => (hT hb).2
      have hey : e y ∈ range Complex.ofReal := hRe ▸ mem_image_of_mem _ (mem_range_self y)
      refine ⟨range Complex.ofReal ∪ e '' T,
        union_subset subset_union_right ((image_mono hT).trans subset_union_left),
        Or.inl h0R, Or.inr (mem_image_of_mem _ haT), ?_⟩
      exact hRc.union (e y) hey (mem_image_of_mem _ hyT) (hTc.image _ (hec.mono hTx))
    · exact (hc j).image _ (hec.mono (hnx j h1))
    · have h3 : IsPreconnected (e '' S j) := (hc j).image _ (hec.mono (hnx j h1))
      refine h3.subset_closure subset_union_left (union_subset subset_closure ?_)
      rw [singleton_subset_iff, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, ha, haR⟩ : ∃ a ∈ S j, |x0| + 2 / ε < ‖a‖ := by
        by_contra hcon
        push Not at hcon
        exact h2 (isBounded_iff_forall_norm_le.2 ⟨_, hcon⟩)
      refine ⟨e a, mem_image_of_mem _ ha, ?_⟩
      have h4 : 2 / ε < ‖(x0 : ℂ) - a‖ := by
        have := norm_sub_norm_le a (x0 : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at this
        linarith
      rw [dist_zero_left, he, umfMob_apply, norm_inv]
      refine inv_lt_of_inv_lt₀ hε (lt_of_le_of_lt ?_ h4)
      rw [inv_eq_one_div]
      gcongr
      norm_num
  have hS'm : ∀ j, (∃ x : ℝ, (x : ℂ) ∈ S' j) ∨ (IsCompact (S' j) ∧ (S' j).Nontrivial) := by
    intro j
    simp only [hS']
    split_ifs with h1 h2
    · exact Or.inl ⟨0, Or.inr (mem_range_self 0)⟩
    · refine Or.inr ⟨?_, (hn j).image e.injective⟩
      exact (Metric.isCompact_of_isClosed_isBounded (hcl j) h2).image_of_continuousOn
        (hec.mono (hnx j h1))
    · exact Or.inl ⟨0, Or.inr Complex.ofReal_zero⟩
  obtain ⟨hfin', hO'⟩ := components_of_traces hF' hFS' hS'c hS'm
  -- the components of `F`
  have hfin : (connectedComponentIn F '' F).Finite := by
    have hp : ∀ j, ∃ p, p ∈ S j := fun j => (hn j).nonempty
    choose p hp using hp
    refine ((finite_range fun j => connectedComponentIn F (p j)).insert
      (connectedComponentIn F 0)).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [hFS] at ha
    rcases ha with ha | ha
    · obtain ⟨j, hja⟩ := mem_iUnion.1 ha
      exact Or.inr ⟨j, (connectedComponentIn_eq
        ((hc j).subset_connectedComponentIn hja (hSF j) (hp j))).symm⟩
    · exact Or.inl (connectedComponentIn_eq
        ((isPreconnected_range Complex.continuous_ofReal).subset_connectedComponentIn
          (⟨0, Complex.ofReal_zero⟩ : (0 : ℂ) ∈ range Complex.ofReal) hRF ha)).symm
  have hreal : ∀ c : ℝ, ¬ IsCompact (connectedComponentIn F c) := fun c =>
    umf_range_unbounded ((isPreconnected_range Complex.continuous_ofReal).subset_connectedComponentIn
      (mem_range_self c) hRF)
  have hx0w : (x0 : ℂ) ∈ wideSet F := ⟨hx0F, hreal x0⟩
  have hwF : wideSet F ⊆ F := fun a ha => ha.1
  have hwc : IsClosed (wideSet F) := by
    have h : wideSet F = ⋃ K ∈ {K ∈ connectedComponentIn F '' F | ¬ IsCompact K}, K := by
      ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hy, hyc⟩
        exact ⟨_, ⟨mem_image_of_mem _ hy, hyc⟩, mem_connectedComponentIn hy⟩
      · rintro ⟨K, ⟨⟨k, hk, rfl⟩, hKc⟩, hy⟩
        exact ⟨connectedComponentIn_subset _ _ hy, connectedComponentIn_eq hy ▸ hKc⟩
    rw [h]
    refine (hfin.subset (sep_subset _ _)).isClosed_biUnion fun K hK => ?_
    obtain ⟨k, -, rfl⟩ := hK.1
    exact umf_comp_closed hF k
  have hx0C : ∀ c, IsCompact (connectedComponentIn F c) → (x0 : ℂ) ∉ connectedComponentIn F c := by
    intro c hcc h
    exact hreal x0 (connectedComponentIn_eq h ▸ hcc)
  -- compact components go to components
  have hB : ∀ c ∈ F, IsCompact (connectedComponentIn F c) →
      connectedComponentIn F' (e c) = e '' connectedComponentIn F c ∧
        (0 : ℂ) ∉ e '' connectedComponentIn F c := by
    intro c hcF hcc
    set C := connectedComponentIn F c with hC
    have hxC : (x0 : ℂ) ∉ C := hx0C c hcc
    have hCx : C ⊆ {(x0 : ℂ)}ᶜ := fun a ha h => hxC (mem_singleton_iff.1 h ▸ ha)
    have hCF : C ⊆ F := connectedComponentIn_subset _ _
    have hcC : c ∈ C := mem_connectedComponentIn hcF
    have h0 : (0 : ℂ) ∉ e '' C := by
      rintro ⟨a, ha, h⟩
      exact hxC ((hex0 a).1 h ▸ ha)
    have h1 : IsCompact (e '' C) := hcc.image_of_continuousOn (hec.mono hCx)
    have h2 : IsClosed (e '' (F \ C)) :=
      umfMob_isClosed (umf_rest_closed hF hfin c) ⟨hx0F, hxC⟩
    have h3 : e '' C ⊆ connectedComponentIn F' (e c) :=
      (isPreconnected_connectedComponentIn.image _ (hec.mono hCx)).subset_connectedComponentIn
        (mem_image_of_mem _ hcC) (image_mono hCF)
    refine ⟨Subset.antisymm ?_ h3, h0⟩
    refine umf_side isPreconnected_connectedComponentIn h1.isClosed h2
      (disjoint_image_of_injective e.injective disjoint_sdiff_right) ?_
      ⟨e c, mem_connectedComponentIn (mem_image_of_mem _ hcF), mem_image_of_mem _ hcC⟩
    rw [← image_union, union_diff_cancel hCF]
    exact connectedComponentIn_subset _ _
  -- the other components go into the component of `0`
  have hA : ∀ c ∈ F, ¬ IsCompact (connectedComponentIn F c) → e c ∈ connectedComponentIn F' 0 := by
    intro c hcF hcc
    by_contra hcon
    have hcF' : e c ∈ F' := mem_image_of_mem _ hcF
    set D := connectedComponentIn F' (e c) with hD
    have hDc : IsCompact D := (hO' _ hcF' hcon).1
    have h0D : (0 : ℂ) ∉ D := by
      intro h
      apply hcon
      have h1 : connectedComponentIn F' 0 = D := by
        rw [hD, connectedComponentIn_eq h]
      rw [h1]
      exact mem_connectedComponentIn hcF'
    have hD0 : D ⊆ {0}ᶜ := fun a ha h => h0D (mem_singleton_iff.1 h ▸ ha)
    have hDF : D ⊆ F' := connectedComponentIn_subset _ _
    have hsF : e.symm '' F' = F := e.symm_image_image F
    have h1 : IsCompact (e.symm '' D) :=
      hDc.image_of_continuousOn ((umfMob_symm_differentiableOn x0).continuousOn.mono hD0)
    have h2 : IsClosed (e.symm '' (F' \ D)) :=
      umfMob_symm_isClosed (umf_rest_closed hF' hfin' (e c)) ⟨h0F', h0D⟩
    have h3 : connectedComponentIn F c ⊆ e.symm '' D := by
      refine umf_side isPreconnected_connectedComponentIn h1.isClosed h2
        (disjoint_image_of_injective e.symm.injective disjoint_sdiff_right) ?_
        ⟨c, mem_connectedComponentIn hcF, e c, mem_connectedComponentIn hcF', e.symm_apply_apply c⟩
      rw [← image_union, union_diff_cancel hDF, hsF]
      exact connectedComponentIn_subset _ _
    exact hcc (h1.of_isClosed_subset (umf_comp_closed hF c) h3)
  have hK' : connectedComponentIn F' 0 = e '' wideSet F := by
    refine Subset.antisymm (fun w hw => ?_) ?_
    swap
    · rintro _ ⟨a, ha, rfl⟩
      exact hA a ha.1 ha.2
    obtain ⟨a, ha, rfl⟩ := connectedComponentIn_subset _ _ hw
    refine ⟨a, ⟨ha, fun hcc => ?_⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hB a ha hcc
    refine h2 (h1 ▸ ?_)
    rw [← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn h0F'
  -- the domain after the change of variable
  set V := connectedComponentIn Fᶜ z₀ with hVd
  have hVo : IsOpen V := hF.isOpen_compl.connectedComponentIn
  have hVF : V ⊆ Fᶜ := connectedComponentIn_subset _ _
  have hz₀V : z₀ ∈ V := mem_connectedComponentIn hz₀
  have hF'c : F'ᶜ = e '' Fᶜ := (e.image_compl F).symm
  have hV' : connectedComponentIn F'ᶜ (e z₀) = e '' V := by
    rw [hF'c]
    exact umfMob_component (A := Fᶜ) (fun h => h hx0F) hz₀
  have hz₀' : e z₀ ∉ F' := fun h => hz₀ (e.injective.mem_set_image.1 h)
  have hz₀'i : 0 < (e z₀).im := by
    rw [he, umfMob_apply, Complex.inv_im]
    have h1 : (x0 : ℂ) - z₀ ≠ 0 := sub_ne_zero.2 hz₀x.symm
    have h2 := Complex.normSq_pos.2 h1
    have h3 : -((x0 : ℂ) - z₀).im = z₀.im := by simp
    rw [h3]
    exact div_pos hz₀i h2
  set V' := connectedComponentIn F'ᶜ (e z₀) with hV'd
  have hV'o : IsOpen V' := hF'.isOpen_compl.connectedComponentIn
  have hV'F : V' ⊆ F'ᶜ := connectedComponentIn_subset _ _
  have h0V' : (0 : ℂ) ∉ V' := fun h => hV'F h h0F'
  have hback : ∀ w ∈ V', e.symm w ∈ V := by
    intro w hw
    rw [hV'] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    rwa [e.symm_apply_apply]
  have hu' : HarmonicOnNhd (u ∘ e.symm) V' := by
    intro w hw
    have hw0 : w ≠ 0 := fun h => h0V' (h ▸ hw)
    exact IGBlueprint.Lib.N4_1.harmonicAt_comp (hu _ (hback w hw))
      ((umfMob_symm_differentiableOn x0).analyticAt (isOpen_compl_singleton.mem_nhds hw0))
  have hg' : ∃ C : ℝ, ∀ w ∈ V', |(u ∘ e.symm) w| ≤ C * (1 + Real.log (1 + ‖w‖)
      + Real.log (1 + (infDist w (frontier V'))⁻¹)) := by
    obtain ⟨C, hC⟩ := hgrowth
    set a := Real.log (1 + |x0|) with had
    have ha0 : 0 ≤ a := Real.log_nonneg (by linarith [abs_nonneg x0])
    refine ⟨max C 0 * (2 + a), fun w hw => ?_⟩
    have hw0 : w ≠ 0 := fun h => h0V' (h ▸ hw)
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    obtain ⟨q, hq, hqd⟩ := umf_cross hV'o hw h0V'
    have hne : (frontier V').Nonempty := ⟨q, hq⟩
    set d := infDist w (frontier V') with hdd
    have hd : 0 < d := by
      refine (isClosed_frontier.notMem_iff_infDist_pos hne).1 fun h => ?_
      rw [hV'o.frontier_eq] at h
      exact h.2 hw
    have hdw : d ≤ ‖w‖ := (infDist_le_dist_of_mem hq).trans (by rwa [dist_zero_right] at hqd)
    set p := e.symm w with hpd
    have hp : p = (x0 : ℂ) - w⁻¹ := by rw [hpd, he, umfMob_symm]
    have hpV : p ∈ V := hback w hw
    have hpn : ‖p‖ ≤ |x0| + d⁻¹ := by
      rw [hp]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_inv]
      gcongr
    set r := d / (‖w‖ * (‖w‖ + d)) with hrd
    have hr : 0 < r := by positivity
    have hball : ∀ y, dist y p < r → y ∈ V := by
      intro y hy
      rw [dist_eq_norm] at hy
      set err := y - p with herr
      set s := ‖err‖ * ‖w‖ with hs
      have hs1 : s * (‖w‖ + d) < d := by
        have h1 := mul_lt_mul_of_pos_right hy (mul_pos hwn (add_pos hwn hd))
        rw [hrd, div_mul_cancel₀ _ (mul_pos hwn (add_pos hwn hd)).ne'] at h1
        rw [hs]
        linarith [show ‖err‖ * ‖w‖ * (‖w‖ + d) = ‖err‖ * (‖w‖ * (‖w‖ + d)) by ring]
      have hs2 : s < 1 := by
        have h0 : 0 ≤ s := by positivity
        nlinarith
      have hne1 : 1 - err * w ≠ 0 := by
        intro h
        have h1 : ‖err * w‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
        rw [norm_mul] at h1
        exact hs2.ne h1
      have hxy : (x0 : ℂ) - y = w⁻¹ * (1 - err * w) := by
        have h1 : y = err + p := by rw [herr]; ring
        rw [h1, hp]
        field_simp
        ring
      have hey : e y = w / (1 - err * w) := by
        rw [he, umfMob_apply, hxy, mul_inv, inv_inv, div_eq_mul_inv]
      have h2 : dist (e y) w < d := by
        have h3 : e y - w = err * w ^ 2 / (1 - err * w) := by
          rw [hey, div_sub' hne1]
          ring
        have h4 : 1 - s ≤ ‖1 - err * w‖ := by
          have := norm_sub_norm_le (1 : ℂ) (err * w)
          rwa [norm_one, norm_mul] at this
        have h5 : ‖err * w ^ 2‖ = s * ‖w‖ := by rw [norm_mul, norm_pow, hs]; ring
        rw [dist_eq_norm, h3, norm_div, h5, div_lt_iff₀ (lt_of_lt_of_le (by linarith) h4)]
        have h6 : s * ‖w‖ < d * (1 - s) := by nlinarith
        exact h6.trans_le (mul_le_mul_of_nonneg_left h4 hd.le)
      have h7 : e y ∈ V' := by
        by_contra h
        obtain ⟨q', hq', hq'd⟩ := umf_cross hV'o hw h
        have h8 : d ≤ dist w q' := infDist_le_dist_of_mem hq'
        rw [dist_comm] at h2
        linarith
      have h9 := hback _ h7
      rwa [e.symm_apply_apply] at h9
    have hlog : Real.log (1 + (infDist p (frontier V))⁻¹)
        ≤ 2 * Real.log (1 + ‖w‖) + Real.log (1 + d⁻¹) := by
      have h0 : 0 ≤ 2 * Real.log (1 + ‖w‖) + Real.log (1 + d⁻¹) := by
        have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖w‖ by linarith)
        have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 1 + d⁻¹ by
          have := inv_pos.2 hd; linarith)
        linarith
      rcases (frontier V).eq_empty_or_nonempty with h | h
      · rw [h, infDist_empty, inv_zero, add_zero, Real.log_one]
        exact h0
      have h1 : r ≤ infDist p (frontier V) := by
        refine (le_infDist h).2 fun y hy => not_lt.1 fun h2 => ?_
        rw [hVo.frontier_eq] at hy
        exact hy.2 (hball y (by rwa [dist_comm]))
      have h2 : (infDist p (frontier V))⁻¹ ≤ r⁻¹ := inv_anti₀ hr h1
      have h3 : r⁻¹ = ‖w‖ ^ 2 * d⁻¹ + ‖w‖ := by
        rw [hrd, inv_div]
        field_simp
      have h4 : 1 + (infDist p (frontier V))⁻¹ ≤ (1 + ‖w‖) ^ 2 * (1 + d⁻¹) := by
        have h5 := inv_pos.2 hd
        nlinarith [mul_pos hwn h5, sq_nonneg ‖w‖]
      have h7 : (0 : ℝ) ≤ (infDist p (frontier V))⁻¹ := inv_nonneg.2 infDist_nonneg
      have h6 := Real.log_le_log (by linarith) h4
      rwa [Real.log_mul (by positivity) (by have := inv_pos.2 hd; positivity), Real.log_pow,
        Nat.cast_ofNat] at h6
    have hlogp : Real.log (1 + ‖p‖) ≤ a + Real.log (1 + d⁻¹) := by
      have h5 := inv_pos.2 hd
      have h1 : 1 + ‖p‖ ≤ (1 + |x0|) * (1 + d⁻¹) := by
        nlinarith [mul_nonneg (abs_nonneg x0) h5.le]
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_mul (by positivity) (by positivity)] at h2
    have hb := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖w‖ by linarith)
    have hcc := Real.log_nonneg (show (1 : ℝ) ≤ 1 + d⁻¹ by have := inv_pos.2 hd; linarith)
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖p‖ by linarith [norm_nonneg p])
    have h2 : 0 ≤ Real.log (1 + (infDist p (frontier V))⁻¹) :=
      Real.log_nonneg (by have := inv_nonneg.2 (infDist_nonneg (x := p) (s := frontier V)); linarith)
    calc |(u ∘ e.symm) w| = |u p| := rfl
      _ ≤ C * (1 + Real.log (1 + ‖p‖) + Real.log (1 + (infDist p (frontier V))⁻¹)) := hC p hpV
      _ ≤ max C 0 * (1 + Real.log (1 + ‖p‖) + Real.log (1 + (infDist p (frontier V))⁻¹)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max C 0 * ((2 + a) * (1 + Real.log (1 + ‖w‖) + Real.log (1 + d⁻¹))) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          nlinarith [mul_nonneg ha0 hb, mul_nonneg ha0 hcc]
      _ = _ := by ring
  -- the charts
  have hbd' : ∀ a' ∈ closure V' ∩ F', ∀ D : Set ℂ, D = ball 0 1 ∨ D = ball 0 1 \ {0} →
      ∀ g : ℂ → ℂ, IsConformalBijection g D
        (connectedComponentIn (connectedComponentIn F' a')ᶜ (e z₀)) →
      ∃ Q : Set ℂ, Q.Finite ∧ ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ∉ Q →
        Tendsto (fun w => (u ∘ e.symm) (g w)) (𝓝[D] ξ) (𝓝 0) := by
    intro a' ha'
    change UmfEnds (u ∘ e.symm) (connectedComponentIn (connectedComponentIn F' a')ᶜ (e z₀))
    have hcl' : a' ≠ 0 → e.symm a' ∈ closure V := by
      intro h0
      have h1 : ContinuousAt e.symm a' :=
        (umfMob_symm_differentiableOn x0).continuousOn.continuousAt
          (isOpen_compl_singleton.mem_nhds h0)
      refine closure_mono ?_ (h1.continuousWithinAt.mem_closure_image ha'.1)
      rintro _ ⟨w, hw, rfl⟩
      exact hback w hw
    have haF : e.symm a' ∈ F := by
      obtain ⟨a, ha, h⟩ := ha'.2
      rwa [← h, e.symm_apply_apply]
    by_cases hcase : connectedComponentIn F' a' = connectedComponentIn F' 0
    · obtain ⟨a, haV, haw⟩ : ∃ a ∈ closure V, a ∈ wideSet F := by
        by_cases h0 : a' = 0
        swap
        · refine ⟨_, hcl' h0, ?_⟩
          have h1 : a' ∈ connectedComponentIn F' 0 := hcase ▸ mem_connectedComponentIn ha'.2
          rw [hK'] at h1
          obtain ⟨b, hb, h⟩ := h1
          rwa [← h, e.symm_apply_apply]
        by_contra hcon
        push Not at hcon
        have hfr : Bornology.IsBounded (frontier V) := by
          have h1 : Bornology.IsBounded
              (⋃ K ∈ {K ∈ connectedComponentIn F '' F | IsCompact K}, K) :=
            (Bornology.isBounded_biUnion (hfin.subset (sep_subset _ _))).2 fun K hK => hK.2.isBounded
          refine h1.subset fun y hy => ?_
          have hyF : y ∈ F := by
            by_contra h
            rw [hVo.frontier_eq] at hy
            exact hy.2 (umf_rel_closed hF.isOpen_compl ⟨hy.1, h⟩)
          have hyc : IsCompact (connectedComponentIn F y) := by
            by_contra h
            exact hcon y (frontier_subset_closure hy) ⟨hyF, h⟩
          exact mem_biUnion (x := connectedComponentIn F y) ⟨mem_image_of_mem _ hyF, hyc⟩
            (mem_connectedComponentIn hyF)
        obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hfr
        set A := {z : ℂ | ‖z - 0‖ ∈ Ioi |R|} with hAd
        have hAc : IsPreconnected A :=
          umf_shell 0 isPreconnected_Ioi fun t ht => (abs_nonneg R).trans ht.le
        have hAV : (A ∩ V).Nonempty := by
          have h1 : (0 : ℂ) ∈ closure V' := h0 ▸ ha'.1
          obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 h1 (|R| + |x0| + 1)⁻¹ (by positivity)
          have hw0 : w ≠ 0 := fun h => h0V' (h ▸ hw)
          refine ⟨e.symm w, ?_, hback w hw⟩
          have h2 : |R| + |x0| + 1 < ‖w‖⁻¹ := by
            rw [dist_zero_left] at hwd
            exact lt_inv_of_lt_inv₀ (norm_pos_iff.2 hw0) hwd
          have h3 := norm_sub_norm_le (w⁻¹) (x0 : ℂ)
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h3
          rw [hAd, mem_setOf_eq, sub_zero, he, umfMob_symm, mem_Ioi]
          linarith
        have hsub : A ⊆ V := by
          refine hAc.subset_of_closure_inter_subset hVo hAV fun y hy => ?_
          by_contra h
          have h1 : y ∈ frontier V := by
            rw [hVo.frontier_eq]
            exact ⟨hy.1, h⟩
          have h2 := hR y h1
          have h3 : |R| < ‖y - 0‖ := hy.2
          rw [sub_zero] at h3
          linarith [le_abs_self R]
        have h1 : ((|R| + 1 : ℝ) : ℂ) ∈ A := by
          rw [hAd, mem_setOf_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            mem_Ioi]
          linarith
        exact hVF (hsub h1) (hRF (mem_range_self _))
      have h1 := hbd a ⟨haV, haw.1⟩
      rw [if_neg haw.2] at h1
      set W := connectedComponentIn (wideSet F)ᶜ z₀ with hW
      have hxW : (x0 : ℂ) ∉ W := fun h => connectedComponentIn_subset _ _ h hx0w
      have h2 : connectedComponentIn (connectedComponentIn F' a')ᶜ (e z₀) = e '' W := by
        rw [hcase, hK', ← e.image_compl]
        exact umfMob_component (A := (wideSet F)ᶜ) (fun h => h hx0w) fun h => hz₀ (hwF h)
      rw [h2]
      exact umfEnds_move hxW h1
    · have h0 : a' ≠ 0 := fun h => hcase (by rw [h])
      set a := e.symm a' with had
      have hea : e a = a' := e.apply_symm_apply a'
      have hac : IsCompact (connectedComponentIn F a) := by
        by_contra h
        have h1 := hA a haF h
        rw [hea] at h1
        exact hcase (connectedComponentIn_eq h1).symm
      have h1 := hbd a ⟨hcl' h0, haF⟩
      rw [if_pos hac] at h1
      set C := connectedComponentIn F a with hC
      set W := connectedComponentIn Cᶜ z₀ with hW
      have hCC : connectedComponentIn F' a' = e '' C := hea ▸ (hB a haF hac).1
      have hxC : (x0 : ℂ) ∉ C := hx0C a hac
      have hCF : C ⊆ F := connectedComponentIn_subset _ _
      have hCc : IsClosed C := hac.isClosed
      have hWo : IsOpen W := hCc.isOpen_compl.connectedComponentIn
      have hz₀C : z₀ ∈ Cᶜ := fun h => hz₀ (hCF h)
      have hz₀W : z₀ ∈ W := mem_connectedComponentIn hz₀C
      have hWC : W ⊆ Cᶜ := connectedComponentIn_subset _ _
      have hRC : range Complex.ofReal ⊆ Cᶜ := by
        rintro y ⟨t, rfl⟩ h
        exact hreal t (connectedComponentIn_eq h ▸ hac)
      have hRW : (x0 : ℂ) ∈ W → range Complex.ofReal ⊆ W := by
        intro h
        have h2 := (isPreconnected_range Complex.continuous_ofReal).subset_connectedComponentIn
          (mem_range_self x0) hRC
        rwa [hW, connectedComponentIn_eq h]
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hac.isBounded
      set A := {z : ℂ | ‖z - 0‖ ∈ Ioi |R|} with hAd
      have hAc : IsPreconnected A :=
        umf_shell 0 isPreconnected_Ioi fun t ht => (abs_nonneg R).trans ht.le
      have hAC : A ⊆ Cᶜ := by
        intro y hy h
        have h2 := hR y h
        have h3 : |R| < ‖y - 0‖ := hy
        rw [sub_zero] at h3
        linarith [le_abs_self R]
      have h1A : ((|R| + 1 : ℝ) : ℂ) ∈ A := by
        rw [hAd, mem_setOf_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          mem_Ioi]
        linarith
      have hAW : (x0 : ℂ) ∈ W → A ⊆ W := by
        intro h
        have h2 := hAc.subset_connectedComponentIn h1A hAC
        rwa [hW, connectedComponentIn_eq (hRW h (mem_range_self (|R| + 1)))]
      -- the image of `W`
      have hmem : ∀ w, w ≠ 0 → (w ∈ e '' W ↔ e.symm w ∈ W) := by
        intro w _
        constructor
        · rintro ⟨b, hb, rfl⟩
          rwa [e.symm_apply_apply]
        · exact fun h => ⟨_, h, e.apply_symm_apply w⟩
      have h0W : (0 : ℂ) ∈ e '' W ↔ (x0 : ℂ) ∈ W := by
        rw [← he0]
        exact e.injective.mem_set_image
      have hsc : ∀ w : ℂ, w ≠ 0 → ContinuousAt e.symm w := fun w hw =>
        (umfMob_symm_differentiableOn x0).continuousOn.continuousAt
          (isOpen_compl_singleton.mem_nhds hw)
      have hopen : IsOpen (e '' W) := by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        by_cases hw0 : w = 0
        swap
        · filter_upwards [(hsc w hw0).preimage_mem_nhds (hWo.mem_nhds ((hmem w hw0).1 hw)),
            isOpen_compl_singleton.mem_nhds hw0] with y hy hy0
          exact (hmem y hy0).2 hy
        subst hw0
        have hxW : (x0 : ℂ) ∈ W := h0W.1 hw
        refine Metric.mem_nhds_iff.2 ⟨(|R| + |x0| + 1)⁻¹, by positivity, fun y hy => ?_⟩
        by_cases hy0 : y = 0
        · exact hy0 ▸ hw
        refine (hmem y hy0).2 (hAW hxW ?_)
        have h2 : |R| + |x0| + 1 < ‖y‖⁻¹ := by
          rw [mem_ball_zero_iff] at hy
          exact lt_inv_of_lt_inv₀ (norm_pos_iff.2 hy0) hy
        have h3 := norm_sub_norm_le (y⁻¹) (x0 : ℂ)
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h3
        rw [hAd, mem_setOf_eq, sub_zero, he, umfMob_symm, mem_Ioi]
        linarith
      have hsub : e '' W ⊆ (e '' C)ᶜ := by
        rw [← e.image_compl]
        exact image_mono hWC
      have hzW' : e z₀ ∈ e '' W := mem_image_of_mem _ hz₀W
      have hconn : IsPreconnected (e '' W) := by
        have h2 : IsPreconnected (e '' (W \ {(x0 : ℂ)})) :=
          (umf_punctured hWo isPreconnected_connectedComponentIn _).image _
            (hec.mono fun b hb => hb.2)
        by_cases hxW : (x0 : ℂ) ∈ W
        swap
        · rwa [diff_singleton_eq_self hxW] at h2
        refine h2.subset_closure (image_mono diff_subset) ?_
        rintro _ ⟨b, hb, rfl⟩
        by_cases hbx : b = x0
        swap
        · exact subset_closure (mem_image_of_mem _ ⟨hb, hbx⟩)
        rw [hbx, he0, Metric.mem_closure_iff]
        intro ε hε
        set t : ℝ := |x0| + 2 / ε with ht
        have ht0 : x0 < t := by
          have h3 : 0 < 2 / ε := by positivity
          linarith [le_abs_self x0]
        have htx : (t : ℂ) ≠ x0 := fun h => ht0.ne' (Complex.ofReal_injective h)
        refine ⟨e t, mem_image_of_mem _ ⟨hRW hxW (mem_range_self t), htx⟩, ?_⟩
        have h4 : 2 / ε ≤ ‖(x0 : ℂ) - t‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith [le_abs_self x0]
        rw [dist_zero_left, he, umfMob_apply, norm_inv]
        refine inv_lt_of_inv_lt₀ hε (lt_of_lt_of_le ?_ h4)
        rw [inv_eq_one_div]
        gcongr
        norm_num
      have hM : connectedComponentIn (e '' C)ᶜ (e z₀) = e '' W := by
        have hC'c : IsClosed (e '' C) := hCC ▸ umf_comp_closed hF' a'
        refine Subset.antisymm ?_ (hconn.subset_connectedComponentIn hzW' hsub)
        refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
          ⟨_, mem_connectedComponentIn (hsub hzW'), hzW'⟩ fun w hw => ?_
        have hwC : w ∉ e '' C := connectedComponentIn_subset _ _ hw.2
        by_cases hw0 : w = 0
        · subst hw0
          rw [h0W]
          by_contra hxW
          -- `W` is bounded, so `0` is not a limit point of its image
          obtain ⟨M, hM⟩ : ∃ M, ∀ b ∈ W, ‖b‖ ≤ M := by
            refine ⟨|R|, fun b hb => not_lt.1 fun h => hxW ?_⟩
            have hbA : b ∈ A := by rwa [hAd, mem_setOf_eq, sub_zero]
            have h2 : A ⊆ W := by
              have h3 := hAc.subset_connectedComponentIn hbA hAC
              rwa [hW, connectedComponentIn_eq hb]
            have h4 : range Complex.ofReal ⊆ W := by
              have h5 := (isPreconnected_range Complex.continuous_ofReal).subset_connectedComponentIn
                (mem_range_self (|R| + 1)) hRC
              rwa [hW, connectedComponentIn_eq (h2 h1A)]
            exact h4 (mem_range_self x0)
          have hM0 : (0 : ℝ) ≤ M := (norm_nonneg _).trans (hM _ hz₀W)
          obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 hw.1 (M + |x0| + 1)⁻¹ (by positivity)
          obtain ⟨b, hb, rfl⟩ := hy
          have hbx : b ≠ x0 := fun h => hxW (h ▸ hb)
          have h2 : ‖(x0 : ℂ) - b‖ ≤ M + |x0| := by
            refine (norm_sub_le _ _).trans ?_
            rw [Complex.norm_real, Real.norm_eq_abs, add_comm]
            exact add_le_add (hM b hb) le_rfl
          have h3 : 0 < ‖(x0 : ℂ) - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hbx.symm)
          rw [dist_zero_left, he, umfMob_apply, norm_inv] at hyd
          have h4 := (inv_lt_inv₀ h3 (by positivity)).1 hyd
          linarith
        refine (hmem w hw0).2 (umf_rel_closed hCc.isOpen_compl ⟨?_, fun h => hwC ?_⟩)
        · refine closure_mono ?_ ((hsc w hw0).continuousWithinAt.mem_closure_image hw.1)
          rintro _ ⟨y, ⟨b, hb, rfl⟩, rfl⟩
          rwa [e.symm_apply_apply]
        · exact ⟨_, h, e.apply_symm_apply w⟩
      rw [hCC, hM]
      by_cases hxW : (x0 : ℂ) ∈ W
      swap
      · exact umfEnds_move hxW h1
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hWo x0 hxW
      have h2 := (hO' a' ha'.2 fun h => hcase (connectedComponentIn_eq h).symm)
      rw [hCC] at h2
      have ha'C : a' ∈ e '' C := hea ▸ mem_image_of_mem _ (mem_connectedComponentIn haF)
      set R' := max (‖a'‖ + 1) (2 / δ) with hR'
      have hsph : sphere (0 : ℂ) R' ⊆ e '' W := by
        intro w hw
        rw [mem_sphere_zero_iff_norm] at hw
        have h3 : 2 / δ ≤ ‖w‖ := hw ▸ le_max_right _ _
        have h4 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) h3
        refine (hmem w (norm_pos_iff.1 h4)).2 (hb ?_)
        have h5 : (e.symm w) - (x0 : ℂ) = -w⁻¹ := by
          rw [he, umfMob_symm]
          ring
        rw [mem_ball, dist_eq_norm, h5, norm_neg, norm_inv]
        refine inv_lt_of_inv_lt₀ hδ (lt_of_lt_of_le ?_ h3)
        rw [inv_eq_one_div]
        gcongr
        norm_num
      exact umfEnds_move_far h2.1.isClosed (hCC ▸ isPreconnected_connectedComponentIn) h2.2 ha'C
        (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)) hxW hM.symm hsph h1
  have hres := eqOn_zero_of_components hF' hRF' hfin' hO' hz₀' hz₀'i hu' hg' hbd'
  intro y hy
  have hyx : y ≠ x0 := fun h => hVF hy (h ▸ hx0F)
  have h1 : e y ∈ V' := hV' ▸ mem_image_of_mem _ hy
  have h2 := hres h1
  simpa only [Function.comp_apply, e.symm_apply_apply, Pi.zero_apply] using h2

section
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin QuantumZipper

/-- `eqOn_of_collar` when the traces may run to infinity: the sets which are not compact share the
charts of the complement of `wideSet`. -/
theorem eqOn_of_collar_full {p q : ℕ} {k : ℝ} {b : Steps} {A : Fin q → Passage} {TA : Fin q → Set ℝ}
    {B : Fin p → Passage} {TB : Fin p → Set ℝ} {U : Set ℂ} (hUc : IsClosed U)
    {ι : Type*} [Finite ι] {S : ι → Set ℂ}
    (hUS : U ∪ range Complex.ofReal = (⋃ j, S j) ∪ range Complex.ofReal) (hc : ∀ j, IsPreconnected (S j))
    (hcl : ∀ j, IsClosed (S j)) (hn : ∀ j, (S j).Nontrivial)
    (hjoin : ∃ E : Set ℝ, E.Countable ∧ ∀ x0 ∉ E, ∀ j, (∃ y : ℝ, (y : ℂ) ∈ S j) →
      ∀ v ∈ S j, v ≠ (x0 : ℂ) →
        ∃ T ⊆ S j \ {(x0 : ℂ)}, IsPreconnected T ∧ v ∈ T ∧ ∃ y : ℝ, (y : ℂ) ∈ T)
    {M M' : HField} {v v' : ℂ → ℝ}
    (hv : Harmonic (H \ U) v) (hr : Represents M (H \ U) v)
    (hlog : ∃ C, ∀ z ∈ H \ U,
      |v z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z (H \ U)ᶜ)))
    (hv' : Harmonic (H \ U) v') (hr' : Represents M' (H \ U) v')
    (hlog' : ∃ C, ∀ z ∈ H \ U,
      |v' z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z (H \ U)ᶜ)))
    (hA : ∀ j, ∀ r ∈ TA j, BankedIn k M (A j) (H \ U) r ∧ BankedIn k M' (A j) (H \ U) r)
    (hB : ∀ i, ∀ r ∈ TB i, BankedIn k M (B i) (H \ U) r ∧ BankedIn k M' (B i) (H \ U) r)
    (hR : ∀ y : ℝ, (y : ℂ) ∉ U → y ∉ b.changes →
      Tendsto (hvalue M) (𝓝[H \ U] (y : ℂ)) (𝓝 (b.value y)) ∧
        Tendsto (hvalue M') (𝓝[H \ U] (y : ℂ)) (𝓝 (b.value y)))
    (hC : ∀ z₀ ∈ H \ U,
      ∀ a ∈ closure (connectedComponentIn (H \ U) z₀) ∩ (U ∪ range Complex.ofReal),
        CollarOneSided A TA B TB U b.changes (connectedComponentIn (H \ U) z₀)
          (connectedComponentIn (if IsCompact (connectedComponentIn (U ∪ range Complex.ofReal) a)
            then connectedComponentIn (U ∪ range Complex.ofReal) a
            else wideSet (U ∪ range Complex.ofReal))ᶜ z₀)) :
    EqOn v v' (H \ U) := by
  intro z₀ hz₀
  set F := U ∪ range Complex.ofReal with hFd
  have hF : IsClosed F := hUc.union Complex.isometry_ofReal.isClosedEmbedding.isClosed_range
  have hOo : IsOpen (H \ U) := (isOpen_lt continuous_const Complex.continuous_im : IsOpen H).sdiff hUc
  have hHU : H \ U ⊆ H := sdiff_subset
  set V := connectedComponentIn (H \ U) z₀ with hVd
  have hVO : V ⊆ H \ U := connectedComponentIn_subset _ _
  have hVo : IsOpen V := hOo.connectedComponentIn
  have hzV : z₀ ∈ V := mem_connectedComponentIn hz₀
  have hVF : connectedComponentIn Fᶜ z₀ = V :=
    (connectedComponentIn_upper_diff (U := U) hz₀.1 hz₀.2).symm
  have h0O : (0 : ℂ) ∉ H \ U := fun h => by
    have h1 : (0 : ℝ) < (0 : ℂ).im := h.1
    simp at h1
  have hu : HarmonicOnNhd (fun z => v z - v' z) (connectedComponentIn Fᶜ z₀) := by
    rw [hVF]
    exact (hv.mono hVO).sub (hv'.mono hVO)
  -- the distance to the boundary of the component
  have hdist : ∀ z ∈ V, 0 < infDist z (frontier V) ∧
      infDist z (frontier V) ≤ infDist z (H \ U)ᶜ := by
    intro z hz
    have hcross : ∀ y ∈ (H \ U)ᶜ, ∃ w ∈ segment ℝ z y, w ∈ frontier V := fun y hy => by
      by_contra hcon
      push Not at hcon
      have h1 := (convex_segment (𝕜 := ℝ) z y).isPreconnected.subset_of_closure_inter_subset hVo
        ⟨z, left_mem_segment _ _ _, hz⟩ fun w hw => by
          by_contra h2
          exact hcon w hw.2 (hVo.frontier_eq ▸ ⟨hw.1, h2⟩)
      exact hy (hVO (h1 (right_mem_segment _ _ _)))
    have hne : (frontier V).Nonempty := by
      obtain ⟨w, -, hw⟩ := hcross 0 h0O
      exact ⟨w, hw⟩
    refine ⟨?_, ?_⟩
    · refine (isClosed_frontier.notMem_iff_infDist_pos hne).1 fun h => ?_
      exact (hVo.frontier_eq ▸ h : z ∈ closure V \ V).2 hz
    · refine (le_infDist ⟨0, h0O⟩).2 fun y hy => ?_
      obtain ⟨w, hws, hw⟩ := hcross y hy
      refine (infDist_le_dist_of_mem hw).trans ?_
      have h1 := dist_add_dist_of_mem_segment hws
      have h2 := dist_nonneg (x := w) (y := y)
      linarith
  have hgrowth : ∃ C : ℝ, ∀ z ∈ connectedComponentIn Fᶜ z₀, |v z - v' z| ≤
      C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z
        (frontier (connectedComponentIn Fᶜ z₀)))⁻¹)) := by
    obtain ⟨C, hC1⟩ := hlog
    obtain ⟨C', hC2⟩ := hlog'
    refine ⟨max C 0 + max C' 0, fun z hz => ?_⟩
    rw [hVF] at hz ⊢
    obtain ⟨hpos, hle⟩ := hdist z hz
    set X := 1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z (frontier V))⁻¹) with hX
    set Y := 1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z (H \ U)ᶜ) with hY
    have hd0 : 0 < infDist z (H \ U)ᶜ := hpos.trans_le hle
    have hlz : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    have hY0 : 0 ≤ Y := by
      have h1 : 0 ≤ Real.log (1 + 1 / infDist z (H \ U)ᶜ) :=
        Real.log_nonneg (by linarith [(one_div_pos.2 hd0).le])
      linarith
    have hYX : Y ≤ X := by
      have h1 : 1 / infDist z (H \ U)ᶜ ≤ (infDist z (frontier V))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hpos hle
      have h2 := Real.log_le_log (by linarith [(one_div_pos.2 hd0).le])
        (show 1 + 1 / infDist z (H \ U)ᶜ ≤ 1 + (infDist z (frontier V))⁻¹ by linarith)
      linarith
    have key : ∀ (c x : ℝ), x ≤ c * Y → x ≤ max c 0 * X := fun c x h =>
      h.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hY0).trans
        (mul_le_mul_of_nonneg_left hYX (le_max_right _ _)))
    have h1 := key C _ (hC1 z (hVO hz))
    have h2 := key C' _ (hC2 z (hVO hz))
    have h3 := abs_sub (v z) (v' z)
    rw [add_mul]
    linarith
  have h0 := eqOn_zero_of_ends (S := S) (F := F) (z₀ := z₀) (u := fun z => v z - v' z) hF
    hUS hc hcl hn hjoin ?_ hz₀.1 hu hgrowth ?_
  · have h1 := h0 (hVF.symm ▸ hzV)
    exact sub_eq_zero.1 h1
  · rintro (h | ⟨x, hx⟩)
    · exact hz₀.2 h
    · have h1 : 0 < z₀.im := hz₀.1
      simp [← hx] at h1
  intro a ha D hD g hg
  rw [hVF] at ha
  obtain ⟨Q, hQ, hQξ⟩ := hC z₀ hz₀ a ha D hD g hg
  refine ⟨Q, hQ, fun ξ hξ hξQ => ?_⟩
  obtain ⟨w, hw, δ, hδ, hsub, hcase⟩ := hQξ ξ hξ hξQ
  have hev : ∀ᶠ ζ in 𝓝[D] ξ, g ζ ∈ g '' (D ∩ ball ξ δ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ hδ)]
      with ζ h1 h2
    exact mem_image_of_mem g ⟨h1, h2⟩
  rcases hcase with ⟨y, rfl, hyU, hyJ⟩ | ⟨j, hj⟩ | ⟨i, hi⟩
  · have hgO : Tendsto g (𝓝[D] ξ) (𝓝[H \ U] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hw, hev.mono fun ζ h => hVO (hsub h)⟩
    have hUH : H \ U ⊆ points hWin := hHU
    have l1 : Tendsto (fun ζ => v (g ζ)) (𝓝[D] ξ) (𝓝 (b.value y)) := by
      refine ((hR y hyU hyJ).1.comp hgO).congr' (hev.mono fun ζ h => ?_)
      exact IGBlueprint.Lib.N26_2.hvalue_eq hOo hUH hv hr (hVO (hsub h))
    have l2 : Tendsto (fun ζ => v' (g ζ)) (𝓝[D] ξ) (𝓝 (b.value y)) := by
      refine ((hR y hyU hyJ).2.comp hgO).congr' (hev.mono fun ζ h => ?_)
      exact IGBlueprint.Lib.N26_2.hvalue_eq hOo hUH hv' hr' (hVO (hsub h))
    have h1 := l1.sub l2
    rwa [sub_self] at h1
  · exact tendsto_sub_of_chartAt hHU hVO hv hr hlog hv' hr' hlog' (hA j) hj hev
  · exact tendsto_sub_of_chartAt hHU hVO hv hr hlog hv' hr' hlog' (hB i) hi hev

end

end IGBlueprint.PrintedIV
