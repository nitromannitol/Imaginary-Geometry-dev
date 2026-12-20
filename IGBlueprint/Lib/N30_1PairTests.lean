import IGBlueprint.Lib.N30_1LocalFlattenings
import IGBlueprint.Lib.N30_1LocalSideInduction

/-! The geometric side/coincidence tests follow from finite common
interval ends and absence of opposite-side switches at all other
contact values, in any one actual local flattening. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_1PairTests

/-- Away from the frontier of the interior of a common-time set,
either the traversal agrees locally or off-bank times are locally
dense. -/
theorem eventually_common_or_dense_compl {C : Set ℝ} {t : ℝ}
    (ht : t ∉ frontier (interior C)) :
    (∀ᶠ z in 𝓝 t, z ∈ C) ∨ ∀ᶠ z in 𝓝 t, z ∈ closure Cᶜ := by
  by_cases h : t ∈ interior C
  · exact Or.inl (mem_of_superset (isOpen_interior.mem_nhds h) interior_subset)
  · have hn' : t ∉ interior (interior C) := by rwa [interior_interior]
    have hn : t ∉ closure (interior C) := fun hc => ht ⟨hc,hn'⟩
    right
    rw [closure_compl]
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hn)
      (compl_subset_compl.2 subset_closure)

/-- Local density yields visits arbitrarily close through any open
time set whose approach filter is nontrivial. -/
theorem frequently_of_locally_dense {S U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) [NeBot (𝓝[U] t)] (hDense : ∀ᶠ z in 𝓝 t, z ∈ closure S) :
    ∃ᶠ z in 𝓝[U] t, z ∈ S := by
  by_contra hn
  have hNo := not_frequently.1 hn
  obtain ⟨r,hr,hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hNo
  have hN : ball t r ∩ U ∈ 𝓝[U] t :=
    Metric.nhdsWithin_basis_ball.mem_iff.2 ⟨r,hr,subset_rfl⟩
  obtain ⟨z,hz,hzN⟩ := ((hDense.filter_mono nhdsWithin_le_nhds).and hN).exists
  obtain ⟨y,hyN,hyS⟩ := mem_closure_iff.1 hz _ (isOpen_ball.inter hU) hzN
  exact hsub hyN hyS

/-- The local side and coincidence hypotheses of the finite-record
induction are consequences of finite common interval ends and finite
physical exceptional contact values outside which one local
flattening has no opposite-side switch. -/
theorem pairwise_tests_of_no_switch {m : ℕ} (c : Fin m → Curve)
    (hSimple : ∀ i, (c i).Simple) (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (hShared : ∀ i j : Fin m, i ≠ j →
      (frontier (interior ((value ∘ (c i).run) ⁻¹' (c j).finiteTrace))).Finite)
    (hCross : ∀ i j : Fin m, i ≠ j → ∃ Bad : Set ℂ, Bad.Finite ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, value ((c i).run τ) ∈ (c j).finiteTrace →
        value ((c i).run τ) ∉ Bad →
        ∃ (F : ℂ ≃ₜ ℂ) (N : Set ℂ), F 0 = value ((c i).run τ) ∧ IsOpen N ∧ F 0 ∈ N ∧
          (∀ z ∈ N, z ∈ (c j).finiteTrace ↔ (F.symm z).im = 0) ∧
          ¬ ((∃ᶠ v in 𝓝[<] τ, 0 < (F.symm (value ((c i).run v))).im) ∧
              ∃ᶠ v in 𝓝[>] τ, (F.symm (value ((c i).run v))).im < 0) ∧
          ¬ ((∃ᶠ v in 𝓝[<] τ, (F.symm (value ((c i).run v))).im < 0) ∧
              ∃ᶠ v in 𝓝[>] τ, 0 < (F.symm (value ((c i).run v))).im)) :
    ∀ i j : Fin m, i ≠ j → ∃ Bad : Set ℂ, Bad.Finite ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, value ((c i).run τ) ∉ Bad →
        ∀ (E : ℂ ≃ₜ ℂ) (s t : ℝ), 0 ≤ s → s < t → t ≤ 1 →
          ((c j).part s t).Simple → E 0 = value ((c i).run τ) →
          E '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' ((c j).part s t).openTrace →
          (∀ᶠ z in 𝓝 τ, value ((c i).run z) ∈ (c j).finiteTrace) ∨
          ((∀ᶠ z in 𝓝 τ, z ∈ closure {v | value ((c i).run v) ∉ (c j).finiteTrace}) ∧
            ((∀ᶠ z in 𝓝 τ, 0 ≤ (E.symm (value ((c i).run z))).im) ∨
              ∀ᶠ z in 𝓝 τ, (E.symm (value ((c i).run z))).im ≤ 0)) := by
  intro i j hij
  let w := value ∘ (c i).run
  let C := w ⁻¹' (c j).finiteTrace
  obtain ⟨Bad,hBad,hCross'⟩ := hCross i j hij
  let Bad' := Bad ∪ w '' frontier (interior C)
  have hBad' : Bad'.Finite := hBad.union ((hShared i j hij).image w)
  refine ⟨Bad',hBad',fun τ hτ hτBad E s t hs hst ht hsimple hE0 hEbank => ?_⟩
  have hτBad' : τ ∉ frontier (interior C) := fun h => hτBad (Or.inr ⟨τ,h,rfl⟩)
  rcases eventually_common_or_dense_compl hτBad' with hcommon | hDense
  · exact Or.inl hcommon
  · right
    refine ⟨hDense,?_⟩
    have hp : w τ ∈ (c j).finiteTrace := by
      have h0 : E 0 ∈ E '' (Complex.ofReal '' Ioo (-1) 1) :=
        mem_image_of_mem E (mem_image_of_mem Complex.ofReal (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1))
      rw [hEbank,hE0] at h0
      exact N30_1Subparts.trace_part_subset hs hst.le ht (image_mono Ioo_subset_Icc_self h0)
    obtain ⟨F,N,hF0,hNo,hpN,hNe,hpn,hnp⟩ := hCross' τ hτ hp (fun h => hτBad (Or.inl h))
    obtain ⟨-,hwc,-,-,-,-⟩ := N30_1DiskExceptions.planar_record_data (hSimple i) (hfin i)
    have hwτ : ContinuousAt w τ :=
      ((hwc τ (Ioo_subset_Icc_self hτ)).mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hτ)
    have hF0' : F 0 = w τ := hF0
    have hE0' : E 0 = w τ := hE0
    have hwN : ∀ᶠ z in 𝓝 τ, w z ∈ N :=
      hwτ.tendsto.eventually (hNo.mem_nhds (hF0' ▸ hpN))
    have hl : ∃ᶠ z in 𝓝[<] τ, (F.symm (w z)).im ≠ 0 := by
      have he : ∃ᶠ z in 𝓝[<] τ, z ∈ Cᶜ := frequently_of_locally_dense isOpen_Iio hDense
      exact (he.and_eventually (hwN.filter_mono nhdsWithin_le_nhds)).mono
        fun z hz hn => hz.1 ((hNe _ hz.2).2 hn)
    have hr : ∃ᶠ z in 𝓝[>] τ, (F.symm (w z)).im ≠ 0 := by
      have he : ∃ᶠ z in 𝓝[>] τ, z ∈ Cᶜ := frequently_of_locally_dense isOpen_Ioi hDense
      exact (he.and_eventually (hwN.filter_mono nhdsWithin_le_nhds)).mono
        fun z hz hn => hz.1 ((hNe _ hz.2).2 hn)
    have h0 : (F.symm (w τ)).im = 0 := by rw [← hF0',F.symm_apply_apply]; rfl
    have hside := N30_1SideTests.eventually_weak_side_of_no_switch h0 hl hr hpn hnp
    obtain ⟨M,hMo,hpM,hMe⟩ := N30_1LocalFlattenings.exists_local_real_bank (hSimple j) (hfin j) E
      hs hst ht hEbank
    exact N30_1LocalFlattenings.eventually_weak_side_of_same_bank E F hE0' hF0' hMo
      (hE0' ▸ hpM) hNo (hF0' ▸ hpN) hMe hNe hwτ.tendsto hside

end IGBlueprint.Lib.N30_1PairTests
