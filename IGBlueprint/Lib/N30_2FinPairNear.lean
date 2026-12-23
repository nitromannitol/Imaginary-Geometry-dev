import IGBlueprint.Lib.N30_2FinPair
import IGBlueprint.Lib.N30_2FinNear
import IGBlueprint.Lib.N30_2FinWindow

/-!
# Node 30.2: two good samples with the same record: vanishing at the observed set

`pair_near`: the difference of the two means, each shifted by its reference integer, tends to zero at the set of
the positive requests, component by component.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N25_1Fin N22_1Fin N30_2Rec

variable {n m : ℕ} {d : Survey n} {f : Fin n → ℚ → ℕ → Reports n → Fld d.b.U}
  {μ μ' : Fin n → ℚ → ℕ → Fld d.b.U} {γ γ' : Fin n → Ray} {s s' : Schedule n m} {M M' : Fld d.b.U}

/-- The mean relative to the reference integer. -/
def rel (d : Survey n) (γ : Fin n → Ray) (s : Schedule n m) (M : Fld d.b.U) : Fld d.b.U :=
  shift M (-(ref d γ s : ℝ) * d.p.r)

theorem isOpen_off {U : Window} {K : Set ℂ} (hK : IsClosed K) : IsOpen (points U \ K) := U.isOpen.sdiff hK

/-- **Vanishing at the banks.** -/
theorem pair_bank (F : Fine d f μ γ s M) (F' : Fine d f μ' γ' s' M')
    (hR : Schedule.record d.b.U d.z γ s .all = Schedule.record d.b.U d.z γ' s' .all) {j : Fin m} {T : ℝ}
    (hT : (s j).atCut = .cut T) {A : ℂ ≃ₜ ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hA : A '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' ((d.arc γ (s j)).part a b).openTrace)
    (hS : A '' (IGBlueprint.H ∩ D) ⊆ points d.b.U \ cutSet d γ s) :
    Tendsto (hvalue (rel d γ s M - rel d γ' s' M')) (𝓝[A '' (IGBlueprint.H ∩ D)] (A 0)) (𝓝 0) := by
  obtain ⟨q, hq, h1⟩ := F.arc hT ha hab hb hA
  have hlab : (s j).label = (s' j).label := label_eq (rep_eq hR j)
  have hT' : (s' j).atCut = .cut T := (atCut_eq (rep_eq hR j)).symm.trans hT
  have hl : Ray.live (around d.b.U (d.z (s j).label)) (γ (s j).label) T := by
    have := F.fits j; simp only [hT] at this; exact this
  have hl' : Ray.live (around d.b.U (d.z (s j).label)) (γ' (s j).label) T := by
    have := F'.fits j; simp only [hT', ← hlab] at this; exact this
  -- a stage beyond the cut in both samples
  have hV : ∀ k, points (exhauster (around d.b.U (d.z (s j).label)) k) ⊆
      points (exhauster (around d.b.U (d.z (s j).label)) (k+1)) := fun k => subset_closure.trans ((F.rg _).ex.1 k).2.2
  obtain ⟨k₁, hk₁⟩ := hl
  obtain ⟨k₂, hk₂⟩ := hl'
  let k := max k₁ k₂
  have hk : T ≤ Ray.endTime (around d.b.U (d.z (s j).label)) (γ (s j).label) k :=
    hk₁.trans (N30_1ClockConsistency.past_of_consistent hV (F.rg _).cons (le_max_left _ _)).1
  have hk' : T ≤ Ray.endTime (around d.b.U (d.z (s j).label)) (γ' (s j).label) k :=
    hk₂.trans (N30_1ClockConsistency.past_of_consistent hV (F'.rg _).cons (le_max_right _ _)).1
  obtain ⟨hseen, hgap⟩ := gap F F' hR hT hq.le (hq.le.trans hk) (hq.le.trans hk')
  set i := (s j).label with hi
  set W := points (Schedule.outside d.b.U d.z γ s) with hW
  have hWo : IsOpen W := (Schedule.outside d.b.U d.z γ s).isOpen
  have hWU : W ⊆ points d.b.U := by rw [hW, F.outside]; exact sdiff_subset
  have hWK : W ⊆ points d.b.U \ cutSet d γ s := by
    rw [hW, F.outside]
    exact sdiff_subset_sdiff_right (iUnion_subset fun j => subset_iUnion (fun j => (s j).seen d.b.U d.z γ) j.1)
  have hW' : W = points (Schedule.outside d.b.U d.z γ' s') := outside_eq_of F F' hR
  -- the earlier request is part of the observed set
  have hore : (ore d i q k γ 0).seen d.b.U d.z γ ⊆ (s j).seen d.b.U d.z γ := by
    rw [ore_eq (hq.le.trans hk)]
    have e1 : (s j).seen d.b.U d.z γ = (RayCut.cut T).pointsSeen d.b.U (d.z i) (γ i) := by
      unfold Request.seen; rw [hT]
    rw [e1, F.front i ⟨k, hk⟩]
    show (RayCut.cut q).pointsSeen d.b.U (d.z i) (γ i) ⊆ _
    rw [F.front i ⟨k, hq.le.trans hk⟩]
    exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hq.le))
  have hsub : W ⊆ points (Schedule.outside d.b.U d.z γ (ore d i q k γ)) := by
    rw [hW, F.outside, ore_outside]
    refine sdiff_subset_sdiff_right ((closure_mono hore).trans ?_)
    rw [(F.seen_closed j).closure_eq]
    exact subset_iUnion (fun j => (s j).seen d.b.U d.z γ) j
  have hsub' : W ⊆ points (Schedule.outside d.b.U d.z γ' (ore d i q k γ')) := by
    have : points (Schedule.outside d.b.U d.z γ' (ore d i q k γ')) =
        points (Schedule.outside d.b.U d.z γ (ore d i q k γ)) := by rw [ore_outside, ore_outside, hseen]
    rwa [this]
  -- a scale without isolated seeds
  let X : Set ℂ := A.symm '' range d.z \ {0}
  have hXf : X.Finite := ((finite_range d.z).image _).subset sdiff_subset
  obtain ⟨ε₀, hε₀, hX⟩ := Metric.isOpen_iff.1 hXf.isClosed.isOpen_compl 0 (fun h => h.2 rfl)
  set ε := min ε₀ (1/2) with hε
  have hε0 : 0 < ε := lt_min hε₀ (by norm_num)
  have hε2 : ε ≤ 1/2 := min_le_right _ _
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
  let B : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (ε:ℂ) hεc).trans A
  have hB : ∀ w, B w = A (ε * w) := fun w => rfl
  have hB0 : B ((0:ℝ):ℂ) = A 0 := by rw [hB]; simp
  have hBr : B '' (Complex.ofReal '' Ioo (-1) 1) ⊆ (ore d i q k γ 0).seen d.b.U d.z γ := by
    rw [ore_eq (hq.le.trans hk)]
    refine Subset.trans ?_ h1
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨ε * x, ⟨?_, ?_⟩, rfl⟩, by rw [hB]; push_cast; rfl⟩ <;> nlinarith [hx.1, hx.2]
  have hBs : B '' (IGBlueprint.H ∩ D) = A '' (IGBlueprint.H ∩ ball 0 ε) := by
    ext w
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      refine ⟨ε * u, ⟨?_, ?_⟩, rfl⟩
      · show 0 < ((ε:ℂ) * u).im
        rw [Complex.im_ofReal_mul]
        exact mul_pos hε0 hu1
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
        have : ‖u‖ < 1 := mem_ball_zero_iff.1 hu2
        nlinarith
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      refine ⟨(ε:ℂ)⁻¹ * u, ⟨?_, ?_⟩, by rw [hB, mul_inv_cancel_left₀ hεc]⟩
      · show 0 < ((ε:ℂ)⁻¹ * u).im
        rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
        exact mul_pos (inv_pos.2 hε0) hu1
      · show (ε:ℂ)⁻¹ * u ∈ ball (0:ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
        rw [inv_mul_lt_iff₀ hε0, mul_one]
        exact mem_ball_zero_iff.1 hu2
  have hBW : B '' (IGBlueprint.H ∩ D) ⊆ W := by
    rw [hBs]
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
    have hu3 : A u ∈ points d.b.U \ cutSet d γ s := hS ⟨u, ⟨hu1, ball_subset_ball (hε2.trans (by norm_num)) hu2⟩, rfl⟩
    rw [hW, F.outside]
    refine ⟨hu3.1, fun h => ?_⟩
    obtain ⟨j', hj'⟩ := mem_iUnion.1 h
    by_cases hseed : (s j').atCut = .seed
    · have : A u = d.z (s j').label := by
        unfold Request.seen at hj'; rw [hseed] at hj'; exact hj'
      refine hX (ball_subset_ball (min_le_left _ _) hu2) ⟨⟨_, ⟨_, rfl⟩, by rw [← this, A.symm_apply_apply]⟩, fun h0 => ?_⟩
      rw [mem_singleton_iff.1 h0] at hu1
      exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hu1)
    · exact hu3.2 (mem_iUnion.2 ⟨⟨j', hseed⟩, hj'⟩)
  have t1 := F.bank i q k hsub B hBr hBW 0 (by norm_num)
  have t2 := F'.bank i q k (hW' ▸ hsub') B (hseen ▸ hBr) (hW' ▸ hBW) 0 (by norm_num)
  have t3 := t1.sub t2
  rw [sub_zero, hB0] at t3
  -- the values
  have hM := HD.mono F.harm hWK
  have hM' := HD.mono F'.harm (cutSet_eq F F' hR ▸ hWK)
  have hd1 := HD.sub hM (HD.mono (F.harm₁ i q k) hsub)
  have hd2 := HD.sub hM' (HD.mono (F'.harm₁ i q k) hsub')
  have t4 : Tendsto (hvalue (rel d γ s M - rel d γ' s' M')) (𝓝[B '' (IGBlueprint.H ∩ D)] (A 0)) (𝓝 0) := by
    refine t3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    unfold rel
    rw [hgap, HD.value_sub hWo hWU hd1 hd2 (hBW hw)]
  refine t4.mono_left (nhdsWithin_le_iff.2 ?_)
  rw [hBs]
  refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (A.isOpenMap.image_mem_nhds (ball_mem_nhds (0:ℂ) hε0)))) ?_
  rintro _ ⟨⟨u, hu, rfl⟩, v, hv, he⟩
  obtain rfl := A.injective he
  exact ⟨v, ⟨hu.1, hv⟩, rfl⟩

theorem rel_harm (F : Fine d f μ γ s M) : HarmonicDist (rel d γ s M) (points d.b.U \ cutSet d γ s) :=
  N30_2Ker.harmonicDist_shift F.harm _

/-- **Vanishing at the observed set.** -/
theorem pair_near (F : Fine d f μ γ s M) (F' : Fine d f μ' γ' s' M') (hU : IsConnected (points d.b.U))
    (hR : Schedule.record d.b.U d.z γ s .all = Schedule.record d.b.U d.z γ' s' .all) (x : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ O, IsOpen O ∧ cutSet d γ s ⊆ O ∧ O ⊆ points d.b.U ∧
      ∀ z ∈ connectedComponentIn (points d.b.U \ cutSet d γ s) x ∩ O, |hvalue (rel d γ s M - rel d γ' s' M') z| ≤ a := by
  obtain ⟨hK, hKU, -, -⟩ := F.cut_basic
  have hKK := cutSet_eq F F' hR
  have hWo := isOpen_off (U := d.b.U) hK.isClosed
  have hh := rel_harm F
  have hh' : HarmonicDist (rel d γ' s' M') (points d.b.U \ cutSet d γ s) := hKK ▸ rel_harm F'
  obtain ⟨V, hVU, hVs, hKV, S, hS, hSc⟩ := exists_smooth_window hU hK hKU
  obtain ⟨l, e, hcut, hcov⟩ := exists_cuts (d := d) s F.full
  obtain ⟨hfit, hfull⟩ := F.sub e
  have hun : Schedule.union d.b.U d.z γ (s ∘ e) = cutSet d γ s := by
    rw [hcov γ]; exact (F.thin l (s ∘ e) hfit hfull).2.2.1
  refine near_all (V := V) (c := d.arc γ ∘ (s ∘ e)) hK hKV hVU ?_ ?_ ?_ ?_ hS hSc x ha
  · exact (HD.value hWo sdiff_subset (HD.sub hh hh')).1
  · intro g r hg hgL
    have h1 := F.log _ hVU.2 hVU.1 g r hg hgL
    have h2 := F'.log _ hVU.2 hVU.1 g r (hKK ▸ hg) hgL
    refine chartBound_of (c := -(ref d γ s : ℝ) * d.p.r - -(ref d γ' s' : ℝ) * d.p.r) h1 h2 fun w hw => ?_
    have hgw := hg.2.2.2.1 hw
    show hvalue (rel d γ s M - rel d γ' s' M') (g w) = _
    rw [HD.value_sub hWo sdiff_subset hh hh' hgw]
    unfold rel
    rw [HD.value_shift hWo sdiff_subset F.harm _ hgw,
      HD.value_shift hWo sdiff_subset (hKK ▸ F'.harm : HarmonicDist M' (points d.b.U \ cutSet d γ s)) _ hgw]
    simp only [Function.comp]
    ring
  · intro i A t u h1 h2 h3 h4 h5
    obtain ⟨T, hT⟩ := hcut i
    exact pair_bank F F' hR hT h1 h2 h3 h4 h5
  · intro A hA
    have := F.exc l (s ∘ e) hfit hcut V hVU hVs (hun ▸ hKV) A (hun ▸ hA)
    exact this

end IGBlueprint.Lib.N30_2Fin
