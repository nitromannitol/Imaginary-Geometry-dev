import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N14_1FinTrcInnDom
import IGBlueprint.Lib.N27_3_OrientPrefix
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.N35_3PolePush
import InteractingSLE.WangWu.ChamberJordan
import InteractingSLE.Spec.Supplement.S7ArcUnion

/-! # Node 11.4: a gate of the alternative chord crosses its transverse once

The component of the start in the region of the alternative chord, with the two transverses taken out,
does not reach the positive half of a gate.  Otherwise a path in that component would join the two
halves of the gate, and the middle of the gate would have the same side of a Jordan curve on both
halves. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric Function
open InteractingSLE InteractingSLE.WangWu

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4W

/-! ### A plane lemma -/

/-- No path can join the two halves of an embedded square off its middle segment, away from a connected
set which holds both ends of the middle segment. -/
theorem no_path_across {Φ : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hc : ContinuousOn Φ {w : ℂ | w.re ∈ Icc (-s) s ∧ w.im ∈ Icc (0:ℝ) 1})
    (hi : InjOn Φ {w : ℂ | w.re ∈ Icc (-s) s ∧ w.im ∈ Icc (0:ℝ) 1})
    {F β : Set ℂ} (hF : IsPreconnected F) (h0 : Φ ⟨0, 0⟩ ∈ F) (h1 : Φ ⟨0, 1⟩ ∈ F)
    (hβc : IsCompact β) (hβ : IsPreconnected β) (hl : Φ ⟨-s, 1/2⟩ ∈ β) (hr : Φ ⟨s, 1/2⟩ ∈ β)
    (hT : ∀ t ∈ Icc (0:ℝ) 1, Φ ⟨0, t⟩ ∉ β) (hFβ : Disjoint F β)
    (hm : ∀ u ∈ Icc (-s) s, Φ ⟨u, 1/2⟩ ∉ F) : False := by
  set Q : Set ℂ := {w : ℂ | w.re ∈ Icc (-s) s ∧ w.im ∈ Icc (0:ℝ) 1} with hQ
  have mv : ∀ t ∈ Icc (0:ℝ) 1, (⟨0, t⟩ : ℂ) ∈ Q := fun t ht =>
    ⟨⟨by show -s ≤ 0; linarith, hs.le⟩, ht⟩
  have mh : ∀ u ∈ Icc (-s) s, (⟨u, 1/2⟩ : ℂ) ∈ Q := fun u hu =>
    ⟨hu, by show (1/2:ℝ) ∈ Icc (0:ℝ) 1; constructor <;> norm_num⟩
  have vc : Continuous fun t : ℝ => (⟨0, t⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]; fun_prop
  have hcv : Continuous fun u : ℝ => (⟨u, 1/2⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]; fun_prop
  set g : ℝ → ℂ := fun t => Φ ⟨0, t⟩ with hg
  have gc : ContinuousOn g (Icc 0 1) := hc.comp vc.continuousOn mv
  have gi : InjOn g (Icc 0 1) := fun a ha b hb e =>
    congrArg Complex.im (hi (mv a ha) (mv b hb) e)
  set σ : Set ℂ := (fun u : ℝ => Φ ⟨u, 1/2⟩) '' Icc (-s) s with hσ
  have σc : IsCompact σ := isCompact_Icc.image_of_continuousOn (hc.comp hcv.continuousOn mh)
  have Lc : IsClosed (β ∪ σ) := (hβc.union σc).isClosed
  have FL : F ⊆ (β ∪ σ)ᶜ := by
    rintro q hq (h | ⟨u, hu, rfl⟩)
    · exact disjoint_left.1 hFβ hq h
    · exact hm u hu hq
  set W : Set ℂ := connectedComponentIn (β ∪ σ)ᶜ (g 0) with hW
  have FW : F ⊆ W := hF.subset_connectedComponentIn h0 FL
  have hab : g 0 ≠ g 1 := fun e =>
    zero_ne_one (gi (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)
  obtain ⟨α, hα, hαW⟩ := N27_3.exists_arc_in_open (Lc.isOpen_compl.connectedComponentIn)
    isPreconnected_connectedComponentIn (FW h0) (FW h1) hab
  obtain ⟨αc, αi, α0, α1⟩ := hα
  have off : ∀ t ∈ Icc (0:ℝ) 1, α t ∈ (β ∪ σ)ᶜ := fun t ht =>
    connectedComponentIn_subset _ _ (hαW (mem_image_of_mem α ht))
  -- the last meeting with the lower half and the next meeting with the upper half
  set S₀ : Set ℝ := Icc 0 1 ∩ α ⁻¹' (g '' Icc 0 (1/2)) with hS₀
  have S0c : IsClosed S₀ := αc.preimage_isClosed_of_isClosed isClosed_Icc
    (isCompact_Icc.image_of_continuousOn (gc.mono (Icc_subset_Icc_right (by norm_num)))).isClosed
  have S0n : S₀.Nonempty := ⟨0, left_mem_Icc.2 zero_le_one, 0, ⟨le_refl _, by norm_num⟩, α0.symm⟩
  have S0b : BddAbove S₀ := ⟨1, fun t h => h.1.2⟩
  set t₀ := sSup S₀ with ht₀
  have m0 : t₀ ∈ S₀ := S0c.csSup_mem S0n S0b
  set S₁ : Set ℝ := Icc t₀ 1 ∩ α ⁻¹' (g '' Icc (1/2) 1) with hS₁
  have S1c : IsClosed S₁ := (αc.mono (Icc_subset_Icc_left m0.1.1)).preimage_isClosed_of_isClosed
    isClosed_Icc (isCompact_Icc.image_of_continuousOn
      (gc.mono (Icc_subset_Icc_left (by norm_num)))).isClosed
  have S1n : S₁.Nonempty := ⟨1, ⟨m0.1.2, le_rfl⟩, 1, ⟨by norm_num, le_rfl⟩, α1.symm⟩
  have S1b : BddBelow S₁ := ⟨t₀, fun t h => h.1.1⟩
  set t₁ := sInf S₁ with ht₁
  have m1 : t₁ ∈ S₁ := S1c.csInf_mem S1n S1b
  obtain ⟨u, hu, eu⟩ := m0.2
  obtain ⟨v, hv, ev⟩ := m1.2
  have uI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
  have vI : v ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hv.1, hv.2⟩
  have mσ : g (1/2) ∈ σ := ⟨0, ⟨by linarith, hs.le⟩, rfl⟩
  have uh : u < 1/2 := lt_of_le_of_ne hu.2 fun h => off t₀ m0.1 (Or.inr (by rw [← eu, h]; exact mσ))
  have m1I : t₁ ∈ Icc (0:ℝ) 1 := ⟨m0.1.1.trans m1.1.1, m1.1.2⟩
  have vh : 1/2 < v := lt_of_le_of_ne hv.1 fun h => off t₁ m1I (Or.inr (by rw [← ev, ← h]; exact mσ))
  have ht01 : t₀ < t₁ := lt_of_le_of_ne m1.1.1 fun h => by
    have : g u = g v := by rw [eu, ev, h]
    have := gi uI vI this
    linarith
  have inner : ∀ t ∈ Ioo t₀ t₁, α t ∉ g '' Icc (0:ℝ) 1 := by
    rintro t ht ⟨τ, hτ, e⟩
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨m0.1.1.trans ht.1.le, ht.2.le.trans m1.1.2⟩
    rcases le_total τ (1/2) with h | h
    · exact not_lt.2 (le_csSup S0b ⟨tI, τ, ⟨hτ.1, h⟩, e⟩) ht.1
    · exact not_lt.2 (csInf_le S1b ⟨⟨ht.1.le, tI.2⟩, τ, ⟨h, hτ.2⟩, e⟩) ht.2
  -- the Jordan curve
  have pa : ∀ r : unitInterval, t₀ + (r:ℝ) * (t₁ - t₀) ∈ Icc t₀ t₁ := fun r =>
    ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩
  have pb : ∀ r : unitInterval, u + (r:ℝ) * (v - u) ∈ Icc u v := fun r =>
    ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩
  have sa : Icc t₀ t₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc m0.1.1 m1.1.2
  have sb : Icc u v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc uI.1 vI.2
  set a : unitInterval → ℂ := fun r => α (t₀ + (r:ℝ) * (t₁ - t₀)) with ha
  set b : unitInterval → ℂ := fun r => g (u + (r:ℝ) * (v - u)) with hb
  have ac : Continuous a := αc.comp_continuous (by fun_prop) fun r => sa (pa r)
  have bc : Continuous b := gc.comp_continuous (by fun_prop) fun r => sb (pb r)
  have ai : Injective a := fun r r' e => by
    have h := αi (sa (pa r)) (sa (pa r')) e
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 ht01.ne') (add_left_cancel h))
  have bi : Injective b := fun r r' e => by
    have h := gi (sb (pb r)) (sb (pb r')) e
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 (uh.trans vh).ne') (add_left_cancel h))
  have a0 : a 0 = α t₀ := by simp [ha]
  have a1 : a 1 = α t₁ := by simp [ha]
  have b0 : b 0 = g u := by simp [hb]
  have b1 : b 1 = g v := by simp [hb]
  have e0 : a 0 = b 0 := by rw [a0, b0, eu]
  have e1 : a 1 = b 1 := by rw [a1, b1, ev]
  have hAB : range a ∩ range b = {a 0, a 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro q ⟨⟨r, rfl⟩, ⟨r', e⟩⟩
      rcases eq_or_lt_of_le (pa r).1 with h | h
      · refine Or.inl (congrArg α ?_)
        rw [← h]
        simp
      rcases eq_or_lt_of_le (pa r).2 with k | k
      · refine Or.inr (mem_singleton_iff.2 (congrArg α ?_))
        rw [k]
        simp
      exact absurd ⟨_, sb (pb r'), e⟩ (inner _ ⟨h, k⟩)
    · rintro q (rfl | h)
      · exact ⟨⟨0, rfl⟩, ⟨0, e0.symm⟩⟩
      · rw [mem_singleton_iff.1 h]
        exact ⟨⟨1, rfl⟩, ⟨1, e1.symm⟩⟩
  have hJ := InteractingSLE.Supp7.ArcUnion.jordanCurve_union_of_arcs ac ai bc bi e0 e1 hAB
  set J : Set ℂ := range a ∪ range b with hJdef
  -- the middle of the gate
  set c : ℂ := ⟨0, 1/2⟩ with hcdef
  have cre : c.re = 0 := rfl
  have cim : c.im = 1/2 := rfl
  have nb : ∀ τ ∈ Icc u v, g τ ∈ range b := by
    intro τ hτ
    have huv : 0 < v - u := by linarith
    refine ⟨⟨(τ - u)/(v - u), div_nonneg (by linarith [hτ.1]) huv.le,
      (div_le_one huv).2 (by linarith [hτ.2])⟩, ?_⟩
    show g (u + (τ - u)/(v - u) * (v - u)) = g τ
    rw [div_mul_cancel₀ _ huv.ne']
    congr 1
    ring
  have mJ : Φ c ∈ J := Or.inr (nb (1/2) ⟨uh.le, vh.le⟩)
  have cnA : Φ c ∉ range a := by
    rintro ⟨r, e⟩
    have := off _ (sa (pa r))
    change a r ∈ (β ∪ σ)ᶜ at this
    rw [e] at this
    exact this (Or.inr mσ)
  have Qn : Q ∈ 𝓝 c := by
    refine mem_of_superset (ball_mem_nhds c (show (0:ℝ) < min s (1/4) from lt_min hs (by norm_num)))
      fun w hw => ?_
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := abs_lt.1 ((abs_re_le_norm (w - c)).trans_lt hw)
    have h2 := abs_lt.1 ((abs_im_le_norm (w - c)).trans_lt hw)
    rw [sub_re, cre] at h1
    rw [sub_im, cim] at h2
    have := min_le_left s (1/4)
    have := min_le_right s (1/4)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have Ac : IsClosed (range a) := (isCompact_range ac).isClosed
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 ((hc.continuousAt Qn).preimage_mem_nhds
    (Ac.isOpen_compl.mem_nhds cnA))
  set ε : ℝ := min (min (δ/4) (min s (1/4))) (min ((1/2 - u)/2) ((v - 1/2)/2)) with hε
  have ε0 : 0 < ε := lt_min (lt_min (by linarith) (lt_min hs (by norm_num)))
    (lt_min (by linarith) (by linarith))
  have εδ : ε ≤ δ/4 := (min_le_left _ _).trans (min_le_left _ _)
  have εs : ε ≤ s := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ε4 : ε ≤ 1/4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have εu : ε ≤ (1/2 - u)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have εv : ε ≤ (v - 1/2)/2 := (min_le_right _ _).trans (min_le_right _ _)
  set box : ℝ → ℝ → Set ℂ := fun l r => {w : ℂ | w.re ∈ Ioo l r ∧ w.im ∈ Ioo (1/2 - ε) (1/2 + ε)}
    with hbox
  set R : Set ℂ := box (-ε) ε with hR
  have RQ : R ⊆ Q := by
    rintro w ⟨h1, h2⟩
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have Rball : R ⊆ ball c δ := by
    rintro w ⟨h1, h2⟩
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
    have k1 : |(w - c).re| < ε := by
      rw [sub_re, cre, sub_zero]; exact abs_lt.2 h1
    have k2 : |(w - c).im| < ε := by
      rw [sub_im, cim]; exact abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    linarith
  have Ro : IsOpen R :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have cR : c ∈ R := ⟨⟨by show -ε < 0; linarith, ε0⟩, by show 1/2 - ε < 1/2; linarith,
    by show (1/2:ℝ) < 1/2 + ε; linarith⟩
  have nbhd : Φ '' R ∈ 𝓝 (Φ c) :=
    (N14_1FinTrcInn.open_image Ro (hc.mono RQ) (hi.mono RQ)).mem_nhds (mem_image_of_mem Φ cR)
  have noJ : ∀ w ∈ R, w.re ≠ 0 → Φ w ∉ J := by
    rintro w hw hne (h | ⟨r, e⟩)
    · exact hδ (Rball hw) h
    · have hτ := sb (pb r)
      have := hi (mv _ hτ) (RQ hw) e
      exact hne (congrArg Complex.re this).symm
  have sides : ∀ w ∈ R, Φ w ∉ J → w.re ≠ 0 := by
    intro w hw hn h0'
    have e : w = ⟨0, w.im⟩ := Complex.ext h0' rfl
    refine hn (Or.inr ?_)
    rw [e]
    exact nb w.im ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have conv : ∀ l r, Convex ℝ (box l r) := fun l r =>
    ((convex_Ioo l r).linear_preimage reLm).inter
      ((convex_Ioo (1/2 - ε) (1/2 + ε)).linear_preimage imLm)
  have halfpre : ∀ l r, box l r ⊆ R → IsPreconnected (Φ '' box l r) := fun l r h =>
    (conv l r).isPreconnected.image _ (hc.mono (h.trans RQ))
  have Bp : box 0 ε ⊆ R := fun w hw => ⟨⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩
  have Bm : box (-ε) 0 ⊆ R := fun w hw => ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hw.2⟩
  have Dp : Disjoint (Φ '' box 0 ε) J := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩
    exact noJ w (Bp hw) hw.1.1.ne'
  have Dm : Disjoint (Φ '' box (-ε) 0) J := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩
    exact noJ w (Bm hw) hw.1.2.ne
  set p' : ℂ := ⟨ε/2, 1/2⟩ with hp'
  set q' : ℂ := ⟨-(ε/2), 1/2⟩ with hq'
  have imI : (1/2:ℝ) ∈ Ioo (1/2 - ε) (1/2 + ε) := ⟨by linarith, by linarith⟩
  have p'B : p' ∈ box 0 ε := ⟨⟨half_pos ε0, half_lt_self ε0⟩, imI⟩
  have q'B : q' ∈ box (-ε) 0 :=
    ⟨⟨by show -ε < -(ε/2); linarith, by show -(ε/2) < 0; linarith⟩, imI⟩
  -- the two halves lie on different sides
  have diff : (Φ p' ∈ jordanIn J ∧ Φ q' ∈ jordanOut J) ∨
      (Φ p' ∈ jordanOut J ∧ Φ q' ∈ jordanIn J) := by
    obtain ⟨_, ⟨w1, w1R, rfl⟩, w1in⟩ := mem_closure_iff_nhds.1 (mem_closure_jordanIn hJ mJ) _ nbhd
    obtain ⟨_, ⟨w2, w2R, rfl⟩, w2out⟩ := mem_closure_iff_nhds.1 (mem_closure_jordanOut hJ mJ) _ nbhd
    have n1 := sides w1 w1R w1in.1
    have n2 := sides w2 w2R w2out.1
    have inB : ∀ w ∈ R, 0 < w.re → w ∈ box 0 ε := fun w hw h => ⟨⟨h, hw.1.2⟩, hw.2⟩
    have inB' : ∀ w ∈ R, w.re < 0 → w ∈ box (-ε) 0 := fun w hw h => ⟨⟨hw.1.1, h⟩, hw.2⟩
    have notboth : ∀ l r, box l r ⊆ R → Disjoint (Φ '' box l r) J → w1 ∈ box l r → w2 ∈ box l r → False := by
      intro l r h d k1 k2
      have i1 := IsPreconnected.subset_jordanIn hJ (halfpre l r h) d
        ⟨_, mem_image_of_mem Φ k1, w1in⟩
      exact disjoint_left.1 (disjoint_jordanIn_jordanOut J) (i1 (mem_image_of_mem Φ k2)) w2out
    rcases lt_or_gt_of_ne n1 with s1 | s1 <;> rcases lt_or_gt_of_ne n2 with s2 | s2
    · exact (notboth _ _ Bm Dm (inB' _ w1R s1) (inB' _ w2R s2)).elim
    · refine Or.inr ⟨?_, ?_⟩
      · exact IsPreconnected.subset_jordanOut hJ (halfpre _ _ Bp) Dp
          ⟨_, mem_image_of_mem Φ (inB _ w2R s2), w2out⟩ (mem_image_of_mem Φ p'B)
      · exact IsPreconnected.subset_jordanIn hJ (halfpre _ _ Bm) Dm
          ⟨_, mem_image_of_mem Φ (inB' _ w1R s1), w1in⟩ (mem_image_of_mem Φ q'B)
    · refine Or.inl ⟨?_, ?_⟩
      · exact IsPreconnected.subset_jordanIn hJ (halfpre _ _ Bp) Dp
          ⟨_, mem_image_of_mem Φ (inB _ w1R s1), w1in⟩ (mem_image_of_mem Φ p'B)
      · exact IsPreconnected.subset_jordanOut hJ (halfpre _ _ Bm) Dm
          ⟨_, mem_image_of_mem Φ (inB' _ w2R s2), w2out⟩ (mem_image_of_mem Φ q'B)
    · exact (notboth _ _ Bp Dp (inB _ w1R s1) (inB _ w2R s2)).elim
  -- the path round
  set K : Set ℂ := ((fun x : ℝ => Φ ⟨x, 1/2⟩) '' Icc (-s) (-(ε/2)) ∪ β) ∪
    (fun x : ℝ => Φ ⟨x, 1/2⟩) '' Icc (ε/2) s with hK
  have s1 : Icc (-s) (-(ε/2)) ⊆ Icc (-s) s := Icc_subset_Icc_right (by linarith)
  have s2 : Icc (ε/2) s ⊆ Icc (-s) s := Icc_subset_Icc_left (by linarith)
  have le1 : -s ≤ -(ε/2) := by linarith
  have le2 : ε/2 ≤ s := by linarith
  have Kpre : IsPreconnected K := by
    have k1 : IsPreconnected ((fun x : ℝ => Φ ⟨x, 1/2⟩) '' Icc (-s) (-(ε/2))) :=
      isPreconnected_Icc.image _ (hc.comp hcv.continuousOn fun x hx => mh x (s1 hx))
    have k2 : IsPreconnected ((fun x : ℝ => Φ ⟨x, 1/2⟩) '' Icc (ε/2) s) :=
      isPreconnected_Icc.image _ (hc.comp hcv.continuousOn fun x hx => mh x (s2 hx))
    refine IsPreconnected.union (Φ ⟨s, 1/2⟩) (Or.inr hr) (mem_image_of_mem _ (right_mem_Icc.2 le2))
      ?_ k2
    exact IsPreconnected.union (Φ ⟨-s, 1/2⟩) (mem_image_of_mem _ (left_mem_Icc.2 le1)) hl k1 hβ
  have seg : ∀ x ∈ Icc (-s) s, x ≠ 0 → Φ ⟨x, 1/2⟩ ∉ J := by
    rintro x hx hne (⟨r, e⟩ | ⟨r, e⟩)
    · have := off _ (sa (pa r))
      change a r ∈ (β ∪ σ)ᶜ at this
      rw [e] at this
      exact this (Or.inr ⟨x, hx, rfl⟩)
    · have := hi (mv _ (sb (pb r))) (mh x hx) e
      exact hne (congrArg Complex.re this).symm
  have KJ : Disjoint K J := by
    rw [disjoint_left]
    rintro q ((⟨x, hx, rfl⟩ | hq) | ⟨x, hx, rfl⟩)
    · exact seg x (s1 hx) (by have := hx.2; intro h; linarith)
    · rintro (⟨r, e⟩ | ⟨r, e⟩)
      · have := off _ (sa (pa r))
        change a r ∈ (β ∪ σ)ᶜ at this
        rw [e] at this
        exact this (Or.inl hq)
      · exact hT _ (sb (pb r)) (by change b r ∈ β; rw [e]; exact hq)
    · exact seg x (s2 hx) (by have := hx.1; intro h; linarith)
  have p'K : Φ p' ∈ K := Or.inr (mem_image_of_mem _ (left_mem_Icc.2 le2))
  have q'K : Φ q' ∈ K := Or.inl (Or.inl (mem_image_of_mem _ (right_mem_Icc.2 le1)))
  have d := disjoint_left.1 (disjoint_jordanIn_jordanOut J)
  rcases IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ Kpre KJ with h | h
  · rcases diff with ⟨-, k⟩ | ⟨k, -⟩
    · exact d (h q'K) k
    · exact d (h p'K) k
  · rcases diff with ⟨k, -⟩ | ⟨-, k⟩
    · exact d k (h p'K)
    · exact d k (h q'K)

/-! ### The alternative chord -/

/-- The points of the disc chart of the half plane: an open set of the half plane has open image. -/
theorem isOpen_toDisk_image {V : Set Sph} (hV : IsOpen V) (hVH : V ⊆ half) :
    IsOpen (N36_3.toDisk '' V) := by
  have e : N36_3.toDisk '' V = ball (0:ℂ) 1 ∩ N7_4.cayley ⁻¹' V := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ closure half := subset_closure (hVH hx)
      refine ⟨?_, by rw [mem_preimage, N36_3.cayley_toDisk hx']; exact hx⟩
      obtain ⟨z, hz, rfl⟩ := hVH hx
      have hz' : 0 < z.im := hz
      rw [mem_ball, dist_zero_right, N36_3.toDisk_pt, norm_div,
        div_lt_one (norm_pos_iff.2 (N36_3.add_I_ne hz'.le)),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp
      nlinarith
    · rintro ⟨-, hw⟩
      exact ⟨_, hw, N36_3.toDisk_cayley w⟩
  rw [e]
  exact (N7_4.continuousOn_cayley.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hV

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
  {x₀ : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap} {x : MidChord}

/-- **The positive half of a gate is not reached from the start** off the two transverses. -/
theorem trimRegion_side (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (N : ℕ) :
    let a := farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)
    ∀ i, ∀ w ∈ rect, phys (x.key J₀ J₁ κ) i w ∈
      connectedComponentIn (a.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
        (basePt J₀ J₁ κ phys x) → w.re < 0 := by
  intro a i w hw hC
  have gates := trimRegion_gates E hκ₀ hroom h ok hs N
  have g := h.gates x ok hs
  have hn := h.normal x ok hs
  set z := trim J₀ J₁ κ x with hz
  set key := x.key J₀ J₁ κ with hkey
  set φ := phys key i with hφ
  obtain ⟨φc, φi, φm, φrail, φneg⟩ := gates i
  set U : Set Sph := a.region with hUdef
  set T : Set Sph := ⋃ j, phys key j '' transverse with hTdef
  set C := connectedComponentIn (U \ T) (basePt J₀ J₁ κ phys x) with hCdef
  -- the chart
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  have hE : Extended a.f half (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z) :=
    extended_dilation (Real.exp_pos _) hU hn.1
      (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  have eU : U = dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z :=
    hE.1.2.2.1.image_eq
  rw [← eU] at hE
  have Uo : IsOpen U := hE.1.2.1.1
  have UH : U ⊆ half := by
    rw [eU]
    rintro _ ⟨y, hy, rfl⟩
    exact (dilation_exp_mem_half _ y).2 (hU hy)
  have polU : pole ∉ U := fun k => by
    obtain ⟨v, -, e⟩ := UH k
    exact OnePoint.coe_ne_infty v e
  have goal : a.f pole ∉ U := by
    have hg : a.f pole = J₁.e.turn (pt 0) :=
      (farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N)
        (Φ := Φ) (x₀ := x₀) (R := R z) ok hn).2
    rw [hg]
    intro k
    obtain ⟨v, hv, e⟩ := UH k
    have hv' : 0 < v.im := hv
    have hn0 : J₁.e.turn (pt 0) = pole ∨ J₁.e.turn (pt 0) = pt 0 := by
      cases J₁.e <;> simp [End.turn, N35_3.exchange_zero]
    rcases hn0 with h0 | h0
    · rw [h0] at e
      exact OnePoint.coe_ne_infty v e
    · rw [h0] at e
      rw [OnePoint.coe_injective e] at hv'
      simp at hv'
  have bdry : ∀ p ∈ closure half, p ∉ half → a.f p ∉ U := by
    intro p hp hpn
    induction p using OnePoint.rec with
    | infty => exact goal
    | coe v =>
      have hv : v.im = 0 := by
        have h1 := N36_3.im_of_mem_closure_half hp
        refine le_antisymm (not_lt.1 fun k => hpn ⟨v, k, rfl⟩) h1
      have ev : (pt v) = realPt v.re := by
        refine congrArg pt (Complex.ext rfl ?_)
        simp [hv]
      change a.f (pt v) ∉ U
      rw [ev]
      by_cases k : a.f (realPt v.re) = pole
      · rw [k]; exact polU
      · exact N14_2Fin.boundary_notMem polU hE k
  have fc : ContinuousOn a.f (closure half) := hE.2
  have clU : closure U = a.f '' closure half := by
    have himg : a.f '' half = U := hE.1.2.2.1.image_eq
    refine Subset.antisymm (closure_minimal ?_ ?_) ?_
    · rw [← himg]
      exact image_mono subset_closure
    · exact (isClosed_closure.isCompact.image_of_continuousOn fc).isClosed
    · rw [← himg]
      exact fc.image_closure
  have clUH : closure U ⊆ closure half := closure_mono UH
  set F₀ : Set Sph := closure U \ U with hF₀
  have F0img : F₀ = a.f '' frontier half := by
    have hfr : frontier half = closure half \ half :=
      (show IsOpen half from OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt continuous_const Complex.continuous_im)).frontier_eq
    rw [hfr, hF₀, clU]
    refine Subset.antisymm ?_ ?_
    · rintro q ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, fun k => hq (hE.1.2.2.1.mapsTo k)⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, hpn⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hp, bdry p hp hpn⟩
  have F0pre : IsPreconnected F₀ := by
    rw [F0img]
    exact N17_2Far.isPreconnected_frontier_half.image _ (fc.mono frontier_subset_closure)
  -- the disc picture
  set D := N36_3.toDisk with hD
  have Dc : ContinuousOn D (closure half) := N36_3.continuousOn_toDisk
  have Di : InjOn D (closure half) := fun p hp q hq e => by
    have := congrArg N7_4.cayley e
    rwa [N36_3.cayley_toDisk hp, N36_3.cayley_toDisk hq] at this
  have rectsub : rect ⊆ withRails := fun v hv => ⟨hv.1, Ioo_subset_Icc_self hv.2⟩
  have railcl : ∀ v ∈ withRails, φ v ∈ closure U := by
    intro v hv
    have hv' : v ∈ closure rect := by
      have e : rect = Ioo (-4:ℝ) 4 ×ℂ Ioo (0:ℝ) 1 := by
        ext q
        simp only [rect, mem_ofPred_eq, Complex.mem_reProdIm, mem_Ioo, abs_lt]
      rw [e, Complex.closure_reProdIm, closure_Ioo (show (0:ℝ) ≠ 1 by norm_num)]
      exact ⟨subset_closure (abs_lt.1 hv.1), hv.2⟩
    have h1 := ((φc v hv).mono rectsub).mem_closure_image hv'
    exact closure_mono (MapsTo.image_subset φm) h1
  have railF : ∀ v ∈ withRails \ rect, φ v ∈ F₀ := fun v hv => ⟨railcl v hv.1, (φrail v hv).1⟩
  by_contra hre
  have h0T : φ w ∈ U \ T := connectedComponentIn_subset _ _ hC
  have wre : 0 < w.re := by
    refine lt_of_le_of_ne (not_lt.1 hre) fun k => h0T.2 ?_
    exact mem_iUnion_of_mem i (mem_image_of_mem _ ⟨rectsub hw, k.symm⟩)
  set s := w.re with hsdef
  have s4 : s < 4 := (abs_lt.1 hw.1).2
  set Q : Set ℂ := {v : ℂ | v.re ∈ Icc (-s) s ∧ v.im ∈ Icc (0:ℝ) 1} with hQ
  have QW : Q ⊆ withRails := fun v hv =>
    ⟨abs_lt.2 ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, hv.2⟩
  have φQ : MapsTo φ Q (closure half) := fun v hv => clUH (railcl v (QW hv))
  have Ψc : ContinuousOn (D ∘ φ) Q := Dc.comp (φc.mono QW) φQ
  have Ψi : InjOn (D ∘ φ) Q := Di.comp (φi.mono QW) φQ
  have rect_of : ∀ u : ℝ, |u| < 4 → (⟨u, 1/2⟩ : ℂ) ∈ rect := fun u hu =>
    ⟨hu, by show (0:ℝ) < 1/2; norm_num, by show (1/2:ℝ) < 1; norm_num⟩
  have pC : φ ⟨-s, 1/2⟩ ∈ C := by
    refine φneg _ (rect_of _ ?_) (show -s < 0 by linarith)
    rw [abs_neg, abs_of_pos wre]
    exact s4
  -- the positive half of the gate is in the same component
  set Rp : Set ℂ := Ioo (0:ℝ) 4 ×ℂ Ioo (0:ℝ) 1 with hRp
  have Rprect : Rp ⊆ rect := fun v hv =>
    ⟨abs_lt.2 ⟨by linarith [hv.1.1], hv.1.2⟩, hv.2⟩
  have Rpc : IsPreconnected (φ '' Rp) := by
    have : Convex ℝ Rp :=
      ((convex_Ioo (0:ℝ) 4).linear_preimage reLm).inter ((convex_Ioo (0:ℝ) 1).linear_preimage imLm)
    exact this.isPreconnected.image _ (φc.mono (Rprect.trans rectsub))
  have wRp : w ∈ Rp := ⟨⟨wre, s4⟩, hw.2⟩
  have RpT : φ '' Rp ⊆ U \ T := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨φm (Rprect hv), fun k => ?_⟩
    obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 k
    by_cases hj : j = i
    · subst hj
      have := φi (transverse_subset_withRails ht) (rectsub (Rprect hv)) e
      rw [this] at ht
      exact hv.1.1.ne' ht.2
    · have d : Disjoint (phys key j '' withRails) (phys key i '' withRails) := by
        have d01 := g.disj
        fin_cases i <;> fin_cases j
        · exact absurd rfl hj
        · exact d01.symm
        · exact d01
        · exact absurd rfl hj
      exact disjoint_left.1 d (mem_image_of_mem _ (transverse_subset_withRails ht))
        (e ▸ mem_image_of_mem _ (rectsub (Rprect hv)))
  have RpC : φ '' Rp ⊆ C := by
    have h1 := Rpc.subset_connectedComponentIn (mem_image_of_mem φ wRp) RpT
    rwa [← connectedComponentIn_eq hC] at h1
  have qC : φ ⟨s, 1/2⟩ ∈ C := by
    refine RpC (mem_image_of_mem _ ⟨⟨wre, s4⟩, ?_, ?_⟩)
    · show (0:ℝ) < 1/2; norm_num
    · show (1/2:ℝ) < 1; norm_num
  -- a path round, in the disc picture
  have Tc : IsClosed T := by
    have tc : IsCompact transverse := by
      have e : transverse = (fun t : ℝ => (⟨0, t⟩ : ℂ)) '' Icc 0 1 := by
        ext v
        constructor
        · intro hv
          exact ⟨v.im, hv.1.2, Complex.ext hv.2.symm rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨by show |(0:ℝ)| < 4; norm_num, ht⟩, rfl⟩
      rw [e]
      exact isCompact_Icc.image (by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
    refine isClosed_iUnion_of_finite fun j => (tc.image_of_continuousOn ?_).isClosed
    exact (gates j).1.mono transverse_subset_withRails
  have UTH : U \ T ⊆ half := sdiff_subset.trans UH
  set V : Set ℂ := D '' (U \ T) with hV
  have Vo : IsOpen V := isOpen_toDisk_image (Uo.sdiff Tc) UTH
  have CUT : C ⊆ U \ T := connectedComponentIn_subset _ _
  have Ccl : C ⊆ closure half := CUT.trans (UTH.trans subset_closure)
  have DC : IsPreconnected (D '' C) := isPreconnected_connectedComponentIn.image _ (Dc.mono Ccl)
  set E' := connectedComponentIn V (D (φ ⟨-s, 1/2⟩)) with hE'
  have CE : D '' C ⊆ E' :=
    DC.subset_connectedComponentIn (mem_image_of_mem D pC) (image_mono CUT)
  have pE : D (φ ⟨-s, 1/2⟩) ∈ E' := CE (mem_image_of_mem D pC)
  have qE : D (φ ⟨s, 1/2⟩) ∈ E' := CE (mem_image_of_mem D qC)
  have Ec : IsConnected E' := ⟨⟨_, pE⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := (Vo.connectedComponentIn.isConnected_iff_isPathConnected.1 Ec).joinedIn _ pE _ qE
  have γV : range γ ⊆ V := by
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset _ _ (hγ t)
  have F0cl : F₀ ⊆ closure half := sdiff_subset.trans clUH
  refine no_path_across (Φ := D ∘ φ) (s := s) (F := D '' F₀) (β := range γ) wre Ψc Ψi
    (F0pre.image _ (Dc.mono F0cl)) ?_ ?_ (isCompact_range γ.continuous)
    (isPreconnected_range γ.continuous) ⟨0, γ.source⟩ ⟨1, γ.target⟩ ?_ ?_ ?_
  · refine mem_image_of_mem D (railF _ ⟨⟨by show |(0:ℝ)| < 4; norm_num, ?_⟩, fun k => ?_⟩)
    · show (0:ℝ) ∈ Icc (0:ℝ) 1; exact left_mem_Icc.2 zero_le_one
    · exact lt_irrefl (0:ℝ) k.2.1
  · refine mem_image_of_mem D (railF _ ⟨⟨by show |(0:ℝ)| < 4; norm_num, ?_⟩, fun k => ?_⟩)
    · show (1:ℝ) ∈ Icc (0:ℝ) 1; exact right_mem_Icc.2 zero_le_one
    · exact lt_irrefl (1:ℝ) k.2.2
  · intro t ht k
    obtain ⟨q, hq, e⟩ := γV k
    have m : (⟨0, t⟩ : ℂ) ∈ withRails := ⟨by show |(0:ℝ)| < 4; norm_num, ht⟩
    have := Di (subset_closure (UTH hq)) (clUH (railcl _ m)) e
    exact hq.2 (mem_iUnion_of_mem i (this ▸ mem_image_of_mem _ ⟨m, rfl⟩))
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ k
    obtain ⟨q, hq, e⟩ := γV k
    have := Di (subset_closure (UTH hq)) (F0cl hp) e
    exact hp.2 (this ▸ hq.1)
  · rintro u hu ⟨p, hp, e⟩
    have m : (⟨u, 1/2⟩ : ℂ) ∈ rect := rect_of u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have := Di (F0cl hp) (clUH (subset_closure (φm m))) e
    exact hp.2 (this ▸ φm m)

/-- **The field `sidesAlt`** of `TrimRegionAt` for the alternative chord. -/
theorem trimRegion_sidesAlt (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (N : ℕ) :
    let a := farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)
    ∀ i, ∀ w ∈ rect, (phys (x.key J₀ J₁ κ) i w ∈
      connectedComponentIn (a.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
        (basePt J₀ J₁ κ phys x) ↔ w.re < 0) := by
  intro a i w hw
  exact ⟨trimRegion_side E hκ₀ hroom h ok hs N i w hw,
    (trimRegion_gates E hκ₀ hroom h ok hs N i).2.2.2.2 w hw⟩

end IGBlueprint.Lib.N11_4
