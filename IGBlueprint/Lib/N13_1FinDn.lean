import IGBlueprint.Lib.N13_1FinIns

/-!
# Node 13.1: the products of the density under dilations and limits

`slit_dil`, `full_dil`: the products do not change when the curve and the marks are dilated. `slit_tend`,
`full_tend`: they converge when the curves and the marks converge. `IsPre.scale`, `IsPre.lim`: the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {n : ℕ}

theorem mul_ray {a x : ℝ} (ha : 0 < a) (hx : x ∈ s.ray) : a * x ∈ s.ray := by
  show 0 < s.sign * (a * x)
  rw [mul_left_comm]; exact mul_pos ha hx

theorem slit_dil {a : ℝ} (ha : 0 < a) {c : Curve} (hc : Middle c) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ s.ray)
    (b : Fin n → ℝ) : slitPower k (List.ofFn fun i => (a * x i, b i)) (c.map (aff a 0)) =
      slitPower k (List.ofFn fun i => (x i, b i)) c := by
  rw [slit_ofFn, slit_ofFn]
  exact Finset.prod_congr rfl fun i _ => by rw [sideD_aff ha hc (hx i)]

theorem full_dil {a : ℝ} (ha : 0 < a) {c : Curve} (hc : Middle c) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ s.ray)
    (b : Fin n → ℝ) : fullF k (List.ofFn fun i => (a * x i, b i)) (c.map (aff a 0)) =
      fullF k (List.ofFn fun i => (x i, b i)) c := by
  rw [full_ofFn, full_ofFn]
  simp only [sideD_aff ha hc (hx _), ratio_aff ha hc (hx _) (hx _)]

section Limit

variable {c : ℕ → Curve} {c' : Curve} {x : ℕ → Fin n → ℝ} {x' : Fin n → ℝ}

theorem slit_tend (hc : Tendsto c atTop (𝓝 c')) (hM : ∀ n, Middle (c n)) (hM' : Middle c')
    (hx : ∀ n i, x n i ∈ s.ray) (hx' : ∀ i, x' i ∈ s.ray) (hl : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (x' i)))
    (b : Fin n → ℝ) : Tendsto (fun n => slitPower k (List.ofFn fun i => (x n i, b i)) (c n)) atTop
      (𝓝 (slitPower k (List.ofFn fun i => (x' i, b i)) c')) := by
  simp only [slit_ofFn]
  refine tendsto_finsetProd _ fun i _ => ?_
  exact (sideD_lim hc hM hM' (fun n => hx n i) (hx' i) (hl i)).rpow_const
    (.inl ((nrm_of_middle hM' s).sideD_pos (hx' i)).ne')

theorem full_tend (hc : Tendsto c atTop (𝓝 c')) (hM : ∀ n, Middle (c n)) (hM' : Middle c')
    (hx : ∀ n i, x n i ∈ s.ray) (hx' : ∀ i, x' i ∈ s.ray) (hl : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (x' i)))
    (hm : StrictMono fun i => |x' i|) (b : Fin n → ℝ) :
    Tendsto (fun n => fullF k (List.ofFn fun i => (x n i, b i)) (c n)) atTop
      (𝓝 (fullF k (List.ofFn fun i => (x' i, b i)) c')) := by
  have hN := nrm_of_middle hM' s
  simp only [full_ofFn]
  refine ((tendsto_finsetProd _ fun i _ => ?_).mul (tendsto_finsetProd _ fun i _ =>
    tendsto_finsetProd _ fun j _ => ?_)).mul (tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ => ?_)
  · exact (sideD_lim hc hM hM' (fun n => hx n i) (hx' i) (hl i)).rpow_const (.inl (hN.sideD_pos (hx' i)).ne')
  · split_ifs with h
    · exact (tendsto_const_nhds.sub (ratio_lim hc hM hM' (fun n => hx n i) (hx' i) (hl i) (fun n => hx n j)
        (hx' j) (hl j))).rpow_const (.inl (hN.ratio (hx' i) (hx' j) (hm h)).ne')
    · exact tendsto_const_nhds
  · split_ifs with h
    · refine (ratio_lim hc hM hM' (fun n => hx n i) (hx' i) (hl i) (fun n => hx n j)
        (hx' j) (hl j)).rpow_const (.inl ?_)
      rw [hN.rEq (hx' i) (hx' j)]
      exact (div_pos (abs_pos.2 (ray_ne (hN.inv _ (hx' i)).1)) (abs_pos.2 (ray_ne (hN.inv _ (hx' j)).1))).ne'
    · exact tendsto_const_nhds

end Limit

theorem IsPre.scale {f g : SphereMap} {z : Sph} {x a : ℝ} (h : IsPre f s z x) (ha : 0 < a)
    (hg : EqOn g (f ∘ aff a 0) (closure half)) : IsPre g s z (a⁻¹ * x) where
  mem := mul_ray (inv_pos.2 ha) h.mem
  val := by
    rw [hg (realPt_mem _), Function.comp_apply, aff_real, mul_inv_cancel_left₀ ha.ne']; exact h.val
  uniq y hy hy' := by
    rw [hg (realPt_mem _), Function.comp_apply, aff_real] at hy'
    rw [← h.uniq _ (mul_ray ha hy) hy', inv_mul_cancel_left₀ ha.ne']

/-- **The marks converge.** -/
theorem IsPre.lim {f : ℕ → SphereMap} {g : SphereMap} {z : Sph} {x : ℕ → ℝ} {x' : ℝ}
    (h : ∀ n, IsPre (f n) s z (x n)) (h' : IsPre g s z x') (hC : N8_1Fin.CC f g) (h0 : g (pt 0) ≠ z)
    (h1 : g pole ≠ z) : Tendsto x atTop (𝓝 x') := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have key : Tendsto (fun n => realPt (x n)) atTop (𝓝 (realPt x')) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨q, hq, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun j => realPt (x (ns j))) fun j => realPt_mem _
    refine ⟨φ, ?_⟩
    have hn : Tendsto (fun j => ns (φ j)) atTop atTop := hns.comp hφ.tendsto_atTop
    have e1 := (hC.sub hn).at hl (fun j => realPt_mem _) hq
    have e2 : g q = z := tendsto_nhds_unique (e1.congr fun j => (h (ns (φ j))).val) tendsto_const_nhds
    -- the limit point is on the closed bank
    have hcl : IsClosed (insert pole (realPt '' {y : ℝ | 0 ≤ s.sign * y})) := by
      have : insert pole (realPt '' {y : ℝ | 0 ≤ s.sign * y}) = {p : Sph | p = pole ∨ (p ≠ pole ∧
          0 ≤ s.sign * (value p).re ∧ (value p).im = 0)} := by
        ext p; constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨OnePoint.coe_ne_infty _, by simpa [realPt, value, pt] using hy, by simp [realPt, value, pt]⟩
        · rintro (rfl | ⟨hp, h2, h3⟩)
          · exact .inl rfl
          · refine .inr ⟨(value p).re, h2, ?_⟩
            rw [← N17_2Chart.pt_value hp]
            show pt _ = pt _
            congr 1
            exact Complex.ext (by simp [value, pt]) (by simp [value, pt] at h3 ⊢; exact h3.symm)
      rw [this, ← isOpen_compl_iff]
      have h4 : {p : Sph | p = pole ∨ (p ≠ pole ∧ 0 ≤ s.sign * (value p).re ∧ (value p).im = 0)}ᶜ =
          pt '' {z : ℂ | ¬ (0 ≤ s.sign * z.re ∧ z.im = 0)} := by
        ext p; constructor
        · intro hp
          have hne : p ≠ pole := fun e => hp (.inl e)
          exact ⟨value p, fun h5 => hp (.inr ⟨hne, h5⟩), N17_2Chart.pt_value hne⟩
        · rintro ⟨w, hw, rfl⟩ (h5 | ⟨-, h5⟩)
          · exact OnePoint.coe_ne_infty _ h5
          · exact hw h5
      rw [h4]
      refine OnePoint.isOpenMap_coe _ ?_
      rw [show {z : ℂ | ¬ (0 ≤ s.sign * z.re ∧ z.im = 0)} = {z : ℂ | 0 ≤ s.sign * z.re ∧ z.im = 0}ᶜ from rfl,
        isOpen_compl_iff]
      exact (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    have hpos : ∀ j, 0 < s.sign * x (ns (φ j)) := fun j => (h (ns (φ j))).mem
    have hq' := hcl.mem_of_tendsto hl (.of_forall fun j => .inr ⟨x (ns (φ j)), (hpos j).le, rfl⟩)
    have hqe : q = realPt x' := by
      rcases hq' with rfl | ⟨y, hy, rfl⟩
      · exact absurd e2 h1
      · rcases (show 0 ≤ s.sign * y from hy).eq_or_lt with h2 | h2
        · have : y = 0 := by
            rcases mul_eq_zero.1 h2.symm with h3 | h3
            · exact absurd h3 (sign_ne s)
            · exact h3
          subst this
          exact absurd e2 h0
        · rw [h'.uniq y h2 e2]
    rw [← hqe]; exact hl
  have h2 : Tendsto (fun n => ((x n : ℝ) : ℂ)) atTop (𝓝 ((x' : ℝ) : ℂ)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 key
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  exact h3

end IGBlueprint.Lib.N13_1Fin
