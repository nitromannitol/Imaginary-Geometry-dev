import IGBlueprint.Lib.N74_1Jordan

/-!
# Node 74.1: the uniform gap at cut `0`

(IG.tex, proof of the derivative at the seed.) For rays whose paths lie in a compact family of
simple curves, the tip and seed accesses at cut `0` are a uniform distance apart.

* `chord_crosscut`: a crosscut of good radius has an image of small spherical diameter
  (spherical length–area, `N74_1Sph`).
* `arc_in`: a subarc of a simple curve between two points of a connected part of its trace.
* `isPreconnected_cap`: a cap of the unit circle is connected.
* `gap_uniform_zero`: the uniform gap (G0), from the crosscut contradiction `N74_1Jordan`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace IGBlueprint.Lib.N74_1Gap

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N74_1Jordan

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ### Inversion preserves the chordal distance -/

theorem sarg_inv {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sarg (pt a⁻¹) (pt b⁻¹) = sarg (pt a) (pt b) := by
  rw [N74_1Prefix.sarg_pt, N74_1Prefix.sarg_pt]
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hs : ∀ {c : ℂ}, 0 < ‖c‖ → Real.sqrt (1 + ‖c⁻¹‖ ^ 2) = Real.sqrt (1 + ‖c‖ ^ 2) / ‖c‖ := by
    intro c hc
    rw [norm_inv, show 1 + ‖c‖⁻¹ ^ 2 = (1 + ‖c‖ ^ 2) / ‖c‖ ^ 2 by field_simp; try ring,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hc.le]
  rw [hs hna, hs hnb, inv_sub_inv ha hb, norm_div, norm_mul, norm_sub_rev b a]
  have h1 : 0 < Real.sqrt (1 + ‖a‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (1 + ‖b‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-! ### The crosscut has a short image -/

section Chord

variable {K : Set ℂ} {F : SphereMap} (hF : reciprocalDisk K 0 F) (h0 : (0 : ℂ) ∈ K)
  {o : ℂ} (ho : ‖o‖ = 1)
include hF h0 ho

/-- The reciprocal chart rotated so that `-1` goes to `o`. -/
def H (F : SphereMap) (o : ℂ) : ℂ → ℂ := fun z => N74_1Ray.recip F (-o * z)

omit hF h0 in
theorem mapsTo_rot : MapsTo (fun z : ℂ => -o * z) D D := fun z hz => by
  show _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, norm_mul, norm_neg, ho, one_mul]
  exact mem_ball_zero_iff.1 hz

theorem differentiableOn_H : DifferentiableOn ℂ (H F o) D :=
  (N74_1Ray.differentiableOn_recip hF h0).comp (by fun_prop : Differentiable ℂ fun z : ℂ => -o * z).differentiableOn
    (mapsTo_rot ho)

theorem injOn_H : InjOn (H F o) D := by
  intro z hz w hw h
  have ho0 : -o ≠ 0 := neg_ne_zero.2 fun h => by rw [h, norm_zero] at ho; exact zero_ne_one ho
  exact mul_left_cancel₀ ho0 (N74_1Ray.injOn_recip hF h0 (mapsTo_rot ho hz)
    (mapsTo_rot ho hw) h)

omit hF h0 ho in
theorem rot_pz (r θ : ℝ) : -o * N74_1Area.pz (-1) r θ = cc o r θ := by
  rw [N74_1Area.pz, cc, cis_eq]
  ring

/-- **A crosscut of good radius is short.** -/
theorem chord_crosscut {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hell : N74_1Area.ell (N74_1Sph.wt (H F o) D) (-1) r ≤ ENNReal.ofReal ε) :
    ∀ θ ∈ Icc (-gam r) (gam r), ∀ θ' ∈ Icc (-gam r) (gam r),
      sdist (F (pt (cc o r θ))) (F (pt (cc o r θ'))) ≤ 4 * π * ε := by
  have hD : ∀ {w : ℂ}, w ∈ D ↔ ‖w‖ < 1 := fun {w} => mem_ball_zero_iff
  have hbij := hF.1.1.2.2.1
  have hpole : F (pt 0) = pole := hF.2.1
  have hptinj : Function.Injective pt := OnePoint.coe_injective
  have hpt : Continuous pt := OnePoint.continuous_coe
  -- interior values
  have hfacts : ∀ {w : ℂ}, w ∈ D → w ≠ 0 →
      value (F (pt w)) ≠ 0 ∧ pt (value (F (pt w))) = F (pt w) := by
    intro w hw hw0
    have hin : F (pt w) ∈ unboundedComp K := hbij.mapsTo (mem_image_of_mem pt hw)
    have hnp : F (pt w) ≠ pole := fun h => by
      have := hbij.injOn (mem_image_of_mem pt hw)
        (mem_image_of_mem pt (hD.2 (by rw [norm_zero]; exact one_pos))) (h.trans hpole.symm)
      exact hw0 (hptinj this)
    have hv := N17_2Chart.pt_value hnp
    refine ⟨fun h => ?_, hv⟩
    rw [← hv, h] at hin
    exact N74_1Ray.pt_zero_notMem_unboundedComp h0 hin
  have hγ0 := gam_pos hr0 hr1
  have hγπ := gam_lt (r := r) hr0
  set G : ℝ → WithLp 2 (ℂ × ℝ) := fun θ => vec (F (pt (cc o r θ))) with hG
  -- the bound on the open crosscut
  have hopen : ∀ θ ∈ Ioo (-gam r) (gam r), ∀ θ' ∈ Ioo (-gam r) (gam r),
      ‖G θ - G θ'‖ ≤ 8 * ε := by
    have hmono : ∀ θ₁ ∈ Ioo (-gam r) (gam r), ∀ θ₂ ∈ Ioo (-gam r) (gam r), θ₁ ≤ θ₂ →
        ‖G θ₂ - G θ₁‖ ≤ 8 * ε := by
      intro θ₁ h₁ θ₂ h₂ h12
      have hsub : Icc θ₁ θ₂ ⊆ Ioo (-gam r) (gam r) := fun t ht =>
        ⟨lt_of_lt_of_le h₁.1 ht.1, lt_of_le_of_lt ht.2 h₂.2⟩
      have hin : ∀ t ∈ Icc θ₁ θ₂, N74_1Area.pz (-1) r t ∈ D := fun t ht => by
        rw [hD]
        have := hD.1 (cc_mem_D hr0 hr1 ho (hsub ht))
        rwa [← rot_pz, norm_mul, norm_neg, ho, one_mul] at this
      have h := N74_1Sph.chord_le_ell isOpen_ball (differentiableOn_H hF h0 ho) (-1) hr0.le h12
        (fun t ht => ⟨by linarith [(hsub ht).1, Real.pi_pos], by linarith [(hsub ht).2, Real.pi_pos]⟩)
        hin
      have h' : ENNReal.ofReal (2 * sarg (pt (H F o (N74_1Area.pz (-1) r θ₂)))
          (pt (H F o (N74_1Area.pz (-1) r θ₁)))) ≤ ENNReal.ofReal (8 * ε) := by
        refine h.trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hell 8
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
      have hH : ∀ t ∈ Ioo (-gam r) (gam r),
          H F o (N74_1Area.pz (-1) r t) = (value (F (pt (cc o r t))))⁻¹ := fun t _ => by
        rw [H, rot_pz, N74_1Ray.recip_apply]
      have hc0 := cc_ne_zero ho hr0.le hr1
      have hcD := fun t (ht : t ∈ Ioo (-gam r) (gam r)) => cc_mem_D hr0 hr1 ho ht
      rw [hH θ₂ h₂, hH θ₁ h₁, sarg_inv (hfacts (hcD θ₂ h₂) (hc0 θ₂)).1
        (hfacts (hcD θ₁ h₁) (hc0 θ₁)).1, (hfacts (hcD θ₂ h₂) (hc0 θ₂)).2,
        (hfacts (hcD θ₁ h₁) (hc0 θ₁)).2, ← norm_vec_sub] at h'
      exact h'
    intro θ hθ θ' hθ'
    rcases le_total θ θ' with h | h
    · rw [norm_sub_rev]; exact hmono θ hθ θ' hθ' h
    · exact hmono θ' hθ' θ hθ h
  -- continuity on the closed crosscut
  have hGc : ContinuousOn G (Icc (-gam r) (gam r)) := by
    have hcl : ∀ θ ∈ Icc (-gam r) (gam r), pt (cc o r θ) ∈ closure disc := fun θ hθ =>
      image_closure_subset_closure_image hpt ⟨cc o r θ, by
        show _ ∈ closure (ball (0 : ℂ) 1)
        rw [closure_ball _ one_ne_zero]
        exact mem_closedBall_zero_iff.2 (norm_cc_le hr0 hr1 ho hθ), rfl⟩
    exact vec_continuous.comp_continuousOn
      (hF.1.2.comp (hpt.comp (continuous_cc o r)).continuousOn hcl)
  have happrox : ∀ θ ∈ Icc (-gam r) (gam r), ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (-gam r) (gam r)) ∧
      Tendsto u atTop (𝓝 θ) := by
    intro θ hθ
    refine ⟨fun n => θ * (1 - 1 / ((n : ℝ) + 1)), fun n => ?_, ?_⟩
    · have hn : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hn1 : 1 - 1 / ((n : ℝ) + 1) < 1 := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have habs : |θ * (1 - 1 / ((n : ℝ) + 1))| < gam r := by
        rw [abs_mul, abs_of_nonneg hn]
        have hθa : |θ| ≤ gam r := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
        calc |θ| * (1 - 1 / ((n : ℝ) + 1)) ≤ gam r * (1 - 1 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hθa hn
          _ < gam r * 1 := mul_lt_mul_of_pos_left hn1 hγ0
          _ = gam r := mul_one _
      exact ⟨by linarith [neg_abs_le (θ * (1 - 1 / ((n : ℝ) + 1)))],
        lt_of_le_of_lt (le_abs_self _) habs⟩
    · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => θ * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (θ * (1 - 0))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul θ
      rwa [sub_zero, mul_one] at h2
  have hclosed : ∀ θ ∈ Icc (-gam r) (gam r), ∀ θ' ∈ Icc (-gam r) (gam r),
      ‖G θ - G θ'‖ ≤ 8 * ε := by
    intro θ hθ θ' hθ'
    obtain ⟨u, hu, hut⟩ := happrox θ hθ
    obtain ⟨u', hu', hut'⟩ := happrox θ' hθ'
    have hT : ∀ {θ₀ : ℝ} {u₀ : ℕ → ℝ}, θ₀ ∈ Icc (-gam r) (gam r) →
        (∀ n, u₀ n ∈ Ioo (-gam r) (gam r)) → Tendsto u₀ atTop (𝓝 θ₀) →
        Tendsto (fun n => G (u₀ n)) atTop (𝓝 (G θ₀)) := fun hθ₀ hu₀ hut₀ =>
      (hGc _ hθ₀).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hut₀, Eventually.of_forall fun n => Ioo_subset_Icc_self (hu₀ n)⟩)
    have hlim := ((hT hθ hu hut).sub (hT hθ' hu' hut')).norm
    exact le_of_tendsto' hlim fun n => hopen _ (hu n) _ (hu' n)
  intro θ hθ θ' hθ'
  calc sdist (F (pt (cc o r θ))) (F (pt (cc o r θ'))) ≤ π * sarg (F (pt (cc o r θ)))
        (F (pt (cc o r θ'))) := sdist_le_pi_mul _ _
    _ = π / 2 * ‖G θ - G θ'‖ := by rw [hG, norm_vec_sub]; ring
    _ ≤ π / 2 * (8 * ε) := mul_le_mul_of_nonneg_left (hclosed θ hθ θ' hθ') (by positivity)
    _ = 4 * π * ε := by ring

end Chord

/-! ### Subarcs -/

/-- **A subarc of a simple curve** between two points of a connected part `S` of its trace avoiding
the pole: an injective plane path inside `S`, through parameters between those of the ends. -/
theorem arc_in {A : Curve} (hA : A.Simple) {S : Set Sph} (hS : IsPreconnected S)
    (hSr : S ⊆ range A.rep) (hSp : pole ∉ S) {x y : ℂ} (hx : pt x ∈ S) (hy : pt y ∈ S)
    (hxy : x ≠ y) :
    ∃ σ₁ σ₂ : unitInterval, A.rep σ₁ = pt x ∧ A.rep σ₂ = pt y ∧ ∃ v : ℝ → ℂ,
      ContinuousOn v (Icc 0 1) ∧ InjOn v (Icc 0 1) ∧ v 0 = x ∧ v 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, pt (v t) ∈ S ∧ ∃ τ : unitInterval, τ ∈ Icc (min σ₁ σ₂) (max σ₁ σ₂) ∧
        pt (v t) = A.rep τ := by
  obtain ⟨σ₁, hσ₁⟩ := hSr hx
  obtain ⟨σ₂, hσ₂⟩ := hSr hy
  have hinj := N74_1Mod.injective_rep hA
  have hne : (σ₁ : ℝ) ≠ σ₂ := fun h => hxy (OnePoint.coe_injective (show pt x = pt y by
    rw [← hσ₁, ← hσ₂, Subtype.ext h]))
  set a : ℝ := (σ₁ : ℝ)
  set b : ℝ := (σ₂ : ℝ)
  set par : ℝ → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (a + t * (b - a)) with hpar
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ uIcc a b := by
    intro t ht
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · rw [uIcc_of_ge h]
      exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    uIcc_subset_Icc σ₁.2 σ₂.2 (hmem t ht)
  have hparv : ∀ t ∈ Icc (0 : ℝ) 1, ((par t : unitInterval) : ℝ) = a + t * (b - a) := fun t ht => by
    simp only [hpar]
    rw [Set.projIcc_of_mem _ (hI t ht)]
  -- the subarc lies in `S`
  have hemb : Topology.IsClosedEmbedding A.rep := A.rep.continuous.isClosedEmbedding hinj
  have hT : IsPreconnected (A.rep ⁻¹' S) :=
    (hemb.isInducing.isPreconnected_image).1 (by rwa [image_preimage_eq_of_subset hSr])
  have hT' : IsPreconnected (((↑) : unitInterval → ℝ) '' (A.rep ⁻¹' S)) :=
    hT.image _ continuous_subtype_val.continuousOn
  have ha : a ∈ ((↑) : unitInterval → ℝ) '' (A.rep ⁻¹' S) :=
    ⟨σ₁, show A.rep σ₁ ∈ S by rw [hσ₁]; exact hx, rfl⟩
  have hb : b ∈ ((↑) : unitInterval → ℝ) '' (A.rep ⁻¹' S) :=
    ⟨σ₂, show A.rep σ₂ ∈ S by rw [hσ₂]; exact hy, rfl⟩
  have huI : uIcc a b ⊆ ((↑) : unitInterval → ℝ) '' (A.rep ⁻¹' S) := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]; exact hT'.Icc_subset ha hb
    · rw [uIcc_of_ge h]; exact hT'.Icc_subset hb ha
  have hsubS : ∀ t ∈ Icc (0 : ℝ) 1, A.rep (par t) ∈ S := by
    intro t ht
    obtain ⟨τ, hτ, hτe⟩ := huI (hmem t ht)
    have : τ = par t := Subtype.ext (by rw [hτe, hparv t ht])
    rw [← this]
    exact hτ
  have hnp : ∀ t ∈ Icc (0 : ℝ) 1, A.rep (par t) ≠ pole := fun t ht h =>
    hSp (h ▸ hsubS t ht)
  have hpar0 : par 0 = σ₁ := Subtype.ext (by rw [hparv 0 ⟨le_rfl, zero_le_one⟩]; ring)
  have hpar1 : par 1 = σ₂ := Subtype.ext (by rw [hparv 1 ⟨zero_le_one, le_rfl⟩]; ring)
  refine ⟨σ₁, σ₂, hσ₁, hσ₂, fun t => value (A.rep (par t)), ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · intro t ht
    have hc : Continuous fun t => A.rep (par t) :=
      A.rep.continuous.comp (continuous_projIcc.comp (by fun_prop))
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun t => A.rep (par t))
      (N74_1Arc.continuousAt_value' (hnp t ht)) hc.continuousWithinAt
  · intro t₁ h₁ t₂ h₂ h
    have h' : A.rep (par t₁) = A.rep (par t₂) := by
      rw [← N17_2Chart.pt_value (hnp t₁ h₁), ← N17_2Chart.pt_value (hnp t₂ h₂)]
      exact congrArg pt h
    have h'' := congrArg Subtype.val (hinj h')
    rw [hparv t₁ h₁, hparv t₂ h₂] at h''
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have := mul_right_cancel₀ hba (by linarith : t₁ * (b - a) = t₂ * (b - a))
    exact this
  · show value (A.rep (par 0)) = x
    rw [hpar0, hσ₁]
    rfl
  · show value (A.rep (par 1)) = y
    rw [hpar1, hσ₂]
    rfl
  · have hv : pt (value (A.rep (par t))) = A.rep (par t) := N17_2Chart.pt_value (hnp t ht)
    refine ⟨hv ▸ hsubS t ht, par t, ?_, hv⟩
    have h1 := hmem t ht
    rw [← hparv t ht] at h1
    rcases le_total σ₁ σ₂ with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [uIcc_of_le (show a ≤ b from h)] at h1
      exact ⟨h1.1, h1.2⟩
    · rw [min_eq_right h, max_eq_left h]
      rw [uIcc_of_ge (show b ≤ a from h)] at h1
      exact ⟨h1.1, h1.2⟩

/-- The range of the defining path of a ray is the range of the representative of its curve. -/
theorem range_rawPath_subset {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) :
    range (N74_1Ray.rawPath hg ht) ⊆ range e.path.rep := by
  rintro _ ⟨u, rfl⟩
  have h0 : matchCost (N74_1Ray.rawPath hg ht) e.path.rep = 0 := by
    rw [N74_1Prefix.matchCost_path hg ht e.path, IGBlueprint.Lib.fd_self]
  obtain ⟨E, ε, hε, hE⟩ := N74_1Prefix.exists_matchings (p := fun _ => N74_1Ray.rawPath hg ht)
    (a := e.path.rep) (by simp only [h0]; exact tendsto_const_nhds)
  have hcl : IsClosed (range e.path.rep) := (isCompact_range e.path.rep.continuous).isClosed
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  obtain ⟨k, hk⟩ := (hε.eventually (gt_mem_nhds hδ)).exists
  refine ⟨e.path.rep (E k u), ⟨_, rfl⟩, ?_⟩
  exact lt_of_le_of_lt ((N74_1Prefix.dist_le_sdist' _ _).trans (hE k u)) hk

/-! ### A cap of the circle -/

theorem isPreconnected_cap {o : ℂ} (ho : ‖o‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsPreconnected (sphere (0 : ℂ) 1 ∩ {w | ‖w - o‖ < r}) := by
  have hsq : ∀ w : ℂ, ‖w‖ = 1 → ‖w - o‖ ^ 2 = 2 - 2 * (w * (starRingEnd ℂ) o).re := by
    intro w hw
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hw, ho]
    ring
  set c := 1 - r ^ 2 / 2 with hc
  have hc0 : 0 < c := by nlinarith
  set S' := closedBall (0 : ℂ) 1 ∩ {z | c < (z * (starRingEnd ℂ) o).re} with hS'
  have hlin : IsLinearMap ℝ fun z : ℂ => (z * (starRingEnd ℂ) o).re :=
    ⟨fun x y => by rw [add_mul, Complex.add_re], fun a x => by
      rw [Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, smul_eq_mul]⟩
  have hconv : Convex ℝ S' := (convex_closedBall _ _).inter (convex_halfSpace_gt hlin c)
  have hne : ∀ z ∈ S', z ≠ 0 := fun z hz h => by
    have := hz.2
    rw [Set.mem_ofPred_eq, h, zero_mul, Complex.zero_re] at this
    linarith
  have himg : sphere (0 : ℂ) 1 ∩ {w | ‖w - o‖ < r} = (fun z : ℂ => z / (‖z‖ : ℂ)) '' S' := by
    ext w
    constructor
    · rintro ⟨hw, hwo⟩
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      refine ⟨w, ⟨mem_closedBall_zero_iff.2 hw1.le, ?_⟩, show w / (‖w‖ : ℂ) = w by
        rw [hw1, Complex.ofReal_one, div_one]⟩
      have h1 := hsq w hw1
      have h2 : ‖w - o‖ ^ 2 < r ^ 2 := by
        have := norm_nonneg (w - o)
        have hwo' : ‖w - o‖ < r := hwo
        nlinarith
      show c < _
      rw [hc]
      linarith
    · rintro ⟨z, hz, rfl⟩
      have hz0 := hne z hz
      have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hnz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
      have hnorm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnz.le, div_self hnz.ne']
      refine ⟨mem_sphere_zero_iff_norm.2 hnorm, ?_⟩
      have hre : (z / (‖z‖ : ℂ) * (starRingEnd ℂ) o).re = (z * (starRingEnd ℂ) o).re / ‖z‖ := by
        rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
      have hzc : c < (z * (starRingEnd ℂ) o).re := hz.2
      have hge : (z * (starRingEnd ℂ) o).re ≤ (z * (starRingEnd ℂ) o).re / ‖z‖ := by
        rw [le_div_iff₀ hnz]
        nlinarith
      have h1 := hsq _ hnorm
      rw [hre] at h1
      have h2 : ‖z / (‖z‖ : ℂ) - o‖ ^ 2 < r ^ 2 := by rw [h1, hc] at *; linarith
      exact lt_of_pow_lt_pow_left₀ 2 hr0.le h2
  rw [himg]
  refine hconv.isPreconnected.image _ fun z hz => ?_
  exact (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simp only [Function.comp]; exact_mod_cast (norm_pos_iff.2 (hne z hz)).ne')).continuousWithinAt

/-! ### The uniform gap -/

/-- **(G0): the uniform gap at cut `0`.** -/
theorem gap_uniform_zero (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) :
    ∃ c > (0 : ℝ), ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) →
      e.path.Simple → e.path ∈ B → c ≤ ‖cis (e.w 0) - N74_1Ray.seed e 0‖ := by
  set c₀ := QuantumZipper.CA.Koebe.koebeCovConst
  have hc₀ : 0 < c₀ := QuantumZipper.CA.Koebe.koebeCovConst_pos
  set R₀ := Real.exp 0 / c₀ with hR₀def
  have hR₀ : 0 < R₀ := div_pos (Real.exp_pos 0) hc₀
  set δ := min (1 / (2 * (1 + R₀))) (1 / (8 * (1 + R₀) ^ 2)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ : (1 + R₀) * δ ≤ 1 / 2 := by
    have := min_le_left (1 / (2 * (1 + R₀))) (1 / (8 * (1 + R₀) ^ 2))
    rw [← hδdef] at this
    calc (1 + R₀) * δ ≤ (1 + R₀) * (1 / (2 * (1 + R₀))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / 2 := by field_simp
  have hδ' : 4 * (1 + R₀) ^ 2 * δ < 1 := by
    have := min_le_right (1 / (2 * (1 + R₀))) (1 / (8 * (1 + R₀) ^ 2))
    rw [← hδdef] at this
    calc 4 * (1 + R₀) ^ 2 * δ ≤ 4 * (1 + R₀) ^ 2 * (1 / (8 * (1 + R₀) ^ 2)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / 2 := by field_simp; ring
      _ < 1 := by norm_num
  obtain ⟨δa, hδa, hmod⟩ := N74_1Mod.arc_modulus' hB (fun A hA => (hs hA).2) (half_pos hδ0)
  set δc := min δ δa / 2 with hδcdef
  have hδc0 : 0 < δc := half_pos (lt_min hδ0 hδa)
  have hδcδ : δc ≤ δ := by
    have := min_le_left δ δa
    rw [hδcdef]
    linarith
  have hδca : δc < δa := by
    have := min_le_right δ δa
    rw [hδcdef]
    linarith
  set ε₂ := δc / (4 * π) with hε₂
  have hε₂0 : 0 < ε₂ := div_pos hδc0 (by positivity)
  have h4π : 4 * π * ε₂ = δc := by rw [hε₂]; field_simp
  obtain ⟨ρ₀, hρ₀, hρ₀1, hgood⟩ := N74_1Sph.exists_good_radius' hε₂0
  set ρ := min (ρ₀ / 2) (1 / 4) with hρdef
  have hρ0 : 0 < ρ := lt_min (half_pos hρ₀) (by norm_num)
  have hρρ₀ : ρ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  refine ⟨ρ ^ 2, by positivity, fun e hg ht hsimp heB => ?_⟩
  by_contra hlt
  push Not at hlt
  set F := e.inv 0 with hFdef
  set K := e.trace 0 with hKdef
  have hF : reciprocalDisk K 0 F := (N74_1Scale.inv_spec hg 0).1
  have hU := N74_1Kernel.unboundedComp_trace hg ht hsimp 0
  have hint := N74_1Kernel.interior_trace hg ht hsimp 0
  have hKR : K ⊆ closedBall 0 R₀ := N74_1Kernel.trace_subset hg ht hsimp 0
  have h0 : (0 : ℂ) ∈ K := N74_1Ray.zero_mem_trace e 0
  obtain ⟨hof, hseed⟩ := N74_1Ray.seed_spec hg ht hsimp 0
  set o := N74_1Ray.seed e 0 with hodef
  have ho : ‖o‖ = 1 := by
    have : o ∈ frontier (ball (0 : ℂ) 1) := hof
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at this
    exact this
  -- a good radius
  obtain ⟨r, hr, hell⟩ := hgood ρ hρ0 hρρ₀ (N74_1Sph.wt (H F o) D)
    (N74_1Sph.measurable_wt isOpen_ball (differentiableOn_H hF h0 ho))
    (N74_1Sph.lintegral_sq_le isOpen_ball (differentiableOn_H hF h0 ho) (injOn_H hF h0 ho)) (-1)
  have hr0 : 0 < r := lt_trans (by positivity) hr.1
  have hr2 : r < 1 / 2 := by linarith [hr.2]
  have hr1 : r < 1 := by linarith
  have hC := chord_crosscut hF h0 ho hr0 hr1 hε₂0.le hell
  rw [h4π] at hC
  -- short subarcs of the trace
  have hS : IsPreconnected (pt '' K) := by
    rw [hKdef, ← N74_1Ray.image_arcFun e 0]
    exact ((isPreconnected_Icc).image _ (N74_1Ray.continuousOn_arcFun hg 0)).image _
      OnePoint.continuous_coe.continuousOn
  have hSr : pt '' K ⊆ range e.path.rep := by
    rw [hKdef, ← N74_1Prefix.image_half hg ht]
    exact (image_subset_range _ _).trans (range_rawPath_subset hg ht)
  have hSp : pole ∉ pt '' K := fun ⟨q, _, hq⟩ => OnePoint.coe_ne_infty q hq
  have hArc : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → sdist (pt x) (pt y) ≤ δc → ∃ v : ℝ → ℂ,
      ContinuousOn v (Icc 0 1) ∧ InjOn v (Icc 0 1) ∧ v 0 = x ∧ v 1 = y ∧ v '' Icc 0 1 ⊆ K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, sdist (pt (v t)) (pt x) ≤ δ := by
    intro x hx y hy hxy hd
    obtain ⟨σ₁, σ₂, hσ₁, hσ₂, v, hvc, hvi, hv0, hv1, hv⟩ :=
      arc_in hsimp hS hSr hSp (mem_image_of_mem pt hx) (mem_image_of_mem pt hy) hxy
    have hdm : sdist (e.path.rep (min σ₁ σ₂)) (e.path.rep (max σ₁ σ₂)) < δa := by
      rcases le_total σ₁ σ₂ with h | h
      · rw [min_eq_left h, max_eq_right h, hσ₁, hσ₂]
        exact lt_of_le_of_lt hd hδca
      · rw [min_eq_right h, max_eq_left h, hσ₁, hσ₂, CurveBorel.sdist_comm]
        exact lt_of_le_of_lt hd hδca
    refine ⟨v, hvc, hvi, hv0, hv1, ?_, fun t ht => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨q, hq, hqe⟩ := (hv t ht).1
      rw [← OnePoint.coe_injective hqe]
      exact hq
    · obtain ⟨-, τ, hτ, hτe⟩ := hv t ht
      have hσ₁m : σ₁ ∈ Icc (min σ₁ σ₂) (max σ₁ σ₂) := ⟨min_le_left _ _, le_max_left _ _⟩
      have := hmod e.path heB (min σ₁ σ₂) (max σ₁ σ₂) min_le_max hdm τ σ₁ hτ hσ₁m
      rw [hτe, ← hσ₁]
      linarith
  -- a far point on the short side
  set I := sphere (0 : ℂ) 1 ∩ {w | ‖w - o‖ < r} with hIdef
  have hIc : IsPreconnected I := isPreconnected_cap ho hr0 hr1
  have hseedI : N74_1Ray.seed e 0 ∈ I :=
    ⟨mem_sphere_zero_iff_norm.2 ho, show ‖o - o‖ < r by rw [sub_self, norm_zero]; exact hr0⟩
  have htipI : cis (e.w 0) ∈ I := by
    refine ⟨mem_sphere_zero_iff_norm.2 (N74_1.norm_cis _), ?_⟩
    show ‖cis (e.w 0) - o‖ < r
    have : ρ ^ 2 < r := hr.1
    linarith
  obtain ⟨ζ, hζI, z, hζz, hzn⟩ :=
    N74_1Kernel.exists_far_side hg ht hsimp 0 inter_subset_left hIc hseedI htipI
  rw [Real.exp_zero] at hzn
  exact absurd hzn (not_le.2 (crosscut_contra hF h0 hU hint hR₀.le hKR ho hseed hr0 hr2
    (mem_sphere_zero_iff_norm.1 hζI.1).le hζI.2 hζz hδcδ le_rfl hδ hδ' hC hArc))

end IGBlueprint.Lib.N74_1Gap
