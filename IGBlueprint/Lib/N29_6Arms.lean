import IGBlueprint.Lib.N29_6Defs
import IGBlueprint.S23
import IGBlueprint.Lib.N20_0Driver
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.N23_1WholePlaneLift
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N24_3TraceKernelContinuity
import IGBlueprint.Lib.ArcNonconstancy

/-!
The two arms of node 29.6: from a rational cut whose past stays off the closure of the terminal
exterior, the two halves of the lifted terminal interval run along the lifted frontier and give the
two banks as terminal portions of the ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.Lib.N29_6
open N23_1 N22_1

/-- A boundary point of the unbounded exterior of a compact set lies on the set. -/
theorem frontier_unboundedComp_subset {K : Set ℂ} (hK : IsCompact K) :
    frontier (unboundedComp K) ⊆ pt '' K := by
  intro y hy
  by_contra hyK
  have hF : IsOpen (pt '' K)ᶜ := (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hC : IsOpen (unboundedComp K) := hF.connectedComponentIn
  obtain ⟨z, hzN, hzC⟩ := mem_closure_iff.1 hy.1 (connectedComponentIn (pt '' K)ᶜ y)
    hF.connectedComponentIn (mem_connectedComponentIn hyK)
  have h1 := connectedComponentIn_eq hzN
  have h2 := connectedComponentIn_eq hzC
  have hyC : y ∈ unboundedComp K := by
    unfold unboundedComp
    rw [h2, ← h1]
    exact mem_connectedComponentIn hyK
  exact hy.2 (by rwa [hC.interior_eq])

/-- A continuous injective function on an interval with values among the parameters of a compact
embedded strand, read through the strand parametrization. -/
theorem strand_reading {K F : ℝ → ℂ} {κ : ℝ≥0 → ℂ} {b : ℝ≥0} {x y : ℝ}
    (hκ : Continuous κ) (hinj : InjOn κ (Icc 0 b)) (hF : ContinuousOn F (Icc x y))
    (hFinj : InjOn F (Icc x y)) (hmem : ∀ z ∈ Icc x y, F z ∈ κ '' Icc 0 b) :
    ∃ τ : ℝ → ℝ≥0, ContinuousOn τ (Icc x y) ∧ InjOn τ (Icc x y) ∧
      (∀ z ∈ Icc x y, τ z ∈ Icc 0 b) ∧ ∀ z ∈ Icc x y, κ (τ z) = F z := by
  let τ : ℝ → ℝ≥0 := fun z => invFunOn κ (Icc 0 b) (F z)
  have hτ : ∀ z ∈ Icc x y, τ z ∈ Icc 0 b := fun z hz => invFunOn_mem (hmem z hz)
  have heq : ∀ z ∈ Icc x y, κ (τ z) = F z := fun z hz => invFunOn_eq (hmem z hz)
  refine ⟨τ, ?_, ?_, hτ, heq⟩
  · have hc : CompactSpace (Icc (0 : ℝ≥0) b) := isCompact_iff_compactSpace.1 isCompact_Icc
    let e : Icc (0 : ℝ≥0) b → ℂ := fun r => κ r
    have he : IsClosedEmbedding e :=
      (hκ.comp continuous_subtype_val).isClosedEmbedding
        fun r s h => Subtype.ext (hinj r.2 s.2 h)
    rw [continuousOn_iff_continuous_restrict]
    let g : Icc x y → Icc (0 : ℝ≥0) b := fun z => ⟨τ z, hτ z z.2⟩
    have hg : Continuous g := by
      rw [he.isInducing.continuous_iff]
      have : e ∘ g = (Icc x y).restrict F := funext fun z => heq z z.2
      rw [this]
      exact continuousOn_iff_continuous_restrict.1 hF
    exact continuous_subtype_val.comp hg
  · intro z hz w hw h
    apply hFinj hz hw
    rw [← heq z hz, ← heq w hw, h]

theorem arms {e : PlaneRay} {t : ℝ} (hg : e.generated) (ho : e.ordinaryTo t)
    (hf : e.freshTip t) (hx : e.X t ∈ Ioo 0 fullTurn) (hm : Mesh e t)
    {a : ℚ} (ha : (a : ℝ) < t)
    (hsep : Disjoint (pt '' e.trace a) (closure (e.domain t))) :
    ∃ (u v : ℝ) (s : Side), u < v ∧ v < t ∧ e.η u = e.η v ∧
      InjOn e.η (Ioc u t) ∧ (∀ r, v < r → r < t → e.freshTip r) ∧
      e.inv t (cpt (e.v t)) = pt (e.η u) ∧
      e.outerArc t s = e.portion u t ∧ e.outerArc t s.opp = e.portion v t := by
  set b : ℝ≥0 := (t - (a : ℝ)).toNNReal with hb
  have hbv : (b : ℝ) = t - a := Real.coe_toNNReal _ (by linarith)
  have hab : (a : ℝ) + b = t := by rw [hbv]; ring
  set W : Angle := (e.inward a).W with hWdef
  set g : Angle := fun r => 2 * π - e.X ((a : ℝ) + r) with hgdef
  have hmesh : PeriodicFrontier W g b := hm a ha
  have Gt := hg t
  have hA := Gt.2.2.2 (a : ℝ) ha.le
  have hAt := Gt.2.2.2 t le_rfl
  have hstep : ∀ τ : ℝ≥0, τ ≤ b → e.step a τ := fun τ hτ =>
    hA.2.2.2 τ (by
      have : (τ : ℝ) ≤ b := NNReal.coe_le_coe.2 hτ
      linarith)
  have hgen : ∀ τ : ℝ≥0, τ ≤ b → diskGenerated W τ := fun τ hτ => (hstep τ hτ).1
  have hW : Continuous W := continuous_const.sub
    (((N24_5.continuous_U_of_generated hg).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hκ : Continuous (radialCoverTip W) := continuous_inward_coverTip hg a
  have hinjκ : InjOn (radialCoverTip W) (Icc 0 b) := hmesh.lift_inj
  obtain ⟨hFc, -, hFim, -, -, hFexp, hFdeck⟩ := radialCoverInv_spec hW (hgen b le_rfl)
  set F : ℝ → ℂ := fun x => radialCoverInv W b x with hFdef
  have hFcont : Continuous F := by
    exact hFc.comp_continuous Complex.continuous_ofReal fun x => by simp
  set d : ℝ := W b with hd
  set f : ℝ := d + g b with hf
  have hgb : g b = 2 * π - e.X t := by simp only [hgdef, hab]
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hXt : 0 < e.X t ∧ e.X t < 2 * π := by
    have h := hx
    simp only [fullTurn, mem_Ioo] at h
    exact h
  have hdf : d < f := by rw [hf, hgb]; linarith [hXt.2]
  have hfd : f < d + 2 * π := by rw [hf, hgb]; linarith [hXt.1]
  have hd0 : liftedDriver W b 0 = d := by simp [liftedDriver, hd]
  have hd1 : liftedDriver W b (0 + 1) = d + 2 * π := by simp [liftedDriver, hd]
  have hf0 : liftedForce W g b 0 = f := by rw [liftedForce, hd0]
  have hFd : F d = radialCoverTip W b := rfl
  have hFd1 : F (d + 2 * π) = radialCoverTip W b + 2 * π := by
    have h := hFdeck (d : ℂ) 1
    simp only [Int.cast_one, mul_one] at h
    change radialCoverInv W b ((d + 2 * π : ℝ) : ℂ) = _
    push_cast
    exact h
  have hFinj : ∀ x ∈ Icc d (d + 2 * π), ∀ y ∈ Icc d (d + 2 * π), F x = F y → x = y := by
    intro x hx' y hy' h
    have := hmesh.interval_inj 0
    rw [hd0, hd1] at this
    exact this hx' hy' h
  -- The terminal and the cut inverses
  have hKa : IsCompact (e.trace a) :=
    N24_3.compact_trace_of_continuous_prefix Gt.1 Gt.2.2.1 ha.le
  have hExt : Extended (e.inv a) disc (e.domain a) := hA.2.1.1.1
  have hExtT : Extended (e.inv t) disc (e.domain t) := hAt.2.1.1.1
  have hfront : ∀ w ∈ circle, e.inv a (pt w) ∈ pt '' e.trace a := fun w hw =>
    frontier_unboundedComp_subset hKa (ArcNonconstancy.mapsTo_frontier hExt ⟨w, hw, rfl⟩)
  have hsew : ∀ z ∈ closure D, e.inv t (pt z) = e.inv a (pt (radialInv W b z)) := by
    intro z hz
    have h := (hstep b le_rfl).2.2 z hz
    rwa [hab] at h
  have hcis : ∀ z : ℂ, 0 ≤ z.im → Complex.exp (Complex.I * z) ∈ closure D := by
    intro z hz
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Complex.norm_exp]
    simpa using hz
  have hcisD : ∀ z : ℂ, 0 < z.im → Complex.exp (Complex.I * z) ∈ D := by
    intro z hz
    rw [D, mem_ball_zero_iff, Complex.norm_exp]
    simpa using hz
  have hcisreal : ∀ x : ℝ, cis x = Complex.exp (Complex.I * x) := fun x => by
    unfold cis
    rw [mul_comm]
  have hterm : ∀ x : ℝ, e.inv t (pt (cis x)) = e.inv a (pt (Complex.exp (Complex.I * F x))) := by
    intro x
    rw [hcisreal, hsew _ (hcis _ (by simp)), ← hFexp (x : ℂ) (by simp)]
  have hFpos : ∀ x : ℝ, 0 < (F x).im := by
    intro x
    have h0 : 0 ≤ (F x).im := hFim (show (x : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)
    refine h0.lt_of_ne fun h => ?_
    have hc : Complex.exp (Complex.I * F x) ∈ circle := by
      rw [circle, mem_sphere_zero_iff_norm, Complex.norm_exp]
      simp [← h]
    have h1 : e.inv t (pt (cis x)) ∈ pt '' e.trace a := by
      rw [hterm]
      exact hfront _ hc
    have h2 : e.inv t (pt (cis x)) ∈ closure (e.domain t) := by
      refine ArcNonconstancy.mapsTo_closure hExtT (ArcNonconstancy.unitCircle_subset ?_)
      refine ⟨cis x, ?_, rfl⟩
      rw [circle, mem_sphere_zero_iff_norm]
      exact N74_1Full.norm_cis' _
    exact disjoint_left.1 hsep h1 h2
  -- The strands
  have hstrand : ∀ x ∈ Icc d (d + 2 * π), F x ∈ liftedStrand W b 0 ∨ F x ∈ liftedStrand W b 1 := by
    intro x hx'
    have h := hmesh.interval_image 0
    rw [hd0, hd1] at h
    rcases h hx' with (h0 | ⟨y, -, hy⟩) | h1
    · exact Or.inl h0
    · have hp := hFpos x
      rw [show F x = (y : ℂ) from hy.symm] at hp
      simp at hp
    · exact Or.inr h1
  have hsub1 : liftedStrand W b 1 ⊆ liftedRight W b (0 + 1) :=
    liftedStrand_subset_right (by omega)
  have hsub0 : liftedStrand W b 0 ⊆ liftedLeft W b 0 := liftedStrand_subset_left le_rfl
  have hbefore : ∀ x ∈ Ico d f, F x ∈ liftedStrand W b 0 := by
    intro x hx'
    refine (hstrand x ⟨hx'.1, (hx'.2.trans hfd).le⟩).resolve_right fun h => ?_
    exact hmesh.before_force 0 x (by rw [hd0, hf0]; exact hx') (hsub1 h)
  have hafter : ∀ x ∈ Ioc f (d + 2 * π), F x ∈ liftedStrand W b 1 := by
    intro x hx'
    refine (hstrand x ⟨(hdf.trans hx'.1).le, hx'.2⟩).resolve_left fun h => ?_
    exact hmesh.after_force 0 x (by rw [hf0, hd1]; exact hx') (hsub0 h)
  have hclosed : ∀ j : ℤ, IsClosed (liftedStrand W b j) := fun j =>
    (isCompact_Icc.image (hκ.add continuous_const)).isClosed
  have hbefore' : ∀ x ∈ Icc d f, F x ∈ liftedStrand W b 0 := by
    have h : closure (Ico d f) ⊆ F ⁻¹' liftedStrand W b 0 :=
      closure_minimal hbefore ((hclosed 0).preimage hFcont)
    rwa [closure_Ico hdf.ne] at h
  have hafter' : ∀ x ∈ Icc f (d + 2 * π), F x ∈ liftedStrand W b 1 := by
    have h : closure (Ioc f (d + 2 * π)) ⊆ F ⁻¹' liftedStrand W b 1 :=
      closure_minimal hafter ((hclosed 1).preimage hFcont)
    rwa [closure_Ioc hfd.ne] at h
  -- The two parametrizations
  have hmem0 : ∀ x ∈ Icc d f, F x ∈ radialCoverTip W '' Icc 0 b := by
    intro x hx'
    obtain ⟨r, hr, h⟩ := hbefore' x hx'
    refine ⟨r, hr, ?_⟩
    simpa using h
  have hmem1 : ∀ x ∈ Icc f (d + 2 * π), F x - 2 * π ∈ radialCoverTip W '' Icc 0 b := by
    intro x hx'
    obtain ⟨r, hr, h⟩ := hafter' x hx'
    refine ⟨r, hr, ?_⟩
    rw [← h]
    push_cast
    ring
  have hIf0 : Icc d f ⊆ Icc d (d + 2 * π) := Icc_subset_Icc le_rfl hfd.le
  have hIf1 : Icc f (d + 2 * π) ⊆ Icc d (d + 2 * π) := Icc_subset_Icc hdf.le le_rfl
  obtain ⟨τ₀, hτ₀c, hτ₀i, hτ₀m, hτ₀e⟩ := strand_reading (K := F) (F := F) (κ := radialCoverTip W)
    (b := b) (x := d) (y := f) hκ hinjκ hFcont.continuousOn
    (fun x hx' y hy' h => hFinj x (hIf0 hx') y (hIf0 hy') h) hmem0
  obtain ⟨τ₁, hτ₁c, hτ₁i, hτ₁m, hτ₁e⟩ := strand_reading (K := F) (F := fun x => F x - 2 * π)
    (κ := radialCoverTip W) (b := b) (x := f) (y := d + 2 * π) hκ hinjκ
    (hFcont.sub continuous_const).continuousOn
    (fun x hx' y hy' h => hFinj x (hIf1 hx') y (hIf1 hy') (sub_left_inj.1 h)) hmem1
  have hτ₀d : τ₀ d = b := by
    have hdm : d ∈ Icc d f := left_mem_Icc.2 hdf.le
    exact hinjκ (hτ₀m d hdm) (right_mem_Icc.2 zero_le) (by rw [hτ₀e d hdm, hFd])
  have hτ₁d : τ₁ (d + 2 * π) = b := by
    have hdm : d + 2 * π ∈ Icc f (d + 2 * π) := right_mem_Icc.2 hfd.le
    refine hinjκ (hτ₁m _ hdm) (right_mem_Icc.2 zero_le) ?_
    rw [hτ₁e _ hdm, hFd1]
    ring
  have hanti : StrictAntiOn τ₀ (Icc d f) := by
    refine hτ₀c.strictAntiOn_of_injOn_Icc hdf.le ?_ hτ₀i
    rw [hτ₀d]
    exact (hτ₀m f (right_mem_Icc.2 hdf.le)).2
  have hmono : StrictMonoOn τ₁ (Icc f (d + 2 * π)) := by
    refine hτ₁c.strictMonoOn_of_injOn_Icc hfd.le ?_ hτ₁i
    rw [hτ₁d]
    exact (hτ₁m f (left_mem_Icc.2 hfd.le)).2
  set A : ℝ≥0 := τ₀ f with hAdef
  set B : ℝ≥0 := τ₁ f with hBdef
  have hff0 : f ∈ Icc d f := right_mem_Icc.2 hdf.le
  have hff1 : f ∈ Icc f (d + 2 * π) := left_mem_Icc.2 hfd.le
  have hKA : radialCoverTip W A = F f := hτ₀e f hff0
  have hKB : radialCoverTip W B = F f - 2 * π := hτ₁e f hff1
  have hAb : A < b := by
    have h := hanti (left_mem_Icc.2 hdf.le) hff0 hdf
    rwa [hτ₀d] at h
  have hBb : B < b := by
    have h := hmono hff1 (right_mem_Icc.2 hfd.le) hfd
    rwa [hτ₁d] at h
  have hAB : A ≠ B := by
    intro h
    rw [h, hKB] at hKA
    have h0 : (2 * π : ℂ) = 0 := by linear_combination -hKA
    exact Complex.ofReal_ne_zero.2 h2π.ne' (by push_cast; exact h0)
  have hsurj0 : ∀ ρ ∈ Icc A b, ∃ x ∈ Icc d f, τ₀ x = ρ ∧ (ρ ≠ A → x < f) := by
    intro ρ hρ
    have h := intermediate_value_Icc' hdf.le hτ₀c
    rw [hτ₀d] at h
    obtain ⟨x, hx', hxρ⟩ := h hρ
    refine ⟨x, hx', hxρ, fun hne => hx'.2.lt_of_ne fun hxf => hne ?_⟩
    rw [← hxρ, hxf]
  have hsurj1 : ∀ ρ ∈ Icc B b, ∃ x ∈ Icc f (d + 2 * π), τ₁ x = ρ ∧ (ρ ≠ B → f < x) := by
    intro ρ hρ
    have h := intermediate_value_Icc hfd.le hτ₁c
    rw [hτ₁d] at h
    obtain ⟨x, hx', hxρ⟩ := h hρ
    refine ⟨x, hx', hxρ, fun hne => hx'.1.lt_of_ne fun hxf => hne ?_⟩
    rw [← hxρ, ← hxf]
  have hup : ∀ ρ, ρ ∈ Icc A b ∨ ρ ∈ Icc B b → 0 < (radialCoverTip W ρ).im := by
    rintro ρ (hρ | hρ)
    · obtain ⟨x, hx', hxρ, -⟩ := hsurj0 ρ hρ
      rw [← hxρ, hτ₀e x hx']
      exact hFpos x
    · obtain ⟨x, hx', hxρ, -⟩ := hsurj1 ρ hρ
      rw [← hxρ, hτ₁e x hx']
      simpa using hFpos x
  have hex0 : ∀ ρ, A < ρ → ρ ≤ b → ∀ n : ℤ, 1 ≤ n → ∀ r ∈ Icc 0 b,
      radialCoverTip W ρ ≠ radialCoverTip W r + 2 * π * (n : ℂ) := by
    intro ρ hρA hρb n hn r hr h
    obtain ⟨x, hx', hxρ, hlt⟩ := hsurj0 ρ ⟨hρA.le, hρb⟩
    have hFx : F x = radialCoverTip W r + 2 * π * (n : ℂ) := by
      rw [← h, ← hxρ]
      exact (hτ₀e x hx').symm
    refine hmesh.before_force 0 x (by rw [hd0, hf0]; exact ⟨hx'.1, hlt hρA.ne'⟩) ?_
    refine Or.inr (mem_iUnion.2 ⟨⟨n, by omega⟩, r, hr, ?_⟩)
    change _ = F x
    rw [hFx]
    push_cast
    ring
  have hex1 : ∀ ρ, B < ρ → ρ ≤ b → ∀ n : ℤ, n ≤ -1 → ∀ r ∈ Icc 0 b,
      radialCoverTip W ρ ≠ radialCoverTip W r + 2 * π * (n : ℂ) := by
    intro ρ hρB hρb n hn r hr h
    obtain ⟨x, hx', hxρ, hlt⟩ := hsurj1 ρ ⟨hρB.le, hρb⟩
    have hFx : F x = radialCoverTip W r + 2 * π * (n : ℂ) + 2 * π := by
      have h1 := hτ₁e x hx'
      rw [hxρ, h] at h1
      linear_combination -h1
    refine hmesh.after_force 0 x (by rw [hf0, hd1]; exact ⟨hlt hρB.ne', hx'.2⟩) ?_
    refine Or.inr (mem_iUnion.2 ⟨⟨n + 1, by omega⟩, r, hr, ?_⟩)
    change _ = F x
    rw [hFx]
    push_cast
    ring
  -- Reading the ray through the cut chart
  have htip : ∀ ρ : ℝ≥0, ρ ≤ b →
      e.inv a (pt (Complex.exp (Complex.I * radialCoverTip W ρ))) = pt (e.η (a + ρ)) := by
    intro ρ hρ
    rw [radialCoverTip_exp hW (hgen ρ hρ)]
    exact (hstep ρ hρ).2.1
  have hsame : ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      e.inv a (pt (Complex.exp (Complex.I * z))) = e.inv a (pt (Complex.exp (Complex.I * w))) →
      ∃ n : ℤ, z = w + 2 * π * (n : ℂ) := by
    intro z w hz hw h
    have h1 := hExt.1.2.2.1.injOn (mem_image_of_mem pt (hcisD z hz))
      (mem_image_of_mem pt (hcisD w hw)) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
    refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    rw [hn]
    ring
  -- The banks
  have hwcis : cis d = cis (e.w t) := by
    rw [hd, hWdef, N20_0.inward_cis_exteriorDriver]
    show cis (-e.U ((a : ℝ) + b)) = cis (-fracTurn (e.U t))
    rw [hab]
    have he : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by simp [cis, Complex.exp_neg]
    have hfr : ∀ x : ℝ, cis (fracTurn x) = cis x := fun x => by
      have h := Complex.norm_mul_exp_arg_mul_I (cis x)
      rw [N74_1Full.norm_cis', Complex.ofReal_one, one_mul] at h
      exact h
    rw [he, he, hfr]
  have hper : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => by
    simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hcisv : ∀ y : ℝ, cis (e.v t + y) = cis (f + (y + 0)) := by
    intro y
    have h1 : e.v t + y + (d - e.w t) + 2 * π = f + (y + 0) := by
      unfold PlaneRay.v
      rw [hf, hgb]
      ring
    have h2 : cis (d - e.w t) = 1 := by
      have h3 : cis (d - e.w t) * cis (e.w t) = cis d := by
        rw [← hper]
        ring_nf
      have h4 : cis (e.w t) ≠ 0 := by
        unfold cis
        exact Complex.exp_ne_zero _
      rw [hwcis] at h3
      exact mul_right_cancel₀ h4 (by rw [h3, one_mul])
    have h5 : cis (2 * π) = 1 := by
      unfold cis
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [← h1, hper _ (2 * π), hper (e.v t + y), h2, h5, mul_one, mul_one]
  have hηc : ContinuousOn e.η (Iic t) := Gt.2.2.1
  have hport : ∀ c : ℝ, c < t →
      ContinuousOn (fun u : ℝ => pt (e.η (c + (t - c) * u))) I := by
    intro c hc
    refine OnePoint.continuous_coe.comp_continuousOn (hηc.comp (by fun_prop) ?_)
    intro u hu
    show c + (t - c) * u ≤ t
    nlinarith [hu.2]
  have harc : ∀ (s : Side) (ρ₀ : ℝ≥0) (x : ℝ → ℝ) (τ : ℝ → ℝ≥0) (J : Set ℝ),
      ρ₀ < b → ContinuousOn τ J → ContinuousOn x I → MapsTo x I J →
      (∀ u ∈ I, τ (x u) ∈ Icc ρ₀ b) → MonotoneOn (fun u => τ (x u)) I →
      τ (x 0) = ρ₀ → τ (x 1) = b →
      (∀ u ∈ I, e.inv t (cpt (e.v t + u * (e.X t - s.select 0 fullTurn))) =
        pt (e.η (a + τ (x u)))) →
      e.outerArc t s = e.portion (a + ρ₀) t := by
    intro s ρ₀ x τ J hρ₀ hτc hxc hxJ hrange hmon h0 h1 hval
    have hρ₀' : (ρ₀ : ℝ) < b := NNReal.coe_lt_coe.2 hρ₀
    set c : ℝ := a + ρ₀ with hc
    have hct : c < t := by rw [hc, ← hab]; linarith
    have htc : (0 : ℝ) < t - c := by linarith
    have hbc : (b : ℝ) - ρ₀ = t - c := by rw [hc, ← hab]; ring
    set φ : ℝ → ℝ := fun u => ((τ (x u) : ℝ) - ρ₀) / (t - c) with hφ
    have hφm : ∀ u ∈ I, φ u ∈ I := by
      intro u hu
      have h := hrange u hu
      have h2 : (ρ₀ : ℝ) ≤ τ (x u) := NNReal.coe_le_coe.2 h.1
      have h3 : (τ (x u) : ℝ) ≤ b := NNReal.coe_le_coe.2 h.2
      refine ⟨div_nonneg (by linarith) htc.le, (div_le_one htc).2 (by linarith)⟩
    have hφc : ContinuousOn φ I :=
      ((NNReal.continuous_coe.comp_continuousOn (hτc.comp hxc hxJ)).sub
        continuousOn_const).div_const _
    have hφmono : MonotoneOn φ I := by
      intro u hu w hw huw
      have h : (τ (x u) : ℝ) ≤ τ (x w) := NNReal.coe_le_coe.2 (hmon hu hw huw)
      exact div_le_div_of_nonneg_right (by linarith) htc.le
    have hφ0 : φ 0 = 0 := by simp [hφ, h0]
    have hφ1 : φ 1 = 1 := by
      simp only [hφ, h1, hbc]
      exact div_self htc.ne'
    unfold PlaneRay.outerArc PlaneRay.portion
    rw [← StrongMarkov.ofFun_comp' (hport c hct) hφm hφc hφmono hφ0 hφ1]
    refine N1_2.ofFun_congr fun u hu => ?_
    have h : c + (t - c) * φ u = a + τ (x u) := by
      simp only [hφ]
      rw [mul_div_cancel₀ _ htc.ne', hc]
      ring
    change _ = pt (e.η (c + (t - c) * φ u))
    rw [h]
    exact hval u hu
  -- the arm along the first driver copy
  set x₀ : ℝ → ℝ := fun u => f + u * (e.X t - 2 * π) with hx₀
  set x₁ : ℝ → ℝ := fun u => f + u * e.X t with hx₁
  have hx₀J : MapsTo x₀ I (Icc d f) := by
    intro u hu
    have h1 : d = f + (e.X t - 2 * π) := by rw [hf, hgb]; ring
    have h2 : e.X t - 2 * π ≤ 0 := by linarith [hXt.2]
    exact ⟨by simp only [hx₀]; nlinarith [hu.2], by simp only [hx₀]; nlinarith [hu.1]⟩
  have hx₁J : MapsTo x₁ I (Icc f (d + 2 * π)) := by
    intro u hu
    have h1 : d + 2 * π = f + e.X t := by rw [hf, hgb]; ring
    exact ⟨by simp only [hx₁]; nlinarith [hu.1, hXt.1], by simp only [hx₁]; nlinarith [hu.2, hXt.1]⟩
  have hx₀0 : x₀ 0 = f := by simp [hx₀]
  have hx₁0 : x₁ 0 = f := by simp [hx₁]
  have hx₀1 : x₀ 1 = d := by simp only [hx₀]; rw [hf, hgb]; ring
  have hx₁1 : x₁ 1 = d + 2 * π := by simp only [hx₁]; rw [hf, hgb]; ring
  have hval0 : ∀ u ∈ I, e.inv t (cpt (e.v t + u * (e.X t - Side.right.select 0 fullTurn))) =
      pt (e.η (a + τ₀ (x₀ u))) := by
    intro u hu
    have hsel : Side.right.select (0 : ℝ) fullTurn = 2 * π := by simp [Side.select, fullTurn]
    have hm := hx₀J hu
    rw [hsel, cpt, hcisv, add_zero, show f + u * (e.X t - 2 * π) = x₀ u from rfl, hterm,
      ← hτ₀e _ hm]
    exact htip _ (hτ₀m _ hm).2
  have hval1 : ∀ u ∈ I, e.inv t (cpt (e.v t + u * (e.X t - Side.left.select 0 fullTurn))) =
      pt (e.η (a + τ₁ (x₁ u))) := by
    intro u hu
    have hsel : Side.left.select (0 : ℝ) fullTurn = 0 := by simp [Side.select]
    have hm := hx₁J hu
    have hF : F (x₁ u) = radialCoverTip W (τ₁ (x₁ u)) + 2 * π * ((1 : ℤ) : ℂ) := by
      rw [hτ₁e _ hm]
      push_cast
      ring
    have hexp : Complex.exp (Complex.I * F (x₁ u)) =
        Complex.exp (Complex.I * radialCoverTip W (τ₁ (x₁ u))) := by
      rw [hF]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
      push_cast
      ring
    rw [hsel, sub_zero, cpt, hcisv, add_zero, show f + u * e.X t = x₁ u from rfl, hterm, hexp]
    exact htip _ (hτ₁m _ hm).2
  have harc0 : e.outerArc t Side.right = e.portion (a + A) t := by
    refine harc Side.right A x₀ τ₀ (Icc d f) hAb hτ₀c (by fun_prop) hx₀J (fun u hu => ?_) ?_
      (by rw [hx₀0]) (by rw [hx₀1, hτ₀d]) hval0
    · have hm := hx₀J hu
      exact ⟨hanti.antitoneOn hm hff0 hm.2, (hτ₀m _ hm).2⟩
    · intro u hu w hw huw
      refine hanti.antitoneOn (hx₀J hw) (hx₀J hu) ?_
      simp only [hx₀]
      nlinarith [hXt.2]
  have harc1 : e.outerArc t Side.left = e.portion (a + B) t := by
    refine harc Side.left B x₁ τ₁ (Icc f (d + 2 * π)) hBb hτ₁c (by fun_prop) hx₁J
      (fun u hu => ?_) ?_ (by rw [hx₁0]) (by rw [hx₁1, hτ₁d]) hval1
    · have hm := hx₁J hu
      exact ⟨hmono.monotoneOn hff1 hm hm.1, (hτ₁m _ hm).2⟩
    · intro u hu w hw huw
      refine hmono.monotoneOn (hx₁J hu) (hx₁J hw) ?_
      simp only [hx₁]
      nlinarith [hXt.1]
  have h0I : (0 : ℝ) ∈ I := unitInterval.zero_mem
  have hforce0 : e.inv t (cpt (e.v t)) = pt (e.η (a + A)) := by
    have h := hval0 0 h0I
    rwa [zero_mul, add_zero, hx₀0] at h
  have hforce1 : e.inv t (cpt (e.v t)) = pt (e.η (a + B)) := by
    have h := hval1 0 h0I
    rwa [zero_mul, add_zero, hx₁0] at h
  have hηAB : e.η (a + A) = e.η (a + B) :=
    OnePoint.coe_injective (hforce0.symm.trans hforce1)
  -- Injectivity and freshness
  have hρ : ∀ r : ℝ, (a : ℝ) < r → r ≤ t → ∃ ρ : ℝ≥0, r = a + ρ ∧ ρ ≤ b := by
    intro r har hrt
    refine ⟨(r - a).toNNReal, ?_, ?_⟩
    · rw [Real.coe_toNNReal _ (by linarith)]
      ring
    · exact Real.toNNReal_le_toNNReal (by linarith)
  have hinj : ∀ m : ℝ≥0, m = min A B → InjOn e.η (Ioc ((a : ℝ) + m) t) := by
    intro m hmm r₁ h₁ r₂ h₂ heq
    have ham : (a : ℝ) ≤ a + m := le_add_of_nonneg_right m.2
    obtain ⟨ρ₁, he₁, hb₁⟩ := hρ r₁ (ham.trans_lt h₁.1) h₁.2
    obtain ⟨ρ₂, he₂, hb₂⟩ := hρ r₂ (ham.trans_lt h₂.1) h₂.2
    have hm₁ : m < ρ₁ := by
      have h := h₁.1
      rw [he₁] at h
      exact NNReal.coe_lt_coe.1 (by linarith)
    have hm₂ : m < ρ₂ := by
      have h := h₂.1
      rw [he₂] at h
      exact NNReal.coe_lt_coe.1 (by linarith)
    have hmem : ∀ ρ : ℝ≥0, m < ρ → ρ ≤ b → ρ ∈ Icc A b ∨ ρ ∈ Icc B b := by
      intro ρ h h'
      rw [hmm] at h
      rcases min_lt_iff.1 h with h | h
      · exact Or.inl ⟨h.le, h'⟩
      · exact Or.inr ⟨h.le, h'⟩
    have hval : e.inv a (pt (Complex.exp (Complex.I * radialCoverTip W ρ₁))) =
        e.inv a (pt (Complex.exp (Complex.I * radialCoverTip W ρ₂))) := by
      rw [htip _ hb₁, htip _ hb₂, ← he₁, ← he₂, heq]
    obtain ⟨n, hn⟩ := hsame _ _ (hup ρ₁ (hmem ρ₁ hm₁ hb₁)) (hup ρ₂ (hmem ρ₂ hm₂ hb₂)) hval
    have hn' : radialCoverTip W ρ₂ = radialCoverTip W ρ₁ + 2 * π * ((-n : ℤ) : ℂ) := by
      push_cast
      linear_combination -hn
    rcases eq_or_ne n 0 with h0 | h0
    · rw [h0] at hn
      simp only [Int.cast_zero, mul_zero, add_zero] at hn
      rw [he₁, he₂, hinjκ ⟨zero_le, hb₁⟩ ⟨zero_le, hb₂⟩ hn]
    exfalso
    rcases lt_or_gt_of_ne hAB with hlt | hlt
    · have hmA : m = A := by rw [hmm, min_eq_left hlt.le]
      rcases lt_or_gt_of_ne h0 with h | h
      · exact hex0 ρ₂ (hmA ▸ hm₂) hb₂ (-n) (by omega) ρ₁ ⟨zero_le, hb₁⟩ hn'
      · exact hex0 ρ₁ (hmA ▸ hm₁) hb₁ n (by omega) ρ₂ ⟨zero_le, hb₂⟩ hn
    · have hmB : m = B := by rw [hmm, min_eq_right hlt.le]
      rcases lt_or_gt_of_ne h0 with h | h
      · exact hex1 ρ₁ (hmB ▸ hm₁) hb₁ n (by omega) ρ₂ ⟨zero_le, hb₂⟩ hn
      · exact hex1 ρ₂ (hmB ▸ hm₂) hb₂ (-n) (by omega) ρ₁ ⟨zero_le, hb₁⟩ hn'
  have hfresh : ∀ r, (a : ℝ) + max A B < r → r < t → e.freshTip r := by
    intro r hr hrt
    refine ⟨(ho.2.2 r hrt.le).1, ?_⟩
    rintro ⟨r₀, hr₀, heq⟩
    have ham : (a : ℝ) ≤ a + max A B := le_add_of_nonneg_right (max A B).2
    obtain ⟨ρ, he, hb'⟩ := hρ r (ham.trans_lt hr) hrt.le
    have hmax : max A B < ρ := by
      rw [he] at hr
      exact NNReal.coe_lt_coe.1 (by linarith)
    have hAρ : A < ρ := (le_max_left _ _).trans_lt hmax
    have hBρ : B < ρ := (le_max_right _ _).trans_lt hmax
    have hpos := hup ρ (Or.inl ⟨hAρ.le, hb'⟩)
    have hdom : pt (e.η r) ∈ e.domain a := by
      rw [he, ← htip ρ hb']
      exact hExt.1.2.2.1.mapsTo (mem_image_of_mem pt (hcisD _ hpos))
    rcases le_or_gt r₀ (a : ℝ) with h | h
    · have h1 : pt (e.η r₀) ∈ pt '' e.trace a :=
        mem_image_of_mem pt (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 h)))
      rw [heq] at h1
      exact connectedComponentIn_subset _ _ hdom h1
    obtain ⟨ρ₀, he₀, hb₀⟩ := hρ r₀ h ((le_of_lt hr₀).trans hrt.le)
    have hlt : ρ₀ < ρ := by
      have h1 : r₀ < r := hr₀
      rw [he, he₀] at h1
      exact NNReal.coe_lt_coe.1 (by linarith)
    have hval : e.inv a (pt (Complex.exp (Complex.I * radialCoverTip W ρ₀))) =
        e.inv a (pt (Complex.exp (Complex.I * radialCoverTip W ρ))) := by
      rw [htip _ hb₀, htip _ hb', ← he₀, ← he, heq]
    have him : 0 ≤ (radialCoverTip W ρ₀).im :=
      (radialCoverInv_spec hW (hgen ρ₀ hb₀)).2.2.1
        (show (W ρ₀ : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)
    have hpos₀ : 0 < (radialCoverTip W ρ₀).im := by
      refine him.lt_of_ne fun h0 => ?_
      have hc : Complex.exp (Complex.I * radialCoverTip W ρ₀) ∈ circle := by
        rw [circle, mem_sphere_zero_iff_norm, Complex.norm_exp]
        simp [← h0]
      have h1 := hfront _ hc
      rw [hval, htip ρ hb', ← he] at h1
      exact connectedComponentIn_subset _ _ hdom h1
    obtain ⟨n, hn⟩ := hsame _ _ hpos hpos₀ hval.symm
    rcases lt_trichotomy n 0 with h0 | h0 | h0
    · exact hex1 ρ hBρ hb' n (by omega) ρ₀ ⟨zero_le, hb₀⟩ hn
    · rw [h0] at hn
      simp only [Int.cast_zero, mul_zero, add_zero] at hn
      exact hlt.ne' (hinjκ ⟨zero_le, hb'⟩ ⟨zero_le, hb₀⟩ hn)
    · exact hex0 ρ hAρ hb' n (by omega) ρ₀ ⟨zero_le, hb₀⟩ hn
  have hvt : ∀ ρ : ℝ≥0, ρ < b → (a : ℝ) + ρ < t := by
    intro ρ h
    have : (ρ : ℝ) < b := NNReal.coe_lt_coe.2 h
    linarith
  rcases lt_or_gt_of_ne hAB with h | h
  · have h' : (A : ℝ) < B := NNReal.coe_lt_coe.2 h
    refine ⟨a + A, a + B, Side.right, by linarith, hvt B hBb, hηAB,
      hinj A (min_eq_left h.le).symm, ?_, hforce0, harc0, harc1⟩
    intro r hr
    exact hfresh r (by rwa [max_eq_right h.le])
  · have h' : (B : ℝ) < A := NNReal.coe_lt_coe.2 h
    refine ⟨a + B, a + A, Side.left, by linarith, hvt A hAb, hηAB.symm,
      hinj B (min_eq_right h.le).symm, ?_, hforce1, harc1, harc0⟩
    intro r hr
    exact hfresh r (by rwa [max_eq_left h.le])

end IGBlueprint.Lib.N29_6
