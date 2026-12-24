import IGBlueprint.Lib.N79_2EdgeArg

/-!
# Bank lemma, file 1: the canonical argument of the derivative of a map which commutes with one turn

`g` holomorphic and injective on a convex open `Ω`, `g (w + 2πi) = g w + 2πi`. The slope `(g w' - g w) / (w' - w)` has no zero on `Ω × Ω`, it is `g' w` on the diagonal
and it is exactly 1 at `w' = w + 2πi`. So it has ONE continuous logarithm on `Ω × Ω` which is 0 at `w' = w + 2πi` (`exists_branch`); on the diagonal this fixes the
argument of `g'` without any choice (no multiple of `2π` is left). `branch_small`: where `g'` has positive real part along one turn, it is the principal one.
`branch_comp`: it is additive under composition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N80_5FinBnk

open IGBlueprint.Lib.N79_2 (const_of_two_pi)

/-- One turn. -/
abbrev tau : ℂ := ((2 * π : ℝ) : ℂ) * I

theorem tau_ne : tau ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.two_pi_pos.ne') I_ne_zero

/-- A map which commutes with one turn. -/
structure TurnMap (Ω : Set ℂ) (g : ℂ → ℂ) : Prop where
  op : IsOpen Ω
  cx : Convex ℝ Ω
  ne : Ω.Nonempty
  up : ∀ w ∈ Ω, w + tau ∈ Ω
  dn : ∀ w ∈ Ω, w - tau ∈ Ω
  dg : DifferentiableOn ℂ g Ω
  inj : InjOn g Ω
  eq : ∀ w ∈ Ω, g (w + tau) = g w + tau

/-- The logarithm of the slope, 0 at a distance of one turn. -/
structure Branch (Ω : Set ℂ) (g : ℂ → ℂ) (Λ : ℂ × ℂ → ℂ) : Prop where
  cont : ContinuousOn Λ (Ω ×ˢ Ω)
  slope : ∀ w ∈ Ω, ∀ w' ∈ Ω, exp (Λ (w, w')) * (w' - w) = g w' - g w
  diag : ∀ w ∈ Ω, exp (Λ (w, w)) = deriv g w
  up : ∀ w ∈ Ω, Λ (w, w + tau) = 0
  dn : ∀ w ∈ Ω, Λ (w, w - tau) = 0

/-- `N79_2.const_of_two_pi` on any space. -/
theorem const_of_two_pi' {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {h : X → ℝ} (hc : ContinuousOn h S)
    (hv : ∀ w ∈ S, ∃ k : ℤ, h w = k * (2 * π)) : ∀ w ∈ S, ∀ w' ∈ S, h w = h w' := by
  have h1 : ∀ x ∈ h '' S, ∀ y ∈ h '' S, x = y := by
    have hS' : IsPreconnected ((fun x : ℝ => (x : ℂ)) '' (h '' S)) := (hS.image h hc).image _ continuous_ofReal.continuousOn
    intro x hx y hy
    have := const_of_two_pi hS' (h := Complex.re) continuous_re.continuousOn (by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hv w hw) x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩
    simpa using this
  exact fun w hw w' hw' => h1 _ (mem_image_of_mem h hw) _ (mem_image_of_mem h hw')

/-- The mean value form of the slope. -/
def meanSlope (g : ℂ → ℂ) (x : ℂ × ℂ) : ℂ := ∫ s in (0 : ℝ)..1, deriv g (x.1 + s * (x.2 - x.1))

variable {Ω : Set ℂ} {g : ℂ → ℂ}

theorem seg_mem (hc : Convex ℝ Ω) {x : ℂ × ℂ} (hx : x ∈ Ω ×ˢ Ω) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : x.1 + s * (x.2 - x.1) ∈ Ω := by
  have := hc hx.1 hx.2 (sub_nonneg.2 hs.2) hs.1 (by ring)
  have e : x.1 + s * (x.2 - x.1) = (1 - s) • x.1 + s • x.2 := by simp only [real_smul]; push_cast; ring
  rw [e]; exact this

theorem meanSlope_cont (hg : TurnMap Ω g) : ContinuousOn (meanSlope g) (Ω ×ˢ Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let c : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hc : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have h1 : Continuous fun y : (Ω ×ˢ Ω : Set (ℂ × ℂ)) × ℝ => deriv g (y.1.1.1 + (c y.2 : ℝ) * (y.1.1.2 - y.1.1.1)) := by
    refine (hg.dg.deriv hg.op).continuousOn.comp_continuous ?_ fun y => seg_mem hg.cx y.1.2 (hc y.2)
    have a := continuous_fst.comp (continuous_subtype_val.comp (continuous_fst (X := (Ω ×ˢ Ω : Set (ℂ × ℂ))) (Y := ℝ)))
    have b := continuous_snd.comp (continuous_subtype_val.comp (continuous_fst (X := (Ω ×ˢ Ω : Set (ℂ × ℂ))) (Y := ℝ)))
    exact a.add ((continuous_ofReal.comp (hcc.comp continuous_snd)).mul (b.sub a))
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (x : (Ω ×ˢ Ω : Set (ℂ × ℂ))) (s : ℝ) => deriv g (x.1.1 + (c s : ℝ) * (x.1.2 - x.1.1))) h1 0 1
  refine h2.congr fun x => intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have : c s = s := by simp only [c]; rw [min_eq_right hs.2, max_eq_right hs.1]
  simp only [this]

theorem meanSlope_mul (hg : TurnMap Ω g) {w w' : ℂ} (hw : w ∈ Ω) (hw' : w' ∈ Ω) : meanSlope g (w, w') * (w' - w) = g w' - g w := by
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => g (w + s * (w' - w))) (deriv g (w + s * (w' - w)) * (w' - w)) s := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    have h2 := (hg.dg.differentiableAt (hg.op.mem_nhds (seg_mem hg.cx (x := (w, w')) ⟨hw, hw'⟩ hs))).hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * (w' - w)) (w' - w) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (w' - w)).const_add w
    exact h2.comp s h3
  have h4 : ContinuousOn (fun s : ℝ => deriv g (w + s * (w' - w)) * (w' - w)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul ?_ continuousOn_const
    exact (hg.dg.deriv hg.op).continuousOn.comp (by fun_prop) fun s hs => seg_mem hg.cx (x := (w, w')) ⟨hw, hw'⟩ hs
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h4.intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at h5
  simpa [meanSlope] using h5

theorem meanSlope_diag (w : ℂ) : meanSlope g (w, w) = deriv g w := by simp [meanSlope]

theorem meanSlope_ne (hg : TurnMap Ω g) {x : ℂ × ℂ} (hx : x ∈ Ω ×ˢ Ω) : meanSlope g x ≠ 0 := by
  obtain ⟨w, w'⟩ := x
  by_cases h : w = w'
  · subst h; rw [meanSlope_diag]; exact QuantumZipper.CA.deriv_ne_zero_of_injOn hg.op hg.dg hg.inj hx.1
  · intro e
    have := meanSlope_mul hg hx.1 hx.2
    rw [e, zero_mul] at this
    exact h (hg.inj hx.1 hx.2 (sub_eq_zero.1 this.symm).symm)

/-- **The canonical branch.** -/
theorem exists_branch (hg : TurnMap Ω g) : ∃ Λ, Branch Ω g Λ := by
  classical
  have hcx : Convex ℝ (Ω ×ˢ Ω) := hg.cx.prod hg.cx
  have hop : IsOpen (Ω ×ˢ Ω) := hg.op.prod hg.op
  have : ContractibleSpace (Ω ×ˢ Ω : Set (ℂ × ℂ)) := hcx.contractibleSpace (hg.ne.prod hg.ne)
  have : LocallyPathConnectedSpace (Ω ×ˢ Ω : Set (ℂ × ℂ)) := hop.locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := N27_3.exists_log_lift (X := (Ω ×ˢ Ω : Set (ℂ × ℂ))) ⟨(Ω ×ˢ Ω).domRestrict (meanSlope g), (meanSlope_cont hg).domRestrict⟩
    fun x => meanSlope_ne hg x.2
  set L : ℂ × ℂ → ℂ := fun x => if h : x ∈ Ω ×ˢ Ω then F ⟨x, h⟩ else 0 with hL
  have hLe : ∀ x ∈ Ω ×ˢ Ω, exp (L x) = meanSlope g x := fun x hx => by simp only [hL, dite_eq_left hx]; exact hF ⟨x, hx⟩
  have hLc : ContinuousOn L (Ω ×ˢ Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine F.continuous.congr fun x => ?_
    simp only [domRestrict_apply, hL, dite_eq_left x.2, Subtype.coe_eta]
  -- a continuous function with `exp = 1` on a preconnected set is constant
  have konst : ∀ {X : Type} [TopologicalSpace X] {S : Set X}, IsPreconnected S → ∀ f : X → ℂ, ContinuousOn f S → (∀ x ∈ S, exp (f x) = 1) →
      ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
    intro X _ S hS f hf h1 x hx y hy
    have h3 : ∀ z ∈ S, ∃ k : ℤ, (f z).im = k * (2 * π) := fun z hz => by
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 z hz); exact ⟨n, by rw [hn]; simp⟩
    have h4 := const_of_two_pi' hS (continuous_im.comp_continuousOn hf) h3 x hx y hy
    have h5 : ∀ z ∈ S, (f z).re = 0 := fun z hz => by
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 z hz); rw [hn]; simp
    exact Complex.ext ((h5 x hx).trans (h5 y hy).symm) h4
  have hup1 : ∀ w ∈ Ω, exp (L (w, w + tau)) = 1 := fun w hw => by
    have h := meanSlope_mul hg hw (hg.up w hw)
    rw [hLe _ ⟨hw, hg.up w hw⟩]
    refine mul_right_cancel₀ tau_ne ?_
    rw [hg.eq w hw] at h; linear_combination h
  obtain ⟨w₀, hw₀⟩ := hg.ne
  have hupc : ∀ w ∈ Ω, L (w, w + tau) = L (w₀, w₀ + tau) := fun w hw =>
    konst hg.cx.isPreconnected (fun w => L (w, w + tau)) (hLc.comp (by fun_prop) fun w hw => ⟨hw, hg.up w hw⟩) hup1 w hw w₀ hw₀
  -- symmetry
  have hsym : ∀ x ∈ Ω ×ˢ Ω, L (x.2, x.1) = L x := fun x hx => by
    have h1 : ContinuousOn (fun x : ℂ × ℂ => L (x.2, x.1) - L x) (Ω ×ˢ Ω) := (hLc.comp (by fun_prop) fun x hx => ⟨hx.2, hx.1⟩).sub hLc
    have h2 : ∀ x ∈ Ω ×ˢ Ω, exp (L (x.2, x.1) - L x) = 1 := fun x hx => by
      have hx' : (x.2, x.1) ∈ Ω ×ˢ Ω := ⟨hx.2, hx.1⟩
      rw [exp_sub, hLe _ hx, hLe _ hx']
      have e : meanSlope g (x.2, x.1) = meanSlope g x := by
        by_cases h : x.1 = x.2
        · obtain ⟨a, b⟩ := x; simp only at h; subst h; rfl
        · refine mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm h)) ?_
          linear_combination - meanSlope_mul hg hx.2 hx.1 - meanSlope_mul hg hx.1 hx.2
      rw [e, div_self (meanSlope_ne hg hx)]
    have h3 := konst hcx.isPreconnected _ h1 h2 x hx (w₀, w₀) ⟨hw₀, hw₀⟩
    simpa [sub_eq_zero] using h3
  have hk := hup1 w₀ hw₀
  have hE : ∀ x ∈ Ω ×ˢ Ω, exp (L x - L (w₀, w₀ + tau)) = meanSlope g x := fun x hx => by rw [exp_sub, hk, div_one, hLe x hx]
  refine ⟨fun x => L x - L (w₀, w₀ + tau), hLc.sub continuousOn_const, fun w hw w' hw' => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hE _ ⟨hw, hw'⟩]; exact meanSlope_mul hg hw hw'
  · rw [hE _ ⟨hw, hw⟩, meanSlope_diag]
  · simp only [hupc w hw, sub_self]
  · have h := hsym (w, w - tau) ⟨hw, hg.dn w hw⟩
    have h2 := hupc _ (hg.dn w hw)
    rw [sub_add_cancel] at h2
    simp only at h ⊢
    rw [← h, h2, sub_self]

/-- Where the derivative has positive real part along one turn, the canonical argument is the principal one. -/
theorem branch_small (hg : TurnMap Ω g) {Λ : ℂ × ℂ → ℂ} (h : Branch Ω g Λ) {w : ℂ} (hw : w ∈ Ω)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv g (w + s * tau)).re) : (Λ (w, w)).im = (deriv g w).arg := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, w + s * tau ∈ Ω := fun s hs => by
    have := seg_mem hg.cx (x := (w, w + tau)) ⟨hw, hg.up w hw⟩ hs
    simpa using this
  have hre : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (meanSlope g (w, w + s * tau)).re := fun s hs => by
    have hc : ContinuousOn (fun u : ℝ => deriv g (w + u * (s * tau))) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      refine (hg.dg.deriv hg.op).continuousOn.comp (by fun_prop) fun u hu => ?_
      have := hmem (u * s) ⟨mul_nonneg hu.1 hs.1, mul_le_one₀ hu.2 hs.1 hs.2⟩
      push_cast at this; rwa [mul_assoc] at this
    have e : (meanSlope g (w, w + s * tau)).re = ∫ u in (0 : ℝ)..1, (deriv g (w + u * (s * tau))).re := by
      have := (reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume))).symm
      simpa [meanSlope] using this
    rw [e]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_re.comp_continuousOn hc).intervalIntegrable (fun u hu => ?_) one_pos
    have := hpos (u * s) ⟨mul_nonneg hu.1.le hs.1, mul_le_one₀ hu.2.le hs.1 hs.2⟩
    push_cast at this; rwa [mul_assoc] at this
  have hexp : ∀ s ∈ Icc (0 : ℝ) 1, exp (Λ (w, w + s * tau)) = meanSlope g (w, w + s * tau) := fun s hs => by
    by_cases h0 : s = 0
    · subst h0; simp only [ofReal_zero, zero_mul, add_zero]; rw [h.diag w hw, meanSlope_diag]
    · have h1 : (s : ℂ) * tau ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 h0) tau_ne
      refine mul_right_cancel₀ h1 ?_
      have a := h.slope w hw _ (hmem s hs)
      have b := meanSlope_mul hg hw (hmem s hs)
      rw [add_sub_cancel_left] at a b
      rw [a, b]
  have hpath : ContinuousOn (fun s : ℝ => (w, w + s * tau)) (Icc (0 : ℝ) 1) := by fun_prop
  have hmaps : MapsTo (fun s : ℝ => (w, w + s * tau)) (Icc (0 : ℝ) 1) (Ω ×ˢ Ω) := fun s hs => ⟨hw, hmem s hs⟩
  have hc : ContinuousOn (fun s : ℝ => (Λ (w, w + s * tau)).im - (meanSlope g (w, w + s * tau)).arg) (Icc (0 : ℝ) 1) := by
    refine (continuous_im.comp_continuousOn (h.cont.comp hpath hmaps)).sub ?_
    intro s hs
    exact ContinuousAt.comp_continuousWithinAt (g := arg) (f := fun s : ℝ => meanSlope g (w, w + s * tau))
      (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (hre s hs)))) (((meanSlope_cont hg).comp hpath hmaps) s hs)
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, (Λ (w, w + s * tau)).im - (meanSlope g (w, w + s * tau)).arg = k * (2 * π) := fun s hs => by
    have h1 : exp (log (meanSlope g (w, w + s * tau))) = exp (Λ (w, w + s * tau)) := by
      rw [exp_log (meanSlope_ne hg (hmaps hs)), hexp s hs]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1.symm
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp only [add_im, log_im, mul_im, intCast_re, intCast_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im] at this
    linarith
  have hk := const_of_two_pi' isPreconnected_Icc hc hv 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  have e1 : meanSlope g (w, w + tau) = 1 := by
    have := hexp 1 ⟨zero_le_one, le_rfl⟩
    simp only [ofReal_one, one_mul] at this
    rw [← this, h.up w hw, exp_zero]
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, h.up w hw, e1, meanSlope_diag, zero_im, arg_one, sub_zero] at hk
  linarith

/-- **Two factorizations of one map**: `g₂ ∘ g₁ = h₂ ∘ h₁ + const`; here `h₁` goes one turn DOWN and `h₂ (h₁ ·)` is counted with the sign `-`. -/
theorem branch_comp {S A B : Set ℂ} {g₁ g₂ h₁ h₂ : ℂ → ℂ} {L₁ L₂ K₁ K₂ : ℂ × ℂ → ℂ} (hg₁ : TurnMap S g₁) (hh₁ : TurnMap S fun w => -h₁ w)
    (b₁ : Branch S g₁ L₁) (b₂ : Branch A g₂ L₂) (c₁ : Branch S (fun w => -h₁ w) K₁) (c₂ : Branch B h₂ K₂)
    (mg : MapsTo g₁ S A) (mh : MapsTo h₁ S B) (hd₂ : TurnMap A g₂) (he₂ : TurnMap B h₂)
    {k : ℂ} (hE : ∀ w ∈ S, g₂ (g₁ w) = -h₂ (h₁ w) + k) {w : ℂ} (hw : w ∈ S) :
    (L₂ (g₁ w, g₁ w)).im + (L₁ (w, w)).im = (K₂ (h₁ w, h₁ w)).im + (K₁ (w, w)).im := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, w + s * tau ∈ S := fun s hs => by
    have := seg_mem hg₁.cx (x := (w, w + tau)) ⟨hw, hg₁.up w hw⟩ hs
    simpa using this
  have hp : ContinuousOn (fun s : ℝ => w + s * tau) (Icc (0 : ℝ) 1) := by fun_prop
  have cg : ContinuousOn (fun s : ℝ => g₁ (w + s * tau)) (Icc (0 : ℝ) 1) := hg₁.dg.continuousOn.comp hp hmem
  have ch : ContinuousOn (fun s : ℝ => h₁ (w + s * tau)) (Icc (0 : ℝ) 1) := by
    exact ((hh₁.dg.continuousOn.comp hp hmem).neg).congr fun s _ => (neg_neg _).symm
  set f : ℝ → ℂ := fun s => L₂ (g₁ w, g₁ (w + s * tau)) + L₁ (w, w + s * tau) - (K₂ (h₁ w, h₁ (w + s * tau)) + K₁ (w, w + s * tau)) with hf
  have hfc : ContinuousOn (fun s => (f s).im) (Icc (0 : ℝ) 1) := by
    refine continuous_im.comp_continuousOn (((b₂.cont.comp (continuousOn_const.prodMk cg) fun s hs => ⟨mg hw, mg (hmem s hs)⟩).add
      (b₁.cont.comp (continuousOn_const.prodMk hp) fun s hs => ⟨hw, hmem s hs⟩)).sub
      ((c₂.cont.comp (continuousOn_const.prodMk ch) fun s hs => ⟨mh hw, mh (hmem s hs)⟩).add
      (c₁.cont.comp (continuousOn_const.prodMk hp) fun s hs => ⟨hw, hmem s hs⟩)))
  have hfe : ∀ s ∈ Icc (0 : ℝ) 1, exp (f s) = 1 := fun s hs => by
    have hx := hmem s hs
    rw [hf]; simp only; rw [exp_sub, exp_add, exp_add, div_eq_one_iff_eq (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))]
    by_cases h0 : s = 0
    · subst h0
      simp only [ofReal_zero, zero_mul, add_zero]
      rw [b₂.diag _ (mg hw), b₁.diag _ hw, c₂.diag _ (mh hw), c₁.diag _ hw]
      have d1 := ((hd₂.dg.differentiableAt (hd₂.op.mem_nhds (mg hw))).hasDerivAt.comp w (hg₁.dg.differentiableAt (hg₁.op.mem_nhds hw)).hasDerivAt)
      have dh : HasDerivAt h₁ (-deriv (fun w => -h₁ w) w) w := by
        exact (hh₁.dg.differentiableAt (hh₁.op.mem_nhds hw)).hasDerivAt.neg.congr_of_eventuallyEq (Eventually.of_forall fun v => (neg_neg (h₁ v)).symm)
      have d2 := (((he₂.dg.differentiableAt (he₂.op.mem_nhds (mh hw))).hasDerivAt.comp w dh).neg.add_const k)
      have d3 := d1.unique (d2.congr_of_eventuallyEq (by filter_upwards [hg₁.op.mem_nhds hw] with v hv using hE v hv))
      rw [d3]; ring
    · have h1 : (s : ℂ) * tau ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 h0) tau_ne
      refine mul_right_cancel₀ h1 ?_
      have a1 := b₁.slope w hw _ hx
      have a2 := b₂.slope _ (mg hw) _ (mg hx)
      have a3 := c₁.slope w hw _ hx
      have a4 := c₂.slope _ (mh hw) _ (mh hx)
      rw [add_sub_cancel_left] at a1 a3
      rw [mul_assoc, a1, a2, mul_assoc, a3, hE _ hx, hE _ hw]
      linear_combination a4
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, (f s).im = n * (2 * π) := fun s hs => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (hfe s hs)
    exact ⟨n, by rw [hn]; simp⟩
  have hk := const_of_two_pi' isPreconnected_Icc hfc hv 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  have e1 : f 1 = 0 := by
    have hh : h₁ (w + tau) = h₁ w - tau := by linear_combination - hh₁.eq w hw
    simp only [hf, ofReal_one, one_mul]
    rw [hg₁.eq w hw, hh, b₂.up _ (mg hw), b₁.up _ hw, c₂.dn _ (mh hw), c₁.up _ hw]; ring
  rw [e1] at hk
  simp only [hf, ofReal_zero, zero_mul, add_zero, sub_im, add_im, zero_im] at hk
  linarith

end IGBlueprint.Lib.N80_5FinBnk
