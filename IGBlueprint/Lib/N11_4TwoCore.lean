import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N4_5J
import QuantumZipper.Proofs.Complex.BasicsCayley
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.PocketExist

/-!
# The strip chart of the half plane with two discs removed

For two disjoint closed discs centred on the real axis, neither containing `0`, the region of the
upper half plane outside both has one strip chart from `0` to infinity that sends `1` to a fixed
point to the right of both discs.

This module does not prove that the chart depends in a Borel way on the two centres, the two radii
and the point of the sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4TwoCore

open IGBlueprint

/-- The upper half plane outside the two closed discs with centres `p i` and radii `ρ i`. -/
def region (p ρ : Fin 2 → ℝ) : Set ℂ := {z | 0 < z.im ∧ ∀ i, ρ i < ‖z - p i‖}

/-- A real point to the right of both discs and of `1`. -/
def mark (p ρ : Fin 2 → ℝ) : ℝ := max 1 (max (p 0 + ρ 0) (p 1 + ρ 1)) + 1

/-- The radii are positive, the two closed discs are disjoint and neither contains `0`. -/
def Apart (p ρ : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 < ρ i) ∧ ρ 0 + ρ 1 < |p 0 - p 1| ∧ ∀ i, ρ i < |p i|

/-- A strip chart of the region from `0` to infinity that sends `1` to the mark. -/
def IsCore (p ρ : Fin 2 → ℝ) (f : SphereMap) : Prop :=
  StripChart f (pt '' region p ρ) (pt 0) pole ∧ f (pt 1) = pt (mark p ρ)

/-- The normalised chart. Off the closed half plane it takes the value `pole`. -/
def core (p ρ : Fin 2 → ℝ) : SphereMap := fun q =>
  open Classical in
  if h : Apart p ρ ∧ q ∈ closure half ∧ ∃ f, IsCore p ρ f then Classical.choose h.2.2 q else pole

/-! ### The domain above the two discs -/

/-- The height of the two discs above the real point `x`. -/
def ht (p ρ : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  max (Real.sqrt (ρ 0 ^ 2 - (x - p 0) ^ 2)) (Real.sqrt (ρ 1 ^ 2 - (x - p 1) ^ 2))

/-- The boundary point over the real point `x`. -/
def base (p ρ : Fin 2 → ℝ) (x : ℝ) : ℂ := (x : ℂ) + (ht p ρ x : ℂ) * Complex.I

section Geometry
variable {p ρ : Fin 2 → ℝ}

theorem base_re (x : ℝ) : (base p ρ x).re = x := by simp [base]

theorem base_im (x : ℝ) : (base p ρ x).im = ht p ρ x := by simp [base]

theorem ht_nonneg (x : ℝ) : 0 ≤ ht p ρ x := le_max_of_le_left (Real.sqrt_nonneg _)

theorem continuous_ht : Continuous (ht p ρ) := by
  unfold ht; fun_prop

theorem continuous_base : Continuous (base p ρ) := by
  have := continuous_ht (p := p) (ρ := ρ)
  unfold base; fun_prop

theorem disc_lt {r x : ℝ} {z : ℂ} (hr : 0 ≤ r) (hz : 0 < z.im) :
    r < ‖z - (x : ℂ)‖ ↔ Real.sqrt (r ^ 2 - (z.re - x) ^ 2) < z.im := by
  have h2 : ‖z - (x : ℂ)‖ ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [Real.sqrt_lt' hz, sub_lt_iff_lt_add', ← h2,
    pow_lt_pow_iff_left₀ hr (norm_nonneg _) two_ne_zero]

theorem mem_region (hρ : ∀ i, 0 < ρ i) {z : ℂ} :
    z ∈ region p ρ ↔ ht p ρ z.re < z.im := by
  constructor
  · rintro ⟨hz, h⟩
    exact max_lt ((disc_lt (hρ 0).le hz).1 (h 0)) ((disc_lt (hρ 1).le hz).1 (h 1))
  · intro h
    have hz : 0 < z.im := lt_of_le_of_lt (ht_nonneg _) h
    exact ⟨hz, Fin.forall_fin_two.2
      ⟨(disc_lt (hρ 0).le hz).2 (lt_of_le_of_lt (le_max_left _ _) h),
       (disc_lt (hρ 1).le hz).2 (lt_of_le_of_lt (le_max_right _ _) h)⟩⟩

theorem ht_zero {x : ℝ} (hρ : ∀ i, 0 < ρ i) (h : ∀ i, ρ i ≤ |x - p i|) : ht p ρ x = 0 := by
  have key : ∀ i, Real.sqrt (ρ i ^ 2 - (x - p i) ^ 2) = 0 := fun i => by
    refine Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 ?_)
    rw [← sq_abs (x - p i)]
    exact pow_le_pow_left₀ (hρ i).le (h i) 2
  simp only [ht, key, max_self]

theorem ht_near_zero (h : Apart p ρ) : ∃ δ > 0, ∀ x : ℝ, |x| < δ → ht p ρ x = 0 := by
  refine ⟨min (|p 0| - ρ 0) (|p 1| - ρ 1),
    lt_min (sub_pos.2 (h.2.2 0)) (sub_pos.2 (h.2.2 1)), fun x hx => ht_zero h.1 ?_⟩
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h1 := lt_of_lt_of_le hx (min_le_left _ _)
    have h2 := abs_sub_abs_le_abs_sub (p 0) x
    rw [abs_sub_comm] at h2; linarith
  · have h1 := lt_of_lt_of_le hx (min_le_right _ _)
    have h2 := abs_sub_abs_le_abs_sub (p 1) x
    rw [abs_sub_comm] at h2; linarith

theorem ht_mark (hρ : ∀ i, 0 < ρ i) : ht p ρ (mark p ρ) = 0 := by
  refine ht_zero hρ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · refine le_trans ?_ (le_abs_self _)
    have : p 0 + ρ 0 ≤ max 1 (max (p 0 + ρ 0) (p 1 + ρ 1)) :=
      le_max_of_le_right (le_max_left _ _)
    unfold mark; linarith
  · refine le_trans ?_ (le_abs_self _)
    have : p 1 + ρ 1 ≤ max 1 (max (p 0 + ρ 0) (p 1 + ρ 1)) :=
      le_max_of_le_right (le_max_right _ _)
    unfold mark; linarith

theorem mark_pos : 0 < mark p ρ := by
  have : (1 : ℝ) ≤ max 1 (max (p 0 + ρ 0) (p 1 + ρ 1)) := le_max_left _ _
  unfold mark; linarith

theorem isOpen_region (hρ : ∀ i, 0 < ρ i) : IsOpen (region p ρ) := by
  have : region p ρ = {z : ℂ | ht p ρ z.re < z.im} := Set.ext fun z => mem_region hρ
  rw [this]
  exact isOpen_lt (continuous_ht.comp Complex.continuous_re) Complex.continuous_im

theorem region_im_pos {z : ℂ} (hz : z ∈ region p ρ) : 0 < z.im := hz.1

theorem isConnected_region (hρ : ∀ i, 0 < ρ i) : IsConnected (region p ρ) := by
  have hH : IsConnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩
  have : region p ρ = (fun w : ℂ => w + (ht p ρ w.re : ℂ) * Complex.I) '' {z : ℂ | 0 < z.im} := by
    ext z
    rw [mem_region hρ]
    constructor
    · intro hz
      refine ⟨z - (ht p ρ z.re : ℂ) * Complex.I, by simpa using hz, ?_⟩
      simp
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
  rw [this]
  refine hH.image _ (Continuous.continuousOn ?_)
  have := continuous_ht (p := p) (ρ := ρ)
  fun_prop

end Geometry

/-! ### A chart of the domain -/

/-- The map that makes the domain bounded. -/
def shrink (w : ℂ) : ℂ := (w + Complex.I)⁻¹

theorem add_I_ne {w : ℂ} (hw : 0 ≤ w.im) : w + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem shrink_ne {w : ℂ} (hw : 0 ≤ w.im) : shrink w ≠ 0 := inv_ne_zero (add_I_ne hw)

theorem inv_shrink (w : ℂ) : (shrink w)⁻¹ - Complex.I = w := by
  unfold shrink; rw [inv_inv, add_sub_cancel_right]

theorem shrink_inv (u : ℂ) : shrink (u⁻¹ - Complex.I) = u := by
  unfold shrink; rw [sub_add_cancel, inv_inv]

theorem continuousAt_shrink {w : ℂ} (hw : 0 ≤ w.im) : ContinuousAt shrink w :=
  (continuousAt_id.add continuousAt_const).inv₀ (add_I_ne hw)

theorem base_im_nonneg {p ρ : Fin 2 → ℝ} (x : ℝ) : 0 ≤ (base p ρ x).im := by
  rw [base_im]; exact ht_nonneg x

open QuantumZipper.CA in
/-- The boundary of the bounded domain is a closed simple curve. -/
theorem isJordan_bdry (p ρ : Fin 2 → ℝ) :
    LQGMetric.JordanMap.IsJordanCurve (insert 0 (range fun x => shrink (base p ρ x))) := by
  classical
  set φ : ℂ → ℂ := fun z => if z = 1 then 0 else shrink (base p ρ (cayleyInv z).re) with hφ
  have hreal : ∀ z ∈ sphere (0 : ℂ) 1, ((cayleyInv z).re : ℂ) = cayleyInv z := by
    intro z hz
    have him : (cayleyInv z).im = 0 := by
      rw [im_cayleyInv, mem_sphere_zero_iff_norm.1 hz]; simp
    exact Complex.ext (by simp) (by simp [him])
  have hsph : ∀ x : ℝ, cayley (x : ℂ) ∈ sphere (0 : ℂ) 1 ∧ cayley (x : ℂ) ≠ 1 ∧
      cayleyInv (cayley (x : ℂ)) = x := by
    intro x
    have h0 : (x : ℂ) + Complex.I ≠ 0 := add_I_ne (by simp)
    refine ⟨?_, cayley_ne_one h0, cayleyInv_cayley h0⟩
    have h1 : ‖(x : ℂ) - Complex.I‖ = ‖(x : ℂ) + Complex.I‖ := by
      rw [← Complex.norm_conj ((x : ℂ) + Complex.I), map_add, Complex.conj_ofReal,
        Complex.conj_I, ← sub_eq_add_neg]
    rw [mem_sphere_zero_iff_norm]
    unfold cayley
    rw [norm_div, h1, div_self (norm_ne_zero_iff.2 h0)]
  have hsmall : ∀ z ∈ sphere (0 : ℂ) 1, ‖φ z‖ ≤ ‖1 - z‖ / 2 := by
    intro z hz
    by_cases h1 : z = 1
    · simp [hφ, h1]
    set x : ℝ := (cayleyInv z).re with hx
    have h2 : (x : ℂ) + Complex.I = 2 * Complex.I / (1 - z) := by
      rw [hreal z hz, cayleyInv_add_I h1]
    have h3 : ‖(x : ℂ) + Complex.I‖ ≤ ‖base p ρ x + Complex.I‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [base_re, base_im]
      nlinarith [ht_nonneg (p := p) (ρ := ρ) x]
    have h4 : (0 : ℝ) < ‖(x : ℂ) + Complex.I‖ := norm_pos_iff.2 (add_I_ne (by simp))
    have h5 : ‖(x : ℂ) + Complex.I‖⁻¹ = ‖1 - z‖ / 2 := by
      rw [h2, norm_div, inv_div]; simp
    simp only [hφ, ite_eq_right h1, shrink, norm_inv, ← hx]
    rw [← h5]
    exact inv_anti₀ h4 h3
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro z hz
    by_cases h1 : z = 1
    · subst h1
      have h0 : φ 1 = 0 := by simp [hφ]
      unfold ContinuousWithinAt
      rw [h0]
      refine squeeze_zero_norm' (a := fun w : ℂ => ‖1 - w‖ / 2)
        (eventually_nhdsWithin_of_forall hsmall) ?_
      have : Continuous (fun w : ℂ => ‖1 - w‖ / 2) := by fun_prop
      have h2 := this.tendsto 1
      simp only [sub_self, norm_zero, zero_div] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · refine ContinuousAt.continuousWithinAt ?_
      have h2 : ContinuousAt cayleyInv z := by
        unfold cayleyInv
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (Ne.symm h1))
      have h3 : ContinuousAt (fun w : ℂ => shrink (base p ρ (cayleyInv w).re)) z :=
        ContinuousAt.comp (g := shrink) (continuousAt_shrink (base_im_nonneg _))
          ((continuous_base.continuousAt).comp (Complex.continuous_re.continuousAt.comp h2))
      refine h3.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h1] with w hw
      simp [hφ, show w ≠ 1 from hw]
  · intro z hz w hw h
    by_cases h1 : z = 1
    · by_cases h2 : w = 1
      · rw [h1, h2]
      · simp only [hφ, ite_eq_left h1, ite_eq_right h2] at h
        exact (shrink_ne (base_im_nonneg _) h.symm).elim
    · by_cases h2 : w = 1
      · simp only [hφ, ite_eq_right h1, ite_eq_left h2] at h
        exact (shrink_ne (base_im_nonneg _) h).elim
      · simp only [hφ, ite_eq_right h1, ite_eq_right h2] at h
        have h3 := congrArg (fun u : ℂ => u⁻¹ - Complex.I) h
        simp only [inv_shrink] at h3
        have h4 := congrArg Complex.re h3
        rw [base_re, base_re] at h4
        have h5 : cayleyInv z = cayleyInv w := by rw [← hreal z hz, ← hreal w hw, h4]
        rw [← cayley_cayleyInv h1, ← cayley_cayleyInv h2, h5]
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, _, rfl⟩
      by_cases h1 : z = 1
      · simp [hφ, h1]
      · simp only [hφ, ite_eq_right h1]
        exact mem_insert_of_mem _ ⟨_, rfl⟩
    · rintro u (rfl | ⟨x, rfl⟩)
      · exact ⟨1, by simp, by simp [hφ]⟩
      · refine ⟨cayley x, (hsph x).1, ?_⟩
        simp only [hφ, ite_eq_right (hsph x).2.1, (hsph x).2.2, Complex.ofReal_re]

theorem base_zero {p ρ : Fin 2 → ℝ} (h : Apart p ρ) : base p ρ 0 = 0 := by
  obtain ⟨δ, hδ, h0⟩ := ht_near_zero h
  simp [base, h0 0 (by simpa using hδ)]

/-- A chart of the domain, not yet normalised at `1`. -/
theorem exists_chart {p ρ : Fin 2 → ℝ} (h : Apart p ρ) :
    ∃ F : SphereMap, StripChart F (pt '' region p ρ) (pt 0) pole ∧
      F '' (closure half \ half) = pt '' range (base p ρ) ∪ {pole} := by
  set V : Set ℂ := shrink '' region p ρ with hV
  set Γ : Set ℂ := insert 0 (range fun x => shrink (base p ρ x)) with hΓ
  have hVmem : ∀ u : ℂ, u ∈ V ↔ u ≠ 0 ∧ u⁻¹ - Complex.I ∈ region p ρ := by
    intro u
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨shrink_ne (region_im_pos hw).le, by rwa [inv_shrink]⟩
    · rintro ⟨_, hu⟩
      exact ⟨_, hu, shrink_inv u⟩
  have hinvc : ContinuousOn (fun u : ℂ => u⁻¹ - Complex.I) {0}ᶜ :=
    (continuousOn_inv₀.sub continuousOn_const)
  have hVo : IsOpen V := by
    have : V = {0}ᶜ ∩ (fun u : ℂ => u⁻¹ - Complex.I) ⁻¹' region p ρ := by
      ext u; exact hVmem u
    rw [this]
    exact hinvc.isOpen_inter_preimage isOpen_compl_singleton (isOpen_region h.1)
  have hVc : IsConnected V := (isConnected_region h.1).image _ fun w hw =>
    (continuousAt_shrink (region_im_pos hw).le).continuousWithinAt
  have hVΓ : V ⊆ Γᶜ := by
    rintro _ ⟨w, hw, rfl⟩ (h0 | ⟨x, hx⟩)
    · exact shrink_ne (region_im_pos hw).le h0
    · have h3 := congrArg (fun u : ℂ => u⁻¹ - Complex.I) hx
      simp only [inv_shrink] at h3
      have h4 := (mem_region h.1).1 hw
      rw [← h3, base_re, base_im] at h4
      exact lt_irrefl _ h4
  have hVcl : closure V ⊆ V ∪ Γ := by
    intro u hu
    by_cases h0 : u = 0
    · exact Or.inr (Or.inl h0)
    have hc : ContinuousAt (fun u : ℂ => u⁻¹ - Complex.I) u :=
      hinvc.continuousAt (isOpen_compl_singleton.mem_nhds h0)
    have h1 : u⁻¹ - Complex.I ∈ closure (region p ρ) :=
      mem_closure_image (f := fun u : ℂ => u⁻¹ - Complex.I) hc hu
        |> closure_mono (by
          rintro _ ⟨v, hv, rfl⟩; exact ((hVmem v).1 hv).2)
    set w : ℂ := u⁻¹ - Complex.I with hw
    have h2 : ht p ρ w.re ≤ w.im := by
      refine closure_minimal (t := {z : ℂ | ht p ρ z.re ≤ z.im}) (fun z hz => ?_)
        (isClosed_le (continuous_ht.comp Complex.continuous_re) Complex.continuous_im) h1
      exact ((mem_region h.1).1 hz).le
    have hu' : shrink w = u := by rw [hw]; exact shrink_inv u
    rcases h2.lt_or_eq with h3 | h3
    · exact Or.inl ⟨w, (mem_region h.1).2 h3, hu'⟩
    · have h4 : base p ρ w.re = w :=
        Complex.ext (by rw [base_re]) (by rw [base_im]; exact h3)
      exact Or.inr (Or.inr ⟨w.re, by simp only [h4, hu']⟩)
  obtain ⟨z₀, hz₀⟩ := hVc.nonempty
  have hcomp : connectedComponentIn Γᶜ z₀ = V := by
    refine Set.Subset.antisymm ?_
      (hVc.isPreconnected.subset_connectedComponentIn hz₀ hVΓ)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (v := (closure V)ᶜ) hVo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_
      ⟨z₀, mem_connectedComponentIn (hVΓ hz₀), hz₀⟩
    intro u hu
    by_cases h1 : u ∈ closure V
    · rcases hVcl h1 with h2 | h2
      · exact Or.inl h2
      · exact (connectedComponentIn_subset _ _ hu h2).elim
    · exact Or.inr h1
  have hVb : Bornology.IsBounded V := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff, shrink, norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    refine le_trans ?_ (Complex.im_le_norm _)
    have := region_im_pos hw
    simp; linarith
  have hx : shrink 0 ∈ Γ := by
    refine Or.inr ⟨0, ?_⟩
    simp only [base_zero h]
  have h00 : shrink 0 ≠ 0 := shrink_ne (by simp)
  obtain ⟨F1, hF1, -, hF1b⟩ := N4_5.exists_stripChart (isJordan_bdry p ρ) (z₀ := z₀)
    (hVΓ hz₀) (by rw [← hΓ, hcomp]; exact hVb) hx (Or.inl rfl) h00
  rw [← hΓ, hcomp] at hF1
  rw [← hΓ] at hF1b
  set Θ : Sph ≃ₜ Sph := (SphereTopology.toPole (-Complex.I)).symm with hΘ
  have hto : ∀ w : ℂ, w + Complex.I ≠ 0 →
      SphereTopology.toPole (-Complex.I) (pt w) = pt (shrink w) := by
    intro w hw
    rw [SphereTopology.toPole_apply_pt, sub_neg_eq_add]
    show (if w + Complex.I = 0 then pole else pt (w + Complex.I)⁻¹) = _
    rw [ite_eq_right hw]; rfl
  have hΘu : ∀ u : ℂ, u ≠ 0 → Θ (pt u) = pt (u⁻¹ - Complex.I) := by
    intro u hu
    rw [hΘ, Homeomorph.symm_apply_eq, hto _ (by rw [sub_add_cancel]; exact inv_ne_zero hu),
      shrink_inv]
  have hΘ0 : Θ (pt 0) = pole := by
    rw [hΘ, Homeomorph.symm_apply_eq]
    symm
    show SphereTopology.toPole (-Complex.I) pole = pt 0
    rfl
  have hΘs : ∀ w : ℂ, 0 ≤ w.im → Θ (pt (shrink w)) = pt w := by
    intro w hw
    rw [hΘu _ (shrink_ne hw), inv_shrink]
  have hU1 : pole ∉ pt '' V := by
    rintro ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hdiff : ∀ w : ℂ, Θ (pt w) ≠ pole → DifferentiableAt ℂ (value ∘ Θ ∘ pt) w := by
    intro w hw
    have hw0 : w ≠ 0 := fun h0 => hw (by rw [h0]; exact hΘ0)
    have h1 : DifferentiableAt ℂ (fun u : ℂ => u⁻¹ - Complex.I) w :=
      (differentiableAt_inv hw0).sub_const _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
    simp only [Function.comp_apply, hΘu u hu]
    rfl
  have himg : Θ '' (pt '' V) = pt '' region p ρ := by
    rw [hV, image_image, image_image]
    exact image_congr fun w hw => hΘs w (region_im_pos hw).le
  have hF := N4_5E.stripChart_comp Θ hdiff hF1 hU1
  rw [himg, hΘs 0 (by simp), hΘ0] at hF
  refine ⟨Θ ∘ F1, hF, ?_⟩
  rw [image_comp, hF1b, hΓ, image_insert_eq, image_insert_eq, hΘ0, union_singleton]
  congr 1
  rw [← range_comp, ← range_comp, ← range_comp]
  congr 1
  funext x
  exact hΘs _ (base_im_nonneg x)

/-! ### The normalisation -/

theorem stripChart_cont {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) :
    ContinuousOn f (closure half) := hf.1.1.2

theorem pt_real_bdry (t : ℝ) : pt (t : ℂ) ∈ closure half \ half := by
  refine ⟨N4_5.pt_mem_closure_half (by simp), fun h => ?_⟩
  have := N17_2Chart.mem_half.1 h
  simp at this

theorem exists_isCore {p ρ : Fin 2 → ℝ} (h : Apart p ρ) : ∃ f, IsCore p ρ f := by
  obtain ⟨F, hF, hbd⟩ := exists_chart h
  have hU : pole ∉ pt '' region p ρ := by
    rintro ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hFc := stripChart_cont hF
  have hF0 : F (pt 0) = pt 0 := hF.1.2.1
  have hFp : F pole = pole := hF.1.2.2
  have hinj : InjOn F (closure half) := hF.2
  have hne : ∀ t : ℝ, F (pt (t : ℂ)) ≠ pole := by
    intro t ht'
    exact OnePoint.coe_ne_infty (t : ℂ)
      (hinj (pt_real_bdry t).1 N17_2Chart.pole_mem (ht'.trans hFp.symm))
  set g : ℝ → ℝ := fun t => (value (F (pt (t : ℂ)))).re with hg
  have hFg : ∀ t : ℝ, F (pt (t : ℂ)) = pt (base p ρ (g t)) := by
    intro t
    have h1 : F (pt (t : ℂ)) ∈ pt '' range (base p ρ) ∪ {pole} :=
      hbd ▸ mem_image_of_mem F (pt_real_bdry t)
    rcases h1 with ⟨_, ⟨x, rfl⟩, hx⟩ | h1
    · have : g t = x := by
        have h2 : value (F (pt (t : ℂ))) = base p ρ x := by rw [← hx]; rfl
        simp only [hg, h2, base_re]
      rw [this]; exact hx.symm
    · exact (hne t h1).elim
  have hg0 : g 0 = 0 := by
    simp only [hg, Complex.ofReal_zero, hF0]
    rfl
  have hgc : Continuous g := by
    have h1 : Continuous fun t : ℝ => F (pt (t : ℂ)) :=
      hFc.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
        fun t => (pt_real_bdry t).1
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
    exact ContinuousAt.comp (g := value) (f := fun t : ℝ => F (pt (t : ℂ)))
      (N4_5.continuousAt_value (hne t)) h1.continuousAt
  have hgi : Function.Injective g := by
    intro s t hst
    have h1 : F (pt (s : ℂ)) = F (pt (t : ℂ)) := by rw [hFg, hFg, hst]
    exact Complex.ofReal_injective
      (OnePoint.coe_injective (hinj (pt_real_bdry s).1 (pt_real_bdry t).1 h1))
  have hgm : StrictMono g := by
    refine (hgc.strictMono_of_inj hgi).resolve_right fun hanti => ?_
    set G : ℂ → ℂ := localCoord F with hG
    obtain ⟨δ₀, hδ₀, h0⟩ := ht_near_zero h
    obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 (hgc.continuousAt (x := 0)) δ₀ hδ₀
    set I : Set ℝ := Ioo (-δ) δ with hI
    set S : Set ℂ := QuantumZipper.H ∪ (fun r : ℝ => (r : ℂ)) '' I with hS
    have hSim : ∀ z ∈ S, 0 ≤ z.im := by
      rintro z (hz | ⟨r, _, rfl⟩)
      · exact le_of_lt hz
      · simp
    have hSne : ∀ z ∈ S, F (pt z) ≠ pole := by
      rintro z (hz | ⟨r, _, rfl⟩)
      · exact N17_2Chart.chart_ne_pole hU hF hz
      · exact hne r
    have hmaps : ∀ z ∈ S, pt z ∈ closure half := fun z hz =>
      N4_5.pt_mem_closure_half (hSim z hz)
    have hGc : ContinuousOn G S := by
      intro z hz
      have h1 : ContinuousWithinAt (fun w => F (pt w)) S z :=
        ((hFc.comp OnePoint.continuous_coe.continuousOn hmaps) z hz)
      exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => F (pt w))
        (N4_5.continuousAt_value (hSne z hz)) h1
    have hGi : InjOn G S := by
      intro z hz w hw hzw
      have h1 : F (pt z) = F (pt w) := by
        rw [← N17_2Chart.pt_value (hSne z hz), ← N17_2Chart.pt_value (hSne w hw)]
        exact congrArg pt hzw
      exact OnePoint.coe_injective (hinj (hmaps z hz) (hmaps w hw) h1)
    have hGd : DifferentiableOn ℂ G QuantumZipper.H := fun z hz =>
      (hF.1.1.1.2.2.2.2 z (N17_2Chart.mem_half.2 hz)
        (N17_2Chart.chart_ne_pole hU hF hz)).differentiableWithinAt
    have hGH : MapsTo G QuantumZipper.H QuantumZipper.H := by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := hF.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hz)
      have h1 : G z = w := by
        show value (F (pt z)) = w
        rw [← hwz]; rfl
      rw [h1]
      exact region_im_pos hw
    have hGr : ∀ t ∈ I, (G t).im = 0 := by
      intro t ht'
      have h1 : |g t| < δ₀ := by
        have h2 : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_lt]; exact ht'
        have h3 := hgδ h2
        rwa [hg0, Real.dist_eq, sub_zero] at h3
      have h4 : G t = base p ρ (g t) := by
        show value (F (pt (t : ℂ))) = _
        rw [hFg]; rfl
      rw [h4, base_im, h0 _ h1]
    obtain ⟨a, ha, hlim⟩ := N4_5.exists_lift_calibrated hGd hGH (isOpen_Ioo (a := -δ) (b := δ))
      isPreconnected_Ioo hGc hGi hGr
    set t₁ : ℝ := -(δ / 2) with ht₁
    set t₂ : ℝ := δ / 2 with ht₂
    have h12 : t₁ < t₂ := by rw [ht₁, ht₂]; linarith
    have hKI : Icc t₁ t₂ ⊆ I := fun x hx =>
      ⟨lt_of_lt_of_le (by rw [ht₁]; linarith) hx.1, lt_of_le_of_lt hx.2 (by rw [ht₂]; linarith)⟩
    have hev : ∀ᶠ y : ℝ in 𝓝 0, ∀ x ∈ Icc t₁ t₂, 0 < y → |a ((x : ℂ) + y * Complex.I)| < 1 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
      have h1 := (hlim x (hKI hx)).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      rw [eventually_nhdsWithin_iff] at h1
      have h2 : Tendsto (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I) (𝓝 (0, x))
          (𝓝 (x : ℂ)) := by
        have h3 : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I) := by fun_prop
        have h4 := h3.tendsto (0, x)
        simpa using h4
      filter_upwards [h2.eventually h1] with q hq hq0
      have h5 := hq (show (q.2 : ℂ) + q.1 * Complex.I ∈ QuantumZipper.H by
        show 0 < ((q.2 : ℂ) + q.1 * Complex.I).im
        simpa using hq0)
      simpa [Real.dist_eq] using h5
    have hmono : ∀ᶠ y : ℝ in 𝓝[>] 0,
        (G ((t₁ : ℂ) + y * Complex.I)).re ≤ (G ((t₂ : ℂ) + y * Complex.I)).re := by
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hy0
      have hyH : ∀ x : ℝ, (x : ℂ) + y * Complex.I ∈ QuantumZipper.H := fun x => by
        show 0 < ((x : ℂ) + y * Complex.I).im
        simpa using hy0
      have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (G ((x : ℂ) + y * Complex.I)).re)
          (deriv G ((x : ℂ) + y * Complex.I)).re x := by
        intro x
        have h1 : HasDerivAt G (deriv G ((x : ℂ) + y * Complex.I)) ((x : ℂ) + y * Complex.I) :=
          (hGd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hyH x))).hasDerivAt
        have h2 : HasDerivAt (fun w : ℂ => G (w + y * Complex.I))
            (deriv G ((x : ℂ) + y * Complex.I)) (x : ℂ) := h1.comp_add_const _ _
        exact h2.real_of_complex
      have hm : MonotoneOn (fun x : ℝ => (G ((x : ℂ) + y * Complex.I)).re) (Icc t₁ t₂) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂)
          (fun x _ => (hder x).continuousAt.continuousWithinAt)
          (fun x _ => (hder x).hasDerivWithinAt) fun x hx => ?_
        have h1 := hy x (interior_subset hx) hy0
        have h2 := (ha.2 _ (hyH x)).2
        rw [h2]
        simp only [cis, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        refine mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_mem_Icc ?_)
        have h3 := abs_lt.1 h1
        have h4 := Real.pi_gt_three
        exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
      exact hm (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le) h12.le
    have hlimG : ∀ t ∈ Icc t₁ t₂,
        Tendsto (fun y : ℝ => (G ((t : ℂ) + y * Complex.I)).re) (𝓝[>] 0) (𝓝 (g t)) := by
      intro t ht'
      have htS : (t : ℂ) ∈ S := Or.inr ⟨t, hKI ht', rfl⟩
      have h1 : Tendsto (fun y : ℝ => (t : ℂ) + y * Complex.I) (𝓝[>] 0) (𝓝[S] (t : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h3 : Continuous (fun y : ℝ => (t : ℂ) + y * Complex.I) := by fun_prop
          have h4 := h3.tendsto 0
          simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
          exact h4.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          refine Or.inl ?_
          show 0 < ((t : ℂ) + y * Complex.I).im
          simpa using hy
      exact (Complex.continuous_re.tendsto _).comp ((hGc _ htS).tendsto.comp h1)
    have hle : g t₁ ≤ g t₂ :=
      le_of_tendsto_of_tendsto (hlimG t₁ (left_mem_Icc.2 h12.le))
        (hlimG t₂ (right_mem_Icc.2 h12.le)) hmono
    exact absurd (hanti h12) (not_lt.2 hle)
  have hbm : base p ρ (mark p ρ) = (mark p ρ : ℂ) := by simp [base, ht_mark h.1]
  obtain ⟨t, htpos, hgt⟩ : ∃ t : ℝ, 0 < t ∧ g t = mark p ρ := by
    have h1 : pt (base p ρ (mark p ρ)) ∈ F '' (closure half \ half) := by
      rw [hbd]; exact Or.inl ⟨_, ⟨_, rfl⟩, rfl⟩
    obtain ⟨b, hb, hFb⟩ := h1
    induction b using OnePoint.rec with
    | infty =>
        rw [show (OnePoint.infty : Sph) = pole from rfl, hFp] at hFb
        exact (OnePoint.infty_ne_coe _ hFb).elim
    | coe w =>
        have h2 : 0 ≤ w.im := N1_1.mem_closure_half hb.1
        have h3 : ¬ 0 < w.im := fun h3 => hb.2 (N17_2Chart.mem_half.2 h3)
        have h4 : (w.re : ℂ) = w :=
          Complex.ext (by simp) (by simp; linarith [not_lt.1 h3])
        have h5 : g w.re = mark p ρ := by
          have h6 : F (pt (w.re : ℂ)) = pt (base p ρ (mark p ρ)) := by rw [h4]; exact hFb
          simp only [hg, h6]
          show (base p ρ (mark p ρ)).re = _
          rw [base_re]
        refine ⟨w.re, hgm.lt_iff_lt.1 ?_, h5⟩
        rw [hg0, h5]; exact mark_pos
  refine ⟨PocketExist.dilChart F t, PocketExist.stripChart_dil hF htpos, ?_⟩
  rw [PocketExist.dilChart_of (N4_5.pt_mem_closure_half (by simp)), PocketExist.dilation_pt,
    mul_one, hFg, hgt, hbm]

/-! ### The core map -/

theorem isCore_congr {p ρ : Fin 2 → ℝ} {f g : SphereMap} (hf : IsCore p ρ f)
    (h : EqOn g f (closure half)) : IsCore p ρ g := by
  obtain ⟨⟨⟨⟨⟨hRh, hRU, hbij, hcont, hdiff⟩, hcl⟩, hx, hy⟩, hinj⟩, h1⟩ := hf
  have hh : EqOn g f half := h.mono subset_closure
  refine ⟨⟨⟨⟨⟨hRh, hRU, hbij.congr hh.symm, hcont.congr hh, ?_⟩, hcl.congr h⟩,
    (h N17_2Chart.pt_zero_mem).trans hx, (h N17_2Chart.pole_mem).trans hy⟩, ?_⟩,
    (h (N4_5.pt_mem_closure_half (by simp))).trans h1⟩
  · intro z hz hne
    rw [hh hz] at hne
    refine (hdiff z hz hne).congr_of_eventuallyEq ?_
    have hz' : 0 < z.im := N17_2Chart.mem_half.1 hz
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz'] with w hw
    show value (g (pt w)) = value (f (pt w))
    rw [hh (N17_2Chart.mem_half.2 hw)]
  · exact fun a ha b hb hab => hinj ha hb (by rwa [h ha, h hb] at hab)

theorem isCore_core {p ρ : Fin 2 → ℝ} (h : Apart p ρ) : IsCore p ρ (core p ρ) := by
  have hex := exists_isCore h
  refine isCore_congr (Classical.choose_spec hex) fun q hq => ?_
  unfold core
  rw [dite_eq_left ⟨h, hq, hex⟩]

theorem core_unique {p ρ : Fin 2 → ℝ} (h : Apart p ρ) {f : SphereMap} (hf : IsCore p ρ f) :
    EqOn f (core p ρ) (closure half) := by
  have hg := isCore_core h
  have hU : pole ∉ pt '' region p ρ := by
    rintro ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique hU hf.1 hg.1
  have h1 : pt (1 : ℂ) ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  have h2 := he h1
  rw [hf.2, Function.comp_apply, PocketExist.dilation_pt, mul_one, ← hg.2] at h2
  have ha1 : (1 : ℂ) = (a : ℂ) :=
    OnePoint.coe_injective (hg.1.2 h1 (N4_5.pt_mem_closure_half (by simp)) h2)
  have ha2 : a = 1 := by exact_mod_cast ha1.symm
  intro q hq
  rw [he hq, Function.comp_apply, ha2]
  congr 1
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
      show dilation 1 (pt w) = pt w
      rw [PocketExist.dilation_pt]; simp

end IGBlueprint.Lib.N11_4TwoCore

#print axioms IGBlueprint.Lib.N11_4TwoCore.isCore_core
#print axioms IGBlueprint.Lib.N11_4TwoCore.core_unique
