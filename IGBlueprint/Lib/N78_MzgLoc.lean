import IGBlueprint.Lib.N78_MvaTrf
import IGBlueprint.Lib.N78_MvaBrg
import IGBlueprint.Lib.N78_MvaCls
import IGBlueprint.Lib.N78_MvcTxt
import IGBlueprint.Lib.N78_MvqWin
import IGBlueprint.Lib.N78_MvqLft
import IGBlueprint.Lib.N27_1CorridorFit

/-!
# Node 78.1, `LineStep`, 2: a run along a simple line, seen in small half discs

`off_near`: near an inner point of a run along the simple line `X` the chart has no points of `X`. So a small half disc there is a chart in the complement of both removed sets,
and the chart of the line alone sees the same run (`exists_twin`). `local_val`: the value near the point. `run_val`: one integer along the run.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva
open IGBlueprint.Lib.N78_Mco (Attached)
open IGBlueprint.Lib.N78_Mvc (OnWide WideFwd WideBwd WideSides)

variable {φ : ℂ → ℂ} {a : ℂ → ℝ} {s t : ℝ} {X : Curve} {τ : ℝ → ℝ}

theorem lim_at (hc : ContinuousOn φ (H ∪ bar s t)) {x : ℝ} (hx : x ∈ Ioo s t) : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (φ x)) :=
  (hc x (.inr ⟨x, hx, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)

/-- The boundary points of a univalent map are not in its image. -/
theorem off_image (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hc : ContinuousOn φ (H ∪ bar s t)) {x : ℝ} (hx : x ∈ Ioo s t) : φ (x : ℂ) ∉ φ '' H := by
  rintro ⟨w, hw, e⟩
  have hw0 : 0 < w.im := hw
  have hsub : ball w (w.im / 2) ⊆ {u : ℂ | w.im / 2 < u.im} := fun u hu => by
    have h1 : |(u - w).im| ≤ ‖u - w‖ := Complex.abs_im_le_norm _
    rw [mem_ball, dist_eq_norm] at hu
    rw [Complex.sub_im] at h1
    have h2 := neg_abs_le (u.im - w.im)
    show w.im / 2 < u.im
    linarith
  have hBH : ball w (w.im / 2) ⊆ H := fun u hu => (half_pos hw0).trans (hsub hu)
  have ho : IsOpen (φ '' ball w (w.im / 2)) := SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (hd.mono hBH) (hi.mono hBH)
  have h1 := (lim_at hc hx).eventually (ho.mem_nhds (e ▸ mem_image_of_mem φ (mem_ball_self (half_pos hw0))))
  have h2 : ∀ᶠ u : ℂ in 𝓝[H] (x : ℂ), u.im < w.im / 2 :=
    nhdsWithin_le_nhds ((Complex.continuous_im.tendsto (x : ℂ)).eventually (gt_mem_nhds (by rw [Complex.ofReal_im]; exact half_pos hw0)))
  have := bot_real x
  obtain ⟨u, ⟨v, hv, h3⟩, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  rw [hi (hBH hv) h5 h3] at hv
  exact lt_asymm h4 (hsub hv)

/-- The times of a run fill a neighbourhood. -/
theorem times_nhds (hτc : ContinuousOn τ (Ioo s t)) (hm : StrictMonoOn τ (Ioo s t) ∨ StrictAntiOn τ (Ioo s t)) {x₀ : ℝ} (hx : x₀ ∈ Ioo s t) :
    τ '' Ioo s t ∈ 𝓝 (τ x₀) := by
  obtain ⟨x₁, h1, h2⟩ := exists_between hx.1
  obtain ⟨x₂, h3, h4⟩ := exists_between hx.2
  have m1 : x₁ ∈ Ioo s t := ⟨h1, h2.trans hx.2⟩
  have m2 : x₂ ∈ Ioo s t := ⟨hx.1.trans h3, h4⟩
  have hI : Icc x₁ x₂ ⊆ Ioo s t := fun y hy => ⟨h1.trans_le hy.1, hy.2.trans_lt h4⟩
  have hI' := image_mono (f := τ) (Ioo_subset_Icc_self.trans hI)
  rcases hm with hm | hm
  · exact mem_of_superset (Ioo_mem_nhds (hm m1 hx h2) (hm hx m2 h3)) ((intermediate_value_Ioo (h2.trans h3).le (hτc.mono hI)).trans hI')
  · exact mem_of_superset (Ioo_mem_nhds (hm hx m2 h3) (hm m1 hx h2)) ((intermediate_value_Ioo' (h2.trans h3).le (hτc.mono hI)).trans hI')

/-- **Near a run along a simple line the chart has no points of the line.** -/
theorem off_near (hX : X.Simple) (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hc : ContinuousOn φ (H ∪ bar s t)) (h : OnWide φ X τ s t)
    (hm : StrictMonoOn τ (Ioo s t) ∨ StrictAntiOn τ (Ioo s t)) {x₀ : ℝ} (hx : x₀ ∈ Ioo s t) :
    ∃ r > 0, ∀ u ∈ H ∩ ball (x₀ : ℂ) r, φ u ∉ X.finiteTrace := by
  have hrun := N17_2Window.continuous_run X
  set K : Set ℝ := Icc 0 1 \ interior (τ '' Ioo s t) with hK
  have hKc : IsClosed (X.run '' K) := ((isCompact_Icc.diff isOpen_interior).image hrun).isClosed
  have hx0 : pt (φ x₀) ∉ X.run '' K := by
    rintro ⟨v, hv, e⟩
    have h1 := hX hv.1 (h.2 x₀ hx).1 (e.trans (h.2 x₀ hx).2)
    exact hv.2 (h1 ▸ mem_interior_iff_mem_nhds.2 (times_nhds h.1 hm hx))
  have h1 : ∀ᶠ u in 𝓝[H] (x₀ : ℂ), pt (φ u) ∉ X.run '' K :=
    ((OnePoint.continuous_coe.tendsto _).comp (lim_at hc hx)).eventually (hKc.isOpen_compl.mem_nhds hx0)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨r, hr, fun u hu huX => ?_⟩
  obtain ⟨v, hv, e⟩ := huX
  have h2 : v ∈ τ '' Ioo s t := by
    by_contra h3
    exact hB ⟨hu.2, hu.1⟩ ⟨v, ⟨hv, fun h4 => h3 (interior_subset h4)⟩, e⟩
  obtain ⟨y, hy, rfl⟩ := h2
  have h3 : φ (y : ℂ) = φ u := OnePoint.coe_injective ((h.2 y hy).2.trans e)
  exact off_image hd hi hc hy ⟨u, hu.1, h3.symm⟩

/-- A run which may touch the walls, seen from the chart of the smaller set. -/
theorem wide_line {q : ℝ} {S : Set ℂ} {g g' : ℂ → ℝ} {ψ : ℂ → ℂ} {b : ℂ → ℝ} {m : ℝ → ℝ} {s₁ t₁ : ℝ} (M : Moved q S g g' φ a s₁ t₁ ψ b m) (hst : s₁ < t₁)
    (h : OnWide φ X τ s₁ t₁) : ∃ τ', OnWide ψ X τ' (m s₁) (m t₁) ∧ (StrictMonoOn τ (Ioo s₁ t₁) → StrictMonoOn τ' (Ioo (m s₁) (m t₁))) ∧
      (StrictAntiOn τ (Ioo s₁ t₁) → StrictAntiOn τ' (Ioo (m s₁) (m t₁))) := by
  obtain ⟨ζ, z1, z2, z3⟩ := M.inv le_rfl hst le_rfl
  have hm : MapsTo ζ (Ioo (m s₁) (m t₁)) (Ioo s₁ t₁) := fun y hy => (z3 y hy).1
  refine ⟨τ ∘ ζ, ⟨h.1.comp z1 hm, fun y hy => ?_⟩, fun h' => h'.comp z2 hm, fun h' => h'.comp_strictMonoOn z2 hm⟩
  have h1 := M.same (ζ y) (hm hy)
  rw [(z3 y hy).2] at h1
  rw [h1]
  exact h.2 _ (hm hy)

/-- The densities `g` and `gX` have the same boundary values in all univalent maps into `B` which send an interval to the walls or to points of both sets `R` and `S`. -/
def SameAt (B R S : Set ℂ) (g gX : ℂ → ℝ) : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f H → InjOn f H → MapsTo f H B → ∀ s t : ℝ, ContinuousOn f (H ∪ bar s t) →
  (∀ x ∈ Ioo s t, f (x : ℂ) ∈ S) → (∀ x ∈ Ioo s t, f (x : ℂ) ∈ R ∨ (f (x : ℂ)).im = 0) → ∀ x ∈ Ioo s t, Tendsto (fun u => g (f u) - gX (f u)) (𝓝[H] (x : ℂ)) (𝓝 0)

/-- **The value near one point of the run.** `V` is the value at the side of the line in its own chart. -/
theorem local_val {q : ℝ} {R : Set ℂ} {g gX : ℂ → ℝ} (hX : X.Simple) (hA : Attached X.finiteTrace) (hR : IsOpen (H \ R))
    (hsame : SameAt (H \ (R ∪ X.finiteTrace)) R X.finiteTrace g gX) (hch : IsChart R φ a) (hc : ContinuousOn φ (H ∪ bar s t)) (h : OnWide φ X τ s t)
    (hm : StrictMonoOn τ (Ioo s t) ∨ StrictAntiOn τ (Ioo s t)) {V : ℝ}
    (hV : ∀ ψ b, IsChart X.finiteTrace ψ b → ∀ s' t' : ℝ, s' < t' → ContinuousOn ψ (H ∪ bar s' t') → ∀ τ', OnWide ψ X τ' s' t' →
      (StrictMonoOn τ (Ioo s t) → StrictMonoOn τ' (Ioo s' t')) → (StrictAntiOn τ (Ioo s t) → StrictAntiOn τ' (Ioo s' t')) →
        ∃ k : ℤ, HasVal q gX ψ b s' t' (V - 2 * π * chi q * (k : ℝ))) {x₀ : ℝ} (hx : x₀ ∈ Ioo s t) :
    ∃ s₁ t₁ : ℝ, x₀ ∈ Ioo s₁ t₁ ∧ s ≤ s₁ ∧ t₁ ≤ t ∧ ∃ k : ℤ, HasVal q g φ a s₁ t₁ (V - 2 * π * chi q * (k : ℝ)) := by
  obtain ⟨z₀, hz₀, hd, hi, him, la⟩ := hch
  have hHo := QuantumZipper.isOpen_H
  have hφR : MapsTo φ H (H \ R) := fun u hu => connectedComponentIn_subset _ _ (him ▸ mem_image_of_mem φ hu)
  obtain ⟨r₀, hr₀, hoff⟩ := off_near hX hd hi hc h hm hx
  set ρ := min r₀ (min (x₀ - s) (t - x₀)) with hρd
  have hρ : 0 < ρ := lt_min hr₀ (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
  have hρ1 : ρ ≤ r₀ := min_le_left _ _
  have hρ2 : ρ ≤ x₀ - s := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ t - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e, ed, ei, em, ec, m, m1, m2, m3, m4⟩ := N78_Mvq.exists_window x₀ hρ
  have emH : MapsTo e H H := fun u hu => (em hu).1
  have hmst : ∀ x ∈ Ioo (0 : ℝ) 2, m x ∈ Ioo s t := fun x hx' => ⟨by linarith [(m4 x hx').2.1], by linarith [(m4 x hx').2.2]⟩
  -- the small chart
  set f : ℂ → ℂ := φ ∘ e with hf
  have fd : DifferentiableOn ℂ f H := hd.comp ed emH
  have fi : InjOn f H := hi.comp ei emH
  have fr : ∀ x ∈ Ioo (0 : ℝ) 2, f (x : ℂ) = φ ((m x : ℝ) : ℂ) := fun x hx' => by rw [hf, Function.comp_apply, (m4 x hx').1]
  have fc : ContinuousOn f (H ∪ bar 0 2) := hc.comp ec (by
    rintro u (hu | ⟨x, hx', rfl⟩)
    · exact .inl (emH hu)
    · exact .inr ⟨m x, hmst x hx', (m4 x hx').1.symm⟩)
  have fB : MapsTo f H (H \ (R ∪ X.finiteTrace)) := fun u hu => by
    have h1 := hφR (emH hu)
    exact ⟨h1.1, fun h2 => h2.elim h1.2 (hoff _ ⟨emH hu, ball_subset_ball hρ1 (em hu).2⟩)⟩
  have fw : OnWide f X (τ ∘ m) 0 2 := ⟨h.1.comp m2 hmst, fun x hx' => by rw [fr x hx']; exact h.2 _ (hmst x hx')⟩
  have fS : ∀ x ∈ Ioo (0 : ℝ) 2, f (x : ℂ) ∈ X.finiteTrace := fun x hx' => ⟨_, (fw.2 x hx').1, (fw.2 x hx').2.symm⟩
  have hin : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ R ∨ (φ (x : ℂ)).im = 0 := fun x hx' => by
    by_contra hcon
    push Not at hcon
    have hcl : φ (x : ℂ) ∈ closure H := by
      have := bot_real x
      exact mem_closure_of_tendsto (lim_at hc hx') (by filter_upwards [self_mem_nhdsWithin] with u hu using (hφR hu).1)
    have hH : φ (x : ℂ) ∈ H := by
      have h1 : 0 ≤ (φ (x : ℂ)).im := by
        have h2 : φ (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := hcl
        rwa [Complex.closure_setOfPred_lt_im] at h2
      exact lt_of_le_of_ne h1 (Ne.symm hcon.2)
    have hD : IsOpen (connectedComponentIn (H \ R) (φ x)) := hR.connectedComponentIn
    have := bot_real x
    obtain ⟨u, hu1, hu2⟩ := (((lim_at hc hx').eventually (hD.mem_nhds (mem_connectedComponentIn ⟨hH, hcon.1⟩))).and self_mem_nhdsWithin).exists
    have h3 : φ u ∈ connectedComponentIn (H \ R) z₀ := him ▸ mem_image_of_mem φ hu2
    have h4 : connectedComponentIn (H \ R) z₀ = connectedComponentIn (H \ R) (φ x) := (connectedComponentIn_eq h3).trans (connectedComponentIn_eq hu1).symm
    exact off_image hd hi hc hx' (by rw [him, h4]; exact mem_connectedComponentIn ⟨hH, hcon.1⟩)
  -- its argument
  obtain ⟨C, hC⟩ := N27_1.exists_lift_H ed ei
  have lb := N78_Mvq.lift_comp ed emH hd (fun u _ => rfl) la hC
  obtain ⟨n, m', -, -, w3, w4, Θ, w5⟩ := N78_Mvq.wall_lift ed emH ei hC (s := 0) (t := 2) two_pos fun x hx' => by
    have h1 := (Complex.continuous_im.tendsto _).comp (lim_at ec hx')
    rw [(m4 x hx').1, Complex.ofReal_im] at h1
    exact h1
  have hmm : ∀ x ∈ Ioo (0 : ℝ) 2, m' x = m x := fun x hx' => by
    have := bot_real x
    have h1 := tendsto_nhds_unique ((w3 x hx').mono_right nhdsWithin_le_nhds) (lim_at ec hx')
    rw [(m4 x hx').1] at h1
    exact_mod_cast h1
  -- a chart of the complement of its image
  have hTo : H \ (f '' H)ᶜ = f '' H := by
    rw [sdiff_compl]; exact inter_eq_right.2 (by rintro _ ⟨u, hu, rfl⟩; exact (fB hu).1)
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hconn : IsPreconnected (f '' H) := (convex_halfSpace_im_gt 0).isPreconnected.image _ fd.continuousOn
  have fch : IsChart (f '' H)ᶜ f fun u => a (e u) + C u := by
    refine ⟨f Complex.I, by rw [hTo]; exact mem_image_of_mem f hI, fd, fi, ?_, lb⟩
    rw [hTo]
    exact (hconn.connectedComponentIn (mem_image_of_mem f hI)).symm
  have hSo : IsOpen (H \ X.finiteTrace) := hHo.sdiff (ChartChoice.isClosed_finiteTrace _)
  have hST : X.finiteTrace ⊆ (f '' H)ᶜ := fun z hz ⟨u, hu, h1⟩ => (fB hu).2 (.inr (h1 ▸ hz))
  obtain ⟨ψ, b, mm, μ, tw⟩ := exists_twin hSo hA hST fch fc (fun x hx' => .inl (fS x hx')) (s₁ := 1 / 2) (t₁ := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hsub : Ioo (1 / 2 : ℝ) (3 / 2) ⊆ Ioo 0 2 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have M := tw.moved (q := q) (g := gX) (g' := g) fun x hx' => hsame f fd fi fB 0 2 fc fS (fun x hx' => by rw [fr x hx']; exact hin _ (hmst x hx')) x (hsub hx')
  obtain ⟨τ', w1, w2, w2'⟩ := wide_line M (by norm_num) ⟨fw.1.mono hsub, fun x hx' => fw.2 x (hsub hx')⟩
  obtain ⟨k, hk⟩ := hV ψ b M.chart _ _ (M.lt le_rfl (by norm_num) le_rfl) M.bank τ' w1 (fun hh => w2 ((hh.comp m1 hmst).mono hsub))
    fun hh => w2' ((hh.comp_strictMonoOn m1 hmst).mono hsub)
  have hv := M.hasVal le_rfl le_rfl hk
  -- back to the first chart
  have i1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  have i2 : (3 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  have i0 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  refine ⟨m (1 / 2), m (3 / 2), ⟨m3 ▸ m1 i1 i0 (by norm_num), m3 ▸ m1 i0 i2 (by norm_num)⟩, (hmst _ i1).1.le, (hmst _ i2).2.le, k - n, fun y hy => ?_⟩
  obtain ⟨x, hx1, rfl⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (m2.mono fun z hz => ⟨i1.1.trans_le hz.1, hz.2.trans_lt i2.2⟩) hy
  obtain ⟨c1, c2⟩ := w5 x (hsub hx1)
  rw [hmm x (hsub hx1)] at c1 c2
  have h1 := (hv x hx1).add ((w4 x (hsub hx1)).const_mul (chi q))
  have h2 := h1.comp c1
  have e1 : V - 2 * π * chi q * (k : ℝ) + chi q * (2 * π * (n : ℝ)) = V - 2 * π * chi q * ((k - n : ℤ) : ℝ) := by push_cast; ring
  rw [e1] at h2
  refine h2.congr' ?_
  filter_upwards [c2] with u hu
  show g (φ (e (Θ u))) - chi q * (a (e (Θ u)) + C (Θ u)) + chi q * C (Θ u) = g (φ u) - chi q * a u
  rw [hu]; ring

/-- One integer near each point is one integer for the interval. -/
theorem one_int {q : ℝ} {g : ℂ → ℝ} {A : ℤ → ℝ} (hA : ∀ k k' : ℤ, A k = A k' → k = k') (hst : s < t)
    (h : ∀ x ∈ Ioo s t, ∃ s₁ t₁ : ℝ, x ∈ Ioo s₁ t₁ ∧ s ≤ s₁ ∧ t₁ ≤ t ∧ ∃ k : ℤ, HasVal q g φ a s₁ t₁ (A k)) : ∃ k : ℤ, HasVal q g φ a s t (A k) := by
  have h1 : ∀ x : ℝ, ∃ k : ℤ, x ∈ Ioo s t → Tendsto (fun u => g (φ u) - chi q * a u) (𝓝[H] (x : ℂ)) (𝓝 (A k)) := fun x => by
    by_cases hx : x ∈ Ioo s t
    · obtain ⟨s₁, t₁, h1, -, -, k, hk⟩ := h x hx; exact ⟨k, fun _ => hk x h1⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose κ hκ using h1
  have hc : ContinuousOn κ (Ioo s t) := fun x hx => by
    obtain ⟨s₁, t₁, h1, h2, h3, k, hk⟩ := h x hx
    have h4 : κ =ᶠ[𝓝 x] fun _ => k := by
      filter_upwards [Ioo_mem_nhds h1.1 h1.2] with y hy
      exact int_uniq hA _ _ (hκ y ⟨h2.trans_lt hy.1, hy.2.trans_le h3⟩) (hk y hy)
    exact (continuousAt_const.congr h4.symm).continuousWithinAt
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 hst
  exact ⟨κ y, fun x hx => by rw [← isPreconnected_Ioo.constant hc hx hy]; exact hκ x hx⟩

/-- **The values along a run.** -/
theorem run_val {q : ℝ} (hq : chi q ≠ 0) {R : Set ℂ} {g gX : ℂ → ℝ} (hX : X.Simple) (hA : Attached X.finiteTrace) (hR : IsOpen (H \ R))
    (hsame : SameAt (H \ (R ∪ X.finiteTrace)) R X.finiteTrace g gX) 
    (hW : ∀ ψ b, IsChart X.finiteTrace ψ b → ∀ s' t' : ℝ, s' < t' → ContinuousOn ψ (H ∪ bar s' t') →
      (WideFwd ψ X s' t' → ∃ k : ℤ, HasVal q gX ψ b s' t' (-lam q - 2 * π * chi q * (k : ℝ))) ∧
      (WideBwd ψ X s' t' → ∃ k : ℤ, HasVal q gX ψ b s' t' (lam q - 2 * π * chi q * (k : ℝ))))
    (hch : IsChart R φ a) (hst : s < t)
    (hc : ContinuousOn φ (H ∪ bar s t)) (h : OnWide φ X τ s t) :
    (StrictMonoOn τ (Ioo s t) → ∃ k : ℤ, HasVal q g φ a s t (-lam q - 2 * π * chi q * (k : ℝ))) ∧
    (StrictAntiOn τ (Ioo s t) → ∃ k : ℤ, HasVal q g φ a s t (lam q - 2 * π * chi q * (k : ℝ))) :=
  ⟨fun hm => one_int (A := fun k => -lam q - 2 * π * chi q * (k : ℝ)) (inj_sub hq _) hst fun _ hx =>
      local_val hX hA hR hsame hch hc h (.inl hm) (fun ψ b hψ s' t' hst' hc' τ' h' h1 _ => (hW ψ b hψ s' t' hst' hc').1 ⟨τ', h', h1 hm⟩) hx,
    fun hm => one_int (A := fun k => lam q - 2 * π * chi q * (k : ℝ)) (inj_sub hq _) hst fun _ hx =>
      local_val hX hA hR hsame hch hc h (.inr hm) (fun ψ b hψ s' t' hst' hc' τ' h' _ h2 => (hW ψ b hψ s' t' hst' hc').2 ⟨τ', h', h2 hm⟩) hx⟩

end IGBlueprint.Lib.N78_Mzg
