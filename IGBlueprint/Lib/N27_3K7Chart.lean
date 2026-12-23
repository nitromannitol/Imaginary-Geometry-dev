import IGBlueprint.Lib.N27_3K7Def
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N27_3K2Gen
import IGBlueprint.Lib.N27_3K1Own
import IGBlueprint.Lib.N27_3FinNew

/-!
# Node 27.3, piece K7: one chart at the common tip of two pasts

`common_chart`: if two stopped rays have the same new tip in a disc in which their pasts agree, then one conformal
map of the half-plane onto the component of the cut disc at the tip is anchored at the origin over both tips.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N24_3Fin (F E Hull hull_trace)
open IGBlueprint.Lib.N27_1Fin (FlatAt)
open IGBlueprint.Lib.N30_2Fin (cell isOpen_cell isSimplyConnected_cell cell_subset)
open IGBlueprint.Lib.N27_3K1 (rcd_geo rcd_trace bank_ext)

/-- The record of a ray at the time `τ`. -/
def rcd (e : PlaneRay) (τ : ℝ) : Rcd := (τ, e.absolute τ)

theorem hul_eq (z : ℂ) (e : PlaneRay) (τ : ℝ) : hul z (rcd e τ) = (fun w => w + z) '' e.trace τ := by
  show (fun w => w + z) '' (e.absolute τ).trace τ = _
  rw [rcd_trace]

theorem bank_eq (z : ℂ) (e : PlaneRay) (τ : ℝ) (u : ℂ) :
    N27_3Fin.bank z (rcd e τ) u = F (e.trace τ) (E (u - (e.U τ : ℂ))) + z := by
  have h : (e.absolute τ).U τ = e.U τ := by show e.U (min τ τ) = _; rw [min_self]
  show F ((e.absolute τ).trace τ) (E (u - ((e.absolute τ).U τ : ℂ))) + z = _
  rw [rcd_trace, h]

theorem tip_eq (z : ℂ) (e : PlaneRay) (τ : ℝ) : tipOf z (rcd e τ) = crv z e τ := by
  show e.η (min τ τ) + z = _
  rw [min_self]; rfl

/-- The disk map of the component of a cut disc. -/
theorem exists_disk {K : Set ℂ} (hK : IsClosed K) (hKc : IsPreconnected K) {c : ℂ} {ρ : ℝ}
    (hout : ¬ K ⊆ ball c ρ) {q : ℂ} (hq : q ∈ ball c ρ \ K) :
    ∃ F φ : ℂ → ℂ, DiskMap (cell c ρ q K) F φ ∧ BijOn F (ball 0 1) (cell c ρ q K) := by
  have h1 : IsConnected (cell c ρ q K) := isConnected_connectedComponentIn_iff.2 hq
  have hne : cell c ρ q K ≠ univ := fun h => hout fun z hz =>
    absurd hz ((cell_subset c ρ q K (h ▸ mem_univ z)).2)
  obtain ⟨F, hF, -, -⟩ := InteractingSLE.exists_measurable_normalizedRiemannMap (Ω := Unit)
    (U := fun _ => cell c ρ q K) (a := q) (fun _ => isOpen_cell hK) (fun _ => h1)
    (fun _ => isSimplyConnected_cell hK hKc hout hq) (fun _ => hne) (fun _ => mem_connectedComponentIn hq)
    (fun _ _ => MeasurableSet.of_discrete)
  obtain ⟨⟨f1, f2⟩, -⟩ := hF ()
  exact ⟨F (), Function.invFunOn (F ()) (ball 0 1), diskMap_of (isOpen_cell hK) f1 f2
    (fun w hw => f2.injOn.leftInvOn_invFunOn hw), f2⟩

section One

variable {e : PlaneRay} {T τ : ℝ} (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) (z : ℂ)

include hg hτ

theorem bank_off {u : ℂ} (hu : u ∈ H) : N27_3Fin.bank z (rcd e τ) u ∉ hul z (rcd e τ) := by
  rintro ⟨w, hw, he⟩
  have h1 := bank_ext (z := z) (r := rcd e τ) (rcd_geo hg hτ) hu
  refine Hull.ext_disjoint h1 ?_
  rw [← he]; simpa using hw

theorem bank_near : Tendsto (N27_3Fin.bank z (rcd e τ)) (𝓝[H] 0) (𝓝 (crv z e τ)) := by
  have h1 := N27_3K2.bank_tendsto (z := z) (r := rcd e τ) (rcd_geo hg hτ) 0
  rwa [N27_3K2.bank_tip (rcd_geo hg hτ), tip_eq, Complex.ofReal_zero] at h1

theorem bank_small {s : ℝ} (hs : 0 < s) :
    ∃ r > 0, MapsTo (N27_3Fin.bank z (rcd e τ)) (H ∩ ball 0 r) (ball (crv z e τ) s) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 (bank_near hg hτ z (ball_mem_nhds _ hs))
  exact ⟨r, hr, fun u hu => h ⟨hu.2, hu.1⟩⟩

include hN in
theorem bank_onto {r : ℝ} (hr : 0 < r) : ∃ s > 0, ∀ w ∈ ball (crv z e τ) s, w ∉ hul z (rcd e τ) →
    ∃ u ∈ H ∩ ball 0 r, N27_3Fin.bank z (rcd e τ) u = w := by
  obtain ⟨s, hs, h⟩ := hN.near_bank hg hτ hr
  refine ⟨s, hs, fun w hw hwK => ?_⟩
  obtain ⟨u, hu, he⟩ := h (w - z) (by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have : w - z - e.η τ = w - crv z e τ := by unfold crv; ring
    rwa [this]) fun h1 => hwK (by rw [hul_eq]; exact ⟨w - z, h1, by ring⟩)
  exact ⟨u, hu, by rw [bank_eq, he]; ring⟩

omit hτ hg in
/-- Another real point has another value. -/
theorem bank_other (hg : e.geometricTo T) (hτ : τ ≤ T) (hN : New e τ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    F (e.trace τ) (E ((x : ℂ) - (e.U τ : ℂ))) ≠ e.η τ := by
  intro h
  have hh := hull_trace hg hτ
  have h1 : E ((x : ℂ) - (e.U τ : ℂ)) = cis (x - e.U τ) := by rw [← N24_3Fin.E_ofReal]; congr 1; push_cast; ring
  have hn : ‖cis (x - e.U τ)‖ = 1 := N27_1Fin.norm_cis _
  have h2 := hh.mapOf_eq hn.le (fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn)
  rw [N24_3Fin.mapOf_trace hg hτ, ← h1, h, h1] at h2
  have h3 := hN.one _ (by simpa [circle] using hn) h2
  rw [N29_6Fin.cis_w] at h3
  unfold cis at h3
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have h4 : (x : ℝ) = n * (2 * π) := by
    have h5 := congrArg Complex.im hn'
    simp at h5
    linarith
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy n 0 with h5 | h5 | h5
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
    nlinarith [hx.1]
  · rw [h5] at h4; simp at h4; exact hx.1.ne' h4
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h5
    nlinarith [hx.2]

end One

/-- **One chart at the common tip.** -/
theorem common_chart {e : Fin 2 → PlaneRay} {T τ : Fin 2 → ℝ} {z : Fin 2 → ℂ} (hN : ∀ i, New (e i) (τ i))
    (hg : ∀ i, (e i).geometricTo (T i)) (hτ : ∀ i, τ i ≤ T i) {c : ℂ} {ρ : ℝ}
    (htip : crv (z 0) (e 0) (τ 0) = crv (z 1) (e 1) (τ 1)) (hmem : crv (z 0) (e 0) (τ 0) ∈ ball c ρ)
    (hz : ∀ i, z i ∉ ball c ρ)
    (hsame : hul (z 0) (rcd (e 0) (τ 0)) ∩ ball c ρ = hul (z 1) (rcd (e 1) (τ 1)) ∩ ball c ρ) :
    ∃ (ψ : ℂ → ℂ) (q : ℂ), DifferentiableOn ℂ ψ H ∧ BijOn ψ H (cell c ρ q (hul (z 0) (rcd (e 0) (τ 0)))) ∧
      (∀ i, MapsTo ψ H (hul (z i) (rcd (e i) (τ i)))ᶜ) ∧ (∀ i, Anchored ψ (z i) (rcd (e i) (τ i)) 0) ∧
      ∃ s > 0, ball (crv (z 0) (e 0) (τ 0)) s \ hul (z 0) (rcd (e 0) (τ 0)) ⊆ ψ '' H := by
  set K : Fin 2 → Set ℂ := fun i => hul (z i) (rcd (e i) (τ i)) with hK
  set b : Fin 2 → ℂ → ℂ := fun i => N27_3Fin.bank (z i) (rcd (e i) (τ i)) with hb
  set p := crv (z 0) (e 0) (τ 0) with hp
  have hgr : ∀ i, (rcd (e i) (τ i)).2.geometricTo (rcd (e i) (τ i)).1 := fun i => rcd_geo (hg i) (hτ i)
  have hKcl : ∀ i, IsClosed (K i) := fun i => N27_3K2.isClosed_hul (hgr i)
  have hKc : IsPreconnected (K 0) := by
    rw [hK]; beta_reduce; rw [hul_eq]
    exact (hull_trace (hg 0) (hτ 0)).conn.isPreconnected.image _ (by fun_prop)
  have hout : ¬ K 0 ⊆ ball c ρ := fun h => hz 0 (h ⟨0, (hull_trace (hgr 0) le_rfl).zero, by simp⟩)
  have hoff : ∀ i, ∀ u ∈ H, b i u ∉ K i := fun i u hu => bank_off (hg i) (hτ i) (z i) hu
  obtain ⟨s₀, hs₀, hs₀'⟩ := Metric.isOpen_iff.1 isOpen_ball p hmem
  -- the first bank fills the component
  obtain ⟨r₀', hr₀', hm₀'⟩ := bank_small (hg 0) (hτ 0) (z 0) hs₀
  set r₀ := min r₀' 1 with hr₀
  have hr0 : 0 < r₀ := lt_min hr₀' one_pos
  have hm₀ : MapsTo (b 0) (H ∩ ball 0 r₀) (ball c ρ \ K 0) := fun u hu =>
    ⟨hs₀' (hm₀' ⟨hu.1, ball_subset_ball (min_le_left _ _) hu.2⟩), hoff 0 u hu.1⟩
  set u₀ : ℂ := ((r₀ / 2 : ℝ) : ℂ) * Complex.I with hu₀
  have hu₀m : u₀ ∈ H ∩ ball 0 r₀ := by
    refine ⟨?_, ?_⟩
    · show 0 < (((r₀ / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using hr0
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
  set q := b 0 u₀ with hq
  set Ω := cell c ρ q (K 0) with hΩ
  have hΩs : Ω ⊆ ball c ρ \ K 0 := cell_subset _ _ _ _
  have hd₀ : Disjoint Ω (K 0) := disjoint_left.2 fun w hw => (hΩs hw).2
  have hd₁ : Disjoint Ω (K 1) := disjoint_left.2 fun w hw h1 => (hΩs hw).2 (by
    have : w ∈ K 1 ∩ ball c ρ := ⟨h1, (hΩs hw).1⟩
    rw [← hsame] at this; exact this.1)
  have hbc : ContinuousOn (b 0) (H ∩ ball 0 r₀) := by
    have h1 := (N27_3K2.bkChart_bank (z := z 0) (hgr 0) (Ω := (K 0)ᶜ) disjoint_compl_left hr0
      fun u hu => (hm₀ hu).2).diff.continuousOn
    rwa [Complex.ofReal_zero, min_eq_left (min_le_right _ _)] at h1
  have hbΩ : MapsTo (b 0) (H ∩ ball 0 r₀) Ω := by
    have h1 : IsPreconnected (b 0 '' (H ∩ ball 0 r₀)) :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _ hbc
    have h2 := h1.subset_connectedComponentIn ⟨u₀, hu₀m, rfl⟩ (image_subset_iff.2 hm₀)
    exact image_subset_iff.1 h2
  obtain ⟨s, hs, hon⟩ := bank_onto (hN 0) (hg 0) (hτ 0) (z 0) hr0
  have hnear : ball p s \ K 0 ⊆ Ω := by
    rintro w ⟨hw, hwK⟩
    obtain ⟨u, hu, rfl⟩ := hon w hw hwK
    exact hbΩ hu
  -- the second bank
  obtain ⟨r₁, hr₁, hm₁⟩ := bank_small (hg 1) (hτ 1) (z 1) (lt_min hs hs₀)
  rw [← htip] at hm₁
  have hb₁ : MapsTo (b 1) (H ∩ ball 0 r₁) Ω := fun u hu => by
    have h1 := hm₁ hu
    refine hnear ⟨ball_subset_ball (min_le_left _ _) h1, fun h2 => hoff 1 u hu.1 ?_⟩
    have : b 1 u ∈ K 0 ∩ ball c ρ := ⟨h2, hs₀' (ball_subset_ball (min_le_right _ _) h1)⟩
    rw [hsame] at this; exact this.1
  have B₀ : BkChart Ω (b 0) 0 (min r₀ 1) p := by
    have := N27_3K2.bkChart_bank (hgr 0) hd₀ hr0 hbΩ
    rwa [tip_eq] at this
  have B₁ : BkChart Ω (b 1) 0 (min r₁ 1) p := by
    have := N27_3K2.bkChart_bank (hgr 1) hd₁ hr₁ hb₁
    rwa [tip_eq, ← htip] at this
  rw [min_eq_left (min_le_right _ _)] at B₀
  have hqm : q ∈ ball c ρ \ K 0 := hm₀ hu₀m
  obtain ⟨Fd, φ, hD, hbij⟩ := exists_disk (hKcl 0) hKc hout hqm
  -- the dummy chart
  set x₁ := r₀ / 2 with hx₁
  have hx₁m : x₁ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith [min_le_right r₀' 1]⟩
  have hsub : ball (x₁ : ℂ) x₁ ⊆ ball ((0 : ℝ) : ℂ) r₀ := by
    refine ball_subset_ball' ?_
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, sub_zero, Real.norm_of_nonneg hx₁m.1.le]
    linarith
  set p₁ := F ((rcd (e 0) (τ 0)).2.trace (rcd (e 0) (τ 0)).1) (E ((x₁ : ℂ) - ((rcd (e 0) (τ 0)).2.U (rcd (e 0) (τ 0)).1 : ℂ))) + z 0
    with hp₁
  have hne : p ≠ p₁ := by
    intro h
    have h1 := bank_eq (z 0) (e 0) (τ 0) x₁
    have h2 : p₁ = F ((e 0).trace (τ 0)) (E ((x₁ : ℂ) - ((e 0).U (τ 0) : ℂ))) + z 0 := by rw [← h1]; rfl
    rw [h2] at h
    exact bank_other (hg 0) (hτ 0) (hN 0) hx₁m (add_right_cancel h).symm
  have B₂ : BkChart Ω (b 0) x₁ x₁ p₁ :=
    ⟨hx₁m.1, B₀.diff.mono (inter_subset_inter_right _ hsub), B₀.inj.mono (inter_subset_inter_right _ hsub),
      B₀.up.mono_left (inter_subset_inter_right _ hsub), fun t ht => B₀.proper t (hsub ht),
      N27_3K2.bank_tendsto (hgr 0) x₁⟩
  -- the limits in the disk
  obtain ⟨q₀, hq₀⟩ := B₀.disk_lim hD
  obtain ⟨q₂, hq₂⟩ := B₂.disk_lim hD
  have hq₁ : Tendsto (fun v => φ (b 1 v)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 q₀) := by
    rw [Complex.ofReal_zero] at hq₀ ⊢
    intro N hN'
    obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hq₀ hN')
    obtain ⟨s', hs', h2⟩ := bank_onto (hN 0) (hg 0) (hτ 0) (z 0) hr
    obtain ⟨r', hr', h3⟩ := bank_small (hg 1) (hτ 1) (z 1) (lt_min hs' hs₀)
    rw [← htip] at h3
    refine Metric.mem_nhdsWithin_iff.2 ⟨r', hr', fun v hv => ?_⟩
    have h4 := h3 ⟨hv.2, hv.1⟩
    have h5 : b 1 v ∉ K 0 := fun h6 => hoff 1 v hv.2 (by
      have : b 1 v ∈ K 0 ∩ ball c ρ := ⟨h6, hs₀' (ball_subset_ball (min_le_right _ _) h4)⟩
      rw [hsame] at this; exact this.1)
    obtain ⟨u, hu, he⟩ := h2 _ (ball_subset_ball (min_le_left _ _) h4) h5
    have h7 : φ (b 0 u) ∈ N := h1 ⟨hu.2, hu.1⟩
    show φ (b 1 v) ∈ N
    rw [show b 1 v = b 0 u from he.symm]; exact h7
  obtain ⟨d1, d2, k₀, _, δ, hδ, ⟨f1, f2, -, f4⟩, -⟩ := two_bank hD B₀ B₂ hne hq₀ hq₂ (Or.inl rfl)
  obtain ⟨-, -, k₁, _, δ', hδ', ⟨g1, g2, -, g4⟩, -⟩ := two_bank hD B₁ B₂ hne hq₁ hq₂ (Or.inl rfl)
  refine ⟨_, q, d1, d2, ?_, ?_, s, hs, hnear.trans d2.image_eq.symm.subset⟩
  · refine Fin.forall_fin_two.2 ⟨fun u hu h => ?_, fun u hu h => ?_⟩
    · exact disjoint_left.1 hd₀ (d2.mapsTo hu) h
    · exact disjoint_left.1 hd₁ (d2.mapsTo hu) h
  · refine Fin.forall_fin_two.2 ⟨⟨k₀, δ, hδ, ?_, by simpa using f2, ?_⟩, ⟨k₁, δ', hδ', ?_, by simpa using g2, ?_⟩⟩
    · exact f1
    · rw [Complex.ofReal_zero]; exact f4
    · exact g1
    · rw [Complex.ofReal_zero]; exact g4

end IGBlueprint.Lib.N27_3K7
