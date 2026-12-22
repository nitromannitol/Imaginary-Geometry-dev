import IGBlueprint.Lib.N27_5BankDefs
import IGBlueprint.Lib.N27_5BankBoundary
import IGBlueprint.Lib.N27_5BankOuter
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N30_1ArcSphereChart
import InteractingSLE.Foundations.Topology.Schoenflies.Disc

/-! 27.5 banks: the chart of one fresh contact of two lines which arrive along
the same side. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open InteractingSLE.Foundations.ThetaCurve
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

local notation "I01" => unitInterval

/-! ### One line near a fresh time -/

theorem pos_deck (d : Window) (z : ℂ) (γ : Ray) (p : Seed) (θ : ℝ) (m : ℤ) :
    (Passage.fromRay d z γ p θ m).pos = (Passage.fromRay d z γ p θ 0).pos := by
  funext t
  change Complex.exp (deck m _) + _ = Complex.exp (deck 0 _) + _
  simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]
  rw [Complex.exp_add, show (fullTurn : ℂ) * (m : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) by
    simp [fullTurn]; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- What the two lines use of one line near the fresh time `s`. -/
structure FreshData (u : Passage) (z : ℂ) (s : ℝ) where
  d : ℝ
  r : ℝ
  d0 : 0 < d
  r0 : 0 < r
  sub : Icc (s - d) (s + d) ⊆ u.I
  cont : ContinuousOn u.pos (Icc (s - d) (s + d))
  inj : InjOn u.pos (Icc (s - d) (s + d))
  secants : liftedSecants (Icc (s - d) (s + d)) u.pos u.arg
  away : ∀ t ∈ u.I, t ≤ s → t ∉ Ioo (s - d) (s + d) → r ≤ dist (u.pos t) (u.pos s)

/-- A secant lift restricts to a smaller time set. -/
theorem liftedSecants_mono {I J : Set ℝ} {v : ℝ → ℂ} {a : ℝ → ℝ → ℝ} (h : J ⊆ I)
    (hs : liftedSecants I v a) : liftedSecants J v a := by
  have hd : secantDomain J ⊆ secantDomain I := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    exact And.intro (h h1) (And.intro (h h2) h3)
  exact ⟨hs.1.mono hd, fun p hp => hs.2 p (hd hp)⟩

theorem freshData {u : Passage} {z : ℂ} {s : ℝ} (hf : u.fresh s) : Nonempty (FreshData u z s) := by
  obtain ⟨⟨d, hd, hsub, hc, hi, hl⟩, -, hN⟩ := hf
  have h := hN (Ioo (s - d) (s + d)) (Ioo_mem_nhds (by linarith) (by linarith))
  rw [Metric.mem_closure_iff] at h
  push Not at h
  obtain ⟨r, hr, hfar⟩ := h
  refine ⟨⟨d, r, hd, hr, hsub, hc, hi, hl, fun t ht hts htn => ?_⟩⟩
  rw [dist_comm]
  exact hfar _ ⟨t, ⟨⟨ht, hts⟩, htn⟩, rfl⟩

/-- Past a short interval around `x0`, the line up to time `q` stays away from
the point at time `x0`. -/
theorem FreshData.far {u : Passage} {z : ℂ} {s : ℝ} (h : FreshData u z s) {q x0 e1 e2 : ℝ}
    (hq : q < s + h.d) (he1 : s - h.d < e1) (he2 : e2 < s + h.d) (hx0 : x0 ∈ Ioo e1 e2)
    (hx : dist (u.pos x0) (u.pos s) < h.r / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ u.I, t ≤ q → t ∉ Ioo e1 e2 → ρ ≤ dist (u.pos t) (u.pos x0) := by
  have hx0I : x0 ∈ Icc (s - h.d) (s + h.d) :=
    ⟨by linarith [hx0.1], by linarith [hx0.2, h.d0]⟩
  set K : Set ℝ := Icc (s - h.d) (s + h.d) \ Ioo e1 e2 with hK
  have hKc : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have himg : IsCompact (u.pos '' K) := hKc.image_of_continuousOn (h.cont.mono sdiff_subset)
  have hnot : u.pos x0 ∉ u.pos '' K := by
    rintro ⟨t, ht, e⟩
    exact ht.2 (h.inj ht.1 hx0I e ▸ hx0)
  have hev : ∀ᶠ w in 𝓝 (u.pos x0), w ∉ u.pos '' K := himg.isClosed.isOpen_compl.mem_nhds hnot
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ρ (h.r / 2), lt_min hρ (half_pos h.r0), fun t ht htq htn => ?_⟩
  by_cases htd : t ∈ Ioo (s - h.d) (s + h.d)
  · refine le_trans (min_le_left _ _) (not_lt.1 fun hlt => ?_)
    exact hρs hlt ⟨t, ⟨Ioo_subset_Icc_self htd, htn⟩, rfl⟩
  · have hts : t ≤ s - h.d := by
      by_contra hc
      exact htd ⟨not_le.1 hc, lt_of_le_of_lt htq hq⟩
    have h1 := h.away t ht (by linarith [h.d0]) htd
    have h2 := dist_triangle (u.pos t) (u.pos x0) (u.pos s)
    exact le_trans (min_le_right _ _) (by linarith)

/-! ### The pocket is simply connected -/

theorem isPreconnected_compl_ball (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected (ball c ρ)ᶜ := by
  have h : (ball c ρ)ᶜ = (fun p : ℂ × ℝ => c + (p.2 : ℂ) * p.1) '' (sphere 0 1 ×ˢ Ici ρ) := by
    ext w
    constructor
    · intro hw
      have h1 : ρ ≤ ‖w - c‖ := by
        rw [← dist_eq_norm]; exact not_lt.1 hw
      have h2 : ‖w - c‖ ≠ 0 := (lt_of_lt_of_le hρ h1).ne'
      refine ⟨((‖w - c‖ : ℂ)⁻¹ * (w - c), ‖w - c‖), ⟨?_, h1⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ h2]
      · change c + (‖w - c‖ : ℂ) * ((‖w - c‖ : ℂ)⁻¹ * (w - c)) = w
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 h2), one_mul]
        ring
    · rintro ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩ hb
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        mem_sphere_zero_iff_norm.1 hv, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le hρ ht)] at hb
      exact absurd ht (not_le.2 hb)
  rw [h]
  refine IsPreconnected.image ?_ _ (by fun_prop)
  exact (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).prod
    isPreconnected_Ici

theorem unbounded_compl_ball (c : ℂ) (ρ : ℝ) : ¬ Bornology.IsBounded (ball c ρ)ᶜ := by
  intro h
  have := (isBounded_ball (x := c) (r := ρ)).union h
  rw [union_compl_self] at this
  exact NormedSpace.unbounded_univ ℝ ℂ this

theorem pocket_compl {c a z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {K : Set ℂ} (hK : IsClosed K)
    (hKc : IsPreconnected K) (hzK : z ∈ K) (hz : z ∉ ball c ρ)
    (b : ℂ) (hb : b ∉ connectedComponentIn (ball c ρ \ K) a)
    (ha : a ∈ ball c ρ \ K) :
    ¬ Bornology.IsBounded (connectedComponentIn (connectedComponentIn (ball c ρ \ K) a)ᶜ b) := by
  set V := connectedComponentIn (ball c ρ \ K) a with hV
  set E : Set ℂ := (ball c ρ)ᶜ ∪ K with hE
  have hEc : IsPreconnected E :=
    IsPreconnected.union z hz hzK (isPreconnected_compl_ball c hρ) hKc
  have hDo : IsOpen (ball c ρ \ K) := isOpen_ball.sdiff hK
  have hVo : IsOpen V := hDo.connectedComponentIn
  have hEV : E ⊆ Vᶜ := by
    intro w hw hwV
    have h := connectedComponentIn_subset _ _ hwV
    exact hw.elim (fun h' => h' h.1) h.2
  have hunb : ∀ S : Set ℂ, E ⊆ S → ¬ Bornology.IsBounded S := fun S hS h =>
    unbounded_compl_ball c ρ (h.subset (subset_union_left.trans hS))
  by_cases hbE : b ∈ E
  · exact fun h => hunb _ (hEc.subset_connectedComponentIn hbE hEV) h
  have hbD : b ∈ ball c ρ \ K := by
    simp only [hE, mem_union, mem_compl_iff, not_or, not_not] at hbE
    exact ⟨hbE.1, hbE.2⟩
  set U := connectedComponentIn (ball c ρ \ K) b with hU
  have hbU : b ∈ U := mem_connectedComponentIn hbD
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro w hwU hwV
    apply hb
    have h1 := connectedComponentIn_eq hwU
    have h2 := connectedComponentIn_eq hwV
    rw [hV, h2, ← h1]
    exact hbU
  have hUo : IsOpen U := hDo.connectedComponentIn
  have hcl : closure U ⊆ Vᶜ := by
    have := (hUV.closure_left hVo)
    exact fun w hw hwV => Set.disjoint_left.1 this hw hwV
  have hmeet : (closure U ∩ E).Nonempty := by
    by_contra h
    have hsub : closure U ⊆ ball c ρ \ K := by
      intro w hw
      have hwE : w ∉ E := fun hwE => h ⟨w, hw, hwE⟩
      simp only [hE, mem_union, mem_compl_iff, not_or, not_not] at hwE
      exact ⟨hwE.1, hwE.2⟩
    have hccl : closure U ⊆ U :=
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure hbU) hsub
    have hclo : IsClosed U := closure_subset_iff_isClosed.1 hccl
    have huniv : U = univ := IsClopen.eq_univ ⟨hclo, hUo⟩ ⟨b, hbU⟩
    refine unbounded_compl_ball c ρ ?_
    have : Bornology.IsBounded (univ : Set ℂ) :=
      isBounded_ball.subset (by
        have h := (connectedComponentIn_subset (ball c ρ \ K) b).trans sdiff_subset
        rwa [← hU, huniv] at h)
    exact this.subset (subset_univ _)
  have hcon : IsPreconnected (closure U ∪ E) := by
    obtain ⟨w, hwU, hwE⟩ := hmeet
    exact IsPreconnected.union w hwU hwE isPreconnected_connectedComponentIn.closure hEc
  have hsub : closure U ∪ E ⊆ connectedComponentIn Vᶜ b :=
    hcon.subset_connectedComponentIn (Or.inl (subset_closure hbU)) (union_subset hcl hEV)
  exact fun h => hunb _ (subset_union_right.trans hsub) h

/-! ### The half disk beside a straightened arc -/

theorem exists_half_domain (F : ℂ ≃ₜ ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      DifferentiableOn ℂ φ (ball 0 1) ∧
      φ '' ball 0 1 = F '' (ball 0 δ ∩ {w : ℂ | 0 < w.im}) ∧
      φ '' sphere 0 1 = F '' frontier (ball 0 δ ∩ {w : ℂ | 0 < w.im}) := by
  set C : Set ℂ := ball 0 δ ∩ {w : ℂ | 0 < w.im} with hC
  have hCo : IsOpen C :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hCv : Convex ℝ C := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hCne : C.Nonempty := by
    refine ⟨(δ / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · change 0 < (((δ / 2 : ℝ) : ℂ) * Complex.I).im
      simp; linarith
  have hCb : Bornology.IsBounded C := isBounded_ball.subset inter_subset_left
  obtain ⟨h, h1, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hCv (by rwa [hCo.interior_eq]) hCb
  rw [hCo.interior_eq] at h1
  set G : ℂ ≃ₜ ℂ := h.symm.trans F with hG
  have hGh : ∀ S : Set ℂ, G '' (h '' S) = F '' S := by
    intro S
    rw [image_image]
    refine image_congr fun x _ => ?_
    change F (h.symm (h x)) = F x
    rw [h.symm_apply_apply]
  have hGb : G '' ball 0 1 = F '' C := by rw [← h1, hGh]
  have hGs : G '' sphere 0 1 = F '' frontier C := by rw [← h3, hGh]
  set Γ : Set ℂ := G '' sphere 0 1 with hΓ
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ :=
    ⟨G, G.continuous.continuousOn, G.injective.injOn, rfl⟩
  have hp : G 0 ∈ Γᶜ := by
    rintro ⟨w, hw, e⟩
    rw [G.injective e] at hw
    simp at hw
  have hcomp : connectedComponentIn Γᶜ (G 0) = G '' ball 0 1 := by
    have e : Γᶜ = G '' (sphere 0 1)ᶜ := (G.toEquiv.image_compl _).symm
    have h0 : (0 : ℂ) ∈ (sphere (0 : ℂ) 1)ᶜ := by simp
    rw [e, ← G.image_connectedComponentIn h0]
    congr 1
    have hb : ball (0 : ℂ) 1 ⊆ (sphere (0 : ℂ) 1)ᶜ := fun w hw h' => by
      rw [mem_sphere_zero_iff_norm] at h'
      rw [mem_ball_zero_iff] at hw
      linarith
    refine Subset.antisymm ?_ ((convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
      (mem_ball_self one_pos) hb)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (u := ball (0 : ℂ) 1) (v := (closedBall (0 : ℂ) 1)ᶜ) isOpen_ball
      isClosed_closedBall.isOpen_compl ?_ ?_ ⟨0, mem_connectedComponentIn h0, mem_ball_self one_pos⟩
    · exact disjoint_compl_right.mono_left ball_subset_closedBall
    · intro w hw
      have h' := connectedComponentIn_subset _ _ hw
      rw [mem_compl_iff, mem_sphere_zero_iff_norm] at h'
      rcases lt_or_gt_of_ne h' with h'' | h''
      · exact Or.inl (mem_ball_zero_iff.2 h'')
      · exact Or.inr fun hc => (mem_closedBall_zero_iff.1 hc).not_gt h''
  have hbd : Bornology.IsBounded (connectedComponentIn Γᶜ (G 0)) := by
    rw [hcomp]
    exact ((isCompact_closedBall (0 : ℂ) 1).image G.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  obtain ⟨φ, hc, hi, hd, -, hb, hs⟩ :=
    InteractingSLE.Foundations.Schoenflies.schoenflies_disc hJ hp hbd
  exact ⟨φ, hc, hi, hd, by rw [hb, hcomp, hGb], by rw [hs, hGs]⟩

/-! ### One chart beside one arc -/

theorem exists_rat_disk {p : ℂ} {R : ℝ} (hR : 0 < R) :
    ∃ (c : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) ∧ p ∈ ball (qpt c) (ρ : ℝ) ∧
      ball (qpt c) (ρ : ℝ) ⊆ ball p R := by
  have hq : DenseRange fun a : ℚ × ℚ => qpt a := by
    have h : DenseRange fun a : ℚ × ℚ => ((a.1 : ℝ), (a.2 : ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
      Complex.equivRealProdCLM.symm.continuous
  obtain ⟨c, hc⟩ := hq.exists_dist_lt p (show (0 : ℝ) < R / 4 by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show R / 4 < R / 2 by linarith)
  refine ⟨c, ρ, by linarith, ?_, fun w hw => ?_⟩
  · rw [mem_ball]; linarith
  · rw [mem_ball] at hw ⊢
    have := dist_triangle w (qpt c) p
    rw [dist_comm (qpt c) p] at this
    linarith

theorem exists_rat_point {W : Set ℂ} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ a : ℚ × ℚ, qpt a ∈ W := by
  have hq : DenseRange fun a : ℚ × ℚ => qpt a := by
    have h : DenseRange fun a : ℚ × ℚ => ((a.1 : ℝ), (a.2 : ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
      Complex.equivRealProdCLM.symm.continuous
  exact hq.exists_mem_open hW hne

/-- A chart in a disk which meets the past only in the arc `w`. -/
theorem exists_arc_chart {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) {p : ℂ} (hp : p ∈ arcInt w) {R : ℝ} (hR : 0 < R) :
    ∃ (c : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) ∧ ball (qpt c) (ρ : ℝ) ⊆ ball p R ∧
      p ∈ ball (qpt c) (ρ : ℝ) ∧
      ∀ K : Set ℂ, IsClosed K → IsPreconnected K → (∃ z ∈ K, z ∉ ball (qpt c) (ρ : ℝ)) →
        K ∩ ball (qpt c) (ρ : ℝ) = w '' Icc 0 1 ∩ ball (qpt c) (ρ : ℝ) →
        ∃ (a : ℚ × ℚ) (rot sc : ℚ), 0 < sc ∧ qpt a ∈ ball (qpt c) (ρ : ℝ) \ K ∧
          p ∈ closure (connectedComponentIn (ball (qpt c) (ρ : ℝ) \ K) (qpt a)) ∧
          ∃ g : ℝ → ℂ, ContinuousOn g (Ioo (-1) 1) ∧ InjOn g (Ioo (-1) 1) ∧
            (∀ x ∈ Ioo (-1 : ℝ) 1, g x ∈ arcInt w ∧ g x ∈ ball (qpt c) (ρ : ℝ)) ∧
            bankChart (ball (qpt c) (ρ : ℝ) \ K) 1 (bankMap K ⟨c, ρ, a, rot, sc⟩) ∧
            ∀ x ∈ Ioo (-1 : ℝ) 1,
              Tendsto (bankMap K ⟨c, ρ, a, rot, sc⟩) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (g x)) := by
  have hends : p ≠ w 0 ∧ p ≠ w 1 := by
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨fun h => ht.1.ne' (hwi (Ioo_subset_Icc_self ht) (by simp) h),
      fun h => ht.2.ne (hwi (Ioo_subset_Icc_self ht) (by simp) h)⟩
  obtain ⟨c, ρ, hρ, hpD, hDR⟩ := exists_rat_disk (p := p)
    (lt_min hR (lt_min (dist_pos.2 hends.1) (dist_pos.2 hends.2)))
  set D : Set ℂ := ball (qpt c) (ρ : ℝ) with hD
  have hD0 : w 0 ∉ D := fun h => by
    have := hDR h
    rw [mem_ball, dist_comm] at this
    exact absurd this (not_lt.2 ((min_le_right _ _).trans (min_le_left _ _)))
  have hD1 : w 1 ∉ D := fun h => by
    have := hDR h
    rw [mem_ball, dist_comm] at this
    exact absurd this (not_lt.2 ((min_le_right _ _).trans (min_le_right _ _)))
  have harc : w '' Icc 0 1 ∩ D ⊆ arcInt w := by
    rintro _ ⟨⟨t, ht, rfl⟩, htD⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hD0 (h ▸ htD),
      lt_of_le_of_ne ht.2 fun h => hD1 (h ▸ htD)⟩, rfl⟩
  refine ⟨c, ρ, hρ, hDR.trans (ball_subset_ball (min_le_left _ _)), hpD, fun K hK hKc hz hKD => ?_⟩
  obtain ⟨z, hzK, hzD⟩ := hz
  obtain ⟨F, hF0, hFarc⟩ := IGBlueprint.Lib.N30_1ArcSphereChart.exists_straighten_simple_arc
    hwc hwi hp
  -- a small ball of the straightened picture
  have hmem : F ⁻¹' D ∈ 𝓝 (0 : ℂ) :=
    F.continuous.continuousAt.preimage_mem_nhds (by rw [hF0]; exact isOpen_ball.mem_nhds hpD)
  obtain ⟨δ₀, hδ₀, hδs⟩ := Metric.mem_nhds_iff.1 hmem
  set δ : ℝ := min δ₀ (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hFD : ∀ v : ℂ, ‖v‖ ≤ δ → ‖v‖ < δ₀ → F v ∈ D := fun v _ h =>
    hδs (mem_ball_zero_iff.2 h)
  -- real points of the small ball lie on the arc
  have hreal : ∀ v : ℂ, v.im = 0 → ‖v‖ < 1 → F v ∈ arcInt w := by
    intro v hv hv1
    rw [← hFarc]
    refine ⟨v, ⟨v.re, ?_, ?_⟩, rfl⟩
    · have := (Complex.abs_re_le_norm v).trans_lt hv1
      exact abs_lt.1 this
    · exact Complex.ext (by simp) (by simp [hv])
  have harcK : ∀ q ∈ arcInt w, q ∈ D → q ∈ K := by
    intro q hq hqD
    have : q ∈ w '' Icc 0 1 ∩ D := ⟨image_mono Ioo_subset_Icc_self hq, hqD⟩
    rw [← hKD] at this
    exact this.1
  set C : Set ℂ := ball 0 δ ∩ {v : ℂ | 0 < v.im} with hC
  set W : Set ℂ := F '' C with hW
  have hWD : W ⊆ D \ K := by
    rintro _ ⟨v, ⟨hv, hvi⟩, rfl⟩
    have hvn : ‖v‖ < δ := mem_ball_zero_iff.1 hv
    have hvD : F v ∈ D := hFD v hvn.le (hvn.trans_le (min_le_left _ _))
    refine ⟨hvD, fun hvK => ?_⟩
    have h1 : F v ∈ w '' Icc 0 1 ∩ D := hKD ▸ ⟨hvK, hvD⟩
    have h2 := harc h1
    rw [← hFarc] at h2
    obtain ⟨v', ⟨y, -, rfl⟩, e⟩ := h2
    have : (y : ℂ) = v := F.injective e
    rw [← this] at hvi
    simp at hvi
  have hWo : IsOpen W := F.isOpenMap _
    (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
  have hWc : IsPreconnected W :=
    ((convex_ball (0 : ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      F.continuous.continuousOn
  have hWne : W.Nonempty := by
    refine ⟨F ((δ / 2 : ℝ) * Complex.I), _, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · change 0 < (((δ / 2 : ℝ) : ℂ) * Complex.I).im
      simp; linarith
  obtain ⟨a, haW⟩ := exists_rat_point hWo hWne
  have haD : qpt a ∈ D \ K := hWD haW
  set V : Set ℂ := connectedComponentIn (D \ K) (qpt a) with hV
  have hWV : W ⊆ V := hWc.subset_connectedComponentIn haW hWD
  have hVo : IsOpen V := (isOpen_ball.sdiff hK).connectedComponentIn
  have hVD : V ⊆ D \ K := connectedComponentIn_subset _ _
  have hVne : V ≠ univ := fun h => unbounded_compl_ball (qpt c) ρ <| by
    have : Bornology.IsBounded (univ : Set ℂ) :=
      isBounded_ball.subset (h ▸ hVD.trans sdiff_subset)
    exact this.subset (subset_univ _)
  have hex := exists_diskMap hVo isPreconnected_connectedComponentIn
    (mem_connectedComponentIn haD) hVne
    (fun b hb => pocket_compl hρ hK hKc hzK hzD b hb haD)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = riemannAt V (qpt a) := ⟨_, rfl⟩
  have hφs : DifferentiableOn ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) V ∧ φ 0 = qpt a ∧
      0 < (deriv φ 0).re ∧ (deriv φ 0).im = 0 := by
    rw [hφ]
    exact Classical.epsilon_spec (p := fun φ : ℂ → ℂ => DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      BijOn φ (Metric.ball 0 1) V ∧ φ 0 = qpt a ∧ 0 < (deriv φ 0).re ∧ (deriv φ 0).im = 0) hex
  obtain ⟨g, hgc, hgi, hgd, hgb, hgs⟩ := exists_half_domain F hδ
  have hgm : MapsTo g (ball 0 1) V := fun v hv => by
    have h : g v ∈ F '' (ball 0 δ ∩ {w : ℂ | 0 < w.im}) := hgb ▸ mem_image_of_mem g hv
    exact hWV h
  -- the parameter of `p`
  have h0C : (0 : ℂ) ∈ frontier C := by
    have hCo : IsOpen C := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    rw [hCo.frontier_eq]
    refine ⟨?_, fun h => lt_irrefl (0 : ℝ) (by simpa using h.2)⟩
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
      have h := this.tendsto 0
      rw [Complex.ofReal_zero, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht1 ht2
    have ht1' : 0 < t := ht1
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht1']
      exact ht2
    · change 0 < ((t : ℂ) * Complex.I).im
      simpa using ht1'
  obtain ⟨ζ, hζs, hζ⟩ : p ∈ g '' sphere 0 1 := by
    rw [hgs, ← hF0]; exact mem_image_of_mem F h0C
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζs
  set O : Set ℂ := {v | v ∈ closedBall (0 : ℂ) 1 → g v ∈ F '' ball 0 δ} with hO
  have hOn : O ∈ 𝓝 ζ := by
    have h1 : g ζ ∈ F '' ball 0 δ := by
      rw [hζ, ← hF0]; exact mem_image_of_mem F (mem_ball_self hδ)
    exact mem_nhdsWithin_iff_eventually.1
      ((hgc ζ (sphere_subset_closedBall hζs)).preimage_mem_nhdsWithin
        ((F.isOpenMap _ isOpen_ball).mem_nhds h1))
  have hflat : ∀ v ∈ O, ‖v‖ = 1 → g v ∈ arcInt w ∧ g v ∈ D ∧ g v ∈ K := by
    intro v hvO hv
    obtain ⟨u, hu, e⟩ := hvO (mem_closedBall_zero_iff.2 hv.le)
    have huf : F u ∈ F '' frontier C := by
      rw [e, ← hgs]; exact mem_image_of_mem g (mem_sphere_zero_iff_norm.2 hv)
    have huf' : u ∈ frontier C := F.injective.mem_set_image.1 huf
    have hun : ‖u‖ < δ := mem_ball_zero_iff.1 hu
    have hui : u.im = 0 := by
      have hcl : u ∈ closure C := frontier_subset_closure huf'
      have h1 : 0 ≤ u.im :=
        closure_minimal (t := {v : ℂ | 0 ≤ v.im}) (fun v hv => le_of_lt (show 0 < v.im from hv.2))
          (isClosed_le continuous_const Complex.continuous_im) hcl
      have hCo : IsOpen C := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
      rw [hCo.frontier_eq] at huf'
      by_contra hne
      exact huf'.2 ⟨hu, lt_of_le_of_ne h1 (Ne.symm hne)⟩
    have harcu : F u ∈ arcInt w :=
      hreal u hui (hun.trans_le ((min_le_right _ _).trans (by norm_num)))
    have hDu : F u ∈ D := hFD u hun.le (hun.trans_le (min_le_left _ _))
    rw [← e]
    exact ⟨harcu, hDu, harcK _ harcu hDu⟩
  obtain ⟨rot, sc, hsc, σ, hσc, hσi, hσ, hlim, -⟩ := exists_boundary_chart hVo hφs.1 hφs.2.1 hgc hgi
    hgd hgm hζ1 hOn (fun v hv h1 h2 => (hVD h2).2 (hflat v hv h1).2.2)
  have hsc' : (0 : ℝ) < sc := by exact_mod_cast hsc
  have hσS : MapsTo σ (Ioo (-1) 1) (closedBall (0 : ℂ) 1) := fun x hx =>
    mem_closedBall_zero_iff.2 (hσ x hx).2.le
  have hbm : bankMap K ⟨c, ρ, a, rot, sc⟩ = fun v => φ (halfMob rot sc v) := by
    rw [hφ]; rfl
  have htend : ∀ x ∈ Ioo (-1 : ℝ) 1,
      Tendsto (bankMap K ⟨c, ρ, a, rot, sc⟩) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (g (σ x))) := by
    intro x hx
    rw [hbm]
    exact hlim x hx
  have hmob : MapsTo (halfMob rot sc) (halfDisk 1) (ball 0 1) := fun v hv =>
    halfMob_mem_ball hsc' hv.1
  have hmaps : MapsTo (bankMap K ⟨c, ρ, a, rot, sc⟩) (halfDisk 1) (D \ K) := by
    rw [hbm]
    exact fun v hv => hVD (hφs.2.1.mapsTo (hmob hv))
  have hpcl : p ∈ closure V := by
    have h0 : (0 : ℂ) ∈ closure C := by
      have ht : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous fun y : ℝ => (y : ℂ) * Complex.I := by fun_prop
        have h' := h.tendsto 0
        rw [Complex.ofReal_zero, zero_mul] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with y hy
      refine ⟨?_, show 0 < ((y : ℂ) * Complex.I).im by simp [hy.1]⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hy.1]
      exact hy.2
    have h1 : F 0 ∈ closure W :=
      image_closure_subset_closure_image F.continuous (mem_image_of_mem F h0)
    rw [hF0] at h1
    exact closure_mono hWV h1
  refine ⟨a, rot, sc, hsc, haD, hpcl, fun x => g (σ x), hgc.comp hσc hσS,
    fun x hx y hy e => hσi hx hy (hgi (hσS hx) (hσS hy) e),
    fun x hx => ⟨(hflat _ (hσ x hx).1 (hσ x hx).2).1, (hflat _ (hσ x hx).1 (hσ x hx).2).2.1⟩,
    ⟨one_pos, ?_, ?_, hmaps, ?_⟩, htend⟩
  · rw [hbm]
    refine hφs.1.comp (fun v hv => ?_) hmob
    exact (halfMob_differentiableAt hsc' (le_of_lt hv.1)).differentiableWithinAt
  · rw [hbm]
    intro v hv v' hv' e
    exact halfMob_injOn hsc' (le_of_lt (show 0 < v.im from hv.1))
      (le_of_lt (show 0 < v'.im from hv'.1)) (hφs.2.1.injOn (hmob hv) (hmob hv') e)
  · intro x hx L hL hLc
    have hgx : g (σ x) ∈ K := (hflat _ (hσ x hx).1 (hσ x hx).2).2.2
    exact (htend x hx).eventually
      (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 hgx)

/-! ### The two lines before the meeting -/

/-- Two lines which arrive along the same arc: an increasing change of time. -/
theorem exists_time_change {f g : ℝ → ℂ} {u0 s v0 t : ℝ} (hu : u0 < s) (hv : v0 < t)
    (hfc : ContinuousOn f (Icc u0 s)) (hgc : ContinuousOn g (Icc v0 t))
    {df dg : ℝ} (hdf : 0 < df) (hdg : 0 < dg)
    (hfi : InjOn f (Icc (s - df) s)) (hgi : InjOn g (Icc (t - dg) t))
    (he : Curve.ofFun (fun x => pt (f (u0 + (s - u0) * x))) =
      Curve.ofFun (fun x => pt (g (v0 + (t - v0) * x))))
    (hst : f s = g t) :
    ∃ x1 y1 : ℝ, u0 ≤ x1 ∧ x1 < s ∧ v0 ≤ y1 ∧ y1 < t ∧ ∃ m : ℝ → ℝ,
      ContinuousOn m (Icc x1 s) ∧ StrictMonoOn m (Icc x1 s) ∧ m s = t ∧
      MapsTo m (Icc x1 s) (Icc y1 t) ∧ (∀ x ∈ Icc x1 s, g (m x) = f x) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  set F : ℝ → Sph := fun x => pt (f (s - (s - u0) * x)) with hF
  set G : ℝ → Sph := fun x => pt (g (t - (t - v0) * x)) with hG
  have haff : ∀ (a b : ℝ), a < b → MapsTo (fun x : ℝ => b - (b - a) * x) I01 (Icc a b) := by
    intro a b hab x hx
    have h1 := hx.1
    have h2 := hx.2
    constructor <;> nlinarith
  have haff' : ∀ (a b : ℝ), a < b → MapsTo (fun x : ℝ => a + (b - a) * x) I01 (Icc a b) := by
    intro a b hab x hx
    have h1 := hx.1
    have h2 := hx.2
    constructor <;> nlinarith
  have hFc : ContinuousOn F I01 :=
    hpt.comp_continuousOn (hfc.comp (by fun_prop) (haff _ _ hu))
  have hGc : ContinuousOn G I01 :=
    hpt.comp_continuousOn (hgc.comp (by fun_prop) (haff _ _ hv))
  have hF'c : ContinuousOn (fun x => pt (f (u0 + (s - u0) * x))) I01 :=
    hpt.comp_continuousOn (hfc.comp (by fun_prop) (haff' _ _ hu))
  have hG'c : ContinuousOn (fun x => pt (g (v0 + (t - v0) * x))) I01 :=
    hpt.comp_continuousOn (hgc.comp (by fun_prop) (haff' _ _ hv))
  have hrev : Curve.ofFun F = Curve.ofFun G := by
    have h := congrArg Curve.rev he
    rw [ofFun_reverse hF'c, ofFun_reverse hG'c] at h
    have e1 : (fun x => pt (f (u0 + (s - u0) * (1 - x)))) = F := by
      funext x
      simp only [hF]
      congr 2; ring
    have e2 : (fun x => pt (g (v0 + (t - v0) * (1 - x)))) = G := by
      funext x
      simp only [hG]
      congr 2; ring
    rwa [e1, e2] at h
  set c : ℝ := min 1 (min (df / (s - u0)) (dg / (t - v0))) with hc
  have hsu : 0 < s - u0 := by linarith
  have htv : 0 < t - v0 := by linarith
  have hc0 : 0 < c := lt_min one_pos (lt_min (div_pos hdf hsu) (div_pos hdg htv))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcf : (s - u0) * c ≤ df := by
    have h : c ≤ df / (s - u0) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hsu] at h
    linarith
  have hcg : (t - v0) * c ≤ dg := by
    have h : c ≤ dg / (t - v0) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ htv] at h
    linarith
  have hinj : ∀ (h : ℝ → ℂ) (a b d : ℝ), a < b → (b - a) * c ≤ d → InjOn h (Icc (b - d) b) →
      InjOn (fun x => pt (h (b - (b - a) * x))) (Icc 0 c) := by
    intro h a b d hab hcd hi x hx y hy e
    have hm : ∀ z ∈ Icc (0 : ℝ) c, b - (b - a) * z ∈ Icc (b - d) b := by
      intro z hz
      have h1 := hz.1
      have h2 := hz.2
      constructor <;> nlinarith
    have h3 := hi (hm x hx) (hm y hy) (OnePoint.coe_injective e)
    have h4 : (b - a) * x = (b - a) * y := by linarith
    exact mul_left_cancel₀ (by linarith : b - a ≠ 0) h4
  obtain ⟨τ, hτ, σ, hσ, heq⟩ := exists_initial_match hFc hGc hrev hc0 hc1
    (hinj f u0 s df hu hcf hfi) (hinj g v0 t dg hv hcg hgi)
  have hτ1 : τ ≤ 1 := hτ.2.trans hc1
  have hσ1 : σ ≤ 1 := hσ.2.trans hc1
  set x1 : ℝ := s - (s - u0) * τ with hx1
  set y1 : ℝ := t - (t - v0) * σ with hy1
  have hx1u : u0 ≤ x1 := by rw [hx1]; nlinarith [hτ.1]
  have hx1s : x1 < s := by rw [hx1]; nlinarith [hτ.1]
  have hy1v : v0 ≤ y1 := by rw [hy1]; nlinarith [hσ.1]
  have hy1t : y1 < t := by rw [hy1]; nlinarith [hσ.1]
  have hsubf : Icc x1 s ⊆ Icc (s - df) s := by
    refine Icc_subset_Icc ?_ le_rfl
    have : (s - u0) * τ ≤ df := (mul_le_mul_of_nonneg_left hτ.2 hsu.le).trans hcf
    linarith
  have hsubg : Icc y1 t ⊆ Icc (t - dg) t := by
    refine Icc_subset_Icc ?_ le_rfl
    have : (t - v0) * σ ≤ dg := (mul_le_mul_of_nonneg_left hσ.2 htv.le).trans hcg
    linarith
  have hfi' : InjOn f (Icc x1 s) := hfi.mono hsubf
  have hgi' : InjOn g (Icc y1 t) := hgi.mono hsubg
  -- the two arcs are the same set
  have himg : ∀ (h : ℝ → ℂ) (a b τ : ℝ), a < b → 0 < τ →
      (fun x => pt (h (b - (b - a) * (τ * x)))) '' I01 =
        pt '' (h '' Icc (b - (b - a) * τ) b) := by
    intro h a b τ hab hτ0
    have hba : 0 < b - a := by linarith
    have hbat : 0 < (b - a) * τ := mul_pos hba hτ0
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, ⟨b - (b - a) * (τ * x), ?_, rfl⟩, rfl⟩
      have h1 := hx.1
      have h2 := hx.2
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h2 hbat.le]
      · nlinarith [mul_nonneg hbat.le h1]
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(b - z) / ((b - a) * τ), ⟨div_nonneg (by linarith [hz.2]) hbat.le, ?_⟩, ?_⟩
      · rw [div_le_one hbat]; linarith [hz.1]
      · have : b - (b - a) * (τ * ((b - z) / ((b - a) * τ))) = z := by
          field_simp
          ring
        simp only [this]
  have htr := congrArg Curve.trace heq
  have hFτ : ContinuousOn (fun x => F (τ * x)) I01 := by
    refine hFc.comp (by fun_prop) fun x hx => ?_
    exact ⟨mul_nonneg hτ.1.le hx.1, mul_le_one₀ hτ1 hx.1 hx.2⟩
  have hGσ : ContinuousOn (fun x => G (σ * x)) I01 := by
    refine hGc.comp (by fun_prop) fun x hx => ?_
    exact ⟨mul_nonneg hσ.1.le hx.1, mul_le_one₀ hσ1 hx.1 hx.2⟩
  rw [IGBlueprint.Lib.N5_2.trace_ofFun hFτ, IGBlueprint.Lib.N5_2.trace_ofFun hGσ] at htr
  have htr' : f '' Icc x1 s = g '' Icc y1 t := by
    rw [hF, hG] at htr
    rw [himg f u0 s τ hu hτ.1, himg g v0 t σ hv hσ.1] at htr
    exact (OnePoint.coe_injective.image_injective) htr
  set m : ℝ → ℝ := fun x => invFunOn g (Icc y1 t) (f x) with hm
  have hex : ∀ x ∈ Icc x1 s, ∃ y ∈ Icc y1 t, g y = f x := by
    intro x hx
    have : f x ∈ g '' Icc y1 t := htr' ▸ mem_image_of_mem f hx
    exact this
  have hmm : MapsTo m (Icc x1 s) (Icc y1 t) := fun x hx => invFunOn_mem (hex x hx)
  have hmg : ∀ x ∈ Icc x1 s, g (m x) = f x := fun x hx => invFunOn_eq (hex x hx)
  have hms : m s = t := by
    have hs : s ∈ Icc x1 s := right_mem_Icc.2 hx1s.le
    exact hgi' (hmm hs) (right_mem_Icc.2 hy1t.le) (by rw [hmg s hs, hst])
  have hmi : InjOn m (Icc x1 s) := fun x hx y hy e =>
    hfi' hx hy (by rw [← hmg x hx, ← hmg y hy, e])
  have hfc' : ContinuousOn f (Icc x1 s) := hfc.mono (Icc_subset_Icc hx1u le_rfl)
  have hmc : ContinuousOn m (Icc x1 s) := by
    have : CompactSpace (Icc y1 t) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hgr : Continuous ((Icc y1 t).domRestrict g) :=
      continuousOn_iff_continuous_domRestrict.1 (hgc.mono (Icc_subset_Icc hy1v le_rfl))
    have hemb := hgr.isClosedEmbedding (fun a b e => Subtype.ext (hgi' a.2 b.2 e))
    have h1 : Continuous fun x : Icc x1 s => (⟨m x, hmm x.2⟩ : Icc y1 t) := by
      refine hemb.isInducing.continuous_iff.2 ?_
      have : ((Icc y1 t).domRestrict g ∘ fun x : Icc x1 s => (⟨m x, hmm x.2⟩ : Icc y1 t)) =
          (Icc x1 s).domRestrict f := funext fun x => hmg x x.2
      rw [this]
      exact continuousOn_iff_continuous_domRestrict.1 hfc'
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)
  refine ⟨x1, y1, hx1u, hx1s, hy1v, hy1t, m, hmc, ?_, hms, hmm, hmg⟩
  rcases hmc.strictMonoOn_of_injOn_Icc' hx1s.le hmi with h | h
  · exact h
  · exfalso
    have h1 := h (left_mem_Icc.2 hx1s.le) (right_mem_Icc.2 hx1s.le) hx1s
    rw [hms] at h1
    have h2 := (hmm (left_mem_Icc.2 hx1s.le)).2
    linarith

/-! ### The theorem -/

/-- The anchor of a chart next to the line just after a fresh contact lies in the
unbounded component of the complement of the past. -/
theorem anchor_outer_of_fresh {X : Type} [MeasurableSpace X] (d : View X) (x : X)
    (hx : LineReg d x) (m : ℤ) (u : Passage) (hu_def : u = d.line x m) {s : ℝ}
    (A : FreshData u d.l.z s) {q : ℚ}
    (hsq : s < q) (hqd : (q : ℝ) < s + A.d) {x0 : ℝ} (hx0 : x0 ∈ Ioo (s - A.d) q)
    (hnear : ∀ r ∈ Icc x0 (q : ℝ), dist (u.pos r) (u.pos s) < A.r / 2)
    {V : Set ℂ} (hV : IsPreconnected V) (hVK : V ⊆ (history d x q)ᶜ)
    (hVp : u.pos x0 ∈ closure V) {a : ℂ} (ha : a ∈ V) :
    ¬ Bornology.IsBounded (connectedComponentIn (history d x q)ᶜ a) := by
  have hpu : u.pos = (d.line x 0).pos := by rw [hu_def]; exact pos_deck _ _ _ _ _ m
  have hIu : u.I = (d.line x 0).I := by rw [hu_def]; rfl
  have hqI : (q : ℝ) ∈ u.I := A.sub ⟨by linarith [A.d0], hqd.le⟩
  have hul : Iic (q : ℝ) ⊆ u.I := by rw [hIu]; exact hx.2.1 _ (hIu ▸ hqI)
  have huc : ContinuousOn u.pos (Iic (q : ℝ)) := by
    rw [hpu]; exact hx.1.mono (show Iic (q : ℝ) ⊆ (d.line x 0).I by rw [← hIu]; exact hul)
  set e : ℝ := s - A.d with he
  have heq : e < q := by linarith [A.d0]
  set R : Set ℂ := closure (u.pos '' Iic e) with hR
  set w : ℝ → ℂ := fun z => u.pos (e + (q - e) * z) with hw
  have haff : MapsTo (fun z : ℝ => e + (q - e) * z) (Icc 0 1) (Icc e q) := fun z hz =>
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hsub : Icc e (q : ℝ) ⊆ Icc (s - A.d) (s + A.d) := Icc_subset_Icc le_rfl hqd.le
  have hwc : ContinuousOn w (Icc 0 1) := (A.cont.mono hsub).comp (by fun_prop) haff
  have hwi : InjOn w (Icc 0 1) := by
    intro z hz z' hz' h
    have h1 := A.inj (hsub (haff hz)) (hsub (haff hz')) h
    have h2 : ((q : ℝ) - e) * z = ((q : ℝ) - e) * z' := by linarith
    exact mul_left_cancel₀ (by linarith : (q : ℝ) - e ≠ 0) h2
  have hinv : ∀ r : ℝ, (q - e) * ((r - e) / (q - e)) = r - e := fun r => by
    have : (q : ℝ) - e ≠ 0 := by linarith
    field_simp
  have hwimg : w '' Icc 0 1 = u.pos '' Icc e q := by
    have h : (fun z : ℝ => e + (q - e) * z) '' Icc 0 1 = Icc e q := by
      apply Subset.antisymm haff.image_subset
      intro r hr
      refine ⟨(r - e) / (q - e), ⟨div_nonneg (by linarith [hr.1]) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]; linarith [hr.2]
      · change e + (q - e) * ((r - e) / (q - e)) = r
        rw [hinv]; ring
    rw [← h, image_image]
  have hH : history d x q = R ∪ w '' Icc 0 1 := by
    have h1 : history d x q = closure (u.pos '' Iic (q : ℝ)) := by
      unfold history
      rw [← hpu, ← hIu, inter_eq_right.2 hul]
    have h2 : Iic (q : ℝ) = Iic e ∪ Icc e q := (Iic_union_Icc_eq_Iic heq.le).symm
    have h3 : IsClosed (u.pos '' Icc e q) :=
      (isCompact_Icc.image_of_continuousOn (huc.mono Icc_subset_Iic_self)).isClosed
    rw [h1, hwimg, h2, image_union, closure_union, h3.closure_eq]
  set z0 : ℝ := (x0 - e) / (q - e) with hz0
  have hz0I : z0 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hx0.1]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [hx0.2])⟩
  have hwz0 : w z0 = u.pos x0 := by
    change u.pos (e + (q - e) * ((x0 - e) / (q - e))) = u.pos x0
    rw [hinv]; congr 1; ring
  have hw1 : w 1 = (d.line x 0).pos q := by
    change u.pos (e + (q - e) * 1) = _
    rw [← hpu]; congr 1; ring
  have hfar : R ⊆ {y | A.r ≤ dist y (u.pos s)} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_id.dist continuous_const))
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ≤ e := ht
    exact A.away t (hul (ht'.trans heq.le)) (by linarith [A.d0]) fun h => by linarith [h.1]
  have hfree : ∀ z ∈ Icc z0 1, w z ∉ R := by
    intro z hz h
    have h0 : (q - e) * z0 = x0 - e := hinv x0
    have hm : e + (q - e) * z ∈ Icc x0 (q : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hz.1 (show 0 ≤ (q : ℝ) - e by linarith)
      have h2 := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ (q : ℝ) - e by linarith)
      exact ⟨by linarith, by linarith⟩
    have h1 : A.r ≤ dist (w z) (u.pos s) := hfar h
    have h2 : dist (w z) (u.pos s) < A.r / 2 := hnear _ hm
    linarith [A.r0]
  rw [hH] at hVK ⊢
  refine arc_anchor_outer hwc hwi isClosed_closure hz0I hfree hV hVK (hwz0 ▸ hVp) ha
    fun r hr => ?_
  obtain ⟨z, hz, hzK, hzu⟩ := hx.2.2.2.2.2 q (by rw [← hIu]; exact hqI) r hr
  rw [hH] at hzK hzu
  exact ⟨z, hw1 ▸ hz, hzK, hzu⟩

set_option maxHeartbeats 1000000 in
theorem geometry_same {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (O : Window)
    (a : View X) (b : View Y) (x : X) (y : Y) (hx : LineReg a x) (hy : LineReg b y)
    (m n : ℤ) (s t u0 v0 : ℝ)
    (hf : (a.line x m).freshAt (b.line y n) s t)
    (hO : (a.line x m).pos s ∈ points O)
    (hm : a.l.marked a.b.U (a.γ x) s m) (hn : b.l.marked b.b.U (b.γ y) t n)
    (hu : u0 < s) (hv : v0 < t) (hu0 : u0 ∈ (a.line x m).I) (hv0 : v0 ∈ (b.line y n).I)
    (he : (a.line x m).piece u0 s = (b.line y n).piece v0 t) :
    ∃ (q q' : ℚ) (i : BankIndex) (dir : Bool) (s0 s1 : ℝ) (τ : ℝ → ℝ)
      (t0 t1 : ℝ) (τ' : ℝ → ℝ),
      Config a O x q i m dir s0 s1 τ ∧ Config b O y q' i n dir t0 t1 τ' ∧
      bankMap (history a x q) i = bankMap (history b y q') i ∧
      (∀ z ∈ Ioo (-1 : ℝ) 1, (a.line x m).pos (τ z) = (b.line y n).pos (τ' z)) ∧
      MapsTo τ (Ioo (-1) 1) (Ioo u0 s) ∧ MapsTo τ' (Ioo (-1) 1) (Ioo v0 t) := by
  obtain ⟨hfa, hfb, hst⟩ := hf
  obtain ⟨A⟩ := freshData (z := a.l.z) hfa
  obtain ⟨B⟩ := freshData (z := b.l.z) hfb
  set u : Passage := a.line x m with hu_def
  set v : Passage := b.line y n with hv_def
  -- the two lines at deck index zero
  have hpu : u.pos = (a.line x 0).pos := pos_deck _ _ _ _ _ m
  have hpv : v.pos = (b.line y 0).pos := pos_deck _ _ _ _ _ n
  have hIu : u.I = (a.line x 0).I := rfl
  have hIv : v.I = (b.line y 0).I := rfl
  have huc : ContinuousOn u.pos u.I := by rw [hpu, hIu]; exact hx.1
  have hvc : ContinuousOn v.pos v.I := by rw [hpv, hIv]; exact hy.1
  have hul : ∀ q ∈ u.I, Iic q ⊆ u.I := hx.2.1
  have hvl : ∀ q ∈ v.I, Iic q ⊆ v.I := hy.2.1
  have huU : MapsTo u.pos u.I (points a.b.U) := by rw [hpu, hIu]; exact hx.2.2.1
  have hvU : MapsTo v.pos v.I (points b.b.U) := by rw [hpv, hIv]; exact hy.2.2.1
  have huz : Tendsto u.pos atBot (𝓝 a.l.z) := by rw [hpu]; exact hx.2.2.2.1
  have hvz : Tendsto v.pos atBot (𝓝 b.l.z) := by rw [hpv]; exact hy.2.2.2.1
  have hsI : s ∈ u.I := A.sub ⟨by linarith [A.d0], by linarith [A.d0]⟩
  have htI : t ∈ v.I := B.sub ⟨by linarith [B.d0], by linarith [B.d0]⟩
  -- the change of time
  obtain ⟨x1, y1, hx1u, hx1s, hy1v, hy1t, μ, hμc, hμm, hμs, hμmap, hμ⟩ :=
    exists_time_change (f := u.pos) (g := v.pos) hu hv
      (huc.mono (Icc_subset_Iic_self.trans (hul s hsI)))
      (hvc.mono (Icc_subset_Iic_self.trans (hvl t htI))) A.d0 B.d0
      (A.inj.mono (Icc_subset_Icc le_rfl (by linarith [A.d0])))
      (B.inj.mono (Icc_subset_Icc le_rfl (by linarith [B.d0]))) he hst
  -- windows around the meeting
  have huat : ContinuousAt u.pos s := A.cont.continuousAt
    (Icc_mem_nhds (by linarith [A.d0]) (by linarith [A.d0]))
  have hvat : ContinuousAt v.pos t := B.cont.continuousAt
    (Icc_mem_nhds (by linarith [B.d0]) (by linarith [B.d0]))
  obtain ⟨κ0, hκ0, hκ0s⟩ := Metric.eventually_nhds_iff.1
    ((huat.tendsto.eventually (O.isOpen.mem_nhds hO)).and
      (huat.tendsto.eventually (ball_mem_nhds _ (half_pos A.r0))))
  obtain ⟨κ1, hκ1, hκ1s⟩ := Metric.eventually_nhds_iff.1
    (hvat.tendsto.eventually (ball_mem_nhds _ (half_pos B.r0)))
  have hnearu : ∀ r : ℝ, |r - s| < κ0 → u.pos r ∈ points O ∧ dist (u.pos r) (u.pos s) < A.r / 2 :=
    fun r hr => hκ0s (by rwa [Real.dist_eq])
  have hnearv : ∀ r : ℝ, |r - t| < κ1 → dist (v.pos r) (v.pos t) < B.r / 2 :=
    fun r hr => hκ1s (by rwa [Real.dist_eq])
  -- the time `x0` near `s`
  set lo : ℝ := max (max x1 (max u0 (s - A.d))) (s - κ0) with hlo
  have hlos : lo < s := max_lt (max_lt hx1s (max_lt hu (by linarith [A.d0]))) (by linarith)
  have hμt : Tendsto μ (𝓝[<] s) (𝓝 t) := by
    have h := (hμc s (right_mem_Icc.2 hx1s.le)).tendsto
    rw [hμs] at h
    exact h.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT hx1s))
  have hut : Tendsto u.pos (𝓝[<] s) (𝓝 (u.pos s)) :=
    ((huc.mono (Icc_subset_Iic_self.trans (hul s hsI)) s
      (right_mem_Icc.2 hx1s.le) : ContinuousWithinAt u.pos (Icc x1 s) s).mono_left
      (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT hx1s))) |> fun h => h
  have hev : ∀ᶠ z in 𝓝[<] s, z ∈ Ioo lo s ∧ u.pos z ∈ points O ∧
      dist (u.pos z) (u.pos s) < min (A.r / 2) (B.r / 2) ∧
      μ z ∈ Ioi (max (max v0 (t - B.d)) (t - κ1)) := by
    have h1 : ∀ᶠ z in 𝓝[<] s, z ∈ Ioo lo s := Ioo_mem_nhdsLT hlos
    have h2 : ∀ᶠ z in 𝓝[<] s, u.pos z ∈ points O := hut.eventually (O.isOpen.mem_nhds hO)
    have h3 : ∀ᶠ z in 𝓝[<] s, dist (u.pos z) (u.pos s) < min (A.r / 2) (B.r / 2) :=
      hut.eventually (ball_mem_nhds _ (lt_min (half_pos A.r0) (half_pos B.r0)))
    have h4 : ∀ᶠ z in 𝓝[<] s, μ z ∈ Ioi (max (max v0 (t - B.d)) (t - κ1)) :=
      hμt.eventually (Ioi_mem_nhds (max_lt (max_lt hv (by linarith [B.d0])) (by linarith)))
    filter_upwards [h1, h2, h3, h4] with z z1 z2 z3 z4
    exact ⟨z1, z2, z3, z4⟩
  obtain ⟨x0, hx0, hx0O, hx0d, hx0μ⟩ := hev.exists
  have hx1lo : x1 ≤ lo := (le_max_left _ _).trans (le_max_left _ _)
  have hu0lo : u0 ≤ lo := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hdlo : s - A.d ≤ lo :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hκlo : s - κ0 ≤ lo := le_max_right _ _
  have hx0I : x0 ∈ Icc x1 s := ⟨hx1lo.trans hx0.1.le, hx0.2.le⟩
  have hx0x1 : x1 < x0 := lt_of_le_of_lt hx1lo hx0.1
  -- a short interval around `x0`
  have hμx0 : ContinuousAt μ x0 := hμc.continuousAt (Icc_mem_nhds hx0x1 hx0.2)
  have hevz : ∀ᶠ z in 𝓝 x0, z ∈ Ioo lo s ∧ μ z ∈ Ioi (max (max v0 (t - B.d)) (t - κ1)) := by
    have h1 : ∀ᶠ z in 𝓝 x0, z ∈ Ioo lo s := isOpen_Ioo.mem_nhds hx0
    have h2 : ∀ᶠ z in 𝓝 x0, μ z ∈ Ioi (max (max v0 (t - B.d)) (t - κ1)) :=
      hμx0.tendsto.eventually (Ioi_mem_nhds hx0μ)
    filter_upwards [h1, h2] with z z1 z2 using ⟨z1, z2⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hevz
  set e1 : ℝ := x0 - ε / 2 with he1_def
  set e2 : ℝ := x0 + ε / 2 with he2_def
  have he12 : e1 < e2 := by linarith
  have hx0e : x0 ∈ Ioo e1 e2 := ⟨by linarith, by linarith⟩
  have he1s := hεs (y := e1) (by
    rw [Real.dist_eq, show e1 - x0 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have he2s := hεs (y := e2) (by
    rw [Real.dist_eq, show e2 - x0 = ε / 2 by ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have he1x1 : x1 < e1 := lt_of_le_of_lt hx1lo he1s.1.1
  have he1u0 : u0 < e1 := lt_of_le_of_lt hu0lo he1s.1.1
  have he1d : s - A.d < e1 := lt_of_le_of_lt hdlo he1s.1.1
  have he1κ : s - κ0 < e1 := lt_of_le_of_lt hκlo he1s.1.1
  have he2s' : e2 < s := he2s.1.2
  have hsube : Icc e1 e2 ⊆ Icc x1 s := Icc_subset_Icc he1x1.le he2s'.le
  set c1 : ℝ := μ e1 with hc1_def
  set c2 : ℝ := μ e2 with hc2_def
  set y0 : ℝ := μ x0 with hy0_def
  have he1m : e1 ∈ Icc x1 s := hsube (left_mem_Icc.2 he12.le)
  have he2m : e2 ∈ Icc x1 s := hsube (right_mem_Icc.2 he12.le)
  have hy0c : y0 ∈ Ioo c1 c2 := ⟨hμm he1m hx0I hx0e.1, hμm hx0I he2m hx0e.2⟩
  have hc1v : v0 < c1 :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) he1s.2
  have hc1d : t - B.d < c1 :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) he1s.2
  have hc1κ : t - κ1 < c1 := lt_of_le_of_lt (le_max_right _ _) he1s.2
  have hmapu : MapsTo u.pos (Icc e1 s) (points O) := fun r hr =>
    (hnearu r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)).1
  have hc2t : c2 < t := by
    rw [← hμs]; exact hμm he2m (right_mem_Icc.2 hx1s.le) he2s'
  have hc12 : c1 < c2 := hy0c.1.trans hy0c.2
  set p : ℂ := u.pos x0 with hp_def
  have hpv0 : v.pos y0 = p := hμ x0 hx0I
  -- the two rational times
  obtain ⟨q, hq1, hqm⟩ := exists_rat_btwn (show s < min (s + A.d) (s + κ0) from
    lt_min (by linarith [A.d0]) (by linarith))
  obtain ⟨q', hq'1, hq'm⟩ := exists_rat_btwn (show t < min (t + B.d) (t + κ1) from
    lt_min (by linarith [B.d0]) (by linarith))
  have hq2 : (q : ℝ) < s + A.d := hqm.trans_le (min_le_left _ _)
  have hqκ : (q : ℝ) < s + κ0 := hqm.trans_le (min_le_right _ _)
  have hq'2 : (q' : ℝ) < t + B.d := hq'm.trans_le (min_le_left _ _)
  have hq'κ : (q' : ℝ) < t + κ1 := hq'm.trans_le (min_le_right _ _)
  have hqI : (q : ℝ) ∈ u.I := A.sub ⟨by linarith [A.d0], hq2.le⟩
  have hq'I : (q' : ℝ) ∈ v.I := B.sub ⟨by linarith [B.d0], hq'2.le⟩
  -- the lines stay away from `p` except near `x0`
  obtain ⟨ρa, hρa, hfarA⟩ := A.far (x0 := x0) (e1 := e1) (e2 := e2) hq2 he1d
    (he2s'.trans (by linarith [A.d0])) hx0e (hx0d.trans_le (min_le_left _ _))
  obtain ⟨ρb, hρb, hfarB⟩ := B.far (x0 := y0) (e1 := c1) (e2 := c2) hq'2 hc1d
    (hc2t.trans (by linarith [B.d0])) hy0c
    (by rw [hpv0, ← hst]; exact hx0d.trans_le (min_le_right _ _))
  -- the arc
  set w : ℝ → ℂ := fun z => u.pos (e1 + (e2 - e1) * z) with hw_def
  have haff : MapsTo (fun z : ℝ => e1 + (e2 - e1) * z) (Icc 0 1) (Icc e1 e2) := by
    intro z hz
    have h1 := hz.1
    have h2 := hz.2
    constructor <;> nlinarith
  have hIe : Icc e1 e2 ⊆ Icc (s - A.d) (s + A.d) :=
    Icc_subset_Icc he1d.le (by linarith [A.d0])
  have hwc : ContinuousOn w (Icc 0 1) := (A.cont.mono hIe).comp (by fun_prop) haff
  have hwi : InjOn w (Icc 0 1) := by
    intro z hz z' hz' e
    have h := A.inj (hIe (haff hz)) (hIe (haff hz')) e
    have h' : (e2 - e1) * z = (e2 - e1) * z' := by linarith
    exact mul_left_cancel₀ (by linarith : e2 - e1 ≠ 0) h'
  have hwimg : w '' Icc 0 1 = u.pos '' Icc e1 e2 := by
    have : (fun z : ℝ => e1 + (e2 - e1) * z) '' Icc 0 1 = Icc e1 e2 := by
      apply Subset.antisymm haff.image_subset
      intro z hz
      refine ⟨(z - e1) / (e2 - e1), ⟨div_nonneg (by linarith [hz.1]) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]; linarith [hz.2]
      · have : e2 - e1 ≠ 0 := by linarith
        field_simp
        ring
    rw [← this, image_image]
  have hwint : arcInt w = u.pos '' Ioo e1 e2 := by
    have : (fun z : ℝ => e1 + (e2 - e1) * z) '' Ioo 0 1 = Ioo e1 e2 := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have h1 := hz.1
        have h2 := hz.2
        constructor <;> nlinarith
      · intro z hz
        refine ⟨(z - e1) / (e2 - e1), ⟨div_pos (by linarith [hz.1]) (by linarith), ?_⟩, ?_⟩
        · rw [div_lt_one (by linarith)]; linarith [hz.2]
        · have : e2 - e1 ≠ 0 := by linarith
          field_simp
          ring
    rw [← this, image_image]
    rfl
  have hpw : p ∈ arcInt w := hwint ▸ mem_image_of_mem _ hx0e
  -- the radius
  have hpO : p ∈ points O := hx0O
  have hpUa : p ∈ points a.b.U := huU (A.sub (hIe (Ioo_subset_Icc_self hx0e)))
  have hpUb : p ∈ points b.b.U := by
    rw [← hpv0]
    exact hvU (B.sub ⟨by linarith [hy0c.1], by linarith [hy0c.2, B.d0]⟩)
  have hopen : IsOpen ((points O ∩ points a.b.U ∩ points b.b.U) : Set ℂ) :=
    (O.isOpen.inter a.b.U.isOpen).inter b.b.U.isOpen
  obtain ⟨R0, hR0, hR0s⟩ := Metric.isOpen_iff.1 hopen p ⟨⟨hpO, hpUa⟩, hpUb⟩
  set R : ℝ := min R0 (min ρa ρb) with hR_def
  have hR : 0 < R := lt_min hR0 (lt_min hρa hρb)
  obtain ⟨c, ρ, hρ, hDR, hpD, hchart⟩ := exists_arc_chart hwc hwi hpw hR
  set D : Set ℂ := ball (qpt c) (ρ : ℝ) with hD_def
  have hDO : D ⊆ points O ∩ points a.b.U ∩ points b.b.U :=
    (hDR.trans (ball_subset_ball (min_le_left _ _))).trans hR0s
  -- the past of one line inside the disk
  have hpast : ∀ (pos : ℝ → ℂ) (J : Set ℝ) (q e1 e2 ρ0 : ℝ) (z : ℂ),
      ContinuousOn pos J → (∀ t ∈ J, Iic t ⊆ J) → q ∈ J → e2 < q → e1 < e2 →
      Tendsto pos atBot (𝓝 z) → D ⊆ ball p ρ0 →
      (∀ t ∈ J, t ≤ q → t ∉ Ioo e1 e2 → ρ0 ≤ dist (pos t) p) →
      IsClosed (closure (pos '' (J ∩ Iic q))) ∧ IsPreconnected (closure (pos '' (J ∩ Iic q))) ∧
      z ∈ closure (pos '' (J ∩ Iic q)) ∧ z ∉ D ∧
      closure (pos '' (J ∩ Iic q)) ∩ D = pos '' Icc e1 e2 ∩ D := by
    intro pos J q e1 e2 ρ0 z hc hl hqJ he2q he12 hz hDρ hfar
    have hJ : J ∩ Iic q = Iic q := inter_eq_right.2 (hl q hqJ)
    have hqc : ContinuousOn pos (Iic q) := hc.mono (hl q hqJ)
    set far : Set ℂ := pos '' (Iic q \ Ioo e1 e2) with hfar_def
    have hDfar : Disjoint D (closure far) := by
      refine Disjoint.closure_right ?_ isOpen_ball
      rw [Set.disjoint_left]
      rintro w hwD ⟨t, ⟨htq, htn⟩, rfl⟩
      exact absurd (mem_ball.1 (hDρ hwD)) (not_lt.2 (hfar t (hl q hqJ htq) htq htn))
    have hzfar : z ∈ closure far := by
      refine mem_closure_of_tendsto hz ?_
      filter_upwards [Iic_mem_atBot (min e1 q)] with t ht
      have ht' : t ≤ min e1 q := ht
      refine mem_image_of_mem _ ⟨le_trans ht' (min_le_right _ _), fun h => ?_⟩
      exact absurd h.1 (not_lt.2 (le_trans ht' (min_le_left _ _)))
    have hfarsub : far ⊆ pos '' Iic q := image_mono sdiff_subset
    have harc : pos '' Icc e1 e2 ⊆ pos '' Iic q :=
      image_mono fun t ht => ht.2.trans he2q.le
    have harcc : IsClosed (pos '' Icc e1 e2) :=
      (isCompact_Icc.image_of_continuousOn
        (hqc.mono fun t ht => ht.2.trans he2q.le)).isClosed
    rw [hJ]
    refine ⟨isClosed_closure, (isPreconnected_Iic.image _ hqc).closure,
      closure_mono hfarsub hzfar, fun h => Set.disjoint_left.1 hDfar h hzfar, ?_⟩
    apply Subset.antisymm
    · rintro w ⟨hw, hwD⟩
      refine ⟨?_, hwD⟩
      have hsplit : pos '' Iic q ⊆ pos '' Icc e1 e2 ∪ far := by
        rintro _ ⟨t, ht, rfl⟩
        by_cases h : t ∈ Ioo e1 e2
        · exact Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self h))
        · exact Or.inr (mem_image_of_mem _ ⟨ht, h⟩)
      have h := closure_mono hsplit hw
      rw [closure_union, harcc.closure_eq] at h
      exact h.resolve_right fun h' => Set.disjoint_left.1 hDfar hwD h'
    · exact inter_subset_inter_left _ (harc.trans subset_closure)
  have hpa := hpast u.pos u.I q e1 e2 ρa a.l.z huc hul hqI (he2s'.trans hq1) he12 huz
    (hDR.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))) hfarA
  have hpb := hpast v.pos v.I q' c1 c2 ρb b.l.z hvc hvl hq'I (hc2t.trans hq'1) hc12 hvz
    (hDR.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))))
    (fun t ht htq htn => by rw [← hpv0]; exact hfarB t ht htq htn)
  have hha : history a x q = closure (u.pos '' (u.I ∩ Iic (q : ℝ))) := by
    rw [hpu]; rfl
  have hhb : history b y q' = closure (v.pos '' (v.I ∩ Iic (q' : ℝ))) := by
    rw [hpv]; rfl
  rw [← hha] at hpa
  rw [← hhb] at hpb
  -- both arcs are the same set
  have hμimg : v.pos '' Icc c1 c2 = u.pos '' Icc e1 e2 := by
    have h1 : μ '' Icc e1 e2 = Icc c1 c2 := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨hμm.monotoneOn he1m (hsube hz) hz.1, hμm.monotoneOn (hsube hz) he2m hz.2⟩
      · exact intermediate_value_Icc he12.le (hμc.mono hsube)
    rw [← h1, image_image]
    exact image_congr fun z hz => hμ z (hsube hz)
  have hKD : history a x q ∩ D = w '' Icc 0 1 ∩ D := by rw [hwimg]; exact hpa.2.2.2.2
  have hKK : D \ history a x q = D \ history b y q' := by
    have h : history a x q ∩ D = history b y q' ∩ D := by
      rw [hpa.2.2.2.2, hpb.2.2.2.2, hμimg]
    rw [← sdiff_self_inter, ← sdiff_self_inter (s := D) (t := history b y q'), inter_comm, h,
      inter_comm]
  obtain ⟨an, rot, sc, hsc, haD, hpcl, g, hgc, hgi, hgw, hbank, hlim⟩ :=
    hchart (history a x q) hpa.1 hpa.2.1 ⟨a.l.z, hpa.2.2.1, hpa.2.2.2.1⟩ hKD
  set i : BankIndex := ⟨c, ρ, an, rot, sc⟩ with hi_def
  have hbm : bankMap (history a x q) i = bankMap (history b y q') i := by
    unfold bankMap pocket
    change (fun w => riemannAt (connectedComponentIn (D \ history a x q) (qpt an)) (qpt an) _) =
      fun w => riemannAt (connectedComponentIn (D \ history b y q') (qpt an)) (qpt an) _
    rw [hKK]
  -- the times
  set τ : ℝ → ℝ := fun z => invFunOn u.pos (Icc e1 e2) (g z) with hτ_def
  have hex : ∀ z ∈ Ioo (-1 : ℝ) 1, ∃ r ∈ Icc e1 e2, u.pos r = g z := by
    intro z hz
    have h := (hgw z hz).1
    rw [hwint] at h
    exact image_mono Ioo_subset_Icc_self h
  have hτm : ∀ z ∈ Ioo (-1 : ℝ) 1, τ z ∈ Icc e1 e2 := fun z hz => invFunOn_mem (hex z hz)
  have hτp : ∀ z ∈ Ioo (-1 : ℝ) 1, u.pos (τ z) = g z := fun z hz => invFunOn_eq (hex z hz)
  have huie : InjOn u.pos (Icc e1 e2) := A.inj.mono hIe
  have huce : ContinuousOn u.pos (Icc e1 e2) := A.cont.mono hIe
  have hτo : MapsTo τ (Ioo (-1) 1) (Ioo e1 e2) := by
    intro z hz
    have h := (hgw z hz).1
    rw [hwint] at h
    obtain ⟨r, hr, e⟩ := h
    have : τ z = r := huie (hτm z hz) (Ioo_subset_Icc_self hr) (by rw [hτp z hz, e])
    rw [this]; exact hr
  have hτc : ContinuousOn τ (Ioo (-1) 1) := by
    have : CompactSpace (Icc e1 e2) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hr : Continuous ((Icc e1 e2).domRestrict u.pos) :=
      continuousOn_iff_continuous_domRestrict.1 huce
    have hemb := hr.isClosedEmbedding (fun r r' e => Subtype.ext (huie r.2 r'.2 e))
    have h1 : Continuous fun z : Ioo (-1 : ℝ) 1 => (⟨τ z, hτm z z.2⟩ : Icc e1 e2) := by
      refine hemb.isInducing.continuous_iff.2 ?_
      have : ((Icc e1 e2).domRestrict u.pos ∘
          fun z : Ioo (-1 : ℝ) 1 => (⟨τ z, hτm z z.2⟩ : Icc e1 e2)) =
          (Ioo (-1 : ℝ) 1).domRestrict g := funext fun z => hτp z z.2
      rw [this]
      exact continuousOn_iff_continuous_domRestrict.1 hgc
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)
  have hτi : InjOn τ (Ioo (-1) 1) := fun z hz z' hz' e =>
    hgi hz hz' (by rw [← hτp z hz, ← hτp z' hz', e])
  set τ' : ℝ → ℝ := fun z => μ (τ z) with hτ'_def
  have hτ'o : MapsTo τ' (Ioo (-1) 1) (Ioo c1 c2) := fun z hz =>
    ⟨hμm he1m (hsube (hτm z hz)) (hτo hz).1, hμm (hsube (hτm z hz)) he2m (hτo hz).2⟩
  have hτ'p : ∀ z ∈ Ioo (-1 : ℝ) 1, v.pos (τ' z) = u.pos (τ z) := fun z hz =>
    hμ _ (hsube (hτm z hz))
  have hτ'c : ContinuousOn τ' (Ioo (-1) 1) := hμc.comp hτc fun z hz => hsube (hτm z hz)
  set dir : Bool := decide (StrictMonoOn τ (Ioo (-1) 1)) with hdir
  have hmono : if dir then StrictMonoOn τ (Ioo (-1) 1) else StrictAntiOn τ (Ioo (-1) 1) := by
    by_cases h : StrictMonoOn τ (Ioo (-1) 1)
    · simp [hdir, h]
    · simp only [hdir, h, decide_false, Bool.false_eq_true, if_false]
      exact (hτc.strictMonoOn_of_injOn_Ioo (by norm_num) hτi).resolve_left h
  have hmono' : if dir then StrictMonoOn τ' (Ioo (-1) 1) else StrictAntiOn τ' (Ioo (-1) 1) := by
    by_cases h : dir = true
    · rw [if_pos h] at hmono ⊢
      exact fun z hz z' hz' hzz => hμm (hsube (hτm z hz)) (hsube (hτm z' hz'))
        (hmono hz hz' hzz)
    · rw [if_neg h] at hmono ⊢
      exact fun z hz z' hz' hzz => hμm (hsube (hτm z' hz')) (hsube (hτm z hz))
        (hmono hz hz' hzz)
  -- isolation of the times
  have hiso : ∀ (W : Passage) (q d c e1 e2 ρ0 : ℝ),
      Icc (c - d) (c + d) ⊆ W.I → ContinuousOn W.pos (Icc (c - d) (c + d)) →
      InjOn W.pos (Icc (c - d) (c + d)) →
      liftedSecants (Icc (c - d) (c + d)) W.pos W.arg → q < c + d → c < q → c - d < e1 → e2 < c →
      D ⊆ ball p ρ0 → (∀ t ∈ W.I, t ≤ q → t ∉ Ioo e1 e2 → ρ0 ≤ dist (W.pos t) p) →
      ∀ r ∈ Ioo e1 e2, W.pos r ∈ D → W.isolatedIn (W.I ∩ Iic q) r := by
    intro W q d c e1 e2 ρ0 hsub hcont hinj hsec hqd hcq he1 he2 hDρ hfar r hr hrD
    set h : ℝ := min (r - (c - d)) (c - r) with hh
    have hh0 : 0 < h := lt_min (by linarith [hr.1]) (by linarith [hr.2])
    have hh1 : h ≤ r - (c - d) := min_le_left _ _
    have hh2 : h ≤ c - r := min_le_right _ _
    have hcr : c - d < r := he1.trans hr.1
    have hrc : r < c := hr.2.trans he2
    have hs : Icc (r - h) (r + h) ⊆ Icc (c - d) (c + d) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hrI : r ∈ W.I := hsub ⟨hcr.le, by linarith⟩
    refine ⟨⟨h, hh0, hs.trans hsub, hcont.mono hs, hinj.mono hs, ?_, ?_⟩, ⟨hrI, by
      change r ≤ q; linarith⟩, fun N hN => ?_⟩
    · exact (liftedSecants_mono hs hsec).1
    · exact (liftedSecants_mono hs hsec).2
    obtain ⟨N', hN'N, hN'o, hrN'⟩ := _root_.mem_nhds_iff.1 hN
    set K : Set ℝ := Icc (c - d) (c + d) \ N' with hK
    have hKc : IsClosed (W.pos '' K) :=
      ((isCompact_Icc.diff hN'o).image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
    have hsplit : W.pos '' ((W.I ∩ Iic q) \ N) ⊆ W.pos '' K ∪ Dᶜ := by
      rintro _ ⟨t, ⟨⟨htI, htq⟩, htN⟩, rfl⟩
      by_cases htd : t ∈ Icc (c - d) (c + d)
      · exact Or.inl (mem_image_of_mem _ ⟨htd, fun h' => htN (hN'N h')⟩)
      · refine Or.inr fun htD => ?_
        have htn : t ∉ Ioo e1 e2 := fun h' =>
          htd ⟨by linarith [h'.1], by linarith [h'.2]⟩
        exact absurd (mem_ball.1 (hDρ htD)) (not_lt.2 (hfar t htI htq htn))
    intro hmem
    have h' := closure_mono hsplit hmem
    rw [closure_union, hKc.closure_eq, isOpen_ball.isClosed_compl.closure_eq] at h'
    rcases h' with ⟨t, ht, e⟩ | h'
    · have : t = r := hinj ht.1 ⟨hcr.le, by linarith⟩ e
      exact ht.2 (this ▸ hrN')
    · exact h' hrD
  -- assemble the two configurations
  have hgD : ∀ z ∈ Ioo (-1 : ℝ) 1, g z ∈ D := fun z hz => (hgw z hz).2
  -- the anchor is seen from outside
  set V : Set ℂ := connectedComponentIn (D \ history a x q) (qpt an) with hV
  have haV : qpt an ∈ V := mem_connectedComponentIn haD
  have hVa : V ⊆ (history a x q)ᶜ :=
    (connectedComponentIn_subset _ _).trans fun w hw => hw.2
  have hVb : V ⊆ (history b y q')ᶜ := by
    refine (connectedComponentIn_subset _ _).trans fun w hw => ?_
    rw [hKK] at hw
    exact hw.2
  have houtA := anchor_outer_of_fresh a x hx m u hu_def (s := s) A (q := q) hq1 hq2 (x0 := x0)
    ⟨he1d.trans hx0e.1, hx0.2.trans hq1⟩ (fun r hr =>
      (hnearu r (abs_lt.2 ⟨by linarith [hr.1, he1κ.trans hx0e.1],
        by linarith [hr.2]⟩)).2)
    isPreconnected_connectedComponentIn hVa hpcl haV
  have hy0t : y0 < t := hy0c.2.trans hc2t
  have houtB := anchor_outer_of_fresh b y hy n v hv_def (s := t) B (q := q') hq'1 hq'2 (x0 := y0)
    ⟨hc1d.trans hy0c.1, hy0t.trans hq'1⟩ (fun r hr =>
      hnearv r (abs_lt.2 ⟨by linarith [hr.1, hc1κ.trans hy0c.1], by linarith [hr.2]⟩))
    isPreconnected_connectedComponentIn hVb
    (show v.pos y0 ∈ closure V by rw [hpv0]; exact hpcl) haV
  have hmapv : MapsTo v.pos (Icc c1 t) (points O) := by
    intro r hr
    have h1 : μ '' Icc e1 s = Icc c1 t := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : z ∈ Icc x1 s := ⟨he1x1.le.trans hz.1, hz.2⟩
        refine ⟨hμm.monotoneOn he1m hz' hz.1, ?_⟩
        rw [← hμs]
        exact hμm.monotoneOn hz' (right_mem_Icc.2 hx1s.le) hz.2
      · have h := intermediate_value_Icc (he12.trans he2s').le
          (hμc.mono (Icc_subset_Icc he1x1.le le_rfl))
        rwa [hμs] at h
    rw [← h1] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    rw [hμ z ⟨he1x1.le.trans hz.1, hz.2⟩]
    exact hmapu hz
  have hsc0 : (0 : ℝ) < i.sc := by exact_mod_cast hsc
  have hcfgA : Config a O x q i m dir e1 s τ := by
    refine ⟨⟨fun w hw => (hDO hw).1.1, ?_, hqI, ?_, hpa.2.2.2.1, hsc0, houtA⟩, ?_, hmapu,
      s, ?_, hm⟩
    · refine ⟨hbank.1, hbank.2.1, hbank.2.2.1, fun v hv => ⟨(hDO (hbank.2.2.2.1 hv).1).1.2,
        (hbank.2.2.2.1 hv).2⟩, fun z hz L hL hLc => ?_⟩
      have hgK : g z ∈ history a x q := by
        have h := (hgw z hz).1
        rw [hwint] at h
        obtain ⟨r, hr, e⟩ := h
        rw [hha, ← e]
        exact subset_closure ⟨r, ⟨A.sub (hIe (Ioo_subset_Icc_self hr)),
          le_of_lt ((hr.2.trans he2s').trans hq1)⟩, rfl⟩
      exact (hlim z hz).eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 hgK)
    · exact haD
    · have hsub : Icc e1 s ⊆ Icc (s - A.d) (s + A.d) :=
        Icc_subset_Icc he1d.le (by linarith [A.d0])
      refine ⟨he12.trans he2s', hq1.le, hsub.trans A.sub, A.cont.mono hsub, A.inj.mono hsub,
        liftedSecants_mono hsub A.secants,
        hτc, hmono, fun z hz => ⟨(hτo hz).1, (hτo hz).2.trans he2s'⟩, fun z hz => ⟨?_, ?_⟩⟩
      · exact hiso u q A.d s e1 e2 ρa A.sub A.cont A.inj A.secants hq2 hq1 he1d he2s'
          (hDR.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))) hfarA
          (τ z) (hτo hz) (by rw [hτp z hz]; exact hgD z hz)
      · rw [hτp z hz]; exact hlim z hz
    · exact ⟨(he12.trans he2s').le, le_rfl⟩
  have hcfgB : Config b O y q' i n dir c1 t τ' := by
    refine ⟨⟨fun w hw => (hDO hw).1.1, ?_, hq'I, ?_, hpb.2.2.2.1, hsc0, houtB⟩, ?_, hmapv,
      t, ?_, hn⟩
    · rw [← hbm]
      refine ⟨hbank.1, hbank.2.1, hbank.2.2.1, fun v' hv => ⟨(hDO (hbank.2.2.2.1 hv).1).2,
        (hKK ▸ hbank.2.2.2.1 hv : _ ∈ D \ history b y q').2⟩, fun z hz L hL hLc => ?_⟩
      have hgK : g z ∈ history b y q' := by
        have h := (hgw z hz).1
        rw [hwint] at h
        have h' : g z ∈ v.pos '' Icc c1 c2 := by
          rw [hμimg]; exact image_mono Ioo_subset_Icc_self h
        obtain ⟨r, hr, e⟩ := h'
        rw [hhb, ← e]
        exact subset_closure ⟨r, ⟨B.sub ⟨by linarith [hr.1], by linarith [hr.2, B.d0]⟩,
          le_of_lt ((hr.2.trans_lt hc2t).trans hq'1)⟩, rfl⟩
      exact (hlim z hz).eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 hgK)
    · exact hKK ▸ haD
    · have hsub : Icc c1 t ⊆ Icc (t - B.d) (t + B.d) :=
        Icc_subset_Icc hc1d.le (by linarith [B.d0])
      rw [← hbm]
      refine ⟨hc12.trans hc2t, hq'1.le, hsub.trans B.sub, B.cont.mono hsub, B.inj.mono hsub,
        liftedSecants_mono hsub B.secants,
        hτ'c, hmono', fun z hz => ⟨(hτ'o hz).1, (hτ'o hz).2.trans hc2t⟩, fun z hz => ⟨?_, ?_⟩⟩
      · exact hiso v q' B.d t c1 c2 ρb B.sub B.cont B.inj B.secants hq'2 hq'1 hc1d hc2t
          (hDR.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))))
          (fun t ht htq htn => by rw [← hpv0]; exact hfarB t ht htq htn)
          (τ' z) (hτ'o hz) (by rw [hτ'p z hz, hτp z hz]; exact hgD z hz)
      · rw [hτ'p z hz, hτp z hz]; exact hlim z hz
    · exact ⟨(hc12.trans hc2t).le, le_rfl⟩
  refine ⟨q, q', i, dir, e1, s, τ, c1, t, τ', hcfgA, hcfgB, hbm,
    fun z hz => (hτ'p z hz).symm,
    fun z hz => ⟨he1u0.trans (hτo hz).1, (hτo hz).2.trans he2s'⟩,
    fun z hz => ⟨hc1v.trans (hτ'o hz).1, (hτ'o hz).2.trans hc2t⟩⟩

end IGBlueprint.Lib.N27_5
