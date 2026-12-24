import IGBlueprint.Lib.N79_1FedRchPts
import IGBlueprint.Lib.N79_1FedWgtRay

/-!
# `ReachStep` of node 79.1: a meeting with a ray, read at rational times

`Hit`: a curve meets the late part of a path `Q`, near the end of `Q` and before it comes near the end point. Only rational times are used, so the event is
measurable. `hit_of_gets`: it holds when the curve gets to the arc of a corner. `meet_of_hit`: it gives the first meeting.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (FirstMeet)

local notation "I" => unitInterval

/-- The part of the closed half-plane in a closed ball. -/
def box (c₁ ρ₁ : ℝ) : Set ℂ := closedBall (c₁ : ℂ) ρ₁ ∩ {ζ | 0 ≤ ζ.im}

/-- The curve `c`, which starts at `y`, meets the path `Q` after the time `s₀`. `lv` are the times at which the path lives. -/
def Hit (lv : ℚ → Prop) (Q : ℚ → ℂ) (y : ℝ) (e : Side) (c₁ ρ₁ : ℝ) (s₀ : ℚ) (c : Curve) : Prop :=
  ∃ s₁ s₂ : ℚ, s₀ < s₁ ∧ lv s₂ ∧ ∃ δ : ℚ, 0 < δ ∧ (∀ r : ℚ, s₂ ≤ r → lv r → (δ : ℝ) ≤ e.sign * (y - (Q r).re)) ∧
    ∀ m : ℕ, ∃ q : ℚ, (q : ℝ) ∈ I ∧ (∃ r : ℚ, s₁ ≤ r ∧ r ≤ s₂ ∧ c.run q ∈ pt '' ball (Q r) (1 / ((m:ℝ) + 1))) ∧
      ∀ q' : ℚ, 0 ≤ q' → q' ≤ q → c.run q' ∈ pt '' box c₁ ρ₁ ∧ ∀ r : ℚ, s₂ ≤ r → lv r → c.run q' ∉ pt '' ball (Q r) δ

variable {A : Set ℝ} {P : ℝ → ℂ} {lv : ℚ → Prop} {Q : ℚ → ℂ} {x₀ y ρ₁ c₁ : ℝ} {e : Side} {s₀ : ℚ} {c : Curve}

theorem isClosed_box (c₁ ρ₁ : ℝ) : IsCompact (box c₁ ρ₁) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem pt_ball {ζ w : ℂ} {δ : ℝ} : pt ζ ∈ pt '' ball w δ ↔ dist ζ w < δ :=
  ⟨by rintro ⟨u, hu, h⟩; rw [← OnePoint.coe_injective h]; exact hu, fun h => ⟨ζ, h, rfl⟩⟩

theorem open_ball' (w : ℂ) (δ : ℝ) : IsOpen (pt '' ball w δ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

/-- **The event holds** for a curve which gets to the path at the time `a` of its life, in the interior of the box, off the end point. -/
theorem hit_of_gets (hA : A.OrdConnected) (hAo : ∀ a ∈ A, ∃ a' ∈ A, a < a') (hP : ContinuousOn P A) (hPl : Tendsto P (late A) (𝓝 (x₀ : ℂ)))
    (hlv : ∀ r : ℚ, lv r ↔ (r : ℝ) ∈ A) (hQ : ∀ r : ℚ, lv r → Q r = P r) (hy : 0 < e.sign * (y - x₀))
    {a s : ℝ} (ha : a ∈ A) (hsa : (s₀ : ℝ) < a) (hs : s ∈ I) (hsa' : c.run s = pt (P a))
    (hin : ∀ σ ∈ Icc 0 s, ∃ ζ ∈ box c₁ ρ₁, ζ ≠ x₀ ∧ c.run σ = pt ζ) (hA0 : ∃ a' ∈ A, a' < a) : Hit lv Q y e c₁ ρ₁ s₀ c := by
  have hne : A.Nonempty := ⟨a, ha⟩
  -- distance to the end point
  obtain ⟨δ, hδ, hoff, hδy⟩ : ∃ δ : ℚ, 0 < δ ∧ (∀ σ ∈ Icc 0 s, c.run σ ∉ pt '' ball (x₀ : ℂ) (2 * δ)) ∧ 2 * (δ : ℝ) < e.sign * (y - x₀) := by
    have hK : IsCompact (c.run '' Icc 0 s) := isCompact_Icc.image_of_continuousOn ((N5_2Fin.continuousOn_run c).mono fun σ hσ => ⟨hσ.1, hσ.2.trans hs.2⟩)
    have h1 : pt (x₀ : ℂ) ∉ c.run '' Icc 0 s := by
      rintro ⟨σ, hσ, h⟩
      obtain ⟨ζ, -, h2, h3⟩ := hin σ hσ
      exact h2 (OnePoint.coe_injective (h3.symm.trans h))
    have h2 : (fun ζ : ℂ => pt ζ) ⁻¹' (c.run '' Icc 0 s)ᶜ ∈ 𝓝 (x₀ : ℂ) :=
      OnePoint.continuous_coe.continuousAt (hK.isClosed.isOpen_compl.mem_nhds h1)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h2
    obtain ⟨δ, d1, d2⟩ := exists_rat_btwn (show (0:ℝ) < min (ε / 2) (e.sign * (y - x₀) / 2) by positivity)
    refine ⟨δ, by exact_mod_cast d1, fun σ hσ => ?_, by linarith [min_le_right (ε / 2) (e.sign * (y - x₀) / 2)]⟩
    rintro ⟨ζ, hζ, h3⟩
    have h4 : ζ ∈ ball (x₀ : ℂ) ε := ball_subset_ball (by linarith [min_le_left (ε / 2) (e.sign * (y - x₀) / 2)]) hζ
    exact hb h4 ⟨σ, hσ, h3.symm⟩
  have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨N, hN, hNl⟩ := (N43_2Fin.mem_late hne).1 (hPl (ball_mem_nhds _ hδ'))
  -- the rational times
  obtain ⟨a₂, ha₂, hlt⟩ : ∃ a₂ ∈ A, max a N < a₂ := by
    rcases le_total a N with h | h
    · rw [max_eq_right h]; exact hAo N hN
    · rw [max_eq_left h]; exact hAo a ha
  obtain ⟨s₂, b1, b2⟩ := exists_rat_btwn hlt
  obtain ⟨s₁, b3, b4⟩ := exists_rat_btwn hsa
  have hs₂A : (s₂ : ℝ) ∈ A := hA.out ha ha₂ ⟨(le_max_left _ _).trans b1.le, b2.le⟩
  have hlate : ∀ r : ℚ, s₂ ≤ r → lv r → dist (Q r) x₀ < δ := fun r hr hl => by
    rw [hQ r hl]
    exact hNl ⟨(hlv r).1 hl, (le_max_right a N).trans_lt (b1.trans_le (by exact_mod_cast hr))⟩
  refine ⟨s₁, s₂, by exact_mod_cast b3, (hlv _).2 hs₂A, δ, hδ, fun r hr hl => ?_, fun m => ?_⟩
  · have h1 := (Complex.abs_re_le_norm (Q r - x₀)).trans_lt (by rw [← dist_eq_norm]; exact hlate r hr hl)
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h1
    cases e <;> simp only [Side.sign] at hδy ⊢ <;> linarith [h1.1, h1.2]
  -- the approximation
  have hm : (0:ℝ) < 1 / ((m:ℝ) + 1) / 2 := by positivity
  have hAn : A ∈ 𝓝 a := by
    obtain ⟨a', h1, h2⟩ := hA0
    exact mem_of_superset (Icc_mem_nhds h2 ((le_max_left _ _).trans_lt hlt)) (hA.out h1 ha₂)
  have hPa : ContinuousAt P a := hP.continuousAt hAn
  obtain ⟨r, r1, r2, r3, r4⟩ : ∃ r : ℚ, s₁ ≤ r ∧ r ≤ s₂ ∧ (r:ℝ) ∈ A ∧ dist (P r) (P a) < 1 / ((m:ℝ) + 1) / 2 := by
    have h1 : ∀ᶠ t in 𝓝 a, (s₁:ℝ) < t ∧ t < s₂ ∧ t ∈ A ∧ dist (P t) (P a) < 1 / ((m:ℝ) + 1) / 2 := by
      filter_upwards [lt_mem_nhds b4, gt_mem_nhds ((le_max_left _ _).trans_lt b1), hAn, hPa (ball_mem_nhds _ hm)] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨l, u, ⟨h2, h2'⟩, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    obtain ⟨r, h4, h5⟩ := exists_rat_btwn (h2.trans h2')
    obtain ⟨k1, k2, k3, k4⟩ := h3 ⟨h4, h5⟩
    exact ⟨r, by exact_mod_cast k1.le, by exact_mod_cast k2.le, k3, k4⟩
  obtain ⟨q, q0, q1, q2⟩ : ∃ q : ℚ, 0 ≤ q ∧ (q:ℝ) ≤ s ∧ c.run q ∈ pt '' ball (P a) (1 / ((m:ℝ) + 1) / 2) := by
    rcases hs.1.eq_or_lt with h | h
    · refine ⟨0, le_rfl, by rw [← h, Rat.cast_zero], ?_⟩
      rw [Rat.cast_zero, h, hsa']; exact ⟨_, mem_ball_self hm, rfl⟩
    · have h1 : c.run ⁻¹' (pt '' ball (P a) (1 / ((m:ℝ) + 1) / 2)) ∈ 𝓝[Icc 0 s] s :=
        ((N5_2Fin.continuousOn_run c).mono (Icc_subset_Icc_right hs.2)) s ⟨h.le, le_rfl⟩
          ((open_ball' (P a) (1 / ((m:ℝ) + 1) / 2)).mem_nhds (by rw [hsa']; exact ⟨P a, mem_ball_self hm, rfl⟩))
      have h2 : c.run ⁻¹' (pt '' ball (P a) (1 / ((m:ℝ) + 1) / 2)) ∈ 𝓝[<] s := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT h]; exact nhdsWithin_mono _ Ioo_subset_Icc_self h1
      obtain ⟨l, hl, h3⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h2
      obtain ⟨q, h4, h5⟩ := exists_rat_btwn (max_lt h (show l < s from hl))
      exact ⟨q, by exact_mod_cast (le_max_left _ _).trans h4.le, h5.le, h3 ⟨(le_max_right _ _).trans_lt h4, h5⟩⟩
  have q0' : (0:ℝ) ≤ q := by exact_mod_cast q0
  refine ⟨q, ⟨q0', q1.trans hs.2⟩, ⟨r, r1, r2, ?_⟩, fun q' h1 h2 => ?_⟩
  · obtain ⟨ζ, h1, h2⟩ := q2
    rw [← h2, pt_ball, hQ r ((hlv r).2 r3)]
    have h1' : dist ζ (P a) < 1 / ((m:ℝ) + 1) / 2 := h1
    have := dist_triangle_right ζ (P r) (P a)
    linarith
  · have hq' : (q' : ℝ) ∈ Icc 0 s := ⟨by exact_mod_cast h1, le_trans (by exact_mod_cast h2) q1⟩
    obtain ⟨ζ, h3, -, h4⟩ := hin q' hq'
    refine ⟨⟨ζ, h3, h4.symm⟩, fun r' h5 h6 => ?_⟩
    rw [h4, pt_ball]
    intro h7
    refine hoff q' hq' ?_
    rw [h4, pt_ball]
    have := dist_triangle ζ (Q r') x₀
    have := hlate r' h5 h6
    linarith

/-- **From the event to the first meeting.** -/
theorem meet_of_hit (hA : A.OrdConnected) (hAo : ∀ a ∈ A, ∃ a' ∈ A, a < a') (hP : ContinuousOn P A) (hPH : MapsTo P A H) (hPl : Tendsto P (late A) (𝓝 (x₀ : ℂ)))
    (hlv : ∀ r : ℚ, lv r ↔ (r : ℝ) ∈ A) (hQ : ∀ r : ℚ, lv r → Q r = P r) {v : Passage} {u t : ℝ} {f : ℝ → ℝ} (hut : u < t)
    (hvc : ContinuousOn v.pos (Icc u t)) (hvt : v.pos t = x₀) (hvf : ∀ r ∈ Ico u t, f r ∈ A ∧ v.pos r = P (f r)) (hsf : f u ≤ s₀)
    (hf : ∀ a ∈ A, f u ≤ a → ∃ r ∈ Ico u t, f r = a) (hu : v.pos u ∉ box c₁ ρ₁) (h0 : c.run 0 = pt (y : ℂ)) (h1 : c.run 1 ∉ half)
    (h : Hit lv Q y e c₁ ρ₁ s₀ c) :
    0 < e.sign * (y - x₀) ∧ ∃ τ r : ℝ, FirstMeet c v u t τ r ∧ ∀ σ ∈ Icc 0 τ, ∃ ζ ∈ box c₁ ρ₁, c.run σ = pt ζ := by
  obtain ⟨s₁, s₂, g1, g2, δ, hδ, g3, g4⟩ := h
  have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
  have hs₂ : (s₂:ℝ) ∈ A := (hlv _).1 g2
  have hne : A.Nonempty := ⟨_, hs₂⟩
  -- late rational times
  have hrat : ∀ S ∈ 𝓝 (x₀ : ℂ), ∃ r : ℚ, s₂ ≤ r ∧ lv r ∧ Q r ∈ S := fun S hS => by
    obtain ⟨N, hN, hNl⟩ := (N43_2Fin.mem_late hne).1 (hPl hS)
    obtain ⟨a₂, ha₂, hlt⟩ : ∃ a₂ ∈ A, max (s₂:ℝ) N < a₂ := by
      rcases le_total (s₂:ℝ) N with h | h
      · rw [max_eq_right h]; exact hAo N hN
      · rw [max_eq_left h]; exact hAo _ hs₂
    obtain ⟨r, b1, b2⟩ := exists_rat_btwn hlt
    have hr : (r:ℝ) ∈ A := hA.out hs₂ ha₂ ⟨(le_max_left _ _).trans b1.le, b2.le⟩
    refine ⟨r, by exact_mod_cast (le_max_left _ _).trans b1.le, (hlv r).2 hr, ?_⟩
    rw [hQ r ((hlv r).2 hr)]
    exact hNl ⟨hr, (le_max_right _ _).trans_lt b1⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨r, a1, a2, a3⟩ := hrat _ (ball_mem_nhds _ hδ')
    have h1 := (Complex.abs_re_le_norm (Q r - x₀)).trans_lt (by rw [← dist_eq_norm]; exact a3)
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h1
    have h2 := g3 r a1 a2
    cases e <;> simp only [Side.sign] at h2 ⊢ <;> linarith [h1.1, h1.2]
  -- the limit of the approximate meetings
  choose q hqI hqr hqb using g4
  choose r hr1 hr2 hr3 using hqr
  obtain ⟨⟨qs, rs⟩, ⟨hqs, hrs⟩, φ, hφ, hlim⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (s₁:ℝ)) (b := s₂))).tendsto_subseq
    (x := fun m => ((q m : ℝ), (r m : ℝ))) fun m =>
      ⟨hqI m, show (s₁:ℝ) ≤ r m by exact_mod_cast hr1 m, show (r m:ℝ) ≤ s₂ by exact_mod_cast hr2 m⟩
  have hl1 : Tendsto (fun m => (q (φ m) : ℝ)) atTop (𝓝 qs) := (continuous_fst.tendsto _).comp hlim
  have hl2 : Tendsto (fun m => (r (φ m) : ℝ)) atTop (𝓝 rs) := (continuous_snd.tendsto _).comp hlim
  have hrc := N5_2Fin.continuousOn_run c
  have hfu : f u ∈ A := (hvf u ⟨le_rfl, hut⟩).1
  have hsub : Icc (s₁:ℝ) s₂ ⊆ A := fun w hw => hA.out hfu hs₂ ⟨hsf.trans ((show (s₀:ℝ) ≤ s₁ by exact_mod_cast g1.le).trans hw.1), hw.2⟩
  -- the curve in the box before the limit time
  have hbox : ∀ σ ∈ Icc 0 qs, ∃ ζ ∈ box c₁ ρ₁, ζ ≠ x₀ ∧ c.run σ = pt ζ := by
    have hcl : IsClosed (pt '' box c₁ ρ₁) := ((isClosed_box c₁ ρ₁).image OnePoint.continuous_coe).isClosed
    set B : Set Sph := pt '' box c₁ ρ₁ ∩ ⋂ r : {r : ℚ // s₂ ≤ r ∧ lv r}, (pt '' ball (Q r.1) δ)ᶜ with hB
    have hBc : IsClosed B := hcl.inter (isClosed_iInter fun r => (open_ball' _ _).isClosed_compl)
    have hBr : ∀ m, ∀ q' : ℚ, 0 ≤ q' → q' ≤ q m → c.run q' ∈ B := fun m q' h1 h2 =>
      ⟨(hqb m q' h1 h2).1, mem_iInter.2 fun r => (hqb m q' h1 h2).2 r.1 r.2.1 r.2.2⟩
    have hBs : ∀ σ ∈ Icc 0 qs, c.run σ ∈ B := by
      have h2 : ∀ σ ∈ Ico 0 qs, c.run σ ∈ B := fun σ hσ => by
        have hσ1 : σ < 1 := hσ.2.trans_le hqs.2
        have h3 : Tendsto c.run (𝓝[>] σ) (𝓝 (c.run σ)) := by
          have := (hrc σ ⟨hσ.1, hσ1.le⟩).mono (show Ioo σ 1 ⊆ I from fun w hw => ⟨hσ.1.trans hw.1.le, hw.2.le⟩)
          rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hσ1] at this
        by_contra hn
        obtain ⟨w, hw, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h3 (hBc.isOpen_compl.mem_nhds hn))
        obtain ⟨m, hm⟩ := (hl1.eventually (lt_mem_nhds hσ.2)).exists
        obtain ⟨q', b1, b2⟩ := exists_rat_btwn (lt_min hm (show σ < w from hw))
        have b3 := b2.trans_le (min_le_left _ _)
        exact h4 ⟨b1, b2.trans_le (min_le_right _ _)⟩ (hBr (φ m) q' (by exact_mod_cast hσ.1.trans b1.le) (by exact_mod_cast b3.le))
      intro σ hσ
      rcases hσ.2.lt_or_eq with h | rfl
      · exact h2 σ ⟨hσ.1, h⟩
      · have h3 : Tendsto (fun m => c.run (q (φ m))) atTop (𝓝 (c.run σ)) :=
          (hrc σ hqs).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl1, Eventually.of_forall fun m => hqI _⟩)
        exact hBc.mem_of_tendsto h3 (Eventually.of_forall fun m => hBr (φ m) _ (by exact_mod_cast (hqI (φ m)).1) le_rfl)
    intro σ hσ
    obtain ⟨⟨ζ, k1, k2⟩, k3⟩ := hBs σ hσ
    refine ⟨ζ, k1, fun h => ?_, k2.symm⟩
    obtain ⟨r, a1, a2, a3⟩ := hrat _ (ball_mem_nhds _ hδ')
    refine mem_iInter.1 k3 ⟨r, a1, a2⟩ ?_
    rw [← k2, pt_ball, h, dist_comm]; exact a3
  -- the meeting at the limit
  have hmeet : c.run qs = pt (P rs) := by
    have k1 : Tendsto (fun m => c.run (q (φ m))) atTop (𝓝 (c.run qs)) :=
      (hrc qs hqs).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl1, Eventually.of_forall fun m => hqI _⟩)
    choose ζ hζ1 hζ2 using hr3
    have k2 : Tendsto (fun m => P (r (φ m))) atTop (𝓝 (P rs)) :=
      ((hP rs (hsub hrs)).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hl2, Eventually.of_forall fun m => hsub ⟨by exact_mod_cast hr1 _, by exact_mod_cast hr2 _⟩⟩)
    have k3 : Tendsto (fun m => dist (ζ (φ m)) (P (r (φ m)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      have h2 : dist (ζ (φ m)) (Q (r (φ m))) < _ := hζ1 (φ m)
      rw [hQ _ ((hlv _).2 (hsub ⟨by exact_mod_cast hr1 _, by exact_mod_cast hr2 _⟩))] at h2
      exact h2.le
    have k4 : Tendsto (fun m => ζ (φ m)) atTop (𝓝 (P rs)) := (tendsto_iff_of_dist k3).2 k2
    exact tendsto_nhds_unique k1 (((OnePoint.continuous_coe.tendsto _).comp k4).congr fun m => hζ2 _)
  -- the first meeting
  obtain ⟨r₁, hr₁, hr₁'⟩ := hf rs (hsub hrs) (hsf.trans ((show (s₀:ℝ) ≤ s₁ by exact_mod_cast g1.le).trans hrs.1))
  set F : Set Sph := (fun r => pt (v.pos r)) '' Icc u t with hF
  have hFc : IsClosed F := (isCompact_Icc.image_of_continuousOn (OnePoint.continuous_coe.comp_continuousOn hvc)).isClosed
  set E : Set ℝ := Icc 0 qs ∩ c.run ⁻¹' F with hE
  have hEc : IsCompact E := by
    have := ((hrc.mono fun σ hσ => ⟨hσ.1, hσ.2.trans hqs.2⟩).preimage_isClosed_of_isClosed isClosed_Icc hFc)
    exact isCompact_Icc.of_isClosed_subset this inter_subset_left
  have hEn : E.Nonempty := ⟨qs, ⟨hqs.1, le_rfl⟩, r₁, Ico_subset_Icc_self hr₁, by show pt (v.pos r₁) = _; rw [(hvf r₁ hr₁).2, hr₁', hmeet]⟩
  obtain ⟨τ, hτE, hτm⟩ := hEc.exists_isLeast hEn
  obtain ⟨hτ, r', hr', hτr⟩ := hτE
  replace hτr : pt (v.pos r') = c.run τ := hτr
  obtain ⟨ζ, z1, z2, z3⟩ := hbox τ hτ
  have hζ : v.pos r' = ζ := OnePoint.coe_injective (hτr.trans z3)
  have hr't : r' ≠ t := fun h => z2 (by rw [← hζ, h, hvt])
  have hr'u : r' ≠ u := fun h => hu (by rw [← h, hζ]; exact z1)
  have hr'I : r' ∈ Ioo u t := ⟨lt_of_le_of_ne hr'.1 (Ne.symm hr'u), lt_of_le_of_ne hr'.2 hr't⟩
  have hH : v.pos r' ∈ H := by
    have := hvf r' ⟨hr'.1, hr'I.2⟩
    rw [this.2]; exact hPH this.1
  refine ⟨τ, r', ⟨⟨lt_of_le_of_ne hτ.1 fun h => ?_, lt_of_le_of_ne (hτ.2.trans hqs.2) fun h => ?_⟩, hr'I, hτr.symm, fun σ hσ r'' hr'' he => ?_⟩, fun σ hσ => ?_⟩
  · rw [← h, h0] at hτr
    rw [OnePoint.coe_injective hτr] at hH
    exact lt_irrefl (0:ℝ) (by have h' : 0 < (y : ℂ).im := hH; rwa [Complex.ofReal_im] at h')
  · rw [h] at hτr
    exact h1 (hτr ▸ N4_5.pt_mem_half hH)
  · exact absurd (hτm ⟨⟨hσ.1, hσ.2.le.trans hτ.2⟩, r'', Ico_subset_Icc_self hr'', he.symm⟩) (not_le.2 hσ.2)
  · obtain ⟨ζ, z1, -, z3⟩ := hbox σ ⟨hσ.1, hσ.2.trans hτ.2⟩
    exact ⟨ζ, z1, z3⟩

end IGBlueprint.Lib.N79_1FedRch
