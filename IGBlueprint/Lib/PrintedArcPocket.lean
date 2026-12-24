import InteractingSLE.Foundations.Topology.ThetaCurve
import InteractingSLE.Foundations.Topology.Schoenflies.Disc
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

/-!
# Two arcs across the disc: the components between them

`A` and `B` are arcs in the closed unit disc with their ends on the unit circle; each of them may
touch the circle, and they may touch or run along each other. Each arc has two sides, and the other
arc does not enter one of them (the arcs do not cross). Then a component `C` of the complement of
both arcs in the open disc which is not a component of the complement of either arc is a Jordan
domain, its frontier meets each of the arcs in one subarc, and all but finitely many points of the
frontier have a neighbourhood in which the union of the two arcs is one of them
(`exists_finite_exceptional_of_two_arcs`).

* `arc_pocket`: a complementary component of one arc is the inside of a subarc and an arc of the
  circle.
* `ordConnected_closure_pocket`: the second arc is in the closure of such a component during one
  time interval only.
* `two_arc_pocket`: the component between the two arcs is a Jordan domain whose frontier meets the
  second arc in one subarc.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.PrintedIV.ArcPocket

/-! ## Arcs -/

/-- A part of an arc is an arc. -/
theorem isArcFrom_sub {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1)) (hi : InjOn g (Icc 0 1))
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≠ v) :
    IsArcFrom (fun s => g (u + (v - u) * s)) (g u) (g v) ∧
      arc (fun s => g (u + (v - u) * s)) = g '' uIcc u v := by
  have himg : (fun s : ℝ => u + (v - u) * s) '' Icc 0 1 = uIcc u v := by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact image_congr fun s _ => by simp [mul_comm]
  have hmaps : MapsTo (fun s : ℝ => u + (v - u) * s) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    exact uIcc_subset_Icc hu hv (himg ▸ mem_image_of_mem _ hs)
  refine ⟨⟨hc.comp (by fun_prop) hmaps, ?_, by simp, by simp⟩, ?_⟩
  · refine hi.comp (fun x _ y _ h => ?_) hmaps
    exact mul_left_cancel₀ (sub_ne_zero.2 huv.symm) (add_left_cancel h)
  · rw [arc, ← himg, image_image]

/-- An arc traversed backwards. -/
theorem isArcFrom_reverse {p : ℝ → ℂ} {x y : ℂ} (hp : IsArcFrom p x y) :
    IsArcFrom (fun s => p (1 - s)) y x ∧ arc (fun s => p (1 - s)) = arc p := by
  have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have himg : (fun s : ℝ => 1 - s) '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm hm.image_subset fun s hs => ⟨1 - s, hm hs, by ring⟩
  refine ⟨⟨hp.1.comp (by fun_prop) hm, hp.2.1.comp (fun a _ b _ h => by linarith [show 1 - a = 1 - b from h]) hm,
    by simpa using hp.2.2.2, by simpa using hp.2.2.1⟩, ?_⟩
  change (fun s => p (1 - s)) '' Icc 0 1 = p '' Icc 0 1
  rw [← image_image p (fun s : ℝ => 1 - s), himg]

/-- Two arcs which meet only at the common end make an arc. -/
theorem exists_arc_trans {p q : ℝ → ℂ} {x y w : ℂ} (hp : IsArcFrom p x y) (hq : IsArcFrom q y w)
    (h : arc p ∩ arc q ⊆ {y}) : ∃ r : ℝ → ℂ, IsArcFrom r x w ∧ arc r = arc p ∪ arc q := by
  set cl : ℝ → ℝ := fun t => max 0 (min 1 t) with hcl
  have hclm : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcle : ∀ t ∈ Icc (0 : ℝ) 1, cl t = t := fun t ht => by
    simp only [hcl, min_eq_right ht.2, max_eq_right ht.1]
  have hclc : Continuous cl := by fun_prop
  set r : ℝ → ℂ := fun s => if s ≤ 1 / 2 then p (cl (2 * s)) else q (cl (2 * s - 1)) with hr
  have hrc : Continuous r := by
    refine Continuous.if_le (hp.1.comp_continuous (hclc.comp (by fun_prop)) fun _ => hclm _)
      (hq.1.comp_continuous (hclc.comp (by fun_prop)) fun _ => hclm _) continuous_id
      continuous_const fun s hs => ?_
    have h1 : cl (2 * s) = 1 := by rw [show (2 : ℝ) * s = 1 by rw [hs]; norm_num]; exact hcle 1 (by simp)
    have h2 : cl (2 * s - 1) = 0 := by
      rw [show (2 : ℝ) * s - 1 = 0 by rw [hs]; norm_num]; exact hcle 0 (by simp)
    rw [h1, h2, hp.2.2.2, hq.2.2.1]
  have hr1 : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → r s = p (2 * s) ∧ 2 * s ∈ Icc (0 : ℝ) 1 := by
    intro s hs hle
    have hm : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    exact ⟨by simp only [hr, ite_eq_left hle, hcle _ hm], hm⟩
  have hr2 : ∀ s ∈ Icc (0 : ℝ) 1, ¬ s ≤ 1 / 2 → r s = q (2 * s - 1) ∧ 2 * s - 1 ∈ Ioc (0 : ℝ) 1 := by
    intro s hs hle
    have hm : 2 * s - 1 ∈ Ioc (0 : ℝ) 1 :=
      ⟨by linarith [not_le.1 hle], by linarith [hs.2]⟩
    exact ⟨by simp only [hr, ite_eq_right hle, hcle _ (Ioc_subset_Icc_self hm)], hm⟩
  have hcross : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, p a ≠ q b := by
    intro a ha b hb hab
    have : p a ∈ ({y} : Set ℂ) := h ⟨⟨a, ha, rfl⟩, hab ▸ ⟨b, Ioc_subset_Icc_self hb, rfl⟩⟩
    have h0 : q b = q 0 := by rw [← hab, hq.2.2.1]; exact this
    exact hb.1.ne' (hq.2.1 (Ioc_subset_Icc_self hb) (left_mem_Icc.2 zero_le_one) h0)
  refine ⟨r, ⟨hrc.continuousOn, fun a ha b hb hab => ?_, ?_, ?_⟩, ?_⟩
  · by_cases h1 : a ≤ 1 / 2 <;> by_cases h2 : b ≤ 1 / 2
    · rw [(hr1 a ha h1).1, (hr1 b hb h2).1] at hab
      linarith [hp.2.1 (hr1 a ha h1).2 (hr1 b hb h2).2 hab]
    · rw [(hr1 a ha h1).1, (hr2 b hb h2).1] at hab
      exact absurd hab (hcross _ (hr1 a ha h1).2 _ (hr2 b hb h2).2)
    · rw [(hr2 a ha h1).1, (hr1 b hb h2).1] at hab
      exact absurd hab.symm (hcross _ (hr1 b hb h2).2 _ (hr2 a ha h1).2)
    · rw [(hr2 a ha h1).1, (hr2 b hb h2).1] at hab
      linarith [hq.2.1 (Ioc_subset_Icc_self (hr2 a ha h1).2) (Ioc_subset_Icc_self (hr2 b hb h2).2) hab]
  · rw [(hr1 0 (by simp) (by norm_num)).1, mul_zero, hp.2.2.1]
  · rw [(hr2 1 (by simp) (by norm_num)).1, show (2 : ℝ) * 1 - 1 = 1 by norm_num, hq.2.2.2]
  · ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases h1 : s ≤ 1 / 2
      · exact Or.inl ⟨_, (hr1 s hs h1).2, (hr1 s hs h1).1.symm⟩
      · exact Or.inr ⟨_, Ioc_subset_Icc_self (hr2 s hs h1).2, (hr2 s hs h1).1.symm⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · have hs : a / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
        refine ⟨a / 2, hs, ?_⟩
        rw [(hr1 _ hs (by linarith [ha.2])).1]
        ring_nf
      · rcases hb.1.eq_or_lt with h0 | h0
        · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          rw [(hr1 _ ⟨by norm_num, by norm_num⟩ le_rfl).1, ← h0, hq.2.2.1,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, hp.2.2.2]
        · have hs : (b + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hb.2]⟩
          refine ⟨(b + 1) / 2, hs, ?_⟩
          rw [(hr2 _ hs (by intro hh; linarith)).1]
          ring_nf

/-- An arc is continued backwards along another arc, up to the point where they meet. -/
theorem exists_arc_extend {g q : ℝ → ℂ} {w : ℂ} (hc : ContinuousOn g (Icc 0 1))
    (hi : InjOn g (Icc 0 1)) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hq : IsArcFrom q (g v) w) (h : g '' uIcc u v ∩ arc q ⊆ {g v}) :
    ∃ r : ℝ → ℂ, IsArcFrom r (g u) w ∧ arc r = g '' uIcc u v ∪ arc q := by
  rcases eq_or_ne u v with rfl | huv
  · refine ⟨q, hq, ?_⟩
    rw [uIcc_self, image_singleton, union_eq_self_of_subset_left]
    exact singleton_subset_iff.2 hq.left_mem
  obtain ⟨h1, h2⟩ := isArcFrom_sub hc hi hu hv huv
  obtain ⟨r, hr, hra⟩ := exists_arc_trans h1 hq (by rw [h2]; exact h)
  exact ⟨r, hr, by rw [hra, h2]⟩

/-! ## The disc -/

/-- A half disc at a point of the circle which avoids a closed set. -/
theorem exists_halfDisc {q : ℂ} {F : Set ℂ} (hF : IsClosed F)
    (hqF : q ∉ F) : ∃ ρ > 0, IsPreconnected (ball q ρ ∩ ball 0 1) ∧
      Disjoint (ball q ρ ∩ ball 0 1) F ∧
      ball q ρ ∩ closedBall 0 1 ⊆ closure (ball q ρ ∩ ball 0 1) := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hF.isOpen_compl q hqF
  refine ⟨ρ, hρ, ((convex_ball q ρ).inter (convex_ball 0 1)).isPreconnected,
    disjoint_left.2 fun x hx => hsub hx.1, ?_⟩
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact isOpen_ball.inter_closure

/-- The inside of a Jordan curve of the closed disc is in the open disc. -/
theorem jordanIn_subset_ball {J : Set ℂ} (hJ : IsJordanCurve J) (hsub : J ⊆ closedBall 0 1) :
    jordanIn J ⊆ ball (0 : ℂ) 1 := by
  have h1 : jordanIn J ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    by_contra hzc
    have hz1 : 1 < ‖z‖ := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hzc
    set S : Set ℂ := (fun t : ℝ => (t : ℂ) * z) '' Ici 1 with hS
    have hSp : IsPreconnected S :=
      isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
    have hSJ : S ⊆ Jᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hJt
      have h2 := hsub hJt
      rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans ht)] at h2
      nlinarith [norm_nonneg z, show (1 : ℝ) ≤ t from ht]
    have hSu : ¬ IsBounded S := by
      intro hb
      obtain ⟨M, hM⟩ := hb.exists_norm_le
      have hM1 : (1 : ℝ) ≤ max 1 (M + 1) := le_max_left _ _
      have h3 := hM _ ⟨max 1 (M + 1), hM1, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hM1)] at h3
      nlinarith [le_max_right (1 : ℝ) (M + 1), norm_nonneg z]
    have hzS : z ∈ S := ⟨1, mem_Ici.2 le_rfl, by simp⟩
    exact (subset_jordanOut_of_not_isBounded hSp hSJ hSu hzS).2 hz.2
  have h2 := (InteractingSLE.WangWu.isOpen_jordanIn hJ).subset_interior_iff.2 h1
  rwa [interior_closedBall (0 : ℂ) one_ne_zero] at h2

/-! ## One arc -/

/-- An arc of the closed unit disc with its ends on the circle. -/
structure DiscArc (g : ℝ → ℂ) : Prop where
  cont : ContinuousOn g (Icc 0 1)
  inj : InjOn g (Icc 0 1)
  mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ closedBall (0 : ℂ) 1
  left : g 0 ∈ sphere (0 : ℂ) 1
  right : g 1 ∈ sphere (0 : ℂ) 1

theorem DiscArc.isClosed {g : ℝ → ℂ} (hg : DiscArc g) : IsClosed (arc g) :=
  (isCompact_Icc.image_of_continuousOn hg.cont).isClosed

theorem DiscArc.isOpen_compl_ball {g : ℝ → ℂ} (hg : DiscArc g) : IsOpen (ball 0 1 \ arc g) :=
  isOpen_ball.sdiff hg.isClosed

/-- **A complementary component of an arc** is the inside of a subarc and an arc of the circle
which does not meet the arc between its ends. -/
theorem arc_pocket {g : ℝ → ℂ} (hg : DiscArc g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hzg : z ∉ arc g) :
    ∃ c d : ℝ, ∃ k : ℝ → ℂ, 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧ IsArcFrom k (g c) (g d) ∧
      arc k ⊆ sphere 0 1 ∧ Disjoint (arcInt k) (arc g) ∧ IsJordanCurve (g '' Icc c d ∪ arc k) ∧
      connectedComponentIn (ball 0 1 \ arc g) z = jordanIn (g '' Icc c d ∪ arc k) := by
  set U := connectedComponentIn (ball 0 1 \ arc g) z with hU
  have hUo : IsOpen U := hg.isOpen_compl_ball.connectedComponentIn
  have hUs : U ⊆ ball 0 1 \ arc g := connectedComponentIn_subset _ _
  have hzU : z ∈ U := mem_connectedComponentIn ⟨hz, hzg⟩
  -- a point of the frontier off the arc
  obtain ⟨q, hqc, hqU, hqg⟩ : ∃ q ∈ closure U, q ∉ U ∧ q ∉ arc g := by
    by_contra hcon
    push Not at hcon
    have hpre : IsPreconnected (arc g)ᶜ :=
      (InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one
        hg.cont hg.inj).isPreconnected
    have hsub : (arc g)ᶜ ⊆ U := by
      refine hpre.subset_of_closure_inter_subset hUo ⟨z, hzg, hzU⟩ fun x hx => ?_
      by_contra hxU
      exact hx.2 (hcon x hx.1 hxU)
    have h2 : (2 : ℂ) ∉ arc g := by
      rintro ⟨t, ht, h⟩
      have := hg.mem t ht
      rw [h, mem_closedBall, dist_zero_right] at this
      norm_num at this
    have := (hUs (hsub h2)).1
    rw [mem_ball, dist_zero_right] at this
    norm_num at this
  have hqs : q ∈ sphere (0 : ℂ) 1 := by
    have h1 : q ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono (hUs.trans sdiff_subset) hqc
    rcases (mem_closedBall.1 h1).eq_or_lt with h | h
    · exact h
    exfalso
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hg.isOpen_compl_ball q ⟨h, hqg⟩
    obtain ⟨w, hwρ, hwU⟩ := mem_closure_iff.1 hqc (ball q ρ) isOpen_ball (mem_ball_self hρ)
    have h2 : ball q ρ ⊆ connectedComponentIn (ball 0 1 \ arc g) w :=
      (convex_ball q ρ).isPreconnected.subset_connectedComponentIn hwρ hsub
    rw [← connectedComponentIn_eq hwU] at h2
    exact hqU (h2 (mem_ball_self hρ))
  -- the gap of the circle at that point
  set e : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I) with he
  have hec : Continuous e := by fun_prop
  have henorm : ∀ θ, e θ ∈ sphere (0 : ℂ) 1 := fun θ => by
    simp [he, Complex.norm_exp_ofReal_mul_I]
  have hper : Function.Periodic e (2 * Real.pi) := fun θ => by
    simp only [he]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have harg : ∀ x ∈ sphere (0 : ℂ) 1, e x.arg = x := fun x hx => by
    have h := Complex.norm_mul_exp_arg_mul_I x
    rw [mem_sphere_zero_iff_norm.1 hx] at h
    simpa only [Complex.ofReal_one, one_mul] using h
  set θ₀ := q.arg with hθ₀
  have heθ₀ : e θ₀ = q := harg q hqs
  set K : Set ℝ := e ⁻¹' arc g with hK
  have hKc : IsClosed K := hg.isClosed.preimage hec
  have hθ₀K : θ₀ ∉ K := by
    rw [hK, mem_preimage, heθ₀]; exact hqg
  have hlift : ∀ x ∈ sphere (0 : ℂ) 1, x ∈ arc g →
      ∃ θ ∈ Ico (θ₀ - 2 * Real.pi) θ₀, e θ = x ∧ θ ∈ K ∧ θ + 2 * Real.pi ∈ K := by
    intro x hx hxg
    set θ := toIcoMod Real.two_pi_pos (θ₀ - 2 * Real.pi) x.arg with hθ
    have hm : θ ∈ Ico (θ₀ - 2 * Real.pi) θ₀ := by
      have := toIcoMod_mem_Ico Real.two_pi_pos (θ₀ - 2 * Real.pi) x.arg
      rwa [sub_add_cancel] at this
    have heθ : e θ = x := by
      rw [hθ, toIcoMod, hper.sub_zsmul_eq, harg x hx]
    exact ⟨θ, hm, heθ, show e θ ∈ arc g by rw [heθ]; exact hxg,
      show e (θ + 2 * Real.pi) ∈ arc g by rw [hper, heθ]; exact hxg⟩
  obtain ⟨m0, hm0, hem0, hm0K, hm0K'⟩ :=
    hlift (g 0) hg.left ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  obtain ⟨m1, hm1, hem1, hm1K, hm1K'⟩ :=
    hlift (g 1) hg.right ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  set α := sSup (K ∩ Iic θ₀) with hα
  set β := sInf (K ∩ Ici θ₀) with hβ
  have hbdd1 : BddAbove (K ∩ Iic θ₀) := ⟨θ₀, fun x hx => hx.2⟩
  have hbdd2 : BddBelow (K ∩ Ici θ₀) := ⟨θ₀, fun x hx => hx.2⟩
  have hαm : α ∈ K ∩ Iic θ₀ :=
    (hKc.inter isClosed_Iic).csSup_mem ⟨m0, hm0K, hm0.2.le⟩ hbdd1
  have hβm : β ∈ K ∩ Ici θ₀ :=
    (hKc.inter isClosed_Ici).csInf_mem ⟨m0 + 2 * Real.pi, hm0K', by
      rw [mem_Ici]; linarith [hm0.1]⟩ hbdd2
  have hαθ : α < θ₀ := lt_of_le_of_ne hαm.2 fun h => hθ₀K (h ▸ hαm.1)
  have hθβ : θ₀ < β := lt_of_le_of_ne hβm.2 fun h => hθ₀K (h ▸ hβm.1)
  have hgap : ∀ θ ∈ Ioo α β, θ ∉ K := by
    intro θ hθ hθK
    rcases le_total θ θ₀ with h | h
    · exact absurd (le_csSup hbdd1 ⟨hθK, h⟩) (not_le.2 hθ.1)
    · exact absurd (csInf_le hbdd2 ⟨hθK, h⟩) (not_le.2 hθ.2)
  have hlen : β - α < 2 * Real.pi := by
    have hα0 : m0 ≤ α := le_csSup hbdd1 ⟨hm0K, hm0.2.le⟩
    have hα1 : m1 ≤ α := le_csSup hbdd1 ⟨hm1K, hm1.2.le⟩
    have hβ0 : β ≤ m0 + 2 * Real.pi :=
      csInf_le hbdd2 ⟨hm0K', by rw [mem_Ici]; linarith [hm0.1]⟩
    have hβ1 : β ≤ m1 + 2 * Real.pi :=
      csInf_le hbdd2 ⟨hm1K', by rw [mem_Ici]; linarith [hm1.1]⟩
    by_contra hcon
    have h01 : m0 = m1 := by linarith
    have : g 0 = g 1 := by rw [← hem0, ← hem1, h01]
    exact zero_ne_one (hg.inj (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) this)
  set k0 : ℝ → ℂ := fun s => e (α + (β - α) * s) with hk0
  have hαβ : α < β := hαθ.trans hθβ
  have hk0arc : IsArcFrom k0 (e α) (e β) := by
    refine ⟨(hec.comp (by fun_prop)).continuousOn, fun a ha b hb hab => ?_, by simp [hk0],
      by simp [hk0]⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
    have hn' : α + (β - α) * a = α + (β - α) * b + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have hd : (β - α) * (a - b) = n * (2 * Real.pi) := by linear_combination hn'
    have habs : |(β - α) * (a - b)| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos (sub_pos.2 hαβ)]
      have : |a - b| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [hb.2, ha.1]⟩
      exact (mul_le_of_le_one_right (sub_nonneg.2 hαβ.le) this).trans_lt hlen
    have hn0 : n = 0 := by
      rw [hd, abs_mul, abs_of_pos Real.two_pi_pos] at habs
      have : |(n : ℝ)| < 1 := by
        by_contra h
        exact absurd habs (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 h)))
      have : |n| < 1 := by exact_mod_cast this
      exact Int.abs_lt_one_iff.1 this
    rw [hn0, Int.cast_zero, zero_mul] at hd
    rcases mul_eq_zero.1 hd with h | h
    · exact absurd h (sub_pos.2 hαβ).ne'
    · exact sub_eq_zero.1 h
  have hk0int : ∀ s ∈ Ioo (0 : ℝ) 1, k0 s ∉ arc g := by
    intro s hs
    refine hgap _ ⟨?_, ?_⟩
    · have := mul_pos (sub_pos.2 hαβ) hs.1
      linarith
    · have := mul_lt_of_lt_one_right (sub_pos.2 hαβ) hs.2
      linarith
  have hqk : q ∈ arc k0 := by
    refine ⟨(θ₀ - α) / (β - α), ⟨div_nonneg (by linarith) (sub_pos.2 hαβ).le,
      (div_le_one (sub_pos.2 hαβ)).2 (by linarith)⟩, ?_⟩
    simp only [hk0]
    rw [mul_div_cancel₀ _ (sub_pos.2 hαβ).ne', add_sub_cancel, heθ₀]
  obtain ⟨c', hc', hgc'⟩ : e α ∈ arc g := hαm.1
  obtain ⟨d', hd', hgd'⟩ : e β ∈ arc g := hβm.1
  have hne : c' ≠ d' := fun h => hk0arc.ne (by rw [← hgc', ← hgd', h])
  -- order the two ends along the arc
  obtain ⟨c, d, k, hc0, hcd, hd1, hk, hka, hki⟩ : ∃ c d : ℝ, ∃ k : ℝ → ℂ,
      0 ≤ c ∧ c < d ∧ d ≤ 1 ∧ IsArcFrom k (g c) (g d) ∧ arc k = arc k0 ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, k s ∉ arc g) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨c', d', k0, hc'.1, h, hd'.2, by rw [hgc', hgd']; exact hk0arc, rfl, hk0int⟩
    · obtain ⟨h1, h2⟩ := isArcFrom_reverse hk0arc
      exact ⟨d', c', _, hd'.1, h, hc'.2, by rw [hgc', hgd']; exact h1, h2,
        fun s hs => hk0int _ ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have hks : arc k ⊆ sphere 0 1 := by
    rw [hka]; rintro _ ⟨s, -, rfl⟩; exact henorm _
  have hkg : Disjoint (arcInt k) (arc g) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ h
    exact hki s hs h
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc0, hcd.le.trans hd1⟩
  have hdI : d ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans hcd.le, hd1⟩
  have hsubI : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc0 hd1
  have hJ : IsJordanCurve (g '' Icc c d ∪ arc k) := by
    obtain ⟨h1, h2⟩ := isArcFrom_sub hg.cont hg.inj hcI hdI hcd.ne
    rw [uIcc_of_le hcd.le] at h2
    rw [← h2]
    refine isJordanCurve_arc_union h1 hk fun x hx => ?_
    rcases hk.mem_arc hx.2 with h | h
    · rw [h2] at hx
      exact absurd (image_mono hsubI hx.1) (disjoint_left.1 hkg h)
    · exact h
  set J := g '' Icc c d ∪ arc k with hJdef
  have hJsub : J ⊆ closedBall 0 1 := by
    rintro x (⟨t, ht, rfl⟩ | hx)
    · exact hg.mem t (hsubI ht)
    · exact sphere_subset_closedBall (hks hx)
  have hVb := jordanIn_subset_ball hJ hJsub
  -- the rest of the arc is outside
  have hout : ∀ S : Set ℝ, IsPreconnected S → S ⊆ Icc 0 1 → Disjoint S (Icc c d) →
      (∃ t ∈ S, g t ∈ sphere (0 : ℂ) 1) → Disjoint (g '' S) (jordanIn J) := by
    intro S hSp hSI hScd ⟨t₀, ht₀, hgt₀⟩
    have hSJ : g '' S ⊆ Jᶜ := by
      rintro _ ⟨t, ht, rfl⟩ (⟨t', ht', h⟩ | h)
      · rw [hg.inj (hsubI ht') (hSI ht) h] at ht'
        exact disjoint_left.1 hScd ht ht'
      · rcases hk.mem_arc h with h' | h' | h'
        · exact disjoint_left.1 hkg h' ⟨t, hSI ht, rfl⟩
        · rw [hg.inj (hSI ht) hcI h'] at ht
          exact disjoint_left.1 hScd ht (left_mem_Icc.2 hcd.le)
        · rw [hg.inj (hSI ht) hdI h'] at ht
          exact disjoint_left.1 hScd ht (right_mem_Icc.2 hcd.le)
    rcases subset_jordanIn_or_subset_jordanOut hJ (hSp.image g (hg.cont.mono hSI)) hSJ with h | h
    · have h1 := hVb (h ⟨t₀, ht₀, rfl⟩)
      rw [mem_ball] at h1
      exact absurd (mem_sphere.1 hgt₀) h1.ne
    · exact (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J).symm.mono_left h
  have hVg : Disjoint (jordanIn J) (arc g) := by
    refine disjoint_left.2 ?_
    rintro x hx ⟨t, ht, rfl⟩
    rcases lt_or_ge t c with h | h
    · refine disjoint_left.1 (hout (Ico 0 c) isPreconnected_Ico
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hcI.2))
        (disjoint_left.2 fun s hs hs' => not_lt.2 hs'.1 hs.2)
        ⟨0, ⟨le_rfl, ht.1.trans_lt h⟩, hg.left⟩) ⟨t, ⟨ht.1, h⟩, rfl⟩ hx
    rcases le_or_gt t d with h' | h'
    · exact hx.1 (Or.inl ⟨t, ⟨h, h'⟩, rfl⟩)
    · refine disjoint_left.1 (hout (Ioc d 1) isPreconnected_Ioc
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hdI.1))
        (disjoint_left.2 fun s hs hs' => not_lt.2 hs'.2 hs.1)
        ⟨1, ⟨h'.trans_le ht.2, le_rfl⟩, hg.right⟩) ⟨t, ⟨h', ht.2⟩, rfl⟩ hx
  have hVsub : jordanIn J ⊆ ball 0 1 \ arc g := fun x hx =>
    ⟨hVb hx, disjoint_left.1 hVg hx⟩
  -- the two domains meet at the point of the circle
  have hmeet : (U ∩ jordanIn J).Nonempty := by
    obtain ⟨ρ, hρ, hpre, hdis, -⟩ := exists_halfDisc (q := q) hg.isClosed hqg
    have hNsub : ball q ρ ∩ ball 0 1 ⊆ ball 0 1 \ arc g := fun x hx =>
      ⟨hx.2, disjoint_left.1 hdis hx⟩
    obtain ⟨w, hwρ, hwU⟩ := mem_closure_iff.1 hqc (ball q ρ) isOpen_ball (mem_ball_self hρ)
    have hN : ball q ρ ∩ ball 0 1 ⊆ U := by
      have := hpre.subset_connectedComponentIn (x := w) ⟨hwρ, (hUs hwU).1⟩ hNsub
      rwa [← connectedComponentIn_eq hwU] at this
    have hqJ : q ∈ closure (jordanIn J) :=
      InteractingSLE.WangWu.mem_closure_jordanIn hJ (Or.inr (hka ▸ hqk))
    obtain ⟨v, hvρ, hvV⟩ := mem_closure_iff.1 hqJ (ball q ρ) isOpen_ball (mem_ball_self hρ)
    exact ⟨v, hN ⟨hvρ, hVb hvV⟩, hvV⟩
  refine ⟨c, d, k, hc0, hcd, hd1, hk, hks, hkg, hJ, Subset.antisymm ?_ ?_⟩
  · have hUJ : U ⊆ Jᶜ := by
      rintro x hx (⟨t, ht, rfl⟩ | h)
      · exact (hUs hx).2 ⟨t, hsubI ht, rfl⟩
      · have h1 := (hUs hx).1
        rw [mem_ball] at h1
        exact h1.ne (mem_sphere.1 (hks h))
    rcases subset_jordanIn_or_subset_jordanOut hJ isPreconnected_connectedComponentIn hUJ with h | h
    · exact h
    · obtain ⟨v, hvU, hvV⟩ := hmeet
      exact absurd (h hvU)
        (disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hvV)
  · obtain ⟨v, hvU, hvV⟩ := hmeet
    have := (InteractingSLE.WangWu.isPreconnected_jordanIn hJ).subset_connectedComponentIn hvV hVsub
    rwa [← connectedComponentIn_eq hvU] at this

/-! ## The second arc -/

/-- **The second arc is in the closure of a component during one time interval.** `L` and `R` are
the two sides of the first arc; the second arc does not meet the closure of `L` off the first arc. -/
theorem ordConnected_closure_pocket {A B : ℝ → ℂ} (hA : DiscArc A) (hB : DiscArc B)
    {L R : Set ℂ} (hLo : IsOpen L) (hRo : IsOpen R) (hLR : Disjoint L R)
    (hLRu : L ∪ R = ball 0 1 \ arc A) (hAL : arc A ∩ ball 0 1 ⊆ closure L)
    (hLB : closure L ∩ arc B ⊆ arc A) {z : ℂ} (hz : z ∈ R) :
    OrdConnected {t | t ∈ Icc (0 : ℝ) 1 ∧
      B t ∈ closure (connectedComponentIn (ball 0 1 \ arc A) z)} := by
  have hzA : z ∈ ball 0 1 \ arc A := hLRu ▸ Or.inr hz
  obtain ⟨a, b, k, ha0, hab, hb1, hk, hks, hkA, hJ, hD⟩ := arc_pocket hA hzA.1 hzA.2
  set D := connectedComponentIn (ball 0 1 \ arc A) z with hDdef
  set J := A '' Icc a b ∪ arc k with hJdef
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hab.le.trans hb1⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hab.le, hb1⟩
  have hsubI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
  have hclD : closure D = D ∪ J := by rw [hD]; exact InteractingSLE.WangWu.closure_jordanIn hJ
  have hDA : Disjoint D (arc A) := disjoint_left.2 fun x hx => (connectedComponentIn_subset _ _ hx).2
  have hDb : D ⊆ ball 0 1 := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hDR : D ⊆ R := by
    have h1 : D ⊆ L ∪ R := hLRu ▸ connectedComponentIn_subset _ _
    exact isPreconnected_connectedComponentIn.subset_right_of_subset_union hLo hRo hLR h1
      ⟨z, mem_connectedComponentIn hzA, hz⟩
  -- the circle arc of the component
  have hhalf : ∀ q ∈ arcInt k, ∃ ρ > 0, ball q ρ ∩ ball 0 1 ⊆ D ∧
      ball q ρ ∩ closedBall 0 1 ⊆ closure D := by
    intro q hq
    have hqA : q ∉ arc A := disjoint_left.1 hkA hq
    have hqs := hks (arcInt_subset_arc hq)
    obtain ⟨ρ, hρ, hpre, hdis, hcl⟩ := exists_halfDisc (q := q) hA.isClosed hqA
    have hNsub : ball q ρ ∩ ball 0 1 ⊆ ball 0 1 \ arc A := fun x hx =>
      ⟨hx.2, disjoint_left.1 hdis hx⟩
    have hqc : q ∈ closure D := by
      rw [hclD]; exact Or.inr (Or.inr (arcInt_subset_arc hq))
    obtain ⟨w, hwρ, hwD⟩ := mem_closure_iff.1 hqc (ball q ρ) isOpen_ball (mem_ball_self hρ)
    have hN : ball q ρ ∩ ball 0 1 ⊆ D := by
      have := hpre.subset_connectedComponentIn (x := w) ⟨hwρ, hDb hwD⟩ hNsub
      rwa [← connectedComponentIn_eq hwD] at this
    exact ⟨ρ, hρ, hN, hcl.trans (closure_mono hN)⟩
  -- where the second arc leaves the closure
  have hexit : ∀ s ∈ Icc (0 : ℝ) 1, B s ∈ closure D →
      s ∈ closure {t | t ∈ Icc (0 : ℝ) 1 ∧ B t ∉ closure D} → B s ∈ A '' Icc a b := by
    intro s hs hsD hscl
    have hfreq : ∀ N : Set ℂ, IsOpen N → B s ∈ N → ∃ t ∈ Icc (0 : ℝ) 1, B t ∉ closure D ∧ B t ∈ N := by
      intro N hN hsN
      have hmem : B ⁻¹' N ∈ 𝓝[Icc 0 1] s := (hB.cont s hs) (hN.mem_nhds hsN)
      obtain ⟨V, hVo, hsV, hVs⟩ := mem_nhdsWithin.1 hmem
      obtain ⟨t, htV, htI, htD⟩ := mem_closure_iff.1 hscl V hVo hsV
      exact ⟨t, htI, htD, hVs ⟨htV, htI⟩⟩
    have hsD' : B s ∉ D := fun h => by
      obtain ⟨t, -, htD, htN⟩ := hfreq D (hD ▸ InteractingSLE.WangWu.isOpen_jordanIn hJ) h
      exact htD (subset_closure htN)
    rw [hclD] at hsD
    rcases hsD.resolve_left hsD' with h | h
    · exact h
    rcases hk.mem_arc h with h' | h' | h'
    · obtain ⟨ρ, hρ, -, hsub⟩ := hhalf _ h'
      obtain ⟨t, htI, htD, htN⟩ := hfreq (ball (B s) ρ) isOpen_ball (mem_ball_self hρ)
      exact absurd (hsub ⟨htN, hB.mem t htI⟩) htD
    · exact ⟨a, left_mem_Icc.2 hab.le, h'.symm⟩
    · exact ⟨b, right_mem_Icc.2 hab.le, h'.symm⟩
  refine ⟨fun t1 ht1 t3 ht3 t2 ht2 => ?_⟩
  have h2I : t2 ∈ Icc (0 : ℝ) 1 := ⟨ht1.1.1.trans ht2.1, ht2.2.trans ht3.1.2⟩
  refine ⟨h2I, ?_⟩
  by_contra h2D
  have hcl1 : IsClosed (Icc t1 t2 ∩ B ⁻¹' closure D) :=
    (hB.cont.mono (Icc_subset_Icc ht1.1.1 h2I.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_closure
  have hcl2 : IsClosed (Icc t2 t3 ∩ B ⁻¹' closure D) :=
    (hB.cont.mono (Icc_subset_Icc h2I.1 ht3.1.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_closure
  set s1 := sSup (Icc t1 t2 ∩ B ⁻¹' closure D) with hs1
  set s2 := sInf (Icc t2 t3 ∩ B ⁻¹' closure D) with hs2
  have hbd1 : BddAbove (Icc t1 t2 ∩ B ⁻¹' closure D) := bddAbove_Icc.mono inter_subset_left
  have hbd2 : BddBelow (Icc t2 t3 ∩ B ⁻¹' closure D) := bddBelow_Icc.mono inter_subset_left
  have hs1m : s1 ∈ Icc t1 t2 ∩ B ⁻¹' closure D :=
    hcl1.csSup_mem ⟨t1, ⟨le_rfl, ht2.1⟩, ht1.2⟩ hbd1
  have hs2m : s2 ∈ Icc t2 t3 ∩ B ⁻¹' closure D :=
    hcl2.csInf_mem ⟨t3, ⟨ht2.2, le_rfl⟩, ht3.2⟩ hbd2
  have h12 : s1 < t2 := lt_of_le_of_ne hs1m.1.2 fun h => h2D (h ▸ hs1m.2)
  have h23 : t2 < s2 := lt_of_le_of_ne hs2m.1.1 fun h => h2D (h.symm ▸ hs2m.2)
  have hs12 : s1 < s2 := h12.trans h23
  have hs1I : s1 ∈ Icc (0 : ℝ) 1 := ⟨ht1.1.1.trans hs1m.1.1, hs1m.1.2.trans h2I.2⟩
  have hs2I : s2 ∈ Icc (0 : ℝ) 1 := ⟨h2I.1.trans hs2m.1.1, hs2m.1.2.trans ht3.1.2⟩
  have hbetween : ∀ t ∈ Ioo s1 s2, t ∈ Icc (0 : ℝ) 1 ∧ B t ∉ closure D := by
    intro t ht
    refine ⟨⟨hs1I.1.trans ht.1.le, ht.2.le.trans hs2I.2⟩, fun h => ?_⟩
    rcases le_total t t2 with h' | h'
    · exact absurd (le_csSup hbd1 ⟨⟨hs1m.1.1.trans ht.1.le, h'⟩, h⟩) (not_le.2 ht.1)
    · exact absurd (csInf_le hbd2 ⟨⟨h', ht.2.le.trans hs2m.1.2⟩, h⟩) (not_le.2 ht.2)
  have hend : Icc s1 s2 ⊆ closure {t | t ∈ Icc (0 : ℝ) 1 ∧ B t ∉ closure D} := by
    rw [← closure_Ioo hs12.ne]
    exact closure_mono hbetween
  obtain ⟨m1, hm1, hAm1⟩ := hexit s1 hs1I hs1m.2 (hend (left_mem_Icc.2 hs12.le))
  obtain ⟨m2, hm2, hAm2⟩ := hexit s2 hs2I hs2m.2 (hend (right_mem_Icc.2 hs12.le))
  have hm12 : m1 ≠ m2 := fun h => by
    have : B s1 = B s2 := by rw [← hAm1, ← hAm2, h]
    exact hs12.ne (hB.inj hs1I hs2I this)
  -- the theta curve: the excursion and the two parts of the boundary of the component
  set μ := min m1 m2 with hμ
  set ν := max m1 m2 with hν
  have hμν : μ < ν := min_lt_max.2 hm12
  have haμ : a ≤ μ := le_min hm1.1 hm2.1
  have hνb : ν ≤ b := max_le hm1.2 hm2.2
  have hμI : μ ∈ Icc (0 : ℝ) 1 := hsubI ⟨haμ, hμν.le.trans hνb⟩
  have hνI : ν ∈ Icc (0 : ℝ) 1 := hsubI ⟨haμ.trans hμν.le, hνb⟩
  obtain ⟨hα, hαa⟩ := isArcFrom_sub hA.cont hA.inj hμI hνI hμν.ne
  rw [uIcc_of_le hμν.le] at hαa
  set α : ℝ → ℂ := fun s => A (μ + (ν - μ) * s) with hαdef
  obtain ⟨β, hβ, hβa⟩ : ∃ β : ℝ → ℂ, IsArcFrom β (A μ) (A ν) ∧ arc β = B '' Icc s1 s2 := by
    obtain ⟨h1, h2⟩ := isArcFrom_sub hB.cont hB.inj hs1I hs2I hs12.ne
    rw [uIcc_of_le hs12.le] at h2
    rcases lt_or_gt_of_ne hm12 with h | h
    · rw [hμ, hν, min_eq_left h.le, max_eq_right h.le, hAm1, hAm2]
      exact ⟨_, h1, h2⟩
    · obtain ⟨h3, h4⟩ := isArcFrom_reverse h1
      rw [hμ, hν, min_eq_right h.le, max_eq_left h.le, hAm1, hAm2]
      exact ⟨_, h3, h4.trans h2⟩
  have hkA' : ∀ x ∈ arc k, x ∈ arc A → x = A a ∨ x = A b := by
    intro x hx hxA
    rcases hk.mem_arc hx with h | h
    · exact absurd hxA (disjoint_left.1 hkA h)
    · exact h
  obtain ⟨o, ho, hoa⟩ : ∃ o : ℝ → ℂ, IsArcFrom o (A μ) (A ν) ∧
      arc o = A '' Icc a μ ∪ arc k ∪ A '' Icc ν b := by
    have e1 : uIcc μ a = Icc a μ := by rw [uIcc_comm, uIcc_of_le haμ]
    obtain ⟨r1, hr1, hr1a⟩ := exists_arc_extend hA.cont hA.inj hμI haI hk (by
      rw [e1]
      rintro x ⟨⟨m, hm, rfl⟩, hx⟩
      have hmI : m ∈ Icc (0 : ℝ) 1 := hsubI ⟨hm.1, hm.2.trans (hμν.le.trans hνb)⟩
      rcases hkA' _ hx ⟨m, hmI, rfl⟩ with h | h
      · exact h
      · have := hA.inj hmI hbI h
        exact absurd hm.2 (not_le.2 (this ▸ hμν.trans_le hνb)))
    rw [e1] at hr1a
    obtain ⟨h1, h2⟩ := isArcFrom_reverse hr1
    have e2 : uIcc ν b = Icc ν b := uIcc_of_le hνb
    obtain ⟨r2, hr2, hr2a⟩ := exists_arc_extend hA.cont hA.inj hνI hbI h1 (by
      rw [e2, h2, hr1a]
      rintro x ⟨⟨m, hm, rfl⟩, hx | hx⟩
      · obtain ⟨m', hm', h⟩ := hx
        have hmI : m ∈ Icc (0 : ℝ) 1 := hsubI ⟨(haμ.trans hμν.le).trans hm.1, hm.2⟩
        have hm'I : m' ∈ Icc (0 : ℝ) 1 := hsubI ⟨hm'.1, hm'.2.trans (hμν.le.trans hνb)⟩
        have := hA.inj hm'I hmI h
        exact absurd hm'.2 (not_le.2 (this ▸ hμν.trans_le hm.1))
      · have hmI : m ∈ Icc (0 : ℝ) 1 := hsubI ⟨(haμ.trans hμν.le).trans hm.1, hm.2⟩
        rcases hkA' _ hx ⟨m, hmI, rfl⟩ with h | h
        · have := hA.inj hmI haI h
          exact absurd hm.1 (not_le.2 (this ▸ haμ.trans_lt hμν))
        · exact h)
    rw [e2, h2, hr1a] at hr2a
    obtain ⟨h3, h4⟩ := isArcFrom_reverse hr2
    exact ⟨_, h3, by rw [h4, hr2a, union_comm]⟩
  have hJαo : arc α ∪ arc o = J := by
    have e : A '' Icc a b = A '' Icc a μ ∪ A '' Icc μ ν ∪ A '' Icc ν b := by
      rw [← image_union, ← image_union, Icc_union_Icc_eq_Icc haμ hμν.le,
        Icc_union_Icc_eq_Icc (haμ.trans hμν.le) hνb]
    rw [hJdef, hαa, hoa, e]
    ext x
    simp only [mem_union]
    tauto
  have hoJ : arc o ⊆ closure D := by
    rw [hclD, ← hJαo]; exact subset_union_right.trans subset_union_right
  have hαD : arc α ⊆ closure D := by
    rw [hclD, ← hJαo]; exact subset_union_left.trans subset_union_right
  have hαo : arc α ∩ arc o ⊆ {A μ, A ν} := by
    rw [hαa, hoa]
    rintro x ⟨⟨m, hm, rfl⟩, hx⟩
    have hmI : m ∈ Icc (0 : ℝ) 1 := ⟨hμI.1.trans hm.1, hm.2.trans hνI.2⟩
    rcases hx with (⟨m', hm', h⟩ | hx) | ⟨m', hm', h⟩
    · have hm'I : m' ∈ Icc (0 : ℝ) 1 := hsubI ⟨hm'.1, hm'.2.trans (hμν.le.trans hνb)⟩
      have := hA.inj hm'I hmI h
      left
      rw [le_antisymm (this ▸ hm'.2) hm.1]
    · rcases hkA' _ hx ⟨m, hmI, rfl⟩ with h | h
      · have := hA.inj hmI haI h
        left
        rw [le_antisymm (this.le.trans haμ) hm.1]
      · have := hA.inj hmI hbI h
        right
        rw [mem_singleton_iff, le_antisymm hm.2 (hνb.trans this.ge)]
    · have hm'I : m' ∈ Icc (0 : ℝ) 1 := hsubI ⟨(haμ.trans hμν.le).trans hm'.1, hm'.2⟩
      have := hA.inj hm'I hmI h
      right
      rw [mem_singleton_iff, le_antisymm hm.2 (this ▸ hm'.1)]
  have hβD : arc β ∩ closure D ⊆ {A μ, A ν} := by
    rw [hβa]
    rintro x ⟨⟨t, ht, rfl⟩, hx⟩
    have hends : A μ = B s1 ∧ A ν = B s2 ∨ A μ = B s2 ∧ A ν = B s1 := by
      rcases lt_or_gt_of_ne hm12 with h | h
      · left; rw [hμ, hν, min_eq_left h.le, max_eq_right h.le]; exact ⟨hAm1, hAm2⟩
      · right; rw [hμ, hν, min_eq_right h.le, max_eq_left h.le]; exact ⟨hAm2, hAm1⟩
    have ht' : t = s1 ∨ t = s2 := by
      rcases ht.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      rcases ht.2.eq_or_lt with h' | h'
      · exact Or.inr h'
      exact absurd hx (hbetween t ⟨h, h'⟩).2
    rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases ht' with rfl | rfl <;> simp [e1, e2]
  have huv : arc α ∩ arc o ⊆ {A μ, A ν} := hαo
  have huw : arc α ∩ arc β ⊆ {A μ, A ν} := fun x hx => hβD ⟨hx.2, hαD hx.1⟩
  have hvw : arc o ∩ arc β ⊆ {A μ, A ν} := fun x hx => hβD ⟨hx.2, hoJ hx.1⟩
  -- a point of the circle arc
  have hkinf : ∀ S : Set ℂ, S.Finite → ∃ q ∈ arcInt k, q ∉ S := by
    intro S hS
    have hinf : (arcInt k).Infinite :=
      (Ioo_infinite zero_lt_one).image (hk.2.1.mono Ioo_subset_Icc_self)
    exact hinf.exists_notMem_finset hS.toFinset |>.imp fun q hq => ⟨hq.1, by simpa using hq.2⟩
  have hαball : arcInt α ⊆ jordanIn (arc o ∪ arc β) := by
    have hJE : IsJordanCurve (arc α ∪ arc β) := isJordanCurve_arc_union hα hβ huw
    have hsubE : arc α ∪ arc β ⊆ closedBall 0 1 := by
      rw [hαa, hβa]
      rintro x (⟨m, hm, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact hA.mem m ⟨hμI.1.trans hm.1, hm.2.trans hνI.2⟩
      · exact hB.mem t ⟨hs1I.1.trans ht.1, ht.2.trans hs2I.2⟩
    rcases exists_arcInt_subset_jordanIn hα ho hβ huv huw hvw with h | h | h
    · -- the excursion is not inside the component
      exfalso
      rw [hJαo, ← hD] at h
      have ht2β : B t2 ∈ arc β := by
        rw [hβa]; exact ⟨t2, ⟨h12.le, h23.le⟩, rfl⟩
      rcases hβ.mem_arc ht2β with h' | h' | h'
      · exact h2D (subset_closure (h h'))
      · exact h2D (h' ▸ hαD hα.left_mem)
      · exact h2D (h' ▸ hαD hα.right_mem)
    · exact h
    · -- the circle arc is not inside any Jordan curve of the closed disc
      exfalso
      obtain ⟨q, hq, hqS⟩ := hkinf {A μ, A ν} (by simp)
      have hqo : q ∈ arcInt o := by
        have hqo : q ∈ arc o := by rw [hoa]; exact Or.inl (Or.inr (arcInt_subset_arc hq))
        rcases ho.mem_arc hqo with h' | h' | h'
        · exact h'
        · exact absurd (Or.inl h') hqS
        · exact absurd (Or.inr h') hqS
      have h1 := jordanIn_subset_ball hJE hsubE (h hqo)
      rw [mem_ball] at h1
      exact h1.ne (mem_sphere.1 (hks (arcInt_subset_arc hq)))
  have hJE : IsJordanCurve (arc o ∪ arc β) := isJordanCurve_arc_union ho hβ hvw
  have hsubE : arc o ∪ arc β ⊆ closedBall 0 1 := by
    rw [hoa, hβa]
    rintro x (((⟨m, hm, rfl⟩ | hx) | ⟨m, hm, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact hA.mem m (hsubI ⟨hm.1, hm.2.trans (hμν.le.trans hνb)⟩)
    · exact sphere_subset_closedBall (hks hx)
    · exact hA.mem m (hsubI ⟨(haμ.trans hμν.le).trans hm.1, hm.2⟩)
    · exact hB.mem t ⟨hs1I.1.trans ht.1, ht.2.trans hs2I.2⟩
  have hEb := jordanIn_subset_ball hJE hsubE
  set E := arc o ∪ arc β with hEdef
  -- a point of the other side of the first arc inside that curve
  obtain ⟨p, hp⟩ : (arcInt α).Nonempty := nonempty_arcInt
  have hpE := hαball hp
  have hpA : p ∈ arc A := by
    have := arcInt_subset_arc hp
    rw [hαa] at this
    obtain ⟨m, hm, rfl⟩ := this
    exact ⟨m, ⟨hμI.1.trans hm.1, hm.2.trans hνI.2⟩, rfl⟩
  have hpL : p ∈ closure L := hAL ⟨hpA, hEb hpE⟩
  obtain ⟨w, hwE, hwL⟩ := mem_closure_iff.1 hpL (jordanIn E)
    (InteractingSLE.WangWu.isOpen_jordanIn hJE) hpE
  have hwA : w ∈ ball 0 1 \ arc A := hLRu ▸ Or.inl hwL
  obtain ⟨e, f, k', he0, hef, hf1, hk', hk's, hk'A, hJ', hW⟩ := arc_pocket hA hwA.1 hwA.2
  set W := connectedComponentIn (ball 0 1 \ arc A) w with hWdef
  have hWL : W ⊆ L := by
    have h1 : W ⊆ L ∪ R := hLRu ▸ connectedComponentIn_subset _ _
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hLo hRo hLR h1
      ⟨w, mem_connectedComponentIn hwA, hwL⟩
  have hLball : L ⊆ ball 0 1 \ arc A := hLRu ▸ subset_union_left
  have hWE : W ⊆ jordanIn E := by
    have hWc : W ⊆ Eᶜ := by
      intro x hx hxE
      have hxL := hWL hx
      have hxA := (hLball hxL).2
      have hxb := (hLball hxL).1
      rcases hxE with h | h
      · rw [hoa] at h
        rcases h with (⟨m, hm, rfl⟩ | h) | ⟨m, hm, rfl⟩
        · exact hxA ⟨m, hsubI ⟨hm.1, hm.2.trans (hμν.le.trans hνb)⟩, rfl⟩
        · rw [mem_ball] at hxb
          exact hxb.ne (mem_sphere.1 (hks h))
        · exact hxA ⟨m, hsubI ⟨(haμ.trans hμν.le).trans hm.1, hm.2⟩, rfl⟩
      · rw [hβa] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact hxA (hLB ⟨subset_closure hxL, t, ⟨hs1I.1.trans ht.1, ht.2.trans hs2I.2⟩, rfl⟩)
    rcases subset_jordanIn_or_subset_jordanOut hJE isPreconnected_connectedComponentIn hWc with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn hwA))
        (disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut E) hwE)
  -- the circle arc of that component leads to a contradiction
  obtain ⟨q, hq⟩ : (arcInt k').Nonempty := nonempty_arcInt
  have hqs : q ∈ sphere (0 : ℂ) 1 := hk's (arcInt_subset_arc hq)
  have hqA : q ∉ arc A := disjoint_left.1 hk'A hq
  have hqW : q ∈ closure W := by
    rw [hW]
    exact InteractingSLE.WangWu.mem_closure_jordanIn hJ' (Or.inr (arcInt_subset_arc hq))
  have hqE : q ∈ E := by
    have h1 := closure_mono hWE hqW
    rw [InteractingSLE.WangWu.closure_jordanIn hJE] at h1
    refine h1.resolve_left fun h => ?_
    have h2 := hEb h
    rw [mem_ball] at h2
    exact h2.ne (mem_sphere.1 hqs)
  have hqk : q ∈ arcInt k := by
    rcases hqE with h | h
    · rw [hoa] at h
      rcases h with (⟨m, hm, rfl⟩ | h) | ⟨m, hm, rfl⟩
      · exact absurd ⟨m, hsubI ⟨hm.1, hm.2.trans (hμν.le.trans hνb)⟩, rfl⟩ hqA
      · rcases hk.mem_arc h with h' | rfl | rfl
        · exact h'
        · exact absurd ⟨a, haI, rfl⟩ hqA
        · exact absurd ⟨b, hbI, rfl⟩ hqA
      · exact absurd ⟨m, hsubI ⟨(haμ.trans hμν.le).trans hm.1, hm.2⟩, rfl⟩ hqA
    · rw [hβa] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact absurd (hLB ⟨closure_mono hWL hqW, t,
        ⟨hs1I.1.trans ht.1, ht.2.trans hs2I.2⟩, rfl⟩) hqA
  obtain ⟨ρ, hρ, hsub, -⟩ := hhalf q hqk
  obtain ⟨v, hvρ, hvW⟩ := mem_closure_iff.1 hqW (ball q ρ) isOpen_ball (mem_ball_self hρ)
  have hvL := hWL hvW
  exact disjoint_left.1 hLR hvL (hDR (hsub ⟨hvρ, (hLball hvL).1⟩))

/-! ## The component between the arcs -/

/-- **The component between two arcs** is a Jordan domain, its frontier is in the arcs and the
circle, and it meets the second arc in one subarc. -/
theorem two_arc_pocket {A B : ℝ → ℂ} (hA : DiscArc A) (hB : DiscArc B)
    {L R : Set ℂ} (hLo : IsOpen L) (hRo : IsOpen R) (hLR : Disjoint L R)
    (hLRu : L ∪ R = ball 0 1 \ arc A) (hAL : arc A ∩ ball 0 1 ⊆ closure L)
    (hLB : closure L ∩ arc B ⊆ arc A) {z : ℂ} (hz : z ∈ ball 0 1 \ (arc A ∪ arc B))
    (hCA : connectedComponentIn (ball 0 1 \ (arc A ∪ arc B)) z ≠
      connectedComponentIn (ball 0 1 \ arc A) z) :
    ∃ J : Set ℂ, IsJordanCurve J ∧
      connectedComponentIn (ball 0 1 \ (arc A ∪ arc B)) z = jordanIn J ∧
      J ⊆ arc A ∪ arc B ∪ sphere 0 1 ∧
      ∃ c d : ℝ, c ∈ Icc (0 : ℝ) 1 ∧ d ∈ Icc (0 : ℝ) 1 ∧ c ≤ d ∧ J ∩ arc B = B '' Icc c d := by
  have hzA : z ∈ ball 0 1 \ arc A := ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
  have hzB : z ∉ arc B := fun h => hz.2 (Or.inr h)
  obtain ⟨a, b, k, ha0, hab, hb1, hk, hks, hkA, hJ1, hD⟩ := arc_pocket hA hzA.1 hzA.2
  set D := connectedComponentIn (ball 0 1 \ arc A) z with hDdef
  set J1 := A '' Icc a b ∪ arc k with hJ1def
  set C := connectedComponentIn (ball 0 1 \ (arc A ∪ arc B)) z with hCdef
  have hzD : z ∈ D := mem_connectedComponentIn hzA
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hDo : IsOpen D := hD ▸ InteractingSLE.WangWu.isOpen_jordanIn hJ1
  have hDb : D ⊆ ball 0 1 := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hDA : Disjoint D (arc A) := disjoint_left.2 fun x hx => (connectedComponentIn_subset _ _ hx).2
  have hCD : C ⊆ D :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC
      ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right subset_union_left))
  have hsubI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
  have hclD : closure D = D ∪ J1 := by rw [hD]; exact InteractingSLE.WangWu.closure_jordanIn hJ1
  have hJ1D : Disjoint J1 D := by
    rw [hD]
    exact disjoint_left.2 fun x hx h => h.1 hx
  -- the second arc enters the component
  obtain ⟨r, hr, hrD⟩ : ∃ r ∈ Icc (0 : ℝ) 1, B r ∈ D := by
    by_contra hcon
    push Not at hcon
    refine hCA (Subset.antisymm hCD ?_)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hzD fun x hx => ?_
    refine ⟨hDb hx, ?_⟩
    rintro (h | ⟨t, ht, rfl⟩)
    · exact disjoint_left.1 hDA hx h
    · exact hcon t ht hx
  have hzR : z ∈ R := by
    have h1 : D ⊆ L ∪ R := hLRu ▸ connectedComponentIn_subset _ _
    rcases isPreconnected_connectedComponentIn.subset_or_subset hLo hRo hLR h1 with h | h
    · have h2 := hLB ⟨subset_closure (h hrD), r, hr, rfl⟩
      exact absurd h2 (disjoint_left.1 hDA hrD)
    · exact h hzD
  -- the time interval
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ B t ∈ closure D} with hT
  have hTo : OrdConnected T :=
    ordConnected_closure_pocket hA hB hLo hRo hLR hLRu hAL hLB hzR
  have hTc : IsClosed T :=
    hB.cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  have hrT : r ∈ T := ⟨hr, subset_closure hrD⟩
  have hTb : BddBelow T := bddBelow_Icc.mono fun t ht => ht.1
  have hTa : BddAbove T := bddAbove_Icc.mono fun t ht => ht.1
  set s := sInf T with hs
  set t := sSup T with ht
  have hsT : s ∈ T := hTc.csInf_mem ⟨r, hrT⟩ hTb
  have htT : t ∈ T := hTc.csSup_mem ⟨r, hrT⟩ hTa
  have hTI : Icc s t = T :=
    Subset.antisymm (hTo.out hsT htT) fun x hx => ⟨csInf_le hTb hx, le_csSup hTa hx⟩
  have hnear : ∀ x ∈ Icc (0 : ℝ) 1, B x ∈ D → ∀ᶠ y in 𝓝[Icc 0 1] x, y ∈ T := by
    intro x hx hxD
    filter_upwards [(hB.cont x hx) (hDo.mem_nhds hxD), self_mem_nhdsWithin] with y hy hyI
    exact ⟨hyI, subset_closure hy⟩
  have hst : s < t := by
    refine lt_of_le_of_ne ((csInf_le hTb hrT).trans (le_csSup hTa hrT)) fun h => ?_
    have hsr : s = r := le_antisymm (csInf_le hTb hrT) (h ▸ le_csSup hTa hrT)
    have htr : t = r := by rw [← h, hsr]
    have h1 := hnear r hr hrD
    have h2 : (𝓝[Icc (0 : ℝ) 1 \ {r}] r).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      rcases hr.1.eq_or_lt with h0 | h0
      · have : Ioc r 1 ⊆ Icc (0 : ℝ) 1 \ {r} := fun y hy =>
          ⟨⟨hr.1.trans hy.1.le, hy.2⟩, hy.1.ne'⟩
        refine closure_mono this ?_
        rw [closure_Ioc (show r ≠ 1 by rw [← h0]; exact zero_ne_one)]
        exact left_mem_Icc.2 hr.2
      · have : Ico 0 r ⊆ Icc (0 : ℝ) 1 \ {r} := fun y hy =>
          ⟨⟨hy.1, hy.2.le.trans hr.2⟩, hy.2.ne⟩
        refine closure_mono this ?_
        rw [closure_Ico h0.ne]
        exact right_mem_Icc.2 h0.le
    obtain ⟨y, hyT, hy⟩ := ((h1.filter_mono (nhdsWithin_mono r sdiff_subset)).and
      (self_mem_nhdsWithin (a := r) (s := Icc (0 : ℝ) 1 \ {r}))).exists
    rw [← hTI, ← h, Icc_self, mem_singleton_iff, hsr] at hyT
    exact hy.2 hyT
  have hsI := hsT.1
  have htI := htT.1
  have hsJ : B s ∈ J1 := by
    have h1 : B s ∈ D ∪ J1 := hclD ▸ hsT.2
    refine h1.resolve_left fun h => ?_
    rcases hsI.1.eq_or_lt with h0 | h0
    · have h2 := hDb h
      rw [← h0, mem_ball] at h2
      exact h2.ne (mem_sphere.1 hB.left)
    have h2 := hnear s hsI h
    have h3 : (𝓝[Ico 0 s] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h0.ne]
      exact right_mem_Icc.2 h0.le
    have h4 : Ico 0 s ⊆ Icc (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.le.trans hsI.2⟩
    obtain ⟨y, hyT, hy⟩ := ((h2.filter_mono (nhdsWithin_mono s h4)).and
      (self_mem_nhdsWithin (a := s) (s := Ico 0 s))).exists
    exact absurd (csInf_le hTb hyT) (not_le.2 hy.2)
  have htJ : B t ∈ J1 := by
    have h1 : B t ∈ D ∪ J1 := hclD ▸ htT.2
    refine h1.resolve_left fun h => ?_
    rcases htI.2.eq_or_lt with h0 | h0
    · have h2 := hDb h
      rw [h0, mem_ball] at h2
      exact h2.ne (mem_sphere.1 hB.right)
    have h2 := hnear t htI h
    have h3 : (𝓝[Ioc t 1] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h0.ne]
      exact left_mem_Icc.2 h0.le
    have h4 : Ioc t 1 ⊆ Icc (0 : ℝ) 1 := fun y hy => ⟨htI.1.trans hy.1.le, hy.2⟩
    obtain ⟨y, hyT, hy⟩ := ((h2.filter_mono (nhdsWithin_mono t h4)).and
      (self_mem_nhdsWithin (a := t) (s := Ioc t 1))).exists
    exact absurd (le_csSup hTa hyT) (not_le.2 hy.1)
  -- the chart of the component
  have hzJ1 : z ∈ J1ᶜ := fun h => disjoint_left.1 hJ1D h hzD
  have hDcc : connectedComponentIn J1ᶜ z = D := by
    rw [hD]
    exact connectedComponentIn_eq_jordanIn hJ1 (hD ▸ hzD)
  obtain ⟨φ, hφc, hφi, -, hφ0, hφb, hφs⟩ :=
    InteractingSLE.Foundations.Schoenflies.schoenflies_disc hJ1 hzJ1
      (hDcc ▸ isBounded_ball.subset hDb)
  rw [hDcc] at hφb
  have hφcl : φ '' closedBall 0 1 = closure D := by
    rw [← ball_union_sphere, image_union, hφb, hφs, hclD]
  set ψ := Function.invFunOn φ (closedBall (0 : ℂ) 1) with hψ
  have hψm : ∀ x ∈ closure D, ψ x ∈ closedBall (0 : ℂ) 1 ∧ φ (ψ x) = x := by
    intro x hx
    rw [← hφcl] at hx
    exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hψφ : ∀ y ∈ closedBall (0 : ℂ) 1, ψ (φ y) = y := fun y hy => hφi.leftInvOn_invFunOn hy
  have hψc : ContinuousOn ψ (closure D) := by
    rw [continuousOn_iff_isClosed]
    intro F hF
    refine ⟨φ '' (closedBall 0 1 ∩ F), ?_, ?_⟩
    · exact (((isCompact_closedBall (0 : ℂ) 1).inter_right hF).image_of_continuousOn
        (hφc.mono inter_subset_left)).isClosed
    · ext x
      constructor
      · rintro ⟨hxF, hx⟩
        exact ⟨⟨ψ x, ⟨(hψm x hx).1, hxF⟩, (hψm x hx).2⟩, hx⟩
      · rintro ⟨⟨y, ⟨hy, hyF⟩, rfl⟩, hx⟩
        exact ⟨by rw [mem_preimage, hψφ y hy]; exact hyF, hx⟩
  have hψsphere : ∀ x ∈ J1, ψ x ∈ sphere (0 : ℂ) 1 := by
    intro x hx
    rw [← hφs] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hψφ y (sphere_subset_closedBall hy)]
    exact hy
  set τ : ℝ → ℝ := fun u => s + (t - s) * u with hτ
  have hτimg : ∀ p q : ℝ, p ≤ q → τ '' Icc p q = Icc (τ p) (τ q) := by
    intro p q hpq
    have h : ∀ x, τ x = (t - s) * x + s := fun x => by simp only [hτ]; ring
    rw [show τ = fun x => (t - s) * x + s from funext h, image_affine_Icc' (sub_pos.2 hst)]
  have hτ0 : τ 0 = s := by simp [hτ]
  have hτ1 : τ 1 = t := by simp [hτ]
  have hτI : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ T := by
    intro u hu
    rw [← hTI, ← hτ0, ← hτ1, ← hτimg 0 1 zero_le_one]
    exact mem_image_of_mem _ hu
  set β : ℝ → ℂ := fun u => ψ (B (τ u)) with hβ
  have hβA : DiscArc β := by
    refine ⟨?_, ?_, fun u hu => (hψm _ (hτI u hu).2).1, ?_, ?_⟩
    · exact hψc.comp (hB.cont.comp (by fun_prop) fun u hu => (hτI u hu).1) fun u hu => (hτI u hu).2
    · intro u hu v hv h
      have h1 : B (τ u) = B (τ v) := by
        rw [← (hψm _ (hτI u hu).2).2, ← (hψm _ (hτI v hv).2).2]
        exact congrArg φ h
      have h2 := hB.inj (hτI u hu).1 (hτI v hv).1 h1
      exact mul_left_cancel₀ (sub_pos.2 hst).ne' (add_left_cancel h2)
    · simp only [hβ, hτ0]; exact hψsphere _ hsJ
    · simp only [hβ, hτ1]; exact hψsphere _ htJ
  have h0β : (0 : ℂ) ∉ arc β := by
    rintro ⟨u, hu, h⟩
    refine hzB ⟨τ u, (hτI u hu).1, ?_⟩
    rw [← hφ0, ← h]
    exact ((hψm _ (hτI u hu).2).2).symm
  obtain ⟨c, d, k', hc0, hcd, hd1, hk', hk's, hk'β, hJ', hU⟩ :=
    arc_pocket hβA (mem_ball_self one_pos) h0β
  set J' := β '' Icc c d ∪ arc k' with hJ'def
  set U := connectedComponentIn (ball 0 1 \ arc β) 0 with hUdef
  have hUb : U ⊆ ball 0 1 := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hsubI' : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc0 hd1
  have hJ'sub : J' ⊆ closedBall 0 1 := by
    rintro x (⟨u, hu, rfl⟩ | hx)
    · exact hβA.mem u (hsubI' hu)
    · exact sphere_subset_closedBall (hk's hx)
  have hφB : ∀ u ∈ Icc (0 : ℝ) 1, φ (β u) = B (τ u) := fun u hu => (hψm _ (hτI u hu).2).2
  have hCU : C = φ '' U := by
    apply Subset.antisymm
    · have hCcl : C ⊆ closure D := hCD.trans subset_closure
      have h1 : ψ '' C ⊆ ball 0 1 \ arc β := by
        rintro _ ⟨x, hx, rfl⟩
        have hxD := hCD hx
        rw [← hφb] at hxD
        obtain ⟨y, hy, rfl⟩ := hxD
        rw [hψφ y (ball_subset_closedBall hy)]
        refine ⟨hy, ?_⟩
        rintro ⟨u, hu, h⟩
        refine (connectedComponentIn_subset _ _ hx).2 (Or.inr ⟨τ u, (hτI u hu).1, ?_⟩)
        rw [← h, hφB u hu]
      have h0C : (0 : ℂ) ∈ ψ '' C :=
        ⟨z, hzC, by rw [← hφ0]; exact hψφ 0 (mem_closedBall_self zero_le_one)⟩
      have h2 : ψ '' C ⊆ U :=
        (isPreconnected_connectedComponentIn.image ψ (hψc.mono hCcl)).subset_connectedComponentIn
          h0C h1
      intro x hx
      exact ⟨ψ x, h2 ⟨x, hx, rfl⟩, (hψm x (hCcl hx)).2⟩
    · have h1 : φ '' U ⊆ ball 0 1 \ (arc A ∪ arc B) := by
        rintro _ ⟨y, hy, rfl⟩
        have hyb := hUb hy
        have hyD : φ y ∈ D := hφb ▸ mem_image_of_mem _ hyb
        refine ⟨hDb hyD, ?_⟩
        rintro (h | ⟨x, hx, h⟩)
        · exact disjoint_left.1 hDA hyD h
        · have hxT : x ∈ T := ⟨hx, h ▸ subset_closure hyD⟩
          rw [← hTI, ← hτ0, ← hτ1, ← hτimg 0 1 zero_le_one] at hxT
          obtain ⟨u, hu, rfl⟩ := hxT
          refine (connectedComponentIn_subset _ _ hy).2 ⟨u, hu, ?_⟩
          simp only [hβ, h]
          exact hψφ y (ball_subset_closedBall hyb)
      exact (isPreconnected_connectedComponentIn.image φ
        (hφc.mono (hUb.trans ball_subset_closedBall))).subset_connectedComponentIn
        ⟨0, mem_connectedComponentIn ⟨mem_ball_self one_pos, h0β⟩, hφ0⟩ h1
  -- the frontier
  set J := φ '' J' with hJdef
  have hJj : IsJordanCurve J :=
    InteractingSLE.Foundations.Schoenflies.isJordanCurve_image hJ' (hφc.mono hJ'sub)
      (hφi.mono hJ'sub)
  have hCJ : Disjoint C J := by
    rw [hCU]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
    have hyy := hφi (hJ'sub hy') (ball_subset_closedBall (hUb hy)) h
    rw [hyy] at hy'
    have : y ∈ jordanIn J' := hU ▸ hy
    exact this.1 hy'
  have hclC : closure C = C ∪ J := by
    have hclU : closure U = U ∪ J' := by rw [hU]; exact InteractingSLE.WangWu.closure_jordanIn hJ'
    have hclUb : closure U ⊆ closedBall 0 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono hUb
    have hcpt : IsCompact (closure U) :=
      (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hclUb
    have h1 : closure (φ '' U) = φ '' closure U := by
      refine Subset.antisymm ?_ ((hφc.mono hclUb).image_closure)
      exact closure_minimal (image_mono subset_closure)
        (hcpt.image_of_continuousOn (hφc.mono hclUb)).isClosed
    rw [hCU, h1, hclU, image_union]
  have hCo : IsOpen C :=
    (isOpen_ball.sdiff (hA.isClosed.union hB.isClosed)).connectedComponentIn
  have hCin : C = jordanIn J := by
    have hzJ : z ∈ Jᶜ := disjoint_left.1 hCJ hzC
    have h1 : connectedComponentIn Jᶜ z = C := by
      apply Subset.antisymm
      · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hCo
          ⟨z, mem_connectedComponentIn hzJ, hzC⟩ fun x hx => ?_
        rw [hclC] at hx
        exact hx.1.resolve_right (connectedComponentIn_subset _ _ hx.2)
      · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC
          fun x hx => disjoint_left.1 hCJ hx
    have h2 : z ∈ jordanIn J := ⟨hzJ, by
      rw [h1]
      exact isBounded_ball.subset (hCD.trans hDb)⟩
    rw [← h1]
    exact connectedComponentIn_eq_jordanIn hJj h2
  have hφk : φ '' arc k' ⊆ J1 := by
    rw [← hφs]
    exact image_mono hk's
  have hφβ : φ '' (β '' Icc c d) = B '' Icc (τ c) (τ d) := by
    rw [← hτimg c d hcd.le, image_image, image_image]
    exact image_congr fun u hu => hφB u (hsubI' hu)
  have hcI : c ∈ Icc (0 : ℝ) 1 := hsubI' (left_mem_Icc.2 hcd.le)
  have hdI : d ∈ Icc (0 : ℝ) 1 := hsubI' (right_mem_Icc.2 hcd.le)
  have hτcd : τ c ≤ τ d := by
    have := mul_le_mul_of_nonneg_left hcd.le (sub_pos.2 hst).le
    simp only [hτ]; linarith
  have hJeq : J = B '' Icc (τ c) (τ d) ∪ φ '' arc k' := by
    rw [hJdef, hJ'def, image_union, hφβ]
  refine ⟨J, hJj, hCin, ?_, τ c, τ d, (hτI c hcI).1, (hτI d hdI).1, hτcd, ?_⟩
  · rw [hJeq]
    rintro x (hx | hx)
    · exact Or.inl (Or.inr (image_mono (Icc_subset_Icc (hτI c hcI).1.1 (hτI d hdI).1.2) hx))
    · rcases hφk hx with ⟨m, hm, rfl⟩ | h
      · exact Or.inl (Or.inl ⟨m, hsubI hm, rfl⟩)
      · exact Or.inr (hks h)
  · apply Subset.antisymm
    · rw [hJeq]
      rintro x ⟨hx | hx, hxB⟩
      · exact hx
      obtain ⟨m, hm, rfl⟩ := hxB
      have hmT : m ∈ T := ⟨hm, hclD ▸ Or.inr (hφk hx)⟩
      rw [← hTI, ← hτ0, ← hτ1, ← hτimg 0 1 zero_le_one] at hmT
      obtain ⟨u, hu, rfl⟩ := hmT
      obtain ⟨y, hy, h⟩ := hx
      have hyβ : y = β u := by
        refine hφi (sphere_subset_closedBall (hk's hy)) (hβA.mem u hu) ?_
        rw [h, hφB u hu]
      rcases hk'.mem_arc hy with h' | h' | h'
      · exact absurd ⟨u, hu, hyβ.symm⟩ (disjoint_left.1 hk'β h')
      · have huc : u = c := hβA.inj hu hcI (hyβ.symm.trans h')
        exact ⟨τ u, by rw [huc]; exact left_mem_Icc.2 hτcd, rfl⟩
      · have hud : u = d := hβA.inj hu hdI (hyβ.symm.trans h')
        exact ⟨τ u, by rw [hud]; exact right_mem_Icc.2 hτcd, rfl⟩
    · intro x hx
      exact ⟨hJeq ▸ Or.inl hx, image_mono (Icc_subset_Icc (hτI c hcI).1.1 (hτI d hdI).1.2) hx⟩

/-! ## The exceptional points -/

/-- An inner point of an arc of a Jordan curve has a neighbourhood in the curve which is in the
arc. -/
theorem exists_ball_subset_arc {J : Set ℂ} (hJ : IsJordanCurve J) {v : ℝ → ℂ} {c d n : ℝ}
    (hc : ContinuousOn v (Icc c d)) (hi : InjOn v (Icc c d)) (hsub : v '' Icc c d ⊆ J)
    (hn : n ∈ Ioo c d) : ∃ r > 0, J ∩ ball (v n) r ⊆ v '' Icc c d := by
  obtain ⟨g, hgc, hgi, hg⟩ := hJ
  set h := Function.invFunOn g (sphere (0 : ℂ) 1) with hh
  have hhm : ∀ x ∈ J, h x ∈ sphere (0 : ℂ) 1 ∧ g (h x) = x := by
    intro x hx
    rw [← hg] at hx
    exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hhc : ContinuousOn h J := by
    rw [continuousOn_iff_isClosed]
    intro F hF
    refine ⟨g '' (sphere 0 1 ∩ F), (((isCompact_sphere (0 : ℂ) 1).inter_right hF).image_of_continuousOn
      (hgc.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hxF, hx⟩
      exact ⟨⟨h x, ⟨(hhm x hx).1, hxF⟩, (hhm x hx).2⟩, hx⟩
    · rintro ⟨⟨y, ⟨hy, hyF⟩, rfl⟩, hx⟩
      exact ⟨by rw [mem_preimage, hh, hgi.leftInvOn_invFunOn hy]; exact hyF, hx⟩
  have hnI : n ∈ Icc c d := Ioo_subset_Icc_self hn
  set p := v n with hp
  have hpJ : p ∈ J := hsub ⟨n, hnI, rfl⟩
  set w := h p with hw
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 (hhm p hpJ).1
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw1]; exact one_pos)
  have hunit : ∀ x ∈ J, ‖h x / w‖ = 1 := fun x hx => by
    rw [norm_div, mem_sphere_zero_iff_norm.1 (hhm x hx).1, hw1, div_one]
  have hexp : ∀ x ∈ J, Complex.exp ((h x / w).arg * Complex.I) = h x / w := fun x hx => by
    have := Complex.norm_mul_exp_arg_mul_I (h x / w)
    rw [hunit x hx] at this
    simpa only [Complex.ofReal_one, one_mul] using this
  set A : ℂ → ℝ := fun x => (h x / w).arg with hA
  have hAp : A p = 0 := by simp only [hA, ← hw, div_self hw0, Complex.arg_one]
  have hAc : ContinuousWithinAt A J p := by
    have h1 : ContinuousWithinAt (fun x => h x / w) J p := (hhc p hpJ).div_const w
    have h2 : ContinuousAt Complex.arg (h p / w) := by
      rw [← hw, div_self hw0]
      exact Complex.continuousAt_arg Complex.one_mem_slitPlane
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun x => h x / w) h2 h1
  have hθc : ContinuousAt (fun τ => A (v τ)) n := by
    have h1 : ContinuousAt v n := hc.continuousAt (Icc_mem_nhds hn.1 hn.2)
    have h2 : Tendsto v (𝓝 n) (𝓝[J] p) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Filter.mem_of_superset (Icc_mem_nhds hn.1 hn.2)
        fun x hx => hsub ⟨x, hx, rfl⟩⟩
    exact Tendsto.comp hAc h2
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ τ ∈ Icc (n - δ) (n + δ),
      τ ∈ Icc c d ∧ |A (v τ)| < Real.pi ∧ ContinuousWithinAt (fun τ => A (v τ)) (Icc c d) τ := by
    have h1 : ∀ᶠ τ in 𝓝 n, |A (v τ)| < 1 := by
      have := hθc.abs.tendsto
      rw [hAp, abs_zero] at this
      exact this.eventually_lt_const one_pos
    have h2 : ∀ᶠ τ in 𝓝 n, τ ∈ Ioo c d := Ioo_mem_nhds hn.1 hn.2
    obtain ⟨e, he, hes⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    refine ⟨e / 2, half_pos he, fun τ hτ => ?_⟩
    have hd : dist τ n < e := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨h3, h4⟩ := hes hd
    have h5 : |A (v τ)| < Real.pi := h3.trans (by linarith [Real.pi_gt_three])
    refine ⟨Ioo_subset_Icc_self h4, h5, ?_⟩
    have h6 : ContinuousWithinAt v (Icc c d) τ := hc τ (Ioo_subset_Icc_self h4)
    have h7 : h (v τ) / w ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun hπ => ?_, div_ne_zero ?_ hw0⟩
      · rw [show A (v τ) = (h (v τ) / w).arg from rfl, hπ, abs_of_pos Real.pi_pos] at h5
        exact lt_irrefl _ h5
      · have := mem_sphere_zero_iff_norm.1 (hhm _ (hsub ⟨τ, Ioo_subset_Icc_self h4, rfl⟩)).1
        exact norm_pos_iff.1 (by rw [this]; exact one_pos)
    have h8 : ContinuousWithinAt (fun τ => h (v τ) / w) (Icc c d) τ :=
      (ContinuousWithinAt.comp (hhc _ (hsub ⟨τ, Ioo_subset_Icc_self h4, rfl⟩)) h6
        fun x hx => hsub ⟨x, hx, rfl⟩).div_const w
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun τ => h (v τ) / w)
      (Complex.continuousAt_arg h7) h8
  set θ : ℝ → ℝ := fun τ => A (v τ) with hθ
  have hθon : ContinuousOn θ (Icc (n - δ) (n + δ)) := fun τ hτ =>
    (hδs τ hτ).2.2.mono fun x hx => (hδs x hx).1
  have hθi : InjOn θ (Icc (n - δ) (n + δ)) := by
    intro a ha b hb hab
    have haJ : v a ∈ J := hsub ⟨a, (hδs a ha).1, rfl⟩
    have hbJ : v b ∈ J := hsub ⟨b, (hδs b hb).1, rfl⟩
    have h1 : h (v a) / w = h (v b) / w := by
      rw [← hexp _ haJ, ← hexp _ hbJ]
      change Complex.exp ((θ a : ℂ) * Complex.I) = Complex.exp ((θ b : ℂ) * Complex.I)
      rw [hab]
    have h2 : h (v a) = h (v b) := by
      have := congrArg (· * w) h1
      simpa only [div_mul_cancel₀ _ hw0] using this
    have h3 : v a = v b := by rw [← (hhm _ haJ).2, ← (hhm _ hbJ).2, h2]
    exact hi (hδs a ha).1 (hδs b hb).1 h3
  have hle : n - δ ≤ n + δ := by linarith
  have hm1 : n - δ ∈ Icc (n - δ) (n + δ) := left_mem_Icc.2 hle
  have hm2 : n + δ ∈ Icc (n - δ) (n + δ) := right_mem_Icc.2 hle
  have hmn : n ∈ Icc (n - δ) (n + δ) := ⟨by linarith, by linarith⟩
  have hθn : θ n = 0 := hAp
  obtain ⟨η, hη, hηs⟩ : ∃ η > 0, Ioo (-η) η ⊆ θ '' Icc (n - δ) (n + δ) := by
    have hIVT : uIcc (θ (n - δ)) (θ (n + δ)) ⊆ θ '' Icc (n - δ) (n + δ) := by
      have := intermediate_value_uIcc (f := θ) (a := n - δ) (b := n + δ) (by rwa [uIcc_of_le hle])
      rwa [uIcc_of_le hle] at this
    have hsign : θ (n - δ) < 0 ∧ 0 < θ (n + δ) ∨ θ (n + δ) < 0 ∧ 0 < θ (n - δ) := by
      rcases hθon.strictMonoOn_of_injOn_Icc' hle hθi with hm | hm
      · exact Or.inl ⟨hθn ▸ hm hm1 hmn (by linarith), hθn ▸ hm hmn hm2 (by linarith)⟩
      · exact Or.inr ⟨hθn ▸ hm hmn hm2 (by linarith), hθn ▸ hm hm1 hmn (by linarith)⟩
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨min (-θ (n - δ)) (θ (n + δ)), lt_min (neg_pos.2 h1) h2, fun x hx => hIVT ?_⟩
      rw [uIcc_of_le (h1.trans h2).le]
      exact ⟨by linarith [hx.1, min_le_left (-θ (n - δ)) (θ (n + δ))],
        by linarith [hx.2, min_le_right (-θ (n - δ)) (θ (n + δ))]⟩
    · refine ⟨min (-θ (n + δ)) (θ (n - δ)), lt_min (neg_pos.2 h1) h2, fun x hx => hIVT ?_⟩
      rw [uIcc_of_ge (h1.trans h2).le]
      exact ⟨by linarith [hx.1, min_le_left (-θ (n + δ)) (θ (n - δ))],
        by linarith [hx.2, min_le_right (-θ (n + δ)) (θ (n - δ))]⟩
  have hev : ∀ᶠ x in 𝓝[J] p, A x ∈ Ioo (-η) η :=
    hAc.eventually (hAp.symm ▸ Ioo_mem_nhds (neg_neg_of_pos hη) hη)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨τ, hτ, hτx⟩ := hηs (hrs ⟨hx.2, hx.1⟩)
  have hτJ : v τ ∈ J := hsub ⟨τ, (hδs τ hτ).1, rfl⟩
  have h1 : h (v τ) / w = h x / w := by
    rw [← hexp _ hτJ, ← hexp _ hx.1]
    change Complex.exp ((θ τ : ℂ) * Complex.I) = Complex.exp ((A x : ℂ) * Complex.I)
    rw [hτx]
  have h2 : h (v τ) = h x := by
    have := congrArg (· * w) h1
    simpa only [div_mul_cancel₀ _ hw0] using this
  exact ⟨τ, (hδs τ hτ).1, by rw [← (hhm _ hτJ).2, ← (hhm _ hx.1).2, h2]⟩

/-- **The components between two arcs which do not cross.** A component of the disc off both arcs
which is not a component of the disc off one of them is a Jordan domain, and every point of its
frontier, with finitely many exceptions, is on one arc or the circle and has a neighbourhood in
which the other arc is part of that one. -/
theorem exists_finite_exceptional_of_two_arcs {A B : ℝ → ℂ} (hA : DiscArc A) (hB : DiscArc B)
    {LA RA : Set ℂ} (hLAo : IsOpen LA) (hRAo : IsOpen RA) (hLRA : Disjoint LA RA)
    (hLRAu : LA ∪ RA = ball 0 1 \ arc A) (hAL : arc A ∩ ball 0 1 ⊆ closure LA)
    (hLB : closure LA ∩ arc B ⊆ arc A)
    {LB RB : Set ℂ} (hLBo : IsOpen LB) (hRBo : IsOpen RB) (hLRB : Disjoint LB RB)
    (hLRBu : LB ∪ RB = ball 0 1 \ arc B) (hBL : arc B ∩ ball 0 1 ⊆ closure LB)
    (hLA : closure LB ∩ arc A ⊆ arc B) {z : ℂ} (hz : z ∈ ball 0 1 \ (arc A ∪ arc B))
    (hCA : connectedComponentIn (ball 0 1 \ (arc A ∪ arc B)) z ≠
      connectedComponentIn (ball 0 1 \ arc A) z)
    (hCB : connectedComponentIn (ball 0 1 \ (arc A ∪ arc B)) z ≠
      connectedComponentIn (ball 0 1 \ arc B) z) :
    ∃ J : Set ℂ, IsJordanCurve J ∧
      connectedComponentIn (ball 0 1 \ (arc A ∪ arc B)) z = jordanIn J ∧
      ∃ F : Set ℂ, F.Finite ∧ ∀ p ∈ J, p ∉ F →
        (p ∈ arc B ∪ sphere 0 1 ∧ ∃ r > 0, arc A ∩ ball p r ⊆ arc B) ∨
          (p ∈ arc A ∪ sphere 0 1 ∧ ∃ r > 0, arc B ∩ ball p r ⊆ arc A) := by
  obtain ⟨J, hJ, hC, hJs, c, d, hc, hd, hcd, hJB⟩ :=
    two_arc_pocket hA hB hLAo hRAo hLRA hLRAu hAL hLB hz hCA
  have hu : arc B ∪ arc A = arc A ∪ arc B := union_comm _ _
  obtain ⟨J₂, hJ₂, hC₂, -, e, f, he, hf, hef, hJA⟩ :=
    two_arc_pocket hB hA hLBo hRBo hLRB hLRBu hBL hLA (z := z) (by rw [hu]; exact hz)
      (by rw [hu]; exact hCB)
  rw [hu] at hC₂
  have hJJ : J₂ = J := by
    rw [← InteractingSLE.WangWu.frontier_jordanIn hJ₂, ← InteractingSLE.WangWu.frontier_jordanIn hJ,
      ← hC₂, ← hC]
  rw [hJJ] at hJA
  refine ⟨J, hJ, hC, {A e, A f, B c, B d}, by simp, fun p hp hpF => ?_⟩
  by_cases hpB : p ∈ arc B
  swap
  · refine Or.inr ⟨?_, ?_⟩
    · rcases hJs hp with (h | h) | h
      · exact Or.inl h
      · exact absurd h hpB
      · exact Or.inr h
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl p hpB
      exact ⟨r, hr, fun x hx => absurd hx.1 (hsub hx.2)⟩
  by_cases hpA : p ∈ arc A
  swap
  · refine Or.inl ⟨Or.inl hpB, ?_⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl p hpA
    exact ⟨r, hr, fun x hx => absurd hx.1 (hsub hx.2)⟩
  refine Or.inl ⟨Or.inl hpB, ?_⟩
  have h1 : p ∈ B '' Icc c d := hJB ▸ ⟨hp, hpB⟩
  have h2 : p ∈ A '' Icc e f := hJA ▸ ⟨hp, hpA⟩
  obtain ⟨n, hn, hBn⟩ := h1
  obtain ⟨m, hm, hAm⟩ := h2
  have hnI : n ∈ Ioo c d := by
    refine ⟨lt_of_le_of_ne hn.1 fun h => hpF ?_, lt_of_le_of_ne hn.2 fun h => hpF ?_⟩
    · rw [← hBn, ← h]; simp
    · rw [← hBn, h]; simp
  have hmI : m ∈ Ioo e f := by
    refine ⟨lt_of_le_of_ne hm.1 fun h => hpF ?_, lt_of_le_of_ne hm.2 fun h => hpF ?_⟩
    · rw [← hAm, ← h]; simp
    · rw [← hAm, h]; simp
  have hsubB : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.1 hd.2
  have hsubA : Icc e f ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc he.1 hf.2
  obtain ⟨r₁, hr₁, hr₁s⟩ := exists_ball_subset_arc hJ (hB.cont.mono hsubB) (hB.inj.mono hsubB)
    (hJB ▸ inter_subset_left) hnI
  rw [hBn] at hr₁s
  have hK : IsClosed (A '' (Icc 0 1 \ Ioo e f)) :=
    (((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).diff isOpen_Ioo).image_of_continuousOn (hA.cont.mono sdiff_subset)).isClosed
  have hpK : p ∉ A '' (Icc 0 1 \ Ioo e f) := by
    rintro ⟨x, hx, h⟩
    have hmI' : m ∈ Icc (0 : ℝ) 1 := hsubA hm
    have := hA.inj hx.1 hmI' (h.trans hAm.symm)
    exact hx.2 (this ▸ hmI)
  obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.isOpen_iff.1 hK.isOpen_compl p hpK
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  rintro x ⟨⟨u, hu', rfl⟩, hx⟩
  have hx1 : A u ∈ ball p r₁ := ball_subset_ball (min_le_left _ _) hx
  have hx2 : A u ∈ ball p r₂ := ball_subset_ball (min_le_right _ _) hx
  have huI : u ∈ Ioo e f := by
    by_contra h
    exact hr₂s hx2 ⟨u, ⟨hu', h⟩, rfl⟩
  have huJ : A u ∈ J := by
    have : A u ∈ J ∩ arc A := hJA ▸ ⟨u, Ioo_subset_Icc_self huI, rfl⟩
    exact this.1
  exact image_mono hsubB (hr₁s ⟨huJ, hx1⟩)

end IGBlueprint.PrintedIV.ArcPocket
